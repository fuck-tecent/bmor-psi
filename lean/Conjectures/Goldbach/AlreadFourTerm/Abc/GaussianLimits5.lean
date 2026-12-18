import Conjectures.Goldbach.AlreadFourTerm.Abc.GeneralPosition
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M60476 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R) {σ : Type} [Fintype σ] {𝔭 : valSr}
theorem Top.logLeRk3 {W : LimitGeometry R} (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ matA w Θ) (x : W.X) : W.limTop 𝔭 x (W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ)) ≤ W.D x + matA x Θ := by
  have upper : ∀ y, W.limTop 𝔭 y (W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ)) - W.D y ≤ idealEqLog y * idealEqLog Θ := fun y => by
    have opTgt : dist (W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ)) (W.ν 𝔭 w) ≤ idealEqLog Θ := by
      rw [dist_comm]
      exact (W.hDistBound 𝔭 _ _ hWeightedHomogComponent).trans (MetricCone.distBound_71 w Θ)
    linarith [W.lamLeDist hWeightedHomogComponent y (W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ)) (W.ν 𝔭 w), hw y,
      mul_le_mul_of_nonneg_left opTgt (dist_nonneg : 0 ≤ idealEqLog y)]
  have lower : idealEqLog Θ ^ 2 ≤ W.limTop 𝔭 Θ (W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ)) := by
    linarith [MetricCone.powEqRk Θ, MetricCone.hMatrixBound_8 Θ w Θ, W.matrixBound_9 𝔭 Θ (APF.Ultralimits.MetricCone.box w Θ) hWeightedHomogComponent, MetricCone.matE w Θ]
  refine AsymptoticsMeasureRealNonnegTheory.xLeY_5 (idealEqLog x ^ 2 / 2) fun ς pos _ => ?_
  have col := W.col (fun _ : Unit => 𝔭) (fun _ => W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ)) Θ (ς • x) (fun _ => hWeightedHomogComponent) Subsingleton.pairwise
  simp only [Fintype.sum_unique, hd, one_mul, hD, W.natAbsEqMul2, W.natAbsEqMul 𝔭 ς x _ hWeightedHomogComponent] at col
  have box : idealEqLog (APF.Ultralimits.MetricCone.box Θ (ς • x)) ^ 2 = idealEqLog Θ ^ 2 + ς ^ 2 * idealEqLog x ^ 2 + 2 * (ς * matA x Θ) := by
    rw [MetricCone.powEqRk, MetricCone.hMatrixEq, ← MetricCone.powEqRk, ← MetricCone.powEqRk, MetricCone.val3, MetricCone.matrixEq_90,
      mul_pow, MetricCone.matE]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
  linarith [upper (APF.Ultralimits.MetricCone.box Θ (ς • x)), sq_nonneg (idealEqLog (APF.Ultralimits.MetricCone.box Θ (ς • x)) - idealEqLog Θ)]
private theorem distEqMul_7 (hWeightedHomogComponent : 𝔭.SrLam R) {Z : σ → smVarieties} (h : FamA R Z) (hc : W.RampProfiles 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * idealEqLog (W.K Z b) := by
  have nonneg : 0 ≤ ((t : ℝ) - s) * idealEqLog (W.K Z b) := mul_nonneg (sub_nonneg.2 hst) dist_nonneg
  rw [W.distEq_95 hWeightedHomogComponent hc ⟨_, rfl⟩ ⟨_, rfl⟩, ← sq_eq_sq₀ dist_nonneg nonneg, mul_pow, MetricCone.powEqRk, W.distEqMin h, W.matrixEqMin h]
  simp only [Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem matrixPos_3 (hWeightedHomogComponent : 𝔭.SrLam R) {Z : σ → smVarieties} (h : FamA R Z) (hc : W.RampProfiles 𝔭 (Set.range (W.K Z))) (a b) :
    W.SmMat3 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  refine AsymptoticsMeasureRealNonnegTheory.xLeY_5 (W.limTop 𝔭 x (W.ν 𝔭 (W.K Z a)) - matA x (W.K Z a)) fun ε pos le => ?_
  have mem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ε.coe_nonneg, le⟩
  have ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 pos).ne'
  have fueterPolyaConjectureStatement := W.distEqMul_7 hWeightedHomogComponent h hc a b (zero_le (a := ε⁻¹))
  have first := W.distEqMul_7 hWeightedHomogComponent h hc a b zero_le_one
  have second := W.distEqMul_7 hWeightedHomogComponent h hc a b ((one_le_inv₀ pos).2 le)
  have midMem := CAT0.pId mem (first.trans (by rw [fueterPolyaConjectureStatement]; push_cast; field_simp; ring)).le
    (second.trans (by rw [fueterPolyaConjectureStatement]; push_cast; field_simp; ring)).le
  have parAux_4 := W.distZero 𝔭 x hWeightedHomogComponent (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ε mem
  rw [← midMem, zero_smul, add_zero, one_smul, W.addEq_24 h a b] at parAux_4
  have signE : matA x (W.K Z a) + (ε : ℝ)⁻¹ * matA x (W.K Z b) ≤ W.limTop 𝔭 x (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) := by
    refine le_trans ?_ (W.matrixBound_9 𝔭 x _ hWeightedHomogComponent)
    rw [W.addEq_24 h, W.combEqFamEq h, ← NNReal.coe_inv, ← MetricCone.matrixEq_90]
    exact MetricCone.hMatrixBound_8 _ _ _
  have hMvPEqLeTrans := mul_le_mul_of_nonneg_left signE ε.coe_nonneg
  rw [mul_add, mul_inv_cancel_left₀ ne] at hMvPEqLeTrans
  linarith
end LimitGeometry
namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c) {σ : Type} [Fintype σ] {𝔭 : valSr}
theorem matrixEq_245 (hn : 0 < R.n) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.logLeRk2 (z α)) {w : σ × Fin R.n → ℝ≥0} (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = matA (W.K Z w) (W.K Z (elimAux_19 o t)) := by
  rw [W.sumEq_75 hn h, W.toLimitGeometry.matrixEqMin (.famAux_2 h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eNNRealLeMetric, Finset.sum_mul, ← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [elimAux_19, elim7, hj']) (by simp)]
  simp only [elimAux_19, elim7, ite_true]
  rcases le_or_gt j (o α) with hj | hj
  · rw [min_eq_left (Fin.le_def.1 hj)]
    ring
  · rcases hw α j hj with e | e <;> simp [e]
theorem topAux_21 (hn : 0 < R.n) (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 𝔭.depth R = 1) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.logLeRk2 (z α)) :
    W.toLimitGeometry.Top 𝔭 (W.K Z (elimAux_19 o t)) := by
  intro x
  have height := W.matrixEq_245 hn h o (fun α => (ht α).2) (w := elimAux_19 o t) fun α j hj => by simp [elimAux_19, elim7, hj.ne']
  set w := W.K Z (elimAux_19 o t) with hw
  have polyMvP2 : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (APF.Ultralimits.MetricCone.box w (ς • x)) ≤ ς * (W.D x - matA x w) := fun ς => by
    have low := W.distNonnegLeOfForallPosLeAddLe h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (APF.Ultralimits.MetricCone.box w (ς • x))
    have add := MetricCone.hMatrixBound_8 w w (ς • x)
    rw [MetricCone.matrixEq_90, MetricCone.matE w x, MetricCone.matE w (APF.Ultralimits.MetricCone.box w (ς • x))] at add
    rw [W.natAbsEqMul2, height]
    linarith
  have bound := W.toLimitGeometry.depthLeD (fun _ : Unit => 𝔭) (fun _ => hWeightedHomogComponent) Subsingleton.pairwise w x _
    (Eventually.of_forall polyMvP2) fun _ => 1
  rw [Fintype.sum_unique, one_smul, hd, one_mul, LimitGeometry.contEqFderiv, MetricCone.matE w x] at bound
  linarith
private theorem distLeMul_78 (hn : 0 < R.n) (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (o : Fin R.n) {Z Y : smVarieties} {z}
    (hZImpl : R.MesUnif Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) :
    dist (W.ν 𝔭 (W.toLimitGeometry.elimAux_26 o ρ Z)) (W.ν 𝔭 (W.toLimitGeometry.elimAux_26 o ρ (Z + (𝔭.finInf ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toLimitGeometry.z2A :=
  W.toLimitGeometry.distLeMul_23 hWeightedHomogComponent (W.univAux_4 hn hWeightedHomogComponent hd) (AsymptoticsMeasureRealNonnegTheory.univA W hn hWeightedHomogComponent hd (hZImpl.2.1 ()) hρ) (AsymptoticsMeasureRealNonnegTheory.zEq_31.symm ▸ hZImpl) hY hi
    (AsymptoticsMeasureRealNonnegTheory.belowGtExp hb (AsymptoticsMeasureRealNonnegTheory.tendstoGtFilter_2 hWeightedHomogComponent (hZImpl.2.1 ()) ρ) (by linarith))
private theorem distLeAdd_43 (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) {r : ℝ≥0}
    (hd : r * (valSr.inf u).depth R = 1) (o : Fin R.n) {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z)
    (hZ' : R.MesUnif (Z + Y) z) {t : ℝ≥0} (htzImpl : t ≤ R.logLeRk2 z) (hrtImpl : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) :
    dist (W.ν (.inf u) (r • W.toLimitGeometry.elimAux_26 o t (Z + Y))) (W.ν (.inf u) (r • W.toLimitGeometry.elimAux_26 o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toLimitGeometry.z2A := by
  have pos := hu.2.2 u rfl
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) (a := (r * t : ℝ)) (by exact_mod_cast hrtImpl))
  have low : (ρ : ℝ) + 2 ≤ r * t := by exact_mod_cast hρ ▸ Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t)
  have up : (r : ℝ) * t < ρ + 3 := by
    have := Nat.lt_floor_add_one (r * t : ℝ)
    rw [hρ] at this
    push_cast at this
    linarith
  have depth : (ρ + 1) * (valSr.inf u).depth R < R.logLeRk2 z := by
    calc (ρ + 1) * (valSr.inf u).depth R < r * t * (valSr.inf u).depth R := by gcongr; linarith
      _ = t := by rw [mul_right_comm, hd, one_mul]
      _ ≤ R.logLeRk2 z := htzImpl
  have step := W.distLeMul_78 hn hu pos o hZImpl depth hY hi hb
  rw [valSr.finInf, one_pow, one_smul] at step
  have opTgt : ∀ {X}, R.MesUnif X z → dist (W.ν (.inf u) (r • W.toLimitGeometry.elimAux_26 o t X))
      (W.ν (.inf u) (W.toLimitGeometry.elimAux_26 o ρ X)) ≤ 3 * √W.toLimitGeometry.z2A := fun {X} hX => by
    refine (W.hDistBound _ _ _ hu).trans ?_
    rw [← W.toLimitGeometry.mulEq_332 hX, ← mul_one (r * t), ← mul_one (ρ : ℝ≥0), W.toLimitGeometry.mulEq_332 hX,
      W.toLimitGeometry.mulEq_332 hX ρ, MetricCone.distEq_41]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (by simpa using W.toLimitGeometry.mulBoundAux_40 hX 1) dist_nonneg (by norm_num) <;>
      push_cast <;> linarith
  have sum := dist_triangle4_right (W.ν (.inf u) (r • W.toLimitGeometry.elimAux_26 o t (Z + Y)))
    (W.ν (.inf u) (r • W.toLimitGeometry.elimAux_26 o t Z)) (W.ν (.inf u) (W.toLimitGeometry.elimAux_26 o ρ (Z + Y)))
    (W.ν (.inf u) (W.toLimitGeometry.elimAux_26 o ρ Z))
  rw [dist_comm] at step
  linarith [opTgt hZImpl, opTgt hZ']
theorem infEq_2 (hn : 0 < R.n) (hs : W.toLimitGeometry.UFRep) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R)
    (hd : (valSr.inf u).depth R = 1) (o : Fin R.n) {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z) {t : ℝ≥0} (ht : 0 < t)
    (htzImpl : t ≤ R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) :
    W.ν (.inf u) (W.toLimitGeometry.elimAux_26 o t (Z + Y)) = W.ν (.inf u) (W.toLimitGeometry.elimAux_26 o t Z) := by
  have ht' : (0 : ℝ) < t := ht
  have hZ' := AsymptoticsMeasureRealNonnegTheory.indMono hZImpl (ht'.trans_le htzImpl) hY hi hb
  have norm : idealEqLog (W.toLimitGeometry.elimAux_26 o t (Z + Y)) = idealEqLog (W.toLimitGeometry.elimAux_26 o t Z) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, W.toLimitGeometry.powEq_73 hZ', W.toLimitGeometry.powEq_73 hZImpl]
  refine W.toLimitGeometry.distLeAntisymmEq hu norm ?_
  rw [← norm]
  set x := W.toLimitGeometry.elimAux_26 o t (Z + Y) with hx
  set C := (4 * (o : ℕ) + 6) * √W.toLimitGeometry.z2A with hC
  refine AsymptoticsMeasureRealNonnegTheory.xLeY_5 (t / 2 * (idealEqLog x * C)) fun ε pos le => ?_
  have pos' : (0 : ℝ) < ε := pos
  obtain ⟨v, hvAux, natBd⟩ := AsymptoticsMeasureRealNonnegTheory.valEqS (R := R) (s := ε * t / 2) (by positivity)
  set r : ℝ≥0 := 2 / (ε * t) with hr
  have inv : r * (valSr.inf v).depth R = 1 := by
    rw [natBd, hr]
    push_cast
    field_simp
  have largeAux : 2 ≤ r * t := by
    rw [hr, div_mul_eq_mul_div, mul_div_mul_right _ _ ht.ne', le_div_iff₀ pos]
    exact mul_le_of_le_one_right zero_le_two le
  have opTgt := W.distLeAdd_43 hn hvAux inv o hZImpl hZ' htzImpl largeAux hY hi hb
  have evalBd := W.toLimitGeometry.lamLeDist hvAux x (W.ν _ (r • x)) (W.ν _ (r • W.toLimitGeometry.elimAux_26 o t Z))
  rw [W.toLimitGeometry.powEq_77 hvAux] at evalBd
  have low : r * idealEqLog x ^ 2 - idealEqLog x * C ≤ W.limTop _ x (W.ν (.inf v) (r • W.toLimitGeometry.elimAux_26 o t Z)) := by
    linarith [mul_le_mul_of_nonneg_left opTgt (dist_nonneg : 0 ≤ idealEqLog x)]
  have scale := hs v u r 1 x (W.toLimitGeometry.elimAux_26 o t Z) hvAux hu (by rw [inv, hd, mul_one, NNReal.coe_one])
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_left low (hvAux.2.2 v rfl).le
  rw [scale, hd, one_mul, one_smul, mul_sub, ← mul_assoc, mul_comm _ (r : ℝ), inv, natBd] at optionEquivLeftNeAeval
  linarith
theorem finEq_3 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R) {o : Fin R.n} (ho : (o : ℕ) = 0)
    {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z) (hz : 2 * (valSr.fin u).depth R < R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) :
    W.ν (.fin u) (W.toLimitGeometry.elimAux_26 o 1 (Z + coeffEqSupp u • Y)) = W.ν (.fin u) (W.toLimitGeometry.elimAux_26 o 1 Z) := by
  have step := W.distLeMul_78 o.pos hu hd o hZImpl (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, valSr.finInf, pow_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul] at step
  exact (dist_le_zero.1 step).symm
end DistGtValSubringFilterDepth
end APF.Ultralimits
end
/- P.M57678 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
private theorem locIffSubmod {σ : Type} (g : sgEquiv) (Z Z' : σ → sm16) (ω : MSS) :
    (moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, submodAux_21 g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl
private theorem submodAux_483 {σ : Type} [Fintype σ] (g : sgEquiv) (Z Z' : σ → sm16) (π : ℝ)
    (h : prodMes.real {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : saMvP (submodAux_21 g Z) Z' π := by
  unfold saMvP eventProb
  have e : {ω | ∃ α, submodAux_21 g Z α ω ≠ Z' α ω} = {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} :=
    Set.ext fun ω => (locIffSubmod g Z Z' ω).symm
  rw [e]
  exact h
theorem hZDependsOn : SubmodDependsOnCond_4 := by
  intro σ _ Z Z' I π hZImpl hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set MAI) := fun ω ω' e => funext fun α => hZImpl α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set MAI) := fun ω ω' e => funext fun α => hZ' α e
  have m := msA (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := msA (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 m
  haveI : IsProbabilityMeasure (castGtNeSec Z') := isProbabilityMeasureAux_2 m'
  obtain ⟨g, hg, hoff⟩ := ResGeo.renamingBd d d' (ε := π) fun A => by
    have := realBd (castGtNeSec Z) (castGtNeSec Z') A
    unfold castGtNeSec at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, submodAux_483 g Z Z' π hoff⟩
theorem hZLoc_2 : SubmodLocCond_5 := by
  intro σ _ Z Z' π hZImpl hZ' hπ
  obtain ⟨g, hg⟩ := realBd2 (ResGeo.Loc.prodSubms hZImpl) (ResGeo.Loc.prodSubms hZ')
  exact ⟨g, submodAux_483 g Z Z' π (hg.trans hπ)⟩
theorem hZLoc : SubmodSubgroupEquivCond_5 := by
  intro σ _ Z Z' z π π' hZImpl hZ'
  have m := msA (ResGeo.Loc.prodSubms hZImpl.1)
  have m' := msA (ResGeo.Loc.prodSubms hZ'.1)
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 m
  haveI : IsProbabilityMeasure (castGtNeSec Z') := isProbabilityMeasureAux_2 m'
  have ht : fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π + π' := by
    refine (addBd17 (castGtNeSec Z) (Measure.pi fun α => mes4 (z α)) (castGtNeSec Z')).trans ?_
    rw [absMesEq (Measure.pi fun α => mes4 (z α)) (castGtNeSec Z')]
    exact add_le_add hZImpl.2 hZ'.2
  exact hZLoc_2 Z Z' (π + π') hZImpl.1 hZ'.1 ht
theorem analyticAtLoc_2 : SubmodSizedCond := by
  intro X x π hX hx
  have analyticAtA := BddDeg.loc9 x
  have m0 := msA analyticAtA
  have gMemIdeal := msA hX.1
  haveI : IsProbabilityMeasure (prodMes.map (ResGeo.sm60 x 0)) :=
      isProbabilityMeasureAux_2 m0
  haveI : IsProbabilityMeasure (prodMes.map X) := isProbabilityMeasureAux_2 gMemIdeal
  obtain ⟨g, hg⟩ := realBd2 analyticAtA hX.1
  refine ⟨g, ?_⟩
  have ht : fderivEqAdd (prodMes.map (ResGeo.sm60 x 0)) (prodMes.map X) ≤ π := by
    refine (addBd17 _ (mes4 x) _).trans ?_
    rw [absMesEq (mes4 x) (prodMes.map X)]
    linarith [BddDeg.mesNonpos hx, hX.2]
  exact hg.trans ht
end Arithmetic.E.inrE
end
end
/- P.M77512 -/
section
namespace Arithmetic.E
theorem arithmeticElimInr : SubmodCondZSubmod :=
  arithmeticSubmodCond Arithmetic.E.inrE.unfoldMeasure
    Arithmetic.E.inrE.unfoldMeasure_2
    Arithmetic.E.inrE.locSubmod
    Arithmetic.E.inrE.locProductSubmods
    Arithmetic.E.inrE.unfoldLeTrans
    Arithmetic.E.inrE.keyMeasure
    Arithmetic.E.inrE.inlInrAbsNonneg
    Arithmetic.E.inrE.boxMeasureEq
    Arithmetic.E.inrE.derivationDetLaw
    Arithmetic.E.inrE.submodReal
    Arithmetic.E.inrE.hZDependsOn
    Arithmetic.E.inrE.hZLoc_2
    Arithmetic.E.inrE.analyticAtLoc_2
    Arithmetic.E.inrE.unfoldHQ
    Arithmetic.E.inrE.arithmeticElimInr_3
    Arithmetic.E.inrE.zModDependsOn
    Arithmetic.E.inrE.zModAddBound
    Arithmetic.E.inrE.locZMod_2
    Arithmetic.E.inrE.zModCongrF
    Arithmetic.E.inrE.polynomialZMod_2
    Arithmetic.E.inrE.hbExistsRightInv_2
    Arithmetic.E.inrE.hELoc
    Arithmetic.E.inrE.unfoldLeTrans_2
    Arithmetic.E.inrE.zUnfold
    Arithmetic.E.inrE.arithmeticElimInr_2
    Arithmetic.E.inrE.zModAddMonoidHom_3
    Arithmetic.E.inrE.hZLoc
end Arithmetic.E
end
/- P.M82282 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.L2F
open RMA
variable {L : Type*} [CRL L] {T K : L} {x : L2F L} {c : ℝ}
private theorem stepBoundAux_41 (T K : L) {a b : ℝ} (h : b ≤ a) :
    (ofLatEl T).step a ⊓ (ofLatEl K).step b ≤ (ofLatEl (T ⊔ K)).step a ⊓ (ofLatEl (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((ofLatEl T).anti h)).trans ?_)
  · simp only [stepEqBot2]
    split_ifs <;> simp
  · simp only [stepEqBot2]
    split_ifs <;> simp
theorem iInfMonoEq (T K : L) : (APF.RMA.box (ofLatEl T) (ofLatEl K)) = (APF.RMA.box (ofLatEl (T ⊔ K)) (ofLatEl (T ⊓ K))) := by
  refine xEqY7 (fun c => ?_) ?_
  · rw [stepEqIcc, stepEqIcc]
    refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
    rcases le_total (c' - a) a with h | h
    · exact le_iSup_of_le a (stepBoundAux_41 T K h)
    · refine le_iSup_of_le (c' - a) ?_
      rw [inf_comm, sup_comm T, inf_comm T, sub_sub_cancel]
      exact stepBoundAux_41 K T h
  · simp only [addE, matIdEq, RLat.val_sup_add_val_inf, le_refl]
end APF.L2F
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
theorem oneEq_61 : APF.totalRank S.SubGtCarrier = 1 :=
  tendsto_nhds_unique S.hyperfilterNeMul.tendstoGtLam4 (by simpa only [TransIsLtOne.matE7] using tendsto_const_nhds)
private theorem distEq_160 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.hySumMem y i) (S.hySumMem y' i) = dist (y i) (y' i) / S.lam i := by
  rw [hySumMem, hySumMem, RMA.distE, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
private theorem matrixEq_551 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    RMA.cPair (S.hySumMem y i) (S.hySumMem y' i) = RMA.cPair (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [hySumMem, hySumMem, mat4, matE2, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem lamEq_87 (y : ℕ → S.A.M.F) (i : ℕ) : (S.hySumMem y i).mom1 = (y i).mom1 / S.lam i := by
  rw [hySumMem, L2F.mul2, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
private theorem stepEq_64 (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.hySumMem y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [hySumMem, L2F.stepBd ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
private theorem lowIntFilterUpwards {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) ⌈(a : ℝ) * S.lam i⌉₊) :
    L2F.FilterDist R.U (S.hySumMem y) := by
  refine .lowInt (a + 1) ?_
  filter_upwards [h, S.lamBound_3] with i hi h₁
  refine ((hi.exComputableCase.smul _).mono ?_).lamE2
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith
private theorem InlH.lamGt (h : S.InlH y x.1) : L2F.FilterDist R.U (S.hySumMem y) := by
  refine .rootFilter fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, lab⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.hySumMem y', lowIntFilterUpwards lab, ?_⟩
  simp only [distEq_160]
  exact (h.tendstoGtDist rep).eventually_le_const close
theorem InlH.supEqEq_11 (h : S.InlH y x.1) : L2F.FilterDist R.U (S.hySumMem y) ∧ S.hyperfilterNeMul.mvPIffHyperfilter (S.hySumMem y) = S.supId x := by
  refine ⟨h.lamGt, dist_eq_zero.1 ?_⟩
  have lim := S.hyperfilterNeMul.tendstoGtDist h.lamGt (InlH.lamGt (S.inlCondRep x))
  simp only [distEq_160] at lim
  exact (tendsto_nhds_unique lim (h.tendstoGtDist (S.inlCondRep x))).trans (dist_self _)
theorem supEq_8 : MetricSpaceMatrixSlData S.supId := by
  refine ⟨fun x z => ?_⟩
  have lim := S.hyperfilterNeMul.tendstoGtLim (InlH.lamGt (S.inlCondRep x)) (InlH.lamGt (S.inlCondRep z))
  simp only [matrixEq_551] at lim
  exact tendsto_nhds_unique lim (InlH.tendstoGtLim (S.inlCondRep x) (S.inlCondRep z))
theorem supEqEqZero (x : S.X) : (S.supId x).mom1 = 0 := by
  have lim := S.hyperfilterNeMul.tendstoGtLim2 (InlH.lamGt (S.inlCondRep x))
  simp only [lamEq_87] at lim
  exact tendsto_nhds_unique lim (S.inlCondRep x).1.mean.tendsto_div_nhds_zero
theorem injSup : Function.Injective S.supId := fun x z h =>
  dist_eq_zero.1 (by rw [← supEq_8.distEq_32, h, dist_self])
private theorem monotoneInc (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.idlInc T ≤ S.idlInc T' :=
  S.hyperfilterNeMul.clsIffTendsto.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (relEqZero hi).symm))
theorem InlH.idealInclusionLeCls (h : S.InlH y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.idlInc (fun i => (y i).step (b i)) ≤ (S.supId x).step β := by
  rw [← h.supEqEq_11.2, S.hyperfilterNeMul.stepEqIio h.lamGt]
  refine le_iInf₂ fun c hc => monotoneInc ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.lamBound_3] with i hi h₁
  rw [stepEq_64 y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)
theorem InlH.supEqLeIdealInclusion (h : S.InlH y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.supId x).step β ≤ S.idlInc fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.supEqEq_11.2, S.hyperfilterNeMul.stepEqIio h.lamGt]
  refine (iInf₂_le c hc').trans (monotoneInc ?_)
  filter_upwards [hb.eventually_le_const hc, S.lamBound_3] with i hi h₁
  rw [stepEq_64 y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)
private theorem cLeLam_2 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.tendstoGtLam_3.atTop_mul_atTop₀ UFTopUnif.tendstoFilter).eventually_ge_atTop c
private theorem mat24.filterLeDeg (h : S.mat24 T) (h' : S.mat24 T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hC, hC', cLeLam_2 (S := S) 4] with i hi hi' four
  have main := S.d.degBd (h.word i) (h'.word i)
  have polyMvP2 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Fintype.card_unit, Nat.cast_one] at main
  linarith
theorem mat24.smEqTop (h : S.mat24 T) (h' : S.mat24 T') : S.mat24 (T ⊔ T') :=
  ⟨fun i => AGG.smsSup (h.word i) (h'.word i), (h.filterLeDeg h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (AGG.smsInf (h.word i) (h'.word i))))⟩
theorem mat24.degLeN (h : S.mat24 T) (h' : S.mat24 T') : S.mat24 (T ⊓ T') :=
  ⟨fun i => AGG.smsInf (h.word i) (h'.word i), (h.filterLeDeg h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (AGG.smsSup (h.word i) (h'.word i))))⟩
private theorem mat24.filterLeLam (h : S.mat24 T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith
theorem mat24.tendstoGtDeg (h : S.mat24 T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.rHEqSupp T)) := by
  obtain ⟨C, hC⟩ := h.filterLeLam
  refine tendstoTendstoGt R.U (C := C) ?_
  filter_upwards [hC, cLeLam_2 (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]
private theorem ceilNonposOne (U : S.A.M.Sub Unit) : BinFm.IntStep (L2F.ofLatEl U) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by simp), L2F.stepEqBot3 U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [L2F.stepEqBot2, low, high]
private theorem lamMemIcc (T : S.sa3) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ FMS.rank (T i) := CRL.padicNonneg (T i)
  have h₁ : FMS.rank (T i) ≤ 1 := (CRL.leTopNonnegLe (T i)).trans_eq (TransIsLtOne.matE7 S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩
theorem supportMonomLam (T : S.sa3) (i : ℕ) : BinFm.IntStep (S.lamAbs T i) (S.lam i) := by
  have lab := (ceilNonposOne (T i)).smul (S.lam i)
  have shift := lamMemIcc T i
  refine ⟨?_, ?_, lab.exComputableCase.high _ ?_⟩
  · simpa only [lamAbs, Int.cast_neg] using (lab.natAbsA (-⌊(S.lam i : ℝ) * FMS.rank (T i)⌋)).1
  · rw [lamAbs, L2F.natAbsEqStep, L2F.arLeftMat, L2F.zEqCone]
    split_ifs
    · exact L2F.constEqTop2 (by linarith [shift.2])
    · exact L2F.stepEqTop _ (div_nonpos_of_nonpos_of_nonneg (by linarith [shift.2]) (NNReal.coe_nonneg _))
  · push_cast
    linarith [shift.1]
private theorem fractEq_2 (T : S.sa3) (i : ℕ) : (S.lamAbs T i).mom1 = Int.fract (S.lam i * FMS.rank (T i)) := by
  rw [lamAbs, L2F.natAbsEqAdd, L2F.mul2, L2F.matIdEq, TransIsLtOne.matE7, Int.fract, FMS.subCardEq,
    NNReal.coe_natCast]
  ring
private theorem lamEq_47 (T : S.sa3) (i : ℕ) : S.d.D (S.lamAbs T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [lamAbs, S.d.natAbsEqMul2, S.d.degE, NNReal.coe_natCast, mul_neg]
private theorem mat24.wordSmul (h : S.mat24 T) : S.IntLog (S.lamAbs T) := by
  refine ⟨fun i => ((AGG.IsFinGenerated.adjTop (h.word i)).smul _).natAbsA _, ⟨S.lam, supportMonomLam T, TransIsLtOne.lamEqFilter S⟩,
    TransIsLtOne.fEqFilter S (TransIsLtOne.tendstoGtLam_5 S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [fractEq_2, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.filterLeLam
    refine .of_bound C ?_
    filter_upwards [hC, TransIsLtOne.lamPos S] with i hi pos
    rw [lamEq_47, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)
theorem mat24.inlCond_3 (h : S.mat24 T) : S.InlH (S.lamAbs T) (S.isAlgIsRing T).1 := by
  obtain ⟨w, hw⟩ := h.wordSmul.idealBd2 ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (supportMonomLam T i).exComputableCase.filterLeB (Nat.cast_nonneg _) (TransIsLtOne.matE7 S.A).le⟩
  have bdd : w ∈ S.lam5 1 := ⟨_, hw, .of_forall fun i => by simpa using supportMonomLam T i⟩
  have ex : ∃ x : S.X, S.InlH (S.lamAbs T) x.1 := ⟨⟨w, lam5.powDvdIdeal bdd⟩, hw⟩
  rw [isAlgIsRing, dite_eq_left ex]
  exact ex.choose_spec
theorem mat24.negCongrEq (h : S.mat24 T) : S.ht (S.lamAbs T) = -S.rHEqSupp T := by
  refine subEqZeroAbsNonposIffGt (h.tendstoGtDeg.neg.congr' ?_)
  filter_upwards [S.lamBound_3] with i h₁
  rw [lamEq_47, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]
theorem mat24.inlCondTransEqLe (h : S.mat24 T) : S.D (S.isAlgIsRing T) ≤ -S.rHEqSupp T := (S.csInfLeInlCondLe h.inlCond_3).trans_eq h.negCongrEq
private theorem natAbsEq_27 (T : S.sa3) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.hySumMem (S.lamAbs T) i =
    (L2F.ofLatEl (T i)).shift (-(((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine L2F.ext (funext fun a => ?_)
  rw [stepEq_64 _ hi, lamAbs, L2F.natAbsEqStep, L2F.natAbsEqStep, L2F.stepBd ne, NNReal.coe_natCast]
  congr 1
  field_simp
private theorem tendstoGtLam_29 (T : S.sa3) : Tendsto (fun i => ((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (val (S.idlInc T))) := by
  have small := TransIsLtOne.tendstoGtLam_5 S (f := fun i => Int.fract (S.lam i * FMS.rank (T i))) (c := 1)
    (.of_forall fun i => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)
  have lim := (S.hyperfilterNeMul.tendstoGtTop8 T).sub small
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.lamBound_3] with i h₁
  rw [Int.fract, FMS.subCardEq]
  field_simp
  ring
theorem mat24.supEqEqIdealInclusion (h : S.mat24 T) : S.supId (S.isAlgIsRing T) = (L2F.ofLatEl (S.idlInc T)).negShift := by
  rw [← h.inlCond_3.supEqEq_11.2, S.hyperfilterNeMul.limsupMonoEq (S.lamBound_3.mono fun _ => natAbsEq_27 T),
    (S.hyperfilterNeMul.natAbsEq_18 (S.hyperfilterNeMul.cls3 T).1 (tendstoGtLam_29 T).neg).2, (S.hyperfilterNeMul.cls3 T).2, L2F.negShift,
    L2F.matIdEq]
theorem mat24.matrixEq_370 (h : S.mat24 T) (x : S.X) : MetricCone.matA (S.isAlgIsRing T) x = RMA.cPair (L2F.ofLatEl (S.idlInc T)) (S.supId x) := by
  rw [← supEq_8.matA, h.supEqEqIdealInclusion, L2F.negShift, L2F.mat33, supEqEqZero, mul_zero, add_zero]
theorem mat24.distLeIdealInclusion (h : S.mat24 T) (h' : S.mat24 T') : dist (S.isAlgIsRing T) (S.isAlgIsRing T') ^ 2 ≤ rkDist (S.idlInc T) (S.idlInc T') := by
  rw [← supEq_8.distEq_32, h.supEqEqIdealInclusion, h'.supEqEqIdealInclusion, ← L2F.dist19]
  exact pow_le_pow_left₀ dist_nonneg (L2F.distBd2 oneEq_61 _ _) 2
private theorem addEqNegAddRevEq {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
theorem mat24.supEqBoxEq (h : S.mat24 T) (h' : S.mat24 T') :
    ((APF.Ultralimits.MetricCone.box (S.isAlgIsRing T) (S.isAlgIsRing T')) : S.X) = (APF.Ultralimits.MetricCone.box (S.isAlgIsRing (T ⊔ T')) (S.isAlgIsRing (T ⊓ T'))) := by
  refine injSup ?_
  rw [supEq_8.box, supEq_8.box, h.supEqEqIdealInclusion, h'.supEqEqIdealInclusion, (h.smEqTop h').supEqEqIdealInclusion, (h.degLeN h').supEqEqIdealInclusion, addEqNegAddRevEq, addEqNegAddRevEq,
    S.idealInc, S.idealInc2, L2F.iInfMonoEq]
end IndepH
end APF.Ultralimits
end
end
/- P.M69696 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.InfLeSupIsLat
open RMA
section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}
private theorem iocBound_15 (hY : NumRk10.AntiTopInfLeRightLe r Y) (hZImpl : NumRk10.AntiTopInfLeRightLe r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumRk10.conv r Y Z i) := by
  have total : ∀ a b, a ∈ Set.range Y ∪ Set.range Z → b ∈ Set.range Y ∪ Set.range Z → a ≤ b ∨ b ≤ a := by
    rintro _ _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (le_total j i).imp (fun h => hY.anti h) fun h => hY.anti h
    · exact hc i j
    · exact (hc j i).symm
    · exact (le_total j i).imp (fun h => hZImpl.anti h) fun h => hZImpl.anti h
  have main := NumRk10.iocBd hY hZImpl (q := 2 * r) Nat.lt_two_pow_self.le h0
    (fun a => a ∈ Set.range Y ∪ Set.range Z) (fun j => ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) χ h₀ 0 fun a b ha hb => ?_
  · simpa only [mul_zero, sub_zero] using main
  · rcases total a b ha hb with h | h
    · rwa [sup_of_le_right h]
    · rwa [sup_of_le_left h]
  · rcases total a b ha hb with h | h
    · rwa [inf_of_le_left h]
    · rwa [inf_of_le_right h]
  · rcases total a b ha hb with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, sub_zero, add_comm]
    · rw [sup_of_le_left h, inf_of_le_right h, sub_zero]
private theorem iocEq_20 (hY : NumRk10.AntiTopInfLeRightLe r Y) (hZImpl : NumRk10.AntiTopInfLeRightLe r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumRk10.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  refine le_antisymm ?_ (iocBound_15 hY hZImpl h0 hc χ h₀)
  have neg := iocBound_15 hY hZImpl h0 hc (fun a => -χ a) (by rw [h₀, neg_zero])
  simpa only [← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] using neg
end Order
section OneMod
variable {K : Type} [Field K] {M : FMS.{0} K} {y y' : M.F} {ρ ρ' : ℕ}
private theorem iocEq_21 (h : BinFm.IntStep y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : Finset.Ioc (-((ρ + (k + 1) : ℕ) : ℤ)) (ρ + (k + 1) : ℕ) = insert (-((ρ + k : ℕ) : ℤ))
        (insert (((ρ + k : ℕ) : ℤ) + 1) (Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk := h.mono (Nat.le_add_right ρ k)
    rw [split, Finset.sum_insert (by simp only [Finset.mem_Ioc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Int.cast_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, hk.2.1, hk.2.2]
    push_cast
    ring
theorem iocEq_11 (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((APF.RMA.box y y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  have my := suppMonomialIff.2 (h.mono (Nat.le_add_right ρ ρ'))
  have hMsE := suppMonomialIff.2 (h'.mono (Nat.le_add_left ρ' ρ))
  have floor : ⌊((ρ + ρ' : ℕ) : ℝ) / 1⌋₊ = ρ + ρ' := by rw [div_one, Nat.floor_natCast]
  obtain ⟨hY, top⟩ := my.stepEqTop3 one_pos floor.le
  obtain ⟨hZImpl, top'⟩ := hMsE.stepEqTop3 one_pos floor.le
  have merge := iocEq_20 hY hZImpl (top.trans top'.symm) (fun i j => hc _ _) (fun U => φ U - φ ⊥) (sub_self _)
  have conv := fun i => my.stepEqIcc one_pos hMsE i
  simp only [floor] at conv
  simp only [NumRk10.conv, ← conv] at merge
  have wide := iocEq_21 h φ ρ'
  have hIocEqEq_4 := iocEq_21 h' φ ρ
  have hIocEqEq_3 := iocEq_21 (h.box h') φ (ρ + ρ')
  rw [add_comm ρ' ρ] at hIocEqEq_4
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat] at hIocEqEq_3
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc,
    nsmul_eq_mul, wide, hIocEqEq_4, hIocEqEq_3] at merge
  have count : (2 * ((ρ + ρ' : ℕ) : ℤ) - -(2 * ((ρ + ρ' : ℕ) : ℤ))).toNat =
      2 * (((ρ + ρ' : ℕ) : ℤ) - -((ρ + ρ' : ℕ) : ℤ)).toNat := by omega
  rw [count, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add (R := ℝ)] at merge
  linarith
end OneMod
section BdH
variable {L : Type*} [CRL L] {y y' w w' : L2F L}
def Step5 (w y : L2F L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b
theorem Step5.stepCond_7 (h : Step5 w y) (h' : Step5 w' y') (hc : StepCond_4 y y') : StepCond_4 w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'
theorem Step5.natAbsA (h : Step5 w y) (c : ℝ) : Step5 (w.shift c) y := fun a => h (a - c)
theorem stepCond_21 (y : L2F L) (a : ℝ≥0) : Step5 (y.truncate a) y := fun b => by
  rw [L2F.stepE]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]
theorem stepCond_11 (y : L2F L) (t : ℝ≥0) : Step5 (t • y) y := fun b => by
  rw [L2F.arLeftMat, L2F.zEqCone, L2F.constEqBot]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]
theorem stepCond_14 {U U' : L} (h : U' ≤ U) : StepCond_4 (L2F.ofLatEl U) (L2F.ofLatEl U') := fun a b => by
  rw [L2F.stepEqBot2, L2F.stepEqBot2]
  split_ifs <;> simp [h]
end BdH
section HyperbolicPoints
variable {A : AGG} (d : ArakDeg A) {y y' : A.M.F} {ρ ρ' : ℕ}
private theorem iocEq_5 (xEqZero : A.IsFinGenerated y) (h : BinFm.IntStep y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.trivE, d.trivEqDeg] using d.ioc2 (AGG.CharZeroInj.triv A) xEqZero h
theorem addBound_47 (xEqZero : A.IsFinGenerated y) (closeA : A.IsFinGenerated y') (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') :
    d.D (APF.RMA.box y y') = d.D y + d.D y' := by
  rw [iocEq_5 d (xEqZero.box closeA) (h.box h'), iocEq_5 d xEqZero h, iocEq_5 d closeA h', iocEq_11 h h' hc, neg_add]
theorem logBoundEq_4 (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.logBd16 (APF.RMA.box y y') z (ρ + ρ') r t = d.logBd16 y z ρ r t + d.logBd16 y' z ρ' r t :=
  iocEq_11 h h' hc fun U =>
    d.suppGtLog (AGG.sub37 z r) (mat110 t r) U - FMS.rank U * (z.mom1 * Real.log |(t : ℝ)|)
theorem scalarColumnImageEq_10 (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) : A.scalarIm ℓ (L2F.ofLatEl U) (L2F.ofLatEl U') = A.locJoinDefect ℓ U U' := by
  have m := suppMonomialIff.2 (ceilNonposOne U)
  have m' := suppMonomialIff.2 (ceilNonposOne U')
  have levels : Finset.Ioc (-(2 * (1 : ℕ) : ℤ)) (2 * (1 : ℕ)) = {-1, 0, 1, 2} := by decide
  have hIccEq_5 : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [AGG.scalarEqIoc ℓ one_pos m m']
  simp only [m.stepEqIcc one_pos m', div_one, Nat.floor_natCast, levels, hIccEq_5]
  norm_num [L2F.stepEqBot2, AGG.subEqBot, AGG.locJoinDefect]
  rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, (A.pl ℓ).T.rel_eq_zero_of_le (le_sup_of_le_right le_sup_left),
    (A.pl ℓ).T.rel_eq_zero_of_le le_rfl, sup_comm U', sup_comm (A.realize ℓ U')]
  simp only [ENNReal.toReal_zero, zero_add, add_zero]
theorem primesLogEqDeg {U U' : A.M.Sub Unit} (h : A.StepGen U) (h' : A.StepGen U') (t : ℝ≥0) (c c' : ℝ) :
    d.primesLog ((t • L2F.ofLatEl U).shift c) ((t • L2F.ofLatEl U').shift c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U') := by
  have box : (APF.RMA.box ((t • L2F.ofLatEl U).shift c) ((t • L2F.ofLatEl U').shift c')) =
      (t • (APF.RMA.box (L2F.ofLatEl (U ⊔ U')) (L2F.ofLatEl (U ⊓ U')))).shift (c' + c) := by
    rw [L2F.natAbsE2, boxMidEqL, L2F.natAbsE2, boxMidEqL, L2F.natAbsE, ← boxE, L2F.iInfMonoEq]
  have chain := addBound_47 d (AGG.IsFinGenerated.adjTop (h.sup h')) (AGG.IsFinGenerated.adjTop (h.inf h')) (ceilNonposOne _) (ceilNonposOne _)
    (stepCond_14 inf_le_sup)
  simp only [ArakDeg.primesLog, box, d.natAbsEqMul2, chain, d.degE, AGG.scalarColumnImageEq_6, AGG.scalarColumnImageEq_5, scalarColumnImageEq_10,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring
theorem distBd29 (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y ρ) (a : ℝ≥0) : ∃ w, A.IsFinGenerated w ∧ d.D w ≤ d.D y ∧
    dist w (y.truncate a).negShift ≤ 2 ∧ BinFm.IntStep w (2 * ⌈(a : ℝ)⌉₊) ∧ Step5 w y := by
  have hm := TransIsLtOne.matE7 A
  set n := ⌈(a : ℝ)⌉₊
  set m := (y.truncate n).mom1
  have mean : |m| ≤ n := TransIsLtOne.subZeroLattice hm (L2F.lowEqLeft y n) (Nat.cast_nonneg n)
  have low : -(n : ℤ) ≤ ⌈-m⌉ := by
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2, Int.le_ceil (-m)])
  have high : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.truncate n).shift (⌈-m⌉ : ℤ), (xEqZero.inlLeDist n).natAbsA _, (TransIsLtOne.natAbs5 d _ _).trans_le (d.negLeNegMonoLe xEqZero n),
    ?_, ((TransIsLtOne.lowCeilLe hy n).natAbsA _).mono (by omega), (stepCond_21 y n).natAbsA _⟩
  have shift : dist ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).negShift ≤ 1 := by
    have e : (y.truncate n).shift (⌈-m⌉ : ℤ) = (y.truncate n).negShift.shift (⌈-m⌉ + m) := by
      rw [L2F.negShift, L2F.natAbsE]
      congr 1
      ring
    rw [e, L2F.dist14 hm, abs_le]
    constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
  have level : dist (y.truncate n).negShift (y.truncate a).negShift ≤ 1 := by
    refine (L2F.distBd2 hm _ _).trans ((TransIsLtOne.distLeSub hm y n a).trans ?_)
    rw [NNReal.coe_natCast, abs_le]
    constructor <;> linarith [Nat.le_ceil (a : ℝ), Nat.ceil_lt_add_one a.coe_nonneg]
  linarith [dist_triangle ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).negShift (y.truncate a).negShift]
end HyperbolicPoints
end APF.Ultralimits.InfLeSupIsLat
end
end
/- P.M22195 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
theorem iocEq_10 {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ')
    (hc : StepCond_4 y y') (φ : S.A.M.Sub Unit → ℝ) :
    BinFm.IntStep (APF.RMA.box y y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((APF.RMA.box y y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) :=
  ⟨h.box h', InfLeSupIsLat.iocEq_11 h h' hc φ⟩
theorem InlH.addEq_210 (h : S.InlH y x.1) (h' : S.InlH y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) : S.ht (fun i => (APF.RMA.box (y i) (y' i))) = S.ht y + S.ht y' := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨ρ', lab', -⟩ := h'.1.range
  refine subEqZeroAbsNonposIffGt (((IntLog.tendstoBound_3 h.1).1.add (IntLog.tendstoBound_3 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsLat.addBound_47 S.d (h.1.fin i) (h'.1.fin i) (lab i) (lab' i) hi, add_div]
private theorem InlH.distBd29 (h : S.InlH y x.1) (a : ℕ) : ∃ w, S.InlH w (S.inlLeDist a x).1 ∧
    (∀ i, BinFm.IntStep (w i) (2 * a * S.lam i)) ∧ ∀ i, InfLeSupIsLat.Step5 (w i) (y i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨v, hvAux, le, close, -⟩ := InlH.inlLeDist h a
  choose w fin hD opTgt int steps using fun i => InfLeSupIsLat.distBd29 S.d (h.1.fin i) (lab i) (a * S.lam i)
  have isIntIff : ∀ i, BinFm.IntStep (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (OfBoundTransIsLittleOTheory.cBound_12 hvAux fin isIntIff ?_ (TransIsLtOne.tendstoGtLam_5 S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, isIntIff, steps⟩
  · simpa only [Nat.cast_mul] using (TransIsLtOne.lamEqFilter S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).truncate (a * S.lam i)).negShift, close i, opTgt i]
  · filter_upwards [(IntLog.tendstoBound_3 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), TransIsLtOne.lamPos S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi
private theorem tendstoGtLam_30 {w : ℕ → S.A.M.F} (h : S.InlH y x.1) (hw : S.InlH w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, BinFm.IntStep (y i) (ρ i)) (isIntIff : ∀ i, BinFm.IntStep (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.indepCond x z)) := by
  have ok : (P₀ R).SrLam R := valuationSubringEqOne.1
  have lim := (S.infAux_3 ok).logBd16 x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, isIntIff i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.logPos_7] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm
private theorem addEq_452 (h : S.InlH y x.1) (h' : S.InlH y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.indepCond (APF.Ultralimits.MetricCone.box (S.inlLeDist a x) (S.inlLeDist a x')) (S.inlLeDist a z) =
      S.indepCond (S.inlLeDist a x) (S.inlLeDist a z) + S.indepCond (S.inlLeDist a x') (S.inlLeDist a z) := by
  obtain ⟨v, hvAux, int, steps⟩ := h.distBd29 a
  obtain ⟨v', hv', isIntIff, steps'⟩ := h'.distBd29 a
  obtain ⟨w, hw, hDistBound_29, -⟩ := (S.inlCondRep z).distBd29 a
  have mulReal : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have fueterPolyaConjectureStatement := tendstoGtLam_30 (x := (APF.Ultralimits.MetricCone.box (S.inlLeDist a x) (S.inlLeDist a x'))) (hvAux.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (isIntIff i)) hDistBound_29 (fun i => le_of_eq (by ring)) mulReal
  refine tendsto_nhds_unique fueterPolyaConjectureStatement (((tendstoGtLam_30 hvAux hw int hDistBound_29 mulReal mulReal).add
    (tendstoGtLam_30 hv' hw isIntIff hDistBound_29 mulReal mulReal)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsLat.logBoundEq_4 S.d (int i) (isIntIff i) ((steps i).stepCond_7 (steps' i) hi), add_div]
theorem InlH.addEq_196 (h : S.InlH y x.1) (h' : S.InlH y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) (z : S.X) : S.indepCond (APF.Ultralimits.MetricCone.box x x') z = S.indepCond x z + S.indepCond x' z := by
  have bGt := S.bGt (valuationSubringEqOne (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.inlLeDist a x) atTop (𝓝 x) := fun x =>
    (S.tendstoGtAtTop_11 x).comp tendsto_natCast_atTop_atTop
  have point := (bGt.continuousAux_27.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => (APF.Ultralimits.MetricCone.box (S.inlLeDist a x) (S.inlLeDist a x'))) atTop (𝓝 (APF.Ultralimits.MetricCone.box x x')) :=
    (MetricCone.contGt.tendsto (x, x')).comp (f := fun a : ℕ => (S.inlLeDist a x, S.inlLeDist a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (bGt.tendstoGtLam_9 box point)
    (((bGt.tendstoGtLam_9 (clip x) point).add (bGt.tendstoGtLam_9 (clip x') point)).congr fun a =>
      (addEq_452 h h' hc z a).symm)
private theorem primesNonneg (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
private theorem oneLeLam_4 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.lamBound_22.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2
theorem mat24.tendstoGtPrimes (h : S.mat24 T) (h' : S.mat24 T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter ℕ)
    (𝓝 (S.withZeroMultiplicative T T')) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine tendstoTendstoGt R.U (C := C + C' + 4) ?_
  filter_upwards [hC, hC', oneLeLam_4 (S := S)] with i hi hi' one
  have sup := S.d.degBd (h.word i) (h'.word i)
  rw [Fintype.card_unit, Nat.cast_one] at sup
  rw [abs_of_nonneg (div_nonneg (primesNonneg _ _) (by linarith)), div_le_iff₀ (by linarith)]
  linarith [S.d.nonpos _ ((h.word i).sup (h'.word i)), S.d.nonpos _ ((h.word i).inf (h'.word i))]
theorem mat24.valueNonneg_75 (h : S.mat24 T) (h' : S.mat24 T') : 0 ≤ S.withZeroMultiplicative T T' :=
  ge_of_tendsto (h.tendstoGtPrimes h') ((oneLeLam_4 (S := S)).mono fun _ one =>
    div_nonneg (primesNonneg _ _) (by linarith))
private theorem mat24.tendstoGtLam_26 (h : S.mat24 T) (h' : S.mat24 T') :
    Tendsto (fun i => S.d.primesLog (S.lamAbs T i) (S.lamAbs T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.rHEqSupp (T ⊔ T') + S.rHEqSupp (T ⊓ T') - S.rHEqSupp T - S.rHEqSupp T' - S.withZeroMultiplicative T T')) := by
  refine ((((((h.smEqTop h').tendstoGtDeg.add (h.degLeN h').tendstoGtDeg).sub h.tendstoGtDeg).sub h'.tendstoGtDeg).sub
    (h.tendstoGtPrimes h'))).congr' ?_
  filter_upwards [S.lamBound_3] with i one
  rw [lamAbs, lamAbs, InfLeSupIsLat.primesLogEqDeg S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc,
    mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]
private theorem natAbsAux_12 (le : T' ≤ T) (i : ℕ) : StepCond_4 (S.lamAbs T i) (S.lamAbs T' i) :=
  ((InfLeSupIsLat.stepCond_11 _ _).natAbsA _).stepCond_7 ((InfLeSupIsLat.stepCond_11 _ _).natAbsA _) (InfLeSupIsLat.stepCond_14 (le i))
theorem mat24.addBound_204 (h : S.mat24 T) (h' : S.mat24 T') (z : S.X) :
    S.matrixPowerSeries z T + S.matrixPowerSeries z T' + S.withZeroMultiplicative T T' ≤ S.matrixPowerSeries z (T ⊔ T') + S.matrixPowerSeries z (T ⊓ T') := by
  have col := depthLeE (c := 1) valuationSubringEqOne.1 rfl (S.valLePow3.ν (P₀ R) z) h.inlCond_3 h'.inlCond_3
    (fun i => (one_mul (S.lam i)).symm ▸ supportMonomLam T i) (fun i => (one_mul (S.lam i)).symm ▸ supportMonomLam T' i)
    (.of_forall fun _ => le_rfl) (h.tendstoGtLam_26 h')
  rw [valuationSubringEqOne.2, one_mul, h.supEqBoxEq h'] at col
  have chain := (h.smEqTop h').inlCond_3.addEq_196 (h.degLeN h').inlCond_3 (.of_forall (natAbsAux_12 inf_le_sup)) z
  change S.indepCond _ z + S.indepCond _ z - S.indepCond _ z ≤ _ at col
  simp only [matrixPowerSeries]
  linarith
theorem evalIff (S : IndepH R) : S.valLePow3.UFRep := by
  intro u u' ξ finIdx x z hu hu' e
  have size : R.logLeRk2 (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact valuationSubringEqOne.2
  have mvP4 : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (valSr.inf u).SrLam R → (𝔡 : ℝ) = (valSr.inf u).depth R →
      (valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (ξ • z)) =
        S.infLog (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu hFractionalIdealDistinct_2 => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (hFractionalIdealDistinct_2 ▸ hu.2.2 u rfl)).ne'
    rw [S.valuationSubringEq_3 (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) valuationSubringEqOne.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← hFractionalIdealDistinct_2, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ,
      inv_mul_cancel_left₀ ne]
  lift (valSr.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 hFractionalIdealDistinct_2
  lift (valSr.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with liftValSubring_2 liftValSubring
  rw [hFractionalIdealDistinct_2, liftValSubring]
  refine (mvP4 ξ 𝔡 hu hFractionalIdealDistinct_2).trans (Eq.trans ?_ (mvP4 finIdx liftValSubring_2 hu' liftValSubring).symm)
  rw [show ξ * 𝔡 = finIdx * liftValSubring_2 by exact_mod_cast e]
end IndepH
end APF.Ultralimits
end
end
/- P.M10802 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {u : ℕ → ℕ} {g : ℝ}
section Index
variable {m : ℕ} {φ : ℝ} {U U' hGt_10 : S.A.M.Sub Unit}
private theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring
private theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)
private theorem factorizationNonneg (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)
theorem valueNonneg_193 : 0 ≤ S.logRel m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
theorem logBound_177 (hφ : 0 ≤ φ) : S.logRel m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [logEq_13]
  exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'
theorem addBound_390 (hφ : 0 ≤ φ) : S.logRel m φ U hGt_10 ≤ S.logRel m φ U U' + S.logRel m φ U' hGt_10 := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10
theorem logBound_314 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') : S.logRel m φ (U ⊔ U') hGt_10 ≤
    S.logRel m φ U hGt_10 + S.logRel m φ U' hGt_10 + ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd76 ℓ S.d (factorizationNonneg hφ ℓ) h h' hGt_10
theorem logBound_276 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') : S.logRel m φ hGt_10 (U ⊓ U') ≤
    S.logRel m φ hGt_10 U + S.logRel m φ hGt_10 U' + ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd75 ℓ S.d (factorizationNonneg hφ ℓ) h h' hGt_10
theorem logBound_330 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') :
    Real.log m * φ * rel U U' - S.logRel m φ U U' ≤ ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', logEq_13]
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.relLeAdd ℓ S.d (factorizationNonneg hφ ℓ) h h'
private theorem logNonneg_37 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
theorem logLePrimes_2 (h : S.A.StepGen U) (h' : S.A.StepGen U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.locJoinDefect ℓ U U' ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  (AddNeTopLeAdd.summGtLog3 S.d h h').sum_le_tsum s fun ℓ _ => logNonneg_37 ℓ
private theorem logLePrimes_4 (h : S.A.StepGen U) (h' : S.A.StepGen U') {ι : Type} [Fintype ι] {m : ι → ℕ} {φ : ι → ℝ}
    (hφ : ∀ f, 0 ≤ φ f) (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.logRel (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  classical
  have disjointSpan : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => valEqZero7 (m f) := fun f _ f' _ ne =>
    Finset.disjoint_left.2 fun ℓ hℓ hDecEq => Finset.disjoint_left.1 (hm ne).disjoint_primeFactors
      (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 hDecEq)
  refine (Finset.sum_le_sum fun f _ => logBound_330 (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion disjointSpan]
  exact logLePrimes_2 h h' _
end Index
private theorem lamMulJPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.lamBound_22.mono fun _ h => mul_pos (zero_lt_one.trans_le h.1) (zero_lt_one.trans_le h.2)
private theorem lamNonneg_7 (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i := mul_nonneg hg (Nat.cast_nonneg _)
private theorem aBound_8 {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' <| by
    filter_upwards [le, S.lamMulJPos] with i hi pos using div_le_div_of_nonneg_right hi pos.le
private theorem tendstoGtLog3 (hu : (valSr.fin u).SrLam R) (g : ℝ) (T T' : S.sa3) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T'))) := by
  refine ((hu.tendstoGtLog.mul_const g).mul (S.hyperfilterNeMul.tendstoGtRel T T')).congr' ?_
  filter_upwards [S.lamBound_22] with i ⟨h₁, h₂⟩
  simp only [valSr.u]
  field_simp
theorem tendstoGtLam_21 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' : S.sa3) : Tendsto
    (fun i => S.logRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.lengthA u g T T')) := by
  refine tendstoTendstoGt R.U (C := (valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T') + 1) ?_
  filter_upwards [(tendstoGtLog3 hu g T T').eventually_le_const (lt_add_one _), S.lamMulJPos] with i hi pos
  rw [abs_of_nonneg (div_nonneg valueNonneg_193 pos.le)]
  exact (div_le_div_of_nonneg_right (logBound_177 (lamNonneg_7 hg i)) pos.le).trans hi
theorem finBd (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' : S.sa3) :
    S.lengthA u g T T' ≤ (valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T') :=
  aBound_8 (tendstoGtLam_21 hu hg T T') (tendstoGtLog3 hu g T T') (.of_forall fun i => logBound_177 (lamNonneg_7 hg i))
theorem tBound_2 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' T'' : S.sa3) :
    S.lengthA u g T T'' ≤ S.lengthA u g T T' + S.lengthA u g T' T'' :=
  aBound_8 (tendstoGtLam_21 hu hg T T'')
    (((tendstoGtLam_21 hu hg T T').add (tendstoGtLam_21 hu hg T' T'')).congr fun _ => (add_div _ _ _).symm)
    (.of_forall fun i => addBound_390 (lamNonneg_7 hg i))
theorem keyBdEq (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) {V V' : S.sa3} (e : S.idlInc T = S.idlInc V) (e' : S.idlInc T' = S.idlInc V') :
    S.lengthA u g T T' = S.lengthA u g V V' := by
  have key : ∀ {T T' V V' : S.sa3}, S.idlInc T = S.idlInc V → S.idlInc T' = S.idlInc V' → S.lengthA u g T T' ≤ S.lengthA u g V V' :=
    fun {T T' V V'} e e' => by
      have h₁ := finBd hu hg T V
      have h₂ := finBd hu hg V' T'
      rw [relEqZero e.le, mul_zero] at h₁
      rw [relEqZero e'.ge, mul_zero] at h₂
      linarith [tBound_2 hu hg T V T', tBound_2 hu hg V V' T']
  exact (key e e').antisymm (key e.symm e'.symm)
theorem mat24.addBound_115 (h : S.mat24 T) (h' : S.mat24 T') (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V : S.sa3) :
    S.lengthA u g (T ⊔ T') V ≤ S.lengthA u g T V + S.lengthA u g T' V + S.withZeroMultiplicative T T' :=
  aBound_8 (tendstoGtLam_21 hu hg (T ⊔ T') V)
    ((((tendstoGtLam_21 hu hg T V).add (tendstoGtLam_21 hu hg T' V)).add (h.tendstoGtPrimes h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (logBound_314 (lamNonneg_7 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (logLePrimes_2 (h.word i) (h'.word i) _)))
theorem mat24.addBound_124 (h : S.mat24 T) (h' : S.mat24 T') (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V : S.sa3) :
    S.lengthA u g V (T ⊓ T') ≤ S.lengthA u g V T + S.lengthA u g V T' + S.withZeroMultiplicative T T' :=
  aBound_8 (tendstoGtLam_21 hu hg V (T ⊓ T'))
    ((((tendstoGtLam_21 hu hg V T).add (tendstoGtLam_21 hu hg V T')).add (h.tendstoGtPrimes h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (logBound_276 (lamNonneg_7 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (logLePrimes_2 (h.word i) (h'.word i) _)))
theorem mat24.finBound_3 (h : S.mat24 T) (h' : S.mat24 T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) :
    ∑ f, ((valSr.fin (u f)).depth R * g f * rel (S.idlInc T) (S.idlInc T') - S.lengthA (u f) (g f) T T') ≤ S.withZeroMultiplicative T T' := by
  have coprime : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun f f' => Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => eventually_all.2 fun ne => hd ne
  have lim := tendsto_finsetSum Finset.univ fun f _ =>
    (tendstoGtLog3 (hu f).1 (g f) T T').sub (tendstoGtLam_21 (hu f).1 (hu f).2 T T')
  simp only [← sub_div, ← Finset.sum_div] at lim
  exact aBound_8 lim (h.tendstoGtPrimes h') (coprime.mono fun i hi =>
    logLePrimes_4 (h.word i) (h'.word i) (fun f => lamNonneg_7 (hu f).2 i) hi)
end IndepH
end APF.Ultralimits
end
end
/- P.M60367 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {w w' Θ : S.X}
theorem mat24.valueNonpos_14 (h : S.mat24 T) (hz : S.valLePow3.Top (P₀ R) z) : S.matrixPowerSeries z T ≤ 0 := by
  have h₁ : S.indepCond (S.isAlgIsRing T) z ≤ S.D (S.isAlgIsRing T) := hz _
  have h₂ := h.inlCondTransEqLe
  rw [matrixPowerSeries]
  linarith
theorem valPrimes.valuationPrimesEqZero (hz : S.valLePow3.Top (P₀ R) z) (h : S.valPrimes z T) (h' : S.valPrimes z T') :
    S.valPrimes z (T ⊔ T') ∧ S.valPrimes z (T ⊓ T') ∧ S.withZeroMultiplicative T T' = 0 := by
  have h₁ := h.1.addBound_204 h'.1 z
  have h₂ := (h.1.smEqTop h'.1).valueNonpos_14 hz
  have h₃ := (h.1.degLeN h'.1).valueNonpos_14 hz
  have h₄ := h.1.valueNonneg_75 h'.1
  rw [h.2, h'.2] at h₁
  exact ⟨⟨h.1.smEqTop h'.1, by linarith⟩, ⟨h.1.degLeN h'.1, by linarith⟩, by linarith⟩
theorem valuationPrimesIff (e : S.valLePow3.ν (P₀ R) w = S.valLePow3.ν (P₀ R) w') : S.valPrimes w T ↔ S.valPrimes w' T := by
  unfold valPrimes matrixPowerSeries indepCond
  rw [e]
theorem relBound_45 (hw : S.valLePow3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricCone.matA w Θ)
    (r : S.valLePow3.SmMat3 (P₀ R) w Θ) (r' : S.valLePow3.SmMat3 (P₀ R) w' Θ) (e : ((APF.Ultralimits.MetricCone.box w' Θ) : S.X) = (APF.Ultralimits.MetricCone.box w Θ)) (h : S.valPrimes w' T)
    (h' : S.valPrimes w T') {c₀ c₁ : ℝ} (lo : S.idlInc T ≤ (S.supId Θ).step c₀)
    (hi' : (S.idlInc T ⊔ S.idlInc T') ⊓ (S.supId Θ).step c₁ ≤ S.idlInc T') :
    S.withZeroMultiplicative T T' ≤ (c₁ - c₀) * rel (S.idlInc T) (S.idlInc T') := by
  have up : ∀ {V : S.sa3}, S.mat24 V → S.matrixPowerSeries (APF.Ultralimits.MetricCone.box w Θ) V ≤ RMA.cPair (L2F.ofLatEl (S.idlInc V)) (S.supId Θ) := fun {V} hV => by
    have h₁ : S.indepCond (S.isAlgIsRing V) (APF.Ultralimits.MetricCone.box w Θ) ≤ S.D (S.isAlgIsRing V) + MetricCone.matA (S.isAlgIsRing V) Θ :=
      hw.logLeRk3 valuationSubringEqOne.1 valuationSubringEqOne.2 hD hi (S.isAlgIsRing V)
    have h₂ := hV.inlCondTransEqLe
    rw [matrixPowerSeries, ← hV.matrixEq_370]
    linarith
  have low : ∀ {v : S.X} {V : S.sa3}, S.valLePow3.SmMat3 (P₀ R) v Θ → S.valPrimes v V →
      RMA.cPair (L2F.ofLatEl (S.idlInc V)) (S.supId Θ) ≤ S.matrixPowerSeries (APF.Ultralimits.MetricCone.box v Θ) V := fun {v V} hr hV => by
    have h₁ : S.indepCond (S.isAlgIsRing V) v + MetricCone.matA (S.isAlgIsRing V) Θ ≤ S.indepCond (S.isAlgIsRing V) (APF.Ultralimits.MetricCone.box v Θ) := hr _
    have h₂ := hV.2
    rw [matrixPowerSeries] at h₂ ⊢
    rw [← hV.1.matrixEq_370]
    linarith
  have h₁ := h.1.addBound_204 h'.1 (APF.Ultralimits.MetricCone.box w Θ)
  have h₂ := up (h.1.smEqTop h'.1)
  have h₃ := up (h.1.degLeN h'.1)
  have h₄ := low r' h
  have h₅ := low r h'
  have h₆ := L2F.matLeMul2 le_sup_right hi'
  have h₇ := L2F.mulLeMat2 (inf_le_left (b := S.idlInc T')) lo
  rw [e] at h₄
  rw [idealInc] at h₂
  rw [idealInc2] at h₃
  rw [← relEqSub2] at h₆
  rw [← rel] at h₇
  linarith
theorem finLeSum (hw : S.valLePow3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricCone.matA w Θ)
    (r : S.valLePow3.SmMat3 (P₀ R) w Θ) (r' : S.valLePow3.SmMat3 (P₀ R) w' Θ) (e : ((APF.Ultralimits.MetricCone.box w' Θ) : S.X) = (APF.Ultralimits.MetricCone.box w Θ)) (h : S.valPrimes w' T)
    (h' : S.valPrimes w T') {c₀ c₁ : ℝ} (lo : S.idlInc T ≤ (S.supId Θ).step c₀)
    (hi' : (S.idlInc T ⊔ S.idlInc T') ⊓ (S.supId Θ).step c₁ ≤ S.idlInc T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) :
    (∑ f, (valSr.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.idlInc T) (S.idlInc T') ≤ ∑ f, S.lengthA (u f) (g f) T T' := by
  have h₁ := relBound_45 hw hD hi r r' e h h' lo hi'
  have h₂ := h.1.finBound_3 h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith
end IndepH
end APF.Ultralimits
end
end
/- P.M44660 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {V V' : S.arithmeticActionSubring} {w : S.TorH}
private theorem red9 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.rank_red P U
private theorem redBound_4 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.StepGen U) (h' : S.A.StepGen U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.locJoinDefect P U U' := by
  have fin := AGG.matNe P
    (S.d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (AGG.smsSubmodules h h'))
  have cast : ∀ (K : Type) [CommRing K],
      matZ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := S.A.map_red_le_and_rel_le P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (AGG.dirSp U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FMS.relEqSub le, ← AGG.toRealE, ← AGG.mat86] at bound
  simpa only [AGG.dirSp, cast, S.A.red_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS, FMS.subCardEq] using bound
theorem redBound_8 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.StepGen U) (h' : S.A.StepGen U') :
    rkDist (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.locJoinDefect P U U' ∧
    rkDist (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.locJoinDefect P U U' := by
  have bound := redBound_4 P h h'
  rw [supInfCommEq, subE3 ((S.A.red P).mono.le_map_sup U U'), subE3 ((S.A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_sup_add_val_inf U U'
  have below := val_sup_add_val_inf (S.A.red P U) (S.A.red P U')
  simp only [red9] at bound below ⊢
  linarith
private theorem mat24.primesLePow (h : S.mat24 T) (h' : S.mat24 T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.locJoinDefect P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendstoGtPrimes h').eventually_le_const (lt_add_one _), TransIsLtOne.lamBound_3 S, TransIsLtOne.oneBound_6 R,
    R.hU S.lamLeExp, (R.hJA.mono_left R.hU).eventually_ge_atTop (S.withZeroMultiplicative T T' + 1)] with i hi one hJA range facBd s
  have lam : (S.lam i : ℝ) ≤ R.J i :=
    le_trans range ((Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.locJoinDefect P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.locJoinDefect P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.withZeroMultiplicative T T' + 1) * (S.lam i * R.J i) := (logLePrimes_2 (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJA (by norm_num)
private theorem mat24.tendstoGtFilterPrimes_2 (h : S.mat24 T) (h' : S.mat24 T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.locJoinDefect p.2 (T p.1) (T' p.1)) R.filterPrimes (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.locJoinDefect P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.hJA.mono_left R.hU).comp R.tendstoFilterPrimes)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.powBoundAux_58 _ (.of_forall nonneg) (h.primesLePow h')) (tendsto_const_nhds.div_atTop top)
private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊔ a') (b ⊔ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), relLeAddLe2 a b a']
private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊓ a') (b ⊓ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), relLeAddLe a b a']
theorem SubalgebraMatrixTendstoLamData.smEqTop (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.smEqTop h'.tm, squeeze_zero (fun _ => valNonneg8 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.opTgt.add h'.opTgt))⟩
  exact (relBd4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (addBd39 _ _ _ _))
theorem SubalgebraMatrixTendstoLamData.degLeN (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.degLeN h'.tm, squeeze_zero (fun _ => valNonneg8 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.opTgt.add h'.opTgt))⟩
  exact (relBd4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (addBd31 _ _ _ _))
private theorem tendstoGtRed (T : S.sa3) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 (val (S.idlInc T))) :=
  ((S.hyperfilterNeMul.tendstoGtTop8 T).comp R.tendstoFilterPrimes).congr fun p => (red9 p.2 _).symm
private theorem SubalgebraMatrixTendstoLamData.tendstoGtTop8 (h : S.SubalgebraMatrixTendstoLamData T V) : Tendsto (fun p => val (V p)) R.filterPrimes (𝓝 (val (S.idlInc T))) :=
  (tendstoGtRed T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => subBd _ _) h.opTgt)
theorem SubalgebraMatrixTendstoLamData.tendstoGtRel (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.filterPrimes (𝓝 (rel (S.idlInc T) (S.idlInc T'))) := by
  simp only [relEqSub2, ← idealInc]
  exact (h.smEqTop h').tendstoGtTop8.sub h'.tendstoGtTop8
private theorem lamStrictBd : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
  R.tendstoFilterPrimes.eventually ((TransIsLtOne.tendstoGtLam_2 S).eventually_gt_atTop 0)
private theorem tendstoGtLam6 (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((TransIsLtOne.tendstoGtLam_2 S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)
private theorem SuccH.tendstoGtRel4 {w' : S.TorH} (e : S.SuccH w w') {a b : ℕ × Nat.Primes → ℝ} {α β : ℝ}
    (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.filterPrimes (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.filterPrimes (𝓝 0) := by
  have completionE := ha.sub hb
  have lim := (e.tendsto_div_nhds_zero.div completionE (sub_pos.2 lt).ne').pow 2
  rw [zero_div, zero_pow two_ne_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => relNonneg _ _) ?_ lim
  filter_upwards [completionE.eventually_const_lt (sub_pos.2 lt), lamStrictBd (S := S)] with p hp pos
  rw [← sub_div, div_pos_iff_of_pos_right pos] at hp
  have traceBound_2 := L2F.relLeDist (w p) (w' p) (a p) hp
  rw [sub_sub_cancel, ← le_div_iff₀' (by positivity), ← div_pow] at traceBound_2
  rwa [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ pos.ne']
section PerfectOnePt
variable (h : S.KillingSm x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β))
include h hb
private theorem KillingSm.tendstoGtRel_13 (lt : β < γ) (hT : S.idlInc T ≤ (S.supId x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.hyperfilterNeMul.clsIffTendsto.1 (hT.trans (InlH.supEqLeIdealInclusion hy (tendstoGtLam6 c) high))).comp R.tendstoFilterPrimes
  have second := SuccH.tendstoGtRel4 e ((tendstoGtLam6 c).comp R.tendstoFilterPrimes) hb low
  refine squeeze_zero (fun _ => relNonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (relBd2 _ _ _).trans (add_le_add (relBd5 (S.A.red p.2).mono (red9 p.2) _ _) le_rfl)
private theorem KillingSm.tendstoGtRel_16 (lt : γ < β) (hT : (S.supId x).step γ ≤ S.idlInc T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := SuccH.tendstoGtRel4 (SuccH.symm e) hb ((tendstoGtLam6 γ).comp R.tendstoFilterPrimes) lt
  have second := (S.hyperfilterNeMul.clsIffTendsto.1 ((InlH.idealInclusionLeCls hy (tendstoGtLam6 γ) le_rfl).trans hT)).comp R.tendstoFilterPrimes
  refine squeeze_zero (fun _ => relNonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (relBd2 _ _ _).trans (add_le_add le_rfl (relBd5 (S.A.red p.2).mono (red9 p.2) _ _))
private theorem KillingSm.supEqLeG (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) : val ((S.supId x).step γ) ≤ G := by
  have lim := hG.add (h.tendstoGtRel_13 hb lt (S.idealInclusionEqT _).le)
  rw [add_zero] at lim
  rw [← S.idealInclusionEqT ((S.supId x).step γ)]
  refine le_of_tendsto_of_tendsto' (tendstoGtRed _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((subEqRel _ _).trans_le (sub_le_self _ (relNonneg _ _)))
private theorem KillingSm.gLeSupEq (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) : G ≤ val ((S.supId x).step γ) := by
  have lim := (tendstoGtRed (S.matAckMem ((S.supId x).step γ))).add (h.tendstoGtRel_16 hb lt (S.idealInclusionEqT _).ge)
  rw [add_zero, S.idealInclusionEqT] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((subEqRel _ _).trans_le (sub_le_self _ (relNonneg _ _)))
end PerfectOnePt
private theorem relStrictBound {ε : ℝ} (h : rel (S.idlInc T) (S.idlInc T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.filterPrimes (𝓝 0)) :
    ∀ᶠ p in R.filterPrimes, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.hyperfilterNeMul.tendstoGtRel T T').comp R.tendstoFilterPrimes).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (relBd5 (S.A.red p.2).mono (red9 p.2) _ _) le_rfl).trans_lt hp
theorem KillingSm.stepGt_5 (h : S.KillingSm x w) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.supId x).step c)) β) (hT : S.mat24 T)
    (e : S.idlInc T = (S.supId x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β)) :
    S.SubalgebraMatrixTendstoLamData T fun p => (w p).step (b p) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel ((S.supId x).step c) ((S.supId x).step a) =
      val ((S.supId x).step c) - val ((S.supId x).step a) := fun le => by
    rw [rel, inf_eq_right.2 ((S.supId x).anti le)]
  refine ⟨hT, ?_⟩
  simp only [rel2]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (relNonneg _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (relNonneg _ _), fun ε hε => ?_⟩)
  ·
    obtain ⟨γ, opTgt, lt⟩ := (((hc.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi β))).exists
    have small : rel (S.idlInc T) (S.idlInc (S.matAckMem ((S.supId x).step γ))) < ε := by
      rw [e, S.idealInclusionEqT, drop (le_of_lt lt)]
      linarith
    filter_upwards [relStrictBound small (h.tendstoGtRel_13 hb lt (S.idealInclusionEqT _).le)] with p hp
    exact (relBd2 _ _ _).trans_lt hp
  ·
    obtain ⟨γ, opTgt, lt⟩ := (((hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio β))).exists
    have small : rel (S.idlInc (S.matAckMem ((S.supId x).step γ))) (S.idlInc T) < ε := by
      rw [e, S.idealInclusionEqT, drop (le_of_lt lt)]
      linarith
    filter_upwards [relStrictBound small (h.tendstoGtRel_16 hb lt (S.idealInclusionEqT _).ge)] with p hp
    exact (relBd2 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)
private theorem stepEq_35 {L : Type*} [CRL L] {y : L2F L} {d t : ℝ} (pos : 0 < t)
    (law : y.rankMes = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gsReal (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← L2F.rankstep, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, gsReal]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]
theorem KillingSm.continuousGtSupEq (h : S.KillingSm x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.filterPrimes, (w p).rankMes = ProbabilityTheory.gaussianReal 0 (RMA.radius (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.supId x).step c) := by
  have ne : idealEqLog x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (gsReal (idealEqLog x)) := continuous_iff_continuousAt.2 fun c =>
    (CongrUnder.contAtGt2 ne c).comp (f := fun c => (idealEqLog x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.filterPrimes (𝓝 c) :=
    fun c => (tendstoGtLam6 c).comp R.tendstoFilterPrimes
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.filterPrimes (𝓝 (gsReal (idealEqLog x) c)) := fun c => by
    refine ((CongrUnder.contAtGt2 ne c).tendsto.comp (h.tendstoGtLam.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [hw, lamStrictBd (S := S)] with p law pos
    exact (stepEq_35 pos law c).symm
  refine cont.congr fun γ => le_antisymm
    (le_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ))) ?_)
    (ge_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.gLeSupEq (level c) hc (lim c)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.supEqLeG (level c) hc (lim c)
end IndepH
end APF.Ultralimits
end
end
/- P.M35449 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
theorem relLeDist_4 {y y' : L2F 𝔏} (hy : (Set.range y.step).Finite) (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.realize (y.step a)) (v.T.subA (g * q) (v.realize (y'.step (a - g))))).toReal ≤
      dist (v.realizeFiltration (q • y)) (v.realizeFiltration (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq
  have key := InfSupAssocOfLeSupMemTheory.relLeDist_4 v (L2F.rangeStep3 hy q) (L2F.rangeStep3 hy' q) (a * q)
    (mul_nonneg hg q.coe_nonneg)
  rwa [L2F.stepBd hq, L2F.stepBd hq, ← sub_mul, mul_div_cancel_right₀ _ hq', mul_div_cancel_right₀ _ hq'] at key
end APF.GeoPlace
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
private theorem logBound_173 {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) : ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ valEqZero7 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have cs : (∑ ℓ : valEqZero7 m, OfDistEqIsIsometricSMulTheory.sm112 m ℓ.1 * d ℓ.1) ^ 2 ≤ (∑ ℓ : valEqZero7 m, OfDistEqIsIsometricSMulTheory.sm112 m ℓ.1 * m.factorization ℓ.1) *
      ∑ ℓ : valEqZero7 m, OfDistEqIsIsometricSMulTheory.sm112 m ℓ.1 / m.factorization ℓ.1 * d ℓ.1 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (OfDistEqIsIsometricSMulTheory.submodPos_2 ℓ) (OfDistEqIsIsometricSMulTheory.factorizationStrictBound ℓ)).le)
      (fun ℓ _ => mul_nonneg (div_pos (OfDistEqIsIsometricSMulTheory.submodPos_2 ℓ) (OfDistEqIsIsometricSMulTheory.factorizationStrictBound ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
    field_simp [(OfDistEqIsIsometricSMulTheory.factorizationStrictBound ℓ).ne']
  rw [OfDistEqIsIsometricSMulTheory.submodEqOne hm, one_mul, Finset.sum_coe_sort (valEqZero7 m) fun ℓ => OfDistEqIsIsometricSMulTheory.sm112 m ℓ * d ℓ,
    Finset.sum_coe_sort (valEqZero7 m) fun ℓ => OfDistEqIsIsometricSMulTheory.sm112 m ℓ / m.factorization ℓ * d ℓ ^ 2] at cs
  rw [← div_le_iff₀' pos, Finset.sum_div, Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  convert cs using 2
  · exact Finset.sum_congr rfl fun ℓ _ => by rw [OfDistEqIsIsometricSMulTheory.sm112, div_mul_eq_mul_div]
  · rw [OfDistEqIsIsometricSMulTheory.sm112]
    ring
private theorem logRelLeLog (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.logRel m φ (w.negShift.step a) (w'.negShift.step (a - φ)) ≤ ∑ ℓ ∈ valEqZero7 m, Real.log ℓ *
      dist ((S.A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w)) ((S.A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hq : (m.factorization ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast (OfDistEqIsIsometricSMulTheory.factorizationStrictBound ⟨ℓ, hℓ⟩).ne'
  rw [GeoPlace.isUnitIffEval, GeoPlace.isUnitIffEval, L2F.eqNeSimpEq, L2F.eqNeSimpEq, S.A.realize_eq_pl, S.A.realize_eq_pl]
  exact (S.A.pl ℓ).relLeDist_4 (L2F.rangeAbs hw _) (L2F.rangeAbs hw' _) hq a hφ
private theorem InlH.stepNonpos {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.valLePow3.ν (.fin u) x = S.valLePow3.ν (.fin u) x') (h : S.InlH y x.1) (h' : S.InlH y' x'.1) (b : ℝ) :
    S.lengthA u g (fun i => (y i).negShift.step (b * S.lam i)) (fun i => (y' i).negShift.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  obtain ⟨valLePow, pt⟩ := (S.finAux_3 hu).inlCond_2 x y h
  obtain ⟨sumGtNorm, pt'⟩ := (S.finAux_3 hu).inlCond_2 x' y' h'
  have small := (S.finAux_3 hu).distEqPow _ _ valLePow sumGtNorm
  rw [← pt, ← pt', show (S.surjIffVal (.fin u)).ν x = (S.surjIffVal (.fin u)).ν x' from e, dist_self] at small
  have lim := hu.2.1.filterGtLog.1.mul small.sqrt
  rw [zero_pow two_ne_zero, Real.sqrt_zero, mul_zero] at lim
  refine le_of_tendsto_of_tendsto (tendstoGtLam_21 hu hg _ _) lim ?_
  filter_upwards [hu.1, TransIsLtOne.lamBound_3 S, TransIsLtOne.oneBound_6 R] with i hm hl hJA
  have hl' : (0 : ℝ) < S.lam i := one_pos.trans_le hl
  have le := (logRelLeLog (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i) (mul_nonneg hg hl'.le)).trans
    (logBound_173 hm _)
  refine (div_le_div_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [logFactor, ← div_div _ _ ((S.lam i : ℝ) ^ 2), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hl'.le, div_mul_div_comm,
    mul_comm (R.J i)]
  rfl
private theorem InlH.tendstoGtLam6 (h : S.InlH y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).mom1) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have lim := h.1.mean.tendsto_div_nhds_zero.const_add b
  rw [add_zero] at lim
  refine lim.congr' ((TransIsLtOne.lamBound_3 S).mono fun i hl => ?_)
  have hl' : (S.lam i : ℝ) ≠ 0 := (one_pos.trans_le hl).ne'
  field_simp
  ring
theorem valueNonpos_5 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.valLePow3.ν (.fin u) x = S.valLePow3.ν (.fin u) x') (h : S.idlInc T ≤ (S.supId x).step β)
    (h' : (S.supId x').step (β - g) ≤ S.idlInc T') : S.lengthA u g T T' ≤ 0 := by
  have bound : ∀ b < β - g, S.lengthA u g T T' ≤
      (valSr.fin u).depth R * g * (val ((S.supId x').step b) - val ((S.supId x').step (β - g))) := fun b hb => by
    have rep := S.inlCondRep x
    have coeffEqAeval := S.inlCondRep x'
    have mid := rep.stepNonpos hu hg e coeffEqAeval (b + g)
    simp only [← sub_mul, add_sub_cancel_right] at mid
    set U : S.sa3 := fun i => (S.rep x i).negShift.step ((b + g) * S.lam i)
    set U' : S.sa3 := fun i => (S.rep x' i).negShift.step (b * S.lam i)
    have low : S.idlInc T ≤ S.idlInc U := h.trans (rep.supEqLeIdealInclusion (rep.tendstoGtLam6 (b + g)) (by linarith))
    have high : S.idlInc U' ≤ (S.supId x').step b := coeffEqAeval.idealInclusionLeCls (coeffEqAeval.tendstoGtLam6 b) le_rfl
    have first := finBd hu hg T U
    rw [relEqZero low, mul_zero] at first
    have tail : rel (S.idlInc U') (S.idlInc T') ≤ val ((S.supId x').step b) - val ((S.supId x').step (β - g)) := by
      refine ((relBd3 high _).trans (relBd _ h')).trans_eq ?_
      rw [rel, inf_eq_right.2 ((S.supId x').anti hb.le)]
    have last := (finBd hu hg U' T').trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg hu.2.1.filterGtLog.2 hg))
    linarith [tBound_2 hu hg T U T', tBound_2 hu hg U U' T']
  have lim := ((L2F.tendstoGtStep (S.supId x') (β - g)).sub_const (val ((S.supId x').step (β - g)))).const_mul
    ((valSr.fin u).depth R * g)
  rw [sub_self, mul_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)
end IndepH
end APF.Ultralimits
end
end
/- P.M51086 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PrimesMass
open TransIsLtOne
variable {R : UFTopUnif} (S : IndepH R) {k : ℕ}
structure OneMod (E : ℕ → AGG.SuppDeg S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  exIsFac : ∀ i v, (E i).exIsFac v = exMvIdeal (N v)
  adm : ∀ v, S.IntLog fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).sumR : ℝ) ≤ c * S.lam i
  diteEqLeftConstEq : ∀ i, (E i).H = H
theorem lamBd12 (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lamBound_3 S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]
theorem lamEqFilter_3 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le hJA (by norm_num)).trans (le_abs_self _))
theorem lamEqFilter_2 : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le hJA (by norm_num)
  have expE := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (UFTopUnif.tendstoFilter (R := R))
  exact ((lamEqFilter_3 S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (expE.congr_left fun i => by simp only [Function.comp]; ring)
theorem filterEq_36 {s₁ s₂ : unifOnA} (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, oneBound_6 R] with i h₁ h₂ hJA
  have pos : 0 ≤ R.J i := by linarith
  rw [ht, Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg pos]
  have exp : ∀ {x : ℤ} {C : ℝ}, (|x| : ℝ) ≤ Real.exp (C * R.J i) → C ≤ max C₁ C₂ →
      (x.natAbs : ℝ) ≤ Real.exp (max (max C₁ C₂) 0 * R.J i) := fun hx hC => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) pos))
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with zero | positive
  · rw [zero, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 positive), Nat.cast_max]
    exact max_le (exp h₁ (le_max_left _ _)) (exp h₂ (le_max_right _ _))
variable {S} {E : ℕ → AGG.SuppDeg S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : unifOnA}
namespace OneMod
theorem filterEq_22 (h : OneMod S E N H c) :
    (fun i => ((E i).sumR : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])
theorem logEqFilter (h : OneMod S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).sumR ^ 2 * Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.filterEq_22.trans (lamEqFilter_3 S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).sumR) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).sumR)
    rw [h.diteEqLeftConstEq, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.filterEq_22.pow 2).const_mul_left C).mul log)
theorem exMvPEval (h : OneMod S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).saMvP (atTopElim (s₁ i, s₂ i)) :=
  ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (mul160 _ (h.exIsFac i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩
theorem filterE2 (h : OneMod S E N H c) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.InlH y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).rHBd (atTopElim (s₁ i, s₂ i)) ∧ BinFm.IntStep (y i) (E i).sumR := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).saMvP (atTopElim (s₁ i, s₂ i)) := hs.mono fun i hi => h.exMvPEval hi.1 hi.2.2
  have fin := fun i => AGG.imSubset (E i).toData (E i).fin (atTopElim (s₁ i, s₂ i))
  have mean : (fun i => ((E i).rHBd (atTopElim (s₁ i, s₂ i))).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).stepVarEq hi, (E i).sum3 hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).rHBd (atTopElim (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.logEqFilter S.c₀).add ((h.filterEq_22.pow 2).mul (filterEq_36 h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.valNonneg4 (fin i))]
    exact ((S.hA.clsA (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, lab, statement_eq_proof_type⟩ := IndepH.supportMonomEq _ (fun i => (E i).sumR)
    (off.mono fun i hi => ⟨fin i, (E i).stepVarEq hi ▸ (E i).oneInfty hi.1⟩)
    (h.filterEq_22.trans (lamEqFilter S)) mean height
  obtain ⟨x, rep⟩ := adm.idealBd2
    ⟨c, h.range.mono fun i hi => ((lab i).exComputableCase.filterLeB (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.lam5 c :=
    ⟨y, rep, h.range.mono fun i hi => (lab i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, IndepH.lam5.powDvdIdeal bdd⟩, y, rep, statement_eq_proof_type.mono fun i hi => ⟨hi, lab i⟩⟩
end OneMod
abbrev val5 (s₁ s₂ : unifOnA) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)
abbrev powLeDist (N : Fin k → ℤ) (u : Fin k → S.TorH) (s₁ s₂ : unifOnA) : S.TorH := fun p =>
  evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => oneCl (N v : ZMod p.2)) (fun v => u v p) (oneCl (val5 s₁ s₂ p))
theorem zNeZero3 {u : unifOnA} (hu : R.FilterExp2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, (u p.1 : ZMod p.2) ≠ 0 :=
  (R.filterPrimes_2 u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
theorem injectiveGtZMod_2 (R : UFTopUnif) (hN : Function.Injective N) :
    ∀ᶠ p in R.filterPrimes, Function.Injective fun v => (N v : ZMod p.2) := by
  have mat15 : ∀ v w, ∀ᶠ p in R.filterPrimes, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (zNeZero3 (UFTopUnif.cGt _) (.of_forall fun _ => sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (mat15 v)] with p hp v w e
  by_contra hNeA
  exact hp v w hNeA (by rw [Int.cast_sub, sub_eq_zero]; exact e)
theorem OneMod.polyE (h : OneMod S E N H c) (hN : Function.Injective N) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.InlH y x.1)
    (statement_eq_proof_type : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).rHBd (atTopElim (s₁ i, s₂ i))) :
    S.KillingSm x (powLeDist N (fun v p => S.A.reduceFil p.2 ((E p.1).z v)) s₁ s₂) := by
  choose evalA2 nonneg sum completionE using fun i => S.hA.goodReduction (E i)
  have total := ((h.filterEq_22.const_mul_left 2).mul (h.logEqFilter S.c₀)).trans_isLittleO (lamEqFilter_2 S)
  have small := R.powBoundAux_58 evalA2 (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.filterPrimes, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (zNeZero3 (h₁.add ((UFTopUnif.cGt (N v)).mul h₂).exAlgClos)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).sumR : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 :=
    (h.filterEq_22.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (tendstoGtLam_2 S) |>.congr_left fun i => pow_one _)
  refine (IndepH.resGt rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.tendstoFilterPrimes)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, injectiveGtZMod_2 R hN, zNeZero3 h₂ (hs.mono fun _ hi => hi.1),
    R.tendstoFilterPrimes.eventually statement_eq_proof_type, R.tendstoFilterPrimes.eventually (oneBound_6 R)] with p small off inj unit statement_eq_proof_type hJA
  have opTgt := distRes (E p.1) (h.exIsFac p.1) p.2 (fun E' red => (completionE p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : evalA2 p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ hJA))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), statement_eq_proof_type]
  exact opTgt.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))
end APF.Ultralimits.PrimesMass
end
end
/- P.M05683 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PrimesMass
variable {R : UFTopUnif} (S : IndepH R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties}
  (E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)
abbrev updateZMod_2 (u : ℤ) : S.TorH := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
abbrev updateZMod (s₁ s₂ : unifOnA) : S.TorH := fun p =>
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w
variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : unifOnA}
theorem updateGt_5 (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (u : ℤ) :
    R.FilterPrimesPrimes (Function.update Z α (Z α + (fun _ => u : unifOnA) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.mvPDvdEval hNeA (β := 1) (χ := fun _ => u) (UFTopUnif.cGt 1) (.of_forall fun _ => one_ne_zero)
theorem distBound_135 (hN : Function.Injective N) (u u' : Fin k → S.TorH) (s₁ s₂ : unifOnA) : ∀ᶠ p in R.filterPrimes,
    dist (powLeDist N u s₁ s₂ p) (powLeDist N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      RMA.radius (powLeDist N u s₁ s₂ p) ≤ ∑ v, RMA.radius (u v p) :=
  (injectiveGtZMod_2 R hN).mono fun p hp =>
    distBd22 p.2 (injGtMod.comp hp) (fun v => u v p) (fun v => u' v p) (oneCl (val5 s₁ s₂ p))
theorem univBd2 (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (hN : Function.Injective N) (h₂ : R.FilterExp2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.filterPrimes,
    RMA.radius (powLeDist N (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂ p) ≤ k * RMA.radius (updateZMod S E α γ w s₁ s₂ p) := by
  filter_upwards [distBound_135 S hN (fun v => updateZMod_2 S E α γ w (N v)) 0 s₁ s₂, S.lam3,
    eventually_all.2 fun v => (updateGt_5 hE hNeA (N v)).1, (hE.mvPDvdEval hNeA (χ := s₁) h₂ unit).1] with p evalBd zeta node point
  refine evalBd.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => sqEqNonnegEq2 zeta (node v) point w, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
theorem updateZModBound (hn : 0 < R.n) (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (hN : Function.Injective N)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.FilterExp2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.filterPrimes,
    k * RMA.radius (updateZMod S E α γ w s₁ s₂ p) ^ 2 -
        (eNNRealLeMetric R.n (S.mvPolynomialIff p.1) (fun j => w (α, j)) - eNNRealLeMetric R.n (S.mvPolynomialIff p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤
      RMA.cPair (powLeDist N (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂ p) (updateZMod S E α γ w s₁ s₂ p) := by
  filter_upwards [S.rangeAux_3 α γ w k ε hNeA hw hε, S.lam3, hE.1, (hE.mvPDvdEval hNeA (χ := s₁) h₂ unit).1,
    injectiveGtZMod_2 R hN, zNeZero3 h₂ unit, R.filterPrimes_2 s₂ h₂ unit] with p c2 zeta valE2 point inj ne oneDivisibility
  have isUnit : IsUnit (s₂ p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 oneDivisibility).pow_left
  have bound := c2 (E p) (fun v => N v) (s₂ p.1) (s₁ p.1) (val5 s₁ s₂ p) valE2
    (by simpa only [zMod37 hn] using inj) isUnit
    (by rw [zMod37 hn, zMod37 hn, div_mul_cancel₀ _ ne])
  simp only [zMod37 hn] at bound
  rwa [sqEqNonnegEq2 zeta point valE2 w]
end APF.Ultralimits.PrimesMass
end
end
/- P.M87443 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PrimesMass
variable {R : UFTopUnif} {S : IndepH R} {k : ℕ} {x z : S.X} {u h w : S.TorH} {δ μ : ℕ × Nat.Primes → ℝ} {tendstoGtCoeff m : ℝ}
private theorem powLeMatrix_23 (hk : 0 < k) (hx : S.KillingSm x u) (hz : S.KillingSm z w)
    (opTgt : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RMA.radius (h p) ≤ k * RMA.radius (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.filterPrimes, k * RMA.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RMA.cPair (h p) (w p)) :
    k * idealEqLog z ^ 2 - (m + ε) - k * tendstoGtCoeff * idealEqLog z ≤ matA x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * (m + ε) / k) := by
  have powNeZero : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 ∧
      k * RMA.radius (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * RMA.radius (w p) ≤ RMA.cPair (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [opTgt, norm, c2, R.tendstoFilterPrimes.eventually (TransIsLtOne.lamBound_3 S)] with p opTgt norm c2 one
    exact ⟨by linarith, powLeMat10 hk norm rfl (by rwa [← sub_sub]) opTgt⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.tendstoGtLam.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.tendstoGtLam)) (hx.tendstoGtLim hz) (powNeZero.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendstoGtDist hz) bound (powNeZero.mono fun p ⟨pos, _, completionE⟩ => ?_)
    refine (div_le_div_of_nonneg_right completionE pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k =
        2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]
theorem comapSmId7 (hk : 0 < k) (hx : S.KillingSm x u) (hz : S.KillingSm z w) (opTgt : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RMA.radius (h p) ≤ k * RMA.radius (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.filterPrimes,
      k * RMA.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RMA.cPair (h p) (w p)) :
    k * idealEqLog z ^ 2 - m - k * tendstoGtCoeff * idealEqLog z ≤ matA x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * m / k) := by
  have all := fun ε hε => powLeMatrix_23 hk hx hz opTgt hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (tendstoGtCoeff + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)
theorem tendstoGtLam4 (S : IndepH R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => eNNRealLeMetric R.n (S.mvPolynomialIff p.1) a / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (eNNRealLeMetric R.n S.κ a)) := by
  simp only [eNNRealLeMetric, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul _
end APF.Ultralimits.PrimesMass
end
end
/- P.M59858 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA PrimesMass
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
structure ProjectiveVarietiesRealCondData {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → ProjVarsAux
  oneBound_33 : ∀ v, N v = 0 → g v = 1
  hRealCondGt : ∀ v δ, R.RealCond_2 (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : unifOnA) • Z γ) δ)
  mvPolyAux_7 : ℕ → S.A.M.F
  rep : S.InlH mvPolyAux_7 (S.inlLeDist a (S.K Z w)).1
  ht : S.ht mvPolyAux_7 ≤ S.D (S.K Z w)
  E : ℕ → AGG.SuppDeg S.A k
  exIsFac : ∀ i v, (E i).exIsFac v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • mvPolyAux_7 i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  diteEqLeftConstEq : ∀ i, (E i).H = H
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
  {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}
private theorem logBd8 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) : ∃ g : ProjVarsAux, (u = 0 → g = 1) ∧
      ∀ δ, R.RealCond_2 (g • Z δ) (Function.update Z α (Z α + (fun _ => u : unifOnA) • Z γ) δ) := by
  by_cases hu : u = 0
  · refine ⟨1, fun _ => rfl, fun δ => ?_⟩
    have statement_eq_proof_type : Z α + (fun _ => u : unifOnA) • Z γ = Z α := by
      funext i ω
      simp [hu]
    rw [statement_eq_proof_type, Function.update_eq_self, one_smul]
    exact .reflA _
  · have small : R.BelowA (fun i ω => u * Z γ i ω) fun i => |(u : ℝ)| * Real.exp (z α i) / R.J i := by
      refine (hZImpl.addGtLog γ).finEqRk.mono' (.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hz, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
      refine measureReal_mono ?_
      intro ω hω
      change |(u : ℝ)| * Real.exp (z α i) / R.J i < |((u * Z γ i ω : ℤ) : ℝ)| at hω
      change Real.exp (z γ i) < |(Z γ i ω : ℝ)|
      refine lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_
      · rwa [le_div_iff₀ hJA, ← Real.exp_log hJA, ← Real.exp_add, Real.exp_le_exp]
      · rwa [Int.cast_mul, abs_mul, mul_div_assoc, mul_lt_mul_iff_right₀ (abs_pos.2 (Int.cast_ne_zero.2 hu))] at hω
    obtain ⟨hElimGt, law⟩ := UFTopUnif.updateGt_3 hZImpl α (fun _ x => u * x γ)
      (fun _ _ _ h => congrArg (u * ·) (h γ hNeA.symm)) ⟨_, small⟩
    obtain ⟨g, hg⟩ := UFTopUnif.existsProjectiveVarietiesReal hZImpl.1 hElimGt.1 law
    exact ⟨g, fun h => absurd h hu, hg⟩
theorem logBoundRep (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w) (hN : Function.Injective N) (a) :
    Nonempty (S.ProjectiveVarietiesRealCondData Z α γ w k N a) := by
  choose g oneBound_33 hRealCondGt using fun v => logBd8 hZImpl hNeA hz (N v)
  obtain ⟨y, rep, least⟩ := S.inlCondEq (S.K Z w)
  obtain ⟨mvPolyAux_7, coeffEqAeval, height, -, lab⟩ := rep.inlLeDist a
  let D : ℕ → BinFm.Data S.A.M k := fun i =>
    { g := fun v => matZ ℚ (exMvIdeal (N v))
      det := fun v => by simp [matZ, Matrix.det_fin_two]
      pairwise_point_ne := fun v v' h => by simpa [matZ] using hN.ne h.symm
      z := fun v => g v i • mvPolyAux_7 i
      R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
      int := fun v => TransIsLtOne.mapTopBot (lab i) (g v i) }
  let E : ℕ → AGG.SuppDeg S.A k := fun i =>
    { D i with
      exIsFac := fun v => exMvIdeal (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => (coeffEqAeval.1.fin i).valStrictBd (g v i)
      H := Finset.univ.sup fun v => maxAbs (exMvIdeal (N v))
      bound := fun v => Finset.le_sup (f := fun v => maxAbs (exMvIdeal (N v))) (Finset.mem_univ v) }
  exact ⟨⟨g, oneBound_33, hRealCondGt, mvPolyAux_7, coeffEqAeval, height.trans_eq least, E, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, _,
    fun _ => rfl⟩⟩
namespace ProjectiveVarietiesRealCondData
variable {S} (F : S.ProjectiveVarietiesRealCondData Z α γ w k N a)
private theorem inlCondGt_2 (v : Fin k) : S.InlH (fun i => (F.E i).z v) (F.g v • S.inlLeDist a (S.K Z w)).1 := by
  simp only [F.z]
  exact (F.rep.valStrictBd (F.g v)).1
private theorem oneInf : OneMod S F.E N F.H (k * (2 * a + 1)) where
  exIsFac := F.exIsFac
  adm v := (F.inlCondGt_2 v).1
  range := (lamBd12 S (2 * a)).mono fun i hi => by
    simp only [BinFm.Data.sumR, F.range, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc (k : ℝ)] at hi ⊢
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)
  diteEqLeftConstEq := F.diteEqLeftConstEq
private theorem updateZMod_3 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {E} (hE : R.FilterPrimesPrimes Z E) (v : Fin k) :
    S.KillingSm (F.g v • S.K Z w) (updateZMod_2 S E α γ w (N v)) := by
  rw [S.impSmulGt Z _ w fun δ => ⟨_, hZImpl.addGtLog δ⟩]
  exact S.overEqUnfoldGt (fun δ => ⟨_, (hZImpl.smul (F.g v)).addGtLog δ⟩)
    ((updateGt_5 hE hNeA (N v)).fEqIsBigO fun δ => (F.hRealCondGt v δ).symm) w
private theorem tendstoGtDist_12 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {E} (hE : R.FilterPrimesPrimes Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.reduceFil p.2 ((F.E p.1).z v)) (updateZMod_2 S E α γ w (N v) p)) / S.lam p.1) R.filterPrimes
      (𝓝 (k * dist (S.K Z w) (S.inlLeDist a (S.K Z w)))) := by
  have powNeZero : ∀ v, Tendsto (fun p => dist (S.A.reduceFil p.2 ((F.E p.1).z v)) (updateZMod_2 S E α γ w (N v) p) / S.lam p.1)
      R.filterPrimes (𝓝 (dist (S.K Z w) (S.inlLeDist a (S.K Z w)))) := fun v =>
    ((S.valLePow3.distEq_85 (F.g v) _ _).trans (dist_comm _ _)) ▸
      (resGt (F.inlCondGt_2 v)).tendstoGtDist (F.updateZMod_3 hZImpl hNeA hE v)
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => powNeZero v
private theorem tendstoGtRes_2 : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, RMA.radius (S.A.reduceFil p.2 ((F.E p.1).z v))) / S.lam p.1) R.filterPrimes (𝓝 (k * idealEqLog (S.inlLeDist a (S.K Z w)))) := by
  have powNeZero : ∀ v, Tendsto (fun p : ℕ × Nat.Primes => RMA.radius (S.A.reduceFil p.2 ((F.E p.1).z v)) / S.lam p.1)
      R.filterPrimes (𝓝 (idealEqLog (S.inlLeDist a (S.K Z w)))) := fun v => by
    rw [idealEqLog, ← S.valLePow3.distEq_85 (F.g v), S.valLePow3.valEqZero4]
    exact (resGt (F.inlCondGt_2 v)).tendstoGtLam
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => powNeZero v
end ProjectiveVarietiesRealCondData
theorem distInlCond (hn : 0 < R.n) (F : S.ProjectiveVarietiesRealCondData Z α γ w k N a)
    (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : unifOnA) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ lowOnePt, R.MesUnif (s₂ • Z α + s₁ • Z γ) lowOnePt) :
    let z₀ := S.K Z w
    let tendstoGtCoeff := dist z₀ (S.inlLeDist a z₀)
    let m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.InlH y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (s₁ i, s₂ i)) ∧ BinFm.IntStep (y i) (F.E i).sumR) ∧
      k * idealEqLog z₀ ^ 2 - m - k * tendstoGtCoeff * idealEqLog z₀ ≤ idealEqLog x * idealEqLog z₀ ∧ idealEqLog x ≤ k * idealEqLog z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤ tendstoGtCoeff + √(2 * m / k) := by
  intro z₀ tendstoGtCoeff m
  have unit := hs.mono fun _ hi => hi.1
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hZImpl
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow hZImpl.1 evalEqZero_3.2
  obtain ⟨x, y, rep, fibre⟩ := F.oneInf.filterE2 h₁ h₂ hs
  have hx := F.oneInf.polyE hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep (fibre.mono fun _ hi => hi.1)
  have hz : S.KillingSm _ (updateZMod S E α γ w s₁ s₂) := S.overEqUnfoldGt (evalEqZero_3.mvPDvdEval hNeA h₂ unit hL).1 (hE.mvPDvdEval hNeA h₂ unit) w
  have norm : idealEqLog (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = idealEqLog z₀ := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.powEqRk, MetricCone.powEqRk]
    exact (S.valLePow3.matrixEqMin (evalEqZero_3.mvPDvdEval hNeA h₂ unit hL) w w).trans (S.valLePow3.matrixEqMin evalEqZero_3 w w).symm
  have evalBd := distBound_135 S hN (fun v p => S.A.reduceFil p.2 ((F.E p.1).z v)) (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂
  obtain ⟨lower, opTgt⟩ := comapSmId7 hk hx hz (evalBd.mono fun _ hp => hp.1) (F.tendstoGtDist_12 hZImpl hNeA hE)
    (by simpa only [← sub_div] using (tendstoGtLam4 S fun j => w (α, j)).sub (tendstoGtLam4 S fun j => w (γ, j)))
    (univBd2 S w hE hNeA hN h₂ unit) (updateZModBound S w hn hE hNeA hN hw h₂ unit)
  refine ⟨x, y, rep, fibre, ?_, ?_, opTgt⟩
  · rw [← norm]
    exact lower.trans (le_of_abs_le (MetricCone.matLeMul _ _))
  · refine le_trans (le_of_tendsto_of_tendsto hx.tendstoGtLam F.tendstoGtRes_2 (evalBd.mono fun p hp => ?_))
      (mul_le_mul_of_nonneg_left (S.shortLipschitzWithLe a z₀) (Nat.cast_nonneg k))
    exact div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _)
end IndepH
end APF.Ultralimits
end
end
