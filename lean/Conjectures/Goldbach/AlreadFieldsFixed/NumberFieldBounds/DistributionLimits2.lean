import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.MatrixLimits2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DistributionLimits
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegerDistributions2

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 沿超滤子研究归一化随机变量的极限，比较概率分布和高度界。 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 用素数的对数加权局部秩，比较它与截断滤过的阿拉凯洛夫次数。 -/

/- P.M53224 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits

private theorem distStrictBd (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ depthAux_6 n r ≤ 1 ∧ c * depthAux_6 n r ≤ ε := by
  have h : Tendsto (fun r => c * depthAux_6 n r) atTop (𝓝 0) := by simpa using (tendstoAtTop_8 n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendstoAtTop_8 n).eventually_le_const one_pos).and
    (h.eventually_le_const hε))).exists

private theorem powPos_3 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

private theorem powBoundAux_174 {m v T : ℝ} (hm : 0 ≤ m) (hvAux : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hvAux]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm hvAux.le]
  gcongr

namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
/-- 利用单调性证明与积有关的存在性结论。 -/
theorem filterLeMvPoly (hn : 0 < R.n) (d : Datum R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.FilterExp2 (coeffEqSupp N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toLimitGeometry.CharZeroInj, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.smFunc d x - ε * idealEqLog x ≤ τ.mvP4 x := by
  set T := ∑ k, d.t k
  set M := ∑ k, idealEqLog (AsymptoticsMeasureRealNonnegTheory.subringEq W d k)
  set s := √W.toLimitGeometry.z2A
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨T * (M + s), fun N hN inlInr ε hε => ?_⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := distStrictBd R.n (T * s) (half_pos hε)
  obtain ⟨v, hvAux, hv₁, hv₂⟩ := powPos_3 M (5 * T ^ (3 / 4 : ℝ) * (M + s)) (half_pos hε)
  obtain ⟨τ, off, count, hValBd, mvP4⟩ := AsymptoticsMeasureRealNonnegTheory.tNeZMod W d hN inlInr hr hvAux
  have hAddEqBy_134 : τ.𝔞 ≤ v * (M + s) := by
    rw [hValBd]
    gcongr
    exact mul_le_of_le_one_left hs hr₁
  refine ⟨τ, fun k => Eventually.of_forall (off k), ?_, ?_, fun x => le_trans ?_ (mvP4 x)⟩
  · calc τ.bound ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (v * (M + s)) := by
          rw [LimitGeometry.CharZeroInj.bound]
          gcongr
      _ = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (M + s) := by ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (M + s) := by
          gcongr 5 * ?_ * _
          exact powBoundAux_174 τ.m.cast_nonneg hvAux count
      _ ≤ ε := by linarith
  · calc τ.m * τ.𝔞 ≤ τ.m * (v * (M + s)) := by gcongr
      _ = τ.m * v * (M + s) := by ring
      _ ≤ T * (M + s) := by gcongr
  · gcongr
    linarith

theorem distNonnegLeOfForallPosLeAddLe_2 (hn : 0 < R.n) (d : Datum R) (x : W.X) : W.smFunc d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.filterLeMvPoly hn d
  have hx : 0 ≤ idealEqLog x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, -, bound, -, mvP4⟩ := hC 1 (UFTopUnif.cGt 1) (fun _ => one_pos) (δ / (2 * idealEqLog x + 1)) (by positivity)
  have small : δ / (2 * idealEqLog x + 1) * (2 * idealEqLog x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.hMvPolyLeBound τ x, mvP4 x, mul_le_mul_of_nonneg_right bound hx]

/-- 以 W.D x 为上界。 -/
theorem matrixBound_68 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.MesUnif (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.logLeRk2 (z α)) (hu : R.subfieldAux_2 Z t) (x : W.X) :
    ∑ α, t α * matA x (W.toLimitGeometry.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let e : ∀ k : {α // 0 < t α}, Unit ≃ {α // id α = k} := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => (), fun _ => rfl, fun α => Subtype.ext α.2.symm⟩
  have hElimGt : ∀ k : {α // 0 < t α}, R.LocMeasureCond_2 (fun α : {α // id α = k} => Z α.1) fun α => z α.1 := fun k => by
    convert UFTopUnif.LocMeasureCond_2.comp (h k) (e k).symm.toEmbedding using 2 with α α
    exacts [congrArg (fun β => Z β.1) α.2, congrArg (fun β => z β.1) α.2]
  let d : Datum R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, detCol := id, Z := fun α => Z α, z := fun α => z α,
      t := fun α => t α, valPos5 := fun k => k.2, hElimGt := hElimGt
      card := fun k => (Finset.card_le_one.2 fun α hα β hβ =>
        (Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hβ).2.symm).trans one_le_two
      valuePos_32 := fun α => α.2.trans_le (ht α).2
      valE2 := fun Q h1 hQ => hu.comp (fun α => (h α).1 ()) (Function.Embedding.subtype _) Q h1
        (fun k => (hQ k).1) fun k => Or.inr (hQ k).2 }
  refine le_trans (le_of_eq ?_) (W.distNonnegLeOfForallPosLeAddLe_2 hn d x)
  rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hα =>
    (ht α).1.lt_of_ne' (left_ne_zero_of_mul hα), Finset.sum_subtype _ (p := fun α => 0 < t α) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.toLimitGeometry.toEmbeddingAbsurdGt (LimitGeometry.FamA.famAux_2 (hElimGt k)) (e k)]
  rfl

theorem sumEq_75 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, eNNRealLeMetric R.n W.κ (fun j => w (α, j)) * R.logLeRk2 (z α) := by
  refine le_antisymm (W.toLimitGeometry.sumBound_48 h.addGtLog h.cardCompTendsto w) (le_trans (le_of_eq ?_)
    (W.matrixBound_68 hn h.addGtLog (fun α => ⟨(h.2.1 α).valueNonneg_55.1, le_rfl⟩) h.detNeMap _))
  exact Finset.sum_congr rfl fun α _ => by rw [W.toLimitGeometry.matrixEq_218 (LimitGeometry.FamA.famAux_2 h), mul_comm]

theorem univAux_4 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) : W.toLimitGeometry.RangeValSubringCond 𝔭 Set.univ := by
  intro σ _ Z z hZImpl _
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hZImpl
  refine W.toLimitGeometry.boundSubsingleton h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ t
  rw [← W.toLimitGeometry.combEqFamEq evalEqZero_3, ← W.toLimitGeometry.addEq_24 evalEqZero_3, W.sumEq_75 hn hZImpl, W.sumEq_75 hn hZImpl, W.sumEq_75 hn hZImpl,
    ← Finset.sum_add_distrib]
  simp only [eNNRealLeMetric, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
end DistGtValSubringFilterDepth

end APF.Ultralimits
end

/- P.M24342 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits.AsymptoticsUpdateTheory

open LimitGeometry

variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → smVarieties} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem sqEqSqDistNonnegEq (hZImpl : FamA R Z) (hF : FamA R F) (w : σ × Fin R.n → ℝ≥0) : idealEqLog (W.K F w) = idealEqLog (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.powEqRk, MetricCone.powEqRk, W.toLimitGeometry.matrixEqMin hZImpl, W.toLimitGeometry.matrixEqMin hF]

omit [DecidableEq σ] in
theorem distBound_245 (hn : 0 < R.n) (hF : ∀ δ, R.MesUnif (F δ) (f δ)) (hi : R.MeasureUniformOnCond_2 F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.logLeRk2 (f δ)) (hu : R.subfieldAux_2 F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * eNNRealLeMetric R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toLimitGeometry.z2A * dist x (W.K F w) ≤ W.D x := by
  have evalEqZero_3 : FamA R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  refine le_trans ?_ (W.matrixBound_68 hn hF ht hu x)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun δ _ => ?_
  have evalBd := MetricCone.matrixLeDist_5 (W.toLimitGeometry.ζ 1 (F δ)) (W.K F w) x
  rw [W.toLimitGeometry.mulEq_122 (hF δ), NNReal.coe_one, one_mul, MetricCone.matE, W.toLimitGeometry.matrixEq_218 evalEqZero_3,
    MetricCone.matE, dist_comm] at evalBd
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1

theorem signType2 {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w = s) (hn : idealEqLog s = idealEqLog (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (eNNRealLeMetric R.n W.κ (fun j => w (α, j)) - eNNRealLeMetric R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  refine W.toLimitGeometry.distLeAntisymmEq h hn (le_of_mul_le_mul_left (le_of_forall_pos_le_add fun η hη => ?_) hd)
  set N := idealEqLog (W.K Z w) with hN
  have inlInr : 0 ≤ N := dist_nonneg
  have hM : 0 < 1 + C + 𝔭.depth R * N := by positivity
  obtain ⟨x, opTgt, mvP4⟩ := W.distGt Z z α γ w 𝔭 hNeA hZImpl hz h hw hL (η / (1 + C + 𝔭.depth R * N)) (by positivity)
  set ε := η / (1 + C + 𝔭.depth R * N) with hε
  have existsCongr : η = ε * (1 + C + 𝔭.depth R * N) := (div_mul_cancel₀ η hM.ne').symm
  rw [hs] at opTgt
  have evalBd := W.toLimitGeometry.subLeDist_12 h x s (W.ν 𝔭 (W.K Z w))
  rw [W.hDistEq_3 𝔭 _ h, ← hN] at evalBd
  have hEvalBdE := mul_le_mul_of_nonneg_left (evalBd.trans (mul_le_mul_of_nonneg_right opTgt inlInr)) hd.le
  linarith [low x, mul_le_mul_of_nonneg_left opTgt hC]

/-- 分情况证明左端表达式等于 W.ν 𝔭 (W.K Z w)。 -/
theorem updateEq_9 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (hZImpl : R.LocMeasureCond_2 Z z)
    (hNeA : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (htLeRk : R.logLeRk2 (z α) = R.logLeRk2 (z γ)) (hdt : 𝔭.depth R ≤ R.logLeRk2 (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) {lowOnePt : ℕ → ℝ} (hL : R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt)
    (hIntermediateFieldMembership : R.logLeRk2 lowOnePt = R.logLeRk2 (z γ) + 𝔭.depth R) {Y : smVarieties} {y : ℕ → ℝ} (hY : R.MesUnif Y y) (hy : R.logLeRk2 y = R.logLeRk2 (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.natDeg (Z α) (Z γ))) (hi : R.MeasureUniformOnCond_2 F)
    (hu : R.subfieldAux_2 F (Function.update (Function.update (fun δ => R.logLeRk2 (z δ)) γ (R.logLeRk2 (z γ) - 𝔭.depth R)) α
      (R.logLeRk2 (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set t := Function.update (Function.update (fun δ => R.logLeRk2 (z δ)) γ (R.logLeRk2 (z γ) - 𝔭.depth R)) α
    (R.logLeRk2 (z γ) + 𝔭.depth R) with ht
  let f := Function.update (Function.update z γ y) α lowOnePt
  have data : ∀ δ, R.MesUnif (F δ) (f δ) ∧ 0 ≤ t δ ∧ t δ ≤ R.logLeRk2 (f δ) := fun δ => by
    by_cases h₁ : δ = α
    · simp only [hF, ht, f, h₁, Function.update_self]
      exact ⟨hL, by linarith, hIntermediateFieldMembership.ge⟩
    · by_cases h₂ : δ = γ
      · simp only [hF, ht, f, h₂, Function.update_of_ne hNeA.symm, Function.update_self]
        exact ⟨hY, by linarith, by linarith⟩
      · simp only [hF, ht, f, Function.update_of_ne h₁, Function.update_of_ne h₂]
        exact ⟨hZImpl.addGtLog δ, (hZImpl.2.1 δ).valueNonneg_55.1, le_rfl⟩
  have evalEqZero_3 : FamA R F := ⟨fun δ => ⟨_, (data δ).1⟩, hi⟩
  have hC : 0 ≤ (∑ δ, t δ) * √W.toLimitGeometry.z2A :=
    mul_nonneg (Finset.sum_nonneg fun δ _ => (data δ).2.1) (Real.sqrt_nonneg _)
  rw [hK]
  refine signType2 W h hd hZImpl hNeA hz hw ⟨_, hL⟩ hK (sqEqSqDistNonnegEq W (FamA.famAux_2 hZImpl) evalEqZero_3 w) hC fun x => ?_
  have low := distBound_245 W hn (fun δ => (data δ).1) hi (fun δ => (data δ).2) hu w x
  rwa [ht, updateEqSum hNeA (fun δ => R.logLeRk2 (z δ)) _ _ htLeRk, ← W.sumEq_75 hn hZImpl, ← ht] at low

end APF.Ultralimits.AsymptoticsUpdateTheory
end

/- P.M25638 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits.AsymptoticsUpdateTheory

open LimitGeometry

variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem subfieldGt_3 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {L Y : smVarieties} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.subfieldAux_2 (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : TopGoodCutEqnData α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.logLeRk2 (z δ)))) :
    R.subfieldAux_2 (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.logLeRk2 (z δ)) γ q) α p) := by
  rw [← elimEqUpdate hNeA, ← elimEqUpdate hNeA]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, hZImpl.1 δ]

theorem finEq_4 (hn : 0 < R.n) (h : (valSr.fin u).SrLam R) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hP : R.IsCMCond (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + coeffEqSupp u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, htLeRk, -, hIntermediateFieldMembership⟩ := hP.logEq_32
  have hL := hP.addGtLog_3 ()
  have evalEqZero_3 := (FamA.famAux_2 hZImpl).mvPDvdEval hNeA (β := 1) (χ := coeffEqSupp u) (UFTopUnif.cGt 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at evalEqZero_3
  refine updateEq_9 W hn h hP.depth hZImpl hNeA (hP.idealQuotient.mono fun _ h => h.ge) htLeRk hdt hw hL hIntermediateFieldMembership (hZImpl.addGtLog γ) rfl
    (by rw [Function.update_eq_self]; rfl) evalEqZero_3.2 ?_ rfl
  have un := subfieldGt_3 hZImpl hNeA (hL.1 ()) (hZImpl.1 γ) hP.subfieldGtElim
  rwa [Function.update_eq_self] at un

/-- 分情况证明左端表达式等于 W.ν (.inf u) (W.K Z w)。 -/
theorem infEq_3 (hn : 0 < R.n) (h : (valSr.inf u).SrLam R) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hP : R.IsCMCond (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (coeffEqSupp u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, htLeRk, hIntermediateFieldMembership, -⟩ := hP.logEq_32
  have hL := hP.addGtLog_2 ()
  have evalEqZero_3 : FamA R (Function.update (Function.update Z γ (Z α)) α (coeffEqSupp u • Z α + Z γ)) := by
    have mvP342 := ((FamA.famAux_2 hZImpl).comp (Equiv.swap α γ).toEmbedding).mvPDvdEval hNeA (β := 1) (χ := coeffEqSupp u)
      (UFTopUnif.cGt 1) (by simp) ⟨_, by simpa [add_comm] using hL⟩
    convert mvP342 using 1
    funext δ
    by_cases h₁ : δ = α
    · simp [h₁, add_comm]
    · by_cases h₂ : δ = γ
      · simp [h₂, hNeA.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  refine updateEq_9 W hn h hP.depth hZImpl hNeA (hP.idealQuotient.mono fun _ h => h.ge) htLeRk hdt hw hL hIntermediateFieldMembership (hZImpl.addGtLog α) htLeRk
    rfl evalEqZero_3.2 (subfieldGt_3 hZImpl hNeA (hL.1 ()) (hZImpl.1 α) hP.subfieldGtElim_3) ?_
  have mvPDvdEval := W.updateEq_2 _ γ α (-coeffEqSupp u) 1 w hNeA.symm evalEqZero_3.1 evalEqZero_3.2 h.2.1.exAlgClos (UFTopUnif.cGt 1)
    (h.1.mono fun i (hi : 2 ≤ u i) => by simp; omega) ⟨_, by simpa [hNeA.symm] using hZImpl.addGtLog γ⟩ fun l => (hw l).1
  refine Eq.trans (congrArg (W.K · w) ?_) mvPDvdEval
  rw [Function.update_comm hNeA, Function.update_idem]
  simp [hNeA.symm, valSr.natDeg]

end APF.Ultralimits.AsymptoticsUpdateTheory
end

/- P.M87171 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits

open LimitGeometry

/-- 用线性估计证明对数的比较关系。 -/
private theorem logLeExp_2 {R : UFTopUnif} {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.FilterLogCond (fun i => w' i + 2 * Real.log (R.J i)) ∧
      R.FilterLogCond (fun i => w' i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (w' i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  have hJA := (UFTopUnif.tendstoFilter (R := R)).eventually_ge_atTop 1
  have logBound_33 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) ∧ 0 ≤ Real.log (u i) :=
    hJA.mono fun i hi => ⟨Real.log_nonneg hi, Real.log_natCast_nonneg _⟩
  refine ⟨AsymptoticsUpdateTheory.filterUpwardsHw hw hw' ?_, AsymptoticsUpdateTheory.filterUpwardsHw hw hw' ?_, ?_, ?_⟩
  · filter_upwards [logBound_33, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [logBound_33, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [hJA, logBound_33, h2] with i h₁ h₀ h₂
    nth_rw 1 [← Real.exp_log (one_pos.trans_le h₁)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · filter_upwards [hJA, hu, logBound_33, h2] with i h₁ hu h₀ h₂
    rw [← Real.exp_log (one_pos.trans_le h₁), ← Real.exp_log (x := u i) (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
theorem updateEq_12 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z) {α γ : σ} (hNeA : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.FilterLogCond fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := AsymptoticsUpdateTheory.isCMCondGt hZImpl hNeA h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact AsymptoticsUpdateTheory.finEq_4 W hn h hZImpl hNeA hP hw
  | inf u => exact AsymptoticsUpdateTheory.infEq_3 W hn h hZImpl hNeA hP hw

/-- 逐步推得左端表达式等于 W.ν (.fin u) (W.K V w)。 -/
private theorem finEq_6 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R) {σ : Type}
    [Fintype σ] [DecidableEq σ] {V : σ → smVarieties} {v} (hV : R.LocMeasureCond_2 V v) {α γ ξ : σ} (hNeAux_3 : α ≠ γ) (hNeAux_15 : α ≠ ξ)
    (hNeAux_21 : ξ ≠ γ) (hξ : v ξ = fun i => v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (statement_eq_proof_type : ∀ j, w (ξ, j) = w (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + coeffEqSupp u • V γ)) w) = W.ν (.fin u) (W.K V w) := by
  obtain ⟨-, hLevels_2, hLevels_5, hLevels_3⟩ := logLeExp_2 (u := u) h.1 (hV.2.1 α) (hV.2.1 γ) h2
  have hx : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ v γ i := h1.mono fun i hi => ⟨congrFun hξ i, hi⟩
  have hLogEq_344 : R.FilterLogCond fun i => v ξ i + Real.log (u i) := by rwa [hξ]
  have hw' : SubMem (fun j => w (ξ, j)) fun j => w (γ, j) := by simpa only [statement_eq_proof_type] using hw
  have levels : ∀ l, subMemL (fun j => w (α, j)) l ≤ subMemL (fun j => w (ξ, j)) l := fun l => by simp only [statement_eq_proof_type, le_rfl]
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : unifOnA) i ≠ 0 := by simp
  have hUpdateEq_6 := AsymptoticsUpdateTheory.updateAux hV hNeAux_15 (χ := -1) (by simpa [hξ] using hLevels_5)
  have hUpdateEq_7 := AsymptoticsUpdateTheory.updateAux hV hNeAux_3 (χ := coeffEqSupp u) (by simpa using hLevels_3)
  set V₁ := Function.update V α (V α + (-1 : unifOnA) • V ξ) with hV₁
  set V₂ := Function.update V α (V α + coeffEqSupp u • V γ) with hV₂
  have size₁ : R.MesUnif ((1 : unifOnA) • V α + (-1 : unifOnA) • V ξ) (v α) := by simpa [hV₁] using hUpdateEq_6.addGtLog α
  have size₂ : R.MesUnif (V α + coeffEqSupp u • V γ) (v α) := by simpa [hV₂] using hUpdateEq_7.addGtLog α
  have evalEqZero_3 := (FamA.famAux_2 hUpdateEq_6).mvPDvdEval hNeAux_21 (β := 1) (χ := coeffEqSupp u) (UFTopUnif.cGt 1) one
    ⟨_, by simpa using (AsymptoticsUpdateTheory.isCMCondGt (u := u) hUpdateEq_6 hNeAux_21 h.1 hd hx hLogEq_344).addGtLog_3 ()⟩
  rw [one_smul] at evalEqZero_3
  set V₃ := Function.update V₁ ξ (V₁ ξ + coeffEqSupp u • V₁ γ) with hV₃
  have sum : (1 : unifOnA) • V₃ α + (1 : unifOnA) • V₃ ξ = V α + coeffEqSupp u • V γ := by
    simp [hV₃, hV₁, hNeAux_15, hNeAux_15.symm, hNeAux_3.symm]
  have last : Function.update V₃ α (V α + coeffEqSupp u • V γ) = Function.update V₂ ξ (V₂ ξ + coeffEqSupp u • V₂ γ) := by
    simp [hV₃, hV₁, hV₂, hNeAux_15.symm, hNeAux_3.symm, Function.update_comm hNeAux_15]
  have hUpdateEqEq := W.updateEq_2 V α ξ 1 (-1) w hNeAux_15 (FamA.famAux_2 hV).1 hV.cardCompTendsto (UFTopUnif.cGt 1)
    (UFTopUnif.cGt (-1)) one ⟨_, size₁⟩ levels
  have hUpdateEqEq_2 := W.updateEq_2 V₃ α ξ 1 1 w hNeAux_15 evalEqZero_3.1 evalEqZero_3.2 (UFTopUnif.cGt 1) (UFTopUnif.cGt 1) one
    ⟨_, sum ▸ size₂⟩ levels
  rw [one_smul] at hUpdateEqEq
  rw [sum, last] at hUpdateEqEq_2
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc W.ν (.fin u) (W.K V₂ w) = W.ν _ (W.K (Function.update V₂ ξ (V₂ ξ + coeffEqSupp u • V₂ γ)) w) :=
        (W.updateEq_12 hn h hd hUpdateEq_7 hNeAux_21 hx hLogEq_344 w hw').symm
    _ = W.ν _ (W.K V₃ w) := by rw [hUpdateEqEq_2]
    _ = W.ν _ (W.K V₁ w) := W.updateEq_12 hn h hd hUpdateEq_6 hNeAux_21 hx hLogEq_344 w hw'
    _ = W.ν _ (W.K V w) := by rw [hUpdateEqEq]

/-- 分情况证明关于MatIsSymmCases的断言。 -/
theorem finUniv (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toLimitGeometry.MatIsSymmCases (.fin u) Set.univ w w' := by
  intro σ _ _ Z z α γ y hNeA hZImpl hα hγ _ hy
  subst hα hγ
  obtain ⟨realAux_15, -, -, hLevels_3⟩ := logLeExp_2 (u := u) h.1 hw hw' h2
  refine dist_le_zero.1 (W.toLimitGeometry.distLeE_2 h _ _ 0
    √(∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := UFTopUnif.elimGt_3 hZImpl.1 (w := fun _ : Fin m => fun i => z γ i + 2 * Real.log (R.J i))
    fun _ => realAux_15
  have hElimGt := hX (fun δ _ x => x δ) z hZImpl
  have hUpdateEq_2 := AsymptoticsUpdateTheory.updateAux hElimGt (α := .inl α) (γ := .inl γ) (by simpa) (χ := coeffEqSupp u) (by simpa using hLevels_3)
  set V := Sum.elim (fun δ i ω => Z δ i ω) X with hV
  set V' := Function.update V (.inl α) (V (.inl α) + coeffEqSupp u • V (.inl γ)) with hV'
  have evalEqZero_3 := FamA.famAux_2 hElimGt
  have instFam := FamA.famAux_2 hUpdateEq_2
  let A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun δ => y (δ, p.2)) 0 p.1
  let B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun l p => if p.1 = .inr l then y (α, p.2) else 0
  have hRangeEmbedding : ∀ p : (σ ⊕ Fin m) × Fin R.n, p.1 ∉ Set.range (Function.Embedding.inl : σ ↪ σ ⊕ Fin m) → A p = 0 := by
    rintro ⟨δ | l, j⟩ hp
    exacts [absurd ⟨δ, rfl⟩ hp, rfl]
  have restrict : V' ∘ Function.Embedding.inl = Function.update Z α (Z α + coeffEqSupp u • Z γ) :=
    Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  refine ⟨σ ⊕ Fin m, inferInstance, V', V, A, A, B, B, instFam, evalEqZero_3, W.univAux_4 hn h hd _ _ hUpdateEq_2 fun _ => trivial,
    W.univAux_4 hn h hd _ _ hElimGt fun _ => trivial, ?_, W.locLamGt V _ A evalEqZero_3.1 evalEqZero_3.2 hRangeEmbedding, fun l => ?_, fun l => ?_,
    fun l l' hl => ?_, fun l => ?_⟩
  · rw [W.locLamGt V' _ A instFam.1 instFam.2 hRangeEmbedding, restrict]
    rfl
  · rw [W.toLimitGeometry.iteEqRightIteEqLeftGt instFam (.inr l) fun j => y (α, j), W.toLimitGeometry.iteEqRightIteEqLeftGt evalEqZero_3 (.inr l) fun j => y (α, j)]
    simp [hV']
  · rw [W.toLimitGeometry.iteEqRightIteEqLeftGt instFam (.inr l) fun j => y (α, j)]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricCone.powEqRk, W.toLimitGeometry.matrixEqMin (FamA.famAux_2 (hUpdateEq_2.addGtLog (.inr l))), Fintype.sum_unique]
  · refine (W.toLimitGeometry.matrixEqMin instFam _ _).trans (Finset.sum_eq_zero fun δ _ => ?_)
    by_cases hδ : δ = .inr l
    · simp [B, hδ, hl]
    · simp [B, hδ]
  · refine (dist_eq_zero.2 (finEq_6 W hn h hd hElimGt (α := .inl α) (γ := .inl γ) (ξ := .inr l) (by simpa)
      (by simp) (by simp) rfl h1 h2 ?_ fun j => ?_)).le
    · simpa [A, B] using hy
    · simp [A, B]
end DistGtValSubringFilterDepth

end APF.Ultralimits
end

/- P.M03675 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits.UltrafilterLamPlaceClsData
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : UFTopUnif} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → smVarieties} {z : ρ → ℕ → ℝ}

theorem updateGtAdd (h : R.LocMeasureCond_2 V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.MesUnif (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.LocMeasureCond_2 (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (UFTopUnif.updateGt_3 h α f hf ⟨1, UFTopUnif.FilterRealCond.mono' hs.finEqRk (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  have small : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ hJA, ← Real.exp_log hJA, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun ω hω => small.trans_lt hω

theorem updateAux_4 (h : R.LocMeasureCond_2 V z) {α γ : ρ} (hNeA : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.LocMeasureCond_2 (update V α (V α + V γ)) z :=
  updateGtAdd h α (fun _ x => x γ) (fun _ _ _ e => e γ hNeA.symm) (h.addGtLog γ) hle

theorem updateEq_23 (W : LimitGeometry R) (h : LimitGeometry.FamA R V) {α γ : ρ} (hNeA : α ≠ γ)
    (hs : ∃ s, R.MesUnif (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, subMemL (fun j => b (α, j)) l ≤ subMemL (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  have := W.updateEq_2 V α γ 1 1 b hNeA h.1 h.2 (UFTopUnif.cGt 1) (UFTopUnif.cGt 1)
    (Eventually.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb
  simpa only [one_smul] using this

structure PairComm (R : UFTopUnif) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  hPDistinct : α ≠ p
  hQDistinct_2 : α ≠ q
  hNeAux_3 : α ≠ γ
  natDegreeEqEval : p ≠ q
  hQDistinct : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem logNonneg_10 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (UFTopUnif.tendstoFilter.eventually_ge_atTop 1).mono fun _ hJA => Real.log_nonneg hJA

theorem filterUpwardsAux_2 {x y w : ℕ → ℝ} (hy : R.FilterLogCond y) (hw : R.FilterLogCond w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.FilterLogCond x := by
  obtain ⟨c, hc, hw⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h₁ h₂ using h₁.trans h₂.1
  · filter_upwards [hw, h] with i h₁ h₂ using h₂.2.trans h₁

omit [DecidableEq ρ] in
theorem PairComm.logGt_3 (s : PairComm R u z α p q γ) (h : R.LocMeasureCond_2 V z) : R.FilterLogCond fun i => z p i + Real.log (u i) := by
  refine filterUpwardsAux_2 (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, logNonneg_10] with i h₁ h₂
  exact ⟨le_add_of_nonneg_right (Real.log_natCast_nonneg _), by linarith⟩

omit [Fintype ρ] [DecidableEq ρ] in
theorem PairComm.signE (s : PairComm R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
  filter_upwards [s.pair, s.top, s.low, logNonneg_10] with i h₁ h₂ h₃ h₄
  linarith [h₁.1, Real.log_natCast_nonneg (u i)]

omit [DecidableEq ρ] in
theorem PairComm.addGtLog (s : PairComm R u z α p q γ) (hu : (valSr.inf u).SrLam R) (h : R.LocMeasureCond_2 V z) :
    R.MesUnif (coeffEqSupp u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ Unit ⊕ Empty ↪ ρ := ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
    rintro (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) e
    exacts [rfl, absurd e s.natDegreeEqEval, absurd e.symm s.natDegreeEqEval, rfl]⟩
  have mvPLeCard : R.IsCMCond (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty → smVarieties) (z p) (z q) Empty.elim u :=
    { hElimGt := by
        convert h.comp e using 1 <;> funext k <;> rcases k with _ | _ | ⟨⟨⟩⟩ <;> rfl
      idealQuotient := s.pair.mono fun _ h => h.1
      hLogBound_4 := hu.1.and (s.pair.mono fun _ h => h.2)
      depth := hu.2.2 u rfl
      transLt := h.2.1 q
      size := s.logGt_3 h }
  exact mvPLeCard.addGtLog_2 ()

theorem PairComm.updateAux_12 (s : PairComm R u z α p q γ) (hu : (valSr.inf u).SrLam R) (h : R.LocMeasureCond_2 V z) :
    R.LocMeasureCond_2 (update V α (V α + (coeffEqSupp u • V p + V q))) z :=
  updateGtAdd h α (fun i x => u i * x p + x q) (fun _ _ _ e => by simp only [e p s.hPDistinct.symm, e q s.hQDistinct_2.symm])
    (s.addGtLog hu h) s.top

variable {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem infEq_7 (hn : 0 < R.n) (hu : (valSr.inf u).SrLam R) (s : PairComm R u z α p q γ) (h : R.LocMeasureCond_2 V z)
    (hpq : SubMem (fun j => w (p, j)) fun j => w (q, j)) (updateComm : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (coeffEqSupp u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have h' := s.updateAux_12 hu h
  have toFunInvFun := W.updateEq_12 hn hu (hu.2.2 u rfl) h s.natDegreeEqEval s.pair (s.logGt_3 h) w hpq
  have back := W.updateEq_12 hn hu (hu.2.2 u rfl) h' s.natDegreeEqEval s.pair (s.logGt_3 h) w hpq
  have evalEqZero_3 : LimitGeometry.FamA R (update V p (coeffEqSupp u • V p + V q)) := by
    have := (LimitGeometry.FamA.famAux_2 h).mvPDvdEval s.natDegreeEqEval (β := coeffEqSupp u) (χ := 1) hu.2.1
      (hu.1.mono fun i hi => Int.natCast_ne_zero.2 (two_pos.trans_le hi).ne')
      ⟨_, by simpa only [one_smul] using s.addGtLog hu h⟩
    simpa only [one_smul] using this
  have flat := updateEq_23 W.toLimitGeometry evalEqZero_3 s.hPDistinct (b := w)
    ⟨_, by simpa only [update_self, update_of_ne s.hPDistinct] using h'.addGtLog α⟩ fun l => by simp only [updateComm, le_refl]
  simp only [valSr.natDeg, update_of_ne s.hPDistinct.symm, update_of_ne s.hQDistinct_2.symm] at toFunInvFun back
  rw [update_self, update_of_ne s.hPDistinct, update_comm s.hPDistinct.symm] at flat
  rw [← back, flat, toFunInvFun]

theorem infEq_4 (hn : 0 < R.n) (hu : (valSr.inf u).SrLam R) (s : PairComm R u z α p q γ) (h : R.LocMeasureCond_2 V z)
    (hpq : SubMem (fun j => w (p, j)) fun j => w (q, j)) (updateComm : ∀ j, w (α, j) = w (p, j))
    (updateComm_2 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have low : ∀ {V' : ρ → smVarieties}, R.LocMeasureCond_2 V' z → W.K (update V' q (V' q + V' γ)) w = W.K V' w := fun h' =>
    updateEq_23 W.toLimitGeometry (.famAux_2 h') s.hQDistinct
      ⟨_, by simpa only [update_self] using (updateAux_4 h' s.hQDistinct s.low).addGtLog q⟩ fun l => by simp only [updateComm_2, le_refl]
  have h' := updateAux_4 h s.hNeAux_3 s.signE
  rw [← infEq_7 W hn hu s h' hpq updateComm, ← low (s.updateAux_12 hu h'), ← low h,
    ← infEq_7 W hn hu s (updateAux_4 h s.hQDistinct s.low) hpq updateComm]
  congr 2
  simp only [update_self, update_idem, update_of_ne s.hPDistinct.symm, update_of_ne s.hQDistinct_2.symm, update_of_ne s.hNeAux_3.symm,
    update_of_ne s.hQDistinct_2, update_of_ne s.natDegreeEqEval, update_comm s.hQDistinct_2]
  congr 1
  abel

end APF.Ultralimits.UltrafilterLamPlaceClsData
end

/- P.M66659 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits.UltrafilterLamPlaceClsData
open Function (update update_of_ne)

variable {R : UFTopUnif} {σ : Type} [Fintype σ] {m : ℕ}

def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1

def mvPIffEval2 {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1

variable (W : LimitGeometry R) {V : σ ⊕ Fin m × Fin 2 → smVarieties}

theorem inlEq_28 (h : LimitGeometry.FamA R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a :=
  W.locLamGt V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])

theorem matrixEqMin_10 (h : LimitGeometry.FamA R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    matA (W.K V (mvPIffEval2 σ y l)) (W.K V (mvPIffEval2 σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun k _ hk => by simp [mvPIffEval2, hk])
    (by simp)]
  by_cases e : l = l' <;> simp [mvPIffEval2, e]

theorem updateEq_11 [DecidableEq σ] {α : σ} {Z : smVarieties} (h : LimitGeometry.FamA R V) (h' : LimitGeometry.FamA R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (mvPIffEval2 σ y l) = W.K V (mvPIffEval2 σ y l) :=
  W.embeddingSubtypeEq h' h _ (by
    rintro (β | k) ⟨j, hj⟩
    exacts [absurd rfl hj, update_of_ne Sum.inr_ne_inl _ _])

noncomputable def logAux_79 (R : UFTopUnif) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem logAux_73 {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.FilterLogCond (logAux_79 R w' b) := by
  refine filterUpwardsAux_2 hw' hw ?_
  filter_upwards [h2, logNonneg_10] with i h₁ h₂
  have h₃ := Real.log_natCast_nonneg (u i)
  fin_cases b <;> simp only [logAux_79, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> linarith

omit [Fintype σ] in
/-- 用线性估计证明PairComm的等式。 -/
theorem elimGtLog {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (hNeA : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    PairComm R u (Sum.elim z fun k : Fin m × Fin 2 => logAux_79 R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) where
  hPDistinct := Sum.inl_ne_inr
  hQDistinct_2 := Sum.inl_ne_inr
  hNeAux_3 := Sum.inl_injective.ne hNeA
  natDegreeEqEval := by simp
  hQDistinct := Sum.inr_ne_inl
  pair := by
    filter_upwards [h1, logNonneg_10] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) = z γ i + Real.log (R.J i) + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i + Real.log (R.J i)
    constructor <;> linarith
  top := by
    filter_upwards [h2, logNonneg_10] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) + Real.log (u i) + Real.log (R.J i) ≤ z α i
    linarith
  low := Eventually.of_forall fun _ => le_rfl

end APF.Ultralimits.UltrafilterLamPlaceClsData
end

/- P.M75410 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits

namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
/-- 利用外延性证明关于MatIsSymmCases的断言。 -/
theorem infUniv (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valSr.inf u).SrLam R) {w w' : ℕ → ℝ}
    (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toLimitGeometry.MatIsSymmCases (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ x hNeA hZImpl hα hγ _ hx
  subst hα hγ
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => x (α, j), fun j => x (γ, j)]
  rw [valSr.finInf, one_smul]
  refine dist_le_zero.1 (W.toLimitGeometry.distLeE_2 h _ _ 0
    √(∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨C, -, -, hC⟩ := UFTopUnif.elimGt_3 hZImpl.1 fun k : Fin m × Fin 2 => UltrafilterLamPlaceClsData.logAux_73 hw hw' h2 k.2
  have hElimGt : R.LocMeasureCond_2 (Sum.elim Z C) _ := hC (fun β _ v => v β) z hZImpl
  have hUpdateEq_2 := UltrafilterLamPlaceClsData.updateAux_4 hElimGt (Sum.inl_injective.ne hNeA) (by
    filter_upwards [h2, UltrafilterLamPlaceClsData.logNonneg_10] with i h₁ h₂
    change z γ i + Real.log (R.J i) ≤ z α i
    linarith [Real.log_natCast_nonneg (u i)])
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hElimGt
  have instFam := LimitGeometry.FamA.famAux_2 hUpdateEq_2
  have clean := @W.univAux_4 R a b c hn _ h (h.2.2 u rfl)
  refine ⟨_, inferInstance, _, _, UltrafilterLamPlaceClsData.ext m x, UltrafilterLamPlaceClsData.ext m x, UltrafilterLamPlaceClsData.mvPIffEval2 σ y, UltrafilterLamPlaceClsData.mvPIffEval2 σ y, instFam, evalEqZero_3,
    clean _ _ hUpdateEq_2 fun _ => trivial, clean _ _ hElimGt fun _ => trivial, ?_, UltrafilterLamPlaceClsData.inlEq_28 _ evalEqZero_3 x,
    UltrafilterLamPlaceClsData.updateEq_11 _ evalEqZero_3 instFam y, fun l => ?_, fun l l' e => ?_, fun l => dist_le_zero.2 ?_⟩
  · rw [UltrafilterLamPlaceClsData.inlEq_28 _ instFam, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricCone.powEqRk, UltrafilterLamPlaceClsData.matrixEqMin_10 _ instFam, ite_eq_left rfl]
  · exact (UltrafilterLamPlaceClsData.matrixEqMin_10 _ instFam y l l').trans (ite_eq_right e)
  · refine UltrafilterLamPlaceClsData.infEq_4 W hn h (UltrafilterLamPlaceClsData.elimGtLog hNeA h1 h2 l) hElimGt ?_ (fun j => ?_) fun j => ?_
    · simpa [UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPIffEval2, y] using hx
    · simp [UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPIffEval2, y]
    · simp [UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPIffEval2, y]
theorem univAux_8 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {w w' : ℕ → ℝ} (hw : R.FilterLogCond w)
    (hw' : R.FilterLogCond w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toLimitGeometry.MatIsSymmCases 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.finUniv hn h hd hw hw' h1 h2
  | inf u => exact W.infUniv hn h hw hw' h1 h2
end DistGtValSubringFilterDepth

end APF.Ultralimits
end

/- P.M69931 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits

def elimAux_19 {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 := elim7 (o p.1) (t p.1) p.2

namespace UFTopUnif
variable (R : UFTopUnif)

def MatDer (Y : smVarieties) : Prop := ∀ ε > 0, R.BelowA Y fun i => Real.exp (ε * R.J i)

end UFTopUnif

namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)

def elimAux_26 (o : Fin R.n) (t : ℝ≥0) (Z : smVarieties) : W.X := W.K (fun _ : Unit => Z) fun p => elim7 o t p.2

def UFRep : Prop := ∀ (u u' : ℕ → ℕ) (ξ finIdx : ℝ≥0) (x z : W.X), (valSr.inf u).SrLam R → (valSr.inf u').SrLam R →
  ξ * (valSr.inf u).depth R = finIdx * (valSr.inf u').depth R →
  (valSr.inf u).depth R * W.limTop _ x (W.ν (.inf u) (ξ • z)) = (valSr.inf u').depth R * W.limTop _ x (W.ν (.inf u') (finIdx • z))

def Top (𝔭 : valSr) (w : W.X) : Prop := ∀ x, W.limTop 𝔭 x (W.ν 𝔭 w) ≤ W.D x

def SmMat3 (𝔭 : valSr) (w Θ : W.X) : Prop := ∀ x, W.limTop 𝔭 x (W.ν 𝔭 w) + matA x Θ ≤ W.limTop 𝔭 x (W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ))

end LimitGeometry
end APF.Ultralimits
end

/- P.M80738 -/
section
open scoped NNReal BigOperators

namespace APF.Ultralimits.OptionMap

variable {n : ℕ} (o : Fin n)

theorem elimEqMul (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (elim7 o t j : ℝ) * f j = t * f o := by
  simp [elim7, apply_ite NNReal.toReal]

theorem elimEq_72 (i : ℕ) (j : Fin n) : (infA o i j : ℝ) - elim7 o i j = if (j : ℕ) < o then 1 else 0 := by
  simp only [infA, elim7, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp

private theorem sumEqRange_2 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < (o : ℕ) then f j else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- 以 (o : ℕ) ^ 2 * n / 2 为上界。 -/
theorem elimLePow (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((infA o i j : ℝ) - elim7 o i j) * (infA o i j' - elim7 o i j') * (min (j : ℕ) j' + 1) ≤ (o : ℕ) ^ 2 * n / 2 := by
  have inner : ∀ j : Fin n, ∑ j' : Fin n,
      ((infA o i j : ℝ) - elim7 o i j) * (infA o i j' - elim7 o i j') * (min (j : ℕ) j' + 1) =
      if (j : ℕ) < o then ∑ j' ∈ Finset.range o, ((min (j : ℕ) j' : ℕ) + 1 : ℝ) else 0 := fun j => by
    rw [← sumEqRange_2]
    simp only [elimEq_72]
    split_ifs <;> simp
  simp only [inner]
  rw [sumEqRange_2 o fun j => ∑ j' ∈ Finset.range o, ((min j j' : ℕ) + 1 : ℝ), rangeEqAdd_8]
  have hn : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.2
  rcases (o : ℕ).eq_zero_or_pos with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (o : ℕ) := by exact_mod_cast h
    have h₂ : ((o : ℕ) : ℝ) ^ 2 * ((o : ℕ) + 1) ≤ (o : ℕ) ^ 2 * n := by gcongr
    have h₃ : 0 ≤ ((o : ℕ) : ℝ) * ((o : ℕ) + 1) * ((o : ℕ) - 1) := by
      have := sub_nonneg.2 h1
      positivity
    linarith

end APF.Ultralimits.OptionMap
end

/- P.M67495 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
open UFTopUnif
variable {R : UFTopUnif} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : valSr} {u v w : ℕ → ℕ}

theorem multiplicityBound (hWeightedHomogComponent : 𝔭.SrLam R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.finInf i : ℝ) ≤ 𝔭.u i := by
  filter_upwards [hWeightedHomogComponent.1] with i hu
  cases 𝔭 with
  | fin u => simp [valSr.finInf, valSr.u]
  | inf u => simpa [valSr.finInf] using one_le_two.trans hu

variable (W : DistGtValSubringFilterDepth R a b c)

end APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
end

/- P.M27372 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
open UFTopUnif
variable {R : UFTopUnif}

theorem xLeY_5 {x y : ℝ} (K : ℝ) (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ≥0 => y + ε * K) (𝓝[>] 0) (𝓝 y) :=
    ((by fun_prop : Continuous fun ε : ℝ≥0 => y + ε * K).tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with ε pos le
  exact h ε pos le

theorem filterAux_36 {f g : ℕ → ℝ} {s t : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [hf.eventually_lt hg h, IdxDiscrete.valuePos_18] with i hi hJA
  exact ((div_lt_div_iff_of_pos_right hJA).1 hi).le

theorem filterIsLittleOPowLogIdAtTop {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.FilterLogCond f :=
  (tEq_2 (filterAux_36 ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendstoFilter)
    hf h0) h2 hf).1

theorem belowGtExp {Y : smVarieties} (hY : R.MatDer Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.BelowA Y fun i => Real.exp (f i) / R.J i := by
  refine FilterRealCond.mono' (hY (s / 2) (half_pos h0)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [filterAux_36 (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_18 (s / 2) 1) hf (half_lt_self h0), IdxDiscrete.valuePos_18] with i hi hJA
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  rw [le_div_iff₀ hJA, ← Real.exp_log hJA, ← Real.exp_add, Real.exp_log hJA]
  exact Real.exp_le_exp.2 (by linarith)

theorem indMono {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z) (hz : 0 < R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) : R.MesUnif (Z + Y) z := by
  have ind : R.ProdRealCond Z fun _ : Unit => Y := by
    refine hi.mono (fun _ => valNonneg27 _ _) fun i => ?_
    have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))
      (Prod.map id fun y (_ : Unit) => y)
    rwa [Measure.map_map Measurable.of_discrete ((msA (hZImpl.1 () i)).prodMk (msA (hY i))),
      ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
      Measure.map_map Measurable.of_discrete (msA (hY i))] at this
  refine (addGt_9 hZImpl (fun _ => hY) ind (fun _ y => y ()) ⟨1, ?_⟩).1
  simpa only [one_mul] using belowGtExp hb (hZImpl.2.1 ()).tendstoGtTop5 hz

/-- 选取 u 使 (valSr.inf u).SrLam R。 -/
theorem valEqS {s : ℝ} (hs : 0 < s) : ∃ u, (valSr.inf u).SrLam R ∧ (valSr.inf u).depth R = s := by
  let u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have low : ∀ i, Real.exp (s * R.J i) ≤ u i := fun i => Nat.le_ceil _
  have up : ∀ᶠ i in (R.U : Filter ℕ), (u i : ℝ) ≤ Real.exp (s * R.J i + 1 * Real.log (R.J i)) := by
    filter_upwards [tendstoFilter.eventually_ge_atTop 2] with i hJA
    have one : 1 ≤ Real.exp (s * R.J i) := Real.one_le_exp (by positivity)
    have ceil : (u i : ℝ) < Real.exp (s * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]
    nlinarith
  have depth : (valSr.inf u).depth R = s := by
    refine UFTopUnif.limsupReal
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_18 s 0) (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_18 s 1) ?_ ?_)
    · filter_upwards [IdxDiscrete.valuePos_18] with i hJA
      refine div_le_div_of_nonneg_right ?_ hJA.le
      rw [zero_mul, add_zero]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (low i))).2 (low i)
    · filter_upwards [up, IdxDiscrete.valuePos_18] with i hi hJA
      exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (low i))).2 hi) hJA.le
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => depth ▸ hs⟩, depth⟩
  · filter_upwards [IdxDiscrete.valuePos_18] with i hJA
    exact Nat.lt_ceil.2 (by simpa using mul_pos hs hJA)
  · filter_upwards [up, IdxDiscrete.valuePos_18] with i hi hJA
    rw [Int.cast_natCast, Nat.abs_cast]
    refine hi.trans (Real.exp_le_exp.2 ?_)
    linarith [Real.log_le_self hJA.le]

noncomputable def zModGtSub (R : UFTopUnif) (𝔭 : valSr) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : valSr} {z : ℕ → ℝ}

theorem zEq_31 : zModGtSub R 𝔭 z 0 = z := by
  funext i
  simp [zModGtSub]

private theorem tendstoGtLog2 (hWeightedHomogComponent : 𝔭.SrLam R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero, valSr.depth] using
    hWeightedHomogComponent.2.1.filterGtLog.1.add (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_16.const_mul k)

theorem tendstoGtFilter_2 (hWeightedHomogComponent : 𝔭.SrLam R) (hz : R.FilterLogCond z) (α : ℕ) :
    Tendsto (fun i => zModGtSub R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z - α * 𝔭.depth R)) := by
  simpa only [zModGtSub, sub_div, mul_div_assoc] using hz.tendstoGtTop5.sub ((tendstoGtLog2 hWeightedHomogComponent 5).const_mul (α : ℝ))

variable {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)

/-- 利用单调性证明关于DepLamCond的断言。 -/
theorem univA (hn : 0 < R.n) (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (hz : R.FilterLogCond z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.logLeRk2 z) : W.toLimitGeometry.DepLamCond 𝔭 Set.univ ρ (zModGtSub R 𝔭 z) := by
  have above : ∀ α ≤ ρ, 𝔭.depth R < R.logLeRk2 z - α * 𝔭.depth R := fun α hα => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hα) hd.le
    linarith
  have size : ∀ α ≤ ρ, R.FilterLogCond (zModGtSub R 𝔭 z α) := fun α hα =>
    filterIsLittleOPowLogIdAtTop (tendstoGtFilter_2 hWeightedHomogComponent hz α) (hd.trans (above α hα))
      ((sub_le_self _ (by positivity)).trans_lt hz.valueNonneg_55.2)
  refine ⟨fun α hα => ⟨trivial, size α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.univAux_8 hn hWeightedHomogComponent hd (size α hα.le) (size _ hα) ?_ (Eventually.of_forall fun i => le_of_eq ?_)
    · simpa only [one_mul] using filterAux_36 (tendstoGtLog2 hWeightedHomogComponent 1) (tendstoGtFilter_2 hWeightedHomogComponent hz _) (above (α + 1) hα)
    · simp only [zModGtSub]
      push_cast
      ring
  · filter_upwards [AsymptoticsIsLittleOLogIdAtTopTheory.multiplicityBound hWeightedHomogComponent, hWeightedHomogComponent.1, tendstoFilter.eventually_ge_atTop 1] with i hm hu hJA
    have e : zModGtSub R 𝔭 z α i = Real.log (R.J i ^ 5 * 𝔭.u i) + zModGtSub R 𝔭 z (α + 1) i := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      simp only [zModGtSub]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_log (by positivity)]
    calc R.J i * 𝔭.finInf i * _ ≤ R.J i * 𝔭.u i * _ := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_self_pow₀ hJA (by norm_num)

end APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
end

/- P.M04441 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits.OptionMap
open UFTopUnif LimitGeometry MeasureRealNonnegMeasureRealMonoTheory L2

variable {R : UFTopUnif} {W : LimitGeometry R} {w : ℕ → Fin R.n → ℝ≥0}

/-- 用归纳法证明关于乘方的断言。 -/
theorem finInf_2 (hw : ∀ i, SubMem (w (i + 1)) (w i)) {σ : Type} [Fintype σ] [DecidableEq σ] {𝔭 : valSr}
    {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    DifferentiableIcc W 𝔭 s a (e 0) (e (k + 1)) (𝔭.finInf ^ (k + 1)) ∧ DifferentiableIcc W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.finInf ^ (k + 1)) := by
  have step : ∀ k < r, DifferentiableIcc W 𝔭 s a (e k) (e (k + 1)) 𝔭.finInf ∧ DifferentiableIcc W 𝔭 s a (e k) (e (k + 1)) (-𝔭.finInf) := by
    intro k hk
    refine finInf_3 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact hw _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.dualAux_20 h₁ h₂ h₃ p' q q', p'.dualAux_20 h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩

def ofDiscreteAux {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := w (![r, 0] p.1) p.2

private def boundedLevelIndex {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def elimAux_66 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def elimAux_56 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => ofDiscreteAux w r (α, p.2)) 0

private def sqrtBd (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem sqrtBoundMembership {𝔭 : valSr} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, sqrtBd z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

/-- 分情况证明关于乘方的断言。 -/
private theorem sqrtBoundElim (hw : ∀ i, SubMem (w (i + 1)) (w i)) {𝔭 : valSr} {𝔖 r z} (hr : 0 < r)
    (hl : W.DepLamCond 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    DifferentiableIcc W 𝔭 (sqrtBd z r m) (elimAux_56 w r m + elimAux_66 w r l) (.inl 0) (.inl 1) (𝔭.finInf ^ r) := by
  have h := finInf_2 hw (a := elimAux_56 w r m + elimAux_66 w r l) hl (sqrtBoundMembership hl m) (boundedLevelIndex r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [boundedLevelIndex, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold boundedLevelIndex
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold boundedLevelIndex
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold boundedLevelIndex
    split_ifs with h₀ h₁
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, h₀]
    · simp [elimAux_56, elimAux_66]
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, show k = r by omega]

private theorem elimEqMin_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : FamA R Z) (l l' : Fin m) :
    matA (W.K Z (elimAux_66 w r l)) (W.K Z (elimAux_66 w r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ hNeA => by simp [elimAux_66, hNeA]) (by simp)]
  split_ifs with hl <;> simp [elimAux_66, hl]

private theorem elimEqInl_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : FamA R Z) :
    W.K Z (elimAux_56 w r m) = W.K (Z ∘ .inl) (ofDiscreteAux w r) :=
  W.locLamGt Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [elimAux_56])

/-- 逐点验证乘方的等式。 -/
theorem finInfEq (hw : ∀ i, SubMem (w (i + 1)) (w i)) {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z}
    (hr : 0 < r) (hl : W.DepLamCond 𝔭 𝔖 r z) {Z Y : smVarieties} (h : R.LocMeasureCond_2 ![Z, Y] ![z 0, z r]) :
    R.LocMeasureCond_2 ![Z + (𝔭.finInf ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteAux w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.finInf ^ r) • Y, Y] (ofDiscreteAux w r)) := by
  have exMatDiagonal : ∀ m : ℕ, ∃ V : Fin m × Fin r → smVarieties, R.LocMeasureCond_2 (Sum.elim ![Z, Y] V) (sqrtBd z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := elimGt_3 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have dualNum2 : ∀ {m : ℕ} (V : Fin m × Fin r → smVarieties),
      mvPDvdEval (.inl 0) (.inl 1) (𝔭.finInf ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.finInf ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := exMatDiagonal 1
    exact dualNum2 V ▸ (sqrtBoundElim hw hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.distLeE_2 hWeightedHomogComponent _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := exMatDiagonal (m + 1)
  have hV' := (sqrtBoundElim hw hr hl 0 _ hV).1
  have hF := FamA.famAux_2 hV
  have hF' := FamA.famAux_2 hV'
  refine ⟨_, inferInstance, _, _, elimAux_56 w r (m + 1), elimAux_56 w r (m + 1), fun l => elimAux_66 w r l.succ,
    fun l => elimAux_66 w r l.succ, hF, hF', hc _ _ hV (sqrtBoundMembership hl _), hc _ _ hV' (sqrtBoundMembership hl _),
    elimEqInl_2 hF, by rw [elimEqInl_2 hF', dualNum2], fun l => W.embeddingSubtypeEq hF hF' _ ?_, fun l => ?_, fun l l' hNeA => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [mvPDvdEval]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [MetricCone.powEqRk, elimEqMin_2 hF, ite_eq_left rfl]
  · exact (elimEqMin_2 hF _ _).trans (ite_eq_right fun e => hNeA (Fin.succ_injective _ e))
  · rw [(sqrtBoundElim hw hr hl l.succ _ hV).2, dist_self]

theorem yGt {Z Y : smVarieties} (hZImpl : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))) :
    R.ProdRealCond Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((msA (hZImpl i)).prodMk (msA (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (msA (hY i))] at this

theorem optionFinCases {X Y : smVarieties} {x y} (hX : R.MesUnif X x) (hY : R.MesUnif Y y)
    (h : R.ProdRealCond Y fun _ : Unit => X) : R.LocMeasureCond_2 ![X, Y] ![x, y] := by
  have := (LocMeasureCond_2.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end APF.Ultralimits.OptionMap
end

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

/-- 以 4 * (o : ℕ) * √W.z2A 为上界。 -/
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

/-- 以 8 * δ * idealEqLog (W.K Z a) + 4 * δ ^ 2 为上界。 -/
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
  have p₂ : matA (W.elimAux_26 o r (V + (1 : unifOnA) • L)) (W.elimAux_26 o r V) = 0 :=
    matrixEqZero_108 W o (famAux_17 fL d.exp d.ne hVMemL) zero_ne_one r r
  have h4 := distLePow_3 W hWeightedHomogComponent (p₁.trans p₂.symm).le h5'
  rw [elimEq_60 W o xMembership_2 hW, elimEq_60 W o fL hVMemL, hcd] at h4
  have hn : idealEqLog (W.elimAux_26 o r V) ≤ r * √W.z2A := W.mulBoundAux_40 hV r
  have hz : √W.z2A ^ 2 = W.z2A := Real.sq_sqrt (valueNonneg_79 W)
  refine h4.trans (le_trans (b := 8 * (4 * R.n * √W.z2A) * (r * √W.z2A) + 4 * (4 * R.n * √W.z2A) ^ 2 + 8 * 0)
    (by gcongr) (le_of_eq ?_))
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

/-- 以 e 为上界。 -/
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

/-- 以 (32 * R.n * r + 64 * R.n ^ 2) * W.z2A 为上界。 -/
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

/-- 选取 δ 使 0 ≤ δ。 -/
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

/-- 以 ε * r 为上界。 -/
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

/- P.M81763 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits.DepthAsymptoticsTheory
open AsymptoticsMeasureRealNonnegTheory
variable {R : UFTopUnif} {σ : Type} [Fintype σ]

noncomputable def sqrtBd (R : UFTopUnif) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

omit [Fintype σ] in
theorem towerConstantsSqrtBound (z : σ → ℕ → ℝ) (α : σ) : LimitGeometry.TowerConstsAux R (sqrtBd R z) (z α) := fun k => ⟨(α, k), rfl⟩

def DerMid (W : LimitGeometry R) (Z : σ → smVarieties) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0) (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → smVarieties), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) → W.ValH (sqrtBd R z) P →
    R.LocMeasureCond_2 Z₂ z → (∀ α, R.RealZMODCond (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e

theorem mulLeCard2 {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {m : ℕ} {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.logLeRk2 (z α)) :
    ∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.RealZMODCond (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have hkjA := fun α => tendstoGtLog_15 Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hkjA
  refine projectiveVarietiesMemReal h.1 (fun b α i => u b i ^ k α) ?_
    (h.detNeMap (fun α i => ∏ b, u b i ^ k α) (fun α i => ?_) (fun α => filterUpwardsEventually (hkjA α)) fun α => ?_)
  · filter_upwards [eventually_all.2 fun b => filterAux_17 hw (hu b)] with i hi
    exact ⟨fun b α => (hi b).trans (Nat.le_self_pow (hk α).ne' _),
      fun α b b' h => Nat.Coprime.pow _ _ (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) _
  · exact Or.inr ((UFTopUnif.limsupReal (hkjA α)).trans_lt (ht α))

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

/- P.M96906 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits.DepthAsymptoticsTheory
open AsymptoticsMeasureRealNonnegTheory
variable {R : UFTopUnif} {σ : Type} [Fintype σ]

theorem distBd82 (W : LimitGeometry R) {Z : σ → smVarieties} (h : LimitGeometry.FamA R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) → dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨√(∑ _α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, (min (j : ℕ) j' + 1) * W.κ), fun a a' ha => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [W.distEqMin h]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
  refine mul_le_of_le_one_left (mul_nonneg (by positivity) W.hValuePos_7.le) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)

omit [Fintype σ] in
theorem elimSmulApply (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(elimAux_19 o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • elimAux_19 o t) p| ≤ 1 := by
  simp only [elimAux_19, elim7, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have h₁ := Nat.floor_le (show (0 : ℝ) ≤ r * t p.1 by positivity)
    have h₂ := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp

theorem distStrictBd (W : LimitGeometry R) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      DerMid W Z z k (elimAux_19 o fun α => k α) (e * r) ∧
      dist (W.K Z (elimAux_19 o fun α => k α)) ((r : ℝ≥0) • W.K Z (elimAux_19 o t)) ≤ e * r := by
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

/-- 选取 τ 使 τ.m * v ≤ 1。 -/
theorem tNeZMod {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z)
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
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => isRelBind i h, squarefreePull, fixed, _, hValBd⟩,
    hm.le, rfl, fun x => ?_⟩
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
  have tail : m * v * (2 * e * idealEqLog x) ≤ 2 * e * idealEqLog x :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) dist_nonneg) hm.le
  linarith

theorem powPos_3 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

theorem powBoundAux_174 {m v : ℝ} (hm : 0 ≤ m) (hvAux : 0 < v) (h : m * v ≤ 1) : m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hvAux]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm hvAux.le]
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by positivity) h (by norm_num))

end APF.Ultralimits.DepthAsymptoticsTheory
end

/- P.M01155 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits

namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c) {σ : Type} [Fintype σ]

theorem boundLeMvPoly {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logLeRk2 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toLimitGeometry.CharZeroInj, τ.bound ≤ ε ∧
      ∀ x, matA x (W.K Z (elimAux_19 o t)) - ε * idealEqLog x ≤ τ.mvP4 x := by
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

/-- 清除分母后证明 W.SmMat3 𝔭 (W.K Z a) (W.K Z b)。 -/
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

/-- 利用单调性证明距离的比较关系。 -/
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

/-- 清除分母后证明和的等式。 -/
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

/- P.M11889 -/
section
section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
open APF
section
open RMA CAT0
open ArakDeg
section
open AGG
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F} {δ R : ℝ}
/-- 分情况证明 d.InlBd C。 -/
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.finInlBound {C : ℝ} (hC : (3 + 4 * √gsRealA) * Real.pi ≤ C) :
    d.InlBd C := by
  intro x δ θ hδ a hx
  have fin : A.IsFinGenerated (((A.F x).discretize δ θ hδ).truncate a) := by
    refine ⟨L2F.rangeInlBd _ θ hδ a, fun b => ?_⟩
    rw [L2F.stepE]
    split_ifs
    exacts [sub24, smsGen ⟨x, _, hx, rfl⟩, sub21]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.normNonneg hδ
  have bound : ∀ b, -d.deg ((((A.F x).discretize δ θ hδ).truncate a).step b) ≤
      (3 + 4 * √gsRealA) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [L2F.stepE]
    split_ifs
    · rw [d.degEqZero2, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toGsGeo.stepEqNorm hx]
      refine binLeReal x.normNonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.degEqZero, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.intgGtDeg fin).neg
      ((intgGtPow hs).const_mul _) bound
  rw [integral_const_mul, intEqMul hs] at le
  rw [D, ← integral_neg, (A.toGsGeo.normE hx).2]
  exact le.trans (by nlinarith)
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.degLog_3 {C : ℝ} (hC : 96 ≤ C) : d.LogLog C := by
  intro y z δ R hδ hR xEqZero sr8 hy hz
  have h := d.stepBd10 hδ hR xEqZero sr8 hy hz d.deg d.degEqZero d.degEqZero2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.degBd hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [primesLog, D]
  linarith

end
open ArakDeg
section
open AGG
variable {A : AGG} (d : ArakDeg A)

private theorem logBound_121Local11889 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.logBound_58 {C : ℝ} (hC : 90 ≤ C) : d.Log6 C := by
  intro k E ν e he
  linarith [RedEmptyLeft.logBd59 E d ν he, logBound_121Local11889 hC E.H e]

private theorem logBound_49Local11889 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : SuppDeg A k) (hR : 1 ≤ E.sumR) {e : ℕ}
    (he : e ≤ 2 * E.sumR + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
  have law := RedEmptyLeft.logLeDeg E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (finA E.toData E.fin e), logBound_121Local11889 hC E.H E.sumR]

theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.eNNRealToRealNonneg {C : ℝ} (hC : 90 ≤ C) : d.LogDeg C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e), fun _ =>
      ENNReal.toReal_nonneg,
    logBound_49Local11889 d hC E hR he, fun P E' h => RedEmptyLeft.subBd10 E d h e⟩
  have law := RedEmptyLeft.logLeDeg E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [logBound_121Local11889 hC E.H E.sumR]

/-- 逐步推得 d.EvalPrimes C。 -/
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.hpSumLeSum {C : ℝ} (hC : 90 ≤ C) :
    d.EvalPrimes C := by
  intro k E
  refine ⟨RedEmptyLeft.evalA2 E, RedEmptyLeft.evalNonnegA E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => RedEmptyLeft.powEqEval E h hp hp', fun p hp =>
        RedEmptyLeft.dist31 E h hp⟩⟩
  have powNeZero := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (RedEmptyLeft.evalLeRange E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at powNeZero
  rw [Finset.sum_comm] at powNeZero
  refine powNeZero.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      logBound_49Local11889 d hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end
end
end
end
end

/- P.M41995 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.ProdEqOneDep

theorem depRange : PrimeDepCond_20 := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ M hM
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)),
      rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p i ξ)) (n β i) =
      ∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p i ξ)) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.zEqZero β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, one47 hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, rangeWittVector_2, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [map_neg]
  exact mulEqOne36 hc (valEqZero53 K) (h.nil β i) _

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

/- P.M96485 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.ProdEqOneDep MvPolynomial

theorem depDepEq_4 : PrimeDepCond_13 := by
  intro p _ ι _ _ dep c A _ hp z l i x
  rw [dep49, Algebra.algebraMap_self, RingHom.id_apply]
  refine prodRangeEq (fun k hk => ?_) x
  rw [WittVector.map_coeff, valEqInrGt hp l i hk, RingHom.coe_coe, map_pow, depEqCoeff, wittVector_28,
    wittFrob hp]
  rfl

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end
