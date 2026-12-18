import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GaussianLimits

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

/-! 沿指定滤子选取尺度，使估计中所需的不等式最终同时成立。 对不同素数处的剩余几何统一选取点与约化映射。 对幺幂矩阵的平移取平均，控制射影直线坐标的重合与距离。 -/

/- P.M89781 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

variable {A : AGG}

theorem stepCondRes (P) {y : A.M.F} {δ R : ℝ} :
    (StepH y R → StepH (A.reduceFil P y) R) ∧ (StepStep y δ R → StepStep (A.reduceFil P y) δ R) :=
  stepH6 _ (A.rank_red P) (A.redEqTop2 P)
theorem existsImpSubsetRfl {y : A.M.F} (h : A.IsFinGenerated y) : ∃ I, RenamingDisjoint I y :=
  h.exElimInrSr.imp fun I hI => moveEq_3 fun t => FMS.sMem3 (hI I subset_rfl t)
variable {d : ArakDeg A} {C : ℝ}
namespace IsRat
variable {y : A.M.F} {R B : ℝ}
end IsRat
theorem stepEq_32 (_hA : NumMap d C) {z : A.M.F} (h : A.IsFinGenerated z) {ϑ : ℝ} (hValuePos_4 : 0 < ϑ) {r : ℕ} (hz : StepStep z ϑ (r * ϑ)) :
    (∀ a, A.IsFinGenerated (L2F.ofLatEl (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (L2F.ofLatEl (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => .adjTop (h.2 a), ?_⟩
  rw [ArakDeg.D, StepLog.stepEqIoc hValuePos_4 hz d.deg d.degEqZero d.degEqZero2 le_rfl, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [d.degE]
  refine congrArg _ (Finset.sum_bij (fun v _ => (v : ℕ) + 1 - (r : ℤ)) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) fun v _ => by push_cast; rfl)
  · rw [Finset.mem_Ioc]
    omega
  · exact Fin.ext (by omega)
  · rw [Finset.mem_Ioc] at hi
    exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

end APF.ResGeo
end
end

/- P.M08541 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

variable {A : AGG} {d : ArakDeg A} {C : ℝ}

private theorem addPos2 (k : ℝ) (c : ℕ) :
    ∀ᶠ s : Sc in subIff2, 0 < s.tiA (c + 1) ∧ k * s.tiA (c + 1) ≤ s.tiA c ∧ s.tiA c ≤ 1 := by
  filter_upwards [lamBd4 k 0 c, antitoneBd] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.tiA] using anti (Nat.zero_le c)⟩
private theorem primesGtLam {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => s.lam ^ b * f p.1 ≤ s.tiA c ^ 2 := by
  filter_upwards [powBd30 h₀, lamBd 1 c, lamBd 1 (b + 2 * c), cBd 2, cLeLam 1] with s instProperSpaceMat hc hb hJA hl f h0 sum
  rw [one_mul] at hc hb
  have hJ0Aux : 0 < s.J := by linarith
  have tiA : s.tiA c = (s.lam ^ c)⁻¹ := inv_pow _ _
  refine (EvalGtNcard.ofFinSm f h0 (inv_pos.2 hJ0Aux) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2 * s.J ^ 6 ≤ s.J * s.J ^ 6 := by gcongr
      _ = s.J⁻¹ * s.J⁻¹ * s.J ^ 9 := by field
      _ ≤ s.tiA c * s.J⁻¹ * ResGeo.instProperSpaceMat C₀ s.J := by rw [tiA]; gcongr
  · calc s.lam ^ b * f p.1 ≤ s.lam ^ b * (s.lam ^ (b + 2 * c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.tiA c ^ 2 := by rw [tiA]; field

variable (hA : NumMap d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
/-- 选取 w 使 IsRat d w (s.t ^ 2) (s.lam ^ 1)。 -/
private theorem powLeIsRat (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ x : PathP MAI, x.FSF → radius (A.F x) ^ 2 ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.tiA c := by
  filter_upwards [distBd23 (c + 1), addPos2 2 c, evalEqDep 121, evalE9 1 2, evalE9 (2 * C) 1, cLeLam 1]
    with s clip ⟨δ₀, δ₁, δ₂⟩ ht hl hC hl₁ x hx norm
  have hn : radius (A.F x) ≤ s.t := (pow_le_pow_iff_left₀ (valNN _) (by linarith) two_ne_zero).1 norm
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = s.t ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have signE : 10 * √s.t * radius (A.F x) ≤ a := by
    have root : 11 ≤ √s.t := Real.le_sqrt_of_sq_le (by linarith)
    have sq : √s.t * √s.t = s.t := Real.mul_self_sqrt (by linarith)
    calc 10 * √s.t * radius (A.F x) ≤ 10 * √s.t * s.t := by gcongr
      _ ≤ (s.t - 1) * s.t := by gcongr; nlinarith
      _ ≤ a := by nlinarith
  have tail := clip (A.F x) a (lawReal hx) (by linarith [le_self_pow₀ hl₁ (c.add_one_ne_zero)]) signE
  obtain ⟨fin, height⟩ := hA.filterLoc x _ 0 δ₀ a hx
  have opTgt : dist (((A.F x).discretize _ 0 δ₀).truncate a) (A.F x) ≤ s.tiA c := by
    have evalBd := (L2F.lipschitzGtLam a).dist_le_mul (A.F x) ((A.F x).discretize _ 0 δ₀)
    have round := L2F.distLeMul (θ := 0) δ₀ (A.F x)
    rw [subEqOne A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at evalBd
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).discretize _ 0 δ₀).truncate a) (A.F x) ((A.F x).truncate a)]
  obtain ⟨isMaxIffAlgMap, mean⟩ := distBd2 (subEqOne A) (((A.F x).discretize _ 0 δ₀).truncate a) (A.toGsGeo.normE hx).1
  refine ⟨_, (IsRat.isMaxIffAlgMap hA fin (stepH2 a _)).mono (by linarith) (height.trans ?_), isMaxIffAlgMap.trans opTgt⟩
  have := mul_le_mul_of_nonneg_left (show radius (A.F x) + s.tiA (c + 1) ≤ 2 * s.t by linarith) hA.nonneg
  rw [pow_one] at hC ⊢
  linarith
theorem isRatBd2 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ {Γ : Type} (Z : MSS → Γ), Loc Z → H Z ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (entF A.toGsGeo Z) ≤ s.tiA c :=
  ⟨1, (powLeIsRat hA c).mono fun _ h _ _ hZImpl hH => h _ (setoidKer hZImpl) ((radiusentropy hZImpl).trans_le hH)⟩
theorem subIffLeIsRat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ I : Finset MAI, H (smSz I) ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (negFil A.toGsGeo I) ≤ s.tiA c :=
  ⟨1, (powLeIsRat hA c).mono fun _ h I hH => h _ (smH I) ((powEqSz I).2.trans_le hH)⟩
include h₀
/-- 构造满足距离条件的 y'、z'。 -/
private theorem distBd84 (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.tiA (c + 1) ∧ dist z' z ≤ 2 * s.tiA (c + 1) ∧ A.IsFinGenerated (APF.RMA.box y' z') ∧
      StepH (APF.RMA.box y' z') (R + R' + 4 * s.tiA (c + 1)) ∧ d.D (APF.RMA.box y' z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      EvalGtNcard (s.tiA (c + 1)) fun p : sm12 C₀ s.J =>
        dist (A.reduceFil p.1 (APF.RMA.box y' z')) (APF.RMA.box (A.reduceFil p.1 y') (A.reduceFil p.1 z')) ≤ s.tiA (c + 1) ∧
        dist y' z' ≤ dist (A.reduceFil p.1 y') (A.reduceFil p.1 z') + s.tiA (c + 1) := by
  filter_upwards [primesGtLam h₀ (c + 1) (c + 1), addPos2 2 c, cLeLam 16, cLeLam (8 * C), lamBd 1 (3 * c + 2),
    cBd 3] with s algMapGt ⟨δ₀, δ₁, δ₂⟩ hl hC hLamEqDivEqMulInv hJA y z R R' B B' hy hz hR hR' hB hB'
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    distBd31 (S := 2 * s.lam ^ c) hA hy hz δ₀ (by linarith) (by linarith)
  have powLeAdd : C * (2 * s.lam ^ c) * (2 * (2 * s.lam ^ c) / s.tiA (c + 1)) ≤ s.lam ^ (3 * c + 2) :=
    calc _ = 8 * C * s.lam ^ (3 * c + 1) := by rw [Sc.tiA, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam * s.lam ^ (3 * c + 1) := by gcongr
      _ = _ := by ring
  have total : B + B' + s.lam ^ (3 * c + 2) ≤ s.J ^ 6 :=
    calc B + B' + s.lam ^ (3 * c + 2) ≤ 3 * s.J ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ s.J) three_ne_zero]
      _ ≤ s.J ^ 3 * s.J ^ 3 := by gcongr; exact hJA.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J ^ 6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith,
    (algMapGt f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.tiA (c + 1) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.reduceFil p.1 y') (y := A.reduceFil p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
theorem isRatBd (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (APF.RMA.box y z) ≤ s.tiA c ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 w) (APF.RMA.box (A.reduceFil p.1 y) (A.reduceFil p.1 z)) ≤ s.tiA c := by
  refine ⟨3 * c + 2, ?_⟩
  filter_upwards [distBd84 hA h₀ c, addPos2 9 c] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  obtain ⟨y', z', ny, nz, fin, range, height, algMapGt⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have opTgt := distBd y' z' y z
  obtain ⟨isMaxIffAlgMap, mean⟩ := distBd2 (subEqOne A) (APF.RMA.box y' z') (x := (APF.RMA.box y z))
    (by rw [L2F.addE, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.isMaxIffAlgMap hA fin range).mono (by linarith) height, by linarith,
    algMapGt.mono (by linarith) fun p hp => ?_⟩
  have shift := distBd3 p.1 (APF.RMA.box y' z').negShift (APF.RMA.box y' z')
  rw [L2F.negShift, L2F.dist14 (subEqOne A), abs_neg, ← L2F.negShift] at shift
  linarith [hp.1, distBd3 p.1 y' y, distBd3 p.1 z' z,
    distBd (A.reduceFil p.1 y') (A.reduceFil p.1 z') (A.reduceFil p.1 y) (A.reduceFil p.1 z),
    dist_triangle4 (A.reduceFil p.1 (APF.RMA.box y' z').negShift) (A.reduceFil p.1 (APF.RMA.box y' z')) (APF.RMA.box (A.reduceFil p.1 y') (A.reduceFil p.1 z'))
      (APF.RMA.box (A.reduceFil p.1 y) (A.reduceFil p.1 z))]
/-- 构造满足距离条件的 C'。 -/
private theorem bLeIsRat4 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧ dist w (succBoxMem u N) ≤ N * s.tiA (2 * c + 1) ∧
      EvalGtNcard (N * s.tiA (2 * c + 1)) fun p : sm12 C₀ s.J =>
        dist (A.reduceFil p.1 w) (succBoxMem (fun i => A.reduceFil p.1 (u i)) N) ≤ N * s.tiA (2 * c + 1) := by
  obtain ⟨C', box⟩ := isRatBd hA h₀ (2 * c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [box, cLeLam 2, lamBd 3 c, lamBd 1 C', cBd 2] with s box hl hc hC hJA u N R B hu hN hR hB
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have range : s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ (2 * c + 1) :=
    calc s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ c * (s.lam ^ c * s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height : s.lam ^ c * (3 * s.J ^ 2) ≤ s.J ^ 3 :=
    calc s.lam ^ c * (3 * s.J ^ 2) = 3 * s.lam ^ c * s.J ^ 2 := by ring
      _ ≤ s.J * s.J ^ 2 := by gcongr
      _ = _ := by ring
  -- 对 N 作归纳，分别处理初始情形与归纳步骤。
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.aevalIff hA, by simp [succBoxMem], .filterH (by simp) fun p => ?_⟩
    simpa [succBoxMem] using iffEqZeroDist.1 ((resE2 (A := A) p.1 0).2.trans valEqZero8)
  | succ N ih =>
    have hN' : (N : ℝ) ≤ s.lam ^ c := le_trans (by simp) hN
    obtain ⟨w, rat, opTgt, algMapGt⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw : N * (R + 1) ≤ s.lam ^ (2 * c + 1) :=
      calc N * (R + 1) ≤ N * (s.lam ^ c + 1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw' : N * (B + s.lam ^ C') ≤ s.J ^ 3 :=
      calc N * (B + s.lam ^ C') ≤ N * (3 * s.J ^ 2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', matrixEqQ, valuationIff_2, hValIffBox⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [succBoxMem, Nat.cast_succ]
    refine ⟨w', matrixEqQ.mono (by linarith) (by linarith), ?_, (algMapGt.depGt hValIffBox).mono (by linarith) fun p hp => ?_⟩
    · have := distBd w (u N) (succBoxMem u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (APF.RMA.box w (u N)) (APF.RMA.box (succBoxMem u N) (u N))]
    · have := distBd (A.reduceFil p.1 w) (A.reduceFil p.1 (u N)) (succBoxMem (fun i => A.reduceFil p.1 (u i)) N) (A.reduceFil p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.reduceFil p.1 w') (APF.RMA.box (A.reduceFil p.1 w) (A.reduceFil p.1 (u N)))
        (APF.RMA.box (succBoxMem (fun i => A.reduceFil p.1 (u i)) N) (A.reduceFil p.1 (u N)))]
theorem bLeIsRat3 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (spanList u N) ≤ s.tiA c ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 w) (spanList (fun i => A.reduceFil p.1 (u i)) N) ≤ s.tiA c := by
  obtain ⟨C', sumsA⟩ := bLeIsRat4 hA h₀ c
  refine ⟨C', ?_⟩
  filter_upwards [sumsA, lamBd4 1 c c, antitoneBd] with s sumsA small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  obtain ⟨w, rat, opTgt, algMapGt⟩ := sumsA u N R B hu hN hR hB
  have cancel : ∀ r : ℝ, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean : ∀ r : ℝ, r ≤ N * s.tiA (2 * c + 1) → (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ≤ s.tiA c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N : ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N : ℝ≥0)⁻¹,
    (RMA.distE _ _ _).trans_le (mean _ opTgt), algMapGt.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [AGG.resE]
    exact (RMA.distE _ _ _).trans_le (mean _ hp)
theorem bLeDist (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B → IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => dist y z ≤ dist (A.reduceFil p.1 y) (A.reduceFil p.1 z) + s.tiA c := by
  filter_upwards [distBd84 hA h₀ c, addPos2 9 c] with s pair ⟨δ₀, δ₁, _⟩ y z R B hy hz hR hB
  obtain ⟨y', z', ny, nz, -, -, -, algMapGt⟩ := pair y z R R B B hy hz hR hR hB hB
  refine algMapGt.mono (by linarith) fun p hp => ?_
  linarith [hp.2, distBd3 p.1 y' y, distBd3 p.1 z' z, dist_triangle4_left y' z' y z,
    dist_triangle4_right (A.reduceFil p.1 y') (A.reduceFil p.1 z') (A.reduceFil p.1 y) (A.reduceFil p.1 z)]
/-- 以 s.tiA c 为上界。 -/
theorem sumLeD (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ {k : ℕ} (E : AGG.SuppDeg A k), (E.sumR : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.sumR) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => ∀ E' : BinFm.Data (A.res p.1).M k, E.ResH p.1 E' →
      ∀ x : ℤ × ℤ, E'.saMvP (x.1, x.2) →
      dist (A.reduceFil p.1 (E.rHBd (atTopElim x))) (E'.rHBd (x.1, x.2)) ≤ s.tiA c := by
  filter_upwards [primesGtLam h₀ (c + 1) c, cLeLam 4, lamBd 4 c, lamBd C (3 * c), cBd 1, antitoneBd]
    with s algMapGt hl hc hC hJA ⟨_, _, pos, _⟩ k E hR diffExp hD
  obtain ⟨evalA2, hEvalSum, sum, loc⟩ := hA.goodReduction E
  have C₀' := hA.nonneg
  have powLeAdd : C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ s.J ^ 4 :=
    calc C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ C * E.sumR ^ 2 * s.lam ^ c := by gcongr
      _ ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c := by gcongr
      _ = C * s.lam ^ (3 * c) := by ring
      _ ≤ s.J ^ 4 := hC.trans (le_self_pow₀ hJA four_ne_zero)
  refine (algMapGt evalA2 hEvalSum fun T => (sum T).trans ?_).mono le_rfl fun p hp E' red x off => ?_
  · calc 2 * E.sumR * (∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR))
        ≤ 2 * E.sumR * (2 * s.J ^ 4) := by gcongr; linarith
      _ = 4 * E.sumR * s.J ^ 4 := by ring
      _ ≤ s.J * s.J ^ 4 := by gcongr; linarith
      _ = s.J ^ 5 := by ring
      _ ≤ s.J ^ 6 := pow_le_pow_right₀ hJA (by norm_num)
  · refine (pow_le_pow_iff_left₀ dist_nonneg (pos c).le two_ne_zero).1 (((loc p.1 E' red).2 x off).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hEvalSum _)) hp
    rw [pow_succ, mul_comm]
    gcongr

end APF.ResGeo
end
end

/- P.M38292 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA

theorem spanLeCard {X : Type*} [MetricSpace X] [RMA X] [CAT0 X] (x y : X) : radius (APF.RMA.box x y) ≤ radius x + radius y := by
  simpa [radius] using distBd x y 0 0

theorem distBound_65 {X : Type*} [MetricSpace X] [RMA X] (x y : X) : radius x ≤ dist x y + radius y := dist_triangle x y 0

variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {hM : M.mass = 1} {L : SubHom M hM}
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R m ε : ℝ} {z : ι → M.F} {ξ ζ : L2F L.S}

abbrev completionE (L : SubHom M hM) (ν : ι → K) (z : ι → M.F) (ξ : L2F L.S) : ℝ :=
  mulExpect fun i => dist (z i) (L.evalEq_14 (ν i) ξ)

omit [Nonempty ι] in
theorem subalgebraEndEqCompletionEq (z : ι → M.F) (ξ : L2F L.S) : L.subalgebraEnd_2 ν ϑ z ξ = completionE L ν z ξ ^ 2 / 2 + ϑ * (L.stepSub_2 ξ).toReal := by
  rw [powEq_94, SubHom.subalgebraEnd_2]

theorem completionEqLeToReal (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) (hValuePos_4 : 0 ≤ ϑ) (hz : ∀ i, radius (z i) ≤ m) :
    completionE L ν z ξ ≤ m ∧ ϑ * (L.stepSub_2 ξ).toReal ≤ m ^ 2 / 2 := by
  have hm : 0 ≤ m := (valNN _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, radius (z i) ^ 2) ≤ m ^ 2 :=
    Finset.expect_le Finset.univ_nonempty fun i _ => pow_le_pow_left₀ (valNN _) (hz i) 2
  have en := h.subalgebraEndLeIntegralClosure
  rw [subalgebraEndEqCompletionEq] at en
  have dg : 0 ≤ ϑ * (L.stepSub_2 ξ).toReal := by positivity
  exact ⟨(abs_le_of_sq_le_sq' (by linarith) hm).2, by linarith [sq_nonneg (completionE L ν z ξ)]⟩

theorem mBound_10 (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) (hValuePos_4 : 0 ≤ ϑ) (hz : ∀ i, radius (z i) ≤ m) : radius ξ ≤ m := by
  have hm : 0 ≤ m := (valNN _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, cPair (z i) (L.evalEq_14 (ν i) ξ)) ≤ m * radius ξ :=
    Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans <| (matLeMul _ _).trans <| by
      rw [L.evalEqEq_11]
      exact mul_le_mul_of_nonneg_right (hz i) (valNN _)
  have self := h.powEq_53
  have dg : 0 ≤ ϑ * (L.stepSub_2 ξ).toReal := by positivity
  rw [SubHom.matrixEvalEq] at self
  nlinarith [valNN ξ]

theorem distBound_147 (hν : UnivFilterH ν π) (hR : 0 ≤ R) (hξ : StepH ξ R) (hζ : StepH ζ R) (h₁ : L.stepSub_2 ξ ≠ ∞)
    (h₂ : L.stepSub_2 ζ ≠ ∞) (hε₀ : 0 ≤ ε) (hε : 2 * (π * (2 * R * ((L.stepSub_2 ξ).toReal + (L.stepSub_2 ζ).toReal))) ≤ ε ^ 2) :
    mulExpect (fun i => dist (L.evalEq_14 (ν i) (APF.RMA.box ξ ζ)) (APF.RMA.box (L.evalEq_14 (ν i) ξ) (L.evalEq_14 (ν i) ζ))) ≤ ε := by
  refine aBound_2 hε₀ ((Finset.expect_le_expect fun i _ => L.distLeMatrix_7 (ν i) ξ ζ).trans ?_)
  rw [← Finset.mul_expect]
  linarith [L.matrixLeToReal hν hR hξ hζ h₁ h₂]

theorem toRealDistinct (hξ : StepH ξ R) (hζ : StepH ζ R) (h₁ : L.stepSub_2 ξ ≠ ∞) (h₂ : L.stepSub_2 ζ ≠ ∞) :
    L.stepSub_2 (APF.RMA.box ξ ζ) ≠ ∞ ∧ (L.stepSub_2 (APF.RMA.box ξ ζ)).toReal ≤ (L.stepSub_2 ξ).toReal + (L.stepSub_2 ζ).toReal := by
  have fin := ENNReal.add_ne_top.2 ⟨h₁, h₂⟩
  refine ⟨ne_top_of_le_ne_top fin (L.stepSubBound_2 hξ hζ), ?_⟩
  rw [← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono fin (L.stepSubBound_2 hξ hζ)

theorem evalEqZero3 {x : ι → M.F} {χ mvPolyAux_1018 : L2F L.S} {β : ℝ} (hν : UnivFilterH ν π) (hValuePos_4 : 0 ≤ ϑ) (hR : 0 ≤ R) (hβ : 0 ≤ β)
    (hz : ∀ i, radius (z i) ≤ m) (hχ : StepH χ R) (fin : L.stepSub_2 χ ≠ ∞) (hx : ∀ i, dist (x i) (L.evalEq_14 (ν i) χ) ≤ β)
    (h₀ : L.StepSubSubalgebraEndCond ν ϑ z mvPolyAux_1018) (stepCond_30 : StepH mvPolyAux_1018 R) (hε₀ : 0 ≤ ε)
    (hε : 2 * (π * (2 * R * ((L.stepSub_2 χ).toReal + (L.stepSub_2 mvPolyAux_1018).toReal))) ≤ ε ^ 2) :
    L.subalgebraEnd_2 ν ϑ (fun i => (APF.RMA.box (x i) (z i))) (APF.RMA.box χ mvPolyAux_1018) ≤
      L.subalgebraEnd_2 ν ϑ z mvPolyAux_1018 + m * (β + ε) + (β + ε) ^ 2 / 2 + ϑ * (L.stepSub_2 χ).toReal := by
  have triA : completionE L ν (fun i => (APF.RMA.box (x i) (z i))) (APF.RMA.box χ mvPolyAux_1018) ≤ completionE L ν z mvPolyAux_1018 + (β + ε) := by
    refine (addBound_106 hβ (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right (distBound_147 hν hR hχ stepCond_30 fin h₀.1 hε₀ hε) _) _)
    linarith [dist_triangle_right (APF.RMA.box (x i) (z i)) (L.evalEq_14 (ν i) (APF.RMA.box χ mvPolyAux_1018)) (APF.RMA.box (L.evalEq_14 (ν i) χ) (L.evalEq_14 (ν i) mvPolyAux_1018)),
      distBd (x i) (z i) (L.evalEq_14 (ν i) χ) (L.evalEq_14 (ν i) mvPolyAux_1018), hx i]
  have sq := pow_le_pow_left₀ (valueNonneg_81 _) triA 2
  have cross := mul_le_mul_of_nonneg_right (completionEqLeToReal h₀ hValuePos_4 hz).1 (add_nonneg hβ hε₀)
  have dg := mul_le_mul_of_nonneg_left (toRealDistinct hχ stepCond_30 fin h₀.1).2 hValuePos_4
  rw [subalgebraEndEqCompletionEq, subalgebraEndEqCompletionEq]
  linarith

theorem distLePow_14 {x : ι → M.F} {x₀ : M.F} {c₀ : K} {χ mvPolyAux_1018 : L2F L.S} {β : ℝ} (hν : UnivFilterH ν π) (hR : 0 ≤ R)
    (hχ : StepH χ R) (fin : L.stepSub_2 χ ≠ ∞) (stepCond_30 : StepH mvPolyAux_1018 R) (hStepSubDistinct : L.stepSub_2 mvPolyAux_1018 ≠ ∞) (hm : radius mvPolyAux_1018 ≤ m)
    (hx : ∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ β) (hx₀ : dist (L.evalEq_14 c₀ χ) x₀ ≤ β)
    (suppE : ∀ i, cPair (L.evalEq_14 (ν i) mvPolyAux_1018) (x i) = 0) (matrixEvalEq_6 : cPair (L.evalEq_14 c₀ mvPolyAux_1018) x₀ = 0)
    (hε : 2 * (π * (2 * R * ((L.stepSub_2 χ).toReal + (L.stepSub_2 mvPolyAux_1018).toReal))) ≤ ε ^ 2) :
    dist (L.evalEq_14 c₀ (APF.RMA.box χ mvPolyAux_1018)) (APF.RMA.box (L.evalEq_14 c₀ χ) (L.evalEq_14 c₀ mvPolyAux_1018)) ^ 2 ≤ 4 * m * β + ε ^ 2 := by
  have small : ∀ (c : K) (y : M.F), dist (L.evalEq_14 c χ) y ≤ β → cPair (L.evalEq_14 c mvPolyAux_1018) y = 0 →
      |cPair (L.evalEq_14 c χ) (L.evalEq_14 c mvPolyAux_1018)| ≤ m * β := fun c y hy h0 => by
    have := matLeDist2 (L.evalEq_14 c mvPolyAux_1018) (L.evalEq_14 c χ) y
    rw [h0, sub_zero, matE, L.evalEqEq_11] at this
    exact this.trans (mul_le_mul hm hy dist_nonneg ((valNN _).trans hm))
  have drop := L.matrixLeToReal hν hR hχ stepCond_30 fin hStepSubDistinct
  have low : -(m * β) - cPair χ mvPolyAux_1018 ≤ 𝔼 i, (cPair (L.evalEq_14 (ν i) χ) (L.evalEq_14 (ν i) mvPolyAux_1018) - cPair χ mvPolyAux_1018) :=
    Finset.le_expect Finset.univ_nonempty fun i _ => by linarith [(abs_le.1 (small _ _ (hx i) (suppE i))).1]
  linarith [L.distLeMatrix_7 c₀ χ mvPolyAux_1018, (abs_le.1 (small _ _ hx₀ matrixEvalEq_6)).2]

end APF.ResGeo.InjNat
end
end

/- P.M45816 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

namespace Sc
def matZMod (s : Sc) (r : ℕ) : ℝ≥0 := (s.t ^ r).toNNReal
def polyMvP (s : Sc) (c : ℕ) : ℝ≥0 := (s.tiA c).toNNReal
def boxSubmodZMod (s : Sc) (C₀ : ℕ) : ℕ := ⌊s.J ^ (3 * C₀)⌋₊
end Sc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {lam η : ℝ} (T : TowerConstsAux W n lam η)
variable {q : ℕ} [NeZero q]

structure sm7 (j : ℕ) (δ : ℝ) (yo : (MSS → ZMod q) → W.M.F) : Prop where
  eqv : Eqv yo
  degEv : ∀ X, LocU X → IndepDist δ (T.q j) X (fun x => (x.val : ZMod (p ^ n))) (yo X)
  up : DistSm δ yo fun X => hiN η lam • entF W X
def PderivGt (s : Sc) (j : ℕ) (δ : ℝ) (q' : ℕ) [NeZero q'] (yo : (MSS → ZMod q) → W.M.F) : Prop :=
  ∀ (X : MSS → ZMod q) (Y : MSS → ZMod q') (E : MSS → ZMod (p ^ n)), LocU (pairV X Y) → FilterPrimesPrimes s E (lieLeNorm Y) →
    dist (APF.RMA.box (yo (mvPPoly2 X fun ω => p * lieLeNorm Y ω)) (hiN η lam • T.G j E)) (APF.RMA.box (yo X) (hiN η lam • T.G j E)) ≤ δ
structure SubmodZModIndepLamData (j : ℕ) (δ m : ℝ) (yo : (MSS → ZMod q) → W.M.F) : Prop where
  one : ∀ (X : MSS → ZMod q) (V : MSS → ℤ), LocU X → Indep X V → (∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) →
    dist (yo (mvPPoly2 X V)) (yo X) ≤ δ
  two : ∀ (X : MSS → ZMod q) (E : MSS → ZMod (p ^ n)), LocU (pairV X E) →
    dist (APF.RMA.box (yo (mvPPoly2 X fun ω => -(p * lieLeNorm E ω))) (hiN η lam • T.G j E)) (APF.RMA.box (yo X) (hiN η lam • T.G j E)) ≤ δ
structure SubmodSubmodCondCond (j : ℕ) (δ : ℝ) (yh : (MSS → ZMod (p ^ n)) → W.M.F) : Prop where
  eqv : Eqv yh
  up : DistSm δ yh fun E => lam.toNNReal • entF W E
  low : DistSm δ (fun E => lam.toNNReal • T.G (j + 1) E) yh
  high : DistSm δ yh fun E => lam.toNNReal • T.f j E
variable {T}
theorem sm7.mono {j δ δ'} {yo : (MSS → ZMod q) → W.M.F} (h : sm7 T j δ yo) (hδ : δ ≤ δ') : sm7 T j δ' yo :=
  ⟨h.eqv, fun X hX E hE hi => (h.degEv X hX E hE hi).trans hδ, fun E E' hE => (h.up E E' hE).trans hδ⟩
theorem PderivGt.mono {s j δ δ' q'} [NeZero q'] {yo : (MSS → ZMod q) → W.M.F} (h : PderivGt T s j δ q' yo) (hδ : δ ≤ δ') :
    PderivGt T s j δ' q' yo := fun X Y E h₁ h₂ => (h X Y E h₁ h₂).trans hδ
theorem SubmodZModIndepLamData.mono {j δ δ' m} {yo : (MSS → ZMod q) → W.M.F} (h : SubmodZModIndepLamData T j δ m yo) (hδ : δ ≤ δ') :
    SubmodZModIndepLamData T j δ' m yo :=
  ⟨fun X V h₁ h₂ h₃ => (h.one X V h₁ h₂ h₃).trans hδ, fun X E h₁ => (h.two X E h₁).trans hδ⟩
theorem SubmodSubmodCondCond.mono {j δ δ'} {yh : (MSS → ZMod (p ^ n)) → W.M.F} (h : SubmodSubmodCondCond T j δ yh) (hδ : δ ≤ δ') : SubmodSubmodCondCond T j δ' yh :=
  ⟨h.eqv, fun E E' hE => (h.up E E' hE).trans hδ, fun E E' hE => (h.low E E' hE).trans hδ,
    fun E E' hE => (h.high E E' hE).trans hδ⟩

end APF.ResGeo
end
end

/- P.M41175 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.MatIsSymmCases
open RMA ExpectConst

section Field
variable {K : Type} [Field K] {M : FMS.{0} K} {k m : ℕ}

def matrixAux_354 (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem supportMonomEqMatrix_4 (i : Fin (m + 1)) : BinFm.toZeroMat (boxMod2 K i : OnePoint K) = matZ K (matrixAux_354 i) := by
  rw [onePtE5]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matrixAux_354, boxMod2]

theorem univSupLeAdd (i : Fin (m + 1)) : maxAbs (matrixAux_354 i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.2
  fin_cases a <;> fin_cases b <;> simp [matrixAux_354]
  omega

theorem dataAux_6 {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (dataAux_2 c h U).saMvP (x, 1) :=
  ⟨valNeZero4 x, fun v => by simpa [BinFm.Data.degNeEval, dataAux_2, onePtE5, ← sub_eq_add_neg, sub_eq_zero] using hx v⟩

theorem injectiveDataEqData [Infinite K] (hM : M.mass = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {z : ι → M.F}
    {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K} (hx : ∀ v, x ≠ ν (σ v)) :
    injectiveData hM ν ϑ r z σ x = (ϑ • (dataAux_2 _ h (ExpectConst.lab ϑ r z σ)).rHBd (x, 1)).shift (-(r * ϑ)) := by
  rw [injectiveDataEqLab hM h, ← BinFm.Data.stepVarEq _ (dataAux_6 h _ hx)]

theorem stepEq_22 {W : GsGeo K} (g : MixRen) (z : W.M.F) (a : ℝ) :
    L2F.ofLatEl ((g • z).step a) = g • (L2F.ofLatEl (z.step a) : W.M.F) :=
  (L2F.stepIteEq _ (W.rank_act g Unit) ((W.act.hom g).app Unit).map_top' _).symm
end Field

variable {A : AGG} {d : ArakDeg A} {C : ℝ} {k m : ℕ}

theorem dataEq {σ : Fin k → Fin (m + 1)} (h : Function.Injective (boxMod2 ℚ ∘ σ)) {U : Fin k → A.M.Sub Unit}
    (hU : ∀ v, A.IsFinGenerated (L2F.ofLatEl (U v))) :
    ∃ E : AGG.SuppDeg A k, E.toData = dataAux_2 _ h U ∧ E.H = m + 1 ∧ ∀ v, E.exIsFac v = matrixAux_354 (σ v) :=
  ⟨{ toData := dataAux_2 _ h U
     exIsFac := fun v => matrixAux_354 (σ v)
     cast := fun v => supportMonomEqMatrix_4 (σ v)
     one := fun v => by simp [matrixAux_354]
     fin := hU
     H := m + 1
     bound := fun v => univSupLeAdd (σ v) }, rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → MixRen) {σ : Fin (2 * r) → Fin (m + 1)}

theorem labEq_3 (hA : NumMap d C) (hValuePos_4 : 0 < ϑ) (fin : A.IsFinGenerated z₀) (cellA : StepStep z₀ ϑ (r * ϑ)) :
    (∀ v, A.IsFinGenerated (L2F.ofLatEl (ExpectConst.lab ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (L2F.ofLatEl (ExpectConst.lab ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨h₁, h₂⟩ := stepEq_32 hA fin (show (0 : ℝ) < ϑ from hValuePos_4) cellA
  simp only [ExpectConst.lab, subAux_72, stepEq_22]
  exact ⟨fun v => (h₁ _).valStrictBd _, by rw [← h₂]; congr 1; exact Finset.sum_congr rfl fun v _ => d.actAbsEq _ (h₁ _)⟩

theorem injectiveDataLeLog (hA : NumMap d C) (hValuePos_4 : 0 < ϑ) (fin : A.IsFinGenerated z₀) (cellA : StepStep z₀ ϑ (r * ϑ))
    (h : Function.Injective (boxMod2 ℚ ∘ σ)) :
    A.IsFinGenerated (injectiveData A.mass (boxMod2 ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (injectiveData A.mass (boxMod2 ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  obtain ⟨h₁, h₂⟩ := labEq_3 g (σ := σ) hA hValuePos_4 fin cellA
  obtain ⟨E, hE, hH, -⟩ := dataEq h h₁
  have off : ∀ v, (0 : ℚ) ≠ boxMod2 ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have point : atTopElim (0, 1) = (0, 1) := by simp [atTopElim]
  have dEqAdd : E.sumR = 2 * r := by simp [hE, BinFm.Data.sumR, dataAux_2]
  have pairIdentity := hA.clsA E (0, 1) isCoprime_one_right (by rw [point, hE]; exact dataAux_6 h _ off)
  rw [injectiveDataEqData A.mass h off, d.natAbsEqMul2]
  refine ⟨((AGG.imSubset _ h₁ _).smul _).natAbsA _, ?_⟩
  rw [point, dEqAdd, hH, hE] at pairIdentity
  rw [← h₂, ← mul_add]
  refine mul_le_mul_of_nonneg_left (pairIdentity.trans_eq ?_) ϑ.2
  simp [ht, dataAux_2]

theorem distLeMul_18 (P : Nat.Primes) (h : Function.Injective (boxMod2 ℚ ∘ σ))
    (h' : Function.Injective (boxMod2 (AlgClosZMod P) ∘ σ)) {E : AGG.SuppDeg A (2 * r)}
    (hE : E.toData = dataAux_2 _ h (ExpectConst.lab ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.exIsFac v = matrixAux_354 (σ v)) {δ : ℝ}
    (hδ : ∀ E' : BinFm.Data (A.res P).M (2 * r), E.ResH P E' → ∀ x : ℤ × ℤ, E'.saMvP (x.1, x.2) →
      dist (A.reduceFil P (E.rHBd (atTopElim x))) (E'.rHBd (x.1, x.2)) ≤ δ) (x : ℕ) (hx : ∀ v, (x : AlgClosZMod P) ≠ boxMod2 _ (σ v)) :
    dist (A.reduceFil P (injectiveData A.mass (boxMod2 ℚ) ϑ r (fun i => g i • z₀) σ x))
      (injectiveData (A.res P).mass (boxMod2 _) ϑ r (fun i => g i • A.reduceFil P z₀) σ x) ≤ ϑ * δ := by
  have off : ∀ v, (x : ℚ) ≠ boxMod2 ℚ (σ v) := fun v e => hx v (congrArg _ (Nat.cast_injective e))
  have red : E.ResH P (dataAux_2 _ h' (ExpectConst.lab ϑ r (fun i => g i • A.reduceFil P z₀) σ)) := by
    refine ⟨fun v => (hg v).symm ▸ supportMonomEqMatrix_4 (σ v), fun v => ?_, by rw [hE]; rfl⟩
    rw [hE]
    simp only [dataAux_2, ExpectConst.lab, subAux_72, AGG.resEqRed2, ← res7, AGG.resEqRed]
  have key := hδ _ red (x, 1) (by simpa using dataAux_6 h' _ hx)
  rw [injectiveDataEqData _ h off, injectiveDataEqData _ h' hx, AGG.res9, AGG.resE, L2F.dist17,
    RMA.distE]
  refine mul_le_mul_of_nonneg_left ?_ ϑ.2
  simpa [atTopElim, hE] using key

end APF.ResGeo.MatIsSymmCases
end
end

/- P.M84941 -/
section
open Filter
open scoped NNReal
noncomputable section
namespace APF.ResGeo.MatIsSymmCases

theorem lamEq_5 {s : Sc} (h : 0 ≤ s.lam) (c : ℕ) : (s.polyMvP c : ℝ) = s.tiA c :=
  Real.coe_toNNReal _ (by unfold Sc.tiA; positivity)

theorem lamEq_8 {s : Sc} (h : 0 < s.lam) (a b : ℕ) : s.tiA (a + b) * s.lam ^ b = s.tiA a := by
  rw [Sc.tiA, Sc.tiA, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, mul_one]

theorem arithmeticLeLam {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ s.t) : (hiN s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  have η₁ : s.srMem ≤ 1 := pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
  rw [hiN, Real.coe_toNNReal', max_le_iff, hiEnd]
  exact ⟨by nlinarith, by positivity⟩

/-- 利用单调性证明 (r : ℝ) ≤ s.lam ^ 20 等条件。 -/
theorem mulLeLam_2 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ r : ℕ, (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.boxSubmodZMod C₀ + 1) * (2 * r)) ≤ s.lam ∧ 80 * (r : ℝ) ^ 3 ≤ s.boxSubmodZMod C₀ + 1 ∧
      ∀ p : sm12 C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧ 4 * (p.1 : ℕ) ≤ s.boxSubmodZMod C₀ + 1 := by
  filter_upwards [cLeLam 1, lamBd 80 60, lamBd 16 52, lamBd 8 20, cBd 8, evalE9 (3 * C₀ + 1) 1]
    with s hl h₁ h₂ h₃ hJA diffExp r hr
  have pos : 0 < s.lam := one_pos.trans_le hl
  have J₁ : 1 ≤ s.J := by linarith
  have count : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg pos.le 16)
    rwa [lamEq_5 pos.le, mul_assoc, lamEq_8 pos 0 16, Sc.tiA, pow_zero, mul_one, ← pow_add] at this
  have low : s.J ^ (3 * C₀) ≤ s.boxSubmodZMod C₀ + 1 := (Nat.lt_floor_add_one _).le
  have high : (s.boxSubmodZMod C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have one : 1 ≤ s.J ^ (3 * C₀) := one_le_pow₀ J₁
  have self : ∀ k, k ≠ 0 → s.J ≤ s.J ^ k := fun k hk => le_self_pow₀ J₁ hk
  refine ⟨count, ?_, ?_, fun p => ⟨h₂.trans ((self C₀ (by omega)).trans p.2.1), ?_⟩⟩
  · have le : 2 * ((s.boxSubmodZMod C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 1) :=
      calc 2 * ((s.boxSubmodZMod C₀ : ℝ) + 1) * (2 * r) ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.lam ^ 20) := by gcongr; linarith
        _ = s.J ^ (3 * C₀) * (8 * s.lam ^ 20) := by ring
        _ ≤ s.J ^ (3 * C₀) * s.J := by gcongr
        _ = s.J ^ (3 * C₀ + 1) := (pow_succ _ _).symm
    rcases r.eq_zero_or_pos with rfl | hr₀
    · simpa using pos.le
    refine (Real.log_le_log (by positivity) le).trans ?_
    rw [Real.log_pow]
    simpa [Sc.t] using diffExp
  · calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := by gcongr
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ s.boxSubmodZMod C₀ + 1 := h₁.trans ((self _ (by omega)).trans low)
  · have : 4 * ((p.1 : ℕ) : ℝ) ≤ s.boxSubmodZMod C₀ + 1 :=
      calc 4 * ((p.1 : ℕ) : ℝ) ≤ 8 * s.J ^ C₀ := by linarith [p.2.2]
        _ ≤ s.J ^ (2 * C₀) * s.J ^ C₀ := by gcongr; exact hJA.trans (self _ (by omega))
        _ = s.J ^ (3 * C₀) := by ring
        _ ≤ s.boxSubmodZMod C₀ + 1 := low
    exact_mod_cast this

end APF.ResGeo.MatIsSymmCases
end
end

/- P.M85479 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.MatIsSymmCases
open RMA ExpectConst

variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}

structure GaloisConjugateShifts (d : ArakDeg A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.polyMvP 16
  high : (r : ℝ) * s.polyMvP 16 ≤ R + 3 * s.lam * s.t + s.tiA 16
  fin : A.IsFinGenerated z₀
  cellA : StepStep z₀ (s.polyMvP 16) (r * s.polyMvP 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.mom1| ≤ 2 * s.tiA 16
  opTgt : dist z₀ (APF.RMA.box y (hiN s.srMem s.lam • G)) ≤ 3 * s.tiA 16
  red : EvalGtNcard (s.tiA 16) fun p : sm12 C₀ s.J =>
    dist (A.reduceFil p.1 z₀) (APF.RMA.box (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G)) ≤ 3 * s.tiA 16

/-- 构造满足乘方条件的 C₁。 -/
theorem dLeLam (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C₁ : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, GaloisConjugateShifts d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', box⟩ := isRatBd hA h₀ 16
  refine ⟨c + C' + 2, ?_⟩
  filter_upwards [box, evalEqDep 5, evalE9 2 1, cLeLam 4, lamBd 2 (c + 1), cBd 1, antitoneBd]
    with s box ht hl boxAnti hJA hJ₁ anti y G R D hy hG hR hD
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := arithmeticLeLam (zero_le_one.trans l₁) (by linarith)
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have smMvP : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (hiN s.srMem s.lam : ℝ) * (s.t + 1) ≤ 2 * s.lam * (s.t + 1) := by gcongr
  have expE : 2 * s.lam * (s.t + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * (s.t + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (hiN s.srMem s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, opTgt, red⟩ := box y _ R _ D _ hy (hG.smul hA (hiN s.srMem s.lam)) (hR.trans (rkEqSm (by norm_num)))
    (range.trans (expE.trans (rkEqSm (by norm_num)))) (hD.trans smMvP) (height.trans (hJA.trans smMvP))
  have pos : 0 < s.tiA 16 := anti.2.2.1 16
  have one : s.tiA 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.rNonneg hy
  have top : 0 ≤ R + 3 * s.lam * s.t := by positivity
  set r := ⌈(R + 3 * s.lam * s.t) / s.tiA 16⌉₊
  have low : R + 3 * s.lam * s.t ≤ r * s.tiA 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.tiA 16 ≤ R + 3 * s.lam * s.t + s.tiA 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, cellA, ht', totalDegreeEqElim, mean⟩ := hw.inlBd hA pos (R' := r * s.tiA 16) (by nlinarith)
  rw [← lamEq_5 (zero_le_one.trans l₁)] at low cellA
  refine ⟨r, z₀, low, (lamEq_5 (zero_le_one.trans l₁) 16).symm ▸ high, fin, cellA, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [rkEqSm (show c + 1 ≤ c + C' + 1 by omega), rkEqSm (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (APF.RMA.box y (hiN s.srMem s.lam • G))]
  · rw [AGG.resE] at hp
    linarith [dist_triangle (A.reduceFil p.1 z₀) (A.reduceFil p.1 w) (APF.RMA.box (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G)),
      distBd3 p.1 z₀ w]

/-- 利用单调性证明距离的比较关系。 -/
theorem injectiveBound (hA : NumMap d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.boxSubmodZMod C₀ + 1) → MixRen) (σ : Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)), A.IsFinGenerated z₀ →
    StepStep z₀ (s.polyMvP 16) (r * s.polyMvP 16) → (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (boxMod2 ℚ ∘ σ) →
    A.IsFinGenerated (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    EvalGtNcard (s.tiA 21) fun p : sm12 C₀ s.J => Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : AlgClosZMod p.1) ≠ boxMod2 _ (σ v)) →
      dist (A.reduceFil p.1 (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => g i • z₀) σ x))
        (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => g i • A.reduceFil p.1 z₀) σ x) ≤ s.tiA 21 := by
  filter_upwards [sumLeD hA h₀ 21, mulLeLam_2 h₀, cLeLam 2, cLeLam (4 * C), lamBd 1 16, cBd 1, antitoneBd]
    with s fib sizes hl hC hJA hJ₁ anti r z₀ g σ fin cellA hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have one : (s.polyMvP 16 : ℝ) ≤ 1 := by rw [lamEq_5 l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨powLeAck, ht⟩ := injectiveDataLeLog g hA pos fin cellA h
  refine ⟨powLeAck, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.polyMvP 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := labEq_3 g (σ := σ) hA pos fin cellA
  obtain ⟨E, hE, hH, hg⟩ := dataEq h h₁
  have dEqAdd : E.sumR = 2 * r := by simp [hE, BinFm.Data.sumR, dataAux_2]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.polyMvP 16 : ℝ) * s.lam ^ 16 = 1 := by rw [lamEq_5 l₀.le]; exact lamEq_8 l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (distLeMul_18 g p.1 h h' hE hg hp x hx).trans ?_
  · rw [dEqAdd, pow_succ']
    push_cast
    gcongr
  · rw [dEqAdd, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one

theorem injectiveDataMass {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι] {W : GsGeo K} (ν : ι → K)
    (ϑ : ℝ≥0) (r : ℕ) (g : ι → MixRen) (z₀ : W.M.F) (σ : Fin (2 * r) → ι) :
    let ξ := injectiveData W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      radius z₀ ^ 2 - radius (ξ 0) ^ 2 + 2 * (radius (ξ 0) ^ 2 - 𝔼 i, cPair (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have term : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 = radius z₀ ^ 2 + radius (ξ 0) ^ 2 - 2 * cPair (g i • z₀) (ξ (ν i)) :=
    fun i => by rw [intIoi, ← matEqPow (g i • z₀), mat11, matEqPow, injectiveDataEq_2 W.mass σ (ν i) 0]
  simp only [term, Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
  ring

end APF.ResGeo.MatIsSymmCases
end
end

/- P.M94734 -/
section
open scoped NNReal
noncomputable section
namespace APF.ResGeo.MatIsSymmCases
open RMA CAT0

section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X] {𝒦 : Set X}

theorem projEqDist (h : BoxSum 𝒦) (hc : IsClosed 𝒦) (z : X) :
    radius (proj 𝒦 z) ^ 2 = radius z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  rw [intIoi, (projE h hc z).2.1]
  ring

theorem projBd (h : BoxSum 𝒦) (hc : IsClosed 𝒦) (z : X) : radius (proj 𝒦 z) ≤ radius z :=
  (sq_le_sq₀ (valNN _) (valNN _)).1 (by rw [projEqDist h hc]; exact sub_le_self _ (sq_nonneg _))

omit [CAT0 X] in
theorem distBd15 (x y : X) : radius x ≤ radius y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)

theorem spanLeCard (x y : X) : radius (APF.RMA.box x y) ≤ radius x + radius y := by
  simpa [radius] using distBd x y 0 0

theorem powLeProj (h : BoxSum 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ} (hLamBd3 : 0 ≤ ϱ) (hκ : 0 ≤ κ)
    (low : ϱ * radius g ^ 2 - κ * radius g ≤ cPair u g) : ϱ ^ 2 * radius g ^ 2 - 2 * κ * ϱ * radius g ≤ radius (proj 𝒦 u) ^ 2 := by
  have up : cPair u g ≤ radius (proj 𝒦 u) * radius g :=
    ((projE h hc u).2.2.1 g hg).trans ((le_abs_self _).trans (matLeMul _ _))
  rcases (valNN g).eq_or_lt with h₀ | pos
  · simp [← h₀, sq_nonneg]
  have lin : ϱ * radius g - κ ≤ radius (proj 𝒦 u) := le_of_mul_le_mul_right (by linarith) pos
  have : 0 ≤ ϱ * radius g := by positivity
  rcases le_total (ϱ * radius g) κ with hle | hle
  · nlinarith [sq_nonneg (radius (proj 𝒦 u))]
  · nlinarith [sq_nonneg κ, pow_le_pow_left₀ (sub_nonneg.2 hle) lin 2]
end Cone

variable {K : Type} [Field K] {W : GsGeo K} {Γ : Type}

theorem matE7 (W : GsGeo K) : totalRank (W.M.Sub Unit) = 1 := W.mass

theorem dist7 (x : W.M.F) : dist x.negShift x = |x.mom1| := by
  rw [L2F.negShift, L2F.dist14 (matE7 W), abs_neg]

theorem distBound_34 (Z : MSS → Γ) (x y : W.M.F) : dist (stabProj Z x) (stabProj Z y) ≤ dist x y := by
  simpa [stabProj] using (lipschitzProj ((smMatCl Z).1.projSmul (smMatCl Z).2)).dist_le_mul x y

theorem smMat11 (Z : MSS → Γ) (x : W.M.F) : StabFix Z (stabProj Z x) := (projE (smMatCl Z).1 (smMatCl Z).2 x).1

theorem valueEqZero_100 (Z : MSS → Γ) {x : W.M.F} (hx : x.mom1 = 0) : (stabProj Z x).mom1 = 0 := by
  have fix : StabFix Z (stabProj Z x).negShift := fun g hg => by
    rw [L2F.negShift, W.arLeftMat, W.natAbs3, ← W.arLeftMat, smMat11 Z x g hg]
  have opTgt : dist x (stabProj Z x).negShift ≤ dist x (stabProj Z x) := by
    rw [dist_comm, dist_comm x]
    exact (distBd2 (matE7 W) _ hx).1
  have e : (stabProj Z x).negShift = stabProj Z x := pEqProj ((smMatCl Z).1.projSmul (smMatCl Z).2) fix opTgt
  rw [← e, L2F.valEqZero13 (matE7 W)]

theorem distBd16 {A : AGG} (u : A.M.F) : radius (polyIff u) ≤ |u.mom1| := by
  obtain ⟨inv, self, -⟩ := projE (X := A.M.F) clAux2.1 clAux2.2 u
  change cPair u (polyIff u) = radius (polyIff u) ^ 2 at self
  have isMaxIffAlgMap : cPair u.negShift (polyIff u) ≤ 0 := matH2 (L2F.valEqZero13 (matE7 _) u) _ inv
  rw [L2F.negShift, L2F.mat33, self] at isMaxIffAlgMap
  have mean : u.mom1 * (polyIff u).mom1 ≤ |u.mom1| * radius (polyIff u) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (L2F.sqEqNonnegLe (matE7 _) _) (abs_nonneg _)
  rcases (valNN (polyIff u)).eq_or_lt with h₀ | pos
  · exact h₀ ▸ abs_nonneg _
  · exact le_of_mul_le_mul_right (by linarith) pos

end APF.ResGeo.MatIsSymmCases
end
end

/- P.M08893 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ENNIsDns

variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {Γ Δ : Type}

namespace ShareSmul
section PrNeZero
variable {m : ℕ} [NeZero m] {E₁ E₂ : MSS → ZMod m}
end PrNeZero

variable [W.IsDense] (hp : 7 ≤ p)
include hp
omit hp [W.IsDense] in
theorem exactsDiffHj [NeZero p] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η} {j : ℕ} (hj : j < n)
    {r : (MSS → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) : CtrEqv r ∧ Le r (entF W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.eqvInd j hj, T.valuationLeOne_2 j hj⟩, ⟨T.eqvReflMat _ hj, T.diffHj _ hj⟩]
end ShareSmul
open ShareSmul

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η}
/-- 利用单调性证明 let x。 -/
theorem lamToNNReal (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (MSS → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {E₁ E₂ : MSS → ZMod (p ^ n)} (hE : LocU (pairV E₁ E₂)) {Z : MSS → Δ} (hi : Indep (pairV E₁ E₂) Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, StabFix Z (y v)) (σ : MixRen) {δ : ℝ} :
    let x := fun v : Fin 3 => (APF.RMA.box (lam.toNNReal • r (isHomMap E₁ E₂ (toNNRealSubm v))) (lam.toNNReal • T.G j E₂))
    let spanUniv_3 := evRange W (toNNRealSubm3 η lam) (hZImpl p (fun v => (toNNRealSubm v : ℤ)) y 6)
    let Φ := (APF.RMA.box (T.q j (isHomMap E₁ E₂ 6)) (hiN η lam • T.G j E₂))
    ∑ v, dist (σ • (APF.RMA.box (x v) (y v))) (APF.RMA.box (x v) (y v)) ≤ δ → dist (σ • (APF.RMA.box Φ spanUniv_3)) (APF.RMA.box Φ spanUniv_3) ≤
      δ + 2 * √(2 * (∑ v, radius (x v) + toNNRealSubm3 η lam * √(H (pairV E₁ E₂))) * radius (polyIff spanUniv_3)) := by
  intro x spanUniv_3 Φ hδ
  obtain ⟨nu, aevalEqZero_78, add⟩ := T.toNNRealSubm4 j hj r hr E₁ E₂ hE
  have hIndepIff4 := (indepIff.1 hE).2.1
  have sg16 : StabFix E₂ (T.G j E₂) := (T.eqvReflMat j hj.le).eqv.evalEqU hIndepIff4
  have fx : ∀ v, StabFix (pairV E₁ E₂) (x v) := fun v => smMatGt
    (smMat7 (((exactsDiffHj hj hr).1.eqv.evalEqU (indepIff.1 (shiftMod hE _)).1).mono
      (shiftMod2 (smInj _ _) (smInj2 _ _) _)) _) (smMat7 (sg16.mono (smInj2 _ _)) _)
  obtain ⟨affA, -, iL⟩ := indepIff.1 (shiftMod hE 6)
  have resA6 : IsPolar Φ := (polyIffMat iL ((T.hLt2 j hj).isCentered _ affA) ((T.hLt2 j hj).eqv.evalEqU affA) (smMat7 sg16 _)).2
    (((T.eqvReflMat j hj.le).isCentered _ hIndepIff4).smul _)
  have move := (distBd92 hp (hE.1.evalEqZero hi.2.1) (y := fun v => (APF.RMA.box (x v) (y v)))
    (fun v => smMatGt ((fx v).mono (smInj _ _)) ((hy v).mono (smInj2 _ _))) (toNNRealSubm3 η lam) σ).trans hδ
  have opTgt := distLeSm hE hi (injCl (injGtCl hp) fx 6) (injCl (injGtCl hp) hy 6) (toNNRealSubm3 η lam) nu (aevalEqZero_78 ▸ resA6)
  rw [← add Z y hi hy, aevalEqZero_78] at opTgt
  set w := isDnsSm (toNNRealSubm3 η lam) fun v => (APF.RMA.box (x v) (y v))
  have valuationIff_2 : dist w (APF.RMA.box Φ spanUniv_3) ≤ √(2 * (∑ v, radius (x v) + toNNRealSubm3 η lam * √(H (pairV E₁ E₂))) * radius (polyIff spanUniv_3)) := by
    refine Real.le_sqrt_of_sq_le (opTgt.trans ?_)
    gcongr
    exacts [valNN _, sumBd9 p (injGtCl hp) x 6]
  have triA := dist_triangle4 (σ • (APF.RMA.box Φ spanUniv_3)) (σ • w) w (APF.RMA.box Φ spanUniv_3)
  rw [dist_smul, dist_comm (APF.RMA.box Φ spanUniv_3) w] at triA
  linarith

namespace ShareSmul
structure SrLam (m : ℕ) [NeZero m] (lam η τ κ ℓ : ℝ) : Prop where
  valueNonneg_39 : 0 ≤ lam
  mvPolyAeval_16 : 0 ≤ η
  arPos : η ≤ 1
  binBd : BinLog (ZMod m) τ κ
  normLeN : √(Real.log (Fintype.card (ZMod m))) ≤ ℓ

namespace SrLam
variable {m : ℕ} [NeZero m] {τ κ ℓ : ℝ} (h : SrLam m lam η τ κ ℓ)
include h
theorem lamEq_12 : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ h.valueNonneg_39
theorem lamEq_5 : (toNNRealSubm3 η lam : ℝ) = lam * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.valueNonneg_39 (by linarith [h.arPos]))
theorem lamEq_26 : (hiN η lam : ℝ) = lam * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.valueNonneg_39 (by linarith [h.mvPolyAeval_16]))
theorem valueNonneg_49 : 0 ≤ κ := le_trans (by positivity) h.binBd.2
theorem lamBd5 : (hiN η lam : ℝ) ≤ 2 * lam := by rw [h.lamEq_26]; nlinarith [h.valueNonneg_39, h.arPos]
theorem lamBound_18 : (toNNRealSubm3 η lam : ℝ) ≤ 2 * lam := by rw [h.lamEq_5]; nlinarith [h.valueNonneg_39, h.mvPolyAeval_16]
theorem lamEq_15 : toNNRealSubm3 η lam + hiN η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.lamEq_5, h.lamEq_26, h.lamEq_12]; ring)
end SrLam

variable {τ κ ℓ : ℝ} (ok : SrLam (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
/-- 以 3 * δ + 2 * √(20 * lam * ℓ * π) 为上界。 -/
theorem distLeLam_6 {r : (MSS → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : MSS → ZMod (p ^ n)} (hA : LocU (pairV A₁ A₂)) {Z : MSS → Δ} (hi : Indep (pairV A₁ A₂) Z) (hD : LocU D)
    (extAux_22 : DetBy D Z) {c : Fin 3 → W.M.F} (hc : ∀ v, StabFix Z (c v)) (σ : MixRen) {δ π : ℝ}
    (flat : σ • (APF.RMA.box (T.G j A₂) (T.G j D)) = (APF.RMA.box (T.G j A₂) (T.G j D)))
    (move : ∀ v, dist (σ • (APF.RMA.box (lam.toNNReal • r (isHomMap A₁ A₂ (toNNRealSubm v))) (c v)))
      (APF.RMA.box (lam.toNNReal • r (isHomMap A₁ A₂ (toNNRealSubm v))) (c v)) ≤ δ)
    {spanUniv_3 : W.M.F} (hysAux : spanUniv_3 = isDnsSm (toNNRealSubm3 η lam) fun v => (APF.RMA.box (c v) (lam.toNNReal • T.G j D))) (hπ : radius (polyIff spanUniv_3) ≤ π) :
    dist (σ • (APF.RMA.box (APF.RMA.box (T.q j (isHomMap A₁ A₂ 6)) (hiN η lam • T.G j A₂)) spanUniv_3))
      (APF.RMA.box (APF.RMA.box (T.q j (isHomMap A₁ A₂ 6)) (hiN η lam • T.G j A₂)) spanUniv_3) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  subst hysAux
  have hG := T.eqvReflMat j hj.le
  obtain ⟨hr₁, hr₂⟩ := exactsDiffHj hj hr
  have hIndepIff3 := (indepIff.1 hA).2.1
  have mvPLam : StabFix Z (lam.toNNReal • T.G j D) := smMat7 ((hG.eqv.evalEqU hD).mono extAux_22) _
  refine (lamToNNReal hp hj hr hA hi (fun v => smMatGt (hc v) mvPLam) σ (δ := 3 * δ) ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp)
    obtain ⟨affA, -, iL⟩ := indepIff.1 (shiftMod hA (toNNRealSubm v))
    rw [indepGtEq iL (indep11 hi _) ((hr₁.isCentered _ affA).smul _) (smMat7 (hr₁.eqv.evalEqU affA) _) ((hG.isCentered _ hIndepIff3).smul _)
      (smMat7 (hG.eqv.evalEqU hIndepIff3) _) (hc v) mvPLam, isoWithEq, ← boxE, smul_comm σ, flat]
    exact (distBd18 _ _ _).trans (move v)
  · have h0 := ok.valueNonneg_39
    have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.normLeN
    have lab : ∀ v : Fin 3, radius (APF.RMA.box (lam.toNNReal • r (isHomMap A₁ A₂ (toNNRealSubm v))) (lam.toNNReal • T.G j A₂)) ≤ 2 * lam * ℓ :=
      fun v => by
        have h₁ := (logBd37 hr₁ hr₂ (indepIff.1 (shiftMod hA (toNNRealSubm v))).1).trans ok.normLeN
        have h₂ := (logBd37 hG (T.diffHj j hj.le) hIndepIff3).trans ok.normLeN
        refine (spanLeCard _ _).trans ?_
        rw [val3, val3, ok.lamEq_12]
        nlinarith
    have existsNeZeroInjective : √(H (pairV A₁ A₂)) ≤ 2 * ℓ := by
      have sq := Real.sqrt_le_iff.1 ok.normLeN
      rw [(indepIff.1 hA).2.2.H, (indepIff.1 hA).1.H, hIndepIff3.H]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq.2]⟩
    have sum := Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => lab v
    have polyMvP := mul_le_mul ok.lamBound_18 existsNeZeroInjective (Real.sqrt_nonneg _) (by positivity)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at sum
    gcongr 3 * δ + 2 * √(?_)
    exact mul_le_mul (by linarith) hπ (valNN _) (by positivity)

/-- 利用外延性证明关于平方根的断言。 -/
theorem lamSpanUniv {r : (MSS → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : MSS → ZMod (p ^ n)} {Z : MSS → Δ} (hZImpl : Loc Z) (hD : LocU D) (extAux_22 : DetBy D Z) (eqvAux_56 : DetBy V Z)
    {c : Fin 3 → W.M.F} (hc : ∀ v, StabFix Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, LocU L → Indep L Z →
      dist (APF.RMA.box (lam.toNNReal • r (fun ω => L ω + isHomMap V D (toNNRealSubm v) ω)) (c v)) (APF.RMA.box (lam.toNNReal • r L) (c v)) ≤ δ)
    {spanUniv_3 : W.M.F} (hysAux : spanUniv_3 = isDnsSm (toNNRealSubm3 η lam) fun v => (APF.RMA.box (c v) (lam.toNNReal • T.G j D))) (hπ : radius (polyIff spanUniv_3) ≤ π)
    {C : MSS → Γ} (hC : DetBy C Z) {f : Γ → ZMod (p ^ n)} (hf : eventProb (fun ω => isHomMap V D 6 ω ≠ f (C ω)) ≤ τ) :
    IndepDist (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (stabProj C spanUniv_3) := by
  have hG := T.eqvReflMat j hj.le
  have hq := T.hLt2 j hj
  obtain ⟨A, hA, hi⟩ := isRatLeSqrt (ZMod (p ^ n) × ZMod (p ^ n)) hZImpl
  set A₁ : MSS → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : MSS → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : LocU (pairV A₁ A₂) := hA
  replace hi : Indep (pairV A₁ A₂) Z := hi
  obtain ⟨σ, σ₁, σ₂, hAddEq_461⟩ := add70 hA hi eqvAux_56 extAux_22
  have hIndepIff3 := (indepIff.1 hA).2.1
  have affA : ∀ s, LocU (isHomMap A₁ A₂ s) := fun s => (indepIff.1 (shiftMod hA s)).1
  have iL : ∀ s, Indep (isHomMap A₁ A₂ s) Z := fun s => indep3 (indep11 hi s) (smInj _ _)
  have trivSqZeroExtToRingHom : ∀ s, moveVar σ (isHomMap A₁ A₂ s) = fun ω => isHomMap A₁ A₂ s ω + isHomMap V D s ω := fun s => by rw [loc7, σ₁, σ₂, add87]
  have hSpanUnivEqSubmodLoc : StabFix Z spanUniv_3 := hysAux ▸ smLoc hp hZImpl (fun v => smMatGt (hc v) (smMat7 ((hG.eqv.evalEqU hD).mono extAux_22) _)) _
  have main := distLeLam_6 ok hp hj hr hA hi hD extAux_22 hc σ (δ := δ) ?_ (fun v => ?_) hysAux hπ
  rotate_left
  · rw [isoWithEq, hG.eqv σ _ hIndepIff3, hG.eqv σ _ hD, σ₂, vIdL hAddEq_461 extAux_22]
    exact T.hLe_15 j hj.le _ _ (finLI hIndepIff3 hD (indep2 (indep3 hi (smInj2 _ _)) extAux_22))
  · rw [isoWithEq, smul_comm σ, (exactsDiffHj hj hr).1.eqv σ _ (affA _), trivSqZeroExtToRingHom, hc v σ hAddEq_461]
    exact move v _ (affA _) (iL _)
  rw [isoWithEq, isoWithEq, hq.eqv σ _ (affA _), trivSqZeroExtToRingHom, smul_comm σ, hG.eqv σ _ hIndepIff3, σ₂, hSpanUnivEqSubmodLoc σ hAddEq_461] at main
  have subalgebraMatrixGt : DetBy (f ∘ C) Z := fun ω ω' e => congrArg f (hC ω ω' e)
  obtain ⟨u', i'⟩ := shift (f := pairV (f ∘ C) D) (shiftMod hA 6) (indep11 hi 6) (zAux subalgebraMatrixGt extAux_22)
  replace u' : LocU (pairV (fun ω => isHomMap A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) := u'
  replace i' : Indep (pairV (fun ω => isHomMap A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) Z := i'
  obtain ⟨u₁, lamSm, i₁₂⟩ := indepIff.1 u'
  have dimA : dist (T.q j fun ω => isHomMap A₁ A₂ 6 ω + f (C ω)) (T.q j fun ω => isHomMap A₁ A₂ 6 ω + isHomMap V D 6 ω) ≤
      2 * lam * κ := (ok.binBd.distLeMul2 hq.eqv (T.diagonalLePow j hj) u₁ (trivSqZeroExtToRingHom 6 ▸ (affA 6).locA σ)
    ((mesSmLe fun ω h (e : isHomMap V D 6 ω = f (C ω)) => h (by rw [e])).trans hf)).trans
    (mul_le_mul_of_nonneg_right ok.lamBd5 ok.valueNonneg_49)
  refine hEHi hq.eqv (smMat11 C spanUniv_3) (affA 6) (indep2 (iL 6) hC) ?_
  rw [← indepGtMonoEq i₁₂ i' hC (hq.isCentered _ u₁) (hq.eqv.evalEqU u₁) ((hG.isCentered _ lamSm).smul (hiN η lam))
      (smMat7 (hG.eqv.evalEqU lamSm) _) hSpanUnivEqSubmodLoc,
    ← indepGtMonoEq (indepIff.1 (shiftMod hA 6)).2.2 (indep11 hi 6) hC (hq.isCentered _ (affA 6)) (hq.eqv.evalEqU (affA 6))
      ((hG.isCentered _ hIndepIff3).smul (hiN η lam)) (smMat7 (hG.eqv.evalEqU hIndepIff3) _) hSpanUnivEqSubmodLoc,
    projMonoEq (Z' := pairV (isHomMap A₁ A₂ 6) C) (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) ?_]
  · rw [add_comm _ (2 * lam * κ)]
    exact (distBd12 _ _ _).trans ((dist_triangle _ _ _).trans
      (add_le_add (((distBd17 _ _ _).trans (distBd17 _ _ _)).trans dimA) main))
  · intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (by rw [e₂]))) e₂

end ShareSmul
end APF.ResGeo
end
end

/- P.M11284 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ShareSmul
open RMA ENNIsDns

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
omit [NeZero q] [NeZero q'] in
theorem submodZModEq_6 {g : MixRen} {X₀ : MSS → ZMod q} (hX : moveVar g B.X = fun ω => B.X ω + X₀ ω) (hY : moveVar g B.Y = B.Y)
    (v : ℕ) : moveVar g (smZMod4 B v) = fun ω => smZMod4 B v ω + X₀ ω := funext fun ω => by
  have e₁ : B.X (g.1.symm ω) = B.X ω + X₀ ω := congrFun hX ω
  have e₂ : B.Y (g.1.symm ω) = B.Y ω := congrFun hY ω
  rw [smZMod4, B.mvPolynomialInl]
  simp only [moveVar, Function.comp_apply, mvPPoly2, lieLeNorm, e₁, e₂]
  ring

variable (h : PairComm s m q q')
include h
theorem PairComm.submodLePow_3 {E₁ E₂ : MSS → ZMod m} {a b : ℝ} (h₁ : eventProb (fun ω => E₁ ω ≠ sm2 m (lieLeNorm B.X) ω) ≤ a)
    (h₂ : eventProb (fun ω => E₂ ω ≠ sm2 m (lieLeNorm B.Y) ω) ≤ b) {v : ℕ} (hvAux : v ≤ 6) :
    eventProb (fun ω => isHomMap E₁ E₂ v ω ≠ sm2 m (lieLeNorm (smZMod4 B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  addBd5 (addBd10 h₁ h₂) (h.smLePow B hvAux) fun ω e e' => by
    simp only [not_or, not_not, sm2] at e e' ⊢
    simp [isHomMap, e.1, e.2, e']
theorem PairComm.submodLePow {E E₂ : MSS → ZMod m} {a b : ℝ} (h₁ : eventProb (fun ω => E ω ≠ sm2 m (lieLeNorm (smZMod4 B 6)) ω) ≤ a)
    (h₂ : eventProb (fun ω => E₂ ω ≠ sm2 m (lieLeNorm B.Y) ω) ≤ b) :
    eventProb (fun ω => isHomMap E E₂ (-6) ω ≠ sm2 m (lieLeNorm B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  addBd5 (addBd10 h₁ h₂) (h.smLePow B le_rfl) fun ω e e' => by
    simp only [not_or, not_not, sm2] at e e' ⊢
    simp [isHomMap, e.1, e.2, e']
theorem PairComm.locBox {E : MSS → ZMod m} (hE : FilterPrimesPrimes s E (lieLeNorm B.Y)) (v : ℕ) : FilterPrimesPrimes s (moveVar (B.g v)⁻¹ E) (lieLeNorm B.Y) := by
  have := hE.locA (h.locA22 B) (B.g v)⁻¹
  rwa [show moveVar (B.g v)⁻¹ (lieLeNorm B.Y) = lieLeNorm (moveVar (B.g v)⁻¹ B.Y) from rfl,
    show moveVar (B.g v)⁻¹ B.Y = B.Y from (congrArg _ (B.mvPolynomialInl_2 v).symm).trans (zId8 _ _)] at this
end Box

theorem powBoundAux_59 {s : Sc} {m : ℕ} [NeZero m] {E E' : MSS → ZMod m} {V : MSS → ℤ} (h : FilterPrimesPrimes s E V) (h' : FilterPrimesPrimes s E' V) :
    eventProb (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 :=
  two_mul (s.J⁻¹ ^ 4) ▸ addBd5 h.2 h'.2 fun _ e e' => not_not.2 ((not_not.1 e).trans (not_not.1 e').symm)
theorem arithmeticSubIff_9 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [cBd 7] with s hJA p
  exact_mod_cast (hJA.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
/-- 清除分母后证明关于乘方的断言。 -/
theorem arithmeticSubIff_10 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J,
    SrLam ((p.1 : ℕ) ^ n) s.lam s.srMem (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [lamBd2, nLeLam 1, evalEqDep (n * (C₀ + 1)), evalE9 1 2, cLeLam 80, cBd 2] with
    s ⟨ht, htlAux, hLamEqDivEqMulInv⟩ binBd hn hl h80 hJA p
  have hJ0Aux : 0 < s.J := by linarith
  have hAlgNeZero : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have hMatEval : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have existsNeZeroInjective : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨hAlgNeZero.le, by unfold Sc.srMem; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, existsNeZeroInjective⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := binBd _ _ (by positivity) share (existsNeZeroInjective.trans (by linarith))
    rw [Sc.tiA, pow_one, pow_one, ← le_div_iff₀' hAlgNeZero] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
/-- 利用单调性证明乘方的比较关系。 -/
theorem mulLeLam_2 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    PairComm s ((p.1 : ℕ) ^ n) (s.logLeRk2 n C₀ k') (s.logLeRk2 n C₀ k) := by
  filter_upwards [arSubIff n (C₀ := C₀) (by omega), mulLePow2 n (C₀ := C₀) (by omega), cBd 18] with
    s mulEqCard ⟨_, _, base⟩ hJA p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.algMap n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.algMap n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have powBd65 : ∀ i, 1 ≤ i → s.algMap n C₀ ≤ s.logLeRk2 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.leLeftLamLe _ _ _, s.leLeftLamLe _ _ _, fun X hX => (mulEqCard _ X (powBd65 k' (by omega)) hX).2 p,
    fun Y hY => (mulEqCard _ Y (powBd65 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.logLeRk2 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.logLeRk2, Sc.logLeRk2]
    push_cast
    have pow : (1 : ℝ) ≤ s.algMap n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.algMap n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.algMap n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.algMap n C₀ : ℝ) ^ k * s.algMap n C₀ := by gcongr
      _ ≤ (s.algMap n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)

end APF.ResGeo.ShareSmul
end
end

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
/-- 逐点验证APF.RMA.box的等式。 -/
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
/-- 逐步推得模整数环的等式。 -/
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

/-- 改写后证明DistSm的等式。 -/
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

/-- 选取 z 使 StabFix (pairV B.X B.Y) z。 -/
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
/-- 逐步推得 dist y (x E) ≤ √(γ * (4 * Q + γ))。 -/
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
/-- 逐点验证关于平方根的断言。 -/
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
/-- 选取 z 使 StabFix (pairV B.X B.Y) z。 -/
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
/-- 选取 a 使 StabFix (pairV B.X B.Y) z。 -/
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

/-- 利用单调性证明与半径有关的存在性结论。 -/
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

/-- 利用单调性证明与半径有关的存在性结论。 -/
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

/-- 给出 dist (entF W Z) (entF W Z') 的上界。 -/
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

/-- 在给定条件下推出 PowSqLe s n C₀ p.1。 -/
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

/-- 选取 C' 使 IsRat d w (R + 1) (B + s.lam ^ C')。 -/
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

/- P.M22662 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
omit [Fact p.Prime] [NeZero p] in
/-- 构造满足基数条件的 c。 -/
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
