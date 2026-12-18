import Conjectures.Goldbach.AlreadFourTerm.Abc.RankComparison
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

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
/- P.M25942 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
private theorem monoInfLeLe {L : Type*} [CRL L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (hZImpl : Z ≤ Y ⊔ V' ⊔ T) : val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' := sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := RLat.strictMonotoneLe (inf_le_inf_left E hZImpl)
  have h₂ := RLat.subLeAdd E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := RLat.val_sup_add_val_inf (Y ⊔ V') T
  have h₄ := CRL.padicNonneg ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    RLat.strictMonotoneLe (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith
section measurabilityAux
variable {K : Type} [Field K] {M : FMS.{0} K}
private theorem polynomialEq_46 {g : M.toSMS.saEnd} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ} {A : M.Sub Unit}
    (hA : A ≤ Sub.sub18 (g ^ n) ⊥) : rank (A.sub3 (Polynomial.aeval g f) : M.Sub Unit) = rank A := by
  have isRelBind : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := isRelBind.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.sub18 (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.aId4 _).ge.trans ?_)
    rw [← one]
    refine (Sub.addBd11 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mul15] <;>
      refine (Sub.monotoneLLe _ ((Sub.galConnectionSub _).l_le ?_)).trans (Sub.subEqBot5 _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [sub6 (Polynomial.aeval g f) A, bot, FMS.rank_bot, add_zero]
private theorem polynomialLeB {g : M.toSMS.saEnd} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.sub18 (g ^ n) ⊥) (h : ∀ i ≤ n, A.sub3 (g ^ i) ≤ B) : A.sub3 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sumLeB fun i _ => (Sub.smulMemLe _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.mul15]
    exact ((Sub.monotoneLLe _ ((Sub.galConnectionSub _).l_le hA)).trans (Sub.subEqBot5 _).le).trans bot_le
end measurabilityAux
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
namespace SrCan
variable (S : SrCan dep)
private theorem submodLtAdd : (S.submodAux_35 : ℝ) < S.P.N + 1 := Nat.ceil_lt_add_one S.valPos7.le
private theorem posCardLe : 8 ≤ S.P.N := by
  have h₁ := S.factorialBoundValuePosLe
  have h₂ := S.ok.cardDepLe
  have h₃ := S.ok.ε_pos
  have h₄ : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) * S.P.ε := by positivity
  rw [S.ok.variableChangeEq] at h₁
  nlinarith [S.valPos7]
private theorem measurableSetBound_6 (c : ℝ) :
    MeasurableSet (S.P.srCl ∩ {ω | ∀ β' : WCP.inrE dep, S.P.y ω β' ≤ c}) := by
  have := S.P.msSr (B := WCP.inrE dep)
  refine S.P.msSetSr2.inter ?_
  measurability
private theorem valueNonneg_185 {ω : srA (WCP.inrE dep)} (h : ω ∈ S.P.srCl) (β : WCP.inrE dep) :
    0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have h₁ := (h.1 β).2
  simp only [morGt] at h₁
  exact ⟨(h.2 β).1, by simp only [BindD.y]; linarith⟩
private theorem fIffLeCard : (exCastSubmat (fIff dep) S.κ).real (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submodAux_35 + 2}) ≤
    2 * (S.P.r * (3 * S.P.N) ^ Fintype.card (WCP.inrE dep)) := by
  have hN := S.posCardLe
  have hNBd4 := S.submodLtAdd
  let G : Set (WCP.inrE dep → ℝ) := Set.Icc 0 fun _ => 3 * S.P.N
  have sub : S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submodAux_35 + 2} ⊆ S.P.subringAux_55 G := fun ω h =>
    ⟨h.1.1, fun β => (S.valueNonneg_185 h.1 β).1, fun β => by linarith [(S.valueNonneg_185 h.1 β).2, h.2 β]⟩
  have intE : volume.real G = (3 * S.P.N) ^ Fintype.card (WCP.inrE dep) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by simp only [Pi.zero_apply]; linarith]
    simp
  have flat := S.ok.hMulBound_9 G measurableSet_Icc fun x hx β => ⟨hx.1 β, by linarith [hx.2 β]⟩
  rw [intE] at flat
  have pos : 0 ≤ S.P.r * (3 * S.P.N) ^ Fintype.card (WCP.inrE dep) := by have := S.ok.r_pos; positivity
  have small : 10 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 := by nlinarith [S.ok.cardDepLe, S.ok.ε_pos]
  refine (measureReal_mono sub).trans ?_
  nlinarith [(abs_le.1 flat).2, mul_le_mul_of_nonneg_right small pos]
private theorem cellLeCard (β : WCP.inrE dep) :
    rank (S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submodAux_35 + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submodAux_35)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep))) := by
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.submodAux_35 - 2) _ S.P.s (S.measurableSetBound_6 _) S.ok.hValueNonneg_16
    fun ω h => ⟨?_, ?_⟩).trans ?_
  · have := h.2 β
    simp only [BindD.y] at this
    linarith
  · obtain ⟨h₀, h₁⟩ := S.valueNonneg_185 h.1 β
    have completionE := S.ok.completionE β
    simp only [BindD.y] at h₁
    have hj : (0 : ℝ) < (fIff dep β : ℝ) + 1 := by positivity
    have key : (ω β).1 + (fIff dep β * (ω β).1 + (ω β).2) / (fIff dep β + 1) + (S.P.A + S.P.Δ) / (fIff dep β + 1) ≤
        2 * (S.P.A + S.P.Δ) := by
      rw [add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ hj]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (fIff dep β)) (h₀.trans h₁.le)]
    linarith [S.submodLtAdd, S.valPos7]
  · rw [S.X.law]
    refine (mul_le_mul_of_nonneg_left S.fIffLeCard (Real.exp_pos _).le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left S.ok.small S.ok.r_pos.le]
theorem liftLeCard (β : WCP.inrE dep) :
    rank (S.m.lift (S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submodAux_35 + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submodAux_35))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  have meet := S.cellLeCard β
  set E := S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submodAux_35 + 2}) with hE
  set Y := S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submodAux_35) with hY
  let T : Set (srA (WCP.inrE dep)) := {ω | ∃ β, S.P.R ≤ (ω β).2}
  have hT : MeasurableSet T := by measurability
  have hV := S.P.msSetSr4 (B := WCP.inrE dep)
  have hK : S.X.smMat5 S.P ≤ S.X.C.cell S.P.sr49ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.hCell2 _ _ hV.compl hT]
    refine S.X.C.cellBd (S.P.msSetSr.diff S.P.msSetSr2) (hV.compl.union hT)
      (LE.le.eventuallySubset fun ω h => ?_)
    by_contra hω
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, T, Set.mem_ofPred_eq, not_exists, not_le] at hω
    exact h.2 ⟨hω.1, fun β' => ⟨(h.1 β').2, hω.2 β'⟩⟩
  have keep : Y = Y ⊓ S.X.C.cell S.P.sr49 ⊔ Y ⊓ S.X.C.cell S.P.sr49ᶜ :=
    S.X.single26 β _ {v | ∀ β', S.P.A ≤ v β' ∧ v β' < S.P.A + S.P.Δ} (by measurability)
  have logA : rank (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.smMat5 S.P)) ≤ rank (E ⊓ Y) + val (S.X.C.cell T) :=
    monoInfLeLe (S.X.C.isComplCell hV) keep
      (S.X.C.cellBd (S.measurableSetBound_6 _) hV (LE.le.eventuallySubset fun ω h => h.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hK)
  rw [S.X.C.hCellEqReal T hT, S.X.law] at logA
  rw [← S.m.hLiftEq Y, ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.logLePow _).trans ?_
  have pos : 0 ≤ S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := measureReal_nonneg.trans S.ok.tail
  linarith [powSucc (inf_le_left : E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.smMat5 S.P) ⊓ S.X.M S.P ≤ _), S.ok.tail,
    valNonneg5 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.smMat5 S.P) ⊓ S.X.smMat5 S.P)]
private theorem mulEqEqMvPoly (β : WCP.inrE dep) (i : ℕ) :
    S.mulEq β ^ i = S.h.μ (MvPolynomial.X β ^ (S.p ^ β.1.2 * i)) := by
  rw [mulEq, ← pow_mul, map_pow]
private theorem mulEqBound (β : WCP.inrE dep) (i : ℕ) {H H' : Set (WCP.inrE dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.comapA d' β = S.comapA d β + i → (∀ β' ≠ β, S.comapA d' β' = S.comapA d β') → d' ∈ H') :
    (S.m.a.G.midFldGt H).sub3 (S.mulEq β ^ i) ≤ S.m.a.G.midFldGt H' := by
  have mv := S.mvPolyMonom_2 (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [← MvPolynomial.X_pow_eq_monomial, ← mulEqEqMvPoly] at mv
  refine (S.m.a.G.sBdSubIdLe (fun d => (?_ : _ = _ * S.m.a.G.π d).trans (congrArg (· * _) (mv d))) H).trans
    (S.m.a.G.sSubLe ?_)
  · rw [mul_assoc, S.m.a.G.idem]
  · rintro _ ⟨d, hd, rfl⟩ -
    refine h d hd _ ?_ fun β' hβ => ?_
    · have hp : (S.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.hp.out.ne_zero
      simp only [WittGeo.comapA, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [WittGeo.comapA, Finsupp.single_eq_of_ne hβ]
private theorem comapLeLift : S.m.a.G.midFldGt {d | ∀ β', S.comapA d β' ≤ 2 * S.submodAux_35} ≤
    S.m.lift (S.X.C.cell (S.P.srCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submodAux_35 + 2})) := by
  refine S.m.a.G.coordLeZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono (S.X.C.cellBd ?_ (S.measurableSetBound_6 _)
    (LE.le.eventuallySubset fun ω h => ⟨h.1, fun β' => ?_⟩)))
  · have := S.P.msSr (B := WCP.inrE dep)
    refine S.P.msSetSr2.inter ?_
    measurability
  · linarith [(abs_le.1 (h.2 β')).2, hd β']
private theorem depComap (β : WCP.inrE dep) {J : S.m.N.toSMS.saEnd}
    (hJA : J ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.ddA + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.midFldGt {d | S.comapA d β ≤ S.submodAux_35}).sub3
      (idealSpan S.m.a.T (WCP.wittVec2 S.p (midCl S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submodAux_35)) := by
  have evalEqCard : eval3 {β} = Pi.single β 1 := by
    funext β'
    simp [eval3, Pi.single_apply]
  rw [Sub.mul15, ← evalEqCard]
  refine (Sub.monotoneLLe _ (S.depSubmod_2 hJA _)).trans (S.m.a.G.sBd3 ?_)
  rintro _ ⟨d, hd, w, hw, rfl⟩
  refine S.m.move _ _ _ _ ?_
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.ddA + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  have hw' : (w β : ℝ) / (S.p : ℝ) ^ (S.ddA + β.1.2) ≤ 2 := (div_le_iff₀ hp).2 (by exact_mod_cast hw.1)
  have add : S.comapA (d + w) β = S.comapA d β + (w β : ℝ) / (S.p : ℝ) ^ (S.ddA + β.1.2) := by
    simp only [WittGeo.comapA, Pi.add_apply, Nat.cast_add, add_div]
  rw [Finset.sum_singleton]
  linarith [show S.comapA d β ≤ S.submodAux_35 from hd]
theorem subLeCard_4 (β : WCP.inrE dep) :
    rank (Sub.sub18 (S.mulEq β ^ S.submodAux_35) ⊥ ⊓ S.m.a.G.midFldGt {d | S.comapA d β ≤ S.submodAux_35 ∧ ∀ β', S.comapA d β' ≤ 2 * S.submodAux_35}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  obtain ⟨J, hJA, f, hf, e⟩ := S.h.lift.top β
  replace e : _ = Polynomial.aeval (S.mulEq β) f := e
  rw [← polynomialEq_46 hf inf_le_left]
  refine (powSucc (le_inf ?_ ?_)).trans (S.liftLeCard β)
  · refine (polynomialLeB f inf_le_left fun i hi => ?_).trans S.comapLeLift
    refine (Sub.monotoneLLe _ inf_le_right).trans (S.mulEqBound β i fun d hd d' h₁ h₂ β' => ?_)
    rcases eq_or_ne β' β with rfl | hβ
    · linarith [hd.1, (Nat.cast_le (α := ℝ)).2 hi]
    · exact (h₂ β' hβ).trans_le (hd.2 β')
  · rw [← e]
    refine (Sub.monotoneLLe _ (inf_le_right.trans (S.m.a.G.sSubLe ?_))).trans (S.depComap β hJA)
    exact fun d hd _ => hd.1
private theorem subLeCard_5 (T : Finset (WCP.inrE dep)) :
    rank (Sub.sub18 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.submodAux_35))) ⊥ ⊓
      S.m.a.G.midFldGt {d | (∀ β ∈ T, S.comapA d β ≤ S.submodAux_35) ∧ ∀ β, S.comapA d β ≤ 2 * S.submodAux_35}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep))) := by
  induction T using Finset.induction_on with
  | empty =>
    have bot : Sub.sub18 (1 : S.m.N.toSMS.saEnd) (⊥ : S.m.N.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.aId4 _).ge.trans ((Sub.galConnectionSub _).l_u_le _))
    simp [bot, FMS.rank_bot]
  | insert β T hβ ih =>
    rw [sub6 (S.mulEq β ^ S.submodAux_35), Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul,
      Finset.prod_insert hβ, mul_comm (MvPolynomial.X β ^ _), map_mul, ← mulEqEqMvPoly]
    refine add_le_add ((powSucc (le_inf ?_ ?_)).trans ih) ((powSucc (le_inf inf_le_right ?_)).trans (S.subLeCard_4 β))
    · refine (Sub.galConnectionSub _).le_u ?_
      rw [← Sub.mul15]
      exact (Sub.galConnectionSub _).l_le inf_le_left
    · refine (Sub.monotoneLLe _ inf_le_right).trans
        (S.mulEqBound β _ fun d hd d' h₁ h₂ => ⟨fun β' h => ?_, fun β' => ?_⟩)
      · exact (h₂ β' (ne_of_mem_of_not_mem h hβ)).trans_le (hd.1 β' (Finset.mem_insert_of_mem h))
      · rcases eq_or_ne β' β with rfl | h
        · linarith [hd.1 β' (Finset.mem_insert_self _ _)]
        · exact (h₂ β' h).trans_le (hd.2 β')
    · exact inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.sSubLe fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))
theorem kernel : rank (S.cardEqLinMap ⊓ S.m.a.G.midFldGt {d | ∀ β, S.comapA d β ≤ S.submodAux_35}) ≤
    5 * Fintype.card (WCP.inrE dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  refine le_trans (powSucc (inf_le_inf_left _ (S.m.a.G.sSubLe fun d hd _ => ?_)))
    ((S.subLeCard_5 Finset.univ).trans_eq ?_)
  · exact ⟨fun β _ => hd β, fun β => by linarith [hd β, Nat.cast_nonneg (α := ℝ) S.submodAux_35]⟩
  · rw [Finset.card_univ]
    ring
end SrCan
end APF.PPM.WittGeo
end
end
/- P.M43370 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.RPosPiUnivIccTheory
open FMS SMS
section Cube
variable {B : Type} [Fintype B]
def expE (B : Type) (x y : ℝ) : Set (B → ℝ) := Set.pi Set.univ fun _ => Set.Icc x y
omit [Fintype B] in
theorem subIff14 {x y : ℝ} {v : B → ℝ} : v ∈ expE B x y ↔ ∀ β, x ≤ v β ∧ v β ≤ y := by
  simp only [expE, Set.mem_univ_pi, Set.mem_Icc]
theorem measurableSetExpEq (x y : ℝ) : MeasurableSet (expE B x y) := .univ_pi fun _ => measurableSet_Icc
theorem volumeEqCard_2 {x y : ℝ} (h : x ≤ y) : volume.real (expE B x y) = (y - x) ^ Fintype.card B := by
  rw [expE, Set.pi_univ_Icc, measureReal_def, Real.volume_Icc_pi_toReal (fun _ => h), Finset.prod_const,
    Finset.card_univ]
end Cube
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SrCan dep)
abbrev cellA (β : WCP.inrE dep) : ℝ := (S.p : ℝ) ^ β.1.2
theorem oneBound_81 (β : WCP.inrE dep) : 1 ≤ cellA S β :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
theorem cardLeOne : 100 * Fintype.card (WCP.inrE dep) * S.P.ε + 100 * S.P.ε ≤ 1 := by linarith [S.ok.cardDepLe]
theorem cardNonneg : 0 ≤ Fintype.card (WCP.inrE dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
theorem cardDepLe : S.P.ε ≤ 1 / 100 := by linarith [cardLeOne S, cardNonneg S]
theorem mulBoundAux_65 : 100 * S.P.Δ ≤ S.P.N := by
  have := mul_le_mul_of_nonneg_right (cardDepLe S) S.valPos7.le
  linarith [S.ok.variableChangeEq]
theorem comapBound_5 {t d : WCP.inrE dep → ℕ} (h : d ∈ S.intBd t) (β : WCP.inrE dep) :
    t β / cellA S β ≤ S.comapA d β ∧ S.comapA d β < t β / cellA S β + 1 := by
  obtain ⟨low, high⟩ := S.toCMemIntegralBound.1 h β
  refine ⟨low, high.trans_le ?_⟩
  rw [add_div]
  exact add_le_add le_rfl ((div_le_one (one_pos.trans_le (oneBound_81 S β))).2 (oneBound_81 S β))
def elimInrDep_7 (a : ℝ) : Set (WCP.inrE dep → ℕ) := ⋃ t ∈ framePre (cellA S) a S.P.Δ, S.intBd t
variable {S} {a : ℝ}
theorem powIff_35 {d : WCP.inrE dep → ℕ} : d ∈ elimInrDep_7 S a ↔ ∀ β, ∃ t : ℕ, d β / S.p ^ S.ddA = t ∧
    a ≤ t / (S.p : ℝ) ^ β.1.2 ∧ t / (S.p : ℝ) ^ β.1.2 < a + S.P.Δ := by
  simp only [elimInrDep_7, Set.mem_iUnion, frameIffMul (oneBound_81 S), exists_prop]
  exact ⟨fun ⟨t, ht, hd⟩ β => ⟨t β, hd β, ht β⟩, fun h => by
    choose t ht using h
    exact ⟨t, fun β => (ht β).2, fun β => (ht β).1⟩⟩
theorem aLeComap {d : WCP.inrE dep → ℕ} (h : d ∈ elimInrDep_7 S a) (β : WCP.inrE dep) :
    a ≤ S.comapA d β ∧ S.comapA d β < a + S.P.Δ + 1 := by
  simp only [elimInrDep_7, Set.mem_iUnion, frameIffMul (oneBound_81 S), exists_prop] at h
  obtain ⟨t, ht, hd⟩ := h
  have opTgt := comapBound_5 S hd β
  constructor <;> linarith [(ht β).1, (ht β).2]
theorem dMembership {d : WCP.inrE dep → ℕ} (h : ∀ β, a + 1 ≤ S.comapA d β ∧ S.comapA d β < a + S.P.Δ) :
    d ∈ elimInrDep_7 S a := by
  have own : d ∈ S.intBd fun β => d β / S.p ^ S.ddA := fun _ => rfl
  refine powIff_35.2 fun β => ⟨_, rfl, ?_⟩
  have opTgt := comapBound_5 S own β
  constructor <;> linarith [(h β).1, (h β).2]
theorem framePreEq_4 {Z : S.m.N.Sub Unit} (h : S.m.a.G.IsLocalIdeal Z) :
    rank (Z ⊓ S.m.a.G.midFldGt (elimInrDep_7 S a)) = ∑ t ∈ framePre (cellA S) a S.P.Δ, rank (Z ⊓ S.oneLeVal t) :=
  h.sum93 _ _ fun _ _ _ _ hNeA => Set.disjoint_left.2 fun _ hd hd' =>
    hNeA (funext fun β => (hd β).symm.trans (hd' β))
theorem cellEqFIff {E : Set (srA (WCP.inrE dep))} (hE : MeasurableSet E) :
    rank (S.X.C.cell E) = (exCastSubmat (fIff dep) S.κ).real E := by
  rw [← S.X.law, ← S.X.C.hCellEqReal E hE, subCardEq]
theorem liftBound_13 : S.m.a.G.midFldGt (elimInrDep_7 S a) ≤
    S.m.lift (S.X.C.cell (S.P.subringAux_124 (expE _ (a - 2) (a + S.P.Δ + 3)))) := by
  refine S.m.a.G.coordLeZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono ?_)
  refine S.X.C.cellBd (S.P.msSetSr2.inter ?_) (S.P.measurableSetSubring_5 (measurableSetExpEq _ _))
    (LE.le.eventuallySubset fun ω hω => ⟨hω.1.1, subIff14.2 fun β => ?_⟩)
  · rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le
      (((measurable_pi_apply β).comp S.P.msSr).sub_const _).abs measurable_const
  · have opTgt := abs_le.1 (hω.2 β)
    have hDep_3 := aLeComap hd β
    constructor <;> linarith
theorem liftBound_11 : S.m.lift (S.X.C.cell (S.P.subringAux_124 (expE _ (a + 3) (a + S.P.Δ - 3)))) ≤
    S.m.a.G.midFldGt (elimInrDep_7 S a) := by
  refine (S.m.liftLeComap _ (S.P.measurableSetSubring_5 (measurableSetExpEq _ _))).trans (S.m.a.G.sSubLe ?_)
  rintro d ⟨ω, hω, hd⟩ -
  refine dMembership fun β => ?_
  have opTgt := abs_le.1 (hd β)
  have hSubIffEq_2 := subIff14.1 hω.1.2 β
  constructor <;> linarith
theorem subringInclusion_3 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    S.P.subringAux_124 (expE (WCP.inrE dep) (a + 3) (a + S.P.Δ - 3)) ⊆ S.P.srCl := by
  refine fun ω hω => ⟨hω.1, fun β => ?_⟩
  have level := hω.1 β
  have hSubIffEq_2 := subIff14.1 hω.2 β
  simp only [BindD.y, morGt] at level hSubIffEq_2
  constructor <;> linarith [S.factorialBoundValuePosLe, S.ok.hMulBound_2, S.valPos7]
theorem depLeLift {E : Set (srA (WCP.inrE dep))} (hE : MeasurableSet E) (h : E ⊆ S.P.srCl) :
    (exCastSubmat (fIff dep) S.κ).real E ≤ rank (S.m.lift (S.X.C.cell E)) := by
  have matMass : E ∩ S.P.sr28 = E := Set.inter_eq_left.2 fun ω hω β => ⟨((h hω).1 β).1, ((h hω).2 β).1⟩
  have hAlgClosId3 : E ∩ (S.P.sr28 \ S.P.srCl) = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 (h hω.1)
  have := S.m.hLiftBound (S.X.C.cell E)
  rwa [MatZeroLocus.M, MatZeroLocus.smMat5, ← S.X.C.hCellE _ _ hE S.P.msSetSr,
    ← S.X.C.hCellE _ _ hE (S.P.msSetSr.diff S.P.msSetSr2), matMass, hAlgClosId3, S.X.C.cellEqBot, FMS.rank_bot,
    sub_zero, cellEqFIff hE] at this
theorem liftLeDep {E : Set (srA (WCP.inrE dep))} (hE : MeasurableSet E) : rank (S.m.lift (S.X.C.cell E)) ≤
    (exCastSubmat (fIff dep) S.κ).real E + S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  have h₁ := S.m.logLePow (S.X.C.cell E)
  have h₂ : rank (S.X.C.cell E ⊓ S.X.M S.P) ≤ rank (S.X.C.cell E) := powSucc inf_le_left
  linarith [valNonneg5 (S.X.C.cell E ⊓ S.X.smMat5 S.P), cellEqFIff (S := S) hE]
theorem cardBound_60 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) : rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) ≤
    (1 + (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  have hΔ := S.factorialBoundValuePosLe
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.hMulBound_18 (expE _ (a - 2) (a + S.P.Δ + 3)) (measurableSetExpEq _ _) fun x hx β => by
    constructor <;> linarith [(subIff14.1 hx β).1, (subIff14.1 hx β).2, mulBoundAux_65 S])).2
  have side : (S.P.Δ + 5) ^ Fintype.card (WCP.inrE dep) ≤ _ :=
    powBoundAux_126 (ε := S.P.ε) (by linarith) (by norm_num) hε.le (by linarith [S.ok.facBd]) (by linarith)
  rw [volumeEqCard_2 (by linarith), show a + S.P.Δ + 3 - (a - 2) = S.P.Δ + 5 by ring] at flat
  have len := (powSucc (liftBound_13 (a := a))).trans (liftLeDep (S.P.measurableSetSubring_5 (measurableSetExpEq _ _)))
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 + 10 * Fintype.card (WCP.inrE dep) * S.P.ε by linarith)
  have h₂ : (1 + 10 * Fintype.card (WCP.inrE dep) * S.P.ε) * (1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε) + S.P.ε ^ 2 ≤
      1 + (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]
theorem cardBound_67 (ha : 2 * S.P.Δ ≤ a) (ha' : a + S.P.Δ ≤ 2 * S.P.N) :
    (1 - (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) ≤
      rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) := by
  have hΔ := S.factorialBoundValuePosLe
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have flat := (abs_le.1 (S.ok.hMulBound_18 (expE _ (a + 3) (a + S.P.Δ - 3)) (measurableSetExpEq _ _) fun x hx β => by
    constructor <;> linarith [(subIff14.1 hx β).1, (subIff14.1 hx β).2, mulBoundAux_65 S])).1
  have side : _ ≤ (S.P.Δ - 6) ^ Fintype.card (WCP.inrE dep) :=
    powBoundAux_143 (ε := S.P.ε) _ (by linarith) (by linarith) (by linarith [S.ok.facBd])
  rw [volumeEqCard_2 (by linarith), show a + S.P.Δ - 3 - (a + 3) = S.P.Δ - 6 by ring] at flat
  have len := (depLeLift (S.P.measurableSetSubring_5 (measurableSetExpEq _ _)) (subringInclusion_3 ha ha')).trans
    (powSucc liftBound_11)
  have hX : 0 ≤ S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left side S.ok.r_pos.le)
    (show 0 ≤ 1 - 10 * Fintype.card (WCP.inrE dep) * S.P.ε by linarith)
  have h₂ : 1 - (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε ≤
      (1 - 10 * Fintype.card (WCP.inrE dep) * S.P.ε) * (1 - Fintype.card (WCP.inrE dep) * S.P.ε) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hX]
end APF.PPM.WittGeo.RPosPiUnivIccTheory
end
end
/- P.M58451 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
theorem SrCan.expLeRange (S : SrCan dep) (t : WCP.inrE dep → ℕ) {a : WCP.ProjH dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submodAux_35) :
    rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ rank (S.oneLeVal (t + a)) := by
  have rank := sub6 (S.h.μ (MvPolynomial.monomial a 1)) (S.oneLeVal t)
  have image := powSucc ((S.mvPolyMonom_2 a).oneLeVal t)
  have kernel := powSucc (inf_le_inf_left (S.oneLeVal t) (S.subBound_14 h))
  linarith
namespace RPosPiUnivIccTheory
variable (S : SrCan dep)
private theorem subBound_42 {t t' : WCP.inrE dep → ℕ} (ht : t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ framePre (cellA S) (3 * S.P.Δ) S.P.Δ) : rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ rank (S.oneLeVal t') := by
  rw [frameIffMul (oneBound_81 S)] at ht ht'
  have pos : ∀ β, 0 < cellA S β := fun β => one_pos.trans_le (oneBound_81 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.expLeRange t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.submodAux_35 * cellA S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submodAux_35 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.submodAux_35 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift
private theorem framePreEq_11 (a : ℝ) :
    ∑ t ∈ framePre (cellA S) a S.P.Δ, rank (S.oneLeVal t) = rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) := by
  simpa only [top_inf_eq] using (framePreEq_4 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm
private theorem framePreLeCard : ∑ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤
    5 * Fintype.card (WCP.inrE dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  simp only [inf_comm _ S.cardEqLinMap]
  rw [← framePreEq_4 S.sub79]
  refine le_trans (powSucc (inf_le_inf_left _ (S.m.a.G.sSubLe ?_))) S.kernel
  intro d hd _ β
  linarith [(aLeComap hd β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submodAux_35 from Nat.le_ceil _]
private theorem rkLeNcard {a : ℝ} (ha : 0 ≤ a) : (framePre (cellA S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := by
  refine (insertLeSubfield (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (powBoundAux_126 (by linarith [S.factorialBoundValuePosLe]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.facBd]) (by linarith [cardLeOne S, cardNonneg S, S.ok.ε_pos])) S.valuePos_41.le
private theorem cardLeFramePre_2 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 ≤
      (framePre (cellA S) a S.P.Δ).card := by
  refine le_trans ?_ (cardLeFramePre (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (powBoundAux_143 _ (by linarith [S.factorialBoundValuePosLe]) (by linarith [cardDepLe S])
    (by linarith [S.ok.facBd])) S.valuePos_41.le
private theorem subLeMul_8 {η : ℝ} (hη : η = (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) :
    ∃ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, |rank (S.oneLeVal t) - S.P.r / S.elimInrDep_6| ≤ 5 * η * (S.P.r / S.elimInrDep_6) ∧
      rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ 5 * η * (S.P.r / S.elimInrDep_6) := by
  have hΔ := S.factorialBoundValuePosLe
  have hN := mulBoundAux_65 S
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := mul_pos (pow_pos (by linarith) _) S.valuePos_41
  have total : S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) =
      S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := by field_simp [S.valuePos_41.ne']
  have up : 1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WCP.inrE dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6) ≤ (framePre (cellA S) a S.P.Δ).card :=
    fun a ha => by linarith [cardLeFramePre_2 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine jLeRk (T₂ := framePre (cellA S) (3 * S.P.Δ) S.P.Δ) (m := fun t => rank (S.oneLeVal t))
    (k := fun t => rank (S.oneLeVal t ⊓ S.cardEqLinMap)) hV (div_pos S.ok.r_pos S.valuePos_41) (by linarith) (by linarith) hε
    (by linarith) (fun _ => valNonneg5 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => subBound_42 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [rkLeNcard S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, framePreEq_11, hη]
    exact cardBound_67 le_rfl (by linarith)
  · rw [total, framePreEq_11, hη]
    exact cardBound_60 (by linarith) (by linarith)
  · rw [total]
    refine (framePreLeCard S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end RPosPiUnivIccTheory
theorem appE2 (dep : ι → ℕ) : DepCond_6 dep fun S C => ∃ t, S.GeneralPositionA t C := by
  refine ⟨5 * (13 * Fintype.card (WCP.inrE dep) + 1), 1, by positivity, one_pos, fun S _ => ?_⟩
  obtain ⟨t, ht, mass, ker⟩ := RPosPiUnivIccTheory.subLeMul_8 S rfl
  rw [RPosPiUnivIccTheory.frameIffMul (RPosPiUnivIccTheory.oneBound_81 S)] at ht
  have back : S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) = S.P.r := mul_div_cancel₀ _ S.valuePos_41.ne'
  have bound : S.elimInrDep_6 * (5 * ((13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r / S.elimInrDep_6)) =
      5 * (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.valuePos_41, back]
    exact mul_le_mul_of_nonneg_left mass S.valuePos_41.le
  · exact (mul_le_mul_of_nonneg_left ker S.valuePos_41.le).trans_eq bound
end APF.PPM.WittGeo
end
end
/- P.M12066 -/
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
variable {A : AGG} (d : ArakDeg A) (C : ℝ)
private theorem logNonneg_20 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.mulLeMulOfNonnegRightMulNonneg {C : ℝ} (hC : 200 ≤ C) : d.PrimesIsCoprime C := by
  intro k E p ν 𝔓 hc hp hd hν
  have powLeAdd := mul_le_mul_of_nonneg_right hC
      (mul_nonneg (sq_nonneg (E.sumR : ℝ)) (logNonneg_20 E.sumR))
  refine ⟨?_, fun v hvAux h => ?_⟩
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν (fun _ => 0) fun _ =>
        IsCoprimeInt.intLeStep d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [padicLog]
    linarith
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν _ fun _ => IsCoprimeInt.intLeStep2 d E hp hvAux h
    rw [IsCoprimeInt.rangeEqLog d (IsCoprimeInt.oneInfty E hp)] at sum
    simp only [padicLog]
    linarith
section CoprimeCardCondition
variable {k : ℕ} (E : SuppDeg A k) {p : ℤ × ℤ}
private theorem natAbsLeLe (v : Fin k) (i j : Fin 2) : |E.exIsFac v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.exIsFac v q.1 q.2).natAbs)
      (Finset.mem_univ (i, j))).trans
    (E.bound v)
private theorem oneBd4 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.exIsFac v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((natAbsLeLe E v i j).trans (by omega))
  simpa [zero] using E.one v
private theorem eqZeroOrPosImpRightLe : E.sumR = 0 ∨ (1 : ℝ) ≤ E.sumR ∧ (1 : ℝ) ≤ E.H := by
  refine E.sumR.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast oneBd4 E v⟩
private theorem addLeMax_6 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H)
    (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith
private theorem logBound_80 (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast IsCoprimeInt.oneLeMax2 hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast oneBd4 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    addLeMax_6 (natAbsLeLe E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (natAbsLeLe E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (IsCoprimeInt.valNeZero23 E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using
          (Int.cast_le (R := ℝ)).2 le)
private theorem mDvdD (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D :=
        fun v w h => by
  have ne : E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0 ≠ 0 := fun e => E.pairwise_point_ne h <| by
    simp only [E.cast, matZ, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := addLeMax_6 (natAbsLeLe E v 0 0) (natAbsLeLe E w 0 1) (natAbsLeLe E v 0 1)
      ((abs_neg _).trans_le (natAbsLeLe E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => IsCoprimeInt.mDvdMul hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)
private theorem primesLeInt (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ padicLog (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) y z ≤
        A.mvP4 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (radius z.negShift * radius y.negShift) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := IsCoprimeInt.primesLeInt (IsCoprimeInt.valNeZero23 E hp)
    (mul_nonneg zero_le_two (logNonneg_20 E.H)) (mDvdD E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjointSpan, mem, lamBinEntropy_2⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← IsCoprimeInt.logE5 all, Finset.sum_union disjointSpan, padicLog]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) =>
        (neg_le_abs _).trans (IsCoprimeInt.padicLog2 ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [mvPEqSum2 (IsCoprimeInt.valNeZero23 E hp v) y z _ all, Finset.sum_union disjointSpan]
    linarith [mul_le_mul_of_nonneg_right lamBinEntropy_2 (mul_nonneg (valNN z.negShift) (valNN y.negShift))]
variable {d C} in
private theorem APF.ArakDeg.Log6.logLeMul_6 (h : d.Log6 C) (ν : CharZeroInj A) :
    -∑ v, d.suppLog ν (E.z v) - 4 * C * (E.sumR ^ 2 * Real.log (2 * E.H) + E.sumR ^ 2 * Real.log
        (2 * E.sumR)) ≤
      d.degSupp ν (E.sections (2 * E.sumR)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring
private theorem sumBound_21 (hp : E.saMvP (atTopElim p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤
        t * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.rHBd (atTopElim p)).mom1) * ∑ v, (E.R v - (E.z v).mom1) * ln v := by
  have dEqAdd : (E.sumR : ℝ) = k * R := by simp [BinFm.Data.sumR, hR]
  have inner : t * (E.sumR - (E.rHBd (atTopElim p)).mom1) - 2 * R * ∑ v, δ v ≤ ∑ v,
      (E.R v - (E.z v).mom1) * ln v := by
    rw [IsCoprimeInt.sum3 E hp, BinFm.Data.sumR, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (IsCoprimeInt.oneInfty E hp))
  have dualNum2 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [L2F.pow3 (show totalRank (A.M.Sub Unit) = 1 from A.mass)]
  rw [dEqAdd] at dualNum2 range ⊢
  linarith
end CoprimeCardCondition
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.lowGam {C₁ C₂ C : ℝ} (gam : d.Log6 C₁) (h₁ : 0 ≤ C₁)
    (star : d.PrimesIsCoprime C₂) (h₂ : 0 ≤ C₂) (hC : 8 * C₁ + C₂ ≤ C) : d.IsCoprimeLog C := by
  intro k E p hc hp
  have low := gam.logLeMul_6 E (CharZeroInj.triv A)
  have main := (star E p (CharZeroInj.triv A) (fun _ => ∅) hc hp
      (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs))
      (sq_nonneg (radius (E.rHBd (atTopElim p))))
  simp only [padicLog, Finset.sum_empty, mul_zero, Finset.sum_const_zero, trivE] at low main
  rw [← ht] at height
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have hLogEqLogLeLog_11 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.sumR) :=
      Real.log_le_log (by positivity) (by nlinarith)
  have hLogEqLogLeLog_6 : Real.log (2 * E.sumR) ≤ Real.log (2 * E.H * E.sumR) :=
      Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.sumR : ℝ)
  linarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog_11 (mul_nonneg h₁ sq),
      mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((logNonneg_20 E.sumR).trans hLogEqLogLeLog_6))]
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.arithmeticLowGam {C : ℝ} (hC : 8 * 90 + 200 ≤ C) :
    d.IsCoprimeLog C :=
  Arithmetic.E.DoubleFactorialPiLeFourTheory.lowGam d (gam := Arithmetic.E.DoubleFactorialPiLeFourTheory.logBound_58 d (le_refl (90 : ℝ)))
      (h₁ := by norm_num) (star := Arithmetic.E.DoubleFactorialPiLeFourTheory.mulLeMulOfNonnegRightMulNonneg d (le_refl (200 : ℝ)))
          (h₂ := by norm_num) hC
private theorem logBound_110 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C)
    (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤
          log7 C k R H := by
  have expE : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (logNonneg_20 H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (logNonneg_20 (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [log7, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right expE (mul_nonneg h₁ X)]
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.dataShare {C₁ C₂ C : ℝ} (gam : d.Log6 C₁) (h₁ : 0 ≤ C₁)
    (star : d.PrimesIsCoprime C₂) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) : d.IsCoprimeSupp C := by
  intro k E R p ν hR hc hp hν
  have dEqAdd : E.sumR = k * R := by simp [BinFm.Data.sumR, hR]
  obtain ⟨𝔓, hd, share⟩ := primesLeInt E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ hDecEq => hν ℓ hDecEq v ((share v).1 ℓ hℓ)
  have low := gam.logLeMul_6 E ν
  have err := dEqAdd ▸ logBound_110 h₁ h₂ hC k R E.H
  have hLogEqLogLeLog_11 := logNonneg_20 E.H
  have dualAux_3 : ∀ v, radius (E.z v).negShift * radius (E.rHBd (atTopElim p)).negShift ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (IsCoprimeInt.rBd2 (E.int v))
        (IsCoprimeInt.rBd2 (IsCoprimeInt.oneInfty E hp)) (valNN _) (by positivity)
    rw [hR, dEqAdd, Nat.cast_mul] at this
    linarith
  have expIdentityMemSubalgebra : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) (E.rHBd (atTopElim p)) (E.z v) ≤
      ∑ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (dualAux_3 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln hMax3 : Fin k → ℝ, (∀ v, 0 ≤ hMax3 v) →
      (∀ v, ht p - hMax3 v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v,
          hMax3 v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) + (E.sumR + (E.rHBd (atTopElim p)).mom1) *
          (∑ v, (E.R v - (E.z v).mom1) * padicLog (𝔓 v) (E.u v p) + ∑ v,
              (E.R v - (E.z v).mom1) * ln v) := by
    intro ln hMax3 pos h
    have := sumBound_21 E hp hR (ht p) (ln := fun v => padicLog (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => hMax3 v + k * (2 * Real.log (2 * E.H)))
          (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hMax3 : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 :=
      fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ hvAux h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) hMax3
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have mvP4 := (le_abs_self _).trans (mvPLog (IsCoprimeInt.valNeZero23 E hp v) (E.rHBd (atTopElim p))
        (E.z v))
    have err := logBound_110 (C := C) le_rfl le_rfl (by linarith) k R E.H
    have expE : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) hLogEqLogLeLog_11
    linarith [mul_le_mul_of_nonneg_right (logBound_80 E hc hp v)
        (mul_nonneg (valNN (E.z v).negShift) (valNN (E.rHBd (atTopElim p)).negShift)),
      mul_le_mul_of_nonneg_left (dualAux_3 v) hLogEqLogLeLog_11, mul_le_mul_of_nonneg_right expE X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [SuppDeg.u, hvAux]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ IsCoprimeInt.valNeZero23 E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, IsCoprimeInt.log15 h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0)
          (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using hMax3 v
    have main := inf v₀ hvAux h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_filter] at this
    rw [show d.logBd16 (E.rHBd (atTopElim p)) (E.z v₀) (k * R) R = d.logBd16 _ _ E.sumR (E.R v₀) by rw [dEqAdd, hR]]
    linarith
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.arithmeticDataShare {C : ℝ} (hC : 4 * 90 + 200 + 10 ≤ C) :
    d.IsCoprimeSupp C :=
  Arithmetic.E.DoubleFactorialPiLeFourTheory.dataShare d (gam := Arithmetic.E.DoubleFactorialPiLeFourTheory.logBound_58 d (le_refl (90 : ℝ)))
      (h₁ := by norm_num) (star := Arithmetic.E.DoubleFactorialPiLeFourTheory.mulLeMulOfNonnegRightMulNonneg d (le_refl (200 : ℝ)))
          (h₂ := by norm_num) hC
end
end
end
end
end
/- P.M63992 -/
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
variable {A : AGG} (d : ArakDeg A)
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.massFin {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (gam : d.LogDeg C₀)
    (hC : 16 * C₀ + 416 ≤ C) : d.IsCoprimeMass C := by
  intro k E p hp
  exact ⟨AGG.massA E.toData E.fin (ResTriv.zNeZero3 ℚ hp),
      ResTriv.errBd d E h₀ gam hC hp⟩
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.arithmeticMassFin {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.IsCoprimeMass C :=
  Arithmetic.E.DoubleFactorialPiLeFourTheory.massFin d (h₀ := by norm_num)
      (gam := Arithmetic.E.DoubleFactorialPiLeFourTheory.eNNRealToRealNonneg d (le_refl (90 : ℝ))) hC
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.finAux_7 {C₀ C : ℝ} (hC₀ : d.LogDeg C₀) (hC : C₀ + 96 ≤ C) :
    d.PrimesLog3 C := by
  intro k E h₀
  exact ⟨PadicPure.rangeA2 E, PadicPure.rangeNonneg2 E, PadicPure.rangeLeLog d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => PadicPure.padicValBd2 d E ℓ h₀ hu hoff fin hz⟩
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.arithmeticFin {C : ℝ} (hC : 90 + 96 ≤ C) : d.PrimesLog3 C :=
  Arithmetic.E.DoubleFactorialPiLeFourTheory.finAux_7 d (hC₀ := Arithmetic.E.DoubleFactorialPiLeFourTheory.eNNRealToRealNonneg d (le_refl (90 : ℝ))) hC
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.finRangeAux {C₁ C₂ C₃ C : ℝ} (star : d.PrimesIsCoprime C₁)
    (hC₁ : 0 ≤ C₁) (gam : d.Log6 C₂) (hC₂ : 0 ≤ C₂) (hValuePos_31 : 0 ≤ C₃)
    (sections2 : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.IsFinGenerated z → BinFm.IntStep z R → 1 ≤ |x| →
      d.ratDefect (AGG.sub37 z R) (mat110 x R) ≤ z.mom1 * Real.log |(x : ℝ)| + C₃ * R ^ 2 *
          Real.log (2 * R)) (hC : C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C) : d.SuppMonomialH C := by
  intro a b c E R₀ R₁ ν ha hab add isRelBind hR₀ hR₁
    fin range mvPIffEval off
  have h : FromColsSubTh.SubIffFam a b c E R₀ R₁ ν := ⟨ha, hab, add, isRelBind, hR₀, hR₁, fin, range, mvPIffEval, off⟩
  have dEqAdd := h.dEqAdd
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2
      (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have towerA := sections2 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at towerA
  have above := h.evalEqZero3 d star
  have below := h.finEqRk d towerA
  have sections := gam h.eval8 ν (2 * E.sumR) (by rw [h.evalEqMul]; omega)
  simp only [FromColsSubTh.SubIffFam.eval8, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.degSupp ν (h.eval8.sections (2 * E.sumR)) at sections
  have m₁ := FromColsSubTh.logBd25 (m := 2 * E.sumR + 2 * R₁) (n := E.sumR) (by omega) (by nlinarith)
  have m₂ := FromColsSubTh.logBd25 (m := 4 * R₀ + 3) (n := E.sumR) (by omega) (by nlinarith)
  have m₃ := FromColsSubTh.logBd25 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.sumR + 2 * R₁)) (n := E.sumR)
      (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₀ ≤ E.sumR)
  have n₁ : (R₁ : ℝ) ≤ E.sumR := by exact_mod_cast (by omega : R₁ ≤ E.sumR)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.sumR : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have expE : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * lamBinEnt (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := valNonneg22 (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left expE hC₁
  have e₆ := mul_le_mul_of_nonneg_left expE hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.arithmeticFinRange {C : ℝ} (hC : 200 + 8 * 90 + 2 * 160 + 329 ≤ C) :
    d.SuppMonomialH C :=
  Arithmetic.E.DoubleFactorialPiLeFourTheory.finRangeAux d (star := Arithmetic.E.DoubleFactorialPiLeFourTheory.mulLeMulOfNonnegRightMulNonneg d (le_refl (200 : ℝ)))
      (hC₁ := by norm_num) (gam := Arithmetic.E.DoubleFactorialPiLeFourTheory.logBound_58 d (le_refl (90 : ℝ)))
          (hC₂ := by norm_num) (hValuePos_31 := by norm_num)
    (sections2 := fun _ _ _ hfin hz hx => FromSum.oneLeLog4 d hfin hz hx) hC
end
end
end
end
end
/- P.M66291 -/
section
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
open APF
section
open RMA CAT0
namespace APF.CastSeparable
private theorem powBoundAux_274 {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (hLamBd3 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ)
    (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have hValuePos_27 : 0 < β := one_pos.trans_le hβ
  have hValueNonneg_39 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have mvP4 : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have analyticAtEqEval : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith
private theorem logBound_98 {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]
private theorem inlInrCastPos {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {R N : ℕ}
    (hN : 0 < N)
    (h : BinFm.IntStep y R) : StepLog y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (suppMonomialIff.2 h).2⟩
  have inlInr_2 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have statement_eq_proof_type : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ inlInr_2, ← Int.cast_natCast, ← Int.cast_mul, Int.cast_le,
        Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ inlInr_2]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, statement_eq_proof_type]
variable {A : AGG} (d : ArakDeg A) (ν : A.CharZeroInj) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ}
  {y : A.M.F}
private theorem logBound_112 [NeZero B] {I : Fin B → Finset MAI}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.LogLog C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (hBBound_13 : β ≤ B)
    (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) :
    -d.suppLog ν y ≤ 3 * β * a * radius y.negShift + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have B1A : (1 : ℝ) ≤ B := hβ.trans hBBound_13
  have hLogBoundEq := logBound_98 hR B1A ha
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have hPowEqLeCeil_4 : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have submoduleMatrix : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have y0A := valNN y.negShift
  set ϱ := radius y.negShift + a⁻¹ with hLamBd3
  have hMulEqFieldSimp_5 : a * ϱ = a * radius y.negShift + 1 := by rw [hLamBd3]; field_simp
  have hSizeLe : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have hValueNonneg_39 : 0 < Λ := by positivity
  have hMulEqBy_6 : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ hSizeLe]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [hMulEqFieldSimp_5]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := ptsLeEval d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L)
      (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) hValueNonneg_39 (by positivity)
        (by rw [range]; exact (inv_le_one_of_one_le₀ submoduleMatrix).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left hLogBoundEq (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left hMulEqBy_6 (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left mulReal (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨xEqZero, by rw [range]; exact inlInrCastPos hN hy⟩
  have total := powBoundAux_274 hβ hB (by positivity) hSizeLe (by positivity) hΛ ht
  have penalty : Λ / 2 * radius y.negShift ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have sumSm2 : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * radius y.negShift + 1) := by rw [hMulEqFieldSimp_5]
  linarith
private theorem mulBoundAux_70 [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ}
    (small : a ≤ 1 ∨ R = 0)
    (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤ B * R := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have le := suppLeMul d ν c size_le .univ xEqZero
  have range := rBd7 (matE7 A) R.cast_nonneg (suppMonomialIff.2 hy)
  rw [univEqRk] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp
private theorem bound [NeZero B] {I : Fin B → Finset MAI}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.LogLog C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (xEqZero : A.IsFinGenerated y)
    (hy : BinFm.IntStep y R) : -d.suppLog ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radius y.negShift + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log
          (2 + R * B * a) := by
  have a0 : 0 ≤ a := (szNonneg ν c 0).trans (size_le 0)
  have B1A : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow B1A (by norm_num)
  have hBBound_13 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have hPowEqBy_3 : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1A (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have mulReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (le_add_of_nonneg_right (by positivity)))
  have y0A := valNN y.negShift
  have C2Impl : 2 ≤ C := by linarith
  rw [two] at hPowEqBy_3 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.suppLog ν y ≤ B * R := mulBoundAux_70 d ν c size_le small xEqZero hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (logBound_112 d ν c hI fixed size_le hC₀ C0 hβ four hBBound_13 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) xEqZero hy).trans ?_
    gcongr
    norm_num
end APF.CastSeparable
open ArakDeg
section
variable {A : AGG} (d : ArakDeg A)
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.fixedSizeLe {C₀ C : ℝ} (box : d.LogLog C₀) (C0 : 0 ≤ C₀)
    (hC : 18 * C₀ + 33 ≤ C) : d.SgPrimes C := by
  intro B I g ν c a hI fixed size_le y R xEqZero hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← CastSeparable.suppLogE d ν g⁻¹ xEqZero, ← CastSeparable.isoEqEq3 g⁻¹ y]
  refine CastSeparable.bound d _ c hI (fun ℓ hℓ h hh => ?_)
      (fun i => (CastSeparable.sz4 ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (xEqZero.valStrictBd g⁻¹) (suppMonomialIff.1 (CastSeparable.actApp2 g⁻¹ (suppMonomialIff.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]
theorem Arithmetic.E.DoubleFactorialPiLeFourTheory.arithmeticBox {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.SgPrimes C :=
  Arithmetic.E.DoubleFactorialPiLeFourTheory.fixedSizeLe d (box := Arithmetic.E.DoubleFactorialPiLeFourTheory.degLog_3 d (le_refl (96 : ℝ)))
      (C0 := by norm_num) hC
end
end
end
end
end
/- P.M62081 -/
section
section
noncomputable section
namespace Arithmetic.E.DoubleFactorialPiLeFourTheory
open APF
theorem degLog_4 {A : AGG} (d : ArakDeg A) {C : ℝ} (hP : (3 + 4 * √gsRealA) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.NumMap C :=
  ⟨by linarith, finInlBound d hP, degLog_3 d (by linarith), arithmeticBox d (by linarith),
    arithmeticLowGam d (by linarith), arithmeticDataShare d (by linarith),
        hpSumLeSum d (by linarith),
    arithmeticMassFin d hC, arithmeticFin d (by linarith), arithmeticFinRange d (by linarith)⟩
end Arithmetic.E.DoubleFactorialPiLeFourTheory
end
end
end
/- P.M41443 -/
section
section
noncomputable section
namespace Arithmetic.E.DoubleFactorialPiLeFourTheory
open APF
theorem gaussianRealEq_8 : gsRealA = 3 := by
  have h := APF.gsEqFac 2
  norm_num [Nat.doubleFactorial] at h
  simpa [APF.gsRealA] using h
theorem gaussianRealBound : (3 + 4 * √gsRealA) * Real.pi ≤ 2000 := by
  rw [gaussianRealEq_8]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four Real.pi_pos.le
      (by norm_num)
  linarith
theorem degLog_2 {A : AGG} (d : ArakDeg A) : d.NumMap 2000 :=
  degLog_4 d gaussianRealBound (by norm_num)
end Arithmetic.E.DoubleFactorialPiLeFourTheory
end
end
end
