import Conjectures.Goldbach.AlreadSlopeTwo.GaussianLimits
import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds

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

/-! 沿指定滤子选取尺度，使估计中所需的不等式最终同时成立。 对幺幂矩阵的平移取平均，控制射影直线坐标的重合与距离。 对不同素数处的剩余几何统一选取点与约化映射。 -/

section -- P.M15416
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.Lift
open RMA CAT0
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X] [MulAction MixRen X] [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
end Cone
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
/-- 给出 3 * (R ^ 2 / N) / l⁻¹ ^ c 的上界。 -/ private theorem powBd183 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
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
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (projA S v) ≤ 2 * s.tiA c ∧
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

section -- P.M88393
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 用p定义 FamA。 -/ abbrev FamA (A : AGG) (n C₀ : ℕ) (s : Sc) := ∀ p : sm12 C₀ s.J, DenseD (p := p.1) (A.res p.1) n s.lam s.srMem
/-- 要求以 e 为上界。 -/ def RedFun {s : Sc} (𝒮 : FamA A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : sm12 C₀ s.J, (MSS → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : MSS → ℤ) : Prop :=
  EvalGtNcard ς fun p => ∀ E, FilterPrimesPrimes s E V → dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E)) ≤ e
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {sm29 : ResGG p} {lam η : ℝ} (S : DenseD sm29 n lam η)
end Inc
namespace RedFun
variable {s : Sc} {𝒮 : FamA A n C₀ s} {ς e : ℝ} {y : A.M.F} {x : ∀ p : sm12 C₀ s.J, (MSS → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : MSS → ℤ}
/-- 逐步推得 RedFun 𝒮 ratMono_2 e' y x V。 -/
theorem mono (h : RedFun 𝒮 ς e y x V) {ratMono_2 e' : ℝ} (renaming10 : ς ≤ ratMono_2) (he : e ≤ e') : RedFun 𝒮 ratMono_2 e' y x V :=
  EvalGtNcard.mono h renaming10 fun _ H E hE => (H E hE).trans he
/-- 逐点验证 RedFun 𝒮 ς e (g • y) x (moveVar g V)。 -/ theorem g (h : RedFun 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : MixRen) :
    RedFun 𝒮 ς e (g • y) x (moveVar g V) := EvalGtNcard.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : MSS → Γ), moveVar g⁻¹ (moveVar g Z) = Z ∧ moveVar g (moveVar g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.locA (hV.locA g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, DenseD.appTopEq, res7, dist_smul]
  exact H _ hat
end RedFun
/-- 以 s.J 为上界。 -/ private theorem smBd14 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [evalE9 (n * (C₀ + 1)) 1, lamBd2, cBd 2] with s hl ⟨ht, _, hJA⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * s.t) := by gcongr; exact this
    _ = n * (C₀ + 1) * s.t ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans hJA
/-- 在给定条件下推出 RedFun 𝒮 ς (e + s.tiA c) y x V'。 -/ theorem arSubIff8 (h₀ : 10 ≤ C₀) (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : MSS → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (entF (𝒮 p).W)) → MatPosBits s n C₀ V' →
    eventProb (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → RedFun 𝒮 ς e y x V → RedFun 𝒮 ς (e + s.tiA c) y x V' := by
  filter_upwards [nLeLam (c + 1), smBd14 n C₀, cBd 4, cLeLam 4, antitoneBd]
    with s binBd card hJA hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx mulEqCard hVV' h
  refine EvalGtNcard.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, valE2, opTgt⟩ := mulEqCard.2 p
  have j0A : 0 ≤ s.J⁻¹ := by positivity
  have hPSGt : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : FilterPrimesPrimes s E₀ V := by
    refine ⟨valE2, (ENNIsDns.addBd5 opTgt hVV' fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, sm2, sm2, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 4)]
  have mat15 : eventProb (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (ENNIsDns.addBd5 opTgt hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 4), mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 3), pow_nonneg j0A 3]
  have mulReal : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ j0A hPSGt 3).trans (by norm_num)
  have le : DistSm 0 (x p) fun E => (1 : ℝ≥0) • entF (𝒮 p).W E := by simpa only [one_smul] using valIffComap.1 (hx p).2
  have move := distLeBinEnt (hx p).1 le valE2 hE.1 mat15 mulReal
  have dimA := (binBd _ _ (pow_nonneg j0A 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [DenseD.dist8]
  refine move.trans (le_trans ?_ dimA)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 y' 使 IsRat d y' (s.t + 1) B。 -/ theorem arSubIff3 (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : MSS → ℤ),
    (∀ p E, LocU E → IntgFac (x p E) ∧ radius (x p E) ≤ 1 ∧ (x p E).mom1 = 0) → MatPosBits s n C₀ V → ς < 1 → e ≤ 1 / 2 → IsRat d y R B → RedFun 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ RedFun 𝒮 ς (e + s.tiA c) y' x V := by
  filter_upwards [distBd23 (c + 1), MatPosBits.hat, valPos13 h₀, evalEqDep 100, lamBd2, lamBd4 2 0 0, antitoneBd]
    with s clip hat hn ht ⟨_, tendstoGtCoeff, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx mulEqCard renaming10 he hy h
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √s.t ≤ s.t := by
    have : 10 ≤ √s.t := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ s.t by linarith)]
  have opTgt : ∀ p E, LocU E → dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E)) ≤ e →
      dist (A.reduceFil p.1 (y.truncate a)).negShift ((𝒮 p).evalEqZero2 (x p E)) ≤ e + s.tiA (c + 1) ∧
        |(y.truncate a).mom1| ≤ e + s.tiA (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (tendstoGtCoeff.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (L2F.lipschitzGtLam a).dist_le_mul (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E))
    rw [← DenseD.dist8, DenseD.smLocEq3, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← AGG.res10] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := distBd2 (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.reduceFil p.1 (y.truncate a))
      (((𝒮 p).coneIdMatIdEq _).1.trans mean)
    rw [AGG.resE2] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := EvalGtNcard.jLeRk h renaming10 hn
  obtain ⟨E, hE⟩ := hat mulEqCard p
  have mean := (opTgt p E hE.1 (hp E hE)).2
  have mulReal : s.tiA (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.tiA, Sc.tiA, pow_zero] at small
    rw [Sc.tiA, Sc.tiA] at this
    rw [Sc.tiA]
    linarith
  refine ⟨_, (hy.inlLeDist hA a).mono (by linarith) le_rfl, EvalGtNcard.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.res6]
  exact (opTgt p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
/-- 选取 C' 使 IsRat d w (R + 1) (B + s.lam ^ C')。 -/
theorem bLeIsRat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {Γ : Type} (Z : MSS → Γ) (v : A.M.F)
    (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (stabProj Z v) ≤ s.tiA c ∧ EvalGtNcard (s.tiA c) fun p =>
      dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj Z (existsAnalyticAtMulPos p))) ≤ dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p)) + s.tiA c := by
  obtain ⟨C', hC'⟩ := Lift.bLeIsRat2 hA h₀ (c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', lamBd4 3 0 c, cLeLam 1, antitoneBd]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B existsAnalyticAtMulPos hZImpl hvAux hR hB
  rw [pow_zero, mul_one, add_zero] at small
  have mvPowerSeriesConstantCoeff_5 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.distBd27 hZImpl v mvPowerSeriesConstantCoeff_5).and
    (eventually_all.2 fun p => Lift.distBd27 hZImpl (existsAnalyticAtMulPos p) mvPowerSeriesConstantCoeff_5)).exists
  have := Lift.sg26 Z I
  obtain ⟨w, hw, opTgt, hMeanRat⟩ := mean (Lift.sg23 Z I) v R B hvAux (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add opTgt hI).trans (by linarith)), hMeanRat.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.distBd59 (Lift.sg23 Z I) (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p))
  have h₃ := hIP p
  rw [← DenseD.dist8, DenseD.proj8] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
/-- 逐步推得半径的比较关系。 -/ theorem isRelBind (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (v : A.M.F) (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → EvalGtNcard (s.tiA c) fun p =>
      radius (polyIff (existsAnalyticAtMulPos p)) ≤ dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p)) + s.tiA c := by
  obtain ⟨C', hC'⟩ := bLeIsRat (n := n) hA h₀ (c + 1)
  filter_upwards [hC', lamBd4 2 0 c, cLeLam 1, antitoneBd]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B existsAnalyticAtMulPos hvAux hR hB
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, opTgt, hMeanRat⟩ := proj 𝒮 (fun _ => ()) v R B existsAnalyticAtMulPos ⟨∅, fun _ _ _ => rfl⟩ hvAux
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [polyIffE2, (matIffPolyIff v).1 (matH2 hvAux.mean)] at opTgt
  refine hMeanRat.mono (anti c.le_succ) fun p h => ?_
  rw [polyIffE2] at h
  have := dist_triangle_left ((𝒮 p).evalEqZero2 (polyIff (existsAnalyticAtMulPos p))) 0 (A.reduceFil p.1 w)
  rw [← radius, ← radius, ((𝒮 p).coneIdMatIdEq _).2, (resE2 p.1 w).2, radius.eq_1 w] at this
  linarith
/-- 构造满足对数条件的 C'。 -/ theorem submodMatrixLeLam (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧ dist w (stabProj B.X w) ≤ s.tiA c ∧
      radius w ≤ 3 * radius z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ EvalGtNcard (s.tiA c) fun p =>
        let e := 3 * dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) + 20
        let u := ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 u)) ≤ e ∧ radius (polyIff u) ≤ e ∧ radius (polyIff (stabProj B.smZMod5 u)) ≤ e := by
  obtain ⟨C₁, pre⟩ := Lift.exSubIffIsRat hA h₀ (c + 3)
  obtain ⟨C₂, proj⟩ := bLeIsRat (n := n) hA h₀ (c + 3)
  set m := C₁ + C₂
  refine ⟨m + 1, ?_⟩
  filter_upwards [pre, proj, isRelBind (n := n) hA h₀ (c + 3), Lift.smBd4 h₀, cLeLam 18, evalE9 1 2, evalEqDep 1, lamBd 3 m, cBd 2, lamBd4 5 0 c, antitoneBd]
    with s pre proj isRelBind idealLeOne hl tendstoGtCoeff ht hm hJA small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D valueNonpos hq hq' partEnt hz hR hD fix
  have h1 : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBd28 : s.tiA (c + 3) ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le (c + 3))
  have real90 : 5 * s.tiA (c + 3) ≤ s.tiA c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m := ⟨rkEqSm (by omega), rkEqSm (by omega), by positivity⟩
  have low : 18 ≤ s.lam * s.t ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * s.t ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), rkEqSm (show c + 1 ≤ c + 2 by omega), rkEqSm (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left tendstoGtCoeff (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.logE7 B hq hq'] at partEnt ⊢
  obtain ⟨v, hPreAr2, hPreArith_3, hPreAr⟩ := pre (fun i => B.g (toNNRealSubm i) • z) R D B.I (toNNRealSubm3 s.srMem s.lam) (fun _ => hz.g hA _)
    (hR.trans (rkEqSm (by omega))) hD partEnt (Lift.lamBound_21 (by linarith))
  obtain ⟨u, hProjSz, hSymbol_5, hProjSz2⟩ := proj 𝒮 (smSz B.I) v _ _ (fun p => (APF.RMA.box (hZImpl p.1 (fun i => (toNNRealSubm i : ℤ))
    (fun i => B.g (toNNRealSubm i) • valueNonpos p) 6) (toNNRealSubm3 s.srMem s.lam • negFil (𝒮 p).W B.I))) (smSz4 _).1 hPreAr2 (by linarith)
    (by linarith)
  have hLoc3 : Loc B.smZMod5 := Loc.locA ⟨_, dependsCoord q B.natural3⟩ _
  obtain ⟨w, sm67, hBoxRat_2, hBoxRat⟩ := proj 𝒮 B.smZMod5 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)) hLoc3 hProjSz
    (by linarith) (by linarith)
  have hAr3 := isRelBind 𝒮 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)) hProjSz (by linarith) (by linarith)
  have hSubmodZModEq_4 := isRelBind 𝒮 w _ _ (fun p => stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p))) sm67 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (sm67.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((hPreAr.depGt hProjSz2).depGt hBoxRat).depGt hAr3).depGt hSubmodZModEq_4).mono (by linarith) ?_⟩
  ·
    have cc := (smMatCl (X := A.M.F) B.smZMod5).1.projSmul (smMatCl B.smZMod5).2
    rw [← dist_smul (B.g 6), loc3, smul_inv_smul]
    exact ((CAT0.distBd14 cc w (CAT0.projMem cc u)).trans hBoxRat_2).trans (by linarith [pos (c + 3)])
  · have genEq : ∀ (g : MixRen) (y : A.M.F), radius (g • y) = radius y := fun g y => by
      rw [radius, radius, ← dist_smul g y, valEqZero4]
    have h₁ := Lift.distLeMulNNRealLe B.smZMod5 u
    have h₂ := Lift.distLeMulNNRealLe (smSz B.I) v
    simp only [genEq, Fin.sum_univ_three] at hPreArith_3 ⊢
    unfold radius at h₁ h₂ hPreArith_3 ⊢
    linarith [dist_triangle w (stabProj B.smZMod5 u) 0, dist_triangle u (stabProj (smSz B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).evalEqZero2 (B.g (toNNRealSubm i) • valueNonpos p)
    rw [← Lift.labelMonoGt B hq hq' (idealLeOne p) _ (fix p), DenseD.coneMatEq, DenseD.isoEqEq, DenseD.smId10, DenseD.appIncGt _ (injGtCl (idealLeOne p))] at h₂
    have lab : ∀ g : MixRen, dist (A.reduceFil p.1 (g • z)) ((𝒮 p).evalEqZero2 (g • valueNonpos p)) = dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) :=
      fun g => by rw [res7, DenseD.appTopEq, dist_smul]
    simp only [lab, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [res7, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end APF.ResGeo
end
end

section -- P.M78171
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
/-- 给出 radius (APF.RMA.box x y) 的上界。 -/
theorem spanLeCard {X : Type*} [MetricSpace X] [RMA X] [CAT0 X] (x y : X) : radius (APF.RMA.box x y) ≤ radius x + radius y := by
  simpa only [boxEqTop, radius] using distBd x y 0 0
/-- 在给定条件下推出 AMAlg s.srMem s.lam。 -/ theorem arSubIff2 : ∀ᶠ s : Sc in subIff2, AMAlg s.srMem s.lam := by
  filter_upwards [evalEqDep 3, cLeLam 0] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine subA (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith
/-- 用多项式估计证明 s.t⁻¹ / 2 ≤ √(winMass s.srMem) 等条件。 -/
theorem arithmeticSubIff_5 : ∀ᶠ s : Sc in subIff2, s.t⁻¹ / 2 ≤ √(winMass s.srMem) ∧ √(winMass s.srMem) ≤ s.t⁻¹ := by
  filter_upwards [arSubIff2, evalEqDep 1] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.srMem = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.expBd2⟩⟩
  have := h.hLe_7
  rw [e] at this ⊢
  nlinarith
/-- 利用单调性证明平方根的比较关系。 -/ theorem lamNonneg : ∀ᶠ s : Sc in subIff2, 0 ≤ (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem ∧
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
/-- 利用单调性证明 radius (T.G j E) ≤ √(n * winMass η)。 -/
theorem lamBound_19 (hj : j ≤ n) (hw : 0 ≤ winMass η) {E} (hE : LocU E) : radius (T.G j E) ≤ √(n * winMass η) :=
  Real.le_sqrt_of_sq_le ((T.hPowEqMul j hj E hE).1.trans_le (by gcongr))
end ValMvPH
end APF.ResGeo.TranscendentalEval
end
end

section -- P.M21861
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
/-- 用多项式估计证明 b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2。 -/ theorem mulLePow_44 {a b Z S β m : ℝ} (hS : 0 ≤ S) (hSLeZ : S ≤ Z) (ha : |a - Z| ≤ β) (hb : |b - S| ≤ β)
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
/-- 以 ∑ v, dist (D.z v) (S.evalEqZero2 (x v)) 为上界。 -/
theorem distBd21 (hk : k ≤ p) (D : BinFm.Data sm29.M k) (hg : ∀ v, D.g v = matZ _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.saMvP (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.rHBd (Q, (1 : ℤ))) (S.evalEqZero2 (hZImpl p (exMvIdeal k) x Q)) ≤ ∑ v, dist (D.z v) (S.evalEqZero2 (x v)) := by
  have hc := injGtOnePt (AlgebraicClosure (ZMod p)) p hk
  have e : D.rHBd (Q, (1 : ℤ)) = hZImpl p (exMvIdeal k) D.z Q := by
    rw [rangeBdOnePtEq p hc sm29.mass D (fun v => (hg v).trans (onePt8 _ v)), ← D.stepVarEq hQ, Int.cast_one]
  rw [e, DenseD.evalEqZero2, ← appA p hc]
  exact distBd19 p hc _ _ Q
/-- 给出 radius (lab T j α E E') 的上界。 -/
theorem toNNRealLePow_3 {W : ResGG p} (T : TowerConstsAux W n lam η) (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ winMass η)
    (hl : 0 ≤ lo η lam) {E E'} (hE : LocU E) (hEImpl : LocU E') : radius (lab T j α E E') ≤ 2 * lo η lam * √(n * winMass η) := by
  rw [lab, val3, toNNRealSubm2, Real.coe_toNNReal _ hl]
  have := (spanLeCard _ _).trans (add_le_add (mulBd12 T hj hα hw hE) (lamBound_19 T hj.le hw hEImpl))
  nlinarith
/-- 以 (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) 为上界。 -/ theorem hLeAdd {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν) (hω : 0 ≤ ω)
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
/-- 用线性估计证明 let x。 -/ theorem labLam {W : ResGG p} (T : TowerConstsAux W n lam η) :
    let x := fun v : Fin k => lab T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂
    (∀ v, (k * radius (x v)) ^ 2 - radius (hZImpl p (exMvIdeal k) x Q) ^ 2 ≤ 2 * k * lo η lam * (hiEnd η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * toNNRealSubm2 η lam)⁻¹ • hZImpl p (exMvIdeal k) x Q)
      (APF.RMA.box (T.ValMvPH j (α - 1 / k) (isHomMap E₁ E₂ Q)) (T.ValMvPH j (1 / k) E₂)) ≤ η * √(2 * winMass η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  refine T.toNNRealDist j hj k (exMvIdeal k) Q α E₁ E₂ (by omega) (injGtOnePt _ p hkp) (le_trans ?_ hα) hα' hE
  rw [div_le_iff₀ (by linarith)]
  linarith [hw.expBd4, hw.small]
include hl
/-- 以 e + 2 * η * √(winMass η) / k 为上界。 -/ theorem distLeAdd_9 {h : sm29.M.F} {e : ℝ}
    (hh : dist h (S.evalEqZero2 (hZImpl p (exMvIdeal k) (fun v => lab S.T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂) Q)) ≤ k * lo η lam * e) :
    dist (((k : ℝ≥0) * toNNRealSubm2 η lam)⁻¹ • h) (S.evalEqZero2 (APF.RMA.box (S.T.ValMvPH j (α - 1 / k) (isHomMap E₁ E₂ Q)) (S.T.ValMvPH j (1 / k) E₂))) ≤
      e + 2 * η * √(winMass η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 < lo η lam := by linarith [hw.mulBd2]
  have h₁ := (labLam hw hj hk hkp hα hα' hE Q S.T).2
  rw [← S.dist8, S.isoEqEq] at h₁
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (h₁.trans ?_))
  · rw [RMA.distE, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, toNNRealSubm2, Real.coe_toNNReal _ hlo.le, inv_mul_le_iff₀ (by positivity)]
    exact hh
  · have : √(2 * winMass η) ≤ 2 * √(winMass η) := by
      rw [Real.sqrt_mul two_pos.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have := hw.pos
    calc η * √(2 * winMass η) / k ≤ η * (2 * √(winMass η)) / k := by gcongr
      _ = _ := by ring
/-- 给出 b * (∑ v, a v - b) 的上界。 -/ theorem sumLeLam {W : ResGG p} (T : TowerConstsAux W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / √t)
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

section -- P.M25581
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG} (d : ArakDeg A) (n C₀ : ℕ)
/-- 要求存在 y 使 IsRat d y (s.t + 1) (s.lam ^ c)。 -/
def SubIffFamCond_3 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (V : MSS → ℤ), MatPosBits s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n j)) → ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ RedFun 𝒮 (s.erA a) (s.erA a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
/-- 用和定义 boxInitCond。 -/ abbrev boxInitCond (s : Sc) (n C₀ j : ℕ) := Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j))
/-- 将 rat、lift 等组织成一组数据。 -/ structure InitH {s : Sc} (𝒮 : FamA A n C₀ s) {j : ℕ} (B : boxInitCond s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G (s.t + 1) D
  lift : RedFun 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm B.Y)
  off : ∃ I, RenamingDisjoint I G ∧ coordIdx (s.logLeRk2 n C₀ (ex n j + 1)) B.natural3 ∉ I
/-- 将 rat、hDistBound_3 等组织成一组数据。 -/ structure MvPIsLeft {s : Sc} (𝒮 : FamA A n C₀ s) {j : ℕ} (B : boxInitCond s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  hDistBound_3 : dist y (stabProj B.X y) ≤ s.tiA 2
  shadow : EvalGtNcard ε fun p => ∃ yo, sm7 (𝒮 p).T j (ε * s.lam) yo ∧ StepH (yo B.X) R ∧ dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo B.X)) ≤ ε * s.lam
/-- 记录与距离有关的约束。 -/ def MatAlg {s : Sc} {j : ℕ} (B : boxInitCond s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  EvalGtNcard ς fun p : sm12 C₀ s.J => dist (B.g p.1 • (APF.RMA.box (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G)))
    (APF.RMA.box (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G)) ≤ e
variable (n C₀)
/-- 要求存在 l 使 IsRat d y (s.lam ^ 3) (s.lam ^ c)。 -/ def KeepKeep (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ EvalGtNcard (s.erA a) fun p => ∃ yo, sm7 (𝒮 p).T j (s.erA a * s.lam) yo ∧
    PderivGt (𝒮 p).T s j (s.erA a * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
    dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo (coordVar (s.logLeRk2 n C₀ (ex n j + 1)) l))) ≤ s.erA a * s.lam
/-- 要求存在 l 使 IsRat d y (s.lam ^ 4) (s.lam ^ c)。 -/ def SubIffFamCond_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ EvalGtNcard (s.erA a) fun p => ∃ yh, SubmodSubmodCondCond (𝒮 p).T j (s.erA a * s.lam) yh ∧
    ∀ E, FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yh E)) ≤ s.erA a * s.lam
/-- 要求存在 l 使 IsRat d y (s.lam ^ 5) (s.lam ^ c)。 -/ def SubIffFam (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧ RedFun 𝒮 (s.erA a) (s.erA a * s.lam) y (fun p => (𝒮 p).T.q j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
/-- 要求存在 y 使 IsRat d y (s.t + 1) D。 -/ def IsRatVal {s : Sc} (𝒮 : FamA A n C₀ s) (x : ∀ p : sm12 C₀ s.J, (MSS → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop := ∀ L, MesUnif s.J z L → ∃ y, IsRat d y (s.t + 1) D ∧ RedFun 𝒮 ε ε y x L
/-- 用平方根定义 val5。 -/ def Sc.val5 (s : Sc) : ℝ := (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem
variable (n C₀)
/-- 规定乘方所需满足的全称条件。 -/ def SubIffFam4 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z →
  z ≤ C₁ * s.J → IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erA a) (s.val5 * j * z + s.lam ^ c)
end APF.ResGeo
end
end

section -- P.M74735
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 构造满足对数条件的 C'。 -/ theorem logBd40 (hA : NumMap d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ {k : ℕ} (E : AGG.SuppDeg A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.exIsFac v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.rHBd (atTopElim (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (radius (E.rHBd (atTopElim (Q, 1))).negShift * (∑ v, radius (E.z v).negShift - radius (E.rHBd (atTopElim (Q, 1))).negShift)) + s.lam ^ C' := by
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
/-- 清除分母后证明对数的比较关系。 -/ theorem logLeSubm2 (C₁ : ℝ) : ∀ᶠ s : Sc in subIff2, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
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
/-- 构造满足距离条件的 C'。 -/ theorem dLeLam : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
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
/-- 利用单调性证明对数的比较关系。 -/ theorem sumLeDist (C₁ : ℝ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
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

section -- P.M13863
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 给出 |radius y - radius x| 的上界。 -/ theorem resLam_2 {P : Nat.Primes} {lam η : ℝ} (S : DenseD (p := P) (A.res P) n lam η) (y : A.M.F)
    (x : S.W.M.F) : |radius y - radius x| ≤ dist (A.reduceFil P y) (S.evalEqZero2 x) := by
  rw [← (resE2 P y).2, ← (S.coneIdMatIdEq x).2]
  exact subLeDist9 _ _
/-- 清除分母后证明平方根的比较关系。 -/ theorem mulLeLam_3 (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in subIff2, √(winMass s.srMem) / (16 * √n * √s.t) ≤ 1 / 16 ∧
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
/-- 将 X、Y 等组织成一组数据。 -/ structure IndepH (d : ArakDeg A) {s : Sc} (𝒮 : FamA A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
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
/-- 用lab定义 x。 -/ abbrev IndepH.x {s : Sc} {𝒮 : FamA A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : sm12 C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := lab (𝒮 p).T j α (isHomMap (U.E₁ p) (U.E₂ p) (exMvIdeal k v)) (U.E₂ p)
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 构造满足距离条件的 C'。 -/ theorem logPos3 : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.IsFinGenerated (z v)) ∧ (∀ v, BinFm.IntStep (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).mom1| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C')) ∧ EvalGtNcard (ε₁ + ε₂ + s.tiA 1) fun p => ∀ v,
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
/-- 构造满足对数条件的 C'。 -/ theorem admEqRange (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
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
  refine ⟨_, fun v => radius (z v).negShift, logHeightLeNum.mono ?_ (hRkE.trans ?_), (opTgt.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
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
/-- 构造满足对数条件的 C'。 -/ theorem polynomialEqIdeal (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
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
        _ ≤ lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) + lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) :=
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

section -- P.M05318
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.AbsCast.srA]
open RMA
/-- 在给定条件下推出 AMAlg s.srMem s.lam。 -/ theorem Arithmetic.AbsCast.arSubIff2 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, AMAlg s.srMem s.lam := by
  filter_upwards [Arithmetic.AbsCast.evalEqDep 3 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine subA (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith
/-- 用多项式估计证明 s.t⁻¹ / 2 ≤ √(winMass s.srMem) 等条件。 -/
theorem Arithmetic.AbsCast.arithmeticSubIff_5 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, s.t⁻¹ / 2 ≤ √(winMass s.srMem) ∧ √(winMass s.srMem) ≤ s.t⁻¹ := by
  filter_upwards [Arithmetic.AbsCast.arSubIff2, Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.srMem = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.expBd2⟩⟩
  have := h.hLe_7
  rw [e] at this ⊢
  nlinarith
/-- 利用单调性证明平方根的比较关系。 -/ theorem Arithmetic.AbsCast.lamNonneg : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 0 ≤ (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem ∧
    (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem ≤ s.lam := by
  filter_upwards [Arithmetic.AbsCast.arSubIff2, Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s h ht hl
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
end ValMvPH
end
end
end

section -- P.M73837
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
namespace toAffPt2
variable {s : Sc} (h : toAffPt2 s)
include h
/-- 证明 (s.lamE : ℝ) = s.lam。 -/ theorem lamE : (s.lamE : ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBd.le
/-- 证明 (s.matZMod r : ℝ) = s.t ^ r。 -/ theorem matZMod (r : ℕ) : (s.matZMod r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_pos h.valPos5 r).le
/-- 证明 0 < s.srMem 等条件。 -/ theorem arPos : 0 < s.srMem ∧ s.srMem ≤ 1 := ⟨h.valPos4 2, h.powLeLeOneInvPosLe (Nat.zero_le 2)⟩
/-- 用多项式估计证明 (hiN s.srMem s.lam : ℝ) ≤ 2 * s.lam。 -/ theorem arithmeticLeLam : (hiN s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.arPos
  have := h.lamStrictBd
  rw [hiN, hiEnd, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
/-- 逐步推得 winMass s.srMem ≤ s.srMem。 -/ theorem expBd2 : winMass s.srMem ≤ s.srMem := by
  obtain ⟨h₀, h₁⟩ := h.arPos
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end toAffPt2
/-- 要求 400 * Real.log q ≤ s.t ^ 2。 -/ def MatDer (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
/-- 在给定条件下推出 MatDer s (s.logLeRk2 n C₀ k)。 -/
theorem arithmeticBound_2 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k ≤ 2 * n + 51, MatDer s (s.logLeRk2 n C₀ k) := logBound_62 n (by omega) _
/-- 借助整数运算证明 ex n j + 1 ≤ 2 * n + 51。 -/ theorem sumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
/-- 借助整数运算证明 1 ≤ ex n j。 -/ theorem oneBound_19 (n j : ℕ) : 1 ≤ ex n j := by unfold ex; omega
/-- 借助整数运算证明s的比较关系。 -/ theorem coordBound (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k l, 1 ≤ k →
    MatPosBits s n C₀ (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [arSubIff n (C₀ := C₀) (by omega), oneBound_58 n (C₀ := C₀) (by omega)] with s elimSym_2 hb k l hk
  refine elimSym_2 _ _ (le_trans ?_ (prodLeDeg hb hk)) (coord3 (s.leLeftLamLe n C₀ k) l)
  simp [Sc.logLeRk2]
/-- 证明与模整数环有关的存在性结论。 -/ theorem arithmeticSubIff_4 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k l, 1 ≤ k → ∀ p : sm12 C₀ s.J,
    ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [coordBound n h₀, MatPosBits.hat] with s elimSym_2 hat k l hk using hat (elimSym_2 k l hk)
/-- 逐步推得 radius (T.G j E) ≤ 1。 -/ theorem oneBd15 (n : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p}
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j ≤ n, ∀ E, LocU E → radius (T.G j E) ≤ 1 := by
  filter_upwards [subIff6, powBdA19 n 0 0] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (valNN _), (T.hPowEqMul j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * winMass s.srMem ≤ j * s.erA 2 := mul_le_mul_of_nonneg_left hs.expBd2 (Nat.cast_nonneg _)
    _ ≤ n * s.erA 1 := mul_le_mul hj' (hs.powLeLeOneInvPosLe one_le_two) (hs.valPos4 _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Sc.erA] using hn
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
variable [MulAction MixRen X] [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
/-- 证明 StabFix Z (stabProj Z u)。 -/ theorem smMat11 {Γ : Type} (Z : MSS → Γ) (u : X) : StabFix Z (stabProj Z u) := (projE (smMatCl Z).1 (smMatCl Z).2 u).1
omit [CAT0 X] [IsIsometricSMul (↥MixRen) X] in
/-- 证明 StabFix Z (0 : X)。 -/ theorem submodMatrix_12 {Γ : Type} (Z : MSS → Γ) : StabFix Z (0 : X) := fun g _ => valEqZero4 g
end Cone
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 构造满足半径条件的 C'。 -/ theorem dLeIsRat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ {q : ℕ} [NeZero q] (W : MSS → ZMod q) (u : A.M.F) (R D : ℝ),
    LocU W → MatDer s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧ radius v ≤ radius u + s.lam * s.t / 20 + 2 ∧
      EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 v) (APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)) ≤ 2 := by
  obtain ⟨C₁, hF⟩ := isRatBd2 hA 1
  obtain ⟨C₂, prodMulDistribHprod⟩ := isRatBd hA h₀ (c + 2)
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff6, hF, prodMulDistribHprod, lamBd 1 (C₁ + 1)] with s hs hF prodMulDistribHprod hJA q _ W u R D hW hq hu hR hD
  have hH : 400 * H W ≤ s.t ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hValueNonneg_176, hDifferentiableAt⟩ := hF W hW.1 (by linarith [valNonneg20 W])
  have hOutDistinct := hValueNonneg_176.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hOutDistinct
  have hl := hs.lamStrictBd
  have ht := hs.valPos5
  obtain ⟨v, hvAux, opTgt, red⟩ := prodMulDistribHprod u _ _ _ _ _ hu hOutDistinct (hR.trans (hs.derivle (by omega)))
    (by linarith [hs.lamBd10, hs.derivle (show 2 ≤ c + 2 by omega), show 0 < s.lam * s.t ^ 2 by positivity])
    (hD.trans (hs.powBd52)) (by linarith [hs.powBd52])
  refine ⟨v, hvAux.mono le_rfl ?_, ?_, red.mono (hs.powLeLeOneInvPosLe2 (by omega)) fun p hp => ?_⟩
  · linarith [hs.lamBd8 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hFW : radius (entF A.toGsGeo W) ≤ s.t / 20 := abs_le_of_sq_le_sq' (by rw [radiusentropy hW.1]; linarith) (by positivity) |>.2
    have hLamEq : radius (s.lamE • F) ≤ s.lam * (s.t / 20 + s.tiA 1) := by
      rw [val3, hs.lamE]
      gcongr
      linarith [distBd15 F (entF A.toGsGeo W)]
    linarith [distBd15 v (APF.RMA.box u (s.lamE • F)), spanLeCard u (s.lamE • F), hs.oneBd14 (c + 2), hs.lamEqOne]
  · have hred : dist (A.reduceFil p.1 (s.lamE • F)) (s.lamE • entF (A.res p.1) W) ≤ 1 := by
      rw [AGG.resE, RMA.distE, hs.lamE, ← res4 p.1 hW.1, ← hs.lamEqOne]
      gcongr
      exact (distBd3 p.1 _ _).trans hDifferentiableAt
    have := distBd (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F)) (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.reduceFil p.1 v) (APF.RMA.box (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F)))
      (APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)), hs.oneBd14 (c + 2)]
/-- 选取 C' 使 IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C')。 -/
theorem isRatGtDist_2 (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {Γ : Type} (Z : MSS → Γ)
    {q : ℕ} [NeZero q] (W : MSS → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → LocU W → MatDer s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ EvalGtNcard (2 * s.tiA 1) fun p =>
      dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj Z (APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W)))) ≤
        s.t ^ r * dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo p)) + 3 := by
  obtain ⟨C₁, prodMulDistribHprod⟩ := dLeIsRat hA h₀ (k + 1)
  obtain ⟨C₂, hproj⟩ := bLeIsRat (n := n) hA h₀ (k + 1)
  refine ⟨c + C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff6, prodMulDistribHprod, hproj, evalE9 4 r, lamBd 1 (c + C₁ + 2)]
    with s hs prodMulDistribHprod hproj hr hJA 𝒮 Γ Z q _ W y yo hZImpl hW hq hy
  have aevalAux_88 := hy.smul hA (s.matZMod r)
  rw [hs.matZMod] at aevalAux_88
  have weight : ∀ m, 4 * (s.t ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.lamStrictBd m).le
  have hrange : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.lamBd10, hs.derivle (show 2 ≤ k + 1 by omega), hs.lamBd7 (show 0 < k + 1 by omega), pow_zero s.lam]
  have hRkE : s.t ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.derivle (show c + 1 ≤ c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega), hs.oneLeLam (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.derivle (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * s.t ^ 2 := mul_pos hs.lamStrictBd (pow_pos hs.valPos5 2)
  obtain ⟨v, hvAux, -, hLam_23⟩ := prodMulDistribHprod W _ _ _ hW hq aevalAux_88 (by linarith) (by linarith [hs.oneLeLam C₁])
  obtain ⟨w, hw, -, hSmall_7⟩ := hproj 𝒮 Z v _ _ (fun p => (APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W))) hZImpl hvAux (by linarith)
    (by linarith [hs.powBoundAux_72])
  refine ⟨w, hw.mono hrange ?_, (hLam_23.depGt hSmall_7).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left hRkE _).trans (hs.lamBd8 (by omega) (by omega))
  · linarith [hs.powLeLeOneInvPosLe2 (show 1 ≤ k + 1 by omega)]
  · have := distBd (A.reduceFil p.1 (s.matZMod r • y)) (s.lamE • entF (A.res p.1) W) (s.matZMod r • (𝒮 p).evalEqZero2 (yo p))
      (s.lamE • entF (A.res p.1) W)
    rw [dist_self, AGG.resE, RMA.distE, hs.matZMod, ← AGG.resE] at this
    have hMvPEqK : (𝒮 p).evalEqZero2 (APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W)) =
        (APF.RMA.box (s.matZMod r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W)) := by
      rw [DenseD.coneMatEq, DenseD.isoEqEq, DenseD.isoEqEq, DenseD.rangeStepEq _ hW.1]
    have h₂ := hp.2
    rw [hMvPEqK] at h₂
    linarith [hp.1, hs.oneBd14 (k + 1), dist_triangle (A.reduceFil p.1 v)
      (APF.RMA.box (A.reduceFil p.1 (s.matZMod r • y)) (s.lamE • entF (A.res p.1) W)) (APF.RMA.box (s.matZMod r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W))]
end APF.ResGeo.MvPCases
end
end

section -- P.M15198
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA in
/-- 逐步推得 SubIffFamCond_3 d n C₀ 0 a 0。 -/ theorem filterUpwardsIsRat (a : ℕ) : SubIffFamCond_3 d n C₀ 0 a 0 := by
  filter_upwards [subIff6] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith [hs.t]) (by simp), EvalGtNcard.filterH (hs.valPos4 a).le fun p E hE => ?_⟩
  have red : A.reduceFil p.1 0 = 0 := iffEqZeroDist.1 ((resE2 p.1 0).2.trans valEqZero8)
  beta_reduce
  rw [red, (𝒮 p).T.valEqZero21 E hE.1, DenseD.valEqZero31, dist_self]
  exact (hs.valPos4 a).le
include h₀
/-- 选取 B 使 InitH d 𝒮 B G (s.erA a) (s.lam ^ c)。 -/ theorem famZMod_3 {j a c : ℕ} (h : SubIffFamCond_3 d n C₀ j a c) : ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : FamA A n C₀ s,
    ∃ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) := by
  filter_upwards [h, coordBound n h₀] with s h elimSym_2 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (elimSym_2 (ex n j) 0 (oneBound_19 n j)) (qBd _)
  obtain ⟨I, hI⟩ := existsImpSubsetRfl hG.fin
  obtain ⟨l, hl⟩ := iNotMem (s.logLeRk2 n C₀ (ex n j + 1)) (insert (coordIdx (s.logLeRk2 n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := jBd (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
/-- 用线性估计证明 radius G ≤ 2。 -/ theorem subIffFam : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → RedFun 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) → radius G ≤ 2 := by
  filter_upwards [arithmeticSubIff_4 n h₀, oneBd15 n, valPos13 h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := EvalGtNcard.jLeRk lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := distBd15 (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
  rw [(resE2 p.1 G).2, (DenseD.coneIdMatIdEq _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
/-- 选取 C' 使 IsRat d w (s.lam ^ k) (s.lam ^ C')。 -/
theorem submodMatrixLeLam_2 (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → MatDer s q → MatDer s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (stabProj B.X w) ≤ s.tiA 2 ∧ radius w ≤ 3 * radius z + s.lam * s.t / 5 + 20 ∧ EvalGtNcard (s.tiA 1) fun p =>
        let e := 3 * dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) + 20
        let u := ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 u)) ≤ e ∧ radius (polyIff u) ≤ e ∧ radius (polyIff (stabProj B.smZMod5 u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := submodMatrixLeLam (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [subIff6, hQ, lamBd 1 c] with s hs hQ hJA 𝒮 q q' B z R valueNonpos hq hq' sq sq' hz hR fix
  unfold MatDer at sq sq'
  have ht := hs.valPos5
  obtain ⟨w, hw, opTgt, sqrtLog_7, red⟩ := hQ 𝒮 B z R _ valueNonpos hq hq' (by linarith [sq_nonneg s.t]) hz
    (by linarith [hs.oneLeLam k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, opTgt.trans (hs.powLeLeOneInvPosLe2 hk), sqrtLog_7.trans ?_, red.mono (hs.powLeLeOneInvPosLe2 (by omega)) fun _ h => h⟩
  · linarith [hs.lamBd10, hs.derivle hk, hs.oneLeLam k]
  · linarith [hs.lamBd7 (show c < c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega), hs.oneLeLam (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ s.t / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.lamStrictBd]
omit hA h₀ in
/-- 选取 yo 使 sm7 S.T j (δ + 4 * e) yo。 -/ theorem resLam {p : Nat.Primes} {lam η : ℝ} (S : DenseD (p := p) (A.res p) n lam η) {q q' : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0} (hw : StepH w R)
    (hsh : sm7 S.T j δ (locA3 B.smZMod5 (stabProj B.smZMod5 u))) (opTgt : dist (B.g 6 • A.reduceFil p w) (S.evalEqZero2 (stabProj B.smZMod5 u)) ≤ e) :
    ∃ yo, sm7 S.T j (δ + 4 * e) yo ∧ StepH (yo B.X) R ∧ dist (A.reduceFil p w) (S.evalEqZero2 (yo B.X)) ≤ e := by
  have hX := coord3 hq B.natural3
  have back : moveVar (B.g 6)⁻¹ B.smZMod5 = B.X := eIdL _ _
  set x := (B.g 6)⁻¹ • stabProj B.smZMod5 u with hx
  have read : locA3 B.smZMod5 (stabProj B.smZMod5 u) B.X = x := by rw [← back]; exact loc6 (smMat11 _ _) _
  have fix : StabFix B.X x := back ▸ (smMat11 B.smZMod5 u).smul _
  have distLeMul2 : dist (A.reduceFil p w) (S.evalEqZero2 x) ≤ e := by
    rwa [hx, S.appTopEq, ← dist_smul (B.g 6), smul_inv_smul]
  have liftBd : dist (A.reduceFil p w) (S.evalEqZero2 (x.truncate R)) ≤ e := by
    rw [S.smLocEq3, ← ((stepCondRes (δ := 0) p).1 hw).lamE2]
    exact le_trans (by simpa using (L2F.lipschitzGtLam R).dist_le_mul _ _) distLeMul2
  obtain ⟨eqv, hEqvFix⟩ := eqvEqY hX (y := x.truncate R) fun g hg => by rw [actStepCondEq, fix g hg]
  refine ⟨locA3 B.X (x.truncate R), (hsh.opTgt eqv hX (e := 2 * e) ?_).mono (by linarith), ?_, ?_⟩
  · rw [read, hEqvFix, ← S.dist8]
    linarith [dist_triangle_left (S.evalEqZero2 x) (S.evalEqZero2 (x.truncate R)) (A.reduceFil p w)]
  · rw [hEqvFix]
    exact stepH2 R x
  · rwa [hEqvFix]
/-- 构造满足半径条件的 a。 -/ theorem ackMem (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    ∃ y, MvPIsLeft d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.erA a') ∧ radius y ≤ s.t * s.lam := by
  obtain ⟨a₁, hloc⟩ := distLePolyIff n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, prodMulDistribHprod⟩ := dLeIsRat hA h₀ 2
  obtain ⟨C₂, hQ⟩ := submodMatrixLeLam_2 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [subIff6, hloc, prodMulDistribHprod, hQ, arithmeticBound_2 n h₀, arithmeticSubIff_4 n h₀, subIffFam (A := A) (n := n) h₀,
    lamBd 1 (c + 1), oneLeLam_2 (a₁ + a' + 2), mulBd7 1 (a' + 1)]
    with s hs hloc prodMulDistribHprod hQ small hat sqrtLog_7 hJA one tiA 𝒮 j hj B G hG
  set ε := s.erA (a₁ + a' + 2)
  have hl := hs.lamStrictBd
  have ht := hs.t
  have hlt : 100 * (s.lam * s.t) ≤ s.lam * s.t ^ 2 := by nlinarith [hs.mulLePow10]
  have hl1Aux : 100 * s.lam ≤ s.lam * s.t := by nlinarith
  have hq := s.leLeftLamLe n C₀ (ex n j + 1)
  have hPowLeG_3 := hG.rat.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hPowLeG_3
  obtain ⟨z, hz, hCoordSmall, hRedEqVerts⟩ := prodMulDistribHprod B.X _ _ _ (coord3 hq _) (small _ (sumLeCard n j)) hPowLeG_3
    (by linarith [hs.lamBd10]) (by linarith)
  have hOneBoundEq_2 := sqrtLog_7 𝒮 j hj.le _ _ _ G (oneBound_19 n j) (by linarith [hs.mulLeOne2 (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [val3, hs.lamE] at hCoordSmall
  choose valueNonpos fix opTgt sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, hDistBound_3, hCardEq_43, hValueNonposSmall⟩ := hQ 𝒮 B z _ valueNonpos hq (s.leLeftLamLe n C₀ _) (small _ (sumLeCard n j))
    (small _ ((Nat.le_succ _).trans (sumLeCard n j)))
    (hz.mono le_rfl (hs.lamBd8 (by omega) (by omega)))
    (by linarith [hs.lamBd10, hs.facBd]) fix
  refine ⟨y, ⟨hy, hDistBound_3, ((hRedEqVerts.depGt hG.lift).depGt hValueNonposSmall).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.facBd]⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.valPos4 (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.natural2 (oneBound_19 n j) p
  have hz₀ : dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := opTgt p E hE
    rw [← (𝒮 p).dist8, boxMidEqL, DenseD.coneMatEq, DenseD.isoEqEq, DenseD.isoEqEq, DenseD.rangeStepEq _ (coord3 hq _).1, dist_comm] at h₁
    have h₂ := distBd (A.reduceFil p.1 (s.lamE • G)) (s.lamE • entF (A.res p.1) B.X) (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
      (s.lamE • entF (A.res p.1) B.X)
    rw [dist_self, AGG.resE, RMA.distE, hs.lamE, ← AGG.resE] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.reduceFil p.1 z) (APF.RMA.box (A.reduceFil p.1 (s.lamE • G)) (s.lamE • entF (A.res p.1) B.X))
      (APF.RMA.box (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E)) (s.lamE • entF (A.res p.1) B.X)) ((𝒮 p).evalEqZero2 (valueNonpos p))]
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  have range : StepH y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, hsh, hrange, valuationAlgebraMap_5⟩ := resLam (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, hsh.mono (by linarith), hrange, by linarith⟩
end APF.ResGeo.MvPCases
end
end

section -- P.M25981
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} (d : ArakDeg A) (n C₀ : ℕ)
/-- 要求存在 y 使 IsRat d y (s.t + 1) (s.lam ^ c)。 -/
def Arithmetic.AbsCast.SubIffFamCond_3 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (V : MSS → ℤ), MatPosBits s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n j)) → ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ RedFun 𝒮 (s.erA a) (s.erA a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
/-- 要求存在 l 使 IsRat d y (s.lam ^ 3) (s.lam ^ c)。 -/
def Arithmetic.AbsCast.KeepKeep (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ EvalGtNcard (s.erA a) fun p => ∃ yo, sm7 (𝒮 p).T j (s.erA a * s.lam) yo ∧
    PderivGt (𝒮 p).T s j (s.erA a * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
    dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo (coordVar (s.logLeRk2 n C₀ (ex n j + 1)) l))) ≤ s.erA a * s.lam
/-- 要求存在 l 使 IsRat d y (s.lam ^ 4) (s.lam ^ c)。 -/
def Arithmetic.AbsCast.SubIffFamCond_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ EvalGtNcard (s.erA a) fun p => ∃ yh, SubmodSubmodCondCond (𝒮 p).T j (s.erA a * s.lam) yh ∧
    ∀ E, FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yh E)) ≤ s.erA a * s.lam
/-- 要求存在 l 使 IsRat d y (s.lam ^ 5) (s.lam ^ c)。 -/
def Arithmetic.AbsCast.SubIffFam (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧ RedFun 𝒮 (s.erA a) (s.erA a * s.lam) y (fun p => (𝒮 p).T.q j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
variable (n C₀)
/-- 规定乘方所需满足的全称条件。 -/
def Arithmetic.AbsCast.SubIffFam4 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z →
  z ≤ C₁ * s.J → IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erA a) (s.val5 * j * z + s.lam ^ c)
end
end
end

section -- P.M77111
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PerfectRingCoprimeTwoLeftTheory
open RMA APF.ResGeo
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 求出 triA p x y z 的等价表达式。 -/ theorem triEqEvalEq (x y z : M.F) : triA p x y z = evalE7 p (onePt2 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (onePt2 K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, onePt2]
  rw [triA, evalE7, nodes]
  refine rangeOnePtEq p _ _ _ _ fun v hvAux => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ hvAux)
  rw [injectiveOnePoint.extend_apply]
  fin_cases i <;> simp [onePt2]
/-- 改写后证明左端表达式等于 RMA.radius (triA p x y z)。 -/ theorem evalEqEqTri (hM : M.mass = 1) (x y z : M.F) (s : OnePoint K) :
    RMA.radius (evalE7 p (onePt2 K) ![x, y, z] s) = RMA.radius (triA p x y z) := by
  rw [triEqEvalEq, evalEqEq_10 hM p injectiveOnePoint _ s]
/-- 求出 g • triA p x y z 的等价表达式。 -/ theorem triEq_2 (W : GsGeo K) (g : sgEquiv) (x y z : W.M.F) : g • triA p x y z = triA p (g • x) (g • y) (g • z) := by
  rw [triEqEvalEq, triEqEvalEq, evalEqEq_7 p W g injectiveOnePoint]
  congr 1
  funext v
  fin_cases v <;> rfl
/-- 化简后得到 triA p (0 : M.F) 0 0 = 0。 -/ theorem triEqZero : triA p (0 : M.F) 0 0 = 0 := by
  simp only [triA, ite_self, valEqZero45]
/-- 分情况证明和的等式。 -/ theorem triEq_4 {n n' x y z : M.F} (hn : L2F.IsOpp n n') (hx : L2F.stepCan n n' x) (hy : L2F.stepCan n n' y)
    (hz : L2F.stepCan n n' z) (a b c : ℝ≥0) :
    triA p (APF.RMA.box x (a • n)) (APF.RMA.box y (b • n)) (APF.RMA.box z (c • n)) = (APF.RMA.box (triA p x y z) ((a + b + c) • n)) := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := sum6 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs; exact hx; exact hy; exact hz) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [triA, triA]
  convert keep using 3 with v
  split_ifs <;> rfl
/-- 改写后证明triA的比较关系。 -/ theorem triEq_6 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2F.IsOpp x₁ y₁) (o₂ : L2F.IsOpp x₂ y₂) (curA : L2F.IsOpp x₃ y₃)
    (keepAux : L2F.stepCan x₂ y₂ x₁) (keepAux_2 : L2F.stepCan x₃ y₃ x₁) (keepAux_3 : L2F.stepCan x₃ y₃ x₂) :
    triA p (APF.RMA.box x₁ x₃) (APF.RMA.box x₂ x₃) (APF.RMA.box x₁ x₂) = (APF.RMA.box (APF.RMA.box ((2 : ℝ≥0) • x₁) ((2 : ℝ≥0) • x₂)) ((2 : ℝ≥0) • x₃)) := by
  have zero : ∀ {n n' : M.F}, L2F.IsOpp n n' → L2F.stepCan n n' 0 := fun h => h.iffStepComm.2 (evalIff_2 _ _)
  have e₁ := triEq_4 p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := triEq_4 p o₂ keepAux (zero o₂) keepAux 0 1 1
  have e₃ := triEq_4 p curA keepAux_2 keepAux_3 (curA.stepA keepAux_2 keepAux_3) 1 1 0
  simp only [one_smul, RMA.valEqZero3, boxEqTop, xIdL, triEqZero, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]
/-- 改写后证明半径的等式。 -/ theorem triEqPow {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : L2F.IsOpp x₁ y₁) (o₂ : L2F.IsOpp x₂ y₂) (curA : L2F.IsOpp x₃ y₃)
    (keepAux : L2F.stepCan x₂ y₂ x₁) (keepAux_2 : L2F.stepCan x₃ y₃ x₁) (keepAux_3 : L2F.stepCan x₃ y₃ x₂)
    (i₁₂ : RMA.cPair x₁ x₂ = 0) (hMatrixEqZero_8 : RMA.cPair x₃ x₁ = 0) (hMatrixEqZero_9 : RMA.cPair x₃ x₂ = 0) :
    RMA.radius (triA p (APF.RMA.box x₁ x₃) (APF.RMA.box x₂ x₃) (APF.RMA.box x₁ x₂)) ^ 2 = 4 * (RMA.radius x₁ ^ 2 + RMA.radius x₂ ^ 2 + RMA.radius x₃ ^ 2) := by
  rw [triEq_6 p o₁ o₂ curA keepAux keepAux_2 keepAux_3, ← boxE, ← boxE, val3, mul_pow, powEqMat, powEqMat,
    RMA.matE _ x₃, curA.matE15 keepAux_2 keepAux_3, i₁₂, hMatrixEqZero_8, hMatrixEqZero_9]
  push_cast
  ring
end APF.Ultralimits.PerfectRingCoprimeTwoLeftTheory
end
end

section -- P.M71135
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PerfectRingCoprimeTwoLeftTheory
open RMA APF.ResGeo
variable {K : Type} [Field K] (W : GsGeo K) (l : ℝ≥0) {q : ℕ} [NeZero q]
/-- 由定义直接得到 lab W l Z = l • entF W Z。 -/ theorem oneInfty4 {Γ : Type} (Z : MSS → Γ) : lab W l Z = l • entF W Z := rfl
omit [Field K] in
/-- 证明 LocU fun ω => f (E ω)。 -/ theorem addMonoidHomMkGt {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : MSS → Γ} (h : LocU E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (gEqInl : Function.Surjective f) : LocU fun ω => f (E ω) :=
  h.comp (cardEqSubtype (AddMonoidHom.mk' f add) gEqInl)
section IsCMCond
variable {U V : MSS → ZMod q}
/-- 求出 RMA.radius (lab W l U) ^ 2 的等价表达式。 -/ theorem labEqLog (h : LocU U) : RMA.radius (lab W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [labEqPow W l h.1, h.H, ZMod.card]
omit [Field K] in
/-- 证明 LocU (U + V)。 -/ theorem addGt2 (h : LocU (pairV U V)) : LocU (U + V) :=
  addMonoidHomMkGt h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩
/-- 求出 (APF.RMA.box (lab W l U) (lab W l V)) 的等价表达式。 -/
theorem labEq_10 (h : LocU (pairV U V)) : (APF.RMA.box (lab W l U) (lab W l V)) = lab W l (pairV U V) := by
  rw [oneInfty4, oneInfty4, oneInfty4, (entropyindep (indepIff.1 h).2.2).1, boxE]
/-- 利用外延性证明左端表达式等于 (APF.RMA.box (lab W l U) (lab W l V))。 -/ theorem labEq_12 (ho : Odd q) (h : LocU (pairV U V)) :
    (APF.RMA.box (lab W l (U - V)) (lab W l (U + V))) = (APF.RMA.box (lab W l U) (lab W l V)) := by
  have two : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 ho)
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun a => (a.1 - a.2, a.1 + a.2)
  have inj : Function.Injective f := fun a b e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (two.mul_left_cancel (by linear_combination h₁ + h₂))
      (two.mul_left_cancel (by linear_combination h₂ - h₁))
  have valE2 : LocU (pairV (U - V) (U + V)) := addMonoidHomMkGt h f
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) (Finite.surjective_of_injective inj)
  rw [labEq_10 W l valE2, labEq_10 W l h, oneInfty4, oneInfty4]
  exact congrArg _ (leBdEq (fun _ _ e => congrArg f e) fun _ _ e => inj e)
variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 逐点验证半径的等式。 -/ theorem triEq_7 {U' V' : MSS → ZMod q} (h : LocU (pairV U V)) (h' : LocU (pairV U' V')) :
    RMA.radius (triA p (lab W l U') (lab W l (U' + V')) (lab W l V')) = RMA.radius (triA p (lab W l U) (lab W l (U + V)) (lab W l V)) := by
  obtain ⟨g, hg⟩ := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
  obtain rfl : moveVar g U = U' := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : moveVar g V = V' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨hU, hV, -⟩ := indepIff.1 h
  rw [← labEqZ W g l hU.1, ← labEqZ W g l hV.1, show moveVar g U + moveVar g V = moveVar g (U + V) from rfl,
    ← labEqZ W g l (addGt2 h).1, ← triEq_2, RMA.radius, RMA.radius, ← dist_smul g (triA p _ _ _), valEqZero4]
end IsCMCond
section NameKind
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
/-- 求出 entF W (coordVar q a) 的等价表达式。 -/ theorem coordEqValBound (a : ℕ) : entF W (coordVar q a) = W.F (PathP.F (coordPart {coordIdx q a})) :=
  congrArg (fun Y => W.F (PathP.F Y)) (coordAuxL hq a)
/-- 改写后证明关于L2F.IsOpp的断言。 -/ theorem labCoord (a : ℕ) : L2F.IsOpp (lab W l (coordVar q a)) (l • negFil W {coordIdx q a}) := by
  rw [oneInfty4, coordEqValBound hq]
  exact (W.valBd30 _).smul l
/-- 改写后证明关于L2F.stepCan的断言。 -/ theorem labCoord_2 {a b : ℕ} (h : a ≠ b) :
    L2F.stepCan (lab W l (coordVar q a)) (l • negFil W {coordIdx q a}) (lab W l (coordVar q b)) := by
  have hd : Disjoint ({coordIdx q a} : Finset MAI) {coordIdx q b} := Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have comapBdL := W.valBd40 PathP.evalIff6 (PathP.zeroLeOneMove (Y := coordPart {coordIdx q b}) le_rfl) hd
  rw [PathP.add_comm', PathP.aevalIffEqX] at comapBdL
  rw [oneInfty4, oneInfty4, coordEqValBound hq, coordEqValBound hq]
  exact (W.valBd30 _).smulStepH ((W.valBd30 _).smulStep comapBdL l) l
end NameKind
/-- 用和定义 natDeg。 -/ def natDeg (X Y Z : MSS → ZMod q) : Fin 4 → Fin 4 → MSS → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]
omit [NeZero q] in
/-- 证明 natDeg X Y Z i j = natDeg X Y Z j i。 -/ theorem finCasesEq_7 (X Y Z : MSS → ZMod q) (i j : Fin 4) : natDeg X Y Z i j = natDeg X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl
variable [Infinite K] [CharP K 2] [PerfectRing K 2]
/-- 以 9 / 2 * (l ^ 2 * Real.log q) 为上界。 -/ theorem triLeLog (hq : 2 ≤ q) (ho : Odd q) {U V : MSS → ZMod q} (h : LocU (pairV U V)) :
    RMA.radius (triA 2 (lab W l U) (lab W l (U + V)) (lab W l V)) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have valE2 : LocU fun ω (α : Fin 3) => coordVar q α ω := coordGt hq Fin.valEmbedding
  set X := coordVar q 0
  set Y := coordVar q 1
  set Z := coordVar q 2
  have p₀ : LocU (pairV (X - Z) (Y - X)) := addMonoidHomMkGt valE2 (fun w => (w 0 - w 2, w 1 - w 0))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)) fun c => ⟨![0, c.2, -c.1], by simp⟩
  have p₁ : LocU (pairV (X - Z) (Y + Z)) := addMonoidHomMkGt valE2 (fun w => (w 0 - w 2, w 1 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.1, c.2, 0], by simp⟩
  have p₂ : LocU (pairV (Y - Z) (X + Z)) := addMonoidHomMkGt valE2 (fun w => (w 1 - w 2, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.2, c.1, 0], by simp⟩
  have p₃ : LocU (pairV (Y - X) (X + Z)) := addMonoidHomMkGt valE2 (fun w => (w 1 - w 0, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![0, c.1, c.2], by simp⟩
  have hPowEqLeMulOfOneLeLeft_3 : LocU (pairV X Z) := addMonoidHomMkGt valE2 (fun w => (w 0, w 2)) (fun _ _ => rfl) fun c => ⟨![c.1, 0, c.2], rfl⟩
  have hFinrankEqEq : LocU (pairV Y Z) := addMonoidHomMkGt valE2 (fun w => (w 1, w 2)) (fun _ _ => rfl) fun c => ⟨![0, c.1, c.2], rfl⟩
  have hValEqEq_4 : LocU (pairV Y X) := addMonoidHomMkGt valE2 (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
  have t₀ := triEq_7 W l 2 h p₀
  have t₁ := triEq_7 W l 2 h p₁
  have t₂ := triEq_7 W l 2 h p₂
  have t₃ := triEq_7 W l 2 h p₃
  rw [show X - Z + (Y - X) = Y - Z by ring] at t₀
  rw [show X - Z + (Y + Z) = Y + X by ring] at t₁
  rw [show Y - Z + (X + Z) = Y + X by ring] at t₂
  rw [show Y - X + (X + Z) = Y + Z by ring] at t₃
  have fst : ∀ {A B : MSS → ZMod q}, LocU (pairV A B) → RMA.radius (lab W l A) ^ 2 = l ^ 2 * Real.log q := fun h => labEqLog W l (indepIff.1 h).1
  have snd : ∀ {A B : MSS → ZMod q}, LocU (pairV A B) → RMA.radius (lab W l B) ^ 2 = l ^ 2 * Real.log q := fun h => labEqLog W l (indepIff.1 h).2.1
  have suppE : ∀ {A B : MSS → ZMod q}, LocU (pairV A B) → RMA.cPair (lab W l A) (lab W l B) = 0 := fun h => by
    rw [oneInfty4, oneInfty4, mat9, (entropyindep (indepIff.1 h).2.2).2, mul_zero]
  have h₀ := triEqPow 2 (labCoord (W := W) l hq 0) (labCoord l hq 1) (labCoord l hq 2)
    (labCoord_2 l hq (by decide)) (labCoord_2 l hq (by decide)) (labCoord_2 l hq (by decide))
    ((RMA.matE _ _).trans (suppE hValEqEq_4)) ((RMA.matE _ _).trans (suppE hPowEqLeMulOfOneLeLeft_3))
    ((RMA.matE _ _).trans (suppE hFinrankEqEq))
  have count := triBound W.mass (fun i j => lab W l (natDeg X Y Z i j)) fun i j => by rw [finCasesEq_7]
  simp only [natDeg, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, labEq_12 W l ho hPowEqLeMulOfOneLeLeft_3, labEq_12 W l ho hFinrankEqEq, labEq_12 W l ho hValEqEq_4,
    boxMidEqL (lab W l Y) (lab W l X), h₀, powEqMat, powEqMat, powEqMat, suppE hPowEqLeMulOfOneLeLeft_3, suppE hFinrankEqEq,
    RMA.matE, suppE hValEqEq_4, fst hPowEqLeMulOfOneLeLeft_3, fst hFinrankEqEq, snd hPowEqLeMulOfOneLeLeft_3, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    labEqLog W l (addGt2 hValEqEq_4)] at count
  linarith
end APF.Ultralimits.PerfectRingCoprimeTwoLeftTheory
end
end

section -- P.M90324
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ}
/-- 化简后得到 0 < s.tiA (c + 1) 等条件。 -/ private theorem Arithmetic.Reg.addPos2 (k : ℝ) (c : ℕ)
    (hT : k ≤ Arithmetic.Reg.srA.T) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, 0 < s.tiA (c + 1) ∧ k * s.tiA (c + 1) ≤ s.tiA c ∧ s.tiA c ≤ 1 := by
  filter_upwards [Arithmetic.Reg.lamBd4 k 0 c hT, Arithmetic.Reg.antitoneBd] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.tiA] using anti (Nat.zero_le c)⟩
/-- 利用单调性证明对数的比较关系。 -/ private theorem Arithmetic.Reg.primesGtLam {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ)
    (hAddLeAr : b + 2 * c + 1 ≤ Arithmetic.Reg.srA.be) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) → EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => s.lam ^ b * f p.1 ≤ s.tiA c ^ 2 := by
  filter_upwards [Arithmetic.Reg.powBd30 h₀, Arithmetic.Reg.lamBd 1 c (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd 1 (b + 2 * c) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s instProperSpaceMat hc hb hJA hl f h0 sum
  clear hAddLeAr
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
include h₀
/-- 构造满足距离条件的 y'、z'。 -/ private theorem Arithmetic.Reg.distBd84 (c : ℕ)
    [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeAr : 3 * c + 4 ≤ Arithmetic.Reg.srA.be) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.tiA (c + 1) ∧ dist z' z ≤ 2 * s.tiA (c + 1) ∧ A.IsFinGenerated (APF.RMA.box y' z') ∧
      StepH (APF.RMA.box y' z') (R + R' + 4 * s.tiA (c + 1)) ∧ d.D (APF.RMA.box y' z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      EvalGtNcard (s.tiA (c + 1)) fun p : sm12 C₀ s.J =>
        dist (A.reduceFil p.1 (APF.RMA.box y' z')) (APF.RMA.box (A.reduceFil p.1 y') (A.reduceFil p.1 z')) ≤ s.tiA (c + 1) ∧
        dist y' z' ≤ dist (A.reduceFil p.1 y') (A.reduceFil p.1 z') + s.tiA (c + 1) := by
  filter_upwards [Arithmetic.Reg.primesGtLam h₀ (c + 1) (c + 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.addPos2 2 c (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.cLeLam 16 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam (8 * C) (Arithmetic.Reg.mulLeSr C),
    Arithmetic.Reg.lamBd 1 (3 * c + 2) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 3 (Arithmetic.Reg.xLeSr (by norm_num))] with s algMapGt ⟨δ₀, δ₁, δ₂⟩ hl hC hLamEqDivEqMulInv hJA y z R R' B B' hy hz hR hR' hB hB'
  clear hAddLeAr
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
  refine ⟨y', z', ny, nz, fin, range, by linarith, (algMapGt f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.tiA (c + 1) ^ 2 := le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.reduceFil p.1 y') (y := A.reduceFil p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
/-- 用线性估计证明距离的比较关系。 -/ theorem Arithmetic.Reg.bLeDist (c : ℕ)
    [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeAr : 3 * c + 4 ≤ Arithmetic.Reg.srA.be) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B → IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 → EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => dist y z ≤ dist (A.reduceFil p.1 y) (A.reduceFil p.1 z) + s.tiA c := by
  filter_upwards [Arithmetic.Reg.distBd84 hA h₀ c (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.addPos2 9 c (Arithmetic.Reg.xLeSr (by norm_num))] with s pair ⟨δ₀, δ₁, _⟩ y z R B hy hz hR hB
  clear hAddLeAr
  obtain ⟨y', z', ny, nz, -, -, -, algMapGt⟩ := pair y z R R B B hy hz hR hR hB hB
  refine algMapGt.mono (by linarith) fun p hp => ?_
  linarith [hp.2, distBd3 p.1 y' y, distBd3 p.1 z' z, dist_triangle4_left y' z' y z,
    dist_triangle4_right (A.reduceFil p.1 y') (A.reduceFil p.1 z') (A.reduceFil p.1 y) (A.reduceFil p.1 z)]
end
end
end

section -- P.M01416
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.ShareSmul
variable [Arithmetic.Reg.srA]
open RMA ENNIsDns
section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
variable (h : PairComm s m q q')
include h
end Box
/-- 逐步推得 7 ≤ (p.1 : ℕ)。 -/
theorem Arithmetic.Reg.arithmeticSubIff_9 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ p : sm12 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [Arithmetic.Reg.cBd 7 (Arithmetic.Reg.xLeSr (by norm_num))] with s hJA p
  exact_mod_cast (hJA.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
/-- 清除分母后证明关于乘方的断言。 -/ theorem Arithmetic.Reg.arithmeticSubIff_10 (n C₀ : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ p : sm12 C₀ s.J,
    SrLam ((p.1 : ℕ) ^ n) s.lam (Arithmetic.Reg.srMem s) (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ (Arithmetic.Reg.sumEv s) := by
  filter_upwards [Arithmetic.Reg.logLeAr, Arithmetic.Reg.lamBd2, Arithmetic.Reg.nLeLam 1 (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.evalEqDep (n * (C₀ + 1)) (Arithmetic.Reg.addLeSr2 n C₀),
    Arithmetic.Reg.evalE9 1 2 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cLeLam 80 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num))] with
    s hLog9 ⟨ht, htlAux, hLamEqDivEqMulInv⟩ binBd hn hl h80 hJA p
  have hJ0Aux : 0 < s.J := by linarith
  have hAlgNeZero : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have hMatEval : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (Arithmetic.Reg.sumEv s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ ≤ (C₀ + 1) * (Arithmetic.Reg.sumEv s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left hLog9 (by positivity)
  have existsNeZeroInjective : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ (Arithmetic.Reg.sumEv s) ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * (Arithmetic.Reg.sumEv s)) := by gcongr
      _ ≤ (Arithmetic.Reg.sumEv s) ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨hAlgNeZero.le, by unfold Arithmetic.Reg.srMem; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, existsNeZeroInjective⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith))
      (inv_le_one_of_one_le₀ (by linarith))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := binBd _ _ (by positivity) share (existsNeZeroInjective.trans (by linarith))
    rw [Sc.tiA, pow_one, pow_one, ← le_div_iff₀' hAlgNeZero] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
end
end
end

section -- P.M13891
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA ENNIsDns ShareSmul
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {Γ Δ : Type} {n : ℕ}
section
variable [W.IsDense]
variable {s : Sc} {T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)} {κ ℓ : ℝ} (ok : SrLam (p ^ n) s.lam (Arithmetic.Reg.srMem s) (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : PairComm s (p ^ n) q q')
include ok hj
omit hp in
/-- 以 s.lam * κ 为上界。 -/
theorem Arithmetic.Reg.distLeLam_3 {E E' : MSS → ZMod (p ^ n)} {V : MSS → ℤ} (h : FilterPrimesPrimes s E V) (h' : FilterPrimesPrimes s E' V) :
    dist (s.lamE • T.G j E) (s.lamE • T.G j E') ≤ s.lam * κ := by
  simpa only [Sc.lamE, ok.lamEq_12] using ok.binBd.distLeMul2 (ShareSmul.eqvSmul (T.eqvReflMat j hj.le).eqv s.lamE)
    ((T.diffHj j hj.le).smul s.lamE) h.1 h'.1 (powBoundAux_59 h h')
include hp sz
section OneMod
variable {E : MSS → ZMod (p ^ n)} (hE : LocU E) (hi : Indep B.X (pairV E B.Y)) {spanUniv_3 : W.M.F}
  (hysAux : spanUniv_3 = isDnsSm (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) fun v => (APF.RMA.box (s.lamE • entF W (smZMod4 B (toNNRealSubm v))) (s.lamE • T.G j E)))
include hE hi hysAux
set_option maxHeartbeats 600000 in
/-- 逐步推得模整数环的等式。 -/
theorem Arithmetic.Reg.lamGtZMod (hSubmodDistinct : eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : radius (polyIff spanUniv_3) ≤ π) :
    IndepDist (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (smZMod4 B 6)
      (fun x => (x.val : ZMod (p ^ n))) (stabProj (smZMod4 B 6) spanUniv_3) := by
  have hZInclusion_2 := smZMod62 B (smInj B.X (pairV E B.Y)) (zA2 (smInj2 _ _) (smInj2 _ _))
  have hUXY : DetBy E (pairV B.X (pairV E B.Y)) := by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
  have hSubmodEq_28 : DetBy (sm2 (p ^ n) (lieLeNorm B.X)) (pairV B.X (pairV E B.Y)) := by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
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
    (fun v => ShareSmul.smMat7 ((smMat3 (hi.1.locA _)).mono (hZInclusion_2 _)) _) (fun v L hL iL => ?_) hysAux hπ (hZInclusion_2 6) hSmallEq_7
  have hf := ShareSmul.eqvSmul (T.eqvInd j hj).eqv s.lamE
  have le := (T.valuationLeOne_2 j hj).smul s.lamE
  have tiA := add10 hf le hL (indep2 iL (hZInclusion_2 (toNNRealSubm v))) fun x => (x.val : ZMod (p ^ n))
  have dimA := ok.binBd.distLeMul2 hf le (shift hL iL (shiftMod2 hSubmodEq_28 hUXY (toNNRealSubm v))).1
    (shift (f := fun ω => ((smZMod4 B (toNNRealSubm v) ω).val : ZMod (p ^ n))) hL iL fun _ _ e => by simp only [hZInclusion_2 _ _ _ e]).1
    ((mesSmLe fun ω h e => h (congrArg (L ω + ·) e)).trans (small _ (revertNeZeroLe v)))
  rw [show (s.lamE : ℝ) = s.lam from ok.lamEq_12] at dimA
  simp only [Sc.lamE] at tiA ⊢
  rw [← tiA]
  exact (ShareSmul.distBd17 _ _ _).trans dimA
/-- 改写后证明DistSm的等式。 -/
theorem Arithmetic.Reg.submodZModGtArith : DistSm 0 (locA3 (smZMod4 B 6) (stabProj (smZMod4 B 6) spanUniv_3)) fun X => hiN (Arithmetic.Reg.srMem s) s.lam • entF W X := by
  have hZInclusion_2 := smZMod62 B (smInj B.X (pairV E B.Y)) (zA2 (smInj2 _ _) (smInj2 _ _))
  have eqv51 : ∀ v, LocU (smZMod4 B v) := fun v => (indepIff.1 (sz.smZMod18 B v)).1
  have submoduleZMod_2 : ∀ v, StabFix (pairV B.X (pairV E B.Y)) (s.lamE • entF W (smZMod4 B v)) := fun v =>
    ShareSmul.smMat7 ((smMat3 (eqv51 v).1).mono (hZInclusion_2 v)) _
  have sg16 : StabFix (pairV B.X (pairV E B.Y)) (s.lamE • T.G j E) :=
    ShareSmul.smMat7 (((T.eqvReflMat j hj.le).eqv.evalEqU hE).mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))) _
  obtain ⟨X₀, h₀, i₀⟩ := isRatLeSqrt (ZMod q) (hi.1.evalEqZero hi.2.1)
  obtain ⟨g, mvPolynomialInl, univEqMemSpan⟩ := add34 (f := X₀) (indepIff.1 (B.valE2 sz.two sz.vId2)).1 (i₀.elimA hi).2
    (smInj _ _)
  have g₀ : moveVar g X₀ = X₀ := vIdL univEqMemSpan (smInj _ _)
  have inlA2 : moveVar g E = E := vIdL univEqMemSpan (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  have inrLeVal := submodZModEq_6 B mvPolynomialInl (vIdL univEqMemSpan (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])))
  have hSmEqIndep : ∀ v, LocU (pairV (smZMod4 B v) X₀) := fun v => finLI (eqv51 v) h₀ (indep2 i₀ (hZInclusion_2 v)).symm
  have keep := submodMatrixMulEqEq hp ok.lamEq_15 h₀ i₀ (hZInclusion_2 6) (fun v => ShareSmul.smMatGt (submoduleZMod_2 (toNNRealSubm v)) sg16) g₀ (inrLeVal 6) fun v => by
    rw [(dist3 i₀ ((matH h₀.1).smul _) (ShareSmul.smMat7 (smMat3 h₀.1) _) (submoduleZMod_2 _) sg16).2, isoWithEq, Sc.lamE, ← boxE,
      smul_comm g, smul_comm g, isoWithEq, locE g h₀.1, locE g (eqv51 _).1, (T.eqvReflMat j hj.le).eqv g _ hE, g₀, inlA2, inrLeVal,
      boxMidEqL (entF W X₀), sm68 _ _ (hSmEqIndep _), boxMidEqL (entF W X₀)]
  obtain ⟨eqv, base⟩ := eqvEqY (eqv51 6) (ShareSmul.smMat11 (smZMod4 B 6) spanUniv_3)
  refine sumA3 eqv (ShareSmul.eqvSmul eqvSm _) (hSmEqIndep 6) ?_
  rw [← inrLeVal, loc6 (ShareSmul.smMat11 _ spanUniv_3), base, hysAux, keep, dist_self]
/-- 逐步推得关于平方根的断言。 -/
theorem Arithmetic.Reg.submodLam_2 (hSubmodDistinct : eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : radius (polyIff spanUniv_3) ≤ π) :
    sm7 T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (locA3 (smZMod4 B 6) (stabProj (smZMod4 B 6) spanUniv_3)) := by
  have eqv51 := (indepIff.1 (sz.smZMod18 B 6)).1
  refine ⟨(eqvEqY eqv51 (ShareSmul.smMat11 _ spanUniv_3)).1, fun X' hX' L hL iL => ?_,
    fun X X' hX => (Arithmetic.Reg.submodZModGtArith ok hp hj B sz hE hi hysAux X X' hX).trans ?_⟩
  · obtain ⟨g, rfl⟩ := ShareSmul.algNumsEqConj eqv51 hX'
    rw [loc6 (ShareSmul.smMat11 _ spanUniv_3)]
    exact (hEHi_2 (T.hLt2 j hj).eqv (Arithmetic.Reg.lamGtZMod ok hp hj B sz hE hi hysAux hSubmodDistinct hπ) g L hL iL).trans_eq (by ring)
  · have := ok.valueNonneg_39
    have := ok.valueNonneg_49
    positivity
end OneMod
/-- 选取 z 使 StabFix (pairV B.X B.Y) z。 -/ theorem Arithmetic.Reg.distLeLam : ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
    (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist z (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E)) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, radius (polyIff (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B z)) ≤ π →
      sm7 T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (locA3 B.smZMod5 (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B z))) := by
  have uXY := B.valE2 sz.two sz.vId2
  obtain ⟨eqv51, setoid20, hIndepIffUXY⟩ := indepIff.1 uXY
  obtain ⟨E₀, h₀, p₀⟩ := sz.subMemQ B.Y setoid20
  obtain ⟨E, hE, hi, pE⟩ := exSmZMod (V := sm2 _ (lieLeNorm B.Y)) hIndepIffUXY.symm (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) h₀
  have hat : FilterPrimesPrimes s E (lieLeNorm B.Y) := ⟨hE, (pE.trans p₀).trans (by linarith [sz.share, sz.powNonneg])⟩
  set z := stabProj (pairV B.X B.Y) (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E))
  have sr8 : StabFix (pairV B.X B.Y) z := ShareSmul.smMat11 _ _
  have opTgt : ∀ E', FilterPrimesPrimes s E' (lieLeNorm B.Y) → dist z (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E')) ≤ 2 * (s.lam * κ) :=
    fun E' hEImpl => by
      have h₁ := distBd30 (pairV B.X B.Y) (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E)) (δ := s.lam * κ) fun g hg => by
        rw [isoWithEq, ShareSmul.smMat7 (smMat3 eqv51.1) _ g (vIdL hg (smInj _ _)), smul_comm g, (T.eqvReflMat j hj.le).eqv g _ hE]
        exact (ShareSmul.distBd18 _ _ _).trans (Arithmetic.Reg.distLeLam_3 ok hj (locA7 hat uXY.1 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) hg) hat)
      have h₂ := (ShareSmul.distBd18 (s.lamE • entF W B.X) _ _).trans (Arithmetic.Reg.distLeLam_3 (T := T) ok hj hat hEImpl)
      linarith [dist_triangle_left z (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E')) (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E))]
  refine ⟨z, sr8, opTgt, fun π hπ => ?_⟩
  set spanUniv_3 := isDnsSm (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) fun v => (APF.RMA.box (s.lamE • entF W (smZMod4 B (toNNRealSubm v))) (s.lamE • T.G j E)) with hysAux
  have hSubmodZModEq_3 := (indepIff.1 (sz.smZMod18 B 6)).1
  have close : dist spanUniv_3 (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B z) ≤ 6 * (s.lam * κ) := by
    refine (distBd42 hp (uXY.1.evalEqZero hE.1) uXY.1 (fun v => ShareSmul.smMatGt (ShareSmul.smMat7 ((smMat3 (eqv51.1.locA _)).mono
      (zA2 (smZMod62 B (smInj _ _) (smInj2 _ _) _) (smInj _ _))) _)
      (ShareSmul.smMat7 (((T.eqvReflMat j hj.le).eqv.evalEqU hE).mono (smInj2 _ _)) _)) (fun v => smulMono B sr8 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => ?_).trans_eq (by simp; ring))
    have := opTgt _ (sz.locBox B hat (toNNRealSubm v))
    rwa [← dist_smul (B.g (toNNRealSubm v)), isoWithEq, smul_comm (B.g _), smul_comm (B.g _), locE _ eqv51.1,
      (T.eqvReflMat j hj.le).eqv _ _ (hE.locA _), zId7, dist_comm] at this
  have main := Arithmetic.Reg.submodLam_2 ok hp hj B sz hE hi.symm hysAux (pE.trans p₀) ((ShareSmul.distBd16 _ _).trans (add_le_add hπ close))
  obtain ⟨eqv, base⟩ := eqvEqY hSubmodZModEq_3 (ShareSmul.smMat11 (smZMod4 B 6) (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B z))
  refine (main.opTgt eqv hSubmodZModEq_3 (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [base, (eqvEqY hSubmodZModEq_3 (ShareSmul.smMat11 _ spanUniv_3)).2]
  exact (ShareSmul.distBd12 _ _ _).trans close
end
end
end
end

section -- P.M56008
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.ShareSmul
variable [Arithmetic.Reg.srA]
open RMA ENNIsDns
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {Γ Δ : Type} {n : ℕ}
section OneMod
variable {lam η τ κ ℓ δ π : ℝ} {T : TowerConstsAux W n lam η} (ok : SrLam (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (MSS → ZMod (p ^ n)) → W.M.F} (mid : SubmodSubmodCondCond T j δ yh) {E₁ E₂ : MSS → ZMod (p ^ n)} (hE : LocU (pairV E₁ E₂))
  {spanUniv_3 : W.M.F} (hysAux : spanUniv_3 = isDnsSm (toNNRealSubm3 η lam) fun v => (APF.RMA.box (yh (isHomMap E₁ E₂ (toNNRealSubm v))) (lam.toNNReal • T.G j E₂)))
  (hπ : radius (polyIff spanUniv_3) ≤ π)
include mid hE
include ok hp hj hysAux hπ
end OneMod
variable {s : Sc} {T : TowerConstsAux W n s.lam (Arithmetic.Reg.srMem s)} {κ ℓ δ : ℝ} (ok : SrLam (p ^ n) s.lam (Arithmetic.Reg.srMem s) (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : PairComm s (p ^ n) q q')
  {yh : (MSS → ZMod (p ^ n)) → W.M.F} (mid : SubmodSubmodCondCond T j δ yh)
include ok hj mid
omit hp in
/-- 以 2 * δ + 2 * (s.lam * κ) 为上界。 -/
theorem Arithmetic.Reg.distLeLam_8 {E₁ E₂ E₁' E₂' : MSS → ZMod (p ^ n)} {V₁ V₂ : MSS → ℤ} (h₁ : FilterPrimesPrimes s E₁ V₁) (h₂ : FilterPrimesPrimes s E₂ V₂)
    (h₁' : FilterPrimesPrimes s E₁' V₁) (h₂' : FilterPrimesPrimes s E₂' V₂) :
    dist (APF.RMA.box (yh E₁) (s.lamE • T.G j E₂)) (APF.RMA.box (yh E₁') (s.lamE • T.G j E₂')) ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.binBd.opTgt mid.eqv mid.up h₁.1 h₁'.1 (powBoundAux_59 h₁ h₁')
  rw [ok.lamEq_12] at this
  linarith [distBd (yh E₁) (s.lamE • T.G j E₂) (yh E₁') (s.lamE • T.G j E₂'), Arithmetic.Reg.distLeLam_3 (T := T) ok hj h₂ h₂']
include sz in
omit hp in
/-- 选取 z 使 StabFix (pairV B.X B.Y) z。 -/
theorem Arithmetic.Reg.distLeLam5 {E₁ E₂ : MSS → ZMod (p ^ n)} (h₁ : FilterPrimesPrimes s E₁ (lieLeNorm B.X)) (h₂ : FilterPrimesPrimes s E₂ (lieLeNorm B.Y)) :
    ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧ ∀ E₁' E₂', FilterPrimesPrimes s E₁' (lieLeNorm B.X) → FilterPrimesPrimes s E₂' (lieLeNorm B.Y) →
      dist z (APF.RMA.box (yh E₁') (s.lamE • T.G j E₂')) ≤ 4 * δ + 4 * (s.lam * κ) := by
  have hValEqEq_6 := (B.valE2 sz.two sz.vId2).1
  refine ⟨stabProj (pairV B.X B.Y) (APF.RMA.box (yh E₁) (s.lamE • T.G j E₂)), ShareSmul.smMat11 _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have opTgt := distBd30 (pairV B.X B.Y) (APF.RMA.box (yh E₁) (s.lamE • T.G j E₂)) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [isoWithEq, mid.eqv g _ h₁.1, smul_comm g, (T.eqvReflMat j hj.le).eqv g _ h₂.1]
    exact Arithmetic.Reg.distLeLam_8 ok hj mid (locA7 h₁ hValEqEq_6 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) hg) (locA7 h₂ hValEqEq_6 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add opTgt (Arithmetic.Reg.distLeLam_8 ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))
include hp sz
/-- 选取 z 使 StabFix (pairV B.X B.Y) z。 -/ theorem Arithmetic.Reg.lamLeSubmodZMod : ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
    (∀ E₁ E₂, FilterPrimesPrimes s E₁ (lieLeNorm B.X) → FilterPrimesPrimes s E₂ (lieLeNorm B.Y) →
      dist z (APF.RMA.box (yh E₁) (s.lamE • T.G j E₂)) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → radius (polyIff (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B z)) ≤ π →
      radius (polyIff (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, FilterPrimesPrimes s E (lieLeNorm B.smZMod5) →
        dist (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.valE2 sz.two sz.vId2
  obtain ⟨hSubmodZModEq_3, setoid20, powDvd⟩ := indepIff.1 (sz.smZMod18 B 6)
  have sh := sz.share
  have dimSep := sz.powNonneg
  obtain ⟨hMid_10, hMid_6, hMid_11⟩ := sz.mulEqCard _ hSubmodZModEq_3
  obtain ⟨EsImpl, us, is, psA⟩ := exSmZMod (V := sm2 _ (lieLeNorm (smZMod4 B 6))) powDvd (fun _ _ e => by rw [sm2, sm2, lieLeNorm, lieLeNorm, e]) hMid_6
  obtain ⟨E₀, u₀, p₀⟩ := sz.subMemQ _ setoid20
  obtain ⟨E₂, lamSm, i₂, p₂⟩ := exSmZMod (V := sm2 _ (lieLeNorm B.Y)) is.symm (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) u₀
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
  obtain ⟨z, sr8, opTgt⟩ := Arithmetic.Reg.distLeLam5 ok hj B sz mid ⟨(indepIff.1 hE).1, by linarith⟩ hLamSm
  refine ⟨z, sr8, opTgt, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := ctbleAlgNums (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) B z
  have prA : StabFix (pairV B.X B.Y) u := smLoc hp uXY.1 (fun v => smulMono B sr8 _) _
  set spanUniv_3 := isDnsSm (toNNRealSubm3 (Arithmetic.Reg.srMem s) s.lam) fun v => (APF.RMA.box (yh (isHomMap E₁ E₂ (toNNRealSubm v))) (s.lamE • T.G j E₂)) with hysAux
  have xEqZero : ∀ v : Fin 3, StabFix (pairV E₁ E₂) (APF.RMA.box (yh (isHomMap E₁ E₂ (toNNRealSubm v))) (s.lamE • T.G j E₂)) := fun v =>
    ShareSmul.smMatGt (submodMatrix_92 mid hE _) (ShareSmul.smMat7 (((T.eqvReflMat j hj.le).eqv.evalEqU lamSm).mono (smInj2 _ _)) _)
  have close : dist spanUniv_3 u ≤ 3 * e := by
    refine (distBd42 hp hE.1 uXY.1 xEqZero (fun v => smulMono B sr8 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun v _ => ?_).trans_eq (by simp))
    have := (opTgt _ _ (sz.smZLoc B (hSubmodZModEq_16 v)) (sz.locBox B hLamSm (toNNRealSubm v))).trans he
    rwa [← dist_smul (B.g (toNNRealSubm v)), isoWithEq, smul_comm (B.g _), mid.eqv _ _ ((hSubmodZModEq_16 v).1.locA _),
      (T.eqvReflMat j hj.le).eqv _ _ (lamSm.locA _), zId7, zId7, dist_comm] at this
  have close' : dist (stabProj EsImpl spanUniv_3) (stabProj (smZMod4 B 6) u) ≤ 3 * e := by
    rw [← eqvEq hIndep5 (smInj _ _) ((smLoc hp hE.1 xEqZero _).mono
        (zAux (shiftMod2 (smInj2 _ _) (smInj _ _) _) (smInj _ _))), ← eqvEq is.symm (smInj2 _ _) (prA.mono (smZMod47 B 6))]
    exact (ShareSmul.distBd12 _ _ _).trans close
  have hSurjectiveEqIdeal := (ShareSmul.distBd16 _ _).trans (add_le_add hπ close)
  have low := lamSpanUniv_2 ok hp hj mid hE hysAux hSurjectiveEqIdeal (by positivity)
  have high := lamLoc ok hp hj mid hE hysAux hSurjectiveEqIdeal
  rw [powEqDet] at low high
  have dimA : 0 ≤ 2 * s.lam * κ := by have := ok.valueNonneg_39; have := ok.valueNonneg_49; positivity
  have main := distLeAdd_16 (T.hLt2 j hj) (T.diagonalLePow j hj) us (ShareSmul.smMat11 EsImpl spanUniv_3) low
    (fun E E' h => (high E E' h).trans (le_add_of_nonneg_right dimA))
    ((add_le_add_left ((ShareSmul.distBd16 _ _).trans (add_le_add hπ' close')) _).trans hγ) ((T.hLamBd j hj _ us).trans hQ)
  have last := (ok.binBd.distLeMul2 (T.hLt2 j hj).eqv (T.diagonalLePow j hj) us hat.1
    (powBoundAux_59 ⟨us, psA.trans (by linarith)⟩ hat)).trans (mul_le_mul_of_nonneg_right ok.lamBd5 ok.valueNonneg_49)
  exact (dist_triangle4 _ _ _ _).trans (add_le_add_three (dist_comm (stabProj EsImpl spanUniv_3) _ ▸ close') main last)
end
end
end

section -- P.M64430
open Filter
open scoped NNReal
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MatIsSymmCases
variable [Arithmetic.Reg.srA]
/-- 给出 (hiN (Arithmetic.Reg.srMem s) s.lam : ℝ) 的上界。 -/
theorem Arithmetic.Reg.arithmeticLeLam {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ (Arithmetic.Reg.sumEv s)) : (hiN (Arithmetic.Reg.srMem s) s.lam : ℝ) ≤ 2 * s.lam := by
  have η₁ : (Arithmetic.Reg.srMem s) ≤ 1 := pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
  rw [hiN, Real.coe_toNNReal', max_le_iff, hiEnd]
  exact ⟨by nlinarith, by positivity⟩
/-- 利用单调性证明 (r : ℝ) ≤ s.lam ^ 20 等条件。 -/ theorem Arithmetic.Reg.mulLeLam_4 {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.Reg.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ r : ℕ, (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.boxSubmodZMod C₀ + 1) * (2 * r)) ≤ s.lam ∧ 80 * (r : ℝ) ^ 3 ≤ s.boxSubmodZMod C₀ + 1 ∧
      ∀ p : sm12 C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧ 4 * (p.1 : ℕ) ≤ s.boxSubmodZMod C₀ + 1 := by
  filter_upwards [Arithmetic.Reg.logLeAr, Arithmetic.Reg.cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd 80 60 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd 16 52 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd 8 20 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 8 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.evalE9 (3 * C₀ + 1) 1 (Arithmetic.Reg.addLeSubring_9 (C₀ : ℝ)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))]
    with s hLog9 hl h₁ h₂ h₃ hJA diffExp r hr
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
    exact (mul_le_mul_of_nonneg_left hLog9 (by positivity)).trans (by simpa using diffExp)
  · calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := by gcongr
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ s.boxSubmodZMod C₀ + 1 := h₁.trans ((self _ (by omega)).trans low)
  · have : 4 * ((p.1 : ℕ) : ℝ) ≤ s.boxSubmodZMod C₀ + 1 :=
      calc 4 * ((p.1 : ℕ) : ℝ) ≤ 8 * s.J ^ C₀ := by linarith [p.2.2]
        _ ≤ s.J ^ (2 * C₀) * s.J ^ C₀ := by gcongr; exact hJA.trans (self _ (by omega))
        _ = s.J ^ (3 * C₀) := by ring
        _ ≤ s.boxSubmodZMod C₀ + 1 := low
    exact_mod_cast this
end
end
end
