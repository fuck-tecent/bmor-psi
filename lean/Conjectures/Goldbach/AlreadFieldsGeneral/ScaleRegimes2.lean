import Conjectures.Goldbach.AlreadFieldsGeneral.GeneralPosition
import Conjectures.Goldbach.AlreadFieldsGeneral.TowerStepDistances
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences2

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M60053 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]
/-- 用反证法证明维数的上界。 -/
theorem finrankLeDep {b : Submodule K (DualCarrier p dep K N)} {F : psIdl K dep} {z : Pt p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ smDep6 p dep K 1 θ, F * Q ∈ mvPolyIffAeval p dep K N b) :
    (Module.finrank K (smDep6 p dep K 1 θ) : ℝ) ≤
        finrankAux (natEqPoly p dep K N (smDep4 dep K z (valLtOne2 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : valLtOne2 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [valLtOne2]
  have := finrankBound_25 (a := natEqPoly p dep K N (smDep4 dep K z (valLtOne2 Finset.univ) θ)) (b := b)
    (M := (smDep6 p dep K 1 θ).map (LinearMap.mulLeft K F))
        (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [depEq_12, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : algIndepEqZero dep K z Q ∈ smDep7 p dep K 1 θ := qMemDep_7 hF h2
      have h4 := depMem16 (fun _ => zero_le_one) z hQ
      have h5 : algIndepEqZero dep K z Q = 0 := by
        by_contra h6Aux
        obtain ⟨a, ha⟩ := support_nonempty.2 h6Aux
        exact lt_asymm (depIffSupp5.1 h3 a ha) (depIffSupp4.1 h4 a ha)
      have h7 := trdeg2 (-z) z Q
      rw [h5, map_zero, neg_add_cancel, depEqHom] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [finrankAux, le_sub_iff_add_le]
  exact_mod_cast this
end
end Arithmetic.ConstTuple
end
end

/- P.M88393 -/
/- 比较不同素数处的剩余几何及点的约化。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 由sm12构造GradedFam。 -/
abbrev GradedFam (A : AGG) (n C₀ : ℕ) (s : Sc) := ∀ p : sm12 C₀ s.J, DenseD (p := p.1) (A.res p.1) n s.lam s.srMem
/-- 要求距离的上界。 -/
def RedFun {s : Sc} (𝒮 : GradedFam A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : sm12 C₀ s.J, (MSS → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : MSS → ℤ) : Prop :=
  EvalGtNcard ς fun p => ∀ E, FilterPrimesPrimes s E V → dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E)) ≤ e
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {sm29 : ResGG p} {lam η : ℝ} (S : DenseD sm29 n lam η)
end Inc
namespace RedFun
variable {s : Sc} {𝒮 : GradedFam A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : sm12 C₀ s.J, (MSS → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : MSS → ℤ}
/-- 由mono推出RedFun。 -/
theorem mono (h : RedFun 𝒮 ς e y x V) {ratMono_2 e' : ℝ} (renaming10 : ς ≤ ratMono_2) (he : e ≤ e') : RedFun 𝒮 ratMono_2 e' y x V :=
  EvalGtNcard.mono h renaming10 fun _ H E hE => (H E hE).trans he
/-- 逐点验证RedFun。 -/
theorem g (h : RedFun 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : MixRen) :
    RedFun 𝒮 ς e (g • y) x (moveVar g V) := EvalGtNcard.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : MSS → Γ), moveVar g⁻¹ (moveVar g Z) = Z ∧ moveVar g (moveVar g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.locA (hV.locA g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, DenseD.appTopEq, res7, dist_smul]
  exact H _ hat
end RedFun
/-- 借助单调性证明对数的上界。 -/
private theorem smBd14 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J,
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
/-- 由多项式不等式推出RedFun。 -/
theorem arSubIff8 (h₀ : 10 ≤ C₀) (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (ς e : ℝ) (y : A.M.F) x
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
    · nlinarith [mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 4), mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 3),
        pow_nonneg j0A 3]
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
/-- 由多项式不等式推出所需的y'存在。 -/
theorem arSubIff3 (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : MSS → ℤ),
    (∀ p E, LocU E → IntgFac (x p E) ∧ radius (x p E) ≤ 1 ∧ (x p E).mom1 = 0) → MatPosBits s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → RedFun 𝒮 ς e y x V →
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
/-- 由线性关系推出所需的C'存在。 -/
theorem bLeIsRat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) {Γ : Type} (Z : MSS → Γ) (v : A.M.F)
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
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add opTgt hI).trans (by linarith)),
    hMeanRat.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.distBd59 (Lift.sg23 Z I) (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p))
  have h₃ := hIP p
  rw [← DenseD.dist8, DenseD.proj8] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
/-- 由线性关系推出EvalGtNcard的上界。 -/
theorem isRelBind (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (v : A.M.F) (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F),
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
/-- 由多项式不等式推出所需的C'存在。 -/
theorem submMatrixLeLam (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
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
  filter_upwards [pre, proj, isRelBind (n := n) hA h₀ (c + 3), Lift.smBd4 h₀, cLeLam 18, evalE9 1 2, evalEqDep 1,
    lamBd 3 m, cBd 2, lamBd4 5 0 c, antitoneBd]
    with s pre proj isRelBind idealLeOne hl tendstoGtCoeff ht hm hJA small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D valueNonpos hq hq' partEnt hz hR hD fix
  have h1 : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBd28 : s.tiA (c + 3) ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le (c + 3))
  have realAux_90 : 5 * s.tiA (c + 3) ≤ s.tiA c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨rkEqSm (by omega), rkEqSm (by omega), by positivity⟩
  have low : 18 ≤ s.lam * s.t ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * s.t ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), rkEqSm (show c + 1 ≤ c + 2 by omega), rkEqSm (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left tendstoGtCoeff (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.logE7 B hq hq'] at partEnt ⊢
  obtain ⟨v, hPreArith_2, hPreArith_3, hPreArith⟩ := pre (fun i => B.g (toNNRealSubm i) • z) R D B.I (toNNRealSubm3 s.srMem s.lam) (fun _ => hz.g hA _)
    (hR.trans (rkEqSm (by omega))) hD partEnt (Lift.lamBound_21 (by linarith))
  obtain ⟨u, hProjSz, hSymbol_5, hProjSubmSize_2⟩ := proj 𝒮 (smSz B.I) v _ _ (fun p =>
    (APF.RMA.box (hZImpl p.1 (fun i => (toNNRealSubm i : ℤ)) (fun i => B.g (toNNRealSubm i) • valueNonpos p) 6) (toNNRealSubm3 s.srMem s.lam • negFil (𝒮 p).W B.I))) (smSz4 _).1 hPreArith_2 (by linarith)
    (by linarith)
  have hLoc3 : Loc B.smZMod5 := Loc.locA ⟨_, dependsCoord q B.natural3⟩ _
  obtain ⟨w, sm67, hBoxRat_2, hBoxRat⟩ := proj 𝒮 B.smZMod5 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)) hLoc3 hProjSz
    (by linarith) (by linarith)
  have hArithEq_3 := isRelBind 𝒮 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)) hProjSz (by linarith) (by linarith)
  have hSubmZModEq_4 := isRelBind 𝒮 w _ _ (fun p => stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p))) sm67 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (sm67.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((hPreArith.depGt hProjSubmSize_2).depGt hBoxRat).depGt hArithEq_3).depGt hSubmZModEq_4).mono (by linarith) ?_⟩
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
    rw [← Lift.labelMonoGt B hq hq' (idealLeOne p) _ (fix p), DenseD.coneMatEq, DenseD.isoEqEq, DenseD.smId10,
      DenseD.appIncGt _ (injGtCl (idealLeOne p))] at h₂
    have lab : ∀ g : MixRen, dist (A.reduceFil p.1 (g • z)) ((𝒮 p).evalEqZero2 (g • valueNonpos p)) = dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) :=
      fun g => by rw [res7, DenseD.appTopEq, dist_smul]
    simp only [lab, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [res7, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end APF.ResGeo
end
end

/- P.M78171 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
/-- 化简后证明radius的上界。 -/
theorem spanLeCard {X : Type*} [MetricSpace X] [RMA X] [CAT0 X] (x y : X) : radius ((APF.RMA.box (x) (y))) ≤ radius x + radius y := by
  simpa only [boxEqTop, radius] using distBd x y 0 0
/-- 由多项式不等式推出AMAlg。 -/
theorem arSubIff2 : ∀ᶠ s : Sc in subIff2, AMAlg s.srMem s.lam := by
  filter_upwards [evalEqDep 3, cLeLam 0] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine subA (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith
/-- 由多项式不等式推出商的上界。 -/
theorem arithSubIff_5 : ∀ᶠ s : Sc in subIff2, s.t⁻¹ / 2 ≤ √(winMass s.srMem) ∧ √(winMass s.srMem) ≤ s.t⁻¹ := by
  filter_upwards [arSubIff2, evalEqDep 1] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.srMem = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.expBd2⟩⟩
  have := h.hLe_7
  rw [e] at this ⊢
  nlinarith
/-- 由线性关系推出乘积非负。 -/
theorem lamNonneg : ∀ᶠ s : Sc in subIff2, 0 ≤ (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem ∧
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
/-- 借助单调性证明radius的上界。 -/
theorem lamBound_19 (hj : j ≤ n) (hw : 0 ≤ winMass η) {E} (hE : LocU E) : radius (T.G j E) ≤ √(n * winMass η) :=
  Real.le_sqrt_of_sq_le ((T.hPowEqMul j hj E hE).1.trans_le (by gcongr))
end ValMvPH
end APF.ResGeo.TranscendentalEval
end
end

/- P.M21861 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulLePow_44 {a b Z S β m : ℝ} (hS : 0 ≤ S) (hSLeZ : S ≤ Z) (ha : |a - Z| ≤ β) (hb : |b - S| ≤ β)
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
/-- 改写后证明距离的上界。 -/
theorem distBd21 (hk : k ≤ p) (D : BinFm.Data sm29.M k) (hg : ∀ v, D.g v = matZ _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.saMvP (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.rHBd (Q, (1 : ℤ))) (S.evalEqZero2 (hZImpl p (exMvIdeal k) x Q)) ≤ ∑ v, dist (D.z v) (S.evalEqZero2 (x v)) := by
  have hc := injGtOnePt (AlgebraicClosure (ZMod p)) p hk
  have e : D.rHBd (Q, (1 : ℤ)) = hZImpl p (exMvIdeal k) D.z Q := by
    rw [rangeBdOnePtEq p hc sm29.mass D (fun v => (hg v).trans (onePt8 _ v)), ← D.stepVarEq hQ, Int.cast_one]
  rw [e, DenseD.evalEqZero2, ← appA p hc]
  exact distBd19 p hc _ _ Q
/-- 由多项式不等式推出radius的上界。 -/
theorem toNNRealLePow_3 {W : ResGG p} (T : TowerConstsAux W n lam η) (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ winMass η)
    (hl : 0 ≤ lo η lam) {E E'} (hE : LocU E) (hEImpl : LocU E') :
    radius (lab T j α E E') ≤ 2 * lo η lam * √(n * winMass η) := by
  rw [lab, val3, toNNRealSubm2, Real.coe_toNNReal _ hl]
  have := (spanLeCard _ _).trans (add_le_add (mulBd12 T hj hα hw hE) (lamBound_19 T hj.le hw hEImpl))
  nlinarith
/-- 清分母后证明幂的上界。 -/
theorem hLeAdd {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν) (hω : 0 ≤ ω)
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
/-- 由线性关系推出该结论。 -/
theorem labLam {W : ResGG p} (T : TowerConstsAux W n lam η) :
    let x := fun v : Fin k => lab T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂
    (∀ v, (k * radius (x v)) ^ 2 - radius (hZImpl p (exMvIdeal k) x Q) ^ 2 ≤ 2 * k * lo η lam * (hiEnd η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * toNNRealSubm2 η lam)⁻¹ • hZImpl p (exMvIdeal k) x Q)
      ((APF.RMA.box (T.ValMvPH j (α - 1 / k) (isHomMap E₁ E₂ Q)) (T.ValMvPH j (1 / k) E₂))) ≤ η * √(2 * winMass η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  refine T.toNNRealDist j hj k (exMvIdeal k) Q α E₁ E₂ (by omega) (injGtOnePt _ p hkp) (le_trans ?_ hα) hα' hE
  rw [div_le_iff₀ (by linarith)]
  linarith [hw.expBd4, hw.small]
include hl
/-- 由线性关系推出距离的上界。 -/
theorem distLeAdd_9 {h : sm29.M.F} {e : ℝ}
    (hh : dist h (S.evalEqZero2 (hZImpl p (exMvIdeal k) (fun v => lab S.T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂) Q)) ≤ k * lo η lam * e) :
    dist (((k : ℝ≥0) * toNNRealSubm2 η lam)⁻¹ • h) (S.evalEqZero2 ((APF.RMA.box (S.T.ValMvPH j (α - 1 / k) (isHomMap E₁ E₂ Q)) (S.T.ValMvPH j (1 / k) E₂)))) ≤
      e + 2 * η * √(winMass η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 < lo η lam := by linarith [hw.mulBd2]
  have h₁ := (labLam hw hj hk hkp hα hα' hE Q S.T).2
  rw [← S.dist8, S.isoEqEq] at h₁
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (h₁.trans ?_))
  · rw [RMA.distE, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, toNNRealSubm2, Real.coe_toNNReal _ hlo.le,
      inv_mul_le_iff₀ (by positivity)]
    exact hh
  · have : √(2 * winMass η) ≤ 2 * √(winMass η) := by
      rw [Real.sqrt_mul two_pos.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have := hw.pos
    calc η * √(2 * winMass η) / k ≤ η * (2 * √(winMass η)) / k := by gcongr
      _ = _ := by ring
/-- 由线性关系推出和式的上界。 -/
theorem sumLeLam {W : ResGG p} (T : TowerConstsAux W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / √t)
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

/- P.M74735 -/
/- 整理沿滤子最终成立的尺度不等式。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 借助单调性证明所需的C'存在。 -/
theorem logBd40 (hA : NumMap d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ {k : ℕ} (E : AGG.SuppDeg A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.exIsFac v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.rHBd (atTopElim (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (radius (E.rHBd (atTopElim (Q, 1))).negShift * (∑ v, radius (E.z v).negShift - radius (E.rHBd (atTopElim (Q, 1))).negShift)) +
      s.lam ^ C' := by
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
/-- 清分母后证明EvalGtNcard。 -/
theorem logLeSubm2 (C₁ : ℝ) : ∀ᶠ s : Sc in subIff2, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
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
/-- 由多项式不等式推出所需的C'存在。 -/
theorem dLeLam : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
    IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.IsFinGenerated z ∧ BinFm.IntStep z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.mom1| ≤ 2 ∧ d.D z ≤ lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => ∀ a b, dist (A.reduceFil p.1 z) (toNNRealSubm2 s.srMem s.lam • ((APF.RMA.box (a) (b)))) ≤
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
    have h₅ := dist_triangle (A.reduceFil p.1 z) (toNNRealSubm2 s.srMem s.lam • A.reduceFil p.1 w) (toNNRealSubm2 s.srMem s.lam • ((APF.RMA.box (a) (b))))
    rw [RMA.distE, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]
/-- 由线性关系推出距离的上界。 -/
theorem sumLeDist (C₁ : ℝ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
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

/- P.M25581 -/
/- 整理沿滤子最终成立的尺度不等式。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG} (d : ArakDeg A) (n C₀ : ℕ)
/-- 要求所需的y存在。 -/
def SubIffFamCond_3 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (V : MSS → ℤ), MatPosBits s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ RedFun 𝒮 (s.inverseLogPower a) (s.inverseLogPower a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
/-- 由Box构造boxInitCond。 -/
abbrev boxInitCond (s : Sc) (n C₀ j : ℕ) := Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j))
/-- 汇集rat、lift等数据。 -/
structure InitH {s : Sc} (𝒮 : GradedFam A n C₀ s) {j : ℕ} (B : boxInitCond s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G (s.t + 1) D
  lift : RedFun 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm B.Y)
  off : ∃ I, RenamingDisjoint I G ∧ coordIdx (s.logLeRk2 n C₀ (ex n j + 1)) B.natural3 ∉ I
/-- 汇集rat、hDistBound_3等数据。 -/
structure MvPIsLeft {s : Sc} (𝒮 : GradedFam A n C₀ s) {j : ℕ} (B : boxInitCond s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  hDistBound_3 : dist y (stabProj B.X y) ≤ s.tiA 2
  shadow : EvalGtNcard ε fun p => ∃ yo, LeShift (𝒮 p).T j (ε * s.lam) yo ∧ StepH (yo B.X) R ∧
    dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo B.X)) ≤ ε * s.lam
/-- 要求距离的上界。 -/
def MatAlg {s : Sc} {j : ℕ} (B : boxInitCond s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  EvalGtNcard ς fun p : sm12 C₀ s.J => dist (B.g p.1 • ((APF.RMA.box (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G))))
    ((APF.RMA.box (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G))) ≤ e
variable (n C₀)
/-- 要求所需的l存在。 -/
def KeepKeep (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : GradedFam A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ EvalGtNcard (s.inverseLogPower a) fun p => ∃ yo, LeShift (𝒮 p).T j (s.inverseLogPower a * s.lam) yo ∧
    PderivGt (𝒮 p).T s j (s.inverseLogPower a * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
    dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo (coordVar (s.logLeRk2 n C₀ (ex n j + 1)) l))) ≤ s.inverseLogPower a * s.lam
/-- 要求所需的l存在。 -/
def SubIffFamCond_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : GradedFam A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ EvalGtNcard (s.inverseLogPower a) fun p => ∃ yh, SubmSubmCondCond (𝒮 p).T j (s.inverseLogPower a * s.lam) yh ∧
    ∀ E, FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yh E)) ≤ s.inverseLogPower a * s.lam
/-- 要求所需的l存在。 -/
def SubIffFam (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : GradedFam A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    RedFun 𝒮 (s.inverseLogPower a) (s.inverseLogPower a * s.lam) y (fun p => (𝒮 p).T.q j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
/-- 要求所需的y存在。 -/
def IsRatVal {s : Sc} (𝒮 : GradedFam A n C₀ s) (x : ∀ p : sm12 C₀ s.J, (MSS → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, MesUnif s.J z L → ∃ y, IsRat d y (s.t + 1) D ∧ RedFun 𝒮 ε ε y x L
/-- 由比值定义val5。 -/
def Sc.val5 (s : Sc) : ℝ := (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem
variable (n C₀)
/-- 要求IsRatVal。 -/
def SubIffFam4 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z →
  z ≤ C₁ * s.J → IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z (s.inverseLogPower a) (s.val5 * j * z + s.lam ^ c)
end APF.ResGeo
end
end

/- P.M13863 -/
/- 整理沿滤子最终成立的尺度不等式。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 改写后证明差的上界。 -/
theorem resLam_2 {P : Nat.Primes} {lam η : ℝ} (S : DenseD (p := P) (A.res P) n lam η) (y : A.M.F)
    (x : S.W.M.F) : |radius y - radius x| ≤ dist (A.reduceFil P y) (S.evalEqZero2 x) := by
  rw [← (resE2 P y).2, ← (S.coneIdMatIdEq x).2]
  exact subLeDist9 _ _
/-- 清分母后证明乘积的上界。 -/
theorem mulLeLam_3 (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in subIff2, √(winMass s.srMem) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) ∧ s.srMem ≤ 1 / √s.t := by
  filter_upwards [arSubIff2, arithSubIff_5, evalE9 (768 * √n) (κ + 2), lamBd2] with s hw ⟨w₁, w₂⟩ hl ⟨ht, htlAux, _⟩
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
/-- 汇集X、Y等数据。 -/
structure IndepH (d : ArakDeg A) {s : Sc} (𝒮 : GradedFam A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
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
/-- 由lab构造x。 -/
abbrev IndepH.x {s : Sc} {𝒮 : GradedFam A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : sm12 C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := lab (𝒮 p).T j α (isHomMap (U.E₁ p) (U.E₂ p) (exMvIdeal k v)) (U.E₂ p)
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 由线性关系推出所需的C'存在。 -/
theorem logPos3 : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.IsFinGenerated (z v)) ∧ (∀ v, BinFm.IntStep (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).mom1| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      EvalGtNcard (ε₁ + ε₂ + s.tiA 1) fun p => ∀ v,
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
/-- 由线性关系推出所需的C'存在。 -/
theorem admEqRange (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (radius h * (∑ v, a v - radius h))) ∧
      EvalGtNcard (ε₁ + ε₂ + 3 * s.tiA 1) fun p => (∀ v, k * |a v - radius (U.x p v)| ≤ k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.reduceFil p.1 h) ((𝒮 p).evalEqZero2 (hZImpl p.1 (exMvIdeal k) (U.x p) Q)) ≤ k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨c₁, hlab⟩ := logPos3 (n := n) hA h₀
  obtain ⟨c₂, hFinrankEq⟩ := logBd40 hA 2
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [hlab, hFinrankEq, sumLeDist (n := n) hA h₀ C₁, arSubIff2, lamBd 1 c₁, lamBd 2 2, lamBd2, cLeLam 4]
    with s hlab hFinrankEq hred hw hc₁ hEqAux_41 ⟨_, _, hLamEqDivEqMulInv⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk existsDenCast hQ diffExp hα hPowBd73 hPowBd75
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hJA : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ hJA two_ne_zero
  have hPowEqHalfLeSelf : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ hJA (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, opTgt⟩ := hlab 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (hPowBd73.trans hPowEqHalfLeSelf) (hPowBd75.trans hPowEqHalfLeSelf)
  obtain ⟨spanUniv_33, logHeightLeNum⟩ := isRatOff hA hf hz hQ mean
  have hFinrankEq := hFinrankEq (dExtIff z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (existsDenCast.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have hred := hred 𝒮 z R Q hf hz hQ existsDenCast hR diffExp (hD.trans <|
    calc k * (lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo s.srMem s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => radius (z v).negShift, logHeightLeNum.mono ?_ (hFinrankEq.trans ?_),
    (opTgt.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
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
/-- 清分母后证明所需的C'存在。 -/
theorem polynomialEqIdeal (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.val5 * Real.log Q + s.lam ^ C') ∧
      EvalGtNcard (ε₁ + ε₂ + 3 * s.tiA 1) fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2
        ((APF.RMA.box ((𝒮 p).T.ValMvPH j (α - 1 / k) (isHomMap (U.E₁ p) (U.E₂ p) Q)) ((𝒮 p).T.ValMvPH j (1 / k) (U.E₂ p))))) ≤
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
        _ ≤ lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) +
            lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) :=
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

/- P.M72616 -/
/- 整理沿滤子最终成立的尺度不等式。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 由hL推出IsRatVal。 -/
theorem ar23 {s : Sc} {𝒮 : GradedFam A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : IsRatVal d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : IsRatVal d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 由整数约束推出IsRatVal。 -/
theorem inj2 : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) x (y : A.M.F) (L : MSS → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (entF (𝒮 p).W)) → s.logSubIff n C₀ ≤ z → MesUnif s.J z L → IsRat d y (s.t + 1) D →
    RedFun 𝒮 ς e y x L → ς ≤ ε → e + s.tiA 1 ≤ ε → IsRatVal d 𝒮 x z ε D := by
  filter_upwards [arSubIff8 (A := A) (n := n) h₀ 1, MesUnif.mulEqCard n (C₀ := C₀) (by omega)]
    with s opTgt mulEqCard 𝒮 x y L z ς e ε D hx hz hL hy hl renaming10 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (opTgt 𝒮 ς e _ x _ L' hx (mulEqCard z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.detLog g)).mono renaming10 he⟩
/-- 由线性关系推出所需的C'存在。 -/
theorem lamBd28 (C₁ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : MSS → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logSubIff n C₀ ≤ z → MesUnif s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (EvalGtNcard ς fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (u p)) ≤ e) →
    (∀ p E, FilterPrimesPrimes s E L → dist (stabProj L (u p)) ((𝒮 p).T.ValMvPH j α E) ≤ s.tiA 1) →
    ς + s.tiA 1 ≤ ε → e + 4 * s.tiA 1 ≤ ε → ε ≤ 1 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z ε (D + s.lam ^ C') := by
  obtain ⟨C', hproj⟩ := bLeIsRat (n := n) hA h₀ (C₁ + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hproj, arSubIff3 (n := n) hA h₀ 1, inj2 (n := n) hA h₀, MesUnif.mulEqCard n (C₀ := C₀) (by omega),
    antitoneBd, arSubIff2, powBdA19 n 0 1, cLeLam 1]
    with s hproj hSupE htrAux mulEqCard ⟨_, inverseLogPower, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL logHeightLeNum hD opTgt hu renaming10 he hε
  have tiA : s.tiA (C₁ + 1) ≤ s.tiA 1 := anti (by omega)
  have hw₀ : 0 ≤ winMass s.srMem := by linarith [hw.hLe_7, hw.pos]
  obtain ⟨w', hRationalPointUnivCard, -, hred⟩ := hproj 𝒮 L w _ D u hL.detLog logHeightLeNum (pow_le_pow_right₀ hl (by omega)) hD
  have lift : RedFun 𝒮 (ς + s.tiA 1) (e + 2 * s.tiA 1) w' (fun p => (𝒮 p).T.ValMvPH j α) L :=
    (opTgt.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist8] at h₃
      linarith [dist_triangle (A.reduceFil p.1 w') ((𝒮 p).evalEqZero2 (stabProj L (u p))) ((𝒮 p).evalEqZero2 ((𝒮 p).T.ValMvPH j α E))]
  have unit : √(n * winMass s.srMem) ≤ 1 := by
    have h₁ : s.inverseLogPower 1 ≤ 1 := by simpa [Sc.inverseLogPower] using inverseLogPower (Nat.zero_le 1)
    have h₂ : n * winMass s.srMem ≤ n * s.inverseLogPower 2 := by gcongr; exact hw.expBd2
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := hSupE 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.toNNRealEqPow j hj α hα E hE).1,
    (mulBd12 _ hj hα hw₀ hE).trans unit, ((icc5 _ hj hα).isCentered E hE).eNNRealLeBall⟩) (mulEqCard z L hz hL) (by linarith)
    (by linarith [pos 1]) hRationalPointUnivCard lift
  exact htrAux 𝒮 _ y L z _ _ ε _ (fun p => ⟨(icc5 _ hj hα).eqv, loLe _ hj hα⟩) hz hL hy hlift renaming10 (by linarith)
/-- 由多项式不等式推出所需的C'存在。 -/
theorem adjoinEq_2 (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / k)) z (ε₁ + ε₂ + 2 * s.srMem * √(winMass s.srMem) / k + s.inverseLogPower (κ + 5))
      (D₁ + D₂ + s.val5 * Real.log (expSubIff z) + s.lam ^ C') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, hSLeUniv⟩ := polynomialEqIdeal (n := n) hA h₀ C₁ κ
  obtain ⟨c₂, hrem⟩ := lamBd28 (n := n) hA h₀ 4
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [hSLeUniv, hrem, addNeLog n (C₀ := C₀) (by omega), smBd5 n h₀ 1, MesUnif.mulEqCard n (C₀ := C₀) (by omega),
    mulLePow2 n (C₀ := C₀) (by omega), mulLeLam_3 hn κ, arithSubIff_5, arSubIff2, lamNonneg, mulBd7 16 (κ + 5), antitoneBd,
    evalE9 2 κ, lamBd 2 c₁, lamBd (2 * C₁) 1, lamBd2, evalEqDep 8, valPos13 h₀]
    with s hSLeUniv hrem hVarsSubsetUniv hloc mulEqCard ⟨hΔ, _⟩ ⟨sqrtLeAdd, _⟩ ⟨_, hMulMemAdjoin⟩ hw ⟨_, slope⟩ hti ⟨_, inverseLogPower, pos, _⟩ hκ hc₁ hC₁
      ⟨_, htlAux, hLamEqDivEqMulInv⟩ ht hnPAux 𝒮 j k hj hk zeroLeCardDistinct α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε hPowBd73 hPowBd75
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hJA : 8 ≤ s.J := ht.trans (htlAux.trans hLamEqDivEqMulInv)
  obtain ⟨hQ, -, diffExp⟩ := oneLeLog (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have nonnegativeStarEq := sm83 (J := s.J) (z := z / 2 + s.logSubIff n C₀) (by linarith) (by linarith) 0
  have sY := sm83 (J := s.J) (z := z - Real.log (expSubIff z)) (by linarith) (by linarith) 1
  obtain ⟨linearMapFstAdd, hg, hEImpl⟩ := hVarsSubsetUniv z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (exMvIdeal k v) (by
    simpa [exMvIdeal] using (Nat.cast_le.2 v.2.le).trans (zeroLeCardDistinct.trans hκ))
  choose E' hEImpl using hEImpl
  choose E₁ E₂ valE2 opTgt hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.ValMvPH j (α - 1 / k)) ((𝒮 p).T.ValMvPH j (1 / k)) _ _
    (expSubIff z) (E' p) (icc5 _ hj m₁) (icc5 _ hj m₂) (loLe _ hj m₁) (loLe _ hj m₂) nonnegativeStarEq.detLog sY.detLog
    (mulEqCard z _ (by linarith) linearMapFstAdd) (hEImpl p).1 (hEImpl p).2.1 (hEImpl p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ nonnegativeStarEq
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, logHeightLeNum, hred⟩ := hSLeUniv 𝒮 j k (expSubIff z) α ε₁ ε₂ D₁ D₂ ⟨_, _, nonnegativeStarEq.detLog, sY.detLog, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    valE2, fun p v => loc15 (by linarith) (valE2 p) (opTgt p) (hg v)⟩ hj hk zeroLeCardDistinct hQ (by linarith) hα hα' hε hPowBd73 hPowBd75
  have hw₁ : 0 ≤ 2 * s.srMem * √(winMass s.srMem) / k := by have := hw.pos; positivity
  refine ar23 (hrem 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) linearMapFstAdd logHeightLeNum ?_ hred hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [powBd35 (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : s.val5 * Real.log (expSubIff z) ≤ s.lam * (C₁ * s.J) :=
      mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : s.t⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : s.inverseLogPower (κ + 5) ≤ s.t⁻¹ := by simpa [Sc.inverseLogPower] using inverseLogPower (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg (powNonneg l₁ hnPAux) (powNonneg l₂ hnPAux))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * s.srMem * √(winMass s.srMem) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, hMulMemAdjoin.trans inv, by linarith]
    linarith
end APF.ResGeo.TranscendentalEval
end
end

/- P.M34694 -/
/- 整理沿滤子最终成立的尺度不等式。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
/-- 由线性关系推出乘积的上界。 -/
theorem mulLePow_17 (C₁ : ℝ) : ∀ᶠ s : Sc in subIff2, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
  filter_upwards [cBd C₁, cBd 1, evalEqDep 1] with s hC hJA ht
  have hN : 4 * s.t ≤ ⌊5 * s.t⌋₊ := by linarith [Nat.lt_floor_add_one (5 * s.t)]
  have mulReal : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ = Real.exp (s.t + s.t) := by rw [Real.exp_add, Sc.t, Real.exp_log (by linarith)]
    _ ≤ Real.exp (⌊5 * s.t⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_99 {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in subIff2, 5 ≤ ⌈s.t ^ κ⌉₊ ∧ s.t ^ κ ≤ ⌈s.t ^ κ⌉₊ ∧
    (⌈s.t ^ κ⌉₊ : ℝ) ≤ 2 * s.t ^ κ := by
  filter_upwards [evalEqDep 5] with s ht
  have h : 5 ≤ s.t ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.t ^ κ by linarith)]⟩
/-- 由比值定义oneA。 -/
def oneA (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  s.inverseLogPower (κ + 5) + r * (s.inverseLogPower (κ + 6) + 2 * s.srMem * √(winMass s.srMem) / k + s.inverseLogPower (κ + 5))
/-- 清分母后证明乘积的上界。 -/
theorem addLeMul {n : ℕ} (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k r : ℝ, 0 < k → k ≤ 2 * s.t ^ κ →
    r ≤ 5 * s.t → k * (oneA s κ k r + s.inverseLogPower (κ + 6)) ≤ √(winMass s.srMem) / (16 * √n * √s.t) := by
  filter_upwards [arithSubIff_5, evalEqDep ((928 * √n) ^ 2), evalEqDep 1, antitoneBd]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk zeroLeCardDistinct hr
  have ht₀ : 0 < s.t := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * s.inverseLogPower (κ + 5) ≤ 2 * s.t⁻¹ ^ 5 :=
    calc k * s.inverseLogPower (κ + 5) ≤ 2 * s.t ^ κ * s.inverseLogPower (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * (s.t * s.t⁻¹) ^ κ * s.t⁻¹ ^ 5 := by rw [Sc.inverseLogPower];      ring
      _ = 2 * s.t⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow,     mul_one]
  have h₆ : k * s.inverseLogPower (κ + 6) ≤ 2 * s.t⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * s.inverseLogPower (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + k * s.inverseLogPower (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : s.t⁻¹ ^ 4 ≤ s.t⁻¹ * (2 * √(winMass s.srMem)) :=
    calc s.t⁻¹ ^ 4 ≤ s.t⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : s.t⁻¹ ^ 5 ≤ s.t⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (oneA s κ k r + s.inverseLogPower (κ + 6)) = k * s.inverseLogPower (κ + 5) + k * s.inverseLogPower (κ + 6) +
        r * (k * s.inverseLogPower (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + k * s.inverseLogPower (κ + 5)) := by
        rw [oneA, show s.srMem = s.t⁻¹ ^ 2 from rfl]
        generalize s.t⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 5 + 5 * s.t * (2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + 2 * s.t⁻¹ ^ 5) := by
        gcongr
    _ = 4 * s.t⁻¹ ^ 5 + 20 * s.t⁻¹ ^ 4 + 10 * (s.t⁻¹ * √(winMass s.srMem)) := by field_simp; ring
    _ ≤ 58 * (s.t⁻¹ * √(winMass s.srMem)) := by linarith
    _ = √(winMass s.srMem) / (16 * √n * √s.t) * (928 * √n / √s.t) := by
        rw [div_mul_div_comm, mul_assoc _ √s.t, Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
/-- 清分母后证明乘积的上界。 -/
theorem rLeAdd (a : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k r : ℝ, s.t ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * s.t →
    r * (1 / k) ≤ 1 / 2 ∧ oneA s (a + 3) k r + r * (1 / k) * √(winMass s.srMem) ≤ s.inverseLogPower a := by
  filter_upwards [arithSubIff_5, evalEqDep 4, antitoneBd, powBdA19 26 0 (a + 2)]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ memComplSingletonIff_7 k r hk hr₀ hr
  have ht₀ : 0 < s.t := by linarith
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ s.inverseLogPower (a + 3) := by rw [Sc.inverseLogPower, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have hvAux := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * s.t * s.inverseLogPower 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / s.t ^ 2 := by rw [Sc.inverseLogPower]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → s.inverseLogPower b ≤ s.t⁻¹ * s.inverseLogPower (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : s.srMem ≤ 1 := pow_le_one₀ (show 0 ≤ s.t⁻¹ by positivity) hu
    have h₁ : 2 * s.srMem * √(winMass s.srMem) / k ≤ 2 * 1 * s.t⁻¹ * s.inverseLogPower (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at memComplSingletonIff_7
    calc oneA s (a + 3) k r + r * (1 / k) * √(winMass s.srMem) ≤ s.inverseLogPower (a + 3) + 5 * s.t * (s.t⁻¹ * s.inverseLogPower (a + 3) +
          2 * 1 * s.t⁻¹ * s.inverseLogPower (a + 3) + s.t⁻¹ * s.inverseLogPower (a + 3)) + 5 * s.t * s.inverseLogPower (a + 3) * s.t⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold oneA
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * s.inverseLogPower (a + 3) := by field_simp; ring
      _ ≤ s.inverseLogPower a := memComplSingletonIff_7.trans (anti (by omega))
/-- 由多项式不等式推出所需的M存在。 -/
theorem rLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ) : ∃ M : ℕ, ∀ᶠ s : Sc in subIff2,
    s.lam ^ c + s.lam ^ c' + s.val5 * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * s.t →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ s.val5 * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2 := by
  refine ⟨c + c' + 1 + 2 + 1, ?_⟩
  filter_upwards [lamNonneg, mulLePow2 n (C₀ := C₀) (by omega), evalE9 (n * ((n + 4) * C₀ + 22)) 1, evalE9 6 1,
    lamBd (4 * n * C₁) 1, lamBd 1 (c + c' + 1 + 2 + 1 + 1), lamBd2, cBd 4]
    with s ⟨σ₀, σ⟩ ⟨weierstrassCurve_32, hΔ, _⟩ hn h6Aux hC hM ⟨ht, htlAux, _⟩ hJA
  have hl : 2 ≤ s.lam := ht.trans htlAux
  rw [pow_one] at hn h6Aux hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.logSubIff n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : s.val5 * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [powBd35 hl c c', powBd35 hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : s.val5 * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end APF.ResGeo.TranscendentalEval
end
end

/- P.M57946 -/
/- 整理沿滤子最终成立的尺度不等式。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
/-- 取kkA为⌈s.t ^ κ⌉₊。 -/
def Sc.kkA (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 由整数约束推出所需的C'存在。 -/
theorem subringMembershipBound (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    s.kkA κ * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / s.kkA κ)) z
      (ε₁ + ε₂ + 2 * s.srMem * √(winMass s.srMem) / s.kkA κ + s.inverseLogPower (κ + 5))
      (D₁ + D₂ + s.val5 * Real.log (expSubIff z) + s.lam ^ C') := by
  obtain ⟨C', h⟩ := TranscendentalEval.adjoinEq_2 (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [h, TranscendentalEval.powBoundAux_99 (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j (s.kkA κ) hj h₁ h₂
omit hA in
/-- 由线性关系推出IsRatVal。 -/
theorem zLeLam {j a c : ℕ} (hj : j ≤ n) (h : SubIffFamCond_3 d n C₀ j (a + 1) c) (hA : NumMap d C) : ∀ᶠ s : Sc in subIff2,
    ∀ (𝒮 : GradedFam A n C₀ s) (z : ℝ), s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z (s.inverseLogPower a) (s.lam ^ c) := by
  filter_upwards [h, TranscendentalEval.inj2 (n := n) hA h₀, MesUnif.mulEqCard n (C₀ := C₀) (by omega),
    mulLePow2 n (C₀ := C₀) (by omega), powBdA19 2 0 a, mulBd7 1 (a + 1), antitoneBd, evalEqDep 1, cBd 1]
    with s h htrAux mulEqCard ⟨hΔ, _, hbase⟩ torsionPoints_2 hti ⟨pos, _⟩ ht hJA 𝒮 z hz hz'
  have hL := sm83 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.algMap n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) hJA])) (one_le_pow₀ hJA)) hbase
  have size : Real.exp z ≤ s.logLeRk2 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logSubIff n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.algMap n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logSubIff, Real.exp_log (by linarith)]
      _ ≤ (s.algMap n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (mulEqCard z _ hz hL) fun ω => (smLeExp (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at torsionPoints_2
  exact htrAux 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvReflMat j hj).eqv, (𝒮 p).T.diffHj j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
/-- 由线性关系推出所需的a存在。 -/
theorem fgDefMapSpanGt (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    SubIffFamCond_3 d n C₀ (j + 1) a c → SubIffFam4 d n C₀ C₁ j a c → SubIffFam4 d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨c', xRepAux_3⟩ := subringMembershipBound (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := TranscendentalEval.rLeLam n h₀ C₁ c c'
  refine ⟨M + 1, fun hT0Aux hT => ?_⟩
  filter_upwards [xRepAux_3, hM, hT, zLeLam h₀ hj hT0Aux hA, TranscendentalEval.mulLePow_17 C₁, TranscendentalEval.powBoundAux_99 (κ := a' + 3) (by omega),
    TranscendentalEval.addLeMul (Nat.zero_lt_of_lt hj) (a' + 3), TranscendentalEval.rLeAdd a', TranscendentalEval.lamNonneg, TranscendentalEval.arSubIff2, antitoneBd,
    mulLePow2 n (C₀ := C₀) (by omega), lamBd2]
    with s xRepAux_3 ⟨hB, hM⟩ hT hbase primeCond_24 ⟨_, hk, hk'⟩ hstepA hend ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, htlAux, _⟩ 𝒮 z hz hzJ
  change 0 ≤ s.val5 at σ
  change s.t ^ (a' + 3) ≤ s.kkA (a' + 3) at hk
  change (s.kkA (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := (s.kkA (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have hpowA : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ s.val5 * (n * (s.logSubIff n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ s.inverseLogPower (a' + 3 + 6) + 2 * s.srMem * √(winMass s.srMem) / k + s.inverseLogPower (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z (TranscendentalEval.oneA s (a' + 3) k r)
    (s.val5 * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, TranscendentalEval.add35]
    refine TranscendentalEval.ar23 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ s.val5 * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [hpowA c', mul_nonneg r.cast_nonneg (hpowA M)]
  have step : ∀ r < ⌊5 * s.t⌋₊, ∀ α z, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.logSubIff n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := TranscendentalEval.oneLeLog (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (expSubIff z) := Real.log_natCast_nonneg _
    have mulReal := (hend k r hk r.cast_nonneg hr').1
    have hPowBd75 := (hM j (z - Real.log (expSubIff z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine TranscendentalEval.ar23 (xRepAux_3 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (hstepA k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [hpowA c'])) (le_of_eq ?_) ?_
    · simp only [TranscendentalEval.oneA, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (TranscendentalEval.addBd51 (Δ := s.logSubIff n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := TranscendentalEval.mulBd20 (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (primeCond_24.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨mulReal, fin⟩ := hend k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * s.t⌋₊ * (1 / k) * √(winMass s.srMem) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, EvalGtNcard.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := TranscendentalEval.distEqMul (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).dist8] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
/-- 由线性关系推出SubIffFam4。 -/
theorem ar30 (C₁ : ℝ) (a : ℕ) : SubIffFam4 d n C₀ C₁ 0 a 0 := by
  filter_upwards [antitoneBd, evalEqDep 0] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith) (by simp), EvalGtNcard.filterH (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.valEqZero21 E hE.1, DenseD.valEqZero31]
  exact ((resE2 p.1 0).2.trans valEqZero8).trans_le (pos a).le
end APF.ResGeo
end
end

/- P.M59837 -/
/- 整理沿滤子最终成立的尺度不等式。 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.Reg
open APF APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} (d : ArakDeg A) (n C₀ : ℕ)
/-- 要求所需的y存在。 -/
def SubIffFamCond_3 (j a c : ℕ) : Prop :=
  ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (V : MSS → ℤ), MatPosBits s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n j)) →
  ∃ y, IsRat d y ((Arithmetic.Reg.sumEv s) + 1) (s.lam ^ c) ∧
      Arithmetic.Reg.RedFun 𝒮 ((Arithmetic.Reg.erA s) a) ((Arithmetic.Reg.erA s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
variable {n C₀}
variable (n C₀)
end Arithmetic.Reg
end
end
end

/- P.M73837 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.L2Pt
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
namespace toAffPt2
variable {s : Sc} (h : toAffPt2 s)
include h
/-- 由coe_toNNReal推出s.lamE恒等式。 -/
theorem lamE : (s.lamE : ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBd.le
/-- 由coe_toNNReal推出s.stabRenaming恒等式。 -/
theorem stabRenaming (r : ℕ) : (s.stabRenaming r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_pos h.valPos5 r).le
/-- 由h.valPos4推出s.srMem为正。 -/
theorem arPos : 0 < s.srMem ∧ s.srMem ≤ 1 := ⟨h.valPos4 2, h.powLeLeOneInvPosLe (Nat.zero_le 2)⟩
/-- 由多项式不等式推出hiN的上界。 -/
theorem arithLeLam : (hiN s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.arPos
  have := h.lamStrictBd
  rw [hiN, hiEnd, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
/-- 由多项式不等式推出winMass的上界。 -/
theorem expBd2 : winMass s.srMem ≤ s.srMem := by
  obtain ⟨h₀, h₁⟩ := h.arPos
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end toAffPt2
/-- 要求对数的上界。 -/
def MatDer (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
/-- 由整数约束推出MatDer。 -/
theorem arithBound_2 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k ≤ 2 * n + 51, MatDer s (s.logLeRk2 n C₀ k) :=
  logBound_62 n (by omega) _
/-- 由整数约束推出和式的上界。 -/
theorem sumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
/-- 由整数约束推出ex至少为一。 -/
theorem oneBound_19 (n j : ℕ) : 1 ≤ ex n j := by unfold ex; omega
/-- 由整数约束推出MatPosBits。 -/
theorem coordBd (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k l, 1 ≤ k →
    MatPosBits s n C₀ (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [arSubIff n (C₀ := C₀) (by omega), oneBound_58 n (C₀ := C₀) (by omega)] with s elimSym_2 hb k l hk
  refine elimSym_2 _ _ (le_trans ?_ (MvPCases.prodLeDeg hb hk)) (MvPCases.coord3 (s.leLeftLamLe n C₀ k) l)
  simp [Sc.logLeRk2]
/-- 沿滤子验证所需的E存在。 -/
theorem arithSubIff_4 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k l, 1 ≤ k → ∀ p : sm12 C₀ s.J,
    ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [coordBd n h₀, MatPosBits.hat] with s elimSym_2 hat k l hk using hat (elimSym_2 k l hk)
/-- 沿滤子验证radius至多为一。 -/
theorem oneBd15 (n : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p}
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j ≤ n, ∀ E, LocU E → radius (T.G j E) ≤ 1 := by
  filter_upwards [subIff6, powBdA19 n 0 0] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (valNN _), (T.hPowEqMul j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * winMass s.srMem ≤ j * s.inverseLogPower 2 := mul_le_mul_of_nonneg_left hs.expBd2 (Nat.cast_nonneg _)
    _ ≤ n * s.inverseLogPower 1 := mul_le_mul hj' (hs.powLeLeOneInvPosLe one_le_two) (hs.valPos4 _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Sc.inverseLogPower] using hn
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
variable [MulAction MixRen X] [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
/-- 由projE推出StabFix。 -/
theorem smMat11 {Γ : Type} (Z : MSS → Γ) (u : X) : StabFix Z (stabProj Z u) := (projE (smMatCl Z).1 (smMatCl Z).2 u).1
/-- 由valEqZero4推出StabFix。 -/
theorem submMatrix_12 {Γ : Type} (Z : MSS → Γ) : StabFix Z (0 : X) := fun g _ => valEqZero4 g
end Cone
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 由线性关系推出所需的C'存在。 -/
theorem dLeIsRat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ {q : ℕ} [NeZero q] (W : MSS → ZMod q) (u : A.M.F) (R D : ℝ),
    LocU W → MatDer s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧ radius v ≤ radius u + s.lam * s.t / 20 + 2 ∧
      EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 v) ((APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W))) ≤ 2 := by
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
  · have hFW : radius (entF A.toGsGeo W) ≤ s.t / 20 :=
      abs_le_of_sq_le_sq' (by rw [radiusentropy hW.1]; linarith) (by positivity) |>.2
    have hLamEqEqBy : radius (s.lamE • F) ≤ s.lam * (s.t / 20 + s.tiA 1) := by
      rw [val3, hs.lamE]
      gcongr
      linarith [MvPCases.distBd15 F (entF A.toGsGeo W)]
    linarith [MvPCases.distBd15 v ((APF.RMA.box (u) (s.lamE • F))), MvPCases.spanLeCard u (s.lamE • F), hs.oneBd14 (c + 2), hs.lamEqOne]
  · have hred : dist (A.reduceFil p.1 (s.lamE • F)) (s.lamE • entF (A.res p.1) W) ≤ 1 := by
      rw [AGG.resE, RMA.distE, hs.lamE, ← res4 p.1 hW.1, ← hs.lamEqOne]
      gcongr
      exact (distBd3 p.1 _ _).trans hDifferentiableAt
    have := distBd (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F)) (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.reduceFil p.1 v) ((APF.RMA.box (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F))))
      ((APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W))), hs.oneBd14 (c + 2)]
/-- 由线性关系推出所需的C'存在。 -/
theorem isRatGtDist_2 (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) {Γ : Type} (Z : MSS → Γ)
    {q : ℕ} [NeZero q] (W : MSS → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → LocU W → MatDer s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ EvalGtNcard (2 * s.tiA 1) fun p =>
      dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj Z ((APF.RMA.box (s.stabRenaming r • yo p) (s.lamE • entF (𝒮 p).W W))))) ≤
        s.t ^ r * dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo p)) + 3 := by
  obtain ⟨C₁, prodMulDistribHprod⟩ := dLeIsRat hA h₀ (k + 1)
  obtain ⟨C₂, hproj⟩ := bLeIsRat (n := n) hA h₀ (k + 1)
  refine ⟨c + C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff6, prodMulDistribHprod, hproj, evalE9 4 r, lamBd 1 (c + C₁ + 2)]
    with s hs prodMulDistribHprod hproj hr hJA 𝒮 Γ Z q _ W y yo hZImpl hW hq hy
  have aevalAux_88 := hy.smul hA (s.stabRenaming r)
  rw [hs.stabRenaming] at aevalAux_88
  have weight : ∀ m, 4 * (s.t ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.lamStrictBd m).le
  have hrange : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.lamBd10, hs.derivle (show 2 ≤ k + 1 by omega), hs.lamBd7 (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have hFinrankEq : s.t ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.derivle (show c + 1 ≤ c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega),
      hs.oneLeLam (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.derivle (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * s.t ^ 2 := mul_pos hs.lamStrictBd (pow_pos hs.valPos5 2)
  obtain ⟨v, hvAux, -, hLam_23⟩ := prodMulDistribHprod W _ _ _ hW hq aevalAux_88 (by linarith) (by linarith [hs.oneLeLam C₁])
  obtain ⟨w, hw, -, hSmall_7⟩ := hproj 𝒮 Z v _ _ (fun p => (APF.RMA.box (s.stabRenaming r • yo p) (s.lamE • entF (𝒮 p).W W))) hZImpl hvAux (by linarith)
    (by linarith [hs.powBoundAux_72])
  refine ⟨w, hw.mono hrange ?_, (hLam_23.depGt hSmall_7).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left hFinrankEq _).trans (hs.lamBd8 (by omega) (by omega))
  · linarith [hs.powLeLeOneInvPosLe2 (show 1 ≤ k + 1 by omega)]
  · have := distBd (A.reduceFil p.1 (s.stabRenaming r • y)) (s.lamE • entF (A.res p.1) W) (s.stabRenaming r • (𝒮 p).evalEqZero2 (yo p))
      (s.lamE • entF (A.res p.1) W)
    rw [dist_self, AGG.resE, RMA.distE, hs.stabRenaming, ← AGG.resE] at this
    have hMvPEqK : (𝒮 p).evalEqZero2 ((APF.RMA.box (s.stabRenaming r • yo p) (s.lamE • entF (𝒮 p).W W))) =
        (APF.RMA.box (s.stabRenaming r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W)) := by
      rw [DenseD.coneMatEq, DenseD.isoEqEq, DenseD.isoEqEq, DenseD.rangeStepEq _ hW.1]
    have h₂ := hp.2
    rw [hMvPEqK] at h₂
    linarith [hp.1, hs.oneBd14 (k + 1), dist_triangle (A.reduceFil p.1 v)
      ((APF.RMA.box (A.reduceFil p.1 (s.stabRenaming r • y)) (s.lamE • entF (A.res p.1) W))) ((APF.RMA.box (s.stabRenaming r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W)))]
end APF.ResGeo.L2Pt
end
end

/- P.M15198 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.L2Pt
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA in
/-- 由线性关系推出SubIffFamCond_3。 -/
theorem filterUpwardsIsRat (a : ℕ) : SubIffFamCond_3 d n C₀ 0 a 0 := by
  filter_upwards [subIff6] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith [hs.t]) (by simp), EvalGtNcard.filterH (hs.valPos4 a).le fun p E hE => ?_⟩
  have red : A.reduceFil p.1 0 = 0 := iffEqZeroDist.1 ((resE2 p.1 0).2.trans valEqZero8)
  beta_reduce
  rw [red, (𝒮 p).T.valEqZero21 E hE.1, DenseD.valEqZero31, dist_self]
  exact (hs.valPos4 a).le
include h₀
/-- 沿滤子验证所需的B存在。 -/
theorem famZMod_3 {j a c : ℕ} (h : SubIffFamCond_3 d n C₀ j a c) : ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : GradedFam A n C₀ s,
    ∃ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.inverseLogPower a) (s.lam ^ c) := by
  filter_upwards [h, coordBd n h₀] with s h elimSym_2 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (elimSym_2 (ex n j) 0 (oneBound_19 n j)) (qBd _)
  obtain ⟨I, hI⟩ := existsImpSubsetRfl hG.fin
  obtain ⟨l, hl⟩ := iNotMem (s.logLeRk2 n C₀ (ex n j + 1)) (insert (coordIdx (s.logLeRk2 n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := jBd (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
/-- 由线性关系推出radius的上界。 -/
theorem subIffFam : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → RedFun 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) → radius G ≤ 2 := by
  filter_upwards [arithSubIff_4 n h₀, oneBd15 n, valPos13 h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := EvalGtNcard.jLeRk lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := MvPCases.distBd15 (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
  rw [(resE2 p.1 G).2, (DenseD.coneIdMatIdEq _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
/-- 由多项式不等式推出所需的C'存在。 -/
theorem submMatrixLeLam_2 (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → MatDer s q → MatDer s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (stabProj B.X w) ≤ s.tiA 2 ∧
      radius w ≤ 3 * radius z + s.lam * s.t / 5 + 20 ∧ EvalGtNcard (s.tiA 1) fun p =>
        let e := 3 * dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) + 20
        let u := ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 u)) ≤ e ∧ radius (polyIff u) ≤ e ∧ radius (polyIff (stabProj B.smZMod5 u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := submMatrixLeLam (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [subIff6, hQ, lamBd 1 c] with s hs hQ hJA 𝒮 q q' B z R valueNonpos hq hq' sq sq' hz hR fix
  unfold MatDer at sq sq'
  have ht := hs.valPos5
  obtain ⟨w, hw, opTgt, sqrtLog_7, red⟩ := hQ 𝒮 B z R _ valueNonpos hq hq' (by linarith [sq_nonneg s.t]) hz
    (by linarith [hs.oneLeLam k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, opTgt.trans (hs.powLeLeOneInvPosLe2 hk), sqrtLog_7.trans ?_, red.mono (hs.powLeLeOneInvPosLe2 (by omega)) fun _ h => h⟩
  · linarith [hs.lamBd10, hs.derivle hk, hs.oneLeLam k]
  · linarith [hs.lamBd7 (show c < c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega),
      hs.oneLeLam (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ s.t / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.lamStrictBd]
omit hA h₀ in
/-- 由线性关系推出所需的yo存在。 -/
theorem resLam {p : Nat.Primes} {lam η : ℝ} (S : DenseD (p := p) (A.res p) n lam η) {q q' : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0} (hw : StepH w R)
    (hsh : LeShift S.T j δ (locA3 B.smZMod5 (stabProj B.smZMod5 u))) (opTgt : dist (B.g 6 • A.reduceFil p w) (S.evalEqZero2 (stabProj B.smZMod5 u)) ≤ e) :
    ∃ yo, LeShift S.T j (δ + 4 * e) yo ∧ StepH (yo B.X) R ∧ dist (A.reduceFil p w) (S.evalEqZero2 (yo B.X)) ≤ e := by
  have hX := MvPCases.coord3 hq B.natural3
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
/-- 由多项式不等式推出所需的a存在。 -/
theorem ackMem (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : GradedFam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.inverseLogPower a) (s.lam ^ c) →
    ∃ y, MvPIsLeft d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.inverseLogPower a') ∧ radius y ≤ s.t * s.lam := by
  obtain ⟨a₁, hloc⟩ := distLePolyIff n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, prodMulDistribHprod⟩ := dLeIsRat hA h₀ 2
  obtain ⟨C₂, hQ⟩ := submMatrixLeLam_2 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [subIff6, hloc, prodMulDistribHprod, hQ, arithBound_2 n h₀, arithSubIff_4 n h₀, subIffFam (A := A) (n := n) h₀,
    lamBd 1 (c + 1), oneLeLam_2 (a₁ + a' + 2), mulBd7 1 (a' + 1)]
    with s hs hloc prodMulDistribHprod hQ small hat sqrtLog_7 hJA one tiA 𝒮 j hj B G hG
  set ε := s.inverseLogPower (a₁ + a' + 2)
  have hl := hs.lamStrictBd
  have ht := hs.t
  have hlt : 100 * (s.lam * s.t) ≤ s.lam * s.t ^ 2 := by nlinarith [hs.mulLePow10]
  have hl1Aux : 100 * s.lam ≤ s.lam * s.t := by nlinarith
  have hq := s.leLeftLamLe n C₀ (ex n j + 1)
  have hPowLeG_3 := hG.rat.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hPowLeG_3
  obtain ⟨z, hz, hCoordSmall, hRedEqVerts⟩ := prodMulDistribHprod B.X _ _ _ (MvPCases.coord3 hq _) (small _ (sumLeCard n j)) hPowLeG_3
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
    rw [← (𝒮 p).dist8, boxMidEqL, DenseD.coneMatEq, DenseD.isoEqEq, DenseD.isoEqEq,
      DenseD.rangeStepEq _ (MvPCases.coord3 hq _).1, dist_comm] at h₁
    have h₂ := distBd (A.reduceFil p.1 (s.lamE • G)) (s.lamE • entF (A.res p.1) B.X) (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
      (s.lamE • entF (A.res p.1) B.X)
    rw [dist_self, AGG.resE, RMA.distE, hs.lamE, ← AGG.resE] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.reduceFil p.1 z) ((APF.RMA.box (A.reduceFil p.1 (s.lamE • G)) (s.lamE • entF (A.res p.1) B.X)))
      ((APF.RMA.box (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E)) (s.lamE • entF (A.res p.1) B.X))) ((𝒮 p).evalEqZero2 (valueNonpos p))]
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  have range : StepH y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, hsh, hrange, valuationAlgebraMap_5⟩ := resLam (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, hsh.mono (by linarith), hrange, by linarith⟩
end APF.ResGeo.L2Pt
end
end

/- P.M27192 -/
/- 在轨道作用下分拆数据，控制距离和维数。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K}
/-- 改写后证明距离的上界。 -/
theorem distBound_69 (L : LatticeEvaluation W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ)
    (g : MixRen) {z z' : ι → W.M.F} {ξ finIdx : L2F L.S} (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) (h' : L.StepSubSubalgebraEndCond ν ϑ z' finIdx) {δ : ℝ}
    (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, UnivFilterH ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, StepH (z i) R) (c : K) :
    dist (g • L.evalEq_14 c ξ) (L.evalEq_14 c finIdx) ≤ δ := by
  obtain ⟨π, R, hν, pos, hR, hπ, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, push⟩ := InjNat.subEqApp L g
  obtain ⟨ζ, hζ, -⟩ := L.exMatIsUnit hν pos hR hπ (fun i => g • z i) fun i => (stepH3 (δ := 0) g).1 (hz i)
  rw [← ev, ← push ν ϑ z ξ ζ hValuePos_4 h hζ]
  exact (L.distBound_40 c ζ finIdx).trans ((hζ.evalBd h').trans (Finset.expect_le Finset.univ_nonempty fun i _ => hd i))
/-- 改写后证明StabFix。 -/
theorem submMatrix_47 (L : LatticeEvaluation W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ)
    {Z : MSS → Γ} {z : ι → W.M.F} (hz : ∀ i, StabFix Z (z i)) {ξ : L2F L.S} (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) (c : K) :
    StabFix Z (L.evalEq_14 c ξ) := fun g hg => by
  obtain ⟨Ψ, ev, -, -, push⟩ := InjNat.subEqApp L g
  rw [← ev, ← push ν ϑ z ξ ξ hValuePos_4 h (by simpa only [hz _ g hg] using h)]
/-- 清分母后证明幂的上界。 -/
private theorem lamBound_30 (c : ℕ) : ∀ᶠ s : Sc in subIff2, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.tiA (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.tiA (c + 1) ^ 2 := by
  filter_upwards [cLeLam 20, cBd 1, lamBd 64 (14 * c + 6)] with s hl hJ₁ hJA
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.tiA, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.tiA (c + 1) ^ 2 := by rw [Sc.tiA, inv_pow]; field_simp; ring
/-- 由线性关系推出距离的上界。 -/
theorem split (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : LatticeEvaluation W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : MSS → Γ) (Z : MSS → Δ) (x ptSm z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ mvPolyAux_1018 ξ : L2F L.S),
    UnivFilterH ν s.J⁻¹ → s.tiA c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → LocU E → Indep E Z →
    (∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ s.tiA (c + 1)) → IsPolar x₀ → StabFix E x₀ →
    (∀ i, StabFix Z (z i) ∧ StepH (z i) R ∧ radius (z i) ≤ m) →
    StepH χ R → L.stepSub_2 χ ≠ ∞ → ϑ * (L.stepSub_2 χ).toReal ≤ 1 →
    (∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) → dist (L.evalEq_14 c₀ χ) x₀ ≤ 3 →
    L.StepSubSubalgebraEndCond ν ϑ z mvPolyAux_1018 → StepH mvPolyAux_1018 R → L.StepSubSubalgebraEndCond ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ → StepH ξ (2 * R) →
    dist (L.evalEq_14 c₀ ξ) ((APF.RMA.box (x₀) (L.evalEq_14 c₀ mvPolyAux_1018))) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [lamBound_30 c] with s ⟨hl, hJA, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x ptSm z x₀ c₀ χ mvPolyAux_1018 ξ
    hν hValuePos_4 hR _ hE hi hx n₀ f₀ hz hχ fin stepSub_4 opTgt distLeMul2 h₀ r₀ h r
  have pos : 0 < s.lam := by linarith
  have hLeTransEq_21 : 0 ≤ ϑ := le_trans (by unfold Sc.tiA; positivity) hValuePos_4
  have hLamEqBy_3 : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hValuePos_4 (by positivity))
    rw [Sc.tiA, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.tiA (c + 1) ≤ 1 / 20 := by
    rw [Sc.tiA, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact InjNat.distLeAdd_8 hν (by positivity) (one_le_pow₀ (by linarith)) hLamEqBy_3 hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin stepSub_4
    opTgt distLeMul2 h₀ r₀ (submMatrix_47 L hLeTransEq_21 (fun i => (hz i).1) h₀) h r
end APF.ResGeo
end
end

/- P.M75852 -/
/- 在轨道作用下分拆数据，控制距离和维数。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
/-- 由线性关系推出距离的上界。 -/
theorem distBound_51 {X : Type} [MetricSpace X] [MulAction MixRen X] [IsIsometricSMul MixRen X] (g : MixRen) (x y : X) :
    dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, dist_smul g x y, dist_comm y x]
section
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K} {ι Δ : Type} [Fintype ι]
/-- 要求距离的上界。 -/
def LowAct (L : LatticeEvaluation W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : MSS → Δ) (z : ι → W.M.F) (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : MSS → Γ) (x ptSm : ι → W.M.F) (x₀ : W.M.F) (χ : L2F L.S) (g : MixRen) (δ : ℝ),
    LocU E → Indep E Z → (∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ τ) → IsPolar x₀ →
    StabFix E x₀ → StepH χ R → L.stepSub_2 χ ≠ ∞ → ϑ * (L.stepSub_2 χ).toReal ≤ 1 → (∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) →
    dist (L.evalEq_14 0 χ) x₀ ≤ 3 → (∀ i, dist (g • ((APF.RMA.box (ptSm i) (z i)))) ((APF.RMA.box (ptSm i) (z i))) ≤ δ) →
    dist (g • ((APF.RMA.box (x₀) (u)))) ((APF.RMA.box (x₀) (u))) ≤ δ + D
end
/-- 清分母后证明幂为正。 -/
theorem lamPos_2 : ∀ᶠ s : Sc in subIff2, 0 < s.tiA 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.tiA 16 := by
  filter_upwards [cLeLam 1, lamBd 4 21] with s hl hJA
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.tiA; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.tiA 16 := by rw [Sc.tiA, inv_pow]; field_simp; ring
/-- 由线性关系推出LowAct。 -/
theorem arithSubIff_11 : ∀ᶠ s : Sc in subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : LatticeEvaluation W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : MSS → Δ)
    (z : ι → W.M.F) (mvPolyAux_1018 : L2F L.S), UnivFilterH ν s.J⁻¹ → (∀ i, StabFix Z (z i) ∧ StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ m) →
    L.StepSubSubalgebraEndCond ν (s.tiA 16) z mvPolyAux_1018 → StepH mvPolyAux_1018 (s.lam ^ 5) →
    LowAct L ν (s.tiA 16) (s.lam ^ 5) (s.tiA 17) (20 * √(m + 1)) Z z (L.evalEq_14 0 mvPolyAux_1018) := by
  filter_upwards [split 16, lamPos_2, cLeLam 1] with s hs ⟨hValuePos_4, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z mvPolyAux_1018 hν hz h₀ r₀
    Γ _ E x ptSm x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg opTgt distLeMul2 hg
  have hm : 0 ≤ m := (valNN _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, StepH ((APF.RMA.box (ptSm i) (z i))) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.exMatIsUnit hν hValuePos_4 (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x ptSm z x₀ 0 χ mvPolyAux_1018 ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg opTgt distLeMul2 h₀ r₀ h r
  have close' : dist (L.evalEq_14 0 ξ) ((APF.RMA.box (x₀) (L.evalEq_14 0 mvPolyAux_1018))) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := distBound_69 L hValuePos_4.le g h h hg ⟨_, _, hν, hValuePos_4, by positivity, hπ, range⟩ 0
  linarith [distBound_51 g ((APF.RMA.box (x₀) (L.evalEq_14 0 mvPolyAux_1018))) (L.evalEq_14 0 ξ), dist_comm (L.evalEq_14 0 ξ) ((APF.RMA.box (x₀) (L.evalEq_14 0 mvPolyAux_1018)))]
end APF.ResGeo.InjNat
end
end

/- P.M54683 -/
/- 在轨道作用下分拆数据，控制距离和维数。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : MSS → ZMod q} {Z : MSS → Θ}
/-- 由hi.mvPDvdEval推出LocU等条件同时成立。 -/
theorem indepGt_7 (hX : LocU X) (hi : Indep X Z) (f : Θ → ℤ) :
    LocU (mvPPoly2 X fun ω => f (Z ω)) ∧ Indep (mvPPoly2 X fun ω => f (Z ω)) Z :=
  hi.mvPDvdEval hX fun c => Equiv.addRight (f c : ZMod q)
omit [NeZero q] in
/-- 化简后证明DetBy。 -/
theorem injGt (f : Θ → ℤ) : DetBy (mvPPoly2 X fun ω => f (Z ω)) (pairV X Z) := fun _ _ e => by
  simp only [mvPPoly2, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
/-- 由Prod.mk.inj推出DetBy。 -/
theorem smInj {A : MSS → Γ} : DetBy A (pairV A Z) := fun _ _ e => (Prod.mk.inj e).1
/-- 由Prod.mk.inj推出DetBy。 -/
theorem smInj2 {A : MSS → Γ} : DetBy Z (pairV A Z) := fun _ _ e => (Prod.mk.inj e).2
/-- 验证DetBy。 -/
theorem smInjSm : DetBy Z Z := fun _ _ e => e
end Vars
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η}
  {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (MSS → ZMod q) → W.M.F} {Θ : Type} {X : MSS → ZMod q} {Z : MSS → Θ}
/-- 逐点验证距离的上界。 -/
theorem distBound_176 (h : LeShift T j δ yo) (hX : LocU X) (hi : Indep X Z) {X' : MSS → ZMod q} (hX' : LocU X')
    (hi' : Indep X' (pairV X Z)) {g : MixRen} (mvPolynomialInl : moveVar g X = fun ω => X ω + X' ω) (hLocEq_13 : moveVar g X' = X') (dualNumberModel_2 : moveVar g Z = Z)
    (f : Θ → ℤ) {y : W.M.F} (hy : StabFix Z y) :
    dist (g • ((APF.RMA.box (hiN η lam • entF W X') (((APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) (y)))))))
      ((APF.RMA.box (hiN η lam • entF W X') (((APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) (y)))))) ≤ δ := by
  obtain ⟨hV, -⟩ := indepGt_7 hX hi f
  have zMemF : StabFix X' (hiN η lam • entF W X') := smMat7 (smMat3 hX'.1) _
  have exMatFull : moveVar g (mvPPoly2 X fun ω => f (Z ω)) = fun ω => (mvPPoly2 X fun ω => f (Z ω)) ω + X' ω := funext fun ω => by
    have e₁ : X (g.1.symm ω) = X ω + X' ω := congrFun mvPolynomialInl ω
    have e₂ : Z (g.1.symm ω) = Z ω := congrFun dualNumberModel_2 ω
    simp only [mvPPoly2, Function.comp, e₁, e₂, add_right_comm]
  rw [(dist3 hi' ((matH hX'.1).smul _) zMemF ((h.eqv.evalEqU hV).mono (injGt f)) (hy.mono smInj2)).2,
    isoWithEq, isoWithEq, zMemF g hLocEq_13, hy g dualNumberModel_2, h.eqv g _ hV, exMatFull]
  refine (distBd _ _ _ _).trans ?_
  rw [dist_self, add_zero, boxMidEqL, boxMidEqL _ (yo (mvPPoly2 _ _))]
  exact h.up _ _ (indepIff.2 ⟨hV, hX', (hi'.mono smInjSm (injGt f)).symm⟩)
/-- 逐点验证DistSm。 -/
theorem locGtLam (h : LeShift T j δ yo) (hX : LocU X) (hi : Indep X Z) {ι : Type} [Fintype ι] (f : ι → Θ → ℤ) {y : W.M.F}
    (hy : StabFix Z y) {L : LatticeEvaluation W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F}
    (hu : StabFix (pairV X Z) u) (hs : LowAct L ν ϑ R τ D (pairV X Z) (fun i => (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) (y))) u)
    {a : ℝ≥0} (ha : (hiN η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : MSS → ZMod q, LocU X' → hiN η lam * dist (entF W X') ((entF W X').truncate a) ≤ τ) :
    DistSm (δ + 2 * τ + D) (locA3 X (stabProj X u)) fun X => hiN η lam • entF W X := by
  obtain ⟨X', hX', hi'⟩ := isRatLeSqrt (ZMod q) (hX.1.evalEqZero hi.2.1)
  obtain ⟨g, mvPolynomialInl, dualNumberModel_2⟩ := locE5 hX (hi'.elimA hi).2 fun c => Equiv.addRight c.1
  have hLocEq_13 : moveVar g X' = X' := congrArg (Prod.fst ∘ ·) dualNumberModel_2
  set x := hiN η lam • entF W X'
  set ptSm := hiN η lam • (entF W X').truncate a
  have top2 : IsPolar x := (matH hX'.1).smul _
  have fix : StabFix X' x := smMat7 (smMat3 hX'.1) _
  have range : StepH ptSm R := ((stepH2 a _).smul _).mono ha
  have opTgt : dist ptSm x ≤ τ := by rw [RMA.distE, dist_comm]; exact clip X' hX'
  have exMatFull := hs X' (fun _ => x) (fun _ => ptSm) x (L.constantCoeffEq_2 ptSm) g (δ + 2 * τ) hX' hi' (fun _ => ⟨top2, fix, range, opTgt⟩)
    top2 fix ((L.stepCondIff 0).1 (by rwa [L.evalEqEqX])) (by simp [L.valueEqZero_192]) (by simp [L.valueEqZero_192])
    (fun _ => by rw [L.evalEqEqX]; linarith) (by rw [L.evalEqEqX]; linarith) fun i => by
      have hDistBoundEq := distBd ptSm ((APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) (y))) x ((APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) (y)))
      rw [dist_self] at hDistBoundEq
      linarith [distBound_51 g ((APF.RMA.box (ptSm) (((APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) (y)))))) ((APF.RMA.box (x) (((APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) (y)))))),
        distBound_176 h hX hi hX' hi' mvPolynomialInl hLocEq_13 (congrArg (Prod.snd ∘ ·) dualNumberModel_2) (f i) hy]
  have hLocEqAdd_4 : moveVar g (pairV X' X) = pairV X' fun ω => X ω + X' ω :=
    funext fun ω => Prod.ext (congrFun hLocEq_13 ω) (congrFun mvPolynomialInl ω)
  have proj := (distBound_70 (g := g) (Z := pairV X' X) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (congrArg₂ _ e₂ e₁)) ((APF.RMA.box (x) (u)))).trans exMatFull
  obtain ⟨eqv, self⟩ := eqvEqY hX (smMat11 X u)
  rw [distUEq hi' smInj top2 fix hu, isoWithEq, fix g hLocEq_13, ← self, eqv g X hX, mvPolynomialInl, boxMidEqL, boxMidEqL x] at proj
  exact sumA3 eqv (fun g E hE => by rw [smul_comm, locE g hE.1])
    (indepIff.2 ⟨hX, hX', (hi'.mono smInjSm smInj).symm⟩) proj
end APF.ResGeo.InjNat
end
end

/- P.M78143 -/
/- 在轨道作用下分拆数据，控制距离和维数。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {Γ Δ Θ : Type}
/-- 用外延性验证DetBy。 -/
theorem zAux {Γ' : Type} {A : MSS → Γ} {B : MSS → Δ} {Z : MSS → Γ'} (hA : DetBy A Z) (hB : DetBy B Z) :
    DetBy (pairV A B) Z := fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem submMatrixMonoEq {K : Type} [Field K] {W : GsGeo K} [W.IsDense] {A : MSS → Γ} {B : MSS → Δ} {Z : MSS → Θ}
    (hA : Indep A (pairV B Z)) (hB : Indep B Z) {a b y d : W.M.F} (sumLeMul : IsPolar a) (fa : StabFix A a) (nb : IsPolar b)
    (fb : StabFix B b) (xEqZero : StabFix Z y) (fd : StabFix Z d) : (APF.RMA.box (((APF.RMA.box (a) (b)))) (((APF.RMA.box (y) (d))))) = (APF.RMA.box (((APF.RMA.box (a) (y)))) (((APF.RMA.box (b) (d))))) := by
  have modelAux_50 : StabFix (pairV B Z) b := fb.mono smInj
  have closeA : StabFix (pairV B Z) y := xEqZero.mono smInj2
  have hFiniteDimensionalEq_3 : StabFix (pairV B Z) d := fd.mono smInj2
  rw [← (dist3 hA sumLeMul fa modelAux_50 (smMatGt closeA hFiniteDimensionalEq_3)).2, ← (dist3 hA sumLeMul fa closeA (smMatGt modelAux_50 hFiniteDimensionalEq_3)).2,
    boxMidEqL y ((APF.RMA.box (b) (d))), ← (dist3 hB nb fb fd xEqZero).2, boxMidEqL d]
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η}
  {j : ℕ} {E₁ E₂ : MSS → ZMod (p ^ n)}
/-- 由APF.RMA.box构造poly2。 -/
abbrev poly2 (T : TowerConstsAux W n lam η) (j : ℕ) (E₁ E₂ : MSS → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  (APF.RMA.box (T.q j (isHomMap E₁ E₂ s)) (hiN η lam • T.G j E₂))
omit [Fact p.Prime] in
/-- 由hi.mvPDvdEval推出LocU等条件同时成立。 -/
theorem indepAux_22 {Z : MSS → Θ} (h₁ : LocU E₁) (hi : Indep E₁ (pairV E₂ Z)) (s : ℤ) :
    LocU (isHomMap E₁ E₂ s) ∧ Indep (isHomMap E₁ E₂ s) (pairV E₂ Z) :=
  hi.mvPDvdEval h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)
/-- 由h₁推出LocU。 -/
theorem shiftMod (h : LocU (pairV E₁ E₂)) (s : ℤ) : LocU (pairV (isHomMap E₁ E₂ s) E₂) := by
  obtain ⟨h₁, h₂, hi⟩ := indepIff.1 h
  obtain ⟨u, i⟩ := indepAux_22 h₁ (hi.mono smInjSm (zAux smInjSm smInjSm)) s
  exact indepIff.2 ⟨u, h₂, i.mono smInjSm smInj⟩
/-- 化简后证明IsPolar等条件同时成立。 -/
theorem matrixCondPoly (hj : j < n) (h : LocU (pairV E₁ E₂)) (s : ℤ) :
    IsPolar (poly2 T j E₁ E₂ s) ∧ StabFix (pairV E₁ E₂) (poly2 T j E₁ E₂ s) := by
  obtain ⟨u, h₂, i⟩ := indepIff.1 (shiftMod h s)
  have algMap5 := (T.hLt2 j hj).eqv.evalEqU u
  have sg16 := smMat7 ((T.eqvReflMat j hj.le).eqv.evalEqU h₂) (hiN η lam)
  refine ⟨(polyIffMat i ((T.hLt2 j hj).isCentered _ u) algMap5 sg16).2 (((T.eqvReflMat j hj.le).isCentered _ h₂).smul _),
    smMatGt (algMap5.mono fun _ _ e => ?_) (sg16.mono smInj2)⟩
  simp only [isHomMap, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (MSS → ZMod q) → W.M.F} {X : MSS → ZMod q} {Z : MSS → Θ}
/-- 取rkBd为(x.val : ZMod (p ^ n))。 -/
abbrev rkBd (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))
/-- 逐点验证距离的上界。 -/
theorem distLeAdd_30 (hj : j < n) (h : LeShift T j δ yo) (hX : LocU X) (hi : Indep X Z) {E : MSS → ZMod (p ^ n)} (hE : LocU E)
    (evenFm : DetBy E Z) (h₁ : LocU E₁) (h₂ : LocU E₂) (i₁ : Indep E₁ (pairV E₂ (pairV X Z))) (i₂ : Indep E₂ (pairV X Z))
    {g : MixRen} (g₁ : moveVar g E₁ = fun ω => E₁ ω + rkBd p n (X ω)) (g₂ : moveVar g E₂ = fun ω => E₂ ω + E ω)
    (dualNumberModel_2 : moveVar g (pairV X Z) = pairV X Z) (s : ℤ) (f : Θ → ℤ) {τ κ : ℝ}
    (wrap : eventProb (fun ω => rkBd p n (X ω) + s * E ω ≠ rkBd p n (mvPPoly2 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ τ → dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • ((APF.RMA.box (poly2 T j E₁ E₂ s) (((APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) (hiN η lam • T.G j E)))))))
      ((APF.RMA.box (poly2 T j E₁ E₂ s) (((APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) (hiN η lam • T.G j E)))))) ≤ δ + κ := by
  obtain ⟨hV, -⟩ := indepGt_7 hX hi f
  obtain ⟨hL, iL⟩ := indepAux_22 h₁ i₁ s
  set V := mvPPoly2 X fun ω => f (Z ω)
  have fVA : DetBy V (pairV X Z) := injGt f
  have hAdjoinEq : DetBy E (pairV X Z) := fun _ _ e => evenFm _ _ (Prod.mk.inj e).2
  have iVCore : Indep (isHomMap E₁ E₂ s) V := iL.mono smInjSm fun _ _ e => fVA _ _ (Prod.mk.inj e).2
  have q := T.hLt2 j hj
  have G := T.eqvReflMat j hj.le
  have xEqZero : StabFix (pairV X Z) (yo V) := (h.eqv.evalEqU hV).mono fVA
  have fd : StabFix (pairV X Z) (hiN η lam • T.G j E) := smMat7 ((G.eqv.evalEqU hE).mono hAdjoinEq) _
  have flat := (T.hLe_15 j hj.le).smul (hiN η lam) E₂ E (indepIff.2 ⟨h₂, hE, i₂.mono smInjSm hAdjoinEq⟩)
  rw [submMatrixMonoEq iL i₂ (q.isCentered _ hL) (q.eqv.evalEqU hL) ((G.isCentered _ h₂).smul _) (smMat7 (G.eqv.evalEqU h₂) _) xEqZero fd,
    isoWithEq, isoWithEq, isoWithEq, xEqZero g dualNumberModel_2, fd g dualNumberModel_2, q.eqv g _ hL, smul_comm g, G.eqv g _ h₂, g₂, flat]
  refine (distBd _ _ _ _).trans ?_
  have shift := h.degEv V hV _ hL iVCore
  have hL' : LocU fun ω => isHomMap E₁ E₂ s ω + rkBd p n (V ω) := (iVCore.mvPDvdEval hL fun c => Equiv.addRight (rkBd p n c)).1
  have opTgt := mod _ _ (hL.locA g) hL' (le_of_eq_of_le (congrArg eventProb (funext fun ω => ?_)) wrap)
  · have triA := distBd (T.q j (moveVar g (isHomMap E₁ E₂ s))) (yo V) (T.q j fun ω => isHomMap E₁ E₂ s ω + rkBd p n (V ω)) (yo V)
    rw [dist_self] at triA ⊢
    linarith [dist_triangle ((APF.RMA.box (T.q j (moveVar g (isHomMap E₁ E₂ s))) (yo V)))
      ((APF.RMA.box ((T.q j fun ω => isHomMap E₁ E₂ s ω + rkBd p n (V ω))) (yo V))) ((APF.RMA.box (T.q j (isHomMap E₁ E₂ s)) (yo V)))]
  · have e₁ : E₁ (g.1.symm ω) = E₁ ω + rkBd p n (X ω) := congrFun g₁ ω
    have e₂ : E₂ (g.1.symm ω) = E₂ ω + E ω := congrFun g₂ ω
    have e : moveVar g (isHomMap E₁ E₂ s) ω = isHomMap E₁ E₂ s ω + (rkBd p n (X ω) + s * E ω) := by
      simp only [isHomMap, Function.comp, e₁, e₂]
      ring
    rw [e, ne_eq, add_right_inj]
omit [NeZero q] in
/-- 逐点验证距离的上界。 -/
theorem distBound_181 (hj : j < n) (h₁ : LocU E₁) (h₂ : LocU E₂) (i₁ : Indep E₁ (pairV E₂ (pairV X Z)))
    (i₂ : Indep E₂ (pairV X Z)) {g : MixRen} (g₁ : moveVar g E₁ = fun ω => E₁ ω + rkBd p n (X ω)) (mvPolynomialInl : moveVar g X = X)
    {u : W.M.F} (hu : StabFix (pairV X Z) u) :
    dist ((APF.RMA.box (T.q j (fun ω => E₁ ω + rkBd p n (X ω))) (stabProj X u))) ((APF.RMA.box (T.q j E₁) (stabProj X u))) ≤
      dist (g • ((APF.RMA.box (poly2 T j E₁ E₂ 0) (u)))) ((APF.RMA.box (poly2 T j E₁ E₂ 0) (u))) := by
  have q := T.hLt2 j hj
  have G := T.eqvReflMat j hj.le
  have sg16 : StabFix E₂ (hiN η lam • T.G j E₂) := smMat7 (G.eqv.evalEqU h₂) _
  have zero : isHomMap E₁ E₂ 0 = E₁ := funext fun ω => by simp [isHomMap]
  have hLocEqAdd_4 : moveVar g (pairV E₁ X) = pairV (fun ω => E₁ ω + rkBd p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun mvPolynomialInl ω)
  have proj := distBound_70 (g := g) (Z := pairV E₁ X) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ (congrArg _ e₂.symm)))) e₂) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg₂ _ e₁ (congrArg _ e₂)) e₂) ((APF.RMA.box (poly2 T j E₁ E₂ 0) (u)))
  refine le_of_eq_of_le ?_ proj
  rw [poly2, zero, ← (dist3 i₁ (q.isCentered _ h₁) (q.eqv.evalEqU h₁) (sg16.mono smInj) (hu.mono smInj2)).2,
    boxMonoEq i₁ i₂ smInj (q.isCentered _ h₁) (q.eqv.evalEqU h₁) ((G.isCentered _ h₂).smul _) sg16 hu, isoWithEq, q.eqv g _ h₁, g₁,
    smMat11 X u g mvPolynomialInl]
/-- 由线性关系推出IndepDist。 -/
theorem finrankBoundLoc (hj : j < n) (h : LeShift T j δ yo) (hX : LocU X) (hi : Indep X Z) {ε : Θ → ZMod (p ^ n)}
    (hE : LocU fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → Θ → ℤ) {y : W.M.F}
    {L : LatticeEvaluation W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i) {ϑ R τ τ' κ D : ℝ}
    {u : W.M.F} (hu : StabFix (pairV X Z) u)
    (hs : LowAct L ν ϑ R τ D (pairV X Z) (fun i => (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) (y))) u)
    (hy : dist y (hiN η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, LocU (pairV E₁ E₂) → dist (poly2 T j E₁ E₂ s) ((poly2 T j E₁ E₂ s).truncate a) ≤ τ)
    (evalEqMap : ∀ E₁ E₂, LocU (pairV E₁ E₂) → ∃ χ : L2F L.S, StepH χ R ∧ L.stepSub_2 χ ≠ ∞ ∧ ϑ * (L.stepSub_2 χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.evalEq_14 (s : AlgebraicClosure (ZMod p)) χ) (poly2 T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, eventProb (fun ω => rkBd p n (X ω) + c i * ε (Z ω) ≠ rkBd p n (mvPPoly2 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ τ' → dist (T.q j L) (T.q j L') ≤ κ)
    (X' : MSS → ZMod q) (hX' : LocU X') :
    IndepDist (δ + κ + 4 * τ + D) (T.q j) X' (rkBd p n) (locA3 X (stabProj X u) X') := by
  obtain ⟨E₂, h₂, i₂⟩ := isRatLeSqrt (ZMod (p ^ n)) (hX.1.evalEqZero hi.2.1)
  obtain ⟨E₁, h₁, i₁⟩ := isRatLeSqrt (ZMod (p ^ n)) (h₂.1.evalEqZero i₂.2.1)
  have h₁₂ : LocU (pairV E₁ E₂) := indepIff.2 ⟨h₁, h₂, i₁.mono smInjSm smInj⟩
  have i₁₂ := (i₁.elimA i₂).1
  obtain ⟨g, inlAux_2, dualNumberModel_2⟩ := locE5 h₁₂ i₁₂ fun z => Equiv.addRight (rkBd p n z.1, ε z.2)
  have g₁ : moveVar g E₁ = fun ω => E₁ ω + rkBd p n (X ω) := congrArg (Prod.fst ∘ ·) inlAux_2
  have g₂ : moveVar g E₂ = fun ω => E₂ ω + ε (Z ω) := congrArg (Prod.snd ∘ ·) inlAux_2
  obtain ⟨χ, range, fin, dg, opTgt⟩ := evalEqMap E₁ E₂ h₁₂
  have exMatFull := hs (pairV E₁ E₂) (fun i => poly2 T j E₁ E₂ (c i)) (fun i => (poly2 T j E₁ E₂ (c i)).truncate a)
    (poly2 T j E₁ E₂ 0) χ g (δ + κ + 4 * τ) h₁₂ i₁₂ (fun i => ⟨(matrixCondPoly hj h₁₂ _).1, (matrixCondPoly hj h₁₂ _).2,
      (stepH2 a _).mono ha, dist_comm _ _ |>.trans_le (clip E₁ E₂ _ h₁₂)⟩) (matrixCondPoly hj h₁₂ 0).1
    (matrixCondPoly hj h₁₂ 0).2 range fin dg (fun i => hν i ▸ opTgt (c i)) (by simpa using opTgt 0) fun i => by
      set v := yo (mvPPoly2 X fun ω => f i (Z ω))
      have inner := distBd v y v (hiN η lam • T.G j fun ω => ε (Z ω))
      have dualNum2 := distBd ((poly2 T j E₁ E₂ (c i)).truncate a) ((APF.RMA.box (v) (y))) (poly2 T j E₁ E₂ (c i))
        ((APF.RMA.box (v) (hiN η lam • T.G j fun ω => ε (Z ω))))
      rw [dist_self] at inner
      rw [dist_comm (L2F.truncate _ _)] at dualNum2
      linarith [distBound_51 g ((APF.RMA.box ((poly2 T j E₁ E₂ (c i)).truncate a) (((APF.RMA.box (v) (y))))))
        ((APF.RMA.box (poly2 T j E₁ E₂ (c i)) (((APF.RMA.box (v) (hiN η lam • T.G j fun ω => ε (Z ω))))))), clip E₁ E₂ (c i) h₁₂,
        distLeAdd_30 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂ dualNumberModel_2 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := eqvEqY hX (smMat11 X u)
  refine hiHX (T.hLt2 j hj).eqv eqv (E := E₁) (X := X) (indepIff.2 ⟨h₁, hX, i₁.mono smInjSm
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩) ?_ X' hX'
  rw [self]
  exact (distBound_181 hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) dualNumberModel_2) hu).trans exMatFull
end APF.ResGeo.InjNat
end
end
