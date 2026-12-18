import Conjectures.Goldbach.AlreadFieldsDiscriminant.Ultralimits2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.UltralimitSequences2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.TowerStepDistances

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

/- P.M45997 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由S.X构造valLePow3。 -/
abbrev valLePow3 : LocalGeometry R where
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
  clip := S.truncate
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
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 取sa3为ℕ → S.A.M.Sub Unit。 -/
abbrev sa3 : Type := ℕ → S.A.M.Sub Unit
/-- 由CRL.subGt推出所需的N存在。 -/
theorem subGt : ∃ (N : Type) (_ : CRL N), Nonempty (CRL.UFProd R.U (fun _ => S.A.M.Sub Unit) N) :=
  CRL.subGt R.U _ 1 fun _ => S.A.mass.le
/-- 取SubGtCarrier为S.subGt.choose。 -/
def SubGtCarrier : Type := S.subGt.choose
/-- 给出CRL的实例。 -/
instance : CRL S.SubGtCarrier := S.subGt.choose_spec.choose
/-- 由some构造hyperfilterNeMul。 -/
def hyperfilterNeMul : CRL.UFProd R.U (fun _ => S.A.M.Sub Unit) S.SubGtCarrier := S.subGt.choose_spec.choose_spec.some
/-- 取idlInc为S.hyperfilterNeMul.cls。 -/
abbrev idlInc : LatticeHom S.sa3 S.SubGtCarrier := S.hyperfilterNeMul.cls
/-- 由map_sup'推出并恒等式。 -/
theorem idealInc (T T' : S.sa3) : S.idlInc (T ⊔ T') = S.idlInc T ⊔ S.idlInc T' := S.idlInc.map_sup' _ _
/-- 由map_inf'推出交恒等式。 -/
theorem idealInc2 (T T' : S.sa3) : S.idlInc (T ⊓ T') = S.idlInc T ⊓ S.idlInc T' := S.idlInc.map_inf' _ _
/-- 由surj构造matAckMem。 -/
def matAckMem (T : S.SubGtCarrier) : S.sa3 := (S.hyperfilterNeMul.surj T).choose
/-- 由surj推出S.idlInc恒等式。 -/
theorem idealInclusionEqT (T : S.SubGtCarrier) : S.idlInc (S.matAckMem T) = T := (S.hyperfilterNeMul.surj T).choose_spec
/-- 由S.lam构造hySumMem。 -/
def hySumMem (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i
/-- 由mvPIffHyperfilter构造supId。 -/
def supId (x : S.X) : L2F S.SubGtCarrier := S.hyperfilterNeMul.mvPIffHyperfilter (S.hySumMem (S.rep x))
/-- 汇集word、deg等数据。 -/
structure mat24 (T : S.sa3) : Prop where
  word : ∀ i, S.A.StepGen (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)
/-- 由S.lam构造lamAbs。 -/
def lamAbs (T : S.sa3) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • L2F.ofLatEl (T i)).shift (-(⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ))
open Classical in
/-- 按条件分段定义isAlgIsRing。 -/
def isAlgIsRing (T : S.sa3) : S.X := if h : ∃ x : S.X, S.RepresentsFn (S.lamAbs T) x.1 then h.choose else 0
/-- 逐点定义rHEqSupp。 -/
def rHEqSupp (T : S.sa3) : ℝ := ultralimit R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)
/-- 取P₀为.inf (u₀ R)。 -/
abbrev P₀ (R : UFTopUnif) : valSr := .inf (u₀ R)
/-- 由S.valLePow3.limTop构造indepCond。 -/
def indepCond (x z : S.X) : ℝ := S.valLePow3.limTop (P₀ R) x (S.valLePow3.ν (P₀ R) z)
/-- 由S.rHEqSupp构造matrixPowerSeries。 -/
def matrixPowerSeries (z : S.X) (T : S.sa3) : ℝ := S.rHEqSupp T + S.indepCond (S.isAlgIsRing T) z
/-- 要求S.mat24等条件同时成立。 -/
def valPrimes (z : S.X) (T : S.sa3) : Prop := S.mat24 T ∧ S.matrixPowerSeries z T = 0
/-- 以求和定义withZeroMultiplicative。 -/
def withZeroMultiplicative (T T' : S.sa3) : ℝ :=
  ultralimit R.U fun i => (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)
/-- 以求和定义logRel。 -/
def logRel (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ valEqZero7 m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.realize ℓ U) ((S.A.pl ℓ).T.subA (φ * m.factorization ℓ) (S.A.realize ℓ U'))).toReal
/-- 逐点定义lengthA。 -/
def lengthA (u : ℕ → ℕ) (g : ℝ) (T T' : S.sa3) : ℝ :=
  ultralimit R.U fun i => S.logRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)
/-- 由Nat.Primes构造arithActionSubring。 -/
abbrev arithActionSubring : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit
/-- 汇集tm、opTgt等数据。 -/
structure SubalgebraMatrixTendstoLamData (T : S.sa3) (V : S.arithActionSubring) : Prop where
  tm : S.mat24 T
  opTgt : Tendsto (fun p : ℕ × Nat.Primes => RLat.rkDist (S.A.red p.2 (T p.1)) (V p)) R.filterPrimes (𝓝 0)
end IndepH
/-- 要求y.step的上界。 -/
def StepCond_4 {L : Type*} [CRL L] (y y' : L2F L) : Prop := ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a
end APF.Ultralimits
end
end

/- P.M82282 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.L2F
open RMA
variable {L : Type*} [CRL L] {T K : L} {x : L2F L} {c : ℝ}
/-- 化简后证明交的上界。 -/
private theorem stepBoundAux_41 (T K : L) {a b : ℝ} (h : b ≤ a) :
    (ofLatEl T).step a ⊓ (ofLatEl K).step b ≤ (ofLatEl (T ⊔ K)).step a ⊓ (ofLatEl (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((ofLatEl T).anti h)).trans ?_)
  · simp only [stepEqBot2]
    split_ifs <;> simp
  · simp only [stepEqBot2]
    split_ifs <;> simp
/-- 改写后证明APF.RMA.box恒等式。 -/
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
/-- 化简后证明APF.totalRank为一。 -/
theorem oneEq_61 : APF.totalRank S.SubGtCarrier = 1 :=
  tendsto_nhds_unique S.hyperfilterNeMul.tendstoGtLam4 (by simpa only [TransIsLtOne.matE7] using tendsto_const_nhds)
/-- 改写后证明距离恒等式。 -/
private theorem distEq_160 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.hySumMem y i) (S.hySumMem y' i) = dist (y i) (y' i) / S.lam i := by
  rw [hySumMem, hySumMem, RMA.distE, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
/-- 整理多项式得RMA.cPair恒等式。 -/
private theorem matrixEq_551 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    RMA.cPair (S.hySumMem y i) (S.hySumMem y' i) = RMA.cPair (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [hySumMem, hySumMem, mat4, matE2, NNReal.coe_inv, NNReal.coe_natCast]
  ring
/-- 改写后证明S.hySumMem恒等式。 -/
private theorem lamEq_87 (y : ℕ → S.A.M.F) (i : ℕ) : (S.hySumMem y i).mom1 = (y i).mom1 / S.lam i := by
  rw [hySumMem, L2F.mul2, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
/-- 由线性关系推出S.hySumMem恒等式。 -/
private theorem stepEq_64 (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.hySumMem y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [hySumMem, L2F.stepBd ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
/-- 由线性关系推出L2F.FilterDist。 -/
private theorem lowIntFilterUpwards {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) ⌈(a : ℝ) * S.lam i⌉₊) :
    L2F.FilterDist R.U (S.hySumMem y) := by
  refine .lowInt (a + 1) ?_
  filter_upwards [h, S.lamBound_3] with i hi h₁
  refine ((hi.exComputableCase.smul _).mono ?_).lamE2
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith
/-- 化简后证明L2F.FilterDist。 -/
private theorem RepresentsFn.lamGt (h : S.RepresentsFn y x.1) : L2F.FilterDist R.U (S.hySumMem y) := by
  refine .rootFilter fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, lab⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.hySumMem y', lowIntFilterUpwards lab, ?_⟩
  simp only [distEq_160]
  exact (h.tendstoGtDist rep).eventually_le_const close
/-- 化简后证明L2F.FilterDist等条件同时成立。 -/
theorem RepresentsFn.supEqEq_11 (h : S.RepresentsFn y x.1) : L2F.FilterDist R.U (S.hySumMem y) ∧ S.hyperfilterNeMul.mvPIffHyperfilter (S.hySumMem y) = S.supId x := by
  refine ⟨h.lamGt, dist_eq_zero.1 ?_⟩
  have lim := S.hyperfilterNeMul.tendstoGtDist h.lamGt (RepresentsFn.lamGt (S.inlCondRep x))
  simp only [distEq_160] at lim
  exact (tendsto_nhds_unique lim (h.tendstoGtDist (S.inlCondRep x))).trans (dist_self _)
/-- 化简后证明S.supId。 -/
theorem supEq_8 : MetricSpaceMatrixSlData S.supId := by
  refine ⟨fun x z => ?_⟩
  have lim := S.hyperfilterNeMul.tendstoGtLim (RepresentsFn.lamGt (S.inlCondRep x)) (RepresentsFn.lamGt (S.inlCondRep z))
  simp only [matrixEq_551] at lim
  exact tendsto_nhds_unique lim (RepresentsFn.tendstoGtLim (S.inlCondRep x) (S.inlCondRep z))
/-- 化简后证明S.supId为零。 -/
theorem supEqEqZero (x : S.X) : (S.supId x).mom1 = 0 := by
  have lim := S.hyperfilterNeMul.tendstoGtLim2 (RepresentsFn.lamGt (S.inlCondRep x))
  simp only [lamEq_87] at lim
  exact tendsto_nhds_unique lim (S.inlCondRep x).1.mean.tendsto_div_nhds_zero
/-- 改写后证明Function.Injective。 -/
theorem injSup : Function.Injective S.supId := fun x z h =>
  dist_eq_zero.1 (by rw [← supEq_8.distEq_32, h, dist_self])
/-- 由2推出S.idlInc的上界。 -/
private theorem monotoneInc (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.idlInc T ≤ S.idlInc T' :=
  S.hyperfilterNeMul.clsIffTendsto.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (relEqZero hi).symm))
/-- 由线性关系推出S.idlInc的上界。 -/
theorem RepresentsFn.idealInclusionLeCls (h : S.RepresentsFn y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.idlInc (fun i => (y i).step (b i)) ≤ (S.supId x).step β := by
  rw [← h.supEqEq_11.2, S.hyperfilterNeMul.stepEqIio h.lamGt]
  refine le_iInf₂ fun c hc => monotoneInc ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.lamBound_3] with i hi h₁
  rw [stepEq_64 y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)
/-- 由线性关系推出S.supId的上界。 -/
theorem RepresentsFn.supEqLeIdealInclusion (h : S.RepresentsFn y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.supId x).step β ≤ S.idlInc fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.supEqEq_11.2, S.hyperfilterNeMul.stepEqIio h.lamGt]
  refine (iInf₂_le c hc').trans (monotoneInc ?_)
  filter_upwards [hb.eventually_le_const hc, S.lamBound_3] with i hi h₁
  rw [stepEq_64 y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)
/-- 由tendstoFilter推出乘积的上界。 -/
private theorem cLeLam_2 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.tendstoGtLam_3.atTop_mul_atTop₀ UFTopUnif.tendstoFilter).eventually_ge_atTop c
/-- 由线性关系推出所需的C存在。 -/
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
/-- 由AGG.smsSup推出S.mat24。 -/
theorem mat24.smEqTop (h : S.mat24 T) (h' : S.mat24 T') : S.mat24 (T ⊔ T') :=
  ⟨fun i => AGG.smsSup (h.word i) (h'.word i), (h.filterLeDeg h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (AGG.smsInf (h.word i) (h'.word i))))⟩
/-- 由AGG.smsInf推出S.mat24。 -/
theorem mat24.degLeN (h : S.mat24 T) (h' : S.mat24 T') : S.mat24 (T ⊓ T') :=
  ⟨fun i => AGG.smsInf (h.word i) (h'.word i), (h.filterLeDeg h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (AGG.smsSup (h.word i) (h'.word i))))⟩
/-- 由线性关系推出所需的C存在。 -/
private theorem mat24.filterLeLam (h : S.mat24 T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith
/-- 沿滤子验证Tendsto。 -/
theorem mat24.tendstoGtDeg (h : S.mat24 T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.rHEqSupp T)) := by
  obtain ⟨C, hC⟩ := h.filterLeLam
  refine tendstoTendstoGt R.U (C := C) ?_
  filter_upwards [hC, cLeLam_2 (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]
/-- 化简后证明BinFm.IntStep。 -/
private theorem ceilNonposOne (U : S.A.M.Sub Unit) : BinFm.IntStep (L2F.ofLatEl U) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by simp), L2F.stepEqBot3 U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [L2F.stepEqBot2, low, high]
/-- 由h₀推出属于Set.Icc。 -/
private theorem lamMemIcc (T : S.sa3) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ FMS.rank (T i) := CRL.padicNonneg (T i)
  have h₁ : FMS.rank (T i) ≤ 1 := (CRL.leTopNonnegLe (T i)).trans_eq (TransIsLtOne.matE7 S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩
/-- 由线性关系推出BinFm.IntStep。 -/
theorem supportMonomialLam (T : S.sa3) (i : ℕ) : BinFm.IntStep (S.lamAbs T i) (S.lam i) := by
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
/-- 整理多项式得S.lamAbs恒等式。 -/
private theorem fractEq_2 (T : S.sa3) (i : ℕ) : (S.lamAbs T i).mom1 = Int.fract (S.lam i * FMS.rank (T i)) := by
  rw [lamAbs, L2F.natAbsEqAdd, L2F.mul2, L2F.matIdEq, TransIsLtOne.matE7, Int.fract, FMS.subCardEq,
    NNReal.coe_natCast]
  ring
/-- 改写后证明S.d.D恒等式。 -/
private theorem lamEq_47 (T : S.sa3) (i : ℕ) : S.d.D (S.lamAbs T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [lamAbs, S.d.natAbsEqMul2, S.d.degE, NNReal.coe_natCast, mul_neg]
/-- 整理多项式得S.IntLog。 -/
private theorem mat24.wordSmul (h : S.mat24 T) : S.IntLog (S.lamAbs T) := by
  refine ⟨fun i => ((AGG.IsFinGenerated.adjTop (h.word i)).smul _).natAbsA _, ⟨S.lam, supportMonomialLam T, TransIsLtOne.lamEqFilter S⟩,
    TransIsLtOne.fEqFilter S (TransIsLtOne.tendstoGtLam_5 S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [fractEq_2, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.filterLeLam
    refine .of_bound C ?_
    filter_upwards [hC, TransIsLtOne.lamPos S] with i hi pos
    rw [lamEq_47, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)
/-- 改写后证明S.RepresentsFn。 -/
theorem mat24.inlCond_3 (h : S.mat24 T) : S.RepresentsFn (S.lamAbs T) (S.isAlgIsRing T).1 := by
  obtain ⟨w, hw⟩ := h.wordSmul.idealBd2 ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (supportMonomialLam T i).exComputableCase.filterLeB (Nat.cast_nonneg _) (TransIsLtOne.matE7 S.A).le⟩
  have bdd : w ∈ S.lam5 1 := ⟨_, hw, .of_forall fun i => by simpa using supportMonomialLam T i⟩
  have ex : ∃ x : S.X, S.RepresentsFn (S.lamAbs T) x.1 := ⟨⟨w, lam5.powDvdIdeal bdd⟩, hw⟩
  rw [isAlgIsRing, dite_eq_left ex]
  exact ex.choose_spec
/-- 由线性关系推出S.ht恒等式。 -/
theorem mat24.negCongrEq (h : S.mat24 T) : S.ht (S.lamAbs T) = -S.rHEqSupp T := by
  refine subEqZeroAbsNonposIffGt (h.tendstoGtDeg.neg.congr' ?_)
  filter_upwards [S.lamBound_3] with i h₁
  rw [lamEq_47, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]
/-- 由h.inlCond_3推出S.D的上界。 -/
theorem mat24.inlCondTransEqLe (h : S.mat24 T) : S.D (S.isAlgIsRing T) ≤ -S.rHEqSupp T := (S.csInfLeInlCondLe h.inlCond_3).trans_eq h.negCongrEq
/-- 逐点验证S.hySumMem恒等式。 -/
private theorem natAbsEq_27 (T : S.sa3) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.hySumMem (S.lamAbs T) i =
    (L2F.ofLatEl (T i)).shift (-(((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine L2F.ext (funext fun a => ?_)
  rw [stepEq_64 _ hi, lamAbs, L2F.natAbsEqStep, L2F.natAbsEqStep, L2F.stepBd ne, NNReal.coe_natCast]
  congr 1
  field_simp
/-- 清分母后证明Tendsto。 -/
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
/-- 改写后证明S.supId恒等式。 -/
theorem mat24.supEqEqIdealInclusion (h : S.mat24 T) : S.supId (S.isAlgIsRing T) = (L2F.ofLatEl (S.idlInc T)).negShift := by
  rw [← h.inlCond_3.supEqEq_11.2, S.hyperfilterNeMul.limsupMonoEq (S.lamBound_3.mono fun _ => natAbsEq_27 T),
    (S.hyperfilterNeMul.natAbsEq_18 (S.hyperfilterNeMul.cls3 T).1 (tendstoGtLam_29 T).neg).2, (S.hyperfilterNeMul.cls3 T).2, L2F.negShift,
    L2F.matIdEq]
/-- 改写后证明MetricCone.cPair恒等式。 -/
theorem mat24.matrixEq_370 (h : S.mat24 T) (x : S.X) : MetricCone.cPair (S.isAlgIsRing T) x = RMA.cPair (L2F.ofLatEl (S.idlInc T)) (S.supId x) := by
  rw [← supEq_8.cPair, h.supEqEqIdealInclusion, L2F.negShift, L2F.mat33, supEqEqZero, mul_zero, add_zero]
/-- 改写后证明距离的上界。 -/
theorem mat24.distLeIdealInclusion (h : S.mat24 T) (h' : S.mat24 T') : dist (S.isAlgIsRing T) (S.isAlgIsRing T') ^ 2 ≤ rkDist (S.idlInc T) (S.idlInc T') := by
  rw [← supEq_8.distEq_32, h.supEqEqIdealInclusion, h'.supEqEqIdealInclusion, ← L2F.dist19]
  exact pow_le_pow_left₀ dist_nonneg (L2F.distBd2 oneEq_61 _ _) 2
/-- 改写后证明APF.RMA.box恒等式。 -/
private theorem addEqNegAddRevEq {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 改写后证明box恒等式。 -/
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
/- 借助坐标重排研究随机变量的独立性。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.InfLeSupIsLat
open RMA
section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}
/-- 改写后证明属于Finset.Ioc。 -/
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
/-- 改写后证明属于Finset.Ioc。 -/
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
/-- 用归纳法证明属于Finset.Ioc。 -/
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
/-- 由线性关系推出属于Finset.Ioc。 -/
theorem iocEq_11 (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ (((APF.RMA.box (y) (y'))).step i) =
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
section BoundCond
variable {L : Type*} [CRL L] {y y' w w' : L2F L}
/-- 要求w.step恒等式。 -/
def Step5 (w y : L2F L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b
/-- 由inr推出StepCond_4。 -/
theorem Step5.stepCond_7 (h : Step5 w y) (h' : Step5 w' y') (hc : StepCond_4 y y') : StepCond_4 w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'
/-- 验证Step5。 -/
theorem Step5.natAbsA (h : Step5 w y) (c : ℝ) : Step5 (w.shift c) y := fun a => h (a - c)
/-- 改写后证明Step5。 -/
theorem stepCond_21 (y : L2F L) (a : ℝ≥0) : Step5 (y.truncate a) y := fun b => by
  rw [L2F.stepE]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]
/-- 改写后证明Step5。 -/
theorem stepCond_11 (y : L2F L) (t : ℝ≥0) : Step5 (t • y) y := fun b => by
  rw [L2F.arLeftMat, L2F.zEqCone, L2F.constEqBot]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]
/-- 改写后证明StepCond_4。 -/
theorem stepCond_14 {U U' : L} (h : U' ≤ U) : StepCond_4 (L2F.ofLatEl U) (L2F.ofLatEl U') := fun a b => by
  rw [L2F.stepEqBot2, L2F.stepEqBot2]
  split_ifs <;> simp [h]
end BoundCond
section Ultralimits
variable {A : AGG} (d : ArakDeg A) {y y' : A.M.F} {ρ ρ' : ℕ}
/-- 化简后证明d.D恒等式。 -/
private theorem iocEq_5 (xEqZero : A.IsFinGenerated y) (h : BinFm.IntStep y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.trivE, d.trivEqDeg] using d.ioc2 (AGG.CharZeroInj.triv A) xEqZero h
/-- 改写后证明d.D恒等式。 -/
theorem addBound_47 (xEqZero : A.IsFinGenerated y) (closeA : A.IsFinGenerated y') (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') :
    d.D ((APF.RMA.box (y) (y'))) = d.D y + d.D y' := by
  rw [iocEq_5 d (xEqZero.box closeA) (h.box h'), iocEq_5 d xEqZero h, iocEq_5 d closeA h', iocEq_11 h h' hc, neg_add]
/-- 由iocEq_11推出和式恒等式。 -/
theorem logBoundEq_4 (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.logBd16 ((APF.RMA.box (y) (y'))) z (ρ + ρ') r t = d.logBd16 y z ρ r t + d.logBd16 y' z ρ' r t :=
  iocEq_11 h h' hc fun U =>
    d.suppGtLog (AGG.sub37 z r) (mat110 t r) U - FMS.rank U * (z.mom1 * Real.log |(t : ℝ)|)
/-- 改写后证明A.scalarIm恒等式。 -/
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
/-- 整理多项式得d.primesLog恒等式。 -/
theorem primesLogEqDeg {U U' : A.M.Sub Unit} (h : A.StepGen U) (h' : A.StepGen U') (t : ℝ≥0) (c c' : ℝ) :
    d.primesLog ((t • L2F.ofLatEl U).shift c) ((t • L2F.ofLatEl U').shift c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U') := by
  have box : (APF.RMA.box ((t • L2F.ofLatEl U).shift c) ((t • L2F.ofLatEl U').shift c')) =
      (t • ((APF.RMA.box (L2F.ofLatEl (U ⊔ U')) (L2F.ofLatEl (U ⊓ U'))))).shift (c' + c) := by
    rw [L2F.natAbsE2, boxMidEqL, L2F.natAbsE2, boxMidEqL, L2F.natAbsE, ← boxE, L2F.iInfMonoEq]
  have chain := addBound_47 d (AGG.IsFinGenerated.adjTop (h.sup h')) (AGG.IsFinGenerated.adjTop (h.inf h')) (ceilNonposOne _) (ceilNonposOne _)
    (stepCond_14 inf_le_sup)
  simp only [ArakDeg.primesLog, box, d.natAbsEqMul2, chain, d.degE, AGG.scalarColumnImageEq_6, AGG.scalarColumnImageEq_5, scalarColumnImageEq_10,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring
/-- 由线性关系推出所需的w存在。 -/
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
end Ultralimits
end APF.Ultralimits.InfLeSupIsLat
end
end

/- P.M22195 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
/-- 由h.box推出BinFm.IntStep等条件同时成立。 -/
theorem iocEq_10 {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ')
    (hc : StepCond_4 y y') (φ : S.A.M.Sub Unit → ℝ) :
    BinFm.IntStep ((APF.RMA.box (y) (y'))) (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ (((APF.RMA.box (y) (y'))).step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) :=
  ⟨h.box h', InfLeSupIsLat.iocEq_11 h h' hc φ⟩
/-- 沿滤子验证S.ht恒等式。 -/
theorem RepresentsFn.addEq_210 (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) : S.ht (fun i => (APF.RMA.box (y i) (y' i))) = S.ht y + S.ht y' := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨ρ', lab', -⟩ := h'.1.range
  refine subEqZeroAbsNonposIffGt (((IntLog.tendstoBound_3 h.1).1.add (IntLog.tendstoBound_3 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsLat.addBound_47 S.d (h.1.fin i) (h'.1.fin i) (lab i) (lab' i) hi, add_div]
/-- 由线性关系推出所需的w存在。 -/
private theorem RepresentsFn.distBd29 (h : S.RepresentsFn y x.1) (a : ℕ) : ∃ w, S.RepresentsFn w (S.truncate a x).1 ∧
    (∀ i, BinFm.IntStep (w i) (2 * a * S.lam i)) ∧ ∀ i, InfLeSupIsLat.Step5 (w i) (y i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨v, hvAux, le, close, -⟩ := RepresentsFn.truncate h a
  choose w fin hD opTgt int steps using fun i => InfLeSupIsLat.distBd29 S.d (h.1.fin i) (lab i) (a * S.lam i)
  have isIntIff : ∀ i, BinFm.IntStep (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (OfBoundTransIsLittleO.cBound_12 hvAux fin isIntIff ?_ (TransIsLtOne.tendstoGtLam_5 S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, isIntIff, steps⟩
  · simpa only [Nat.cast_mul] using (TransIsLtOne.lamEqFilter S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).truncate (a * S.lam i)).negShift, close i, opTgt i]
  · filter_upwards [(IntLog.tendstoBound_3 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), TransIsLtOne.lamPos S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi
/-- 沿滤子验证Tendsto。 -/
private theorem tendstoGtLam_30 {w : ℕ → S.A.M.F} (h : S.RepresentsFn y x.1) (hw : S.RepresentsFn w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, BinFm.IntStep (y i) (ρ i)) (isIntIff : ∀ i, BinFm.IntStep (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.indepCond x z)) := by
  have ok : (P₀ R).SrLam R := valRingEqOne.1
  have lim := (S.infAux_3 ok).logBd16 x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, isIntIff i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.logPos_7] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm
/-- 借助单调性证明S.indepCond恒等式。 -/
private theorem addEq_452 (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.indepCond ((APF.Ultralimits.MetricCone.box (S.truncate a x) (S.truncate a x'))) (S.truncate a z) =
      S.indepCond (S.truncate a x) (S.truncate a z) + S.indepCond (S.truncate a x') (S.truncate a z) := by
  obtain ⟨v, hvAux, int, steps⟩ := h.distBd29 a
  obtain ⟨v', hv', isIntIff, steps'⟩ := h'.distBd29 a
  obtain ⟨w, hw, hDistBound_29, -⟩ := (S.inlCondRep z).distBd29 a
  have mulReal : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have fueterPolyaConjectureStatement := tendstoGtLam_30 (x := (APF.Ultralimits.MetricCone.box (S.truncate a x) (S.truncate a x'))) (hvAux.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (isIntIff i)) hDistBound_29 (fun i => le_of_eq (by ring)) mulReal
  refine tendsto_nhds_unique fueterPolyaConjectureStatement (((tendstoGtLam_30 hvAux hw int hDistBound_29 mulReal mulReal).add
    (tendstoGtLam_30 hv' hw isIntIff hDistBound_29 mulReal mulReal)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsLat.logBoundEq_4 S.d (int i) (isIntIff i) ((steps i).stepCond_7 (steps' i) hi), add_div]
/-- 由bGt推出S.indepCond恒等式。 -/
theorem RepresentsFn.addEq_196 (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) (z : S.X) : S.indepCond ((APF.Ultralimits.MetricCone.box (x) (x'))) z = S.indepCond x z + S.indepCond x' z := by
  have bGt := S.bGt (valRingEqOne (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.truncate a x) atTop (𝓝 x) := fun x =>
    (S.tendstoGtAtTop_11 x).comp tendsto_natCast_atTop_atTop
  have point := (bGt.continuousAux_27.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => (APF.Ultralimits.MetricCone.box (S.truncate a x) (S.truncate a x'))) atTop (𝓝 ((APF.Ultralimits.MetricCone.box (x) (x')))) :=
    (MetricCone.contGt.tendsto (x, x')).comp (f := fun a : ℕ => (S.truncate a x, S.truncate a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (bGt.tendstoGtLam_9 box point)
    (((bGt.tendstoGtLam_9 (clip x) point).add (bGt.tendstoGtLam_9 (clip x') point)).congr fun a =>
      (addEq_452 h h' hc z a).symm)
/-- 由tsum_nonneg推出对数非负。 -/
private theorem primesNonneg (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
/-- 由mono推出乘积至少为一。 -/
private theorem oneLeLam_4 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.lamBound_22.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2
/-- 由线性关系推出Tendsto。 -/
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
/-- 由线性关系推出T'非负。 -/
theorem mat24.valueNonneg_75 (h : S.mat24 T) (h' : S.mat24 T') : 0 ≤ S.withZeroMultiplicative T T' :=
  ge_of_tendsto (h.tendstoGtPrimes h') ((oneLeLam_4 (S := S)).mono fun _ one =>
    div_nonneg (primesNonneg _ _) (by linarith))
/-- 由线性关系推出Tendsto。 -/
private theorem mat24.tendstoGtLam_26 (h : S.mat24 T) (h' : S.mat24 T') :
    Tendsto (fun i => S.d.primesLog (S.lamAbs T i) (S.lamAbs T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.rHEqSupp (T ⊔ T') + S.rHEqSupp (T ⊓ T') - S.rHEqSupp T - S.rHEqSupp T' - S.withZeroMultiplicative T T')) := by
  refine ((((((h.smEqTop h').tendstoGtDeg.add (h.degLeN h').tendstoGtDeg).sub h.tendstoGtDeg).sub h'.tendstoGtDeg).sub
    (h.tendstoGtPrimes h'))).congr' ?_
  filter_upwards [S.lamBound_3] with i one
  rw [lamAbs, lamAbs, InfLeSupIsLat.primesLogEqDeg S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc,
    mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]
/-- 由stepCond_11推出StepCond_4。 -/
private theorem natAbsAux_12 (le : T' ≤ T) (i : ℕ) : StepCond_4 (S.lamAbs T i) (S.lamAbs T' i) :=
  ((InfLeSupIsLat.stepCond_11 _ _).natAbsA _).stepCond_7 ((InfLeSupIsLat.stepCond_11 _ _).natAbsA _) (InfLeSupIsLat.stepCond_14 (le i))
/-- 由线性关系推出和式的上界。 -/
theorem mat24.addBound_204 (h : S.mat24 T) (h' : S.mat24 T') (z : S.X) :
    S.matrixPowerSeries z T + S.matrixPowerSeries z T' + S.withZeroMultiplicative T T' ≤ S.matrixPowerSeries z (T ⊔ T') + S.matrixPowerSeries z (T ⊓ T') := by
  have col := depthLeE (c := 1) valRingEqOne.1 rfl (S.valLePow3.ν (P₀ R) z) h.inlCond_3 h'.inlCond_3
    (fun i => (one_mul (S.lam i)).symm ▸ supportMonomialLam T i) (fun i => (one_mul (S.lam i)).symm ▸ supportMonomialLam T' i)
    (.of_forall fun _ => le_rfl) (h.tendstoGtLam_26 h')
  rw [valRingEqOne.2, one_mul, h.supEqBoxEq h'] at col
  have chain := (h.smEqTop h').inlCond_3.addEq_196 (h.degLeN h').inlCond_3 (.of_forall (natAbsAux_12 inf_le_sup)) z
  change S.indepCond _ z + S.indepCond _ z - S.indepCond _ z ≤ _ at col
  simp only [matrixPowerSeries]
  linarith
/-- 改写后证明S.valLePow3.UFRep。 -/
theorem evalIff (S : IndepH R) : S.valLePow3.UFRep := by
  intro u u' ξ finIdx x z hu hu' e
  have size : R.logLeRk2 (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact valRingEqOne.2
  have mvP4 : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (valSr.inf u).SrLam R → (𝔡 : ℝ) = (valSr.inf u).depth R →
      (valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (ξ • z)) =
        S.infLog (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu hFractionalIdealDistinct_2 => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (hFractionalIdealDistinct_2 ▸ hu.2.2 u rfl)).ne'
    rw [S.valRingEq_3 (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) valRingEqOne.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← hFractionalIdealDistinct_2, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ,
      inv_mul_cancel_left₀ ne]
  lift (valSr.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 hFractionalIdealDistinct_2
  lift (valSr.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with liftValRing_2 liftValRing
  rw [hFractionalIdealDistinct_2, liftValRing]
  refine (mvP4 ξ 𝔡 hu hFractionalIdealDistinct_2).trans (Eq.trans ?_ (mvP4 finIdx liftValRing_2 hu' liftValRing).symm)
  rw [show ξ * 𝔡 = finIdx * liftValRing_2 by exact_mod_cast e]
end IndepH
end APF.Ultralimits
end
end

/- P.M10802 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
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
/-- 整理多项式得对数恒等式。 -/
private theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring
/-- 由sum_le_sum推出属于Real.log。 -/
private theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)
/-- 由mul_nonneg推出乘积非负。 -/
private theorem factorizationNonneg (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)
/-- 由sum_nonneg推出S.logRel非负。 -/
theorem valueNonneg_193 : 0 ≤ S.logRel m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
/-- 改写后证明S.logRel的上界。 -/
theorem logBound_177 (hφ : 0 ≤ φ) : S.logRel m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [logEq_13]
  exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'
/-- 化简后证明S.logRel的上界。 -/
theorem addBound_390 (hφ : 0 ≤ φ) : S.logRel m φ U hGt_10 ≤ S.logRel m φ U U' + S.logRel m φ U' hGt_10 := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10
/-- 化简后证明并的上界。 -/
theorem logBound_314 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') : S.logRel m φ (U ⊔ U') hGt_10 ≤
    S.logRel m φ U hGt_10 + S.logRel m φ U' hGt_10 + ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd76 ℓ S.d (factorizationNonneg hφ ℓ) h h' hGt_10
/-- 化简后证明交的上界。 -/
theorem logBound_276 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') : S.logRel m φ hGt_10 (U ⊓ U') ≤
    S.logRel m φ hGt_10 U + S.logRel m φ hGt_10 U' + ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd75 ℓ S.d (factorizationNonneg hφ ℓ) h h' hGt_10
/-- 改写后证明对数的上界。 -/
theorem logBound_330 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') :
    Real.log m * φ * rel U U' - S.logRel m φ U U' ≤ ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', logEq_13]
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.relLeAdd ℓ S.d (factorizationNonneg hφ ℓ) h h'
/-- 由mul_nonneg推出对数非负。 -/
private theorem logNonneg_37 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
/-- 由summGtLog3推出属于Real.log。 -/
theorem logLePrimes_2 (h : S.A.StepGen U) (h' : S.A.StepGen U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.locJoinDefect ℓ U U' ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  (AddNeTopLeAdd.summGtLog3 S.d h h').sum_le_tsum s fun ℓ _ => logNonneg_37 ℓ
/-- 改写后证明对数的上界。 -/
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
/-- 由mono推出乘积为正。 -/
private theorem lamPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.lamBound_22.mono fun _ h => mul_pos (zero_lt_one.trans_le h.1) (zero_lt_one.trans_le h.2)
/-- 由mul_nonneg推出乘积非负。 -/
private theorem lamNonneg_7 (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i := mul_nonneg hg (Nat.cast_nonneg _)
/-- 沿滤子验证a'的上界。 -/
private theorem aBound_8 {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' <| by
    filter_upwards [le, S.lamPos] with i hi pos using div_le_div_of_nonneg_right hi pos.le
/-- 清分母后证明Tendsto。 -/
private theorem tendstoGtLog3 (hu : (valSr.fin u).SrLam R) (g : ℝ) (T T' : S.sa3) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T'))) := by
  refine ((hu.tendstoGtLog.mul_const g).mul (S.hyperfilterNeMul.tendstoGtRel T T')).congr' ?_
  filter_upwards [S.lamBound_22] with i ⟨h₁, h₂⟩
  simp only [valSr.u]
  field_simp
/-- 沿滤子验证Tendsto。 -/
theorem tendstoGtLam_21 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' : S.sa3) : Tendsto
    (fun i => S.logRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.lengthA u g T T')) := by
  refine tendstoTendstoGt R.U (C := (valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T') + 1) ?_
  filter_upwards [(tendstoGtLog3 hu g T T').eventually_le_const (lt_add_one _), S.lamPos] with i hi pos
  rw [abs_of_nonneg (div_nonneg valueNonneg_193 pos.le)]
  exact (div_le_div_of_nonneg_right (logBound_177 (lamNonneg_7 hg i)) pos.le).trans hi
/-- 由aBound_8推出S.lengthA的上界。 -/
theorem finBd (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' : S.sa3) :
    S.lengthA u g T T' ≤ (valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T') :=
  aBound_8 (tendstoGtLam_21 hu hg T T') (tendstoGtLog3 hu g T T') (.of_forall fun i => logBound_177 (lamNonneg_7 hg i))
/-- 由aBound_8推出S.lengthA的上界。 -/
theorem tBound_2 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' T'' : S.sa3) :
    S.lengthA u g T T'' ≤ S.lengthA u g T T' + S.lengthA u g T' T'' :=
  aBound_8 (tendstoGtLam_21 hu hg T T'')
    (((tendstoGtLam_21 hu hg T T').add (tendstoGtLam_21 hu hg T' T'')).congr fun _ => (add_div _ _ _).symm)
    (.of_forall fun i => addBound_390 (lamNonneg_7 hg i))
/-- 由线性关系推出S.lengthA恒等式。 -/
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
/-- 改写后证明并的上界。 -/
theorem mat24.addBound_115 (h : S.mat24 T) (h' : S.mat24 T') (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V : S.sa3) :
    S.lengthA u g (T ⊔ T') V ≤ S.lengthA u g T V + S.lengthA u g T' V + S.withZeroMultiplicative T T' :=
  aBound_8 (tendstoGtLam_21 hu hg (T ⊔ T') V)
    ((((tendstoGtLam_21 hu hg T V).add (tendstoGtLam_21 hu hg T' V)).add (h.tendstoGtPrimes h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (logBound_314 (lamNonneg_7 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (logLePrimes_2 (h.word i) (h'.word i) _)))
/-- 改写后证明交的上界。 -/
theorem mat24.addBound_124 (h : S.mat24 T) (h' : S.mat24 T') (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V : S.sa3) :
    S.lengthA u g V (T ⊓ T') ≤ S.lengthA u g V T + S.lengthA u g V T' + S.withZeroMultiplicative T T' :=
  aBound_8 (tendstoGtLam_21 hu hg V (T ⊓ T'))
    ((((tendstoGtLam_21 hu hg V T).add (tendstoGtLam_21 hu hg V T')).add (h.tendstoGtPrimes h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (logBound_276 (lamNonneg_7 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (logLePrimes_2 (h.word i) (h'.word i) _)))
/-- 化简后证明和式的上界。 -/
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

/- P.M44660 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {V V' : S.arithActionSubring} {w : S.TorH}
/-- 由S.A.rank_red推出val恒等式。 -/
private theorem red9 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.rank_red P U
/-- 用外延性验证并的上界。 -/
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
/-- 由线性关系推出并的上界。 -/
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
/-- 借助单调性证明属于S.A.locJoinDefect。 -/
private theorem mat24.primesLePow (h : S.mat24 T) (h' : S.mat24 T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.locJoinDefect P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendstoGtPrimes h').eventually_le_const (lt_add_one _), TransIsLtOne.lamBound_3 S, TransIsLtOne.oneBound_6 R,
    R.hU S.lamLeExp, (R.hJA.mono_left R.hU).eventually_ge_atTop (S.withZeroMultiplicative T T' + 1)] with i hi one hJA range exists_ne_zero_ne_one s
  have lam : (S.lam i : ℝ) ≤ R.J i :=
    le_trans range ((Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.locJoinDefect P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.locJoinDefect P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.withZeroMultiplicative T T' + 1) * (S.lam i * R.J i) := (logLePrimes_2 (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJA (by norm_num)
/-- 由nonneg推出Tendsto。 -/
private theorem mat24.tendstoGtFilterPrimes_2 (h : S.mat24 T) (h' : S.mat24 T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.locJoinDefect p.2 (T p.1) (T' p.1)) R.filterPrimes (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.locJoinDefect P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.hJA.mono_left R.hU).comp R.tendstoFilterPrimes)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.powBoundAux_58 _ (.of_forall nonneg) (h.primesLePow h')) (tendsto_const_nhds.div_atTop top)
/-- 由线性关系推出并的上界。 -/
private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊔ a') (b ⊔ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), relLeAddLe2 a b a']
/-- 由线性关系推出交的上界。 -/
private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊓ a') (b ⊓ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), relLeAddLe a b a']
/-- 化简后证明T'。 -/
theorem SubalgebraMatrixTendstoLamData.smEqTop (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.smEqTop h'.tm, squeeze_zero (fun _ => valNonneg8 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.opTgt.add h'.opTgt))⟩
  exact (relBd4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (addBd39 _ _ _ _))
/-- 化简后证明T'。 -/
theorem SubalgebraMatrixTendstoLamData.degLeN (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.degLeN h'.tm, squeeze_zero (fun _ => valNonneg8 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.opTgt.add h'.opTgt))⟩
  exact (relBd4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (addBd31 _ _ _ _))
/-- 由tendstoGtTop8推出Tendsto。 -/
private theorem tendstoGtRed (T : S.sa3) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 (val (S.idlInc T))) :=
  ((S.hyperfilterNeMul.tendstoGtTop8 T).comp R.tendstoFilterPrimes).congr fun p => (red9 p.2 _).symm
/-- 由tendstoGtRed推出Tendsto。 -/
private theorem SubalgebraMatrixTendstoLamData.tendstoGtTop8 (h : S.SubalgebraMatrixTendstoLamData T V) : Tendsto (fun p => val (V p)) R.filterPrimes (𝓝 (val (S.idlInc T))) :=
  (tendstoGtRed T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => subBd _ _) h.opTgt)
/-- 化简后证明Tendsto。 -/
theorem SubalgebraMatrixTendstoLamData.tendstoGtRel (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.filterPrimes (𝓝 (rel (S.idlInc T) (S.idlInc T'))) := by
  simp only [relEqSub2, ← idealInc]
  exact (h.smEqTop h').tendstoGtTop8.sub h'.tendstoGtTop8
/-- 由eventually推出S.lam的上界。 -/
private theorem lamStrictBd : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
  R.tendstoFilterPrimes.eventually ((TransIsLtOne.tendstoGtLam_2 S).eventually_gt_atTop 0)
/-- 由congr'推出Tendsto。 -/
private theorem tendstoGtLam6 (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((TransIsLtOne.tendstoGtLam_2 S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)
/-- 沿滤子验证Tendsto。 -/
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
/-- 化简后证明Tendsto。 -/
private theorem KillingSm.tendstoGtRel_13 (lt : β < γ) (hT : S.idlInc T ≤ (S.supId x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.hyperfilterNeMul.clsIffTendsto.1 (hT.trans (RepresentsFn.supEqLeIdealInclusion hy (tendstoGtLam6 c) high))).comp R.tendstoFilterPrimes
  have second := SuccH.tendstoGtRel4 e ((tendstoGtLam6 c).comp R.tendstoFilterPrimes) hb low
  refine squeeze_zero (fun _ => relNonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (relBd2 _ _ _).trans (add_le_add (relBd5 (S.A.red p.2).mono (red9 p.2) _ _) le_rfl)
/-- 化简后证明Tendsto。 -/
private theorem KillingSm.tendstoGtRel_16 (lt : γ < β) (hT : (S.supId x).step γ ≤ S.idlInc T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := SuccH.tendstoGtRel4 (SuccH.symm e) hb ((tendstoGtLam6 γ).comp R.tendstoFilterPrimes) lt
  have second := (S.hyperfilterNeMul.clsIffTendsto.1 ((RepresentsFn.idealInclusionLeCls hy (tendstoGtLam6 γ) le_rfl).trans hT)).comp R.tendstoFilterPrimes
  refine squeeze_zero (fun _ => relNonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (relBd2 _ _ _).trans (add_le_add le_rfl (relBd5 (S.A.red p.2).mono (red9 p.2) _ _))
/-- 改写后证明val的上界。 -/
private theorem KillingSm.supEqLeG (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) : val ((S.supId x).step γ) ≤ G := by
  have lim := hG.add (h.tendstoGtRel_13 hb lt (S.idealInclusionEqT _).le)
  rw [add_zero] at lim
  rw [← S.idealInclusionEqT ((S.supId x).step γ)]
  refine le_of_tendsto_of_tendsto' (tendstoGtRed _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((subEqRel _ _).trans_le (sub_le_self _ (relNonneg _ _)))
/-- 改写后证明val的上界。 -/
private theorem KillingSm.gLeSupEq (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) : G ≤ val ((S.supId x).step γ) := by
  have lim := (tendstoGtRed (S.matAckMem ((S.supId x).step γ))).add (h.tendstoGtRel_16 hb lt (S.idealInclusionEqT _).ge)
  rw [add_zero, S.idealInclusionEqT] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((subEqRel _ _).trans_le (sub_le_self _ (relNonneg _ _)))
end PerfectOnePt
/-- 改写后证明和式的上界。 -/
private theorem relStrictBound {ε : ℝ} (h : rel (S.idlInc T) (S.idlInc T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.filterPrimes (𝓝 0)) :
    ∀ᶠ p in R.filterPrimes, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.hyperfilterNeMul.tendstoGtRel T T').comp R.tendstoFilterPrimes).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (relBd5 (S.A.red p.2).mono (red9 p.2) _ _) le_rfl).trans_lt hp
/-- 由线性关系推出step。 -/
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
/-- 用外延性验证乘积恒等式。 -/
private theorem stepEq_35 {L : Type*} [CRL L] {y : L2F L} {d t : ℝ} (pos : 0 < t)
    (law : y.rankMes = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gsReal (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← L2F.rankstep, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, gsReal]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]
/-- 沿滤子验证Continuous。 -/
theorem KillingSm.continuousGtSupEq (h : S.KillingSm x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.filterPrimes, (w p).rankMes = ProbabilityTheory.gaussianReal 0 (RMA.radius (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.supId x).step c) := by
  have ne : radius x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (gsReal (radius x)) := continuous_iff_continuousAt.2 fun c =>
    (CongrUnder.contAtGt2 ne c).comp (f := fun c => (radius x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.filterPrimes (𝓝 c) :=
    fun c => (tendstoGtLam6 c).comp R.tendstoFilterPrimes
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.filterPrimes (𝓝 (gsReal (radius x) c)) := fun c => by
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
