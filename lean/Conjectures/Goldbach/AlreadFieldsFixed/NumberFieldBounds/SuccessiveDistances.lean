import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ScaleBounds
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GaussianLimits4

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

/-! 比较相邻层上的距离，并说明不同尺度下单步估计的适用条件。 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 在闵可夫斯基空间中控制分母，并把数域次数和判别式的贡献分开估计。 -/

/- P.M65529 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA

section Defs
variable {K : Type} [Field K] {W : GsGeo K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (MSS → ZMod q) → W.M.F)

def mvPEqDet (X : MSS → ZMod q) (E : MSS → ZMod P) : W.M.F := (APF.RMA.box (ρ • yo (mvPPoly2 X fun ω => -lieLeNorm E ω)) (l • entF W X))
open Classical in
def submodZMod_17 (E : MSS → ZMod P) : W.M.F :=
  if h : ∃ X : MSS → ZMod q, LocU (pairV X E) then stabProj E (mvPEqDet l ρ yo h.choose E) else 0

variable {yo} (hy : Eqv yo) {X : MSS → ZMod q} {E : MSS → ZMod P}
theorem posGt_3 (hu : LocU (pairV X E)) : LocU (mvPPoly2 X fun ω => -lieLeNorm E ω) :=
  let ⟨hX, _, hi⟩ := indepIff.1 hu
  (indep7 hX hi (by (intro ω ω' h; simp only [lieLeNorm] at h ⊢; simp [h]))).1
include hy
theorem locEq_28 (hu : LocU (pairV X E)) (g : MixRen) : g • mvPEqDet l ρ yo X E = mvPEqDet l ρ yo (moveVar g X) (moveVar g E) := by
  rw [mvPEqDet, isoWithEq, smul_comm, hy g _ (posGt_3 hu), smul_comm, locE g (indepIff.1 hu).1.1]
  rfl
theorem submodMatrix_75 (hu : LocU (pairV X E)) : StabFix (pairV X E) (mvPEqDet l ρ yo X E) :=
  smMatGt (submodMatrix_33 hy (posGt_3 hu) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) ρ) (submodMatrix_33 eqvSm (indepIff.1 hu).1 (smInj _ _) l)
theorem submodZModEq_10 (hu : LocU (pairV X E)) : submodZMod_17 l ρ yo E = stabProj E (mvPEqDet l ρ yo X E) := by
  have ex : ∃ X : MSS → ZMod q, LocU (pairV X E) := ⟨X, hu⟩
  obtain ⟨g, hg⟩ := conj' ex.choose_spec.1 hu.1 (bothA ex.choose_spec hu)
  have mvPolynomialInl : moveVar g ex.choose = X := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have inlA2 : moveVar g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  rw [submodZMod_17, dite_eq_left ex, ← smMat11 E _ g inlA2, loc3, locEq_28 l ρ hy ex.choose_spec, mvPolynomialInl, inlA2]
theorem eqvSubmodZMod : Eqv (submodZMod_17 l ρ yo : (MSS → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := isRatLeSqrt (ZMod q) hE.1
  have hu := finLI hX hE hi
  rw [submodZModEq_10 l ρ hy hu, loc3, locEq_28 l ρ hy hu, submodZModEq_10 l ρ hy (X := moveVar g X) (E := moveVar g E) (hu.locA g)]
theorem submodZModEq_29 [W.IsDense] {Γ : Type} {Z : MSS → Γ} (hu : LocU (pairV X E)) (hi : Indep Z (pairV X E)) {a : W.M.F}
    (hN : IsPolar a) (ha : StabFix Z a) : (APF.RMA.box a (submodZMod_17 l ρ yo E)) = stabProj (pairV Z E) (APF.RMA.box a (mvPEqDet l ρ yo X E)) := by
  rw [distUEq hi (smInj2 _ _) hN ha (submodMatrix_75 l ρ hy hu), submodZModEq_10 l ρ hy hu]
end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (MSS → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : SubmodZModIndepLamData T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)
include hj hP hm

omit [W.IsDense] in
theorem distBound_253 {Δ : Type} {X : MSS → ZMod q} {A : MSS → Δ} {V : MSS → ℤ} {E : MSS → ZMod (p ^ n)} (hX : LocU X)
    (hi : Indep X A) (hV : DetBy V A) (hE : DetBy E A) (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (mvPPoly2 X fun ω => V ω - lieLeNorm E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (indep2 hi fun ω ω' e => by simp only [lieLeNorm, hV ω ω' e, hE ω ω' e]) fun ω => ⟨?_, ?_⟩
  · refine (pow_dvd_pow _ hj).trans ?_
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res, zMod13, sub_self]
  · have h₁ := neZeroSmLe E ω
    have h₂ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
    have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
    have h₄ : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(size ω).1, (size ω).2]

include hy
/-- 逐点验证模整数环的等式。 -/
theorem submodZModSubmod_3 : DistSm (ρ * δ) (submodZMod_17 l ρ yo : (MSS → ZMod (p ^ n)) → W.M.F) fun E => l • entF W E := fun E E₀ hu => by
  obtain ⟨sub14, eqvAux_53, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨X, eqv51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  obtain ⟨hIndep_11, hIndepEqElim⟩ := indep7 (V := lieLeNorm E₀) eqv51 iX (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  obtain ⟨eAux, hElim_2⟩ := shift sub14 hBddDeg2 (smInjSm E₀)
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 (V := fun ω => -lieLeNorm E ω) eqv51 iX (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  set E' := fun ω => E ω + E₀ ω with hEImpl
  have i₀ : Indep E₀ (pairV X E) := indep12 iX hBddDeg2
  have hIndepEq_153 : Indep (mvPPoly2 X (lieLeNorm E₀)) (pairV E' E₀) := indep2 hIndepEqElim (by rw [hEImpl]; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
  have i₁ : Indep E₀ (pairV (mvPPoly2 X (lieLeNorm E₀)) E') := indep12 hIndepEq_153 hElim_2
  have p₀ := finLI eqv51 sub14 (indep2 iX (smInj _ _))
  have p₁ := finLI hIndep_11 eAux (indep2 hIndepEq_153 (smInj _ _))
  have hLamEqSm := (matH (W := W) eqvAux_53.1).smul l
  have submoduleZMod_2 : StabFix E₀ (l • entF W E₀) := smMat7 (smMat3 eqvAux_53.1) l
  have part : DetBy (pairV E₀ E') (pairV E₀ E) ∧ DetBy (pairV E₀ E) (pairV E₀ E') := by
    refine ⟨by rw [hEImpl]; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]), fun ω ω' e => ?_⟩
    simp only [pairV, Prod.mk.injEq, hEImpl] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [boxMidEqL _ (l • entF W E₀), boxMidEqL _ (l • entF W E₀), submodZModEq_29 l ρ hy p₁ i₁ hLamEqSm submoduleZMod_2, submodZModEq_29 l ρ hy p₀ i₀ hLamEqSm submoduleZMod_2,
    projMonoEq part.1 part.2]
  refine (distBd12 _ _ _).trans ?_
  have merge : ∀ {Y : MSS → ZMod q} {L : MSS → ZMod (p ^ n)}, LocU (pairV Y L) → Indep E₀ (pairV Y L) →
      (APF.RMA.box (l • entF W E₀) (mvPEqDet l ρ yo Y L)) = (APF.RMA.box (ρ • yo (mvPPoly2 Y fun ω => -lieLeNorm L ω)) (l • entF W (pairV E₀ Y))) := fun {Y L} hY hi => by
    rw [mvPEqDet, indepGtEq hi hLamEqSm submoduleZMod_2 (submodMatrix_33 hy (posGt_3 hY) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) ρ)
      (submodMatrix_33 eqvSm (indepIff.1 hY).1 (smInj _ _) l), (entropyindep (indep2 hi (smInj _ _))).1,
      boxE]
  have statement_eq_proof_type : entF W (pairV E₀ (mvPPoly2 X (lieLeNorm E₀))) = entF W (pairV E₀ X) := by
    refine leBdEq (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) fun ω ω' e => ?_
    simp only [pairV, Prod.mk.injEq, mvPPoly2, lieLeNorm] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [merge p₁ i₁, merge p₀ i₀, statement_eq_proof_type]
  refine (distBd18 _ _ _).trans ?_
  rw [RMA.distE]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  have carry := distBound_253 hj hP hm (V := fun ω => lieLeNorm E ω + lieLeNorm E₀ ω) (E := E') hValEqValIff subtypeRange (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) (by rw [hEImpl]; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
    (fun ω => by simp [zMod13, hEImpl]) fun ω => by
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
      have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
      have h₂ : (lieLeNorm E₀ ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E₀ ω
      rw [Int.cast_add]
      constructor <;> linarith [neZeroSmLe E ω, neZeroSmLe E₀ ω]
  convert carry using 3
  -- 固定输入 ω，逐点比较两个函数。
  funext ω
  simp only [mvPPoly2]
  push_cast
  ring

/-- 以 2 * (ρ * δ) 为上界。 -/
theorem distLeMul_27 {E E' : MSS → ZMod (p ^ n)} (hu : LocU (pairV E E')) :
    dist (APF.RMA.box (ρ • hiN η lam • T.G j E') (submodZMod_17 l ρ yo (isHomMap E E' p))) (APF.RMA.box (ρ • hiN η lam • T.G j E') (submodZMod_17 l ρ yo E)) ≤
      2 * (ρ * δ) := by
  obtain ⟨sub14, eAux, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨X, eqv51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  have fL : DetBy (isHomMap E E' p) (pairV E E') := by unfold isHomMap; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])
  obtain ⟨affA, iL⟩ : LocU (isHomMap E E' p) ∧ Indep (isHomMap E E' p) E' := shift sub14 hBddDeg2 (by (intro ω ω' h; simp [h]))
  have i₀ : Indep E' (pairV X E) := indep12 iX hBddDeg2
  have i₁ : Indep E' (pairV X (isHomMap E E' p)) := indep12 (indep2 iX (zAux fL (smInj2 _ _))) iL
  have p₀ := finLI eqv51 sub14 (indep2 iX (smInj _ _))
  have p₁ := finLI eqv51 affA (indep2 iX fL)
  have eqvRefl := T.eqvReflMat j hj.le
  have real41 := ((eqvRefl.isCentered _ eAux).smul (hiN η lam)).smul ρ
  have sg16 : StabFix E' (ρ • hiN η lam • T.G j E') := smMat7 (submodMatrix_33 eqvRefl.eqv eAux (smInjSm _) _) ρ
  have part : DetBy (pairV E' E) (pairV E' (isHomMap E E' p)) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq, isHomMap] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [submodZModEq_29 l ρ hy p₁ i₁ real41 sg16, submodZModEq_29 l ρ hy p₀ i₀ real41 sg16,
    projMonoEq (Z := pairV E' (isHomMap E E' p)) (Z' := pairV E' E) (by unfold isHomMap; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) part]
  refine (distBd12 _ _ _).trans ?_
  have merge : ∀ {L : MSS → ZMod (p ^ n)}, LocU (pairV X L) → Indep E' (pairV X L) →
      (APF.RMA.box (ρ • hiN η lam • T.G j E') (mvPEqDet l ρ yo X L)) =
        (APF.RMA.box (ρ • (APF.RMA.box (yo (mvPPoly2 X fun ω => -lieLeNorm L ω)) (hiN η lam • T.G j E'))) (l • entF W X)) := fun {L} hL hi => by
    rw [mvPEqDet, (dist3 hi real41 sg16 (submodMatrix_33 hy (posGt_3 hL) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) ρ)
      (submodMatrix_33 eqvSm eqv51 (smInj _ _) l)).2, boxE, boxMidEqL (ρ • hiN η lam • T.G j E')]
  rw [merge p₁ i₁, merge p₀ i₀]
  refine (distBd18 _ _ _).trans ?_
  rw [RMA.distE, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 (V := fun ω => -lieLeNorm E ω) eqv51 iX (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  obtain ⟨lamSm, i₂⟩ := indep7 (V := fun ω => -(p * lieLeNorm E' ω)) hValEqValIff subtypeRange (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  have two := hP.two _ E' (finLI hValEqValIff eAux (indep2 subtypeRange (smInj2 _ _)))
  have carry := distBound_253 hj hP hm (V := fun ω => lieLeNorm E ω + p * lieLeNorm E' ω) (E := isHomMap E E' p) lamSm i₂ (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) fL
    (fun ω => by simp [zMod13, isHomMap]) fun ω => by
      have h₀ : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ h₀ n.le_succ
      have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
      have h₂ : (p : ℝ) * (lieLeNorm E' ω : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast qBd3 E' ω) (by positivity)
      have h₄ : 0 ≤ (p : ℝ) * (lieLeNorm E' ω : ℝ) := mul_nonneg (by positivity) (neZeroSmLe E' ω)
      push_cast
      constructor <;> linarith [neZeroSmLe E ω]
  rw [show (mvPPoly2 (mvPPoly2 (mvPPoly2 X fun ω => -lieLeNorm E ω) fun ω => -(p * lieLeNorm E' ω)) fun ω => lieLeNorm E ω + p * lieLeNorm E' ω - lieLeNorm (isHomMap E E' p) ω) =
    mvPPoly2 X fun ω => -lieLeNorm (isHomMap E E' p) ω from funext fun ω => by simp only [mvPPoly2]; push_cast; ring] at carry
  exact (dist_triangle _ _ _).trans ((add_le_add ((distBd18 _ _ _).trans carry) two).trans_eq (two_mul δ).symm)

end APF.ResGeo.ENNIsDns
end
end

/- P.M91534 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

/-- 逐点验证平方根的等式。 -/
theorem high {lam η : ℝ} {T : TowerConstsAux W n lam η} {yh : (MSS → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh) {c : ℝ≥0}
    (hc : lam ≤ c) {δ₁ δ₂ D ν : ℝ} (up : DistSm δ₁ yh fun E => lam.toNNReal • entF W E)
    (mapsToE : ∀ E E', LocU (pairV E E') → dist (APF.RMA.box (c • T.G j E') (yh (isHomMap E E' p))) (APF.RMA.box (c • T.G j E') (yh E)) ≤ δ₂)
    (hD : ∀ E E' : MSS → ZMod (p ^ n), LocU E → LocU E' → radius (APF.RMA.box (lam.toNNReal • entF W E) (c • T.G j E')) ≤ D)
    (hν : ∀ E, LocU E → radius (polyIff (yh E)) ≤ ν) :
    DistSm (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := fun E E₀ hu => by
  obtain ⟨sub14, eqvAux_53, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨schemeIdealSheafData_4, hZMod_27, hZMod_26⟩ := isRatLeSqrt (ZMod (p ^ n)) hu.1
  obtain ⟨E', eAux, hElim_2⟩ := isRatLeSqrt (ZMod (p ^ n)) (hu.1.evalEqZero hZMod_27.1)
  have i₀ : Indep E₀ schemeIdealSheafData_4 := (indep2 hZMod_26 (smInj2 _ _)).symm
  have fL : ∀ A B : MSS → ZMod (p ^ n), DetBy (isHomMap A B p) (pairV A B) := fun A B => by unfold isHomMap; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])
  obtain ⟨eA2, hIndepShift⟩ : LocU (isHomMap E₀ schemeIdealSheafData_4 p) ∧ Indep (isHomMap E₀ schemeIdealSheafData_4 p) schemeIdealSheafData_4 := shift eqvAux_53 i₀ (by (intro ω ω' h; simp [h]))
  set l := lam.toNNReal
  have eqvRefl := T.eqvReflMat j hj.le
  have real41 : ∀ {L}, LocU L → IsPolar (c • T.G j L) := fun hL => (eqvRefl.isCentered _ hL).smul c
  have sg16 : ∀ {L}, LocU L → StabFix L (c • T.G j L) := fun hL => submodMatrix_33 eqvRefl.eqv hL (smInjSm _) c
  have submoduleZMod_2 : StabFix (isHomMap E₀ schemeIdealSheafData_4 p) (l • entF W (isHomMap E₀ schemeIdealSheafData_4 p)) := smMat7 (smMat3 eA2.1) l
  set x := (APF.RMA.box (l • entF W (isHomMap E₀ schemeIdealSheafData_4 p)) (c • T.G j schemeIdealSheafData_4)) with hx
  have fx : StabFix (pairV E₀ schemeIdealSheafData_4) x := smMatGt (submoduleZMod_2.mono (fL _ _)) ((sg16 hZMod_27).mono (smInj2 _ _))
  have casesZero : IsPolar x := (polyIffMat hIndepShift ((matH eA2.1).smul l) submoduleZMod_2 (sg16 hZMod_27)).2 (real41 hZMod_27)
  have Gcd2 : stabProj E₀ x = l • T.f j E₀ := T.lam13 j hj c hc E₀ schemeIdealSheafData_4 (finLI eqvAux_53 hZMod_27 i₀)
  have step : ∀ {A A' : MSS → ZMod (p ^ n)}, LocU A → LocU A' → Indep A (pairV E₀ schemeIdealSheafData_4) →
      Indep A' (pairV (pairV A E₀) schemeIdealSheafData_4) →
      dist (stabProj (pairV E₀ A) (APF.RMA.box (APF.RMA.box (c • T.G j A') (yh A)) x)) (APF.RMA.box (yh A) (l • T.f j E₀)) ≤ √(2 * D * ν) ∧
      (APF.RMA.box (APF.RMA.box (c • T.G j A') (yh (isHomMap A A' p))) x) =
        (APF.RMA.box (APF.RMA.box (c • T.G j A') (c • T.G j schemeIdealSheafData_4)) (APF.RMA.box (yh (isHomMap A A' p)) (l • entF W (isHomMap E₀ schemeIdealSheafData_4 p)))) ∧
      LocU (pairV (isHomMap A A' p) (isHomMap E₀ schemeIdealSheafData_4 p)) := fun {A A'} powMemMem hNegNeZero iA hIndep7 => by
    have xEqZero : StabFix (pairV (pairV A E₀) schemeIdealSheafData_4) (yh A) := (hy.evalEqU powMemMem).mono (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
    have fx' : StabFix (pairV (pairV A E₀) schemeIdealSheafData_4) x := fx.mono (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
    obtain ⟨affA, iL⟩ : LocU (pairV (isHomMap A A' p) (isHomMap E₀ schemeIdealSheafData_4 p)) ∧ Indep (pairV (isHomMap A A' p) (isHomMap E₀ schemeIdealSheafData_4 p)) (pairV A' schemeIdealSheafData_4) :=
      shift (f := fun ω => (((p : ℤ) : ZMod (p ^ n)) * A' ω, ((p : ℤ) : ZMod (p ^ n)) * schemeIdealSheafData_4 ω))
        (finLI powMemMem eqvAux_53 (indep2 iA (smInj _ _))) (hIndep7.elimA (iA.elimA i₀).1).2 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
    refine ⟨?_, ?_, affA⟩
    · rw [← (dist3 hIndep7 (real41 hNegNeZero) (sg16 hNegNeZero) xEqZero fx').2,
        projMatEq hIndep7 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) (real41 hNegNeZero) (sg16 hNegNeZero) (smMatGt xEqZero fx'), boxMidEqL (yh A), boxMidEqL (yh A), ← Gcd2]
      have := distLeMul17 iA.symm (smInj _ _) (smInjSm A) fx (hy.evalEqU powMemMem) casesZero
        (Gcd2 ▸ ((T.eqvInd j hj).isCentered _ eqvAux_53).smul l) (hD _ _ eA2 hZMod_27) ((uId4 (hy.evalEqU powMemMem)).symm ▸ hν A powMemMem)
      rwa [uId4 (hy.evalEqU powMemMem)] at this
    · rw [hx, boxMidEqL (l • entF W _)]
      exact (dist2 iL.symm (real41 hNegNeZero) (real41 hZMod_27)
        ((polyIffMat (indep2 hIndep7 (smInj2 _ _)) (real41 hNegNeZero) (sg16 hNegNeZero) (sg16 hZMod_27)).2 (real41 hZMod_27))
        ((sg16 hNegNeZero).mono (smInj _ _)) ((sg16 hZMod_27).mono (smInj2 _ _))
        ((hy.evalEqU (indepIff.1 affA).1).mono (smInj _ _)) (submoduleZMod_2.mono (smInj2 _ _))).2.2
  have hIndepEq_15 : Indep E (pairV E₀ schemeIdealSheafData_4) := ((indep2 hZMod_26 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]) : DetBy (pairV E₀ E) (pairV E E₀))).elimA
    hBddDeg2.symm).1.symm.mono (smInjSm _) (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
  obtain ⟨powMemMem, iA⟩ := shift sub14 hIndepEq_15 (smInj _ _)
  obtain ⟨hNegNeZero, hIndep7⟩ := shift eAux hElim_2 (smInj2 _ _)
  obtain ⟨a₀, b₀, affA⟩ := step sub14 eAux hIndepEq_15 hElim_2
  obtain ⟨a₁, b₁, -⟩ := step powMemMem hNegNeZero iA (indep2 hIndep7 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])))
  have hIndepEq_35 := (distBd18 _ _ x).trans (mapsToE E E' (finLI sub14 eAux (indep2 hElim_2 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))).symm))
  have hIndepEq_41 := (distBd18 _ _ x).trans (mapsToE _ _ (finLI powMemMem hNegNeZero (indep2 hIndep7 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))).symm))
  have flat := T.hLe_15 j hj.le _ _ (finLI eAux hZMod_27 (indep2 hElim_2 (smInj2 _ _)))
  rw [b₀] at hIndepEq_35
  rw [b₁, ← boxE, flat, boxE, show isHomMap (fun ω => E ω + E₀ ω) (fun ω => E' ω + schemeIdealSheafData_4 ω) p =
    fun ω => isHomMap E E' p ω + isHomMap E₀ schemeIdealSheafData_4 p ω from funext fun ω => by simp only [isHomMap]; ring] at hIndepEq_41
  have mid := (distBd17 (APF.RMA.box (c • T.G j E') (c • T.G j schemeIdealSheafData_4)) _ _).trans (up _ _ affA)
  have exMatFull := (distBd12 (pairV E₀ E) _ _).trans ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_comm _ _).trans_le hIndepEq_41) mid) hIndepEq_35))
  have part : DetBy (pairV E₀ E) (pairV E₀ fun ω => E ω + E₀ ω) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [projMonoEq (Z' := pairV E₀ E) (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add a₁ exMatFull) a₀).trans_eq (by ring))

variable {s : Sc} {C₀ : ℕ} (h : PowSqLe s n C₀ p) {T : TowerConstsAux W n s.lam s.srMem} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (MSS → ZMod q) → W.M.F} (hS : sm7 T j δ yo) {ρ : ℝ≥0}
include h hS

/-- 逐步推得平方根的等式。 -/
theorem low (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : MSS → ZMod (p ^ n), LocU E → LocU E' → radius (APF.RMA.box (ρ • T.q j E) (s.lamE • entF W E')) ≤ D)
    (hν : ∀ E : MSS → ZMod (p ^ n), LocU E → radius (polyIff (submodZMod_17 s.lamE ρ yo E)) ≤ ν) :
    DistSm (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.lamE • T.G (j + 1) E) (submodZMod_17 s.lamE ρ yo) :=
    fun E' E hu => by
  obtain ⟨eAux, sub14, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨X, eqv51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  have hIndepEq_74 := finLI eqv51 sub14 (indep2 iX (smInj2 _ _))
  obtain ⟨B, hComapEqHB, iMemRules⟩ := isRatLeSqrt (ZMod (p ^ n)) (eAux.1.evalEqZero hIndepEq_74.1)
  have eqvRefl := T.hLt2 j hj
  have hValEqValIff := posGt_3 hIndepEq_74
  set arRoth := mvPPoly2 X fun ω => -lieLeNorm E ω with hAlgebraMapCoeff
  have fWImpl : DetBy arRoth (pairV X E) := by rw [hAlgebraMapCoeff]; (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])
  have step : ∀ {B₁ A : MSS → ZMod (p ^ n)}, LocU (pairV B₁ A) → Indep (pairV B₁ A) (pairV X E) →
      dist (stabProj (pairV A E) (APF.RMA.box (APF.RMA.box (ρ • T.q j B₁) (s.lamE • entF W fun ω => A ω + B₁ ω)) (mvPEqDet s.lamE ρ yo X E)))
        (APF.RMA.box (s.lamE • T.G (j + 1) A) (submodZMod_17 s.lamE ρ yo E)) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (APF.RMA.box (APF.RMA.box (ρ • T.q j B₁) (s.lamE • entF W fun ω => A ω + B₁ ω)) (mvPEqDet s.lamE ρ yo X E)) =
        (APF.RMA.box (ρ • (APF.RMA.box (T.q j B₁) (yo arRoth))) (s.lamE • entF W (pairV (fun ω => A ω + B₁ ω) X))) := fun {B₁ A} hProdEq_3 mvPolyAux_1032 => by
    obtain ⟨hIndepIff_23, powMemMem, i₁⟩ := indepIff.1 hProdEq_3
    obtain ⟨uS, algebraMapIdeal⟩ := shift powMemMem i₁.symm (smInjSm B₁)
    have instValSubrMax := (eqvRefl.isCentered _ hIndepIff_23).smul ρ
    have hLamEqSm := (matH (W := W) uS.1).smul s.lamE
    have algMap5 : StabFix (pairV B₁ A) (ρ • T.q j B₁) := submodMatrix_33 eqvRefl.eqv hIndepIff_23 (smInj _ _) ρ
    have submoduleZMod_2 : StabFix (pairV B₁ A) (s.lamE • entF W fun ω => A ω + B₁ ω) := submodMatrix_33 eqvSm uS (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) _
    have casesZero := (polyIffMat algebraMapIdeal.symm instValSubrMax (submodMatrix_33 eqvRefl.eqv hIndepIff_23 (smInjSm _) ρ) (smMat7 (smMat3 uS.1) s.lamE)).2 hLamEqSm
    constructor
    · have e := add17 (eqvSmul eqvRefl.eqv ρ) s.lamE (finLI powMemMem hIndepIff_23 i₁.symm)
      obtain ⟨n₄, rat4⟩ := T.hLamGt j hj ρ hρ A powMemMem
      have e' := submodZModEq_10 s.lamE ρ hS.eqv hIndepEq_74
      have := distLeMul17 mvPolyAux_1032 (smInj2 _ _) (smInj2 _ _) (smMatGt algMap5 submoduleZMod_2) (submodMatrix_75 s.lamE ρ hS.eqv hIndepEq_74) casesZero (e ▸ n₄)
        (hD _ _ hIndepIff_23 uS) (e' ▸ hν E sub14)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((distBd18 _ _ _).trans (Real.le_sqrt_of_sq_le rat4)))
    · rw [mvPEqDet, ← (dist2 mvPolyAux_1032 instValSubrMax hLamEqSm casesZero algMap5 submoduleZMod_2 (submodMatrix_33 hS.eqv hValEqValIff fWImpl ρ)
        (submodMatrix_33 eqvSm eqv51 (smInj _ _) _)).2.2, (entropyindep (mvPolyAux_1032.mono (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) (smInj _ _))).1, boxE,
        boxE]
  have i₀ : Indep (pairV B E') (pairV X E) := (iMemRules.elimA (iX.elimA hBddDeg2).2).1
  have u₀ := finLI hComapEqHB eAux (indep2 iMemRules (smInj _ _))
  obtain ⟨u₁, i₁⟩ : LocU (pairV (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (pairV (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω)) fun ω => E' ω + E ω) (pairV X E) :=
    shift (f := fun ω => (sm2 _ (lieLeNorm X) ω - E ω, E ω)) u₀ i₀ (by (intro ω ω' h; simp only [pairV, lieLeNorm, sm2, Prod.mk.injEq] at h ⊢; simp [h]))
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have statement_eq_proof_type : entF W (pairV (fun ω => (E' ω + E ω) + (B ω + (sm2 _ (lieLeNorm X) ω - E ω))) X) =
      entF W (pairV (fun ω => E' ω + B ω) X) := by
    refine leBdEq (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [pairV, Prod.mk.injEq, sm2, lieLeNorm] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : DetBy (pairV E' E) (pairV (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have hIndepEq_53 : Indep B arRoth := indep2 iMemRules (zA2 fWImpl (smInj2 _ _))
  have degEv := hS.degEv arRoth hValEqValIff B hComapEqHB hIndepEq_53
  have wrap := (smLePow eqv51 (V := fun ω => -lieLeNorm E ω) (indep2 iX (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))) (m := (p : ℝ) ^ n)
    fun ω => by simpa using qBd E ω).trans realAux_31
  have dq := opTgt h.powLamLe h.logBd27 eqvRefl.eqv (valIffComap.1 (T.diagonalLePow j hj)) (indepIff.1 u₁).1
    (shift (f := fun ω => ((arRoth ω).val : ZMod (p ^ n))) hComapEqHB hIndepEq_53 (by (intro ω ω' h; simp [h]))).1
    ((mesSmLe fun ω hNeA hw => hNeA (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, zMod13] at this
      rw [sm2, sub_eq_add_neg, ← this, lieLeNorm, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.ncardCard 3, h.ncardCard 4])))
  have exMatFull : dist (APF.RMA.box (ρ • (APF.RMA.box (T.q j (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω))) (yo arRoth)))
      (s.lamE • entF W (pairV (fun ω => E' ω + B ω) X)))
      (APF.RMA.box (ρ • (APF.RMA.box (T.q j B) (yo arRoth))) (s.lamE • entF W (pairV (fun ω => E' ω + B ω) X))) ≤ ρ * (δ + 1) := by
    refine (distBd18 _ _ _).trans ?_
    rw [RMA.distE]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((distBd18 _ _ _).trans dq) degEv).trans ?_)) ρ.coe_nonneg
    linarith [h.mulLeOne_3 h.lamBound_17.2]
  rw [b₀] at a₀
  rw [b₁, statement_eq_proof_type, projMonoEq (Z' := pairV E' E) (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((distBd12 _ _ _).trans exMatFull)) a₀).trans_eq (by ring))

/-- 以 ρ * (3 * δ + 1) 为上界。 -/
theorem distLeAdd_13 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : SubmodZModIndepLamData T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : MSS → ZMod q} {X' : MSS → ZMod q'} {E : MSS → ZMod (p ^ n)}
    (eqv51 : LocU X) (sub14 : LocU E) (hi : Indep X (pairV E X')) (hat : eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (stabProj X' (APF.RMA.box (ρ • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X'))))) (submodZMod_17 s.lamE ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 (V := lieLeNorm X') eqv51 hi (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  have hIndepEq_49 := finLI hValEqValIff sub14 (indep2 subtypeRange (smInj _ _))
  have xMembership_2 : DetBy X (pairV (mvPPoly2 X (lieLeNorm X')) X') := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq, mvPPoly2, lieLeNorm] at e
    simpa [e.2] using e.1
  rw [submodZModEq_10 s.lamE ρ hS.eqv hIndepEq_49, ← resEq subtypeRange (smInj _ _) (submodMatrix_75 s.lamE ρ hS.eqv hIndepEq_49),
    ← resEq subtypeRange (smInj2 _ _) (smMatGt (submodMatrix_33 hS.eqv eqv51 xMembership_2 ρ) (submodMatrix_33 eqvSm hValEqValIff (smInj _ _) _))]
  refine (distBd12 _ _ _).trans ((distBd18 _ _ _).trans ?_)
  rw [RMA.distE]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : MSS → ℤ := fun ω => if E ω = sm2 _ (lieLeNorm X') ω then lieLeNorm X' ω - lieLeNorm E ω else 0 with hV
  have fVA : DetBy V (pairV E X') := by rw [hV]; (intro ω ω' h; simp only [pairV, lieLeNorm, sm2, Prod.mk.injEq] at h ⊢; simp [h])
  have one := hP.one X V eqv51 (indep2 hi fVA) fun ω => by
    have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
    have h₂ := qBd3 X' ω
    have h₃ := neZeroSmLe E ω
    have h₄ := neZeroSmLe X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, zMod13, e, sm2, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := opTgt h.powLamLe hq hS.eqv hS.up (indep7 eqv51 hi fVA).1 (posGt_3 hIndepEq_49)
    ((mesSmLe fun ω hNeA e => hNeA (by simp only [mvPPoly2, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (mvPPoly2 (mvPPoly2 X (lieLeNorm X')) fun ω => -lieLeNorm E ω)) (yo (mvPPoly2 X V)),
    h.mulLeOne_3 h.lamBound_17.2]

end APF.ResGeo.ENNIsDns
end
end

/- P.M13212 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA

theorem conjHEEq_2 {K : Type} [Field K] {W : GsGeo K} {Γ : Type} [Fintype Γ] {x : (MSS → Γ) → W.M.F} (hx : Eqv x)
    {E E' : MSS → Γ} (hE : LocU E) (hEImpl : LocU E') : polyIff (x E) = polyIff (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 hEImpl.1 (bothA hE hEImpl)
  rw [← hx g E hE, (polyIffE g _).1]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowSqLe s n C₀ p)
  {T : TowerConstsAux W n s.lam s.srMem} {j : ℕ} (hj : j < n)
include h

omit [W.IsDense] in
theorem lamEqLeLam {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (s.lamE • entF W E) ≤ s.lam * s.t := by
  rw [val3, h.lamEqEqLam]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.hPowBd14])).2 h.lamStrictBd.le
  rw [radiusentropy hE.1, hE.H, ZMod.card]
  exact h.hLogLePow

include hj
omit [W.IsDense] in
theorem lamBound_19 {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (hiN s.srMem s.lam • T.G j E) ≤ 2 * s.lam * s.t := by
  rw [val3]
  refine mul_le_mul h.lamBound_17.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.hPowBd14])).2 (valNN _)
    (by linarith [h.lamStrictBd])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.hPowEqMul j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.expBd2, h.addBd6, h.hPowBd14]

omit [W.IsDense] in
theorem lamBd20 {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (T.q j E) ≤ 2 * s.lam * s.t := by
  refine (T.hLamBd j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.lamStrictBd]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.hPowBd14], by nlinarith [h.addBd6, h.hPowBd14]⟩

/-- 选取 yh 使 SubmodSubmodCondCond T j (5 * ε) yh。 -/
theorem eval8 {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * s.t) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (MSS → ZMod q) → W.M.F} {X : MSS → ZMod q} {X' : MSS → ZMod q'}
    (hS : sm7 T j δ yo) (hP : SubmodZModIndepLamData T j δ (2 * q') yo) (hu : LocU (pairV X X')) {E₀ : MSS → ZMod (p ^ n)}
    (eqvAux_53 : LocU E₀) (hSubmodDistinct_4 : eventProb (fun ω => E₀ ω ≠ sm2 _ (lieLeNorm X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (hvAux : radius (polyIff (stabProj X' (APF.RMA.box (ρ • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X')))))) ≤ δ) :
    ∃ yh, SubmodSubmodCondCond T j (5 * ε) yh ∧
      ∀ E, FilterPrimesPrimes s E (lieLeNorm X') → dist (stabProj X' (APF.RMA.box (ρ • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X'))))) (yh E) ≤ 5 * ε := by
  obtain ⟨eqv51, -, iX⟩ := indepIff.1 hu
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  have hLamBd4 : (1 : ℝ) ≤ ρ := hρ
  have hMulEqLeMulOfOneLeLeft : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) hLamBd4
  have algMap148 : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have hq0Aux : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * s.t := mul_nonneg h.lamStrictBd.le (by linarith [h.hPowBd14])
  have hlt' : s.lam * s.t ≤ ρ * (s.lam * s.t) := le_mul_of_one_le_left hlt hLamBd4
  have eqv : Eqv (submodZMod_17 s.lamE ρ yo : (MSS → ZMod (p ^ n)) → W.M.F) := eqvSubmodZMod s.lamE ρ hS.eqv
  have up := submodZModSubmod_3 hj hS.eqv hP (by linarith) s.lamE ρ
  obtain ⟨E₁, hSubmod_9, hIndepEq_15, hSubmod_16⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm X')) iX.symm (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) eqvAux_53
  replace hSubmod_16 := hSubmod_16.trans hSubmodDistinct_4
  have d₁ := distLeAdd_13 hj h hS (ρ := ρ) hq hP (by linarith [h.powBoundAux_87]) (by linarith) eqv51 hSubmod_9 hIndepEq_15.symm
    (hSubmod_16.trans (by linarith))
  have hν : ∀ E : MSS → ZMod (p ^ n), LocU E → radius (polyIff (submodZMod_17 s.lamE ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [conjHEEq_2 eqv hE hSubmod_9]
    refine (distBd16 _ _).trans ((add_le_add hvAux ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := low hj h hS realAux_31 hρ (D := 3 * ρ * s.lam * s.t) (fun E E' hE hEImpl => by
    refine (spanLeCard _ _).trans ?_
    rw [val3]
    linarith [lamEqLeLam (W := W) h hEImpl, mul_le_mul_of_nonneg_left (lamBd20 (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * hiN s.srMem s.lam)
    (h.lamBound_17.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) hLamBd4)) up
    (fun E E' hE => by simpa only [mul_smul] using distLeMul_27 hj hS.eqv hP (by linarith) s.lamE ρ hE)
    (D := 3 * ρ * s.lam * s.t) (fun E E' hE hEImpl => by
      refine (spanLeCard _ _).trans ?_
      rw [mul_smul, val3 ρ]
      linarith [show radius (s.lam.toNNReal • entF W E) ≤ _ from lamEqLeLam h hE,
        mul_le_mul_of_nonneg_left (lamBound_19 (T := T) h hj hEImpl) ρ.coe_nonneg]) hν
  refine ⟨submodZMod_17 s.lamE ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩,
    fun E hE => ?_⟩
  have d₂ := opTgt h.powLamLe h.logBd27 eqv up hSubmod_9 hE.1
    ((addBd5 hSubmod_16 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.mulLeOne_3 (ϱ := s.lamE) (by rw [h.lamEqEqLam]; linarith [h.lamStrictBd])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))

end APF.ResGeo.ENNIsDns
end
end

/- P.M74619 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowSqLe s n C₀ p)

omit [NeZero p] in
theorem add56 {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (MSS → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0)
    {E L : MSS → Γ} {Q : MSS → Δ} (hu : LocU (pairV E Q)) (hL : LocU L) (hi : Indep (pairV E Q) L) :
    stabProj L (APF.RMA.box (y (fun ω => E ω - L ω)) (l • entF W (pairV E Q))) = shiftProj W l y L := by
  obtain ⟨sub14, subalgebraAux_21, hESubtypeRange⟩ := indepIff.1 hu
  have logMvPoly : Indep Q (pairV E L) := (indep12 hi.symm hESubtypeRange).mono (smInjSm _) (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
  obtain ⟨uD, frameFrame⟩ := indepGt6 sub14 (indep3 hi (smInj _ _)) (smInjSm L)
  have xEqZero : StabFix (pairV E L) (y fun ω => E ω - L ω) := (hy.evalEqU uD).mono (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
  have evenFm : StabFix (pairV E L) (l • entF W E) := submodMatrix_33 eqvSm sub14 (smInj _ _) l
  have hMulLeQ := (matH (W := W) subalgebraAux_21.1).smul l
  have mvPolynomialEval_2 : StabFix Q (l • entF W Q) := smMat7 (smMat3 subalgebraAux_21.1) l
  rw [(entropyindep hESubtypeRange).1, boxE, boxMidEqL (l • entF W E), ← indepGtEq logMvPoly hMulLeQ mvPolynomialEval_2 xEqZero evenFm,
    projMatEq logMvPoly (smInj2 _ _) hMulLeQ mvPolynomialEval_2 (smMatGt xEqZero evenFm), add17 hy l (finLI hL uD frameFrame.symm)]
  simp

include h
omit [NeZero p] [W.IsDense] in
theorem zModE30 {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : MSS → ZMod q} {E : MSS → ZMod m}
    {Q : MSS → Fin (q / m)} (hX : Loc X) (hu : Loc (pairV E Q))
    (hpr : eventProb (fun ω => lieLeNorm X ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (entF W X) (entF W (pairV E Q)) ≤ 2 * zilberHeights s := by
  have back : DetBy (pairV E Q) fun ω => lieLeNorm E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have card2 : E ω = E ω' := by simpa [zMod13] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [lieLeNorm, card2, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext card2 (Fin.ext e)
  have univ6 : DetBy (fun ω => lieLeNorm E ω + m * (Q ω : ℕ)) (pairV E Q) := by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : MSS → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ :=
    fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [leBdEq (zInj X) (by (intro ω ω' h; simp only [lieLeNorm, Nat.cast_inj] at h ⊢; simp [h]) : DetBy (lieLeNorm X) X), leBdEq back univ6]
  refine distLeMul_14 h.powLamLe (hX.rootConjecture (by (intro ω ω' h; simp only [lieLeNorm, Nat.cast_inj] at h ⊢; simp [h]))) (hu.rootConjecture univ6) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (pairV E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m

/-- 选取 E₀ 使 FilterPrimesPrimes s E₀ (lieLeNorm X')。 -/
theorem maxIdealId2 {T : TowerConstsAux W n s.lam s.srMem} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (hLamBd4 : ρ ≤ s.lam)
    {X' : MSS → ZMod q} {V : MSS → ℤ} (hX : LocU X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (hmqAux : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : MSS → ZMod (p ^ n)} (eAux_3 : LocU X₀)
    (hSubmodDistinct_5 : eventProb (fun ω => X₀ ω ≠ sm2 _ (lieLeNorm X') ω) ≤ 2 * s.J⁻¹ ^ 5) (eA2 : LocU L₀)
    (hSmNe3 : eventProb (fun ω => L₀ ω ≠ sm2 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, FilterPrimesPrimes s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimes s E V →
      dist (stabProj V (APF.RMA.box (ρ • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V)))) (s.lamE • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  obtain ⟨L, affA, iL, idealA5⟩ := exSmZMod (V := sm2 (p ^ n) V) hi.symm (by (intro ω ω' h; simp only [sm2] at h ⊢; simp [h])) eA2
  obtain ⟨E₀, eqvAux_53, hSubmod_22, hSubmodDistinct_4⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm X')) iL.symm (by (intro ω ω' h; simp only [lieLeNorm, sm2] at h ⊢; simp [h])) eAux_3
  replace idealA5 := idealA5.trans hSmNe3
  replace hSubmodDistinct_4 := hSubmodDistinct_4.trans hSubmodDistinct_5
  refine ⟨E₀, ⟨eqvAux_53, hSubmodDistinct_4.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 hX iL.symm (smInj2 _ _)
  obtain ⟨E'', Q, hESubtypeRange_2, hESubtypeRange, split⟩ := fEqCoeff hle hValEqValIff subtypeRange
  replace split := split.trans (by exact_mod_cast realAux_31)
  have wrap := (smLePow hX hi hm).trans hmqAux
  have hIndepIffEq_10 := (indepIff.1 hESubtypeRange_2).1
  have uD := (indepGt6 hIndepIffEq_10 (hESubtypeRange.mono (smInj _ _) (smInj _ _)) (smInjSm L)).1
  have boundRange : eventProb (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (addBd5 (addBd10 hSubmodDistinct_4 idealA5) (addBd10 split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, sm2] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, zMod13] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have eqvRefl := T.hLt2 j hj
  have dq := opTgt h.powLamLe h.logBd27 eqvRefl.eqv (valIffComap.1 (T.diagonalLePow j hj)) eqvAux_53 uD boundRange
  have natStarEqGt := zModE30 (W := W) h hq hValEqValIff.1 hESubtypeRange_2.1 (split.trans (by linarith))
  have instLogDetMax := opTgt h.powLamLe h.logBd27 (T.eqvReflMat (j + 1) hj).eqv (oneSmulGe (T.diffHj (j + 1) hj)) affA hE.1
    ((addBd5 idealA5 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := (APF.RMA.box (ρ • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V))) with hu
  set u' := (APF.RMA.box (ρ • T.q j (fun ω => E'' ω - L ω)) (s.lamE • entF W (pairV E'' Q))) with hu'
  have e₁ : stabProj (pairV L V) u = stabProj V u := resEq hSubmod_22 (smInj2 _ _)
    (smMatGt (submodMatrix_33 eqvRefl.eqv eqvAux_53 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) ρ) (submodMatrix_33 eqvSm hValEqValIff (by (intro ω ω' h; simp only [pairV, mvPPoly2, Prod.mk.injEq] at h ⊢; simp [h])) _))
  have e₂ : stabProj (pairV L V) u' = stabProj L u' := resEq hESubtypeRange (smInj _ _)
    (smMatGt (submodMatrix_33 eqvRefl.eqv uD (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) ρ) (submodMatrix_33 eqvSm hESubtypeRange_2 (smInj _ _) _))
  have e₃ : stabProj L u' = shiftProj W s.lamE (fun E' => ρ • T.q j E') L :=
    add56 (eqvSmul eqvRefl.eqv ρ) s.lamE hESubtypeRange_2 affA (indep2 hESubtypeRange (smInj _ _))
  have SubmodIdealCondCond := Real.le_sqrt_of_sq_le (T.hLamGt j hj ρ hρ L affA).2
  have hDistEqBy_26 : dist u u' ≤ 2 := by
    refine (distBd _ _ _ _).trans ?_
    rw [RMA.distE, RMA.distE, h.lamEqEqLam]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * zilberHeights s) := by
      refine mul_le_mul hLamBd4 (dq.trans ?_) dist_nonneg h.lamStrictBd.le
      have := h.lamBound_17.2
      have := valNonneg23 s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left natStarEqGt h.lamStrictBd.le
    nlinarith [h.powLeRightLeTransLe, h.mulLeOne_3 (ϱ := s.lam) (by linarith [h.lamStrictBd]), valNonneg23 s, h.lamStrictBd]
  have mAux_3 : dist (s.lamE • T.G (j + 1) L) (s.lamE • T.G (j + 1) E) ≤ 1 := by
    rw [RMA.distE, h.lamEqEqLam]
    refine (mul_le_mul_of_nonneg_left instLogDetMax h.lamStrictBd.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.mulLeOne_3 (ϱ := s.lam) (by linarith [h.lamStrictBd])
  have evalBd := (distBd12 (pairV L V) u u').trans hDistEqBy_26
  rw [e₁, e₂, e₃] at evalBd
  linarith [dist_triangle4 (stabProj V u) (shiftProj W s.lamE (fun E' => ρ • T.q j E') L) (s.lamE • T.G (j + 1) L)
    (s.lamE • T.G (j + 1) E), show dist (shiftProj W s.lamE (fun E' => ρ • T.q j E') L) (s.lamE • T.G (j + 1) L) ≤ _ from SubmodIdealCondCond]

/-- 选取 E₁、E₂ 使 LocU (pairV E₁ E₂)。 -/
theorem symNe {x x' : (MSS → ZMod (p ^ n)) → W.M.F} {X Y : MSS → ℤ} {Q : ℤ} {E' L₀ : MSS → ZMod (p ^ n)} (hx : CtrEqv x)
    (hx' : CtrEqv x') (le : Le x (entF W)) (eA2 : LocU L₀)
    (hSmNe3 : eventProb (fun ω => L₀ ω ≠ sm2 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (eAux : LocU E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (hSmNe2 : eventProb (fun ω => E' ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, LocU (pairV E₁ E₂) ∧ eventProb (fun ω => E₁ ω ≠ sm2 _ X ω ∨ E₂ ω ≠ sm2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimes s E (fun ω => X ω + Q * Y ω) →
        dist (stabProj (fun ω => X ω + Q * Y ω) (APF.RMA.box (x (isHomMap E₁ E₂ Q)) (x' E₂))) (x E) ≤ 8 * zilberHeights s := by
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  set V := fun ω => X ω + Q * Y ω with hV
  have fVA : DetBy (sm2 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, affA, iL, idealA5⟩ := exSmZMod hi.symm fVA eA2
  replace idealA5 := idealA5.trans hSmNe3
  obtain ⟨u₁, i₁⟩ := indepGt6 (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) affA (indep3 iL (smInj _ _))
    (by (intro ω ω' h; simp [h]))
  refine ⟨_, E', finLI u₁ eAux i₁, ?_, fun E hE => ?_⟩
  · refine (addBd5 idealA5 hSmNe2 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, sm2, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show isHomMap (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [isHomMap], boxMidEqL,
    projMatEq iL.symm (smInj2 _ _) (hx'.isCentered _ eAux) (hx'.eqv.evalEqU eAux) ((hx.eqv.evalEqU affA).mono (smInj _ _))]
  have d₁ := distLeAdd6 h.powLamLe h.logBd27 hx.eqv (oneSmulGe le) affA hi.2.1 fVA idealA5 (by linarith)
  have d₂ := opTgt h.powLamLe h.logBd27 hx.eqv (oneSmulGe le) affA hE.1
    ((addBd5 idealA5 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (stabProj V (x L)) (x E) (x L)]

end APF.ResGeo.ENNIsDns
end
end

/- P.M92858 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowSqLe s n C₀ p)
  {T : TowerConstsAux W n s.lam s.srMem} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (MSS → ZMod q) → W.M.F} (hS : sm7 T j δ yo)
  (hP : PderivGt T s j δ q' yo)
  (mulEqCard : ∀ Y : MSS → ZMod q', LocU Y →
    ∃ E : MSS → ZMod (p ^ n), LocU E ∧ eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP mulEqCard

/-- 选取 X 使 LocU X。 -/
theorem zModLeDist_2 {Δ : Type} {X₁ : MSS → ZMod q} {A : MSS → Δ} {Z : MSS → ℤ} (hX : LocU X₁) (hi : Indep X₁ A)
    (hZImpl : DetBy Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (hmqAux : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : MSS → ZMod q) (E : MSS → ZMod (p ^ n)), LocU X ∧ LocU E ∧ Indep X (pairV E A) ∧ Indep E (pairV X₁ A) ∧
      dist (APF.RMA.box (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z)))
        (APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z))) ≤ 3 * δ + 1 ∧
      dist (APF.RMA.box (yo X₁) (hiN s.srMem s.lam • T.G j E)) (APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j E)) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := isRatLeSqrt (ZMod q') (hX.1.evalEqZero hi.2.1)
  obtain ⟨E₀, dist12, distLeMul2⟩ := mulEqCard Y hY
  obtain ⟨E, hE, hBddDeg2, hMap_81⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm Y)) iY (by (intro ω ω' h; simp only [lieLeNorm, sm2] at h ⊢; simp [h])) dist12
  have hat := hMap_81.trans distLeMul2
  have hIndepEqElim_2 : Indep X₁ (pairV (pairV E Y) A) := (hBddDeg2.elimA hi).2
  obtain ⟨eqv51, iX⟩ := indep7 (V := fun ω => -(p * lieLeNorm Y ω)) hX hIndepEqElim_2 (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  set X := mvPPoly2 X₁ fun ω => -(p * lieLeNorm Y ω) with hAlgEqEval
  have hIndepEq_32 : Indep Y A := indep2 iY (smInj2 _ _)
  have hIndepEq_25 : Indep E (pairV X₁ A) := indep3 hBddDeg2 (smInj _ _)
  obtain ⟨hIndep_17, -⟩ := indep7 hY hIndepEq_32 hZImpl
  obtain ⟨hSubmod_9, -⟩ := indep7 hE (indep2 hIndepEq_25 (smInj2 _ _)) hZImpl
  have wrap := (smLePow hY (indep2 hIndepEq_32 hZImpl) hm).trans hmqAux
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨-, s3A⟩ := h.ncardCard 3
  have hWrap : DetBy (mvPPoly2 Y Z) (pairV (pairV E Y) A) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq] at e
    simp only [mvPPoly2, e.1.2, hZImpl ω ω' e.2]
  have hByEq_36 : FilterPrimesPrimes s (mvPPoly2 E Z) (lieLeNorm (mvPPoly2 Y Z)) := by
    refine ⟨hSubmod_9, (addBd5 hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [sm2, not_not] at h₁ h₂ ⊢
    rw [h₂, mvPPoly2, h₁, Int.cast_add]
  have hIndepEq_41 := hP X (mvPPoly2 Y Z) (mvPPoly2 E Z) (finLI eqv51 hIndep_17 (indep2 iX hWrap)) hByEq_36
  have hIndepEq_35 := hP X Y E (finLI eqv51 hY (indep2 iX (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])))) ⟨hE, hat.trans (by linarith)⟩
  have back : (mvPPoly2 X fun ω => p * lieLeNorm Y ω) = X₁ := funext fun ω => by simp [hAlgEqEval, mvPPoly2]
  rw [back] at hIndepEq_35
  refine ⟨X, E, eqv51, hE, indep2 iX (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])), hIndepEq_25, ?_, hIndepEq_35⟩
  have u₁ := (indep7 (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [hZImpl ω ω' e]).1
  have lamSm := (indep7 (V := fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω) eqv51 iX fun ω ω' e => by
    simp only [lieLeNorm, hWrap ω ω' e]).1
  have up := opTgt h.powLamLe hq hS.eqv hS.up u₁ lamSm ((mesSmLe fun ω hNeA hw => hNeA (by
    simp only [mvPPoly2, hAlgEqEval] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.mulLeOne_3 h.lamBound_17.2
  have := distBd18 (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (yo (mvPPoly2 X fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω))
    (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z))
  linarith [dist_triangle (APF.RMA.box (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z)))
    (APF.RMA.box (yo (mvPPoly2 X fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω)) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z)))
    (APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z)))]

include hj
/-- 给出 dist (yo (mvPPoly2 X₁ V)) (yo X₁) 的上界。 -/
theorem distLeAdd_7 {m : ℝ} (hmqAux : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : MSS → ZMod q} {V : MSS → ℤ} (hX : LocU X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (mvPPoly2 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have hValSubringEqRangeStep : DetBy (fun ω => V ω / p) V := by (intro ω ω' h; simp [h])
  obtain ⟨X, E, -, sub14, -, hBddDeg2, d₁, d₀⟩ := zModLeDist_2 h hq hS hP mulEqCard hX hi hValSubringEqRangeStep small hmqAux
  have statement_eq_proof_type : T.G j (mvPPoly2 E fun ω => V ω / p) = T.G j E := by
    refine T.zMod_24 j hj.le _ _ (indep7 sub14 (indep2 hBddDeg2 (smInj2 _ _)) hValSubringEqRangeStep).1 sub14 fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [mvPPoly2] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [statement_eq_proof_type, div] at d₁
  have eqvRefl := T.eqvReflMat j hj.le
  have cancel := (dist3 hBddDeg2 ((eqvRefl.isCentered E sub14).smul (hiN s.srMem s.lam)) (submodMatrix_33 eqvRefl.eqv sub14 (smInjSm _) _)
    ((hS.eqv.evalEqU (indep7 hX hi (smInjSm V)).1).mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, Prod.mk.injEq] at h ⊢; simp [h]))) ((hS.eqv.evalEqU hX).mono (smInj _ _))).1
  rw [← cancel, boxMidEqL _ (yo (mvPPoly2 X₁ V)), boxMidEqL _ (yo X₁)]
  linarith [dist_triangle_right (APF.RMA.box (yo (mvPPoly2 X₁ V)) (hiN s.srMem s.lam • T.G j E)) (APF.RMA.box (yo X₁) (hiN s.srMem s.lam • T.G j E))
    (APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j E))]

/-- 以 4 * δ + 1 为上界。 -/
theorem distLeAdd_10 (hmqAux : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : MSS → ZMod q} {E' : MSS → ZMod (p ^ n)}
    (hu : LocU (pairV X₁ E')) : dist (APF.RMA.box (yo (mvPPoly2 X₁ fun ω => -(p * lieLeNorm E' ω))) (hiN s.srMem s.lam • T.G j E'))
      (APF.RMA.box (yo X₁) (hiN s.srMem s.lam • T.G j E')) ≤ 4 * δ + 1 := by
  obtain ⟨hX, eAux, hi⟩ := indepIff.1 hu
  have hValSubringEqRangeStep : DetBy (fun ω => -lieLeNorm E' ω) E' := by (intro ω ω' h; simp only [lieLeNorm] at h ⊢; simp [h])
  obtain ⟨X, E, eqv51, sub14, iX, hBddDeg2, d₁, d₀⟩ := zModLeDist_2 h hq hS hP mulEqCard hX hi hValSubringEqRangeStep
    (m := (p : ℝ) ^ n) (fun ω => by simpa using qBd E' ω) hmqAux
  simp only [mul_neg] at d₁
  set R := hiN s.srMem s.lam
  have eqvRefl := T.eqvReflMat j hj.le
  have hIndepEq_13 : Indep E E' := indep2 hBddDeg2 (smInj2 _ _)
  obtain ⟨uD, frameFrame⟩ := indep7 sub14 hIndepEq_13 hValSubringEqRangeStep
  have real41 : ∀ {L}, LocU L → IsPolar (R • T.G j L) := fun hL => (eqvRefl.isCentered _ hL).smul R
  have sg16 : ∀ {L}, LocU L → StabFix L (R • T.G j L) := fun hL => submodMatrix_33 eqvRefl.eqv hL (smInjSm _) R
  have flat : (APF.RMA.box (R • T.G j (mvPPoly2 E fun ω => -lieLeNorm E' ω)) (R • T.G j E')) = (APF.RMA.box (R • T.G j E) (R • T.G j E')) := by
    have := T.hLe_15 j hj.le _ _ (finLI uD eAux frameFrame)
    rw [show (fun ω => mvPPoly2 E (fun ω => -lieLeNorm E' ω) ω + E' ω) = E from funext fun ω => by simp [mvPPoly2, zMod13]] at this
    rw [← boxE, ← boxE, this]
  have move : ∀ {X₂ : MSS → ZMod q}, LocU X₂ → Indep E (pairV X₂ E') →
      (APF.RMA.box (APF.RMA.box (yo X₂) (R • T.G j (mvPPoly2 E fun ω => -lieLeNorm E' ω))) (R • T.G j E')) = (APF.RMA.box (R • T.G j E) (APF.RMA.box (yo X₂) (R • T.G j E'))) ∧
      (APF.RMA.box (APF.RMA.box (yo X₂) (R • T.G j E)) (R • T.G j E')) = (APF.RMA.box (R • T.G j E) (APF.RMA.box (yo X₂) (R • T.G j E'))) := fun {X₂} lamSm i₂ => by
    have xEqZero := (hS.eqv.evalEqU lamSm).mono (smInj X₂ E')
    have fb := (sg16 eAux).mono (smInj2 X₂ E')
    have i₃ := (indep7 sub14 i₂ (zA2 hValSubringEqRangeStep (smInj2 _ _))).2
    constructor
    · rw [boxMidEqL (yo X₂), ← (dist3 i₃ (real41 uD) (sg16 uD) xEqZero fb).2, indepGtEq i₃ (real41 uD) (sg16 uD) xEqZero fb, flat,
        indepGtEq i₂ (real41 sub14) (sg16 sub14) xEqZero fb]
    · rw [boxMidEqL (yo X₂), ← (dist3 i₂ (real41 sub14) (sg16 sub14) xEqZero fb).2]
  have u₁ := (indep7 (V := fun ω => -(p * lieLeNorm E' ω)) hX hi (by (intro ω ω' h; simp only [lieLeNorm] at h ⊢; simp [h]))).1
  have i₁ : Indep E (pairV (mvPPoly2 X₁ fun ω => -(p * lieLeNorm E' ω)) E') := indep2 hBddDeg2 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  have hIndepEqElim : Indep E (pairV X E') := (iX.elimA hIndepEq_13).2
  have e₁ := (distBd18 _ _ (R • T.G j E')).trans d₁
  have e₀ := (distBd18 _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move eqv51 hIndepEqElim).1] at e₁
  rw [(move hX hBddDeg2).2, (move eqv51 hIndepEqElim).2] at e₀
  have fb := (sg16 eAux).mono (smInj2 X₁ E')
  rw [← (dist3 hBddDeg2 (real41 sub14) (sg16 sub14) (smMatGt ((hS.eqv.evalEqU u₁).mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))) fb)
    (smMatGt ((hS.eqv.evalEqU hX).mono (smInj _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))

end APF.ResGeo.ENNIsDns
end
end

/- P.M88908 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ENNIsDns

private theorem addEq_187 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
private theorem valPos29 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
private theorem sumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
private theorem addBound_181 (s : Sc) (n C₀ k : ℕ) : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
private theorem lamEq_22 {s : Sc} {n C₀ p : ℕ} (h : PowSqLe s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.matZMod (2 * a)) = s.erA a * s.lam := by
  have ht : 0 < s.t := by linarith [h.hPowBd14]
  have := h.lamStrictBd
  rw [(h.matrixZModEqPow _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold Sc.erA; positivity), Sc.erA, inv_pow]
  field_simp
  ring

variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem arithmeticSubIff_13 : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem)
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F), sm7 T j δ yo →
    PderivGt T s j δ (s.logLeRk2 n C₀ (ex n j)) yo → SubmodZModIndepLamData T j (10 * δ + 1) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [subIff12 n h₀, arSubIff n (by omega : 1 ≤ C₀)] with s num mulEqCard p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.logBound_75 (sumLeCard n j)
  have subMemQ := fun (Y : MSS → ZMod (s.logLeRk2 n C₀ (ex n j))) hY =>
    (mulEqCard _ Y (by rw [valPos29 n j]; exact addBound_181 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, sub14, -⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', eAux, hElim_2⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) sub14.1
    exact dist_nonneg.trans (hS.up E' E (finLI eAux sub14 hElim_2))
  refine ⟨fun X V hX hi hV => (distLeAdd_7 h hj hq hS hP subMemQ ?_ hX hi hV).trans (by linarith),
    fun X E hu => (distLeAdd_10 h hj hq hS hP subMemQ ?_ hu).trans (by linarith)⟩
  · exact h.addBd22 (by exact_mod_cast NeZero.pos _) (by rw [addEq_187 hj]; exact h.ratio _)
  · rw [valPos29 n j]
    exact_mod_cast h.powBoundAux_144 _
/-- 利用单调性证明与模整数环有关的存在性结论。 -/
theorem existsSubIffIsDense (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n → ∀ (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F)
    (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))),
    sm7 T j (s.erA a * s.lam) yo → SubmodZModIndepLamData T j (s.erA a * s.lam) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo →
    LocU (pairV X X') →
    let v := stabProj X' (APF.RMA.box (s.matZMod r • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X'))))
    radius (polyIff v) ≤ s.erA a * s.lam →
    ∃ yh, SubmodSubmodCondCond T j (s.erA a' * s.lam) yh ∧ ∀ E, FilterPrimesPrimes s E (lieLeNorm X') → dist v (yh E) ≤ s.erA a' * s.lam := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [subIff12 n h₀, arSubIff n (by omega : 1 ≤ C₀), oneLeLam_2 (r + (2 * r + 1) + 1), antitoneBd,
    powBdA19 10 r (a' + 1), powBdA19 30 (2 * r + 1) r, powBdA19 5 0 a']
    with s num mulEqCard one ⟨pos, anti, _⟩ lin distBd4 last p W _ T j hj yo X X' hS hP hu v hvAux
  have h := num p
  have hl := h.lamStrictBd
  have ht : 0 < s.t := by linarith [h.hPowBd14]
  obtain ⟨E₀, eqvAux_53, hSubmodDistinct_4⟩ := (mulEqCard _ X' (addBound_181 s n C₀ _) (indepIff.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow r
  have e₁ : 10 * (s.matZMod r * (s.erA (r + (2 * r + 1) + 1) * s.lam)) ≤ s.erA (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * s.t ^ r * s.erA (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * s.t ^ r * s.erA (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * s.matZMod r * s.lam * s.t) * (5 * (s.matZMod r * (s.erA (r + (2 * r + 1) + 1) * s.lam)))) ≤
      s.erA (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * s.t ^ (2 * r + 1) * s.erA (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ s.erA r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, Sc.erA, Sc.erA]; ring
  obtain ⟨yh, hM, hd⟩ := eval8 h hj (h.logBound_75 (sumLeCard n j)) (h.powBoundAux_144 _) (h.powLeAdd_5 _) ρ₁ one e₁ e₂
    (lamEq_22 h (a' + 1)).le hS hP hu eqvAux_53 hSubmodDistinct_4 hvAux
  have fin : 5 * (s.erA (a' + 1) * s.lam) ≤ s.erA a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
/-- 选取 r 使 FilterPrimesPrimes s E₀ (lieLeNorm X')。 -/
theorem distLeLam_4 (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n → ∀ (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))) (V : MSS → ℤ),
    LocU X' → Indep X' V → MatPosBits s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n (j + 1))) →
    ∃ E₀, FilterPrimesPrimes s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimes s E V →
      dist (stabProj V (APF.RMA.box (s.matZMod r • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V)))) (s.lamE • T.G (j + 1) E) ≤ s.erA a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [subIff12 n h₀, arSubIff n (by omega : 1 ≤ C₀), oneLeLam_2 (a' + 1), powBdA19 4 0 a',
    evalE9 1 (2 * (a' + 1))] with s num mulEqCard one last hρ p W _ T j hj X' V hX hi hV hm
  have h := num p
  obtain ⟨X₀, eAux_3, hSubmodDistinct_5⟩ := (mulEqCard _ X' (addBound_181 s n C₀ _) hX).2 p
  obtain ⟨L₀, eA2, hSmNe3⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.powLeAdd_5 (ex n (j + 1)), h.powBoundAux_87] :
      ((p.1 : ℕ) : ℝ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1))
  have hmqAux : (s.logLeRk2 n C₀ (ex n (j + 1)) : ℝ) / s.logLeRk2 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.addBd22 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.hJBound]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.logLeRk2 n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, dist12, hd⟩ := maxIdealId2 h (T := T) hj (h.hLogBd14 _ (sumLeCard n (j + 1))) (h.powBoundAux_144 _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm hmqAux eAux_3 hSubmodDistinct_5 eA2 hSmNe3
  refine ⟨E₀, dist12, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.lamStrictBd.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [lamEq_22 h]
  linarith
theorem smBd5 (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (x x' : (MSS → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : MSS → ℤ) (Q : ℤ) (E' : MSS → ZMod ((p.1 : ℕ) ^ n)),
    CtrEqv x → CtrEqv x' → Le x (entF W) → Le x' (entF W) → Loc X → Loc Y → MatPosBits s n C₀ (fun ω => X ω + Q * Y ω) →
    LocU E' → Indep E' (fun ω => X ω + Q * Y ω) → eventProb (fun ω => E' ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, LocU (pairV E₁ E₂) ∧ eventProb (fun ω => E₁ ω ≠ sm2 _ X ω ∨ E₂ ω ≠ sm2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimes s E (fun ω => X ω + Q * Y ω) →
        dist (stabProj (fun ω => X ω + Q * Y ω) (APF.RMA.box (x (isHomMap E₁ E₂ Q)) (x' E₂))) (x E) ≤ s.tiA c := by
  filter_upwards [subIff12 n h₀, lamBd11 (c + 1), lamBd4 8 0 c, cLeLam 1]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ mulEqCard eAux hi hSmNe2
  obtain ⟨L₀, eA2, hSmNe3⟩ := mulEqCard.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := symNe (num p) hx hx' le eA2 hSmNe3 eAux hi hSmNe2
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (valNonneg23 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith

end APF.ResGeo
end
end

/- P.M84128 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.Ultralimits.AMAlg
open RMA L2F
variable {L : Type*} [CRL L] {a : ℝ} {k : ℝ≥0} {y u v : L2F L}

theorem monotoneE : PrimesPmin id := ⟨monotone_id, 1, fun t => by simp⟩

theorem primesPminMinMax (a : ℝ) (k : ℝ≥0) : PrimesPmin (minMax10 a k) := by
  refine ⟨fun s t h => by unfold minMax10; gcongr, k, fun t => ?_⟩
  rw [abs_of_nonneg (minMaxNonneg t).1]
  exact (minMaxNonneg t).2.trans (le_mul_of_one_le_right k.coe_nonneg (by simp))

def mid (a : ℝ) (k : ℝ≥0) (y : L2F L) : L2F L := comp (minMax10 a k) (primesPminMinMax a k) y

theorem midEqY (a : ℝ) (k : ℝ≥0) (y : L2F L) : (APF.RMA.box (sumSm2 a k y) (mid a k y)) = y := by
  rw [sumSm2, mid, addEq_330 _ _ _ _ (maxMinEqE ▸ monotoneE)]
  simpa only [maxMinEqE] using monotoneEqX monotoneE y

theorem stepMid (c : ℝ) : (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  split_ifs with h₀ h₁
  · exact IntAemeasurable.stepEqTop4 _ _ fun b => h₀.trans (minMaxNonneg b).1
  · refine IntAemeasurable.step21 _ _ fun b => ?_
    simp only [minMax10, le_min_iff, le_max_iff, h₀, h₁, or_false, and_true, le_sub_iff_add_le']
  · exact IntAemeasurable.stepEqBot4 _ _ fun b => (minMaxNonneg b).2.trans_lt (not_le.1 h₁)

theorem stepEqBot_9 (T : L) (c : ℝ) : (k • ofLatEl T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [RMA.valEqZero3, stepEqBot]
    split_ifs with h₀ h₁
    exacts [rfl, absurd h₁ h₀, rfl]
  · have pos : (0 : ℝ) < k := NNReal.coe_pos.2 hk.bot_lt
    simp only [stepBd hk, stepEqBot2, div_le_iff₀ pos, zero_mul, one_mul]

theorem midAux : (mid a k y).LowS k where
  low c hc := by rw [stepMid, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by rw [stepMid, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right hc.not_ge]

theorem natAbsAux_9 {r c s : ℝ} (h : y.LowS r) (hc : |c| ≤ s) : (y.shift c).LowS (r + s) :=
  ⟨fun b hb => h.low _ (by linarith [(abs_le.1 hc).1]), fun b hb => h.high _ (by linarith [(abs_le.1 hc).2])⟩

/-- 分情况证明距离的比较关系。 -/
theorem distLeStep_2 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • ofLatEl (y.step j)) ^ 2 ≤ k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  have subMemL : PrimesPmin fun t => if j ≤ t then (k : ℝ) else 0 := by
    refine ⟨fun s t h => ?_, k, fun t => ?_⟩
    · split_ifs with hs ht ht
      exacts [le_rfl, absurd (hs.trans h) ht, hk, le_rfl]
    · refine le_trans ?_ (le_mul_of_one_le_right hk (by simp))
      split_ifs <;> simp
  have jump : k • ofLatEl (y.step j) = comp _ subMemL y := by
    apply L2F.ext; funext c
    rw [stepEqBot_9]
    split_ifs with c₀ c₁
    · exact (IntAemeasurable.stepEqTop4 _ _ fun b => by split_ifs <;> linarith).symm
    · exact (IntAemeasurable.step21 _ _ fun b => by split_ifs with hb <;> simp [hb, c₀, c₁]).symm
    · exact (IntAemeasurable.stepEqBot4 _ _ fun b => by split_ifs <;> linarith).symm
  rw [jump, mid, distEqInt, ← ResGeo.DiracFin.realEqStep3 y (by linarith), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ico]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator measurableSet_Ico) (.of_forall fun t => ?_)
  obtain ⟨m₀, m₁⟩ := minMaxNonneg (a := a) (k := k) t
  by_cases ht : t ∈ Set.Ico a (a + k)
  · rw [Set.indicator_of_mem ht]
    refine sq_le_sq' ?_ ?_ <;> split_ifs <;> linarith
  · rw [Set.indicator_of_notMem ht]
    rcases not_and_or.1 ht with h | h
    · simp [minMax10, max_eq_right (show t - a ≤ 0 by linarith), show ¬j ≤ t by linarith]
    · simp [minMax10, show (k : ℝ) ≤ t - a by linarith, show j ≤ t by linarith]

theorem stepCond_5 : Step12 y (sumSm2 a k y) := fun c => by
  rw [step10]
  split_ifs <;> simp

theorem Step12.natAbsA (h : Step12 y u) (c : ℝ) : Step12 y (u.shift c) := fun _ => h _

theorem Step12.stepCond_7 (h : Step12 y u) (h' : Step12 y v) : StepCond_4 u v := fun b c => by
  rcases h b with e | e | ⟨s, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' c with e' | e' | ⟨t, e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · rw [← e, ← e']
    exact (le_total t s).imp (fun l => y.anti l) fun l => y.anti l

theorem distBound_41 {r : ℝ≥0} (h : v.LowS r) (u : L2F L) : dist u (u.truncate r) ≤ 2 * dist u v := by
  have short := (lipschitzGtLam r).dist_le_mul u v
  rw [h.lamE2, NNReal.coe_one, one_mul] at short
  linarith [dist_triangle_right u (u.truncate r) v]

end APF.Ultralimits.AMAlg
end
end

/- P.M65033 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.Ultralimits.AMAlg
open RMA L2F

section Shift
variable {L : Type*} [CRL L] (a : ℝ) (k : ℝ≥0) (y : L2F L)

def shift : ℤ := ⌊(mid a k y).mom1⌋

def midNatAbs : L2F L := (mid a k y).shift (-shift a k y : ℤ)

def natAbsShift : L2F L := (sumSm2 a k y).shift (shift a k y)

theorem yEq_20 : (APF.RMA.box (natAbsShift a k y) (midNatAbs a k y)) = y := by
  rw [natAbsShift, midNatAbs, natAbsE2, boxMidEqL, natAbsE2, boxMidEqL, midEqY, natAbsE]
  simp

theorem stepMidRange {a : ℝ} {k : ℝ≥0} {y : L2F L} : Step12 y (mid a k y) := fun c => by
  rw [stepMid]
  split_ifs <;> simp

theorem stepCond_13 : StepCond_4 (natAbsShift a k y) (midNatAbs a k y) :=
  (stepCond_5.natAbsA _).stepCond_7 (stepMidRange.natAbsA _)

variable (hm : APF.totalRank L = 1)
include hm

theorem oneBound_101 : |(midNatAbs a k y).mom1| ≤ 1 := by
  rw [midNatAbs, natAbsEqAdd, hm, shift, abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le (mid a k y).mom1, Int.lt_floor_add_one (mid a k y).mom1]

theorem shiftLeAdd : |(shift a k y : ℝ)| ≤ k + 1 := by
  have mean := abs_le.1 (TransIsLtOne.subZeroLattice hm (midAux (a := a) (k := k) (y := y)) k.coe_nonneg)
  rw [shift, abs_le]
  constructor <;> linarith [Int.floor_le (mid a k y).mom1, Int.lt_floor_add_one (mid a k y).mom1]

theorem castNegAbsNeg : (midNatAbs a k y).LowS (2 * k + 1) :=
  (natAbsAux_9 midAux (by simpa only [Int.cast_neg, abs_neg] using shiftLeAdd a k y hm)).mono
    (by linarith)

theorem distBound_120 {v : L2F L} {r : ℝ} (h : v.LowS r) :
    ∃ w : L2F L, w.LowS (r + (2 * k + 1)) ∧ dist (natAbsShift a k y) w ≤ dist y v :=
  ⟨(sumSm2 a k v).shift (shift a k y), (natAbsAux_9 (lowStep h) (shiftLeAdd a k y hm)).mono (by linarith),
    (dist17 _ _ _).trans_le (distBd62 y v)⟩

theorem distLeStep_4 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (midNatAbs a k y).negShift (t • ofLatEl (y.step j)).negShift ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have logPos : dist (mid a k y) (k • ofLatEl (y.step j)) ≤ k * √(val (y.step a) - val (y.step (a + k))) := by
    have root := Real.le_sqrt_of_sq_le (distLeStep_2 (y := y) h₀ h₁)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg] at root
  have one : RMA.radius (ofLatEl (y.step j)) ≤ 1 :=
    (sq_le_one_iff₀ (valNN _)).1 ((pow5 _).trans_le ((leTopNonnegLe _).trans_eq hm))
  have mvPEqLam : dist (k • ofLatEl (y.step j)) (t • ofLatEl (y.step j)) ≤ |(k : ℝ) - t| :=
    (dist_smul_smul_eq_abs_sub k t _).trans_le (mul_le_of_le_one_right (abs_nonneg _) one)
  rw [midNatAbs, natAbs6 hm]
  exact (distBd2 hm _ _).trans ((dist_triangle _ _ _).trans (add_le_add logPos mvPEqLam))
end Shift

section OneMod
variable {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

private theorem iffCeilLe3 (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le

theorem supportMonomMid (h : BinFm.IntStep y ρ) : BinFm.IntStep (mid a k y) k := by
  refine .lowLeRfl (fun c => ?_) midAux
  have low := iffCeilLe3 c 0
  have high := iffCeilLe3 c k
  push_cast at low high
  simp only [stepMid, NNReal.coe_natCast, low, high]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

private theorem shiftLeAdd_2 (hm : APF.totalRank (M.Sub Unit) = 1) (y : M.F) : (shift a k y).natAbs ≤ k + 1 := by
  have := shiftLeAdd a k y hm
  rw [← Int.cast_abs, ← Nat.cast_natAbs, NNReal.coe_natCast] at this
  exact_mod_cast this

theorem supportMonom_26 (hm : APF.totalRank (M.Sub Unit) = 1) (h : BinFm.IntStep y ρ) : BinFm.IntStep (midNatAbs a k y) (2 * k + 1) :=
  ((supportMonomMid a k h).natAbsA _).lam2 (by have := shiftLeAdd_2 a k hm y; omega)

theorem supportMonom_24 (hm : APF.totalRank (M.Sub Unit) = 1) (h : BinFm.IntStep y ρ) :
    BinFm.IntStep (natAbsShift a k y) (ρ + (2 * k + 1)) :=
  ((suppMonomial10 a k h).natAbsA _).lam2 (by have := shiftLeAdd_2 a k hm y; omega)
end OneMod

section HyperbolicPoints
variable {R : UFTopUnif} {S : IndepH R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem subBoundNatAbs (h : S.A.IsFinGenerated y) : S.A.IsFinGenerated (midNatAbs a k y) := h.subBd6 (stepMidRange.natAbsA _)

theorem subBoundNatAbs_2 (h : S.A.IsFinGenerated y) : S.A.IsFinGenerated (natAbsShift a k y) := h.subBd6 (stepCond_5.natAbsA _)

theorem addEq_240 (h : BinFm.IntStep y ρ) : S.d.D (natAbsShift a k y) + S.d.D (midNatAbs a k y) = S.d.D y := by
  have hSupportMonomEq_13 := supportMonom_24 a k (TransIsLtOne.matE7 S.A) h
  have hSupportMonomEq_14 := supportMonom_26 a k (TransIsLtOne.matE7 S.A) h
  obtain ⟨lab, sum⟩ := IndepH.iocEq_10 hSupportMonomEq_13 hSupportMonomEq_14 (stepCond_13 _ _ y) S.d.deg
  rw [← lab.stepEqIoc _ S.d.degEqZero S.d.degEqZero2, ← hSupportMonomEq_13.stepEqIoc _ S.d.degEqZero S.d.degEqZero2,
    ← hSupportMonomEq_14.stepEqIoc _ S.d.degEqZero S.d.degEqZero2, yEq_20] at sum
  simp only [ArakDeg.D, sum, neg_add]

/-- 选取 j 使 a < j。 -/
theorem aLtDeg (fin : S.A.IsFinGenerated y) (h : BinFm.IntStep y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (midNatAbs a k y) := by
  obtain ⟨j, hj, powMemO⟩ := (Finset.Ioc a (a + k)).exists_max_image (fun j : ℤ => S.d.deg (y.step j))
    ⟨a + k, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  refine ⟨j, (Finset.mem_Ioc.1 hj).1, (Finset.mem_Ioc.1 hj).2, ?_⟩
  have flat : S.d.D ((k : ℝ≥0) • ofLatEl (y.step j)) = k * -S.d.deg (y.step j) := by
    rw [← S.d.degE, ← NNReal.coe_natCast, ← S.d.natAbsEqMul2 _ 0, natAbsEqX]
  rw [← flat, midNatAbs, TransIsLtOne.natAbs5]
  refine neg_le_neg (integral_mono (S.d.intgGtDeg (fin.subBd6 stepMidRange))
    (S.d.intgGtDeg ((AGG.IsFinGenerated.adjTop (fin.2 _)).smul _)) fun c => ?_)
  simp only [stepMid, stepEqBot_9, NNReal.coe_natCast]
  split_ifs with c₀ c₁
  · exact le_rfl
  · rw [h.1 (a + c), Int.ceil_intCast_add]
    refine powMemO _ (Finset.mem_Ioc.2 ⟨?_, ?_⟩)
    · linarith [Int.ceil_pos.2 (not_le.1 c₀)]
    · linarith [Int.ceil_le.2 (show c ≤ (k : ℤ) by exact_mod_cast c₁)]
  · exact le_rfl
end HyperbolicPoints

end APF.Ultralimits.AMAlg
end
end

/- P.M33434 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.Ultralimits.AMAlg
open RMA L2F IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}

def FilterLam (S : IndepH R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.LowS (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i

theorem filterUpwardsLamBound_2 (h : S.InlH y x.1) : FilterLam S y := fun ε hε => by
  obtain ⟨c, hc⟩ := h.supEqEq_11.1 ε hε
  refine ⟨c, ?_⟩
  filter_upwards [hc, S.lamBound_3] with i hi h₁
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine ⟨(S.lam i : ℝ≥0) • (S.hySumMem y i).truncate c, mul_comm (c : ℝ) _ ▸ (lowEqLeft _ c).smul _, ?_⟩
  nth_rw 1 [← smul_inv_smul₀ ne (y i)]
  rw [RMA.distE, mul_comm]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem filterE2 (h : S.IntLog y) (ht : FilterLam S y) : ∃ x : S.X, S.InlH y x.1 := by
  obtain ⟨x, rep⟩ : ∃ x, S.InlH y x := by
    obtain ⟨c, hc⟩ := ht 1 one_pos
    refine IntLog.idealBd2 h ⟨1 + c, hc.mono fun i ⟨v, hvAux, opTgt⟩ => ?_⟩
    have short := hvAux.filterLeB (by positivity) (TransIsLtOne.matE7 S.A).le
    exact (dist_triangle (y i) v 0).trans ((add_le_add opTgt short).trans_eq (add_mul _ _ _).symm)
  refine ⟨⟨x, rep.powDvdIdeal fun ε hε => ?_⟩, rep⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (half_pos hε)
  exact ⟨c, hc.mono fun i ⟨v, hvAux, opTgt⟩ => (distBound_41 hvAux _).trans (by linarith)⟩

theorem xEq_120 (h : S.InlH y x.1) (h' : S.InlH y x'.1) : x = x' := by
  obtain ⟨-, _, e⟩ := h
  obtain ⟨-, _, e'⟩ := h'
  exact Subtype.ext (e.trans e'.symm)

theorem tendstoGtDist_8 (h : S.InlH y x.1) (h' : S.InlH y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).negShift (t • (y' i).negShift) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x (t • x'))) := by
  obtain ⟨w, rep, -, opTgt, -⟩ := h'.smul t
  have err := (h.tendstoGtLam.2.2.add (h'.tendstoGtLam.2.2.const_mul (t : ℝ))).add
    (TransIsLtOne.tendstoGtLam_5 S (f := fun _ => 2) (c := 2) (.of_forall fun _ => by simp))
  simp only [mul_zero, add_zero] at err
  refine (h.tendstoGtDist rep).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) err)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_dist_dist_le _ _ _ _).trans ?_) (Nat.cast_nonneg _)
  linarith [dist_triangle (w i) (t • y' i) (t • (y' i).negShift), opTgt i, RMA.distE t (y' i) (y' i).negShift]

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem addEqFilter_2 (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound c (hk.mono fun i hi => ?_)) (TransIsLtOne.lamEqFilter S)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hi

private theorem filterEq_10 (h : S.IntLog y) (fin : ∀ i, S.A.IsFinGenerated (y' i)) (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.valNonneg4 (fin i))).trans_le ((le i).trans (le_abs_self _)))) h.height

private theorem filterEq_23 (y : ℕ → S.A.M.F) :
    (fun i => (midNatAbs (a i) (k i) (y i)).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  TransIsLtOne.fEqFilter S (TransIsLtOne.tendstoGtLam_5 S (.of_forall fun _ => oneBound_101 _ _ _ (TransIsLtOne.matE7 S.A)))

theorem inlCondGtInl (h : S.IntLog y) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ inlAux : S.X, S.InlH (fun i => midNatAbs (a i) (k i) (y i)) inlAux.1 := by
  obtain ⟨ρ, lab, -⟩ := h.range
  have fin := fun i => subBoundNatAbs (a i) (k i) (h.fin i)
  refine filterE2 ⟨fin, ⟨_, fun i => supportMonom_26 _ _ (TransIsLtOne.matE7 S.A) (lab i), addEqFilter_2 hk⟩,
    filterEq_23 y, filterEq_10 h fin fun i => ?_⟩ fun ε hε => ⟨c, hk.mono fun i hi => ⟨_,
      (castNegAbsNeg _ (k i) _ (TransIsLtOne.matE7 S.A)).mono hi, (dist_self _).trans_le (by positivity)⟩⟩
  linarith [addEq_240 (a i) (k i) (lab i), S.d.valNonneg4 (subBoundNatAbs_2 (a i) (k i) (h.fin i))]

theorem inlCondGt_3 (h : S.InlH y x.1) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ ofRealMulVec : S.X, S.InlH (fun i => natAbsShift (a i) (k i) (y i)) ofRealMulVec.1 := by
  obtain ⟨ρ, lab, hρ⟩ := h.1.range
  have fin := fun i => subBoundNatAbs_2 (a i) (k i) (h.1.fin i)
  refine filterE2 ⟨fin, ⟨_, fun i => supportMonom_24 _ _ (TransIsLtOne.matE7 S.A) (lab i), ?_⟩, ?_,
    filterEq_10 h.1 fin fun i => ?_⟩ fun ε hε => ?_
  · simpa only [Nat.cast_add (ρ _)] using hρ.add (addEqFilter_2 hk)
  · refine (h.1.mean.sub (filterEq_23 (a := a) (k := k) y)).congr_left fun i => ?_
    rw [sub_eq_iff_eq_add, ← addE, yEq_20]
  · linarith [addEq_240 (a i) (k i) (lab i), S.d.valNonneg4 (subBoundNatAbs (a i) (k i) (h.1.fin i))]
  · obtain ⟨c', hc'⟩ := filterUpwardsLamBound_2 h ε hε
    refine ⟨c' + c, ?_⟩
    filter_upwards [hc', hk] with i ⟨v, hvAux, opTgt⟩ hi
    obtain ⟨w, hw, valuationIff_2⟩ := distBound_120 (a i) (k i) (y i) (TransIsLtOne.matE7 S.A) hvAux
    exact ⟨w, hw.mono (by push_cast; linarith), valuationIff_2.trans opTgt⟩

theorem inlEq_29 (h : S.InlH y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ inlAux : S.X, S.InlH (fun i => midNatAbs (a i) (k i) (y i)) inlAux.1 ∧ ∀ z, S.valLePow3.Top (P₀ R) z → S.indepCond x z = S.D x →
      S.ht (fun i => midNatAbs (a i) (k i) (y i)) ≤ S.indepCond inlAux z := by
  obtain ⟨inlAux, hm⟩ := inlCondGtInl (a := a) h.1 hk
  obtain ⟨ofRealMulVec, hr⟩ := inlCondGt_3 (a := a) h hk
  refine ⟨inlAux, hm, fun z top valuationPrimesMulVecLin => ?_⟩
  have chain : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (natAbsShift (a i) (k i) (y i)) (midNatAbs (a i) (k i) (y i)) :=
    .of_forall fun i => stepCond_13 _ _ _
  have rootA := hr.addEq_210 hm chain
  have sum := (hr.box hm).1
  simp only [yEq_20] at rootA sum
  obtain rfl : x = (APF.Ultralimits.MetricCone.box ofRealMulVec inlAux) := xEq_120 h sum
  have sumSm2 : S.indepCond ofRealMulVec z ≤ S.D ofRealMulVec := top ofRealMulVec
  linarith [hr.addEq_196 hm chain z, S.csInfLeInlCondLe hr, show S.ht (fun i => y i) = S.ht y from rfl]

end APF.Ultralimits.AMAlg
end
end

/- P.M09881 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.Ultralimits.AMAlg
open RMA L2F IndepH
variable {R : UFTopUnif} {S : IndepH R} {x inlAux z : S.X} {y : ℕ → S.A.M.F} {T : S.sa3}

theorem subLeDist_19 (x x' z : S.X) : S.indepCond x z - S.indepCond x' z ≤ dist x x' * Ultralimits.idealEqLog z :=
  (S.valLePow3.subLeDist_12 valuationSubringEqOne.1 x x' _).trans_eq (congrArg _ (S.valLePow3.hDistEq_3 _ z valuationSubringEqOne.1))

theorem mulEq_329 (t : ℝ≥0) (x z : S.X) : S.indepCond (t • x) z = t * S.indepCond x z := S.valLePow3.natAbsEqMul _ t x _ valuationSubringEqOne.1

theorem tendstoGtLam6 {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  have lim := (TransIsLtOne.tendstoGtLam_5 S (.of_forall h)).add_const β
  rw [zero_add] at lim
  refine lim.congr' (S.lamBound_3.mono fun i hi => ?_)
  field_simp
  ring

theorem matrixBound_70 (h : S.IntLog y) {ϱ : ℝ} (hLamBd3 : 0 < ϱ) (word : ∀ i, S.A.StepGen (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) : S.mat24 T ∧ -(ϱ * S.rHEqSupp T) ≤ S.ht y := by
  have quot : ∀ᶠ i in (R.U : Filter ℕ), 0 < S.lam i * R.J i ∧ -(ϱ * (S.d.deg (T i) / (S.lam i * R.J i))) ≤
      S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [S.lamBound_3, TransIsLtOne.oneBound_6 R] with i h₁ h₂
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le i) (by positivity))⟩
    field_simp
  have tm : S.mat24 T := by
    refine ⟨word, (S.ht y + 1) / ϱ, ?_⟩
    filter_upwards [quot, (IntLog.tendstoBound_3 h).1.eventually_le_const (lt_add_one _)] with i ⟨pos, hi⟩ bound
    rw [← neg_mul, ← le_div_iff₀ pos, neg_le, le_div_iff₀ hLamBd3]
    linarith
  exact ⟨tm, le_of_tendsto_of_tendsto (tm.tendstoGtDeg.const_mul ϱ).neg (IntLog.tendstoBound_3 h).1
    (quot.mono fun _ => And.right)⟩

theorem distLeStep_3 {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0} (hm : S.InlH (fun i => midNatAbs (a i) (k i) (y i)) inlAux.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.mat24 fun i => (y i).step (j i)) :
    dist inlAux (ϱ • S.isAlgIsRing fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.idlInc fun i => (y i).step (a i)) - val (S.idlInc fun i => (y i).step (a i + k i))) := by
  have bound := ((tendstoGtLam6 hk).mul ((S.hyperfilterNeMul.tendstoGtTop8 fun i => (y i).step (a i)).sub
    (S.hyperfilterNeMul.tendstoGtTop8 fun i => (y i).step (a i + k i))).sqrt).add
    (TransIsLtOne.tendstoGtLam_5 S (f := fun _ => 1) (c := 1) (.of_forall fun _ => by simp))
  rw [add_zero] at bound
  refine le_of_tendsto_of_tendsto' (tendstoGtDist_8 hm tm.inlCond_3 ϱ) bound fun i => ?_
  rw [lamAbs, natAbs6 (TransIsLtOne.matE7 S.A), ← eqNeSimpEq, ← mul_smul, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ((distLeStep_4 _ _ _ (TransIsLtOne.matE7 S.A) ?_ ?_ _).trans
    (add_le_add le_rfl (hk i))) (Nat.cast_nonneg _)
  · exact_mod_cast (hj i).1
  · rw [NNReal.coe_natCast]
    exact_mod_cast (hj i).2

end APF.Ultralimits.AMAlg
end
end

/- P.M17323 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.Ultralimits
open RMA RLat AMAlg

namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}

/-- 选取 T 使 S.mat24 T。 -/
theorem supEqEq_20 (x : S.X) (β : ℝ) {ϱ : ℝ} (hLamBd3 : 0 < ϱ) : ∃ T, S.mat24 T ∧
    (S.supId x).step (β + 2 * ϱ) ≤ S.idlInc T ∧ S.idlInc T ≤ (S.supId x).step (β - ϱ) ∧
    ∀ z, S.valLePow3.Top (P₀ R) z → S.indepCond x z = S.D x →
      -(idealEqLog z * √(val ((S.supId x).step (β - ϱ)) - val ((S.supId x).step (β + 2 * ϱ)))) ≤ S.matrixPowerSeries z T := by
  lift ϱ to ℝ≥0 using hLamBd3.le
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨ρ, lab, -⟩ := rep.1.range
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ i, |(a i : ℝ) - β * S.lam i| ≤ 1 :=
    ⟨fun i => ⌈β * S.lam i⌉, fun i => abs_le.2 ⟨by linarith [Int.le_ceil (β * S.lam i)],
      by linarith [Int.ceil_lt_add_one (β * S.lam i)]⟩⟩
  obtain ⟨k, pos, hk⟩ : ∃ k : ℕ → ℕ, (∀ i, 0 < k i) ∧ ∀ i, ϱ * S.lam i ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ ϱ * S.lam i + 1 :=
    ⟨fun i => ⌊(ϱ : ℝ) * S.lam i⌋₊ + 1, fun _ => Nat.succ_pos _, fun i => by
      push_cast
      exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le (by positivity)) le_rfl⟩⟩
  have hk' : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1 := fun i => abs_le.2 ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
  have high := rep.idealInclusionLeCls (tendstoGtLam6 ha) (sub_le_self β hLamBd3.le)
  have low := rep.supEqLeIdealInclusion (β := β + 2 * ϱ) (b := fun i => a i + k i)
    (by simpa only [add_div] using (tendstoGtLam6 ha).add (tendstoGtLam6 hk')) (by linarith)
  obtain ⟨inlAux, hm, valuationPrimesMulVecLin⟩ := inlEq_29 (k := k) (c := 2 * ϱ + 3) rep least a
    (S.lamBound_3.mono fun i hi => by push_cast; linarith [(hk i).2])
  choose j hj hj' powMemO using fun i => aLtDeg (a i) (k i) (rep.1.fin i) (lab i) (pos i)
  have word := fun i => (rep.1.fin i).2 (j i)
  obtain ⟨tm, height⟩ := matrixBound_70 hm.1 hLamBd3 word fun i =>
    (mul_le_mul_of_nonneg_right (hk i).1 (neg_nonneg.2 (S.d.nonpos _ (word i)))).trans (powMemO i)
  refine ⟨_, tm, low.trans (OrderHomClass.mono S.idlInc fun i => (y i).anti (by exact_mod_cast hj' i)),
    (OrderHomClass.mono S.idlInc fun i => (y i).anti (by exact_mod_cast (hj i).le)).trans high, fun z top e => ?_⟩
  have opTgt := (distLeStep_3 hm (fun i => ⟨hj i, hj' i⟩) hk' tm).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub (strictMonotoneLe high) (strictMonotoneLe low))) hLamBd3.le)
  have evalBd := (subLeDist_19 inlAux _ z).trans (mul_le_mul_of_nonneg_right opTgt dist_nonneg)
  rw [mulEq_329] at evalBd
  refine le_of_mul_le_mul_left ?_ hLamBd3
  rw [matrixPowerSeries]
  linarith [valuationPrimesMulVecLin z top e]

private theorem mat24.subBound_43 (h : S.mat24 T) (z : S.X) : S.matrixPowerSeries z T - idealEqLog z ≤ S.rHEqSupp T := by
  have one : dist (S.isAlgIsRing T) 0 ≤ 1 := by
    refine (supEq_8.idealEqLog _).ge.trans (h.supEqEqIdealInclusion ▸ (L2F.rBd2 oneEq_61 _).trans ?_)
    exact (sq_le_one_iff₀ (valNN _)).1 ((L2F.pow5 _).trans_le ((L2F.leTopNonnegLe _).trans_eq oneEq_61))
  have zero : S.indepCond 0 z = 0 := by simpa only [MetricCone.zero_smul', NNReal.coe_zero, zero_mul] using mulEq_329 0 0 z
  have evalBd := (subLeDist_19 (S.isAlgIsRing T) 0 z).trans (mul_le_of_le_one_left dist_nonneg one)
  rw [matrixPowerSeries]
  linarith

/-- 选取 V 使 S.mat24 V。 -/
private theorem filterLePow_2 {T : ℕ → S.sa3} (tm : ∀ n, S.mat24 (T n)) {s : S.SubGtCarrier}
    (lim : Tendsto (fun n => rkDist (S.idlInc (T n)) s) atTop (𝓝 0)) {C : ℝ} (bdd : ∀ n, -C ≤ S.rHEqSupp (T n)) :
    ∃ V, S.mat24 V ∧ S.idlInc V = s ∧ ∀ δ, Tendsto (fun n => S.rHEqSupp (T n)) atTop (𝓝 δ) → S.rHEqSupp V = δ := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, top, hm⟩ := tendstoBd2 R.U R.hU (fun n i =>
      dist (S.rHEqSupp (T n)) (S.d.deg (T n i) / (S.lam i * R.J i)) ≤ 1 / ((n : ℝ) + 1) ∧
      rkDist (T n i) (S.matAckMem s i) ≤ rkDist (S.idlInc (T n)) s + 1 / ((n : ℝ) + 1)) fun n => by
    have pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have opTgt := S.hyperfilterNeMul.tendstoGtStep2 (T n) (S.matAckMem s)
    rw [S.idealInclusionEqT] at opTgt
    exact ((Metric.tendsto_nhds.1 (tm n).tendstoGtDeg _ pos).mono fun i hi => (dist_comm _ _).trans_le hi.le).and
      (opTgt.eventually_le_const (lt_add_of_pos_right _ pos))
  replace hm := hm.mono fun i hi => hi _ le_rfl
  have hMatrixEqBy_28 : S.mat24 fun i => T (m i) i := by
    refine ⟨fun i => (tm _).word i, C + 1, ?_⟩
    filter_upwards [hm, S.lamBound_3, TransIsLtOne.oneBound_6 R] with i hi h₁ h₂
    have one : 1 / ((m i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [← neg_mul, ← le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hi.1).2, bdd (m i)]
  refine ⟨_, hMatrixEqBy_28, ?_, fun δ hδ => tendsto_nhds_unique hMatrixEqBy_28.tendstoGtDeg ((hδ.comp top).congr_dist ?_)⟩
  · refine (aEqB5 (tendsto_nhds_unique (S.hyperfilterNeMul.tendstoGtStep2 _ (S.matAckMem s)) ?_)).trans (S.idealInclusionEqT s)
    exact squeeze_zero' (.of_forall fun _ => valNonneg8 _ _) (hm.mono fun _ hi => hi.2)
      (by simpa only [add_zero, Function.comp_def] using (lim.add small).comp top)
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hm.mono fun _ hi => hi.1) (small.comp top)

/-- 选取 T 使 S.idlInc T = (S.supId x).step β。 -/
theorem rkEqSpan (x : S.X) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.supId x).step c)) β) {z₀ : S.X}
    (h₀ : S.valLePow3.Top (P₀ R) z₀) (e₀ : S.indepCond x z₀ = S.D x) : ∃ T, S.idlInc T = (S.supId x).step β ∧
    ∀ z, S.valLePow3.Top (P₀ R) z → S.indepCond x z = S.D x → S.valPrimes z T := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose T tm low high bound using fun n => supEqEq_20 x β (pos n)
  set ε : ℕ → ℝ := fun n =>
    val ((S.supId x).step (β - 1 / ((n : ℝ) + 1))) - val ((S.supId x).step (β + 2 * (1 / ((n : ℝ) + 1))))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have left := hc.tendsto.comp (by simpa only [sub_zero] using small.const_sub β)
    have right := hc.tendsto.comp (by simpa only [mul_zero, add_zero] using (small.const_mul 2).const_add β)
    simpa only [sub_self, Function.comp_def] using left.sub right
  have opTgt : ∀ n, rkDist (S.idlInc (T n)) ((S.supId x).step β) ≤ ε n := fun n =>
    sub_le_sub (strictMonotoneLe (sup_le (high n) ((S.supId x).anti (by linarith [pos n]))))
      (strictMonotoneLe (le_inf (low n) ((S.supId x).anti (by linarith [pos n]))))
  have one : ∀ n, √(ε n) ≤ 1 := fun n => Real.sqrt_le_one.2
    ((sub_le_self _ (L2F.padicNonneg _)).trans ((L2F.leTopNonnegLe _).trans_eq oneEq_61))
  obtain ⟨V, hMatrixEqBy_28, cls, deg⟩ := filterLePow_2 tm (squeeze_zero (fun _ => valNonneg8 _ _) opTgt hε)
    (C := 2 * idealEqLog z₀) fun n => by
      linarith [(tm n).subBound_43 z₀, bound n z₀ h₀ e₀, mul_le_of_le_one_right (dist_nonneg : 0 ≤ idealEqLog z₀) (one n)]
  refine ⟨V, cls, fun z top e => ⟨hMatrixEqBy_28, ?_⟩⟩
  have root : Tendsto (fun n => √(ε n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hε.sqrt
  have psi : Tendsto (fun n => S.matrixPowerSeries z (T n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero, neg_zero] using (root.const_mul (idealEqLog z)).neg)
      tendsto_const_nhds (fun n => bound n z top e) fun n => (tm n).valueNonpos_14 top
  have limTop : Tendsto (fun n => S.indepCond (S.isAlgIsRing (T n)) z) atTop (𝓝 (S.indepCond (S.isAlgIsRing V) z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [zero_mul] using root.mul_const (idealEqLog z)))
    have close : dist (S.isAlgIsRing (T n)) (S.isAlgIsRing V) ≤ √(ε n) :=
      Real.le_sqrt_of_sq_le (((tm n).distLeIdealInclusion hMatrixEqBy_28).trans (cls ▸ opTgt n))
    have := mul_le_mul_of_nonneg_right close (dist_nonneg : 0 ≤ idealEqLog z)
    exact abs_sub_le_iff.2 ⟨(subLeDist_19 _ _ z).trans this, (subLeDist_19 _ _ z).trans (dist_comm (S.isAlgIsRing V) _ ▸ this)⟩
  rw [matrixPowerSeries, deg _ (by simpa only [matrixPowerSeries, add_sub_cancel_right] using psi.sub limTop), zero_sub, neg_add_cancel]

end IndepH
end APF.Ultralimits
end
end

/- P.M81492 -/
section
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial WVD

section isAsymptoticFil
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} {a a' b b' : WittVector p S}

structure SuccH (Φ : WVD.MulSubgroups S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : AnalyticAtH Φ 0 m b
  diff : AnalyticAtH Φ (-1) m (a - b)

theorem SuccH.left (hm : Monotone Φ.F) (h : SuccH Φ m a b) : AnalyticAtH Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base

theorem SuccH.midFldGt (h : SuccH Φ m a b) (h' : SuccH Φ m a' b') : SuccH Φ m (a - a') (b - b') := by
  refine ⟨by simpa [sub_eq_add_neg] using h.base.add h'.base.exAlgClos, ?_⟩
  have : a - a' - (b - b') = a - b + -(a' - b') := by ring
  rw [this]
  exact h.diff.add h'.diff.exAlgClos

theorem SuccH.mul (hm : Monotone Φ.F) (h : SuccH Φ m a b) (h' : SuccH Φ m a' b') : SuccH Φ m (a * a') (b * b') := by
  refine ⟨(h.base.mul h'.base).ofeqA (by simp), ?_⟩
  have : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  rw [this]
  exact ((h.diff.mul (h'.left hm)).ofeqA (by simp)).add ((h.base.mul h'.diff).ofeqA (by simp))

theorem SuccH.pow (hm : Monotone Φ.F) (h : SuccH Φ m a b) (e : ℕ) : SuccH Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using AnalyticAtH.ackMem, by simpa using AnalyticAtH.aevalIff⟩
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hm h
end isAsymptoticFil

def evalIffEval (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]

def differentiableOnE : Fin 2 → Fin 7 := ![0, 1]

theorem parNeZero (v k : Fin 3) : evalIffEval v k ≠ 6 := by revert v k; decide
theorem revertAckMembershipNe (k : Fin 2) : differentiableOnE k ≠ 6 := by revert k; decide
theorem ackMembershipMembership (v k : Fin 3) : evalIffEval v k ∈ ackMem := by revert v k; decide
theorem ackMembershipMembership_2 (k : Fin 2) : differentiableOnE k ∈ ackMem := by revert k; decide

theorem nEq_31 {n : ℕ} {l : Fin 7} (h : l ≠ 6) : depAux_17 n l = n := ite_eq_right h
theorem addBound_93 (m : ℕ) (l : Fin 7) : depAux_17 (m + 1) l ≤ m + 1 := by unfold depAux_17; split_ifs <;> omega
theorem nEqEq_2 (n : ℕ) (v k : Fin 3) : depA 3 n k = depAux_17 n (evalIffEval v k) := (nEq_31 (parNeZero v k)).symm
theorem nEqEq (n : ℕ) (k : Fin 2) : depA 2 n k = depAux_17 n (differentiableOnE k) := (nEq_31 (revertAckMembershipNe k)).symm

section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)

def singleAux (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (evalIffEval v i)) (differentiableOnE k)

theorem sigE (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (differentiableOnE k)) = sig v e (fun i => f (z i)) (differentiableOnE k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, differentiableOnE]

theorem singleEq_83 (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) : f (singleAux v e w k) = singleAux v e (fun l => f (w l)) k :=
  sigE v e f _ k

theorem singleEqSig (z : Fin 3 → A) (k : Fin 2) : singleAux v e (sig v e z) k = sig v e z (differentiableOnE k) := by
  have : (fun i => sig v e z (evalIffEval v i)) = z := by
    funext i
    fin_cases v <;> fin_cases i <;> rfl
  rw [singleAux, this]
end ring

section lmIff
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (v : Fin 3) (e : ℕ)

theorem sigAux_3 (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, AnalyticAtH Φ 1 m (z i)) (k : Fin 2) :
    AnalyticAtH Φ (e + 1 : ℕ) m (sig v e z (differentiableOnE k)) := by
  have h0 : AnalyticAtH Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : AnalyticAtH Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).ofeqA (by simp)
  have h2 : AnalyticAtH Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by rw [sub_eq_add_neg]; exact h1.add h0.exAlgClos
  fin_cases v <;> fin_cases k
  exacts [h1, h0, h0, h1, h2, h0]

theorem sigAux_4 (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S} (hz : ∀ i, SuccH Φ m (z i) (z' i)) (k : Fin 2) :
    SuccH Φ m (sig v e z (differentiableOnE k)) (sig v e z' (differentiableOnE k)) := by
  have h0 := hz 0
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  have h2 := h1.midFldGt h0
  fin_cases v <;> fin_cases k
  exacts [h1, h0, h0, h1, h2, h0]
end lmIff

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (p K m) in
def srMem : Pt p (Fin 2) (psIdl K (depAux_17 (m + 1))) :=
  fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k) - singleAux v e (aevalId p (depAux_17 (m + 1)) K) k

variable (K m) in
def fIff : psIdl K (depA 3 (m + 1)) →ₐ[K] psIdl K (depAux_17 (m + 1)) := rename (elimInrDep2 (evalIffEval v) (nEqEq_2 (m + 1) v))

theorem fIffEqSingle (Q : psIdl K (depA 2 (m + 1))) :
    fIff K m v (ev K _ (sigA p K m v e) Q) = ev K _ (singleAux v e (aevalId p (depAux_17 (m + 1)) K)) Q := by
  rw [sfE]
  congr 2
  funext k
  have hx : sigA p K m v e k = sig v e (aevalId p (depA 3 (m + 1)) K) (differentiableOnE k) := by fin_cases k <;> rfl
  rw [Pt.map, hx, sigE, singleAux]
  congr 1
  funext i
  exact wittEqEval (nEqEq_2 (m + 1) v) i

theorem univGt {l : Fin 7} (hl : l ≠ 6) :
    AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) 1 m (aevalId p (depAux_17 (m + 1)) K l) := by
  simpa [nEq_31 hl] using depMem3 (p := p) (dep := depAux_17 (m + 1)) (K := K) (n := m + 1) Finset.univ l m

theorem depUniv_3 (k : Fin 2) : AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (singleAux v e (aevalId p (depAux_17 (m + 1)) K) k) :=
  sigAux_3 v e monotoneDep (fun i => univGt (parNeZero v i)) k

theorem depUniv_2 (k : Fin 2) :
    AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (srMem p K m v e k) := by
  rw [srMem, sub_eq_add_neg]
  exact ((univGt (revertAckMembershipNe k)).mono monotoneDep (by omega)).add (depUniv_3 v e k).exAlgClos

theorem depAckMembership_2 (y : Pt p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ ackMem) :
    SuccH (dep10 (depAux_17 (m + 1)) K (m + 1) ackMem y) m (aevalId p (depAux_17 (m + 1)) K l)
      (Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y l) := by
  refine ⟨AnalyticAtH.coeffEqSupp (algebraMapMemDep_2 y) (y l), ?_⟩
  simpa [nEq_31 hl, hl'] using depMem9 (dep := depAux_17 (m + 1)) (n := m + 1) ackMem y l (m := m)
    (by rw [nEq_31 hl]; omega)

theorem depAckMembership (z : Fin 3 → ℤ) (k : Fin 2) :
    AnalyticAtH (dep10 (depAux_17 (m + 1)) K (m + 1) ackMem (wittVec2 p K (sig v e z))) (-1) m (srMem p K m v e k) := by
  set y := wittVec2 p K (sig v e z) with hy
  have h1 := depAckMembership_2 (m := m) y (revertAckMembershipNe k) (ackMembershipMembership_2 k)
  have h2 := sigAux_4 v e (monotoneDep_2 y) (fun i => depAckMembership_2 (m := m) y (parNeZero v i) (ackMembershipMembership v i)) k
  have h3 := (h1.midFldGt h2).diff
  have h4 : singleAux v e (Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y) k = Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y (differentiableOnE k) := by
    rw [hy, Pt.wittVecE4]
    have := singleEq_83 v e (Int.castRingHom (WittVector p (psIdl K (depAux_17 (m + 1))))) (sig v e z) k
    rw [singleEqSig] at this
    exact this.symm
  rw [singleAux] at h4
  rwa [h4, sub_self, sub_zero] at h3

theorem aevalEqEqSupport (P : psIdl K (depA 2 (m + 1))) :
    ev K _ (fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k)) P = ∑ I ∈ (isRelBind p _ K P).support,
      fIff K m v (ev K _ (sigA p K m v e) (D p K I P)) * ev K _ (srMem p K m v e) (monomial I 1) := by
  have : (fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k)) = singleAux v e (aevalId p (depAux_17 (m + 1)) K) + srMem p K m v e := by
    funext k; simp [srMem]
  rw [this, eval10 _ _ P subset_rfl]
  simp only [fIffEqSingle]

theorem fIffMemSubmodDep {P : psIdl K (depA 2 (m + 1))} {δ : ℝ} (hδ : P ∈ smDep p _ K 1 δ) (I : ProjH (depA 2 (m + 1))) :
    fIff K m v (ev K _ (sigA p K m v e) (D p K I P)) * ev K _ (srMem p K m v e) (monomial I 1) ∈
      smDep p (depAux_17 (m + 1)) K 1 ((e + 1) * δ) := by
  classical
  have h1 := depMemDep (addBound_93 m) (depUniv_3 v e) (depMem I hδ)
  have hI : (monomial I 1 : psIdl K (depA 2 (m + 1))) ∈ smDep p _ K 1 (idlEqP p 1 I) :=
    depIffSupp.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  have h2 := depMemDep (addBound_93 m) (depUniv_2 v e) hI
  rw [fIffEqSingle]
  convert mulDep h1 h2 using 2
  push_cast; ring

theorem subringMembershipMemSubmodDep (z : Fin 3 → ℤ) {θ : ℝ} {I : ProjH (depA 2 (m + 1))} (hI : θ < idlEqP p 1 I) :
    ev K _ (srMem p K m v e) (monomial I 1) ∈ smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ :=
  qDep2 (depMemSubmodDep_5 (addBound_93 m) (depAckMembership v e z) I) hI

end APF.PPM.WCP.SigDep
end
end

/- P.M87969 -/
section
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (m) in
def elimInr_9 : inrE (depAux_17 (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩

variable (p K m) in
def matZMod : psIdl K (depAux_17 (m + 1)) := X (elimInr_9 m) ^ p ^ m - X (elimInr_5 (m + 1))

theorem elimInrEqOne_2 : ((p ^ m : ℕ) : ℝ) * natBd p (elimInr_9 m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : natBd p (elimInr_9 m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring

theorem elimInrEqOne : natBd p (elimInr_5 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : natBd p (elimInr_5 (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]

theorem matrixZModMemSubmodDep_2 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (h6Aux : ω 6 = 1) : matZMod p K m ∈ smDep2 p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_9 m) (p ^ m)
    rwa [show ω (elimInr_9 m).1.1 = 1 from h4, one_mul, elimInrEqOne_2] at this
  · have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) 1
    rwa [show ω (elimInr_5 (m + 1)).1.1 = 1 from h6Aux, elimInrEqOne, pow_one, Nat.cast_one, mul_one, mul_one] at this

theorem elimInrMemSubmodDep_2 {ω : Fin 7 → ℝ} (h6Aux : ω 6 = 1) (k : ℕ) :
    (X (elimInr_5 (m + 1)) ^ k : psIdl K (depAux_17 (m + 1))) ∈ smDep2 p _ K ω k := by
  have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) k
  rwa [show ω (elimInr_5 (m + 1)).1.1 = 1 from h6Aux, elimInrEqOne, mul_one, mul_one] at this

theorem depEq_35 {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : inrE dep) (h : w.1.2 = 0) :
    algIndepEqZero dep K (wittVec2 p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (aevalId p dep K w.1.1).coeff w.1.2 = X w := by rw [← depEqCoeff (K := K), depEqQ]
  rw [algIndepEqZero, depEqCoeff, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, Pt.map, WittVector.map_coeff, wittVecE8]

theorem wittVectorEqMatrixZMod [CharP K p] (z : Fin 3 → ℤ) : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (matZMod p K m) = matZMod p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (X (elimInr_9 m)) = C (z 1 : K) + X (elimInr_9 m) := depEq_35 (sig v e z) _ rfl
  have h6Aux : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (X (elimInr_5 (m + 1))) = C (z 1 : K) + X (elimInr_5 (m + 1)) :=
    depEq_35 (sig v e z) _ rfl
  rw [matZMod, map_sub, map_pow, h4, h6Aux, add_pow_char_pow, ← map_pow, hz]
  ring

theorem matrixZModMemSubmodDep [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    matZMod p K m ^ i ∈ smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ := by
  show algIndepEqZero _ K (wittVec2 p K (sig v e z)) (matZMod p K m ^ i) ∈ smDep7 p _ K (valLtOne2 ackMem) θ
  rw [map_pow, wittVectorEqMatrixZMod]
  have h := matrixZModMemSubmodDep_2 (p := p) (K := K) (m := m) (ω := valLtOne2 ackMem) (by simp [valLtOne2, ackMem]) (by simp [valLtOne2, ackMem])
  exact qDep2 (qDep5 (powDep2 h i)) (by simpa using hi)

/-- 分情况证明下确界的归属条件。 -/
theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : psIdl K (depAux_17 (m + 1))}
    (hB : X (elimInr_9 m) ^ (p ^ m * k) * B ∈ smDep5 p _ K N) :
    X (elimInr_9 m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ) ⊓ smDep5 p _ K N) ⊔
      (smDep7 p _ K (valLtOne2 {6}) g ⊓ smDep5 p _ K N) := by
  have hB' : B ∈ smDep6 p _ K 1 (N - k) := by
    have := qMemSubmodDep_10 hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, elimInrEqOne_2, one_mul] at this
  have hx : (X (elimInr_9 m) ^ p ^ m : psIdl K (depAux_17 (m + 1))) = matZMod p K m + X (elimInr_5 (m + 1)) := by rw [matZMod, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : matZMod p K m ^ i * X (elimInr_5 (m + 1)) ^ (k - i) * B ∈ smDep5 p _ K N := by
    have h := mulDep3 (powDep2 (matrixZModMemSubmodDep_2 (p := p) (K := K) (m := m) (ω := 1) rfl rfl) i) (elimInrMemSubmodDep_2 rfl (k - i))
    convert smDep_mul_smDepLt (qDep h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact mulDep5 (valNonneg21 _) (matrixZModMemSubmodDep v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (matZMod p K m ^ i), mul_assoc]
    refine mulSmDep (valNonneg21 _) (qDep2 (qDep5 (elimInrMemSubmodDep_2 (by simp [valLtOne2]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]

omit [Fact p.Prime] in
theorem fIffEqElimInr : fIff K m v (X (succPos m)) = X (elimInr_9 m) := rename_X _ _

theorem elimInrDvdFIff {A : psIdl K (depA 3 (m + 1))} {s : ℝ} (hA : A ∈ sm101 p K m s) :
    X (elimInr_9 m) ^ (p ^ m * ⌊s⌋₊) ∣ fIff K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← fIffEqElimInr v, ← map_pow]
  refine map_dvd _ (powDvdA2 fun a ha => ?_)
  have h1 : s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m :=
    (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2

end APF.PPM.WCP.SigDep
end
end

/- P.M96923 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def supId : psIdl K (depA 2 (m + 1)) →ₐ[K] psIdl K (depAux_17 (m + 1)) :=
  ev K _ ![aevalId p (depAux_17 (m + 1)) K 0, aevalId p (depAux_17 (m + 1)) K 1]

def submodAux_314 (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (psIdl K (depAux_17 (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ

def submodAux_210 (v : Fin 3) (θ : ℝ) : Submodule K (psIdl K (depAux_17 (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, smDep4 _ K (wittVec2 p K (univToList_2 v z)) (valLtOne2 Finset.univ) θ

variable {p K m}

omit [Fact p.Prime] in
private theorem supEqEqAevalEq : supId p K m = ev K _ fun k => aevalId p (depAux_17 (m + 1)) K (SigDep.differentiableOnE k) := by
  rw [supId]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem supEq_7 {ω : Fin 7 → ℝ} {γ : ℝ} {P : psIdl K (depA 2 (m + 1))} (h : P ∈ smDep p _ K ![ω 0, ω 1] γ) :
    supId p K m P ∈ smDep p _ K ω γ := by
  have hω : ![ω 0, ω 1] = fun k => ω (SigDep.differentiableOnE k) := by funext k; fin_cases k <;> rfl
  rw [supEqEqAevalEq, SigDep.evalEqRename (SigDep.nEqEq (m + 1))]
  exact SigDep.renameSmDep _ (hω ▸ h)

/-- 分情况证明下确界的归属条件。 -/
theorem supEqMemSubmod [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : psIdl K (depA 2 (m + 1))}
    {R : psIdl K (depAux_17 (m + 1))} (hP : P ∈ sm122 p K m v e g₀) (hδ : P ∈ smDep p _ K 1 δ) (hR : R ∈ smDep p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    supId p K m P * R ∈ (submodAux_314 p K m v e θ ⊓ smDep5 p _ K N) ⊔ (smDep7 p _ K (valLtOne2 {6}) g ⊓ smDep5 p _ K N) := by
  rw [supEqEqAevalEq, SigDep.aevalEqEqSupport v e, Finset.sum_mul]
  refine sum_mem fun I _ => ?_
  have hdegAux := SigDep.qDep3 (mulDep (SigDep.fIffMemSubmodDep v e hδ I) hR) hN
  by_cases hI : θ < idlEqP p 1 I
  ·
    refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hdegAux⟩
    rw [mul_comm (SigDep.fIff K m v _), mul_assoc]
    exact mulDep5 (SigDep.valNonneg21 _) (SigDep.subringMembershipMemSubmodDep v e z hI) _
  ·
    obtain ⟨B, hB⟩ := SigDep.elimInrDvdFIff v (smIffSig.1 hP I)
    have hk : g + θ < ⌊g₀ - (e + m + 1) * idlEqP p 1 I⌋₊ := by
      have h1 : (e + m + 1 : ℝ) * idlEqP p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith [Nat.sub_one_lt_floor (g₀ - (e + m + 1) * idlEqP p 1 I)]
    rw [hB, mul_assoc, mul_assoc] at hdegAux ⊢
    exact SigDep.split v e hk hdegAux

end APF.PPM.WCP
end
end

/- P.M67784 -/
section
noncomputable section
namespace APF.PPM.WCP.SuppWt
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : psIdl K dep}

theorem smallerWeights (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ smDep6 p dep K ω' γ) : Q ∈ smDep6 p dep K ω γ' :=
  depIffSupp4.2 fun a ha => ((suppLeSumLe hω a).trans_lt (depIffSupp4.1 h a ha)).trans_le hγ

theorem qDep5 (h : Q ∈ smDep2 p dep K ω γ) : Q ∈ smDep3 p dep K ω γ :=
  depIffSupp3.2 fun a ha => (depIffSupp2.1 h a ha).ge

theorem qMemSubmodDep_13 (hω : ∀ l, 0 ≤ ω l) (Q : psIdl K dep) : Q ∈ smDep3 p dep K ω 0 :=
  depIffSupp3.2 fun a _ => degNonneg hω a

theorem depMembership_12 (ω : ι → ℝ) (v : inrE dep) : (X v : psIdl K dep) ∈ smDep2 p dep K ω (ω v.1.1 * natBd p v) :=
  depIffSupp2.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, idlEqP, Finsupp.weight_apply]

variable [DecidableEq ι]

theorem unfoldLe_3 (T : Finset ι) (l : ι) : valLtOne2 T l ≤ (1 : ι → ℝ) l := by
  unfold valLtOne2; split_ifs <;> norm_num

section point
variable {d m : ℕ}

theorem depMemFinsupp {S : Type} [CommRing S] [Algebra K S] {Φ : WVD.MulSubgroups S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p (Fin d) S} {g : ℤ} (hz : ∀ l, WVD.AnalyticAtH Φ g m (z l))
    (I : ProjH (depA d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (domDeg p I l : ℤ)) :=
  depMem7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem sumEqMul_5 (g : ℤ) (I : ProjH (depA d (m + 1))) :
    ((g * ∑ l, (domDeg p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * idlEqP p 1 I := by
  rw [depE]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem depMemSubmodDep_13 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (psIdl K dep)} {g : ℤ}
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) (I : ProjH (depA d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ smDep p dep K (valLtOne2 T) (g * idlEqP p 1 I) := by
  rw [← sumEqMul_5]
  exact qDep4 hn (depMemFinsupp (Φ := dep4 p dep K (m + 1) T) (WVD.monotoneMvP _)
    (fun c => WVD.mvPMem _ c) hz I c)

theorem depMemDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (psIdl K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) {A : psIdl K (depA d (m + 1))}
    (hA : A ∈ smDep p _ K 1 γ) : ev K _ z A ∈ smDep p dep K (valLtOne2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep2 (fun _ => le_rfl) ?_ (depMemSubmodDep_13 hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (by exact_mod_cast hg)

theorem monomialMemSubmodDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p (Fin d) (psIdl K dep)}
    (hz : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjH (depA d (m + 1))} (hI : γ < idlEqP p 1 I) :
    ev K _ z (monomial I 1) ∈ smDep4 dep K y (valLtOne2 T) γ := by
  have h := depMemFinsupp (K := K) (Φ := dep10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WVD.monotoneMvP _ hxy hP)
    (fun c => by
      show algIndepEqZero dep K y (algebraMap K _ c) ∈ (WVD.mvP14 K _).F 0
      rw [AlgHom.commutes]
      exact WVD.mvPMem _ c) hz I 1
  rw [neg_mul] at h
  have h' := depDep7 hn h
  rw [sumEqMul_5, Int.cast_one, one_mul] at h'
  exact qDep2 hI h'
end point

end APF.PPM.WCP.SuppWt
end
end

/- P.M62012 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS

abbrev sgEval {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (WCP.inrE dep)

def DepCond_16 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : SrCan dep → ℝ → Prop) : Prop :=
  ∀ S : SrCan dep, S.P.ε ≤ ε₀ → Q S C

def VolumeRealCond : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (coeffCond B (N + s)) ≤ (1 + cVImpl (Fintype.card B) * (s / N)) * volume.real (coeffCond B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (CoeffEvalH τ (c + s) (N + s)) ≤ volume.real (CoeffEvalH τ c N) + cVImpl (Fintype.card B) * (s / N) * volume.real (coeffCond B N)

def DepDepCondCond_6 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  DepCond_16 dep (coeffEqF (sgEval dep)) 1 fun S C => ∃ t, S.GeneralPositionA t C

def DepVolumeCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SrCan dep),
  S.elimInrDep_6 * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤
    (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.elimInrDep_6 * ((1 + isAdicIdeal2 (sgEval dep) * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N))

def DepPtsCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SrCan dep), ∃ V' : ℝ,
  S.elimInrDep_6 * V' ≤ (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
  V' ≤ volume.real (coeffCond (WCP.inrE dep) S.P.N) ∧
  (1 - maxAux_40 (sgEval dep) * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ V'

def DepElimInrCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SrCan dep)
  (τ : WCP.inrE dep → ℝ) (c : ℝ), ProbabilityMono.sm3 τ →
  ProbabilityMono.zMod7 S τ (c + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) ≤
    ProbabilityMono.zMod7 S τ c S.P.N + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P

def DepGeneralPositionCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : SrCan dep) t,
  S.GeneralPositionA t C₀ → ∀ (τ : WCP.inrE dep → ℝ) (c c' : ℝ), ProbabilityMono.sm3 τ →
  c + Fintype.card (WCP.inrE dep) ≤ c' + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ →
  ProbabilityMono.logLeRk S τ c * rank (S.oneLeVal t) ≤ ProbabilityMono.zMod7 S τ c' S.P.N + maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P

def DepDepCondCond_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_30 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ →
    |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ C * S.P.ε * S.X.analyticAtA S.P

def DepDepCondCond_7 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_45 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ →
    rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.analyticAtA S.P

def DepCondDepCond_2 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  DepCond_16 dep C ε₀ fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z, S.X.psIdl S.P ≤ Z → Z ≤ S.X.M S.P →
    |rank (S.existsAlgIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P

def DepMaxCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCondDepCond_2 dep C₀ (maxAux_28 (sgEval dep) C₀) 1

def DepDepCondCond_2 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_22 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ z T θ, (evalEqZero3 dep T).Nonempty →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submodDep_11 z T θ)) ≤ C * S.P.ε * S.X.analyticAtA S.P

def DepDepCondCond_3 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_37 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.subAux_74 ω γ)) (S.subDep t (S.submodDep_12 ω γ)) ≤ C * S.P.ε * S.X.analyticAtA S.P

def DepCondDepCond {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  DepCond_16 dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : sm6 α),
    (x.ForAllA fun a => S.Pair (Z a) (b a)) → (y.ForAllA fun a => S.Pair (Z a) (b a)) →
    |RLat.rel (x.eval Z) (y.eval Z) - S.X.analyticAtA S.P * (relativeFinrank (x.eval b) (y.eval b) /
      Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ C * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P

def DepMaxCond : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), DepCondDepCond dep (maxAux_15 (sgEval dep)) 1

def CardMaxSqrtCond : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) →
  0 < maxSqrt (Fintype.card B) n ε ∧ 0 < maxMaxSqrt (Fintype.card B) n ε ∧
  ∀ σ, maxMaxSqrt_2 (Fintype.card B) n ε ≤ σ → ∃ P : BindD, P.A = maxSqrt (Fintype.card B) n ε * σ ∧
    P.N = ε / maxSqrt (Fintype.card B) n ε * σ ∧ P.R = maxSqrt_2 (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.SrLam j (σ ^ 2) ∧ maxMaxSqrt (Fintype.card B) n ε ≤ P.r * volume.real (coeffCond B P.N)

def ArithConstantFamilyCond_5 : Prop := VolumeRealCond
def ArithConstantFamilyCond_11 : Prop := DepDepCondCond_6
def ArithConstantFamilyCond_4 : Prop := VolumeRealCond → DepVolumeCond
def ArithConstantFamilyCond_9 : Prop := VolumeRealCond → DepPtsCond
def ArithConstantFamilyCond_10 : Prop := VolumeRealCond → DepElimInrCond
def ArithConstantFamilyCond_6 : Prop := DepElimInrCond → DepGeneralPositionCond
def ArithConstantFamilyCond_13 : Prop := DepVolumeCond → DepDepCondCond_4
def ArithConstantFamilyCond_8 : Prop := DepPtsCond → DepDepCondCond_7
def ArithConstantFamilyCond : Prop := DepDepCondCond_4 → DepDepCondCond_7 → DepMaxCond_2
def ArithConstantFamilyCond_2 : Prop := DepMaxCond_2 → DepElimInrCond → DepGeneralPositionCond → DepDepCondCond_2
def ArithConstantFamilyCond_3 : Prop := DepMaxCond_2 → DepDepCondCond_4 → DepGeneralPositionCond → DepDepCondCond_3
def ArithConstantFamilyCond_7 : Prop := DepDepCondCond_6 → DepDepCondCond_2 → DepDepCondCond_3 → DepMaxCond_2 → DepDepCondCond_4 → DepMaxCond

end Arithmetic.E.ConstantFamily
end
end

/- P.M46456 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace APF.PPM
open Ultralimits

structure FSF (X : mat7) (R : UFTopUnif) extends IndepH R where
  exact : ∀ᶠ p in R.filterPrimes, X p.2 (A.res p.2) R.n (ζ p) (mvPolynomialIff p.1)
  normal : ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) a,
    LocU (fun ω α => E α ω) →
      (ζ p E a).rankMes = ProbabilityTheory.gaussianReal 0 (RMA.radius (ζ p E a) ^ 2).toNNReal

end APF.PPM
end
end

/- P.M60705 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
open APF.PPM.WittGeo (CardSubMemH SrCan BindD distLeAdd WittDualLift fIff evalEqZero3 eval3 forAllDataGtPair volumeEq atTopAux_4 depSurj saMvP2 atomSupEq
  oneBd17)

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff dep) E) {P : BindD}

variable (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : WittDualLift p (dep := dep) m.a.T D P.N)
abbrev depAux_50 : SrCan dep := ⟨p, W.M, κ, d.midMem, P, ok, D, m, hCutEqMin, h⟩

end Prime

end Arithmetic.G
end
end

/- P.M43051 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace HouseNormMulLeTheory
open APF MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem scaleRootsIffEval {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s,
    house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem honeA : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem hpowA (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeA
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))

end House

end HouseNormMulLeTheory

end Arithmetic
end
end
end
