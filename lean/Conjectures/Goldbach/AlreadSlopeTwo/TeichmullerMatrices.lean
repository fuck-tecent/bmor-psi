import Conjectures.Goldbach.AlreadSlopeTwo.WittVectorReduction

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

/-! 以泰希米勒代表元写出维特矩阵，检验初等变换及行列式可逆性。 逐层约化维特向量，比较模素数幂的线性作用与剩余域上的作用。 -/

section -- P.M07894
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
/-- 规定 ξ Z w (a + b) 的等价表达式。 -/ def SubmodZModCond_11 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b,
    LocU (fun ω α => Z α ω) → IsFrame w → ξ Z w (a + b) = (APF.RMA.box (ξ Z w a) (ξ Z w b))
/-- 要求 ξ Z w (t • a) = t • ξ Z w a。 -/ def SubmodZModCond_12 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (t : ℝ≥0) a, LocU (fun ω α => Z α ω) → IsFrame w → ξ Z w (t • a) = t • ξ Z w a
/-- 规定 cPair (ξ Z w a) (ξ Z w b) 的等价表达式。 -/ def SubmodZModCond_13 (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b, LocU (fun ω α => Z α ω) → IsFrame w →
    cPair (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y
/-- 规定维特向量所需满足的全称条件。 -/ def SubmodZModCond_17 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (i : τ ↪ σ) a, LocU (fun ω α => Z α ω) → IsFrame w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
/-- 要求满足 SubEqCases (ξ Z w a)。 -/ def SmMod7 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    LocU (fun ω α => Z α ω) → IsFrame w → SubEqCases (ξ Z w a)
/-- 规定 ξ Z (Matrix.of fun α l => u α * w α l) a 的等价表达式。 -/ def SubmodZModCond_10 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (u : σ → WittVectorSubfieldCarrier p), LocU (fun ω α => Z α ω) → IsFrame w → (∀ α, IsUnit (u α)) → ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
/-- 要求左端表达式等于 ξ Z w a。 -/ def SubmodZModCond_19 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (α γ : σ) (i : ℕ) (χ : WittVectorSubfieldCarrier p), α ≠ γ → LocU (fun ω α => Z α ω) → IsFrame w →
    (∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittVectorSubfieldCarrier p) ^ i * χ) • w γ)) a = ξ Z w a
/-- 规定维特向量所需满足的全称条件。 -/ def SubmodZModCond_20 (ξ : SubmodZModCarrier W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → MSS → ZMod (p ^ n)) (v : Matrix Unit A (WittVectorSubfieldCarrier p)) (j : Fin n),
    LocU (fun ω α => Z α ω) → LocU (fun ω α => Z' α ω) → IsFrame v → dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(ResGeo.H fun ω => Z α ω - Z' α ω)
/-- 根据条件分段定义 matrixAux_184。 -/ def matrixAux_184 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ) (t : ResGeo.PFC p) :
    Matrix Unit (A ⊕ B) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x = Sum.inl l then (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t else 0
/-- 要求 IsUnit g.det 等条件。 -/ def MatAlg (ξ : SubmodZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittVectorSubfieldCarrier p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → MSS → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)] [Finite I]
    (L : ∀ i, Matrix (τ i) B (WittVectorSubfieldCarrier p)) (a : ∀ i, τ i × Fin n → ℝ≥0), LocU (fun ω α => Z α ω) → (∀ i, IsFrame (L i)) →
    ∃ E : B → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) ∧ ∀ ε > 0, ∃ (Φ Ψ : W.M.toSMS.Hom W.M.toSMS) (hΦ : FMS.SubAppH Φ) (hΨ : FMS.SubAppH Ψ),
        (∀ y, isHomA hΦ (isHomA hΨ y) = y) ∧ ∀ i, SuccH (isHomA hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M32222
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
/-- 要求 SubmodZModCond_11 ξ 等条件。 -/
def ArithAllDegreesFormCond_11 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun _ ξ _ => SubmodZModCond_4 ξ → SubmodZModCond_11 ξ ∧ SubmodZModCond_12 ξ
/-- 要求满足 SubmodZModCond_13 ξ κ。 -/
def ArithAllDegreesFormCond_10 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun _ ξ κ => SubmodZModCond_4 ξ → SubmodZModCond_13 ξ κ
/-- 要求满足 SubmodZModCond_17 ξ。 -/
def ArithAllDegreesFormCond_2 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun _ ξ _ => SubmodZModCond_4 ξ → SubmodZModCond_17 ξ
/-- 要求满足 SmMod7 ξ。 -/ def SystemLeadCond_2 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun _ ξ _ => SubmodZModCond_4 ξ → SmMod7 ξ
/-- 要求 ξ Z (M * w) a = ξ Z w a。 -/ def MatrixIsUnitCond : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmodZModCond_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittVectorSubfieldCarrier p)) (a : σ × Fin n → ℝ≥0), IsUnit M.det →
    (∀ E : σ → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)),
      LocU (fun ω α => Z α ω) → IsFrame w → ξ Z (M * w) a = ξ Z w a
/-- 要求左端表达式等于 ζ E a。 -/ def SubmodZModCond_6 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmodZModCond_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (t : σ → (ResGeo.PFC p)ˣ),
    LocU (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α => WittVector.teichmuller p (t α : ResGeo.PFC p)) a = ζ E a
/-- 要求 ξ E (Matrix.diagonal u) a = ζ E a。 -/
def SubmodZModCond_18 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmodZModCond_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (u : σ → WittVectorSubfieldCarrier p),
    LocU (fun ω α => E α ω) → (∀ α, (p : WittVectorSubfieldCarrier p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a
/-- 要求满足 SubmodZModCond_10 ξ。 -/ def ArithAllDegreesFormCond_3 : Prop := PrimeSubfieldCond_2 → MatrixIsUnitCond → SubmodZModCond_6 → SubmodZModCond_18 →
  PrimeNeZeroCond_5 fun _ ξ _ => SubmodZModCond_4 ξ → SubmodZModCond_10 ξ
/-- 要求左端表达式等于 ζ E a。 -/
def SubmodZModCond_9 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmodZModCond_4 ξ → SubmodZModCond_10 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ : WittVectorSubfieldCarrier p), α ≠ γ →
    LocU (fun ω α => E α ω) → (∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)).updateRow α (Pi.single α (1 : WittVectorSubfieldCarrier p) + ((p : WittVectorSubfieldCarrier p) ^ i * χ) • (Pi.single γ (1 : WittVectorSubfieldCarrier p) : σ → WittVectorSubfieldCarrier p))) a = ζ E a
/-- 要求满足 SubmodZModCond_19 ξ。 -/
def ArithAllDegreesFormCond_4 : Prop := PrimeSubfieldCond_2 → MatrixIsUnitCond → SubmodZModCond_9 → PrimeNeZeroCond_5 fun _ ξ _ => SubmodZModCond_4 ξ → SubmodZModCond_10 ξ →
  SubmodZModCond_19 ξ
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M63975
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF Arithmetic.AllDegreesForm
namespace ArithAllDegreesFormCond_3
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明 (p : WittVectorSubfieldCarrier p) ∣ x。 -/
theorem zDivisibility {x : WittVectorSubfieldCarrier p} (hx : x.coeff 0 = 0) : (p : WittVectorSubfieldCarrier p) ∣ x := by
  have hkerAux : x ∈ RingHom.ker (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* ResGeo.PFC p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hkerAux
/-- 用维特向量定义 subfieldAux_84。 -/ def subfieldAux_84 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (ResGeo.PFC p)ˣ :=
  (hu.map (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* ResGeo.PFC p)).unit
/-- 求出 (subfieldAux_84 hu : ResGeo.PFC p) 的等价表达式。 -/
theorem subfieldEqCoeff {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (subfieldAux_84 hu : ResGeo.PFC p) = u.coeff 0 := by
  simp [subfieldAux_84, WittVector.constantCoeff_apply]
/-- 用维特向量定义 wittVectorTeichmuller_4。 -/ def wittVectorTeichmuller_4 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : WittVectorSubfieldCarrier p :=
  WittVector.teichmuller p (((subfieldAux_84 hu)⁻¹ : (ResGeo.PFC p)ˣ) : ResGeo.PFC p) * u
/-- 改写后证明维特向量的等式。 -/ theorem wittVectorEqU {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) :
    WittVector.teichmuller p (subfieldAux_84 hu : ResGeo.PFC p) * wittVectorTeichmuller_4 hu = u := by
  rw [wittVectorTeichmuller_4, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
/-- 改写后证明 (wittVectorTeichmuller_4 hu).coeff 0 = 1。 -/
theorem coeffEqOne_8 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (wittVectorTeichmuller_4 hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, wittVectorTeichmuller_4, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← subfieldEqCoeff hu, Units.inv_mul]
/-- 改写后证明关于维特向量的断言。 -/
theorem subDivisibility_6 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : (p : WittVectorSubfieldCarrier p) ∣ wittVectorTeichmuller_4 hu - 1 := by
  apply zDivisibility
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply, coeffEqOne_8, sub_self]
/-- 证明 (wittVectorTeichmuller_4 hu) 的可逆性。 -/ theorem isUnitAux_36 {u : WittVectorSubfieldCarrier p} (hu : IsUnit u) : IsUnit (wittVectorTeichmuller_4 hu) :=
  ((subfieldAux_84 hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu
/-- 逐点验证 IsFrame (Matrix.diagonal v * w)。 -/ theorem matrixDiagonal_2 {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → WittVectorSubfieldCarrier p}
    (hvAux : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) : IsFrame (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply, hvAux, one_mul, WittVector.constantCoeff_apply]
  unfold IsFrame
  rw [hrows]
  exact hw
end ArithAllDegreesFormCond_3
open ArithAllDegreesFormCond_3 in
/-- 利用外延性证明条件 ArithAllDegreesFormCond_3。 -/ theorem subfieldMatrix : ArithAllDegreesFormCond_3 := by
  intro hNlt lamAux_84 constantCoeffApply hOne p _ _ W n ζ ξ κ hn hp2 hex hdescAux hT A σ _ _ _ Z w a u hZImpl hw hu
  classical
  set t : σ → (ResGeo.PFC p)ˣ := fun α => subfieldAux_84 (hu α)
  set v : σ → WittVectorSubfieldCarrier p := fun α => wittVectorTeichmuller_4 (hu α)
  have hmat : (Matrix.of fun α l => u α * w α l) = Matrix.diagonal (fun α => WittVector.teichmuller p (t α : ResGeo.PFC p)) * (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, wittVectorEqU]
  have matrixAux_964 : IsUnit (Matrix.diagonal fun α => WittVector.teichmuller p (t α : ResGeo.PFC p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have hIsUnitEqBy_2 : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => isUnitAux_36 (hu α)
  rw [hmat, lamAux_84 hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT _ a matrixAux_964
      (fun E hE => constantCoeffApply hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT E a t hE) Z _ hZImpl
      (matrixDiagonal_2 (fun α => coeffEqOne_8 (hu α)) hw), lamAux_84 hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT _ a hIsUnitEqBy_2
      (fun E hE => hOne hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT E a v hE fun α => subDivisibility_6 (hu α)) Z w hZImpl hw]
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M26073
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
/-- 要求左端表达式等于 ζ E a。 -/ def SubmodZModCond_14 : Prop := PrimeSubfieldCond_2 → MatrixIsUnitCond → SubmodZModCond_6 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ =>
  SubmodZModCond_4 ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
    (t : ResGeo.PFC p), α ≠ γ → LocU (fun ω α => E α ω) → (∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)).updateRow α
      (Pi.single α (1 : WittVectorSubfieldCarrier p) + ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p t) • (Pi.single γ (1 : WittVectorSubfieldCarrier p) : σ → WittVectorSubfieldCarrier p)))
      a = ζ E a
/-- 要求 ξ E (Matrix.diagonal u) a = ζ E a。 -/
def SubmodZModCond_5 : Prop := PrimeSubfieldCond_2 → ArithAllDegreesFormCond_11 → ArithAllDegreesFormCond_2 → ArithAllDegreesFormCond_10 → MatrixIsUnitCond → SubmodZModCond_6 → SubmodZModCond_14 →
  PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmodZModCond_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (u : σ → WittVectorSubfieldCarrier p),
    LocU (fun ω α => E α ω) → (∀ α, (p : WittVectorSubfieldCarrier p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M55859
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace SubmodZModCond_5
variable {p : ℕ} [Fact p.Prime]
/-- 逐点验证 IsFrame M。 -/ theorem isUnitWittVector {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (WittVectorSubfieldCarrier p)}
    (hM : IsUnit M.det) : IsFrame M := by
  have hdetAux : IsUnit ((WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* ResGeo.PFC p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hdetAux)
  unfold IsFrame
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]
/-- 改写后证明 IsFrame (Matrix.diagonal d)。 -/
theorem matrixDiagonal {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → WittVectorSubfieldCarrier p} (hd : ∀ r, IsUnit (d r)) : IsFrame (Matrix.diagonal d) :=
  isUnitWittVector (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)
/-- 改写后证明 v 的可逆性。 -/ theorem isUnitAux_21 {v : WittVectorSubfieldCarrier p} (hvAux : (p : WittVectorSubfieldCarrier p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := hvAux
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero
/-- 分情况证明 subMemL f (m + c) ≤ subMemL f m。 -/ theorem subMembershipBound_3 {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : subMemL f (m + c) ≤ subMemL f m := by
  unfold subMemL
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]
/-- 求出 Matrix.transvection x y s 的等价表达式。 -/
theorem matrixTransvection_2 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (s : WittVectorSubfieldCarrier p) : Matrix.transvection x y s =
      (1 : Matrix ρ ρ (WittVectorSubfieldCarrier p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → WittVectorSubfieldCarrier p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases hLogBound_51 : l = y
      · subst hLogBound_51; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, hLogBound_51, Ne.symm hl, Ne.symm hLogBound_51]
  · simp [Matrix.transvection, hr, Ne.symm hr]
/-- 根据条件分段定义 transvectionAux_2。 -/
def transvectionAux_2 {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (WittVectorSubfieldCarrier p)ˣ) : ρ → WittVectorSubfieldCarrier p :=
  fun r => if r = x then (v : WittVectorSubfieldCarrier p) else if r = y then ((v⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) else 1
/-- 求出 Matrix.diagonal (transvectionAux_2 x y v) 的等价表达式。 -/
theorem matrixEq_395 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (v : (WittVectorSubfieldCarrier p)ˣ) :
    Matrix.diagonal (transvectionAux_2 x y v) = Matrix.transvection x y (v : WittVectorSubfieldCarrier p) *
      (Matrix.transvection y x (-((v⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p)) * (Matrix.transvection x y (v : WittVectorSubfieldCarrier p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1))))) := by
  rw [show Matrix.transvection x y (-1 : WittVectorSubfieldCarrier p) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have hvAux : (v : WittVectorSubfieldCarrier p) * ((v⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, transvectionAux_2, Matrix.diagonal_apply]
    by_cases hLogLeLx : l = x
    · rw [hLogLeLx]; simp [hxy.symm]
    · by_cases hLogBound_51 : l = y
      · rw [hLogBound_51]; simp [hxy, hvAux]
      · simp [Ne.symm hLogLeLx, Ne.symm hLogBound_51]
  · by_cases hryImpl : r = y
    · rw [hryImpl]
      simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, transvectionAux_2, Matrix.diagonal_apply]
      by_cases hLogLeLx : l = x
      · rw [hLogLeLx]; simp [hxy.symm]
      · by_cases hLogBound_51 : l = y
        · rw [hLogBound_51]; simp [hxy, hxy.symm]
        · simp [Ne.symm hLogLeLx, Ne.symm hLogBound_51]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx, Matrix.transvection_mul_apply_of_ne _ _ _ _ hryImpl,
        transvectionAux_2, Matrix.diagonal_apply, Matrix.one_apply, hrx, hryImpl, ite_false]
section stepCan
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0)
/-- 要求 IsUnit M.det 等条件。 -/ def DifferentiableIcc (M : Matrix ρ ρ (WittVectorSubfieldCarrier p)) : Prop :=
  IsUnit M.det ∧ ∀ E : ρ → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) → ξ E M b = ζ E b
/-- 要求 ξ Z (M * w) b = ξ Z w b。 -/ def MatrixSubmodCond_15 : Prop :=
  ∀ M : Matrix ρ ρ (WittVectorSubfieldCarrier p), DifferentiableIcc ζ ξ b M → ∀ (Z : ρ → MSS → ZMod (p ^ n)) (w : Matrix ρ ρ (WittVectorSubfieldCarrier p)),
    LocU (fun ω α => Z α ω) → IsFrame w → ξ Z (M * w) b = ξ Z w b
/-- 要求左端表达式等于 ζ E b。 -/ def SubfieldSubMembershipCond : Prop :=
  ∀ (x y : ρ) (c : ℕ) (t : ResGeo.PFC p), x ≠ y → (∀ m, subMemL (fun j => b (x, j)) (m + c) ≤ subMemL (fun j => b (y, j)) m) →
    ∀ E : ρ → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) →
      ξ E ((1 : Matrix ρ ρ (WittVectorSubfieldCarrier p)).updateRow x (Pi.single x (1 : WittVectorSubfieldCarrier p) +
        ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t) • (Pi.single y (1 : WittVectorSubfieldCarrier p) : ρ → WittVectorSubfieldCarrier p))) b = ζ E b
variable {ζ ξ b}
/-- 化简后得到 DifferentiableIcc ζ ξ b 1。 -/ theorem baseAux_10 (h : BaseSubmodZModRuleData ζ ξ) : DifferentiableIcc ζ ξ b 1 :=
  ⟨by simp, fun E hE => h.base E b hE⟩
/-- 改写后证明 DifferentiableIcc ζ ξ b (M * M')。 -/
theorem DifferentiableIcc.mul (hR : MatrixSubmodCond_15 ζ ξ b) {M M' : Matrix ρ ρ (WittVectorSubfieldCarrier p)} (hM : DifferentiableIcc ζ ξ b M)
    (hM' : DifferentiableIcc ζ ξ b M') : DifferentiableIcc ζ ξ b (M * M') := ⟨by rw [Matrix.det_mul]; exact hM.1.mul hM'.1, fun E hE => by
    rw [hR M hM E M' hE (isUnitWittVector hM'.1)]; exact hM'.2 E hE⟩
/-- 逐步推得 DifferentiableIcc ζ ξ b M'。 -/
theorem DifferentiableIcc.transvectionA (h : BaseSubmodZModRuleData ζ ξ) {M M' : Matrix ρ ρ (WittVectorSubfieldCarrier p)} (hM : DifferentiableIcc ζ ξ b M) (hdetAux : IsUnit M'.det)
    (hc : ∀ x y, (p : WittVectorSubfieldCarrier p) ^ n ∣ M x y - M' x y) : DifferentiableIcc ζ ξ b M' :=
  ⟨hdetAux, fun E hE => (h.congr E M M' b hE (isUnitWittVector hM.1) hc).symm.trans (hM.2 E hE)⟩
/-- 改写后证明关于维特向量的断言。 -/ theorem matrixTransvection_3 (hS : SubfieldSubMembershipCond ζ ξ b) {x y : ρ} (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (c : ℕ)
    (t : ResGeo.PFC p) : DifferentiableIcc ζ ξ b (Matrix.transvection x y ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) := by
  refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one, fun E hE => ?_⟩
  rw [matrixTransvection_2 hxy]
  exact hS x y c t hxy (fun m => by simp only [hb]; exact subMembershipBound_3 _ m c) E hE
/-- 用归纳法证明关于矩阵的断言。 -/
theorem matrixTransvection (h : BaseSubmodZModRuleData ζ ξ) (hR : MatrixSubmodCond_15 ζ ξ b) (hS : SubfieldSubMembershipCond ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (s : WittVectorSubfieldCarrier p) : DifferentiableIcc ζ ξ b (Matrix.transvection x y s) := by
  suffices key : ∀ d j, n ≤ j + d → ∀ s : WittVectorSubfieldCarrier p, DifferentiableIcc ζ ξ b (Matrix.transvection x y ((p : WittVectorSubfieldCarrier p) ^ j * s)) by
    simpa using key n 0 (by omega) s
  intro d
  induction d with
  | zero =>
    intro j hj s
    refine (baseAux_10 h).transvectionA h (by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one) fun r l => ?_
    have hdvd : (p : WittVectorSubfieldCarrier p) ^ n ∣ (p : WittVectorSubfieldCarrier p) ^ j * s := (pow_dvd_pow _ (by omega)).mul_right s
    simp only [Matrix.transvection, Matrix.add_apply, sub_add_cancel_left, Matrix.single_apply]
    split_ifs <;> simp [hdvd]
  | succ d ih =>
    intro j hj s
    obtain ⟨s', hs'⟩ := ArithAllDegreesFormCond_3.zDivisibility (x := s - WittVector.teichmuller p (s.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self])
    have hsplit : (p : WittVectorSubfieldCarrier p) ^ j * s =
        (p : WittVectorSubfieldCarrier p) ^ j * WittVector.teichmuller p (s.coeff 0) + (p : WittVectorSubfieldCarrier p) ^ (j + 1) * s' := by
      rw [pow_succ, mul_assoc, ← hs']; ring
    rw [hsplit, ← Matrix.transvection_mul_transvection_same _ _ hxy]
    exact (matrixTransvection_3 hS hxy hb j _).mul hR (ih (j + 1) (by omega) s')
/-- 改写后证明关于矩阵的断言。 -/ theorem matrixDiagonal_3 (h : BaseSubmodZModRuleData ζ ξ) (hR : MatrixSubmodCond_15 ζ ξ b) (hS : SubfieldSubMembershipCond ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (v : (WittVectorSubfieldCarrier p)ˣ) : DifferentiableIcc ζ ξ b (Matrix.diagonal (transvectionAux_2 x y v)) := by
  have T := matrixTransvection h hR hS hxy hb
  have T' := matrixTransvection h hR hS hxy.symm fun j => (hb j).symm
  rw [matrixEq_395 hxy]
  exact (T _).mul hR ((T' _).mul hR ((T _).mul hR ((T _).mul hR ((T' _).mul hR (T _)))))
/-- 用归纳法证明矩阵的归属条件。 -/
theorem matrixGtProd_2 (h : BaseSubmodZModRuleData ζ ξ) (hR : MatrixSubmodCond_15 ζ ξ b) {ι : Type} (s : Finset ι) (f : ι → ρ → WittVectorSubfieldCarrier p)
    (hf : ∀ k ∈ s, DifferentiableIcc ζ ξ b (Matrix.diagonal (f k))) : DifferentiableIcc ζ ξ b (Matrix.diagonal fun r => ∏ k ∈ s, f k r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using baseAux_10 h
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    rw [← Matrix.diagonal_mul_diagonal]
    exact (hf k (Finset.mem_insert_self k s)).mul hR (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk'))
end stepCan
section Points
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n}
/-- 用和式定义 transvectionAux_3。 -/ def transvectionAux_3 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, ∑ j, ∑ j', (a (β, j) : ℝ) * Ultralimits.cardEqT σ n κ (β, j) (β, j') * a (β, j')
/-- 给出 frameAux_41 的逐点定义。 -/ def frameAux_41 {σ B : Type} (a : σ × Fin n → ℝ≥0) : (σ ⊕ B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun _ => 0) q.1
/-- 给出 elimAux_87 的逐点定义。 -/ def elimAux_87 {σ B : Type} (a : σ × Fin n → ℝ≥0) (t : ℝ≥0) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun _ => 0) (fun r => t * a (r.1, q.2)) q.1
/-- 根据条件分段定义 elimAux_52。 -/ def elimAux_52 {σ B : Type} [DecidableEq B] (a : σ × Fin n → ℝ≥0) (i : B) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun r => if r.2 = i then a (r.1, q.2) else 0) q.1
/-- 逐步推得 ξ Z w 0 = 0。 -/ theorem valueEqZero_436 (hsmulA : SubmodZModCond_12 ξ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix ρ A (WittVectorSubfieldCarrier p)) (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w) : ξ Z w 0 = 0 := by
  have h0 : (0 : ρ × Fin n → ℝ≥0) = (0 : ℝ≥0) • (0 : ρ × Fin n → ℝ≥0) := (zero_smul _ _).symm
  calc ξ Z w 0 = ξ Z w ((0 : ℝ≥0) • 0) := congrArg (ξ Z w) h0
    _ = (0 : ℝ≥0) • ξ Z w 0 := hsmulA Z w 0 0 hZImpl hw
    _ = 0 := zero_smul' _
/-- 利用外延性证明 ξ Z w b = ξ Z w' b。 -/ theorem submatrixMatrixEq (hsub : SubmodZModCond_17 ξ) {A ρ τ : Type} [Fintype A] [DecidableEq A] [Fintype ρ] [Fintype τ]
    (Z : A → MSS → ZMod (p ^ n)) {w w' : Matrix ρ A (WittVectorSubfieldCarrier p)} (e : τ ↪ ρ) {b : ρ × Fin n → ℝ≥0}
    (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w) (hw' : IsFrame w') (hb : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (mulLeAdd : ∀ t, w (e t) = w' (e t)) : ξ Z w b = ξ Z w' b := by
  have hsmImpl : w.submatrix e id = w'.submatrix e id := Matrix.ext fun t l => congrFun (mulLeAdd t) l
  exact (hsub Z w e b hZImpl hw hb).trans ((congrArg (fun M => ξ Z M _) hsmImpl).trans (hsub Z w' e b hZImpl hw' hb).symm)
/-- 分情况证明左端表达式等于 ξ E (Matrix.diagonal d) a。 -/
theorem elimEqMatrix_2 (h : BaseSubmodZModRuleData ζ ξ) (hsub : SubmodZModCond_17 ξ) {σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B]
    [DecidableEq B] (E : σ → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n)) (hE : LocU (fun ω α => E α ω))
    (hEV : LocU (fun ω α => Sum.elim E V α ω)) {d : σ → WittVectorSubfieldCarrier p} {g : B → WittVectorSubfieldCarrier p} (hd : ∀ β, IsUnit (d β))
    (hg : ∀ r, IsUnit (g r)) (a : σ × Fin n → ℝ≥0) : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim d g)) (frameAux_41 a) = ξ E (Matrix.diagonal d) a := by
  have torsionPoints : ∀ r, IsUnit (Sum.elim d g r) := fun r => by rcases r with β | r; exacts [hd β, hg r]
  refine (hsub (Sum.elim E V) _ (Function.Embedding.inl) _ hEV (matrixDiagonal torsionPoints) (fun q hq => by
    rcases q with ⟨β | r, j⟩
    · exact absurd ⟨β, rfl⟩ hq
    · rfl)).trans ?_
  set L : Matrix σ (σ ⊕ B) ℤ := Matrix.of fun β x => if x = Sum.inl β then 1 else 0
  have hLE : ∀ β ω, ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω = E β ω := by
    intro β ω
    simp [L]
  have hLU : LocU (fun ω β => ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω) := by
    simp only [hLE]; exact hE
  have hpullImpl := h.pull (Sum.elim E V) L (Matrix.diagonal d) a hEV hLU (matrixDiagonal hd)
  simp only [hLE] at hpullImpl
  refine (Eq.trans ?_ hpullImpl.symm)
  congr 1
  refine Matrix.ext fun β x => ?_
  rcases x with β' | r
  · by_cases hβ : β = β' <;> simp [L, Matrix.diagonal_apply, hβ, Matrix.mul_apply]
  · simp [L, Matrix.diagonal_apply, Matrix.mul_apply]
/-- 改写后证明和式的等式。 -/ theorem sumEqMin {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (c : ρ × Fin n → ℝ≥0) :
    ∑ x, ∑ y, (c x : ℝ) * Ultralimits.cardEqT ρ n κ x y * c y = ∑ r, ∑ j, ∑ j', (c (r, j) : ℝ) * Ultralimits.cardEqT ρ n κ (r, j) (r, j') * c (r, j') := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single r fun r' hr' =>
    Finset.sum_eq_zero fun j' _ => by simp [Ultralimits.cardEqT, Ne.symm hr']]
/-- 改写后证明和式的等式。 -/ theorem elimAux_88 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) (N : ℕ) (t : ℝ≥0) :
    ∑ x, ∑ y, (elimAux_87 (B := Fin N) a t x : ℝ) * Ultralimits.cardEqT (σ ⊕ σ × Fin N) n κ x y *
      elimAux_87 (B := Fin N) a t y = (t : ℝ) ^ 2 * N * transvectionAux_3 κ a := by
  rw [sumEqMin, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [elimAux_87, transvectionAux_3, Ultralimits.cardEqT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring
omit [NeZero p] in
/-- 逐点验证 Matrix.diagonal f r = Matrix.diagonal f' r。 -/
theorem matrixEq_459 {ρ : Type} [DecidableEq ρ] {f f' : ρ → WittVectorSubfieldCarrier p} {r : ρ} (h : f r = f' r) :
    Matrix.diagonal f r = Matrix.diagonal f' r := by
  funext l
  simp only [Matrix.diagonal_apply, h]
/-- 用多项式估计证明 (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)。 -/ theorem powBoundAux_483 (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]
/-- 以 4 * transvectionAux_3 κ a / N 为上界。 -/
theorem oneLeCard {κ : ℝ} (h : BaseSubmodZModRuleData ζ ξ) (haddAux : SubmodZModCond_11 ξ) (hsmulA : SubmodZModCond_12 ξ) (hsub : SubmodZModCond_17 ξ)
    (transvectionAux_6 : SubmodZModCond_13 ξ κ) (hR : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), MatrixSubmodCond_15 ζ ξ b)
    (hS : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), SubfieldSubMembershipCond ζ ξ b)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) {u : σ → WittVectorSubfieldCarrier p}
    (hE : LocU (fun ω α => E α ω)) (hu : ∀ β, IsUnit (u β)) (N : ℕ) (hN : 0 < N) :
    dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 ≤ 4 * transvectionAux_3 κ a / N := by
  classical
  obtain ⟨V, hV, -, -⟩ := h.indepFunGt (B := σ × Fin N) E E hE hE
  set g : σ × Fin N → WittVectorSubfieldCarrier p := fun r => (((hu r.1).unit⁻¹ : (WittVectorSubfieldCarrier p)ˣ) : WittVectorSubfieldCarrier p) with finitePlaceLog_9
  have hg : ∀ r, IsUnit (g r) := fun r => Units.isUnit _
  have hUf : IsFrame (Matrix.diagonal (Sum.elim u g)) := matrixDiagonal fun r => by rcases r with β | r; exacts [hu β, hg r]
  have h1f : IsFrame (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittVectorSubfieldCarrier p)) := isUnitWittVector (by simp)
  have hElim3 : ∀ i, ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (elimAux_52 a i) = ξ (Sum.elim E V) 1 (elimAux_52 a i) := by
    intro i
    have hk := matrixGtProd_2 (b := elimAux_52 a i) h (hR _) Finset.univ
      (fun β => transvectionAux_2 (Sum.inl β) (Sum.inr (β, i)) (hu β).unit)
      (fun β _ => matrixDiagonal_3 h (hR _) (hS _) Sum.inl_ne_inr (fun j => by simp [elimAux_52]) _)
    refine (submatrixMatrixEq hsub _ (Function.Embedding.sumMap (Function.Embedding.refl σ)
      (Function.Embedding.sectL σ i)) hV hUf (isUnitWittVector hk.1) ?_ ?_).trans
      ((hk.2 _ hV).trans (h.base _ _ hV).symm)
    · rintro ⟨β | ⟨β, i'⟩, j⟩ hq
      · exact absurd ⟨Sum.inl β, rfl⟩ hq
      · by_cases hi : i' = i
        · subst hi; exact absurd ⟨Sum.inr β, rfl⟩ hq
        · simp [elimAux_52, hi]
    · rintro (β | β) <;> refine matrixEq_459 ?_ <;>
        simp [transvectionAux_2, Finset.prod_ite_eq, finitePlaceLog_9, Function.Embedding.sumMap]
  have hallAux : ∀ s : Finset (Fin N), ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (∑ i ∈ s, elimAux_52 a i) =
      ξ (Sum.elim E V) 1 (∑ i ∈ s, elimAux_52 a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (valueEqZero_436 hsmulA _ _ hV hUf).trans (valueEqZero_436 hsmulA _ _ hV h1f).symm
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (haddAux _ _ _ _ hV hUf).trans ((congrArg₂ (APF.RMA.box · ·) (hElim3 i) ih).trans (haddAux _ _ _ _ hV h1f).symm)
  have spanUniv_33 : ((N : ℝ≥0)⁻¹) • ∑ i : Fin N, elimAux_52 a i = frameAux_41 a + elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹ := by
    funext q
    rcases q with ⟨β | ⟨β, i'⟩, j⟩
    · simp [elimAux_52, frameAux_41, elimAux_87, Finset.sum_apply]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne') _
    · simp [elimAux_52, frameAux_41, elimAux_87, Finset.sum_apply]
  have heq : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (frameAux_41 a + elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (frameAux_41 a + elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹) := by
    rw [← spanUniv_33]
    exact (hsmulA _ _ _ _ hV hUf).trans ((congrArg _ (hallAux Finset.univ)).trans (hsmulA _ _ _ _ hV h1f).symm)
  have prodMulDistribHprod : (APF.RMA.box (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (frameAux_41 a))
        (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹))) =
      (APF.RMA.box (ξ (Sum.elim E V) 1 (frameAux_41 a)) (ξ (Sum.elim E V) 1 (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹))) :=
    (haddAux _ _ _ _ hV hUf).symm.trans (heq.trans (haddAux _ _ _ _ hV h1f))
  have hX := elimEqMatrix_2 h hsub E V hE hV hu hg a
  have h1 : (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittVectorSubfieldCarrier p)) =
      Matrix.diagonal (Sum.elim (fun _ : σ => (1 : WittVectorSubfieldCarrier p)) fun _ : σ × Fin N => 1) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext r
    rcases r with β | r <;> rfl
  have hY : ξ (Sum.elim E V) 1 (frameAux_41 a) = ζ E a := (congrArg (fun M => ξ (Sum.elim E V) M (frameAux_41 a)) h1).trans
      ((elimEqMatrix_2 h hsub E V hE hV (fun _ => isUnit_one) (fun _ => isUnit_one) a).trans
        (by rw [Matrix.diagonal_one]; exact h.base E a hE))
  have hm : ∀ w : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittVectorSubfieldCarrier p), IsFrame w →
      radius (ξ (Sum.elim E V) w (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 = 1 / N * transvectionAux_3 κ a := by
    intro w hw
    rw [← ZeroSpace.matEqPow]
    refine (transvectionAux_6 _ _ _ _ hV hw).trans ((elimAux_88 κ a N _).trans ?_)
    have hLogBound : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    push_cast
    field_simp
  have hXY : dist (ξ E (Matrix.diagonal u) a) (ζ E a) ≤ radius (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
        radius (ξ (Sum.elim E V) 1 (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) := by
    rw [← hX, ← hY]
    refine (dist_triangle _ (APF.RMA.box (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (frameAux_41 a))
      (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹))) _).trans ?_
    rw [dist4, prodMulDistribHprod, dist_comm, dist4]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2
      ≤ (radius (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
          radius (ξ (Sum.elim E V) 1 (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹))) ^ 2 := pow_le_pow_left₀ dist_nonneg hXY 2
    _ ≤ 2 * (radius (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 +
          radius (ξ (Sum.elim E V) 1 (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2) := powBoundAux_483 _ _
    _ = 4 * transvectionAux_3 κ a / N := by
      rw [hm _ hUf, hm _ h1f]
      ring
end Points
end SubmodZModCond_5
open SubmodZModCond_5 in
/-- 由双向不等式得到条件 SubmodZModCond_5。 -/ theorem keyAux : SubmodZModCond_5 := by
  intro hNlt hASImpl hSub fderivAux_19 lamAux_84 hTU hTS p _ _ W n ζ ξ κ hn hp2 hex hdescAux hT σ _ _ E a u hE hu1
  obtain ⟨hAdd, hVarArithEq⟩ := hASImpl hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT
  have key := fun (N : ℕ) (hN : 0 < N) => oneLeCard hdescAux hAdd hVarArithEq (hSub hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT)
    (fderivAux_19 hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT) 
    (fun b M hM Z w hZImpl hw => lamAux_84 hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT M b hM.1 hM.2 Z w hZImpl hw)
    (fun b x y c t hxy hl E' hEImpl => hTS hNlt lamAux_84 hTU p W n ζ ξ κ hn hp2 hex hdescAux hT E' b x y c t hxy hEImpl hl)
    E a hE (fun β => isUnitAux_21 (hu1 β)) N hN
  refine eq_of_dist_eq_zero (le_antisymm (not_lt.1 fun hpos => ?_) dist_nonneg)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * transvectionAux_3 κ a / dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2)
  have h1 := key (N + 1) N.succ_pos
  have hd2Impl : 0 < dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 := by positivity
  rw [div_lt_iff₀ hd2Impl] at hN
  rw [le_div_iff₀ (by positivity)] at h1
  push_cast at h1
  nlinarith
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M49097
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
/-- 规定维特向量所需满足的全称条件。 -/ def MatrixCond_24 : Prop := PrimeNeZeroCond_5 fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  MatAlg ξ (1 : Matrix B B (WittVectorSubfieldCarrier _)) ∧ ∀ g h : Matrix B B (WittVectorSubfieldCarrier _), MatAlg ξ g → MatAlg ξ h → MatAlg ξ (g * h)
/-- 要求满足 MatAlg ξ h。 -/ def MatrixCond_21 : Prop := PrimeNeZeroCond_5 fun {p} _ _ {_} {n} _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (WittVectorSubfieldCarrier p)), (∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) → MatAlg ξ g → MatAlg ξ h
/-- 规定维特向量所需满足的全称条件。 -/ def MatrixTransvectionCond : Prop := PrimeNeZeroCond_5 fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → MatAlg ξ (Matrix.transvection a b (c : WittVectorSubfieldCarrier p))
/-- 规定维特向量所需满足的全称条件。 -/ def SubfieldMatrixCond : Prop := PrimeNeZeroCond_5 fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (ResGeo.PFC p)ˣ), MatAlg ξ (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : ResGeo.PFC p))))
/-- 要求满足 SubmodZModCond_4 ξ。 -/ def MatrixDetCond_9 : Prop := PrimeMatrixCond_7 → PrimeNeZeroCond_5 fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittVectorSubfieldCarrier p)), g.det = 1 → MatAlg ξ g) → SubmodZModCond_4 ξ
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M90041
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
/-- 以 Matrix.of fun _ => r 定义此量。 -/
def matrixAux_460 {A : Type} (r : A → WittVectorSubfieldCarrier p) : Matrix Unit A (WittVectorSubfieldCarrier p) := Matrix.of fun _ => r
/-- 用差定义 isLtAux_3。 -/ def isLtAux_3 (j : Fin n) : Fin n := ⟨n - 1, by have := j.isLt; omega⟩
/-- 规定维特向量所需满足的全称条件。 -/ def SubmodZModCond_34 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (V : MSS → ZMod (p ^ n)) (v : A → WittVectorSubfieldCarrier p)
    (j : Fin n), LocU (fun ω α => Sum.elim Z (fun _ : Unit => V) α ω) → IsFrame (matrixAux_460 v) →
    (APF.RMA.box (APF.RMA.box (ξ (Sum.elim Z fun _ : Unit => V) (matrixAux_460 (Sum.elim v 0)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z fun _ : Unit => V) (matrixAux_460 (Sum.elim 0 1))
          (fun q => if (q.2 : ℕ) + j + 2 = n then 1 else 0)))
      (ξ (Sum.elim Z fun _ : Unit => V) (matrixAux_460 (Sum.elim 0 1)) (Pi.single ((), isLtAux_3 j) 1))) =
    (APF.RMA.box (ξ (Sum.elim Z fun _ : Unit => V) (matrixAux_460 (Sum.elim ((p : WittVectorSubfieldCarrier p) ^ (n - 1 - j) • v) 1))
        (Pi.single ((), isLtAux_3 j) 1))
      (ξ (Sum.elim Z fun _ : Unit => V) (matrixAux_460 (Sum.elim 0 1)) (Pi.single ((), isLtAux_3 j) 1)))
/-- 规定半径所需满足的全称条件。 -/ def SubmodZModCond_33 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (N : ℕ) (V : Fin (N + 1) → MSS → ZMod (p ^ n))
    (b : Fin n → ℝ≥0), LocU (fun ω α => Sum.elim Z V α ω) → radius (((N + 1 : ℕ) : ℝ≥0)⁻¹ • succBoxMem (fun s => if h : s < N + 1 then
            ξ (Sum.elim Z V) (matrixAux_460 (Pi.single (Sum.inr ⟨s, h⟩) 1)) (fun q => b q.2) else 0) (N + 1)) ^ 2 =
      radius (ξ (Sum.elim Z V) (matrixAux_460 (Pi.single (Sum.inr 0) 1)) (fun q => b q.2)) ^ 2 / (N + 1)
/-- 要求满足 SubmodZModCond_34 ξ。 -/
def ArithAllDegreesFormCond_95 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun ζ ξ κ => SubmodZModCond_4 ξ → BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_34 ξ
/-- 要求满足 SubmodZModCond_33 ξ。 -/ def ArithAllDegreesFormCond_88 : Prop := PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_33 ξ
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M73608
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace SubfieldMatrixCond
variable {p : ℕ} [Fact p.Prime]
/-- 用归纳法证明关于维特向量的断言。 -/ theorem isUnitMatrix {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (ResGeo.PFC p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : ResGeo.PFC p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one
/-- 利用外延性证明左端表达式等于 matrixAux_90 l t w。 -/ theorem matrixEq_202 {A σ : Type} [Fintype A] [DecidableEq A] (l : A) (t : (ResGeo.PFC p)ˣ)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : ResGeo.PFC p))) = matrixAux_90 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, matrixAux_90, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]
/-- 选取 Φ 使 isHomA hΦ x = APF.PPM.sgSub u • x。 -/ theorem isHomogEq_3 {W : ResGeo.ResGG p} (u : (APF.PPM.mvMat W.M)ˣ) :
    ∃ (Φ : W.M.toSMS.Hom W.M.toSMS) (hΦ : FMS.SubAppH Φ), ∀ x, isHomA hΦ x = APF.PPM.sgSub u • x := by
  obtain ⟨Φ, hΦ, app⟩ := FMS.app12 u
  exact ⟨Φ, hΦ, fun x => L2F.ext (funext fun s => by rw [APF.PPM.isHomEqApp, APF.PPM.sgEqStep, app])⟩
/-- 证明 c / (p : ℝ) ^ D ≤ ε。 -/ theorem powBoundAux_241 (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop, c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)
end SubfieldMatrixCond
open SubfieldMatrixCond in
/-- 改写后证明条件 SubfieldMatrixCond。 -/ theorem ruleEventuallyAll : SubfieldMatrixCond := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨isUnitMatrix l t, fun Z I τ _ _ L a hZImpl hL => ⟨Z, hZImpl, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, tendstoGtEval⟩ := rule.smLeSum Z l hZImpl
  choose c hc using fun i => tendstoGtEval (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and (eventually_all.2 fun i => powBoundAux_241 (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, polynomialAeval_27⟩ := isHomogEq_3 (N.tor p D (adjoinRoot D t))
  obtain ⟨Ψ, hΨ, hSingleEq_3⟩ := isHomogEq_3 (N.tor p D (adjoinRoot D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [hSingleEq_3, polynomialAeval_27, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [polynomialAeval_27, matrixEq_202]
    exact (hD.1 i).mono (hD.2 i)
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M39910
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace SubmodZModCond_9
variable {p : ℕ} {σ : Type} [DecidableEq σ]
section hts4
variable [Fact p.Prime]
/-- 以 1 + Matrix.single α γ y 定义此量。 -/
def matrixAux_247 (α γ : σ) (y : WittVectorSubfieldCarrier p) : Matrix σ σ (WittVectorSubfieldCarrier p) := 1 + Matrix.single α γ y
/-- 化简后得到左端表达式等于 matrixAux_247 α γ (x + y)。 -/
theorem matrixEq_485 [Fintype σ] {α γ : σ} (hNeA : α ≠ γ) (x y : WittVectorSubfieldCarrier p) : matrixAux_247 α γ x * matrixAux_247 α γ y = matrixAux_247 α γ (x + y) := by
  simp only [matrixAux_247, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hNeA.symm, add_zero, Matrix.single_add]
  abel
/-- 改写后证明 (matrixAux_247 α γ y) 的可逆性。 -/
theorem isUnitMatrix_4 [Fintype σ] {α γ : σ} (hNeA : α ≠ γ) (y : WittVectorSubfieldCarrier p) : IsUnit (matrixAux_247 α γ y) :=
  IsUnit.of_mul_eq_one (matrixAux_247 α γ (-y)) (by rw [matrixEq_485 hNeA, add_neg_cancel, matrixAux_247, Matrix.single_zero, add_zero])
/-- 逐点验证 IsFrame w。 -/ theorem wittVectorConstantCoeff_3 [Fintype σ] {w : Matrix σ σ (WittVectorSubfieldCarrier p)} (h : IsUnit w) : IsFrame w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold IsFrame
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]
/-- 分情况证明左端表达式等于 matrixAux_247 α γ y。 -/ theorem updateRowEqMatrix {α γ : σ} (hNeA : α ≠ γ) (y : WittVectorSubfieldCarrier p) :
    (1 : Matrix σ σ (WittVectorSubfieldCarrier p)).updateRow α (Pi.single α (1 : WittVectorSubfieldCarrier p) + y • (Pi.single γ (1 : WittVectorSubfieldCarrier p) : σ → WittVectorSubfieldCarrier p)) =
      matrixAux_247 α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [matrixAux_247, Matrix.updateRow_apply, hNeA.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [matrixAux_247, Matrix.updateRow_apply, hc, Matrix.one_apply_ne hNeA]
      · simp [matrixAux_247, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [matrixAux_247, Matrix.updateRow_apply, hr, Ne.symm hr]
/-- 以 1 + Matrix.single α γ c 定义此量。 -/ def matrixAux_444 (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c
/-- 分情况证明维特向量的等式。 -/ theorem matrixEq_436 (α γ : σ) (c : ℤ) :
    (matrixAux_444 α γ c).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixAux_247 α γ (c : WittVectorSubfieldCarrier p) := by
  refine Matrix.ext fun r c => ?_
  simp only [matrixAux_444, matrixAux_247, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp
omit [Fact p.Prime] in
/-- 分情况证明模整数环的等式。 -/ theorem matrixEqUpdate_2 [Fintype σ] {n : ℕ} (E : σ → MSS → ZMod (p ^ n)) {α γ : σ} (hNeA : α ≠ γ) (c : ℕ) :
    (fun β ω => ∑ δ, ((matrixAux_444 α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [matrixAux_444, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [matrixAux_444, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]
/-- 分情况证明 subMemL b l' ≤ subMemL b l。 -/ theorem subMembershipBound_4 {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : subMemL b l' ≤ subMemL b l := by
  unfold subMemL
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega
/-- 根据条件分段定义 matrixAux_274。 -/
def matrixAux_274 (γ : σ) (s : WittVectorSubfieldCarrier p) (w : Matrix σ σ (WittVectorSubfieldCarrier p)) : Matrix σ σ (WittVectorSubfieldCarrier p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c
/-- 分情况证明 (matrixAux_274 γ s w) 的可逆性。 -/
theorem isUnitMatrix_3 [Fintype σ] (γ : σ) {s : WittVectorSubfieldCarrier p} (hs : IsUnit s) {w : Matrix σ σ (WittVectorSubfieldCarrier p)} (hw : IsUnit w) :
    IsUnit (matrixAux_274 γ s w) := by
  have e : matrixAux_274 γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [matrixAux_274, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one
/-- 分情况证明维特向量的等式。 -/ theorem matrixEq_421 {α γ : σ} (hNeA : α ≠ γ) (t : (ResGeo.PFC p)ˣ) (z : WittVectorSubfieldCarrier p) :
    matrixAux_90 γ t (matrixAux_274 γ (WittVector.teichmuller p ((t⁻¹ : (ResGeo.PFC p)ˣ) : ResGeo.PFC p)) (matrixAux_247 α γ z)) =
      matrixAux_247 α γ (z * WittVector.teichmuller p (t : ResGeo.PFC p)) := by
  have ht : WittVector.teichmuller p (t : ResGeo.PFC p) * WittVector.teichmuller p ((t⁻¹ : (ResGeo.PFC p)ˣ) : ResGeo.PFC p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.of_apply, Matrix.add_apply, Matrix.single_apply, ite_true, hNeA,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases hEvalEqZero_3 : r = α
      · subst hEvalEqZero_3; simp [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.single_apply, hr, mul_comm]
      · simp [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.single_apply, hr, Ne.symm hEvalEqZero_3, Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.single_apply, hc, Ne.symm hc, Matrix.one_apply_ne (Ne.symm hc)]
    · simp [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.single_apply, hc, Ne.symm hc, hr]
/-- 分情况证明维特向量的等式。 -/ theorem matrixEq_513 (γ : σ) (t : (ResGeo.PFC p)ˣ) :
    matrixAux_90 γ t (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) = matrixAux_274 γ (WittVector.teichmuller p (t : ResGeo.PFC p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [matrixAux_90, matrixAux_274]
    · simp [matrixAux_90, matrixAux_274, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [matrixAux_90, matrixAux_274, hc]
    · simp [matrixAux_90, matrixAux_274, hc, Matrix.one_apply_ne hr]
end hts4
section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n}
/-- 分情况证明 ξ E (matrixAux_274 γ s w) a = ξ E w a。 -/
theorem matrixEq_457 (hU : SubmodZModCond_10 ξ) (E : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ) {s : WittVectorSubfieldCarrier p}
    (hs : IsUnit s) {w : Matrix σ σ (WittVectorSubfieldCarrier p)} (hE : LocU fun ω β => E β ω) (hw : IsUnit w) : ξ E (matrixAux_274 γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (wittVectorConstantCoeff_3 hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one
/-- 用归纳法证明左端表达式等于 ζ E a。 -/
theorem zModEq_109 (lim : PrimeSubfieldCond_2) (hξ : BaseSubmodZModRuleData ζ ξ) (hU : SubmodZModCond_10 ξ) (a : σ × Fin n → ℝ≥0) {α γ : σ}
    (hNeA : α ≠ γ) (i : ℕ) (hlev : ∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → MSS → ZMod (p ^ n)) (χ : WittVectorSubfieldCarrier p), (LocU fun ω β => E β ω) →
      ξ E (matrixAux_247 α γ ((p : WittVectorSubfieldCarrier p) ^ (i + j) * χ)) a = ζ E a := by
  -- 对 k 作归纳，分别处理初始情形与归纳步骤。
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (wittVectorConstantCoeff_3 (isUnitMatrix_4 hNeA _)) ?_, hξ.base E a hE]
    intro r c
    have e : matrixAux_247 α γ ((p : WittVectorSubfieldCarrier p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) r c =
        Matrix.single α γ ((p : WittVectorSubfieldCarrier p) ^ (i + j) * χ) r c := by
      simp [matrixAux_247]
    rw [e, Matrix.single_apply]
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  | succ k ih =>
    intro j hj E χ hE
    obtain ⟨t, χ', hχ'⟩ := succWittVector p 1 χ
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hχ'
    have hχ : χ = WittVector.teichmuller p (t 0) + p * χ' := by rw [← hχ']; ring1
    by_cases h0 : t 0 = 0
    · have e : (p : WittVectorSubfieldCarrier p) ^ (i + j) * χ = (p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (ResGeo.PFC p)ˣ := Units.mk0 (t 0) h0
    set s : WittVectorSubfieldCarrier p := WittVector.teichmuller p ((u⁻¹ : (ResGeo.PFC p)ˣ) : ResGeo.PFC p)
    have htsAux : WittVector.teichmuller p (u : ResGeo.PFC p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact htsAux)
    set z : WittVectorSubfieldCarrier p := (p : WittVectorSubfieldCarrier p) ^ (i + j) + (p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : ResGeo.PFC p) = (p : WittVectorSubfieldCarrier p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := htsAux
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * χ') * hts'
    have hF := matrixEqUpdate_2 (p := p) E hNeA (i + j)
    have hEImpl : LocU fun ω β => ∑ δ, ((matrixAux_444 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((matrixAux_444 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω := fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert CombToNNRealThry.updateGt hE hNeA isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have hInsert : ∀ m, subMemL (fun l => a (α, l)) (m + (i + j)) ≤ subMemL (fun l => a (γ, l)) m := fun m =>
      (subMembershipBound_4 _ (by omega)).trans (hlev m)
    have hmid : ξ E (matrixAux_247 α γ z) a = ζ E a := by
      have e : matrixAux_247 α γ z = matrixAux_247 α γ ((p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * (χ' * s)) *
          (matrixAux_444 α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) := by
        have hz' : (p : WittVectorSubfieldCarrier p) ^ (i + (j + 1)) * (χ' * s) + (((p : ℤ) ^ (i + j) : ℤ) : WittVectorSubfieldCarrier p) = z := by
          simp only [z]; push_cast; ring
        rw [matrixEq_436, matrixEq_485 hNeA, hz']
      rw [e, ← hξ.pull E _ _ a hE hEImpl (wittVectorConstantCoeff_3 (isUnitMatrix_4 hNeA _)),
        ih (j + 1) (by omega) _ (χ' * s) hEImpl, hF, hξ.mvPDvdEval E a α γ (i + j) 1 hNeA hE hInsert]
    obtain ⟨N, -, hN⟩ := hξ.smLeSum E γ hE
    have hA := hN (matrixAux_274 γ s (matrixAux_247 α γ z)) a u (wittVectorConstantCoeff_3 (isUnitMatrix_3 γ hs (isUnitMatrix_4 hNeA z)))
    beta_reduce at hA
    rw [matrixEq_421 hNeA, hz, matrixEq_457 hU E a γ hs hE (isUnitMatrix_4 hNeA z), hmid] at hA
    have hB := hN (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) a u (wittVectorConstantCoeff_3 isUnit_one)
    beta_reduce at hB
    rw [matrixEq_513, matrixEq_457 hU E a γ (IsUnit.of_mul_eq_one _ htsAux) hE isUnit_one, hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB
end Rule
end SubmodZModCond_9
open SubmodZModCond_9 in
/-- 借助整数运算证明条件 SubmodZModCond_9。 -/ theorem limAux : SubmodZModCond_9 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ hNeA hE hlev
  rw [updateRowEqMatrix hNeA]
  simpa using zModEq_109 lim hξ hU a hNeA i hlev n 0 (by omega) E χ hE
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M91577
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SuccH sgSub MatMod)
namespace SubmodZModCond_6
variable {p : ℕ} [Fact p.Prime]
/-- 根据条件分段定义 matrixAux_426。 -/ def matrixAux_426 {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (ResGeo.PFC p)ˣ) : Matrix σ σ (WittVectorSubfieldCarrier p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : ResGeo.PFC p) else 1
/-- 化简后得到 matrixAux_426 ∅ t = 1。 -/ theorem matrixEqOne_42 {σ : Type} [DecidableEq σ] (t : σ → (ResGeo.PFC p)ˣ) :
    matrixAux_426 ∅ t = 1 := by
  simp [matrixAux_426]
/-- 化简后得到维特向量的等式。 -/ theorem matrixEq_432 {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (ResGeo.PFC p)ˣ) :
    matrixAux_426 Finset.univ t = Matrix.diagonal fun α => WittVector.teichmuller p (t α : ResGeo.PFC p) := by
  simp [matrixAux_426]
/-- 求出 matrixAux_426 (insert β s) t 的等价表达式。 -/ theorem matrixEq_444 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ} (hβ : β ∉ s)
    (t : σ → (ResGeo.PFC p)ˣ) : matrixAux_426 (insert β s) t = matrixAux_90 β (t β) (matrixAux_426 s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [matrixAux_426, matrixAux_90, hβ]
    · simp [matrixAux_426, matrixAux_90, Matrix.diagonal_apply_ne _ hα]
  · simp [matrixAux_426, matrixAux_90, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all
/-- 分情况证明 IsFrame (matrixAux_426 s t)。 -/ theorem matrixAux_434 [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) (t : σ → (ResGeo.PFC p)ˣ) :
    IsFrame (matrixAux_426 s t) := by
  let u : σ → (ResGeo.PFC p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (matrixAux_426 s t α l).coeff 0) = u • fun α => Pi.basisFun (ResGeo.PFC p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [matrixAux_426, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [matrixAux_426, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun (ResGeo.PFC p) σ).linearIndependent.units_smul u
/-- 逐点验证 z = y。 -/ theorem yEq_6 (lim : PrimeSubfieldCond_2) {M : FMS.{0} (ResGeo.PFC p)} (N : MatMod M) {y z : M.F} (hy : N.DifferentiableIcc y)
    (s : ℕ → (ResGeo.PFC p)ˣ) (h : AtTopCond_2 p (fun D => sgSub (N.tor p D (s D)) • y) z) : z = y := by
  have fix : (fun D => sgSub (N.tor p D (s D)) • y) = fun _ => y := funext fun D => APF.PPM.sgEqX fun a => MatMod.stabA (hy a) _
  rw [fix] at h
  have const : AtTopCond_2 p (fun _ => y) y := ⟨0, .of_forall fun _ => SuccH.reflA y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const
end SubmodZModCond_6
open SubmodZModCond_6 in
/-- 用归纳法证明条件 SubmodZModCond_6。 -/ theorem limKey : SubmodZModCond_6 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (matrixAux_426 s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [matrixEqOne_42]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, edgeAux_6, hdescAux⟩ := hR.smLeSum E β hE
      have h := hdescAux (matrixAux_426 s t) a (t β) (matrixAux_434 s t)
      beta_reduce at h edgeAux_6
      rw [ih, ← matrixEq_444 hβ] at h
      exact yEq_6 lim N (edgeAux_6 a) _ h
  simpa [matrixEq_432] using key Finset.univ
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M13661
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace ArithAllDegreesFormCond_4
/-- 用矩阵定义 matrixAux_266。 -/ def matrixAux_266 {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))
/-- 利用外延性证明 (matrixAux_266 α γ c).det = 1。 -/ theorem matrixEqOne_27 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (c : R) :
    (matrixAux_266 α γ c).det = 1 := by
  have mulLeAdd : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold matrixAux_266
  rw [mulLeAdd α, mulLeAdd γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]
/-- 求出 w.updateRow α (w α + c • w γ) 的等价表达式。 -/ theorem updateRowEqMatrix_2 {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = matrixAux_266 α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixAux_266, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply, Finset.sum_add_distrib, (add_mul)]
  · simp [matrixAux_266, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]
end ArithAllDegreesFormCond_4
/-- 改写后证明条件 ArithAllDegreesFormCond_4。 -/ theorem hruleMatrix_2 : ArithAllDegreesFormCond_4 := by
  intro hN primeCond_23 hSB p _ _ W n ζ ξ κ hn hp hex hrule hT hU A σ _ _ _ _ Z w a α γ i χ hNeA hZImpl hw hlev
  rw [ArithAllDegreesFormCond_4.updateRowEqMatrix_2]
  refine primeCond_23 hN p W n ζ ξ κ hn hp hex hrule hT (ArithAllDegreesFormCond_4.matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * χ)) a ?_ ?_ Z w hZImpl hw
  · rw [ArithAllDegreesFormCond_4.matrixEqOne_27 hNeA]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex hrule hT hU E a α γ i χ hNeA hE hlev
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M79035
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace MatrixIsUnitCond
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明 IsFrame M。 -/ theorem isUnitWittVector {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittVectorSubfieldCarrier p))
    (hM : IsUnit M.det) : IsFrame M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit
/-- 化简后得到 x = y。 -/ theorem xEqY_2 (hNlt : PrimeSubfieldCond_2) {M : FMS.{0} (ResGeo.PFC p)} {x y : M.F}
    (h : ∀ ε > 0, SuccH x y ε) : x = y := by
  have hx : AtTopCond_2 p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using PPM.SuccH.reflA x le_rfl⟩
  have hy : AtTopCond_2 p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (hNlt p M (fun _ => x)).2.1 x y hx hy
end MatrixIsUnitCond
open MatrixIsUnitCond in
/-- 逐步推得条件 MatrixIsUnitCond。 -/ theorem hruleHbase : MatrixIsUnitCond := by
  intro hNlt p _ _ W n ζ ξ κ _ _ _ hrule hT σ _ _ M a hM hbase A _ _ Z w hZImpl hw
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1) (fun _ => a) hZImpl hw
    (fun b => by cases b
                 · exact isUnitWittVector 1 (by simp)
                 · exact isUnitWittVector M hM)
  have statement_eq_proof_type : ξ E M a = ξ E 1 a := (hbase E hE).trans (hrule.base E a hE).symm
  refine xEqY_2 hNlt fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := valuationAlgebraMap_5 (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [statement_eq_proof_type] at top
  simpa using (top.symm.trans bot)
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M73627
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SuccH sgSub MatMod)
namespace SubmodZModCond_14
variable {p : ℕ} [Fact p.Prime]
open ArithAllDegreesFormCond_4
/-- 分情况证明维特向量的等式。 -/ theorem matrixEqOne_51 {σ : Type} [DecidableEq σ] (α γ : σ) : matrixAux_266 α γ (0 : WittVectorSubfieldCarrier p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixAux_266, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [matrixAux_266, Matrix.updateRow_ne hk]
/-- 分情况证明维特向量的等式。 -/ theorem matrixEq_472 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ)
    (t : (ResGeo.PFC p)ˣ) :
    matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i) * Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : ResGeo.PFC p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : ResGeo.PFC p))) *
        matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p (t : ResGeo.PFC p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [matrixAux_266, h, mul_comm]
    · simp [matrixAux_266, Pi.single_apply, hl, h]
  · simp [matrixAux_266, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all
/-- 分情况证明维特向量的等式。 -/ theorem matrixEq_433 {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (matrixAux_266 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixAux_266, Pi.single_apply]
  · simp [matrixAux_266, Matrix.updateRow_ne hk, Matrix.one_apply]
omit [Fact p.Prime] in
/-- 分情况证明模整数环的等式。 -/ theorem matrixEqUpdate_3 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → MSS → ZMod (p ^ n)) : (fun k ω => ∑ β, ((matrixAux_266 α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [matrixAux_266, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [matrixAux_266, Matrix.one_apply, hk]
/-- 分情况证明和的等式。 -/ theorem updateGt_4 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] {E : σ → MSS → ZMod q}
    (hE : LocU fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) : LocU fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k => E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (ResGeo.uniqueSymmApply f)
end SubmodZModCond_14
open SubmodZModCond_14 ArithAllDegreesFormCond_4 in
/-- 分情况证明条件 SubmodZModCond_14。 -/ theorem limMatrix : SubmodZModCond_14 := by
  intro lim primeCond_23 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t hNeA hE hlev
  show ξ E (matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : WittVectorSubfieldCarrier p, IsFrame (matrixAux_266 α γ c) := fun c =>
    MatrixIsUnitCond.isUnitWittVector _ (by rw [matrixEqOne_27 hNeA]; exact isUnit_one)
  have hU := updateGt_4 hE hNeA ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := matrixEqUpdate_3 (p := p) hNeA i E
  have int : ξ E (matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → MSS → ZMod (p ^ n) => LocU fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (matrixAux_266 α γ ((p : ℤ) ^ i)) 1 a hE hU' (MatrixIsUnitCond.isUnitWittVector 1 (by simp))
    have e : 1 * (matrixAux_266 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i) := by
      rw [Matrix.one_mul, matrixEq_433]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans (hR.mvPDvdEval E a α γ i 1 hNeA hE hlev)
  -- 按条件 ht 是否成立分支。
  by_cases ht : t = 0
  · subst ht
    have e : matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, matrixEqOne_51]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (ResGeo.PFC p)ˣ := Units.mk0 t ht
  have submodAux_36 : WittVector.teichmuller p t = WittVector.teichmuller p (u : ResGeo.PFC p) := rfl
  have diag : ∀ E' : σ → MSS → ZMod (p ^ n), LocU (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResGeo.PFC p)))) a = ζ E' a := by
    intro E' hEImpl
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a (Function.update (1 : σ → (ResGeo.PFC p)ˣ) γ u) hEImpl
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (ResGeo.PFC p)ˣ) γ u k : (ResGeo.PFC p)ˣ) : ResGeo.PFC p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResGeo.PFC p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := primeCond_23 lim p W n ζ ξ κ hn hp hex hR hT _ a (SubfieldMatrixCond.isUnitMatrix γ u) diag E _ hE
    (frame ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p (u : ResGeo.PFC p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResGeo.PFC p))) *
      matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i * WittVector.teichmuller p (u : ResGeo.PFC p)) =
      matrixAux_90 γ u (matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i)) := by
    rw [← matrixEq_472 hNeA i u, SubfieldMatrixCond.matrixEq_202]
  obtain ⟨N, keep, tor⟩ := hR.smLeSum E γ hE
  have h := tor (matrixAux_266 α γ ((p : WittVectorSubfieldCarrier p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [submodAux_36]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| SubmodZModCond_6.yEq_6 lim N (keep a) _ h
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M78617
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
open APF.ResGeo (LocU cardEqSubtype)
namespace MatrixDetCond_9
/-- 根据条件分段定义 matrixAux_505。 -/ def matrixAux_505 {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0
/-- 化简后得到左端表达式等于 x (Sum.inl (i α))。 -/ theorem matrixEqInl_6 {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A) (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((matrixAux_505 i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [matrixAux_505]
/-- 改写后证明左端表达式等于 M γ β。 -/ theorem inlEq_47 {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) : (M * (matrixAux_505 i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [matrixAux_505]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [matrixAux_505, this]
  · simp
variable {p : ℕ} [Fact p.Prime]
/-- 逐点验证关于维特向量的断言。 -/ theorem matrixCast_7 {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (WittVectorSubfieldCarrier p)} (hM : IsFrame M) : IsFrame (M * (matrixAux_505 i).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (ResGeo.PFC p) (ResGeo.PFC p) fun β => Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (ResGeo.PFC p) (ResGeo.PFC p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (matrixAux_505 i).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) γ l).coeff 0) = fun γ β => (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, inlEq_47]
  rw [h]
  exact hM
/-- 逐点验证 IsFrame (L * w)。 -/
theorem wittVectorConstantCoeff_2 {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (WittVectorSubfieldCarrier p)} {w : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hL : IsFrame L) (hw : IsFrame w) : IsFrame (L * w) := by
  let f : WittVectorSubfieldCarrier p →+* ResGeo.PFC p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) := Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l => ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f, ← WittVector.constantCoeff_apply, map_sum]
  rw [h] at this
  exact this
end MatrixDetCond_9
open MatrixDetCond_9 in
/-- 逐点验证条件 MatrixDetCond_9。 -/ theorem ruleEquiv : MatrixDetCond_9 := by
  intro traceEqZero p _ _ W n ζ ξ κ _ _ _ rule atTopAlgebraMap A σ I τ _ _ _ _ _ _ Z w L a hZImpl hw hL
  classical
  obtain ⟨i, g, hdetAux, hg⟩ := traceEqZero p A σ w hw
  obtain ⟨V, hZV, -, -⟩ := rule.indepFunGt (B := Unit) Z Z hZImpl hZImpl
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (WittVectorSubfieldCarrier p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (WittVectorSubfieldCarrier p) := (matrixAux_505 i).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  let Q : Matrix A (A ⊕ Unit) (WittVectorSubfieldCarrier p) := (matrixAux_505 (Function.Embedding.refl A)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, hdetAux]
  have boundedDegree_141 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, inlEq_47]
      simp [g', e, P, Matrix.mul_apply, matrixAux_505, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, matrixAux_505, (hg α).1]
  obtain ⟨-, algMap147⟩ := atTopAlgebraMap g' hdet'
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := algMap147 (Sum.elim Z V) (fun j => L j * P) a hZV fun j => matrixCast_7 i (hL j)
  have hsub : LocU fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) := Sum.inl_injective.comp i.injective
    exact hE.comp (cardEqSubtype (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := valuationAlgebraMap_5 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have hEImpl : (fun α ω => ∑ β, ((matrixAux_505 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α => E (Sum.inl (i α)) := by
    funext α ω
    exact matrixEqInl_6 i (fun β => E β ω) α
  have hE'' : (fun ω α => ∑ β, ((matrixAux_505 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α => E (Sum.inl (i α)) ω := by
    funext ω α
    exact matrixEqInl_6 i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((matrixAux_505 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) * Sum.elim Z V β ω) = Z := by
    funext l ω
    exact matrixEqInl_6 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have hZImpl_2 : (fun ω l => ∑ β, ((matrixAux_505 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) * Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact matrixEqInl_6 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (matrixAux_505 i) (L j) (a j) hE (by rw [hE'']; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (matrixAux_505 (Function.Embedding.refl A)) (L j * w) (a j) hZV
    (by rw [hZImpl_2]; exact hZImpl) (wittVectorConstantCoeff_2 (hL j) hw)
  rw [hEImpl] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← boundedDegree_141, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M11703
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace ArithAllDegreesFormCond_2
variable {p : ℕ} [Fact p.Prime]
/-- 逐点验证 x = y。 -/ theorem xEqY_2 {L : Type*} [CRL L] {x y : L2F L} (h : ∀ ε > 0, SuccH x y ε) : x = y := by
  have le : ∀ {x y : L2F L}, (∀ ε > 0, SuccH x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact L2F.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))
/-- 逐点验证 LocU fun ω k => E (i k) ω。 -/
theorem zModToFunGt_2 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q] {E : σ → MSS → ZMod q}
    (hE : LocU fun ω α => E α ω) (i : τ ↪ σ) : LocU fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (ResGeo.cardEqSubtype f hf)
/-- 逐点验证 IsFrame M。 -/ theorem coeffBasisFun {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ) (M : Matrix τ σ (WittVectorSubfieldCarrier p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : IsFrame M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (ResGeo.PFC p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective
end ArithAllDegreesFormCond_2
open ArithAllDegreesFormCond_2 in
/-- 分情况证明条件 ArithAllDegreesFormCond_2。 -/ theorem ruleZeta : ArithAllDegreesFormCond_2 := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a hZImpl hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let sm51 : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (WittVectorSubfieldCarrier p) := fun b => match b with
    | false => (1 : Matrix σ σ (WittVectorSubfieldCarrier p))
    | true => S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have isTranscendenceBasisElim_2 : IsFrame (S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) := coeffBasisFun i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have singleEqOne : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], IsFrame (1 : Matrix ρ ρ (WittVectorSubfieldCarrier p)) := fun {ρ} _ _ =>
    coeffBasisFun (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, opTgt⟩ := tr Z w L b hZImpl hw fun b => by cases b; exacts [singleEqOne, isTranscendenceBasisElim_2]
  have hEi : LocU fun ω k => E (i k) ω := zModToFunGt_2 hE i
  have evalEqZero_3 : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : LocU fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert hEi using 3 with ω k
    exact congrFun (congrFun evalEqZero_3 k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (WittVectorSubfieldCarrier p)) a' hE hU singleEqOne
  rw [evalEqZero_3, rule.base _ a' hEi, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have hMulEqSubmatrix : S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine xEqY_2 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := opTgt (ε / 2) (half_pos hε)
  have h0 : SuccH (isHomA hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : SuccH (isHomA hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a' := sub.trans pulled
    rw [e, ← hMulEqSubmatrix]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M08521
open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace SystemLeadCond_2
/-- 利用外延性证明极限的等式。 -/ private theorem tendstoGtMax (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun k : ℕ => μ.real (Ici (a - 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ.real (Ici a))) := by
  have anti : Antitone fun k : ℕ => Ici (a - 1 / ((k : ℝ) + 1)) := by
    intro k k' hk
    refine Ici_subset_Ici.2 (sub_le_sub_left ?_ a)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have inter : (⋂ k : ℕ, Ici (a - 1 / ((k : ℝ) + 1))) = Ici a := by
    ext t
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun h => le_of_not_gt fun lt => ?_, fun h k => (sub_le_self a (by positivity)).trans h⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
    linarith [h k]
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun _ => measurableSet_Ici.nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim
/-- 由双向不等式得到 y.rankMes = G。 -/ private theorem gEq_14 {L : Type} [CRL L] {y : L2F L} {G : Measure ℝ} [IsFiniteMeasure G]
    (h : ∀ δ > 0, ∃ x : L2F L, x.rankMes = G ∧ SuccH x y δ) : y.rankMes = G := by
  have pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine L2F.mesIciEq y fun a => le_antisymm ?_ ?_
  · rw [← L2F.rankstep]
    refine ge_of_tendsto' (tendstoGtMax y.rankMes a) fun k => ?_
    obtain ⟨x, hx, opTgt⟩ := h _ (pos k)
    rw [← hx, L2F.rankstep, L2F.rankstep]
    exact L2F.strictMonotoneLe (opTgt.1 a)
  · refine ge_of_tendsto' (tendstoGtMax G a) fun k => ?_
    obtain ⟨x, hx, opTgt⟩ := h _ (pos k)
    rw [← hx, L2F.rankstep]
    exact L2F.strictMonotoneLe (opTgt.2 a)
/-- 逐步推得 radius y = s。 -/ private theorem sEq_43 {L : Type} [CRL L] {y : L2F L} {s : ℝ}
    (h : ∀ δ > 0, ∃ x : L2F L, radius x = s ∧ SuccH x y δ) : radius y = s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have root : (0 : ℝ) < √(totalRank L) + 1 := by positivity
  obtain ⟨x, hx, opTgt⟩ := h (ε / (√(totalRank L) + 1)) (div_pos hε root)
  have close : dist x y ≤ ε / (√(totalRank L) + 1) * √(totalRank L) := L2F.distLeMul4 (div_pos hε root).le (fun a => opTgt.1 a) fun a => opTgt.2 a
  have small : ε / (√(totalRank L) + 1) * √(totalRank L) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ root]
    nlinarith [Real.sqrt_nonneg (totalRank L)]
  rw [Real.dist_eq, ← hx, RMA.radius, RMA.radius]
  exact (abs_dist_sub_le y x 0).trans ((dist_comm y x ▸ close).trans small)
/-- 分情况证明关于维特向量的断言。 -/ private theorem matrixAux_136 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IsFrame (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  have mvPIffEval : (fun α l => ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α l).coeff 0) = fun α => Pi.basisFun (ResGeo.PFC p) σ α := by
    ext α l
    by_cases e : α = l <;> simp [Matrix.one_apply, e, eq_comm]
  unfold IsFrame
  rw [mvPIffEval]
  exact (Pi.basisFun (ResGeo.PFC p) σ).linearIndependent
end SystemLeadCond_2
open SystemLeadCond_2 in
/-- 改写后证明条件 SystemLeadCond_2。 -/ theorem hruleMatrix : SystemLeadCond_2 := by
  intro _ p _ _ W n ζ ξ κ _ _ hex hrule htrAux A σ _ _ _ Z w a hZImpl hw
  classical
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := htrAux (I := Unit) (τ := fun _ => σ) Z w (fun _ => 1) (fun _ => a) hZImpl hw
    fun _ => matrixAux_136
  have base := hrule.base E a hE
  have opTgt : ∀ δ > 0, ∃ x : W.M.F, (x.rankMes = (ζ E a).rankMes ∧ radius x = radius (ζ E a)) ∧ SuccH x (ξ Z w a) δ := by
    intro δ hδ
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, h⟩ := valuationAlgebraMap_5 δ hδ
    refine ⟨isHomA hΦ (ζ E a), ⟨FMS.cone3 _ _ _, PPM.distEqEq _ _ _⟩, ?_⟩
    simpa only [base, Matrix.one_mul] using h ()
  have hn := hex.normal E a hE
  unfold PPM.SubEqCases at hn ⊢
  rw [gEq_14 fun δ hδ => (opTgt δ hδ).imp fun _ h => ⟨h.1.1, h.2⟩, sEq_43 fun δ hδ => (opTgt δ hδ).imp fun _ h => ⟨h.1.2, h.2⟩]
  exact hn
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M79792
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace MatrixCond_24
variable {p : ℕ} [Fact p.Prime] {W : ResGeo.ResGG p} {n : ℕ}
/-- 利用外延性证明 IsFrame (L * g)。 -/
theorem wittVectorConstantCoeff_2 {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittVectorSubfieldCarrier p)} {g : Matrix B B (WittVectorSubfieldCarrier p)}
    (hL : IsFrame L) (hg : IsUnit g.det) : IsFrame (L * g) := by
  set r : WittVectorSubfieldCarrier p →+* ResGeo.PFC p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ := LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold IsFrame
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]
/-- 逐点验证 isHomA (FMS.SubAppH.idA W.M) x = x。 -/ theorem isHomogEqX (x : W.M.F) : isHomA (FMS.SubAppH.idA W.M) x = x := L2F.ext (funext fun _ => rfl)
/-- 求出 isHomA (hφ.comp hψ) x 的等价表达式。 -/ theorem isHomogEq_2 {φ ψ : W.M.toSMS.Hom W.M.toSMS} (hφ : FMS.SubAppH φ) (hψ : FMS.SubAppH ψ) (x : W.M.F) :
    isHomA (hφ.comp hψ) x = isHomA hψ (isHomA hφ x) := L2F.ext (funext fun _ => rfl)
/-- 证明 SuccH x x c。 -/ theorem antiSubLeSelf (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : SuccH x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩
/-- 逐步推得 SuccH x z (c + c')。 -/ theorem valStrictBd3 {x y z : W.M.F} {c c' : ℝ} (h : SuccH x y c) (h' : SuccH y z c') : SuccH x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))), fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩
/-- 改写后证明关于维特向量的断言。 -/ theorem matrixAux_225 (ξ : SubmodZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B] :
    MatAlg ξ (1 : Matrix B B (WittVectorSubfieldCarrier p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a hZImpl _ => ⟨Z, hZImpl, fun ε hε => ?_⟩⟩
  refine ⟨SMS.Hom.idA _, SMS.Hom.idA _, FMS.SubAppH.idA W.M, FMS.SubAppH.idA W.M, fun y => by rw [isHomogEqX, isHomogEqX], fun i => ?_⟩
  rw [isHomogEqX, Matrix.mul_one]
  exact antiSubLeSelf _ hε.le
/-- 改写后证明 MatAlg ξ (g * h)。 -/ theorem rAux (ξ : SubmodZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B] {g h : Matrix B B (WittVectorSubfieldCarrier p)}
    (hg : MatAlg ξ g) (hh : MatAlg ξ h) : MatAlg ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a hZImpl hL => ?_⟩
  obtain ⟨optionAux_2, idealSpan_49, closedBallMembership⟩ := hh.2 Z (fun i => L i * g) a hZImpl (fun i => wittVectorConstantCoeff_2 (hL i) hg.1)
  obtain ⟨Eval6, natural39, valSr2⟩ := hg.2 optionAux_2 L a idealSpan_49 hL
  refine ⟨Eval6, natural39, fun ε hε => ?_⟩
  obtain ⟨hHalfPos_2, hHalfPos_4, hIsHomogEq_2, hcommAux, hHalfPos_3, hRat⟩ := closedBallMembership (ε / 2) (half_pos hε)
  obtain ⟨hValSubringHalfPos_2, hSAAux, quotAux_5, hValSubringHalfPos, hValSubringHalfPos_3, hValSubringHalfPos_4⟩ := valSr2 (ε / 2) (half_pos hε)
  refine ⟨hHalfPos_2.comp hValSubringHalfPos_2, hSAAux.comp hHalfPos_4, quotAux_5.comp hIsHomogEq_2, hcommAux.comp hValSubringHalfPos, fun y => ?_, fun i => ?_⟩
  · rw [isHomogEq_2 hcommAux hValSubringHalfPos, isHomogEq_2 quotAux_5 hIsHomogEq_2, hValSubringHalfPos_3, hHalfPos_3]
  · have step := valStrictBd3 ((PPM.isHomIff hIsHomogEq_2).2 (hValSubringHalfPos_4 i)) (hRat i)
    rw [add_halves, ← isHomogEq_2 quotAux_5 hIsHomogEq_2, Matrix.mul_assoc] at step
    exact step
end MatrixCond_24
/-- 由 p 推出 MatrixCond_24。 -/ theorem matrixCond_21 : MatrixCond_24 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨MatrixCond_24.matrixAux_225 ξ, fun _ _ hg hh => MatrixCond_24.rAux ξ hg hh⟩
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M29650
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace ArithAllDegreesFormCond_10
variable {p : ℕ} [Fact p.Prime]
/-- 分情况证明关于维特向量的断言。 -/ theorem matrixAux_136 (σ : Type) [Fintype σ] [DecidableEq σ] : IsFrame (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α l).coeff 0) = fun α => Pi.single α (1 : ResGeo.PFC p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold IsFrame
  rw [key]
  convert (Pi.basisFun (ResGeo.PFC p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]
/-- 用多项式估计证明 t ≤ 0。 -/ theorem tNonpos_2 {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith
/-- 给出 |cPair x y - cPair x' y'| 的上界。 -/
theorem matrixMulLeMulOfNonnegLeft {X : Type*} [MetricSpace X] [RMA X] [CAT0 X] (x y x' y' : X) {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |cPair x y - cPair x' y'| ≤ radius x * ε + (radius y + ε) * ε := by
  have first : |cPair x y - cPair x y'| ≤ radius x * ε := (matLeDist2 x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (valNN x))
  have hny : radius y' ≤ radius y + ε := by
    have := dist_triangle y' y 0
    simp only [RMA.radius] at *
    linarith
  have second : |cPair x y' - cPair x' y'| ≤ (radius y + ε) * ε := by
    rw [matE x y', matE x' y']
    exact (matLeDist2 y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((valNN y').trans hny))
  calc |cPair x y - cPair x' y'| = |(cPair x y - cPair x y') + (cPair x y' - cPair x' y')| := by ring_nf
    _ ≤ |cPair x y - cPair x y'| + |cPair x y' - cPair x' y'| := abs_add_le _ _
    _ ≤ radius x * ε + (radius y + ε) * ε := add_le_add first second
end ArithAllDegreesFormCond_10
open ArithAllDegreesFormCond_10 in
/-- 用多项式估计证明条件 ArithAllDegreesFormCond_10。 -/ theorem hruleZeta : ArithAllDegreesFormCond_10 := by
  intro hNlt p _ _ W n ζ ξ κ _ _ hex hrule htrAux A σ _ _ _ _ Z w a b hZImpl hw
  obtain ⟨κ₁, l, hZetaDistinct⟩ := hex.zeta
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := htrAux (I := Bool) (τ := fun _ => σ) Z w (fun _ => (1 : Matrix σ σ (WittVectorSubfieldCarrier p)))
    (fun i => if i then a else b) hZImpl hw fun _ => matrixAux_136 σ
  have hG := hZetaDistinct.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |cPair (ξ Z w a) (ξ Z w b) - G| ≤ (radius (ξ Z w a) + radius (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := valuationAlgebraMap_5 ε hε
    have hIsHomogGe : ∀ c : σ × Fin n → ℝ≥0, SuccH (isHomA hΦ (ξ E 1 c)) (ξ Z w c) ε → dist (isHomA hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [hrule.base E c hE] at h
      exact (hNlt p W.M fun _ => isHomA hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have uniformPointsSucc := hIsHomogGe a (by simpa using hN true)
    have dbImpl := hIsHomogGe b (by simpa using hN false)
    have hip : cPair (isHomA hΦ (ζ E a)) (isHomA hΦ (ζ E b)) = G := by
      rw [FMS.mat43]; exact hG
    have := matrixMulLeMulOfNonnegLeft (ξ Z w a) (ξ Z w b) _ _ uniformPointsSucc dbImpl
    rw [hip] at this
    nlinarith
  have h0 := tNonpos_2 (add_nonneg (valNN _) (valNN _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M35038
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace MatrixCond_21
variable {p : ℕ} [Fact p.Prime]
/-- 求出 WittVector.constantCoeff x 的等价表达式。 -/
theorem wittVectorEq_68 {n : ℕ} (hn : 0 < n) {x y : WittVectorSubfieldCarrier p} (hxy : (p : WittVectorSubfieldCarrier p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : WittVectorSubfieldCarrier p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h
/-- 求出 g.map WittVector.constantCoeff 的等价表达式。 -/ theorem wittVectorEq_80 {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (WittVectorSubfieldCarrier p)}
    (hgh : ∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) : g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => wittVectorEq_68 hn (hgh a b)
/-- 求出 WittVector.constantCoeff g.det 的等价表达式。 -/ theorem wittVectorEq_22 {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittVectorSubfieldCarrier p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl
/-- 逐点验证 IsFrame (L * g)。 -/
theorem wittVectorConstantCoeff_2 {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittVectorSubfieldCarrier p)} {g : Matrix B B (WittVectorSubfieldCarrier p)}
    (hL : IsFrame L) (hg : IsUnit g.det) : IsFrame (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← wittVectorEq_22]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) = fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g', Matrix.map_apply, ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold IsFrame
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'
/-- 改写后证明关于维特向量的断言。 -/
theorem powDvdMul_3 {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (WittVectorSubfieldCarrier p)) {g h : Matrix B B (WittVectorSubfieldCarrier p)}
    (hgh : ∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) (α : σ) (l : B) : (p : WittVectorSubfieldCarrier p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _
end MatrixCond_21
open MatrixCond_21 in
/-- 改写后证明条件 MatrixCond_21。 -/ theorem wittVectorIsUnitOfCoeffZeroNeZero : MatrixCond_21 := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨hdetAux, homMove⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a hZImpl hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, wittVectorEq_22, ← wittVectorEq_80 hn hgh, ← wittVectorEq_22]
    exact (hdetAux.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, valuationAlgebraMap_5⟩ := homMove Z L a hZImpl hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hpts⟩ := valuationAlgebraMap_5 ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) hZImpl (wittVectorConstantCoeff_2 (hL i) hdetAux) (powDvdMul_3 (L i) hgh)
    have hi : SuccH (isHomA hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := hpts i
    rw [hc] at hi
    exact hi
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M18920
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open Arithmetic.AllDegreesForm
/-- 由 unifEqRoot 推出 LamCond_3。 -/ theorem frameRule (mul : MatrixCond_24) (congr : MatrixCond_21) (fderivEqAdd : MatrixTransvectionCond) (sc : SubfieldMatrixCond)
    (fin : MatrixDetCond_9) : LamCond_3 := by
  intro unifEqRoot frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (unifEqRoot p n B (fun g => MatAlg ξ g) (fun a b c hab => fderivEqAdd p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg
/-- 由 lim 推出 LamCond_2。 -/
theorem limRule (gramAux_6 : ArithAllDegreesFormCond_11) (gram : ArithAllDegreesFormCond_10) (sub : ArithAllDegreesFormCond_2) (normal : SystemLeadCond_2) (gramAux_8 : MatrixIsUnitCond)
    (lamVec : SubmodZModCond_6) (one : SubmodZModCond_18) (unit : ArithAllDegreesFormCond_3) (gramAux_7 : SubmodZModCond_9) (mvPDvdEval : ArithAllDegreesFormCond_4) :
    LamCond_2 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : SubmodZModCond_10 ξ := unit lim gramAux_8 lamVec one p W n ζ ξ κ hn hp ex rule tr
  have as : SubmodZModCond_11 ξ ∧ SubmodZModCond_12 ξ := gramAux_6 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.zMod_5, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u, mvPDvdEval lim gramAux_8 gramAux_7 p W n ζ ξ κ hn hp ex rule tr u⟩
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M68199
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
/-- 改写后证明 x = y。 -/ private theorem xEqY_2 (lim : PrimeSubfieldCond_2) {p : ℕ} [Fact p.Prime] {M : FMS.{0} (ResGeo.PFC p)} {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, SuccH x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => SuccH.reflA x (by simp)⟩ ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e
/-- 清除分母后证明 SuccH (t • x) (t • y) (t * c)。 -/
private theorem sfGe {p : ℕ} [Fact p.Prime] {M : FMS.{0} (ResGeo.PFC p)} {x y : M.F} {c : ℝ} (t : ℝ≥0) (h : SuccH x y c) : SuccH (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RMA.valEqZero3, RMA.valEqZero3]
    exact SuccH.reflA _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [L2F.stepBd ht, L2F.stepBd ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp
/-- 分情况证明关于维特向量的断言。 -/ private theorem matrixAux_136 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IsFrame (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α l).coeff 0) = fun α => Pi.basisFun (ResGeo.PFC p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent
/-- 逐步推得条件 ArithAllDegreesFormCond_11。 -/ theorem limRule_2 : ArithAllDegreesFormCond_11 := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b hZImpl hw => ?_, fun {A σ} _ _ _ Z w t a hZImpl hw => ?_⟩
  · obtain ⟨E, hE, opTgt⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] hZImpl hw
      fun _ => matrixAux_136
    refine xEqY_2 lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := opTgt ε hε
    have n0 := hN 0
    have n1 := hN 1
    have n2A := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 n2A
    rw [isHomA, FMS.coneE] at n2A
    have := n2A.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, opTgt⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] hZImpl hw
      fun _ => matrixAux_136
    refine xEqY_2 lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := opTgt ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE, z.smul E t a hE] at n0 n1
    rw [isHomA, FMS.cone2] at n1
    have := n1.symm.trans (sfGe t n0)
    exact this.mono (by nlinarith)
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M06017
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.ResGeo Arithmetic.AllDegreesForm
/-- 分情况证明左端表达式等于 Matrix.transvection a b (c : R)。 -/ private theorem matrixEq_504 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp
/-- 用矩阵定义 toFunMatrix。 -/ private def toFunMatrix {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B} (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel, Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel, Matrix.transvection_zero, Matrix.one_mulVec]
/-- 逐点验证条件 MatrixTransvectionCond。 -/ theorem matrixDetTransvectionOfNe : MatrixTransvectionCond := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x hZImpl hL
  have hE : LocU (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) =
        fun ω => toFunMatrix hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← matrixEq_504]
      rfl
    rw [key]
    exact ExpDep.smIndep hZImpl _
  have hidAux : ∀ y, PPM.isHomA (FMS.SubAppH.idA W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨SMS.Hom.idA _, SMS.Hom.idA _, FMS.SubAppH.idA _, FMS.SubAppH.idA _, fun y => by rw [hidAux, hidAux], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) hZImpl hE (hL i)
  rw [matrixEq_504] at hp
  rw [hidAux]
  convert PPM.SuccH.reflA (ξ Z (L i * Matrix.transvection a b (c : WittVectorSubfieldCarrier p)) (x i)) hε.le using 2
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M03892
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open Arithmetic.AllDegreesForm
/-- 由 lim 推出 SubmodZModCond_18。 -/
theorem limGram (gramAux_6 : ArithAllDegreesFormCond_11) (gram : ArithAllDegreesFormCond_10) (sub : ArithAllDegreesFormCond_2) (gramAux_8 : MatrixIsUnitCond)
    (lamVec : SubmodZModCond_6) (gramAux_9 : SubmodZModCond_14) (one : SubmodZModCond_5) : SubmodZModCond_18 :=
  fun lim => one lim gramAux_6 sub gram gramAux_8 lamVec gramAux_9
/-- 由 limRule 推出 LamCond_2。 -/
theorem gramNormal (gramAux_6 : ArithAllDegreesFormCond_11) (gram : ArithAllDegreesFormCond_10) (sub : ArithAllDegreesFormCond_2) (normal : SystemLeadCond_2) (gramAux_8 : MatrixIsUnitCond)
    (lamVec : SubmodZModCond_6) (gramAux_9 : SubmodZModCond_14) (one : SubmodZModCond_5) (unit : ArithAllDegreesFormCond_3)
    (gramAux_7 : SubmodZModCond_9) (mvPDvdEval : ArithAllDegreesFormCond_4) : LamCond_2 := limRule gramAux_6 gram sub normal gramAux_8 lamVec
    (limGram gramAux_6 gram sub gramAux_8 lamVec gramAux_9 one) unit gramAux_7 mvPDvdEval
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M86651
namespace Arithmetic.AllDegreesForm
/-- 由 frameRule 推出 LamCond_3。 -/ theorem lamCond_2 : LamCond_3 :=
  ModuleRealization.Frames.frameRule ModuleRealization.Frames.matrixCond_21 ModuleRealization.Frames.wittVectorIsUnitOfCoeffZeroNeZero
    ModuleRealization.Frames.matrixDetTransvectionOfNe ModuleRealization.Frames.ruleEventuallyAll ModuleRealization.Frames.ruleEquiv
end Arithmetic.AllDegreesForm
end

section -- P.M73580
namespace Arithmetic.AllDegreesForm
open ModuleRealization.Frames
/-- 由 gramNormal 推出 LamCond_2。 -/ theorem gramNormalLimRule : LamCond_2 :=
  gramNormal limRule_2 hruleZeta ruleZeta hruleMatrix hruleHbase limKey limMatrix keyAux subfieldMatrix
    limAux hruleMatrix_2
end Arithmetic.AllDegreesForm
end

section -- P.M99098
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
/-- 要求满足 SubmodZModCond_21 ξ l。 -/
def ArithAllDegreesFormCond_60 : Prop := PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmodZModBotData ζ ξ κ → ∀ l, SubmodZModCond_20 ξ l → SubmodZModCond_21 ξ l
/-- 用存在条件刻画与矩阵有关的性质。 -/ def SubmodZModCond_22 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ κ => BaseSubmodZModBotData ζ ξ κ →
  ∀ κ₁ l, SmOnePt ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n)), LocU (fun ω α => Sum.elim Z V α ω) → LocU (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, MatrixSubfieldCond ζ ξ (Sum.elim Z V) (.inr b) N ∧ MatrixSubfieldCond ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : ResGeo.PFC p) (j : Fin n), dist (ξ (Sum.elim Z V) (matrixAux_184 b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (matrixAux_184 b k c t) (Pi.single ((), j) 1)) ≤ 4 * l * √(ResGeo.H fun ω => Z k ω - Z' k ω)
/-- 要求满足 SubmodZModCond_20 ξ l。 -/
def LamCondCond_14 : Prop := PrimeSubfieldCond_2 → PrimeMatrixCond_8 → PrimeMatrixCond_7 → LamCond_3 → ArithAllDegreesFormCond_95 → ArithAllDegreesFormCond_88 →
  SubmodZModCond_22 → PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmodZModBotData ζ ξ κ → ∀ κ₁ l, SmOnePt ζ κ κ₁ l → SubmodZModCond_20 ξ l
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M85173
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace ArithAllDegreesFormCond_60
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}
/-- 逐点验证距离的比较关系。 -/ theorem distLeSum_11 (rule : BaseSubmodZModBotData ζ ξ κ) {l : ℝ≥0} (one : SubmodZModCond_20 ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (hZImpl : LocU fun ω α => Z α ω) (hZ' : LocU fun ω α => Z' α ω) (hw : IsFrame w) (x : σ × Fin n) : dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(ResGeo.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have valuationCond_11 : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have hNeA : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne hNeA 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) = Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) = (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : IsFrame (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ hZImpl hw valuationCond_11, rule.sub Z' w i _ hZ' hw valuationCond_11, restrict]
  exact one Z Z' _ x.2 hZImpl hZ' frame
/-- 改写后证明 ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0。 -/ theorem matrixEqEqOne_2 (rule : BaseSubmodZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hY : LocU fun ω α => Y α ω) (hw : IsFrame w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [smul_zero] at h
/-- 给出 dist (ξ Z w a) (ξ Z' w a) 的上界。 -/
theorem filterLeDist (rule : BaseSubmodZModBotData ζ ξ κ) {l : ℝ≥0} (one : SubmodZModCond_20 ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (a : σ × Fin n → ℝ≥0)
    (hZImpl : LocU fun ω α => Z α ω) (hZ' : LocU fun ω α => Z' α ω) (hw : IsFrame w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α, √(ResGeo.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(ResGeo.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, matrixEqEqOne_2 rule Z w hZImpl hw, matrixEqEqOne_2 rule Z' w hZ' hw, RMA.distE]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) = a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ hZImpl hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ hZImpl hw, rule.smul Z' w _ _ hZ' hw, Finset.sum_insert hx]
      refine (RMA.distBd _ _ _ _).trans ?_
      rw [RMA.distE]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤ a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (distLeSum_11 rule one Z Z' w hZImpl hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ
end ArithAllDegreesFormCond_60
/-- 由 p 推出 ArithAllDegreesFormCond_60。 -/ theorem ruleHZ : ArithAllDegreesFormCond_60 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a hZImpl hZ' hw
  exact ArithAllDegreesFormCond_60.filterLeDist rule one Z Z' w a hZImpl hZ' hw
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end
