import Conjectures.Goldbach.AlreadSlopeTwo.UnipotentAverages3
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders3
import Conjectures.Goldbach.AlreadSlopeTwo.PrimeErrors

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

/-! 逐层约化维特向量，比较模素数幂的线性作用与剩余域上的作用。 在格表达式中组合消失条件，控制良素数处的秩与误差。 在各个素数处比较有理点的约化，控制多轮提升的误差。 -/

section -- P.M38895
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA
open APF.PPM (SubEqCases SmModules SuccH sgSub)
variable {p : ℕ} [Fact p.Prime] [NeZero p]
/-- 用维特向量定义 SubmodZModCarrier。 -/ def SubmodZModCarrier (W : ResGeo.ResGG p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → MSS → ZMod (p ^ n)) → Matrix σ A (WittVectorSubfieldCarrier p) → (σ × Fin n → ℝ≥0) → W.M.F
/-- 记录与系数有关的约束。 -/ def IsFrame {A σ : Type} (w : Matrix σ A (WittVectorSubfieldCarrier p)) : Prop :=
  LinearIndependent (ResGeo.PFC p) fun α l => (w α l).coeff 0
/-- 根据条件分段定义 matrixAux_83。 -/
def matrixAux_83 {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p)) :
    Matrix σ A (WittVectorSubfieldCarrier p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0
/-- 根据条件分段定义 arithmeticAllDegreesForm_4。 -/ def arithmeticAllDegreesForm_4 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0
/-- 以 (s.coeff 0 : ResGeo.PFC p) 定义此量。 -/ def onePointSubfield_2 (s : WittVectorSubfieldCarrier p) : OnePoint (ResGeo.PFC p) := (s.coeff 0 : ResGeo.PFC p)
variable {W : ResGeo.ResGG p} {n : ℕ}
/-- 将 base、pull 等组织成一组数据。 -/ structure BaseSubmodZModBotData (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a, LocU (fun ω α => E α ω) → ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → MSS → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a, LocU (fun ω α => Z α ω) →
    LocU (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IsFrame w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a = ξ Z (w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a
  zMod_5 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (g : sgEquiv), LocU (fun ω α => Z α ω) → IsFrame w → g • ξ Z w a = ξ (fun α => moveVar g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b,
    LocU (fun ω α => Z α ω) → IsFrame w → ξ Z w (a + b) = (APF.RMA.box (ξ Z w a) (ξ Z w b))
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (t : ℝ≥0) a, LocU (fun ω α => Z α ω) → IsFrame w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b, LocU (fun ω α => Z α ω) → IsFrame w →
    cPair (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (i : τ ↪ σ) a, LocU (fun ω α => Z α ω) → IsFrame w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    LocU (fun ω α => Z α ω) → IsFrame w → SubEqCases (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (u : σ → WittVectorSubfieldCarrier p), LocU (fun ω α => Z α ω) → IsFrame w → (∀ α, IsUnit (u α)) → ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  mvPDvdEval : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (α γ : σ) (i : ℕ) (χ : WittVectorSubfieldCarrier p), α ≠ γ → LocU (fun ω α => Z α ω) → IsFrame w →
    (∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittVectorSubfieldCarrier p) ^ i * χ) • w γ)) a = ξ Z w a
/-- 限制 dist (ξ Z w a) (ξ Z' w a) 的上界。 -/ def SubmodZModCond_21 (ξ : SubmodZModCarrier W n) (l : ℝ≥0) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z Z' : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    LocU (fun ω α => Z α ω) → LocU (fun ω α => Z' α ω) → IsFrame w →
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α, √(ResGeo.H fun ω => Z α ω - Z' α ω)
/-- 规定半径所需满足的全称条件。 -/ def SubmodZModCond_15 (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ)
    (u : Fin k → W.M.F) (s : WittVectorSubfieldCarrier p), LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β, SubMem (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) →
    ∑ v, radius (ξ Z w a) * (radius (ξ Z w a) - dist (u v) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a)) -
        ∑ β, (eNNRealLeMetric n κ (fun j => a (top β, j)) - eNNRealLeMetric n κ fun j => a (bot β, j)) ≤
      cPair (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) (ξ Z (matrixAux_83 top bot s w) a)
/-- 要求以 √(2 * κ) 为上界。 -/ def SubmodZModCond_25 (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (j : Fin n)
    (k : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : WittVectorSubfieldCarrier p), LocU (fun ω α => Z α ω) → IsFrame w →
    Function.Injective (fun v => (N v : ZMod p)) → (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) → c 0 = 1 → c 1 = 1 → (∀ v, c v ≤ 1) →
    dist (evalE7 p (fun v => oneCl (N v : ZMod p))
        (fun v => c v • ξ Z (matrixAux_83 (fun _ : Unit => false) (fun _ => true) (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))
        (onePointSubfield_2 s))
      ((∑ v, c v) • ξ Z (matrixAux_83 (fun _ : Unit => false) (fun _ => true) s w) (arithmeticAllDegreesForm_4 j)) ≤ √(2 * κ)
/-- 要求 ZMod (p ^ n), LocU (fun ω α => E α ω) 等条件。 -/ def SubmodZModCond_4 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (L : ∀ i, Matrix (τ i) σ (WittVectorSubfieldCarrier p)) (a : ∀ i, τ i × Fin n → ℝ≥0),
    LocU (fun ω α => Z α ω) → IsFrame w → (∀ i, IsFrame (L i)) → ∃ E : σ → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSMS.Hom W.M.toSMS) (hΦ : FMS.SubAppH Φ) (hΨ : FMS.SubAppH Ψ), (∀ y, PPM.isHomA hΦ (PPM.isHomA hΨ y) = y) ∧
        ∀ i, SuccH (PPM.isHomA hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε
/-- 根据条件分段定义 matrixAux_177。 -/
def matrixAux_177 {σ : Type} [DecidableEq σ] (β : σ) (z : WittVectorSubfieldCarrier p) : Matrix Unit (σ × Bool) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun _ x => if x = (β, false) then 1 else if x = (β, true) then z else 0
/-- 用存在条件刻画与维特向量有关的性质。 -/ def SubmodZModCond_8 (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (hj : ∀ β, j β < n) (E : σ × Bool → MSS → ZMod (p ^ n)),
    LocU (fun ω α => E α ω) → ∃ b : SmModules ζ κ j E, ∀ β (z : WittVectorSubfieldCarrier p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : WittVectorSubfieldCarrier p,
      (WittVector.frobenius)^[D + j β] x = z → SuccH (sgSub (PPM.ofFnUnits (n := j β + 1) (fun y => ((b.X β).finsuppEqAdd y).map (b.logAbs β)) D x) •
            (((b.X β).finsuppEqAdd 0).map (b.logAbs β)).up)
          (ξ E (matrixAux_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)) (c / (p : ℝ) ^ D)
/-- 将 exact、matNeZero 等组织成一组数据。 -/ structure ModuleRealization (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) : Prop where
  exact : PPM.ValMvP ζ κ
  matNeZero : BaseSubmodZModBotData ζ ξ κ
  mod : SubmodZModCond_21 ξ l
  evalEqMap : SubmodZModCond_15 ξ κ
  fibre : SubmodZModCond_25 ξ κ
  transport : SubmodZModCond_4 ξ
  action : SubmodZModCond_8 ζ ξ κ
/-- 要求存在满足模整数环条件的 ζ。 -/ def LamCond_5 {η : ℝ} {Λ : Finset ℝ} (𝒥 : ResGeo.ExpSr W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, ResGeo.window η l ⊆ PPM.windowRange p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, ResGeo.hiEnd η l ≤ lam) →
    ∃ (ζ : BotCases W n) (ξ : SubmodZModCarrier W n), SmOnePt ζ (PPM.zetaA η Λ) (PPM.zeta2 η Λ) lam ∧ ModuleRealization ζ ξ (PPM.zetaA η Λ) lam ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0), LocU (fun ω α => E α ω) →
        dist (ζ E a) (limNe 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * ResGeo.winMass η))
end Arithmetic.AllDegreesForm
end
end

section -- P.M40786
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.Reg
open APF APF.ResGeo APF.PPM RMA
section CoeffH
variable [K : srA] {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 用线性估计证明乘方的比较关系。 -/ theorem monotoneLift {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in subIff2,
    (Arithmetic.Reg.erA s) a ≤ (Arithmetic.Reg.erA s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [antitoneBd, lamBd2] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩
/-- 证明 SubIffFamCond_3 d n C₀ j a' c'。 -/ theorem SubIffFamCond_3.mono {j a a' c c' : ℕ} (h : SubIffFamCond_3 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    SubIffFamCond_3 d n C₀ j a' c' := by
  filter_upwards [h, monotoneLift ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩
/-- 用线性估计证明 SubIffFam4 d n C₀ C₁ j a c'。 -/ theorem SubIffFam4.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SubIffFam4 d n C₀ C₁ j a c) (hc : c ≤ c') :
    SubIffFam4 d n C₀ C₁ j a c' := by
  filter_upwards [h, monotoneLift (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
/-- 用ℕ定义 subringMvPowerSeries_2。 -/ def subringMvPowerSeries_2 : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * subringMvPowerSeries_2 j + 1729
omit K in
/-- 求出 subringMvPowerSeries_2 j + 1729 的等价表达式。 -/ theorem addEqPow_13 (j : ℕ) : subringMvPowerSeries_2 j + 1729 = 1729 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [subringMvPowerSeries_2, pow_succ]; omega
variable [Bd (n : ℝ)] [Bd (C₀ : ℝ)] [Bd C]
/-- 用归纳法证明乘方的比较关系。 -/ theorem succPosLe (hA : d.NumMap C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 3) ≤ K.al → subringMvPowerSeries_2 j ≤ K.be → SubIffFamCond_3 d n C₀ j a (subringMvPowerSeries_2 j) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => filterUpwardsIsRat hA a
  | succ j ih =>
    intro hj a₅ halAux hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a₅ + 3) = 1755 ^ j * (1755 * a₅ + 5265) := by ring
    have low : 1755 * a₅ + 5265 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ halAux)
    rw [subringMvPowerSeries_2] at hbe ⊢
    obtain ⟨a₄, e₄, h₅⟩ := maxIdealId2 hA h₀ hj a₅ (by omega)
    obtain ⟨a₃, e₃, h₄⟩ := castEqV hA h₀ hj a₄ (by omega)
    obtain ⟨a₂, e₂, h₃⟩ := eval8 hA h₀ hj a₃ (by omega)
    obtain ⟨a₁, e₁, h₂⟩ := starE hA h₀ hj a₂ (by omega)
    have hc := ih (Nat.le_of_lt hj) a₁ ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ halAux)) (by omega)
    obtain ⟨c₂, f₂, k₂⟩ := h₂ (subringMvPowerSeries_2 j) (by omega)
    obtain ⟨c₃, f₃, k₃⟩ := h₃ c₂ (by omega)
    obtain ⟨c₄, f₄, k₄⟩ := h₄ c₃ (by omega)
    obtain ⟨diagonalAux_6, f₅, hCBd3⟩ := h₅ c₄ (by omega)
    exact (hCBd3 (k₄ (k₃ (k₂ hc)) (hc.mono (by omega) (by omega)))).mono le_rfl (by omega)
/-- 用归纳法证明乘方的比较关系。 -/ theorem monoZeroLeLe (hA : d.NumMap C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Bd C₁] :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 12) ≤ K.al → subringMvPowerSeries_2 j + 225 ≤ K.be → SubIffFam4 d n C₀ C₁ j a (subringMvPowerSeries_2 j + 224) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => (ar30 hA C₁ a).mono (Nat.zero_le _)
  | succ j ih =>
    intro hj a' halAux hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a' + 12) = 1755 ^ j * (1755 * a' + 21060) := by ring
    have low : 1755 * a' + 21060 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ halAux)
    have hS : subringMvPowerSeries_2 (j + 1) = 2 * subringMvPowerSeries_2 j + 1729 := rfl
    obtain ⟨a, singleIdentity, h⟩ := fgDefMapSpanGt hA h₀ C₁ hj a' (by omega)
    have h₁ := succPosLe hA h₀ (j + 1) hj a ((Nat.mul_le_mul_left _ (by omega)).trans halAux) (by omega)
    have h₂ := ih (Nat.le_of_lt hj) a ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ halAux)) (by omega)
    obtain ⟨c, polynomialEqMvPolynomial, hc⟩ := h (subringMvPowerSeries_2 (j + 1)) (by omega)
    exact polynomialEqMvPolynomial ▸ hc h₁ (h₂.mono (by omega))
/-- 借助整数运算证明乘方的比较关系。 -/ theorem zLeValEq (hA : d.NumMap C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Bd C₁] (halAux : 17 * 1755 ^ n ≤ K.al)
    {c : ℕ} (hc : 1729 * 2 ^ n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in subIff2, ∀ j : Fin n,
    ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J →
      Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z ((Arithmetic.Reg.erA s) 5) ((Arithmetic.Reg.val5 s) * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  refine eventually_all.2 fun j => ?_
  have h₁ : 1755 ^ ((j : ℕ) + 1) ≤ 1755 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₂ : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₃ := addEqPow_13 ((j : ℕ) + 1)
  exact (monoZeroLeLe hA h₀ C₁ (j + 1) j.2 5 (by omega) (by omega)).mono (by omega)
end CoeffH
/-- 利用单调性证明最大值的等式。 -/ theorem resLogGt {A : AGG} (d : ArakDeg A) {C : ℝ} (h : d.NumMap C) {n C₀ m b c : ℕ} {C₁ J t : ℝ} (h₀ : 10 ≤ C₀)
    (aeval0 : n ≤ m) (hMBound_15 : C₀ ≤ m) (hMBound_14 : C₁ ≤ m) (max6 : C ≤ m) (hb : 17 * 1755 ^ n + m + 5 ≤ b)
    (hc : 1729 * 2 ^ n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (finsuppSingle_53 : t ^ (b * c) ≤ J) (diffExp : Real.log J ≤ t) : resLog d (fun p _ _ _ 𝒥 => LamSm (p := p) 𝒥) n C₀ C₁ b
      (max (b * c) (10 * ((n + 4) * C₀ + 21))) J t := by
  have two : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let K : srA.{0} := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : Bd (n : ℝ) := ⟨Nat.cast_le.2 aeval0⟩
  have : Bd (C₀ : ℝ) := ⟨Nat.cast_le.2 hMBound_15⟩
  have : Bd C₁ := ⟨hMBound_14⟩
  have : Bd C := ⟨max6⟩
  have all := iffIffSr.1 ((zLeValEq (n := n) h h₀ C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((mulLePow2 n (C₀ := C₀) (by omega)).and (lamBd2.and (lamBd 2 1 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))))))
  have idealLeOne : (7 : ℝ) ≤ t := (xLeSr (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hJA : (7 : ℝ) ≤ J := idealLeOne.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans finsuppSingle_53)
  have ok : ∀ l : ℝ, t ^ b / 2 ≤ l → l ≤ t ^ b → srA.SrLam ⟨J, l⟩ := fun l hl hl' => by
    have hpowA : t ^ (b - 1) ≤ l :=
      calc t ^ (b - 1) = t ^ (b - 1) * 2 / 2 := by ring
        _ ≤ t ^ (b - 1) * t / 2 := by gcongr; linarith
        _ = t ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, hpowA, ?_, diffExp⟩
    calc l ^ c ≤ (t ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) hpowA) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT finsuppSingle_53 idealLeOne
  have e_t : ∀ s : Sc, sumEv s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have existsCongr : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    combEqAdd_3 (p := p) (A.res p) n _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hJA.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, suppLeLog, hUnivGtGood, hgood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, suppLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) := (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Arithmetic.Reg.val5, Arithmetic.Reg.srMem, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDepPos_3 : DependsOn (fun ω => E ω ≠ sm2 _ L ω) (I : Set MAI) := fun ω ω' hω => by
      simp only [sm2, dependsIffInr.2 hI hω, dependsIffInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (smUnivEq hDepPos_3).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Arithmetic.Reg.erA, e_t]; linarith)
end Arithmetic.Reg
end
end

section -- P.M69312
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA
variable {A : AGG} (d : ArakDeg A) {C : ℝ} {n C₀ : ℕ} (𝒢 : ∀ s, Arithmetic.Reg.FamA A n C₀ s → Prop)
/-- 要求存在满足乘方条件的 y。 -/
def Arithmetic.E.DnsEstimates.ArithSubIffCond_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ 𝒮 : Arithmetic.Reg.FamA A n C₀ s, 𝒢 s 𝒮 →
  ∀ V : MSS → ℤ, MatPosBits s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n j)) → ∃ y, IsRat d y (Arithmetic.Reg.sumEv s + 1) (s.lam ^ c) ∧
    Arithmetic.Reg.RedFun 𝒮 (Arithmetic.Reg.erA s a) (Arithmetic.Reg.erA s a) y (fun p => (𝒮 p).T.G j) V
/-- 规定乘方所需满足的全称条件。 -/
def Arithmetic.E.DnsEstimates.ArithSubIffCond (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ 𝒮 : Arithmetic.Reg.FamA A n C₀ s,
  𝒢 s 𝒮 → ∀ z : ℝ, 10 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z
    (Arithmetic.Reg.erA s a) (Arithmetic.Reg.val5 s * j * z + s.lam ^ c)
variable {d 𝒢} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
omit hA in
/-- 逐步推得乘方的比较关系。 -/
theorem Arithmetic.E.DnsEstimates.zLeLam {j a c : ℕ} (hj : j ≤ n) (h : Arithmetic.E.DnsEstimates.ArithSubIffCond_2 d 𝒢 j (a + 1) c) (hA : NumMap d C)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] (hAddLeArith_2 : a + 2 ≤ Arithmetic.Reg.srA.al) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2,
    ∀ (𝒮 : Arithmetic.Reg.FamA A n C₀ s), 𝒢 s 𝒮 → ∀ z : ℝ, s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ →
    Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z ((Arithmetic.Reg.erA s) a) (s.lam ^ c) := by
  filter_upwards [h, Arithmetic.Reg.inj2 (n := n) hA h₀, Arithmetic.Reg.arSubIff7 n (C₀ := C₀) (by omega), Arithmetic.Reg.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.Reg.powBdA19 2 0 a (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.mulBd7 1 (a + 1) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)), Arithmetic.Reg.antitoneBd,
    Arithmetic.Reg.evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num)), Arithmetic.Reg.cBd 1 (Arithmetic.Reg.xLeSr (by norm_num))]
    with s h htrAux mulEqCard ⟨hΔ, _, hbase⟩ torsionPoints_2 hti ⟨pos, _⟩ ht hJA 𝒮 h𝒢 z hz hz'
  clear hAddLeArith_2
  have hL := sm83 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.algMap n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) hJA])) (one_le_pow₀ hJA)) hbase
  have size : Real.exp z ≤ s.logLeRk2 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logSubIff n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.algMap n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logSubIff, Real.exp_log (by linarith)]
      _ ≤ (s.algMap n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 h𝒢 _ (mulEqCard z _ hz hL) fun ω => (smLeExp (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at torsionPoints_2
  exact htrAux 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvReflMat j hj).eqv, (𝒮 p).T.diffHj j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
/-- 选取 a 使 a = a' + 9。 -/ theorem Arithmetic.E.DnsEstimates.existsArithSubring (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] [Arithmetic.Reg.Bd (C₁ : ℝ)] [Arithmetic.Reg.Bd (C : ℝ)] (hAddLeArith_2 : a' + 10 ≤ Arithmetic.Reg.srA.al) : ∃ a : ℕ, a = a' + 9 ∧ (∀ c : ℕ, c + 225 ≤ Arithmetic.Reg.srA.be → ∃ C' : ℕ, C' = c + 224 ∧ (
    Arithmetic.E.DnsEstimates.ArithSubIffCond_2 d 𝒢 (j + 1) a c → Arithmetic.E.DnsEstimates.ArithSubIffCond d 𝒢 C₁ j a c → Arithmetic.E.DnsEstimates.ArithSubIffCond d 𝒢 C₁ (j + 1) a' C')) := by
  refine ⟨a' + 3 + 6, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨c', hAr2, xRepAux_3⟩ := Arithmetic.Reg.subringMembershipBound (n := n) hA h₀ C₁ (κ := a' + 3) (by omega) (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨M, hArBd, hM⟩ := Arithmetic.Reg.rLeLam n h₀ C₁ c c' (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  refine ⟨M + 1, by omega, fun hT0Aux hT => ?_⟩
  filter_upwards [xRepAux_3, hM, hT, Arithmetic.E.DnsEstimates.zLeLam (n := n) h₀ hj hT0Aux hA (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.mulLePow_17 C₁, Arithmetic.Reg.powBoundAux_99 (κ := a' + 3) (by omega), Arithmetic.Reg.addLeMul (n := n) (Nat.zero_lt_of_lt hj) (a' + 3),
    Arithmetic.Reg.rLeAdd a', Arithmetic.Reg.lamNonneg, Arithmetic.Reg.arSubIff2, Arithmetic.Reg.antitoneBd, Arithmetic.Reg.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.Reg.lamBd2]
    with s xRepAux_3 ⟨hB, hM⟩ hT hbase primeCond_24 ⟨_, hk, hk'⟩ hstepA hend ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, htlAux, _⟩ 𝒮 h𝒢 z hz hzJ
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd
  change 0 ≤ (Arithmetic.Reg.val5 s) at σ
  change (Arithmetic.Reg.sumEv s) ^ (a' + 3) ≤ (Arithmetic.Reg.kkA s) (a' + 3) at hk
  change ((Arithmetic.Reg.kkA s) (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := ((Arithmetic.Reg.kkA s) (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * (Arithmetic.Reg.sumEv s)⌋₊, (r : ℝ) ≤ 5 * (Arithmetic.Reg.sumEv s) := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have hpowA : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ (Arithmetic.Reg.val5 s) * (n * (s.logSubIff n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ (Arithmetic.Reg.erA s) (a' + 3 + 6) + 2 * (Arithmetic.Reg.srMem s) * √(winMass (Arithmetic.Reg.srMem s)) / k + (Arithmetic.Reg.erA s) (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z (Arithmetic.Reg.oneA s (a' + 3) k r)
    ((Arithmetic.Reg.val5 s) * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, TranscendentalEval.add35]
    refine Arithmetic.Reg.ar23 (hbase 𝒮 h𝒢 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ (Arithmetic.Reg.val5 s) * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [hpowA c', mul_nonneg r.cast_nonneg (hpowA M)]
  have step : ∀ r < ⌊5 * (Arithmetic.Reg.sumEv s)⌋₊, ∀ α z, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.logSubIff n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := TranscendentalEval.oneLeLog (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (expSubIff z) := Real.log_natCast_nonneg _
    have mulReal := (hend k r hk r.cast_nonneg hr').1
    have hPowBd75 := (hM j (z - Real.log (expSubIff z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine Arithmetic.Reg.ar23 (xRepAux_3 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 h𝒢 _ (by linarith) (by linarith)) (hstepA k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [hpowA c'])) (le_of_eq ?_) ?_
    · simp only [Arithmetic.Reg.oneA, Nat.cast_succ]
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
  have hw₀ : 0 ≤ ⌊5 * (Arithmetic.Reg.sumEv s)⌋₊ * (1 / k) * √(winMass (Arithmetic.Reg.srMem s)) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, EvalGtNcard.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := TranscendentalEval.distEqMul (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).dist8] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
end
end
end

section -- P.M58217
namespace Arithmetic.E.DnsEstimates
/-- 用和定义 maxAux_24。 -/ def maxAux_24 (n : ℕ) : ℕ := (108 * n + 72) * (n + 1) + max18 2000 n + 10
/-- 以 530 + 224 * n 定义此量。 -/ def maxAux_23 (n : ℕ) : ℕ := 530 + 224 * n
/-- 用和定义 maxAux_36。 -/ def maxAux_36 (n : ℕ) : ℕ := 2 * (maxAux_24 n * maxAux_23 n) + 10 * (maxAux_24 n + 30)
open APF in
/-- 规定对数所需满足的全称条件。 -/ def MaxLogCond_2 : Prop := ∀ {A : AGG} (d : ArakDeg A), d.NumMap 2000 → ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (maxAux_24 n * maxAux_23 n) ≤ J → Real.log J ≤ t →
  Reg.resLog d (fun p _ _ _ 𝒥 => PPM.LamSm (p := p) 𝒥) n 10 2 (maxAux_24 n) (maxAux_24 n * maxAux_23 n) J t
end Arithmetic.E.DnsEstimates
end

section -- P.M66643
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.PPM
open Arithmetic.Reg (srA sumEv srMem erA val5 iffIffSr monotoneLift xLeSr)
variable (num : SrSm) (zero : SrAr) (succ : SrAr3) (small : SrAr2)
include num zero succ small
section CoeffH
variable [K : srA.{0}] {A : AGG} {d : ArakDeg A} {C : ℝ} {n : ℕ} [Reg.Bd (n : ℝ)] [Reg.Bd ((10 : ℕ) : ℝ)] [Reg.Bd C]
/-- 用归纳法证明ArithSubIffCond_2的等式。 -/
theorem filterUpwardsMonotoneLift (hA : d.NumMap C) (hn : 1 ≤ n) (halAux : (108 * n + 72) * (n + 1) + 9 ≤ K.al) {j a c : ℕ} (hj : j ≤ n)
    (ha : a ≤ 9 * n + 5) (hc : 256 ≤ c) : ArithSubIffCond_2 d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, Coeff2 (𝒮 p)) j a c := by
  have hAddEq_125 : (12 * (9 * n + 5) + 12) * (n + 1) + 9 ≤ K.al := by rwa [show 12 * (9 * n + 5) + 12 = 108 * n + 72 by ring]
  filter_upwards [iffIffSr.2 fun _ h => h, monotoneLift ha hc, Arithmetic.Reg.lamBd2] with s hs m pos 𝒮 hMem_30 V hV sz
  have e : ((s.lamE : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have adm : NatAbsMin n (9 * n + 5) s := ⟨hn, by omega, hAddEq_125, hs⟩
  have low : ∀ p, ∃ (D : DigMod (𝒮 p).W) (L : GoodTower D (srMem s) s.lamE), ∀ j, (𝒮 p).T.G j = (L.G j).up n := fun p => by
    rw [e]; exact hMem_30 p
  choose D L link using low
  let T : ArName (9 * n + 5) 𝒮 := ⟨D, L, fun p => (strictEqUniv (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → EqvMvP d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  obtain ⟨y, hy, hl⟩ := small T hA adm j hj (all j j le_rfl hj) V hV sz
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩
/-- 用归纳法证明乘方的比较关系。 -/ theorem zLeArith (hA : d.NumMap C) (hn : 1 ≤ n) (C₁ : ℝ) [Reg.Bd C₁] (halAux : (108 * n + 72) * (n + 1) + 9 ≤ K.al)
    {c : ℕ} (hc : 530 + 224 * n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ j : Fin n,
    ∀ 𝒮 : Arithmetic.Reg.FamA A n 10 s, (∀ p, Coeff2 (𝒮 p)) → ∀ z : ℝ, 10 * s.logSubIff n 10 ≤ z → z ≤ C₁ * s.J →
      Arithmetic.Reg.IsRatVal d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (erA s 5) (val5 s * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  have facBd : 108 * n + 72 ≤ K.al := by nlinarith
  have all : ∀ j ≤ n, ∀ a, a + 9 * j ≤ 9 * n + 5 → ArithSubIffCond d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, Coeff2 (𝒮 p)) C₁ j a (256 + 224 * j) := fun j => by
    induction j with
    | zero =>
      exact fun _ a _ => Filter.Eventually.mono
        ((Arithmetic.Reg.ar30 (n := n) (C₀ := 10) hA C₁ a).mono (Nat.zero_le _)) fun s h 𝒮 _ => h 𝒮
    | succ j ih =>
      intro hj a' ha
      obtain ⟨a, singleIdentity, h⟩ := existsArithSubring (𝒢 := fun _ 𝒮 => ∀ p, Coeff2 (𝒮 p)) hA le_rfl C₁ hj a' (by omega)
      obtain ⟨c, polynomialEqMvPolynomial, hc⟩ := h (256 + 224 * j) (by omega)
      rw [show 256 + 224 * (j + 1) = c by omega]
      exact hc (filterUpwardsMonotoneLift num zero succ small hA hn halAux hj (by omega) (by omega)) (ih (by omega) a (by omega))
  refine eventually_all.2 fun j => ?_
  filter_upwards [all (j + 1) j.2 5 (by omega), monotoneLift (le_refl 5) (show 256 + 224 * ((j : ℕ) + 1) ≤ c by omega)]
    with s H m 𝒮 hMem_30 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 hMem_30 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
end CoeffH
/-- 利用单调性证明最大值的等式。 -/ theorem resLogGt {A : AGG} (d : ArakDeg A) {C : ℝ} (h : d.NumMap C) {n m b c : ℕ} {C₁ J t : ℝ} (hn : 1 ≤ n)
    (aeval0 : n ≤ m) (modelAux_8 : 10 ≤ m) (hMBound_14 : C₁ ≤ m) (max6 : C ≤ m) (hb : (108 * n + 72) * (n + 1) + m + 10 ≤ b) (hc : 530 + 224 * n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (finsuppSingle_53 : t ^ (b * c) ≤ J) (diffExp : Real.log J ≤ t) :
    Arithmetic.Reg.resLog d (fun p _ _ _ 𝒥 => PPM.LamSm (p := p) 𝒥) n 10 C₁ b
      (max (b * c) (10 * ((n + 4) * 10 + 21))) J t := by
  let K : srA.{0} := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : Reg.Bd (n : ℝ) := ⟨Nat.cast_le.2 aeval0⟩
  have : Reg.Bd ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 modelAux_8⟩
  have : Reg.Bd C₁ := ⟨hMBound_14⟩
  have : Reg.Bd C := ⟨max6⟩
  have all := iffIffSr.1 ((zLeArith num zero succ small h hn C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((Arithmetic.Reg.mulLePow2 n (C₀ := 10) (by omega)).and (Arithmetic.Reg.lamBd2.and (Arithmetic.Reg.lamBd 2 1 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega))))))
  have idealLeOne : (7 : ℝ) ≤ t := (xLeSr (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hJA : (7 : ℝ) ≤ J := idealLeOne.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans finsuppSingle_53)
  have ok : ∀ l : ℝ, t ^ b / 2 ≤ l → l ≤ t ^ b → srA.SrLam ⟨J, l⟩ := fun l hl hl' => by
    have hpowA : t ^ (b - 1) ≤ l :=
      calc t ^ (b - 1) = t ^ (b - 1) * 2 / 2 := by ring
        _ ≤ t ^ (b - 1) * t / 2 := by gcongr; linarith
        _ = t ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, hpowA, ?_, diffExp⟩
    calc l ^ c ≤ (t ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) hpowA) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT finsuppSingle_53 idealLeOne
  have e_t : ∀ s : Sc, sumEv s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have existsCongr : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    combEqAdd2 (p := p) (A.res p) n _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hJA.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' htLeRk => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * 10 + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  obtain ⟨y, hy, suppLeLog, hUnivGtGood, hgood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) (fun p => hL p.1 p.2.1 p.2.2 l) z hz₀ hz' L htLeRk
  refine ⟨y, suppLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * 10 + 21)) := (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Arithmetic.Reg.val5, Arithmetic.Reg.srMem, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDepPos_3 : DependsOn (fun ω => E ω ≠ sm2 _ L ω) (I : Set MAI) := fun ω ω' hω => by
      simp only [sm2, dependsIffInr.2 hI hω, dependsIffInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (smUnivEq hDepPos_3).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Arithmetic.Reg.erA, e_t]; linarith)
/-- 借助整数运算证明条件 MaxLogCond_2。 -/ theorem maxLeTrans_3 : MaxLogCond_2 := by
  intro A d h n J t hn hT hJA diffExp
  have m₁ : n ≤ max18 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ max18 2000 n := le_max_right _ _
  have H := resLogGt num zero succ small d h (C₁ := 2) (b := maxAux_24 n) (c := maxAux_23 n) hn m₁ (by omega)
    (by exact_mod_cast (show 2 ≤ max18 2000 n by omega)) (by exact_mod_cast m₂) le_rfl le_rfl hT hJA diffExp
  have e : 10 * ((n + 4) * 10 + 21) ≤ maxAux_24 n * maxAux_23 n :=
    le_trans (by unfold maxAux_23; omega) (Nat.mul_le_mul_right _ (show 2 ≤ maxAux_24 n by unfold maxAux_24; omega))
  rwa [max_eq_left e] at H
end Arithmetic.E.DnsEstimates
end
end

section -- P.M73812
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeIffPrimes
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
/-- 逐步推得乘方的比较关系。 -/ theorem cRkRange {M n : ℕ} {c₀ J t : ℝ} (hM : c₀ ≤ M) (hT : 10 ^ 6 * ((max18 M n : ℝ) + 1) ^ 3 ≤ t)
    (hK : t ^ maxSubmod M n ≤ J) (diffExp : Real.log J ≤ t) : LogScale n (rootsAux_2 M n) (maxAux_13 M n) c₀ J t ∧ ∀ k ≤ maxSubmod M n, t ^ k ≤ J := by
  have m0 : (0 : ℝ) ≤ max18 M n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ max18 M n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have maxLeMaxRightMap : (M : ℝ) ≤ max18 M n := Nat.cast_le.2 (le_max_right _ _)
  have expE : (max18 M n : ℝ) + 1 ≤ ((max18 M n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((max18 M n : ℝ) + 1) ≤ t := by linarith
  have hTBd5 : (20 : ℝ) ≤ t := by linarith
  have rkEqSm : ∀ k ≤ maxSubmod M n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hC : t ^ maxAux_13 M n ≤ J := rkEqSm _ (by unfold maxSubmod; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have MvPolynomialTotalDegreeCondition : (maxAux_13 M n : ℝ) ≤ t :=
    calc (maxAux_13 M n : ℝ) ≤ maxAux_13 M n * Real.log t := le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ maxAux_13 M n) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := diffExp
  have pos : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨⟨diffExp, hTBd5.trans (by simpa using rkEqSm 1 (by unfold maxSubmod; omega)), by unfold rootsAux_2; omega,
    ⟨MvPolynomialTotalDegreeCondition, by linarith, by nlinarith⟩, hC, rkEqSm _ (by unfold maxSubmod; omega)⟩, rkEqSm⟩
/-- 选取 S 使 PowSqLe S (rootsAux_2 M n) J t。 -/ theorem containsLin {A : AGG} (d : ArakDeg A) {c₀ : ℝ} {M n : ℕ} {J t : ℝ} (hc : d.NumMap c₀) (hM : c₀ ≤ M)
    (hT : 10 ^ 6 * ((max18 M n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ maxSubmod M n ≤ J) (diffExp : Real.log J ≤ t) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) (card : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3) :
    ∃ S : PrimesPmin d n, PowSqLe S (rootsAux_2 M n) J t ∧ LogScale n (rootsAux_2 M n) (maxAux_13 M n) S.c₀ J t ∧ S.sizes = 𝔖 ∧ S.c₀ = c₀ := by
  obtain ⟨hB, rkEqSm⟩ := cRkRange hM hT hK diffExp
  have m1 : n ≤ max18 M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have prodEqMul : 10 ≤ max18 M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have modelA : (2 : ℝ) ≤ (max18 M n : ℝ) := by exact_mod_cast (show 2 ≤ max18 M n by omega)
  have sizeAux : c₀ ≤ (max18 M n : ℝ) := hM.trans (Nat.cast_le.2 (le_max_right _ _))
  have hTBd5 : (20 : ℝ) ≤ t := by linarith [hB.hPowBd14.2.1, Nat.cast_nonneg (α := ℝ) n]
  have lifts := Arithmetic.Reg.resLogGt d hc (b := rootsAux_2 M n) (c := cW n) le_rfl m1 prodEqMul modelA sizeAux le_rfl le_rfl hT
    (rkEqSm _ (by unfold maxSubmod; omega)) diffExp
  have small : 3 * srMem t < 1 - 1 / 2 := by
    have : srMem t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hTBd5) 2
    linarith
  obtain ⟨ζ, ζ', log11, comapSm3⟩ := primesRes (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.hBBd2])
    (by linarith) small (rkEqSm _ (by unfold maxSubmod; omega)) (by linarith [hB.hJBound]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := PairUpper.castNonnegLog (Arithmetic.E.PairUpper.ExpBd.leTransLtOfLtOfLe Arithmetic.E.PairUpper.ExpBd.oneLeLeTrans2)
    (PairUpper.hzErr PairUpper.hzNonneg) (PairUpper.logPowBd Arithmetic.E.PairUpper.partsDep) PairUpper.powLog PairUpper.ZetaCarrier.logTpos
    (n := n) ⟨rootsAux_2 M n, maxAux_13 M n, c₀, J, t, hc, ⟨hB.logBd7, hB.hJBound, hB.hBBd2, hB.hPowBd14, hB.hPowLeJ_4, hB.hPowLeJ_3⟩,
      ζ, ζ', log11, comapSm3⟩ 𝔖 h𝔖 card
  let T : PrimesPmin d n := ⟨S.rootAck, S.rkRkPos2, S.idealNeZero, S.natural17, S.real18, S.hLogBd17, S.lam,
      S.κ, S.κ₁, S.κ', S.hValueNonneg_3, S.srScale, S.matNeZero, S.hResE, S.lam16, S.carrier11, S.isExact, S.carrier10, S.srScale2, S.range3, S.sizes, S.hZNonneg,
      S.hEvenA, S.logScale, S.logAck, S.logScale2, S.real26, S.lift, S.lift_spec, S.dimCond, S.ackCondition, S.η, S.hOneLeDim, S.hValuePos_2⟩
  have hT' : PowSqLe T (rootsAux_2 M n) J t := ⟨num.hPowLeCard, num.hPowBd41, num.natural17, num.real18, num.rootAck, num.lam,
      num.toFunToLex, num.srScale, num.srScale2, num.hEvenA, num.logScale, num.logAck, num.logScale2, num.real26, num.sizes, num.dimCond, num.ackCondition, num.η⟩
  have hTc : T.c₀ = c₀ := e
  exact ⟨T, hT', by rw [hTc]; exact hB, sizes, hTc⟩
end Arithmetic.E.LeIffPrimes
end
end

section -- P.M28597
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo APF.PPM
open Arithmetic.Reg (srA sumEv srMem erA val5 iffIffSr xLeSr)
open Arithmetic.E.DnsEstimates (Coeff2 combEqAdd2)
namespace Ar72
end Ar72
open Ar72 in
/-- 利用单调性证明关于积的断言。 -/ theorem resPrimes (sizes : SrAr9) {A : AGG} (d : ArakDeg A) (h : d.NumMap 2000) (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ExpSr (p := p) (A.res p) n η Λ → Prop}
    (matNeZero : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 → (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : ExpSr (p := p) (A.res p) n η Λ, (𝒥.SmMod2 ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S : DenseD (p := p) (A.res p) n l η,
        DnsEstimates.Coeff2 S ∧ ∀ (j : Fin n) E, LocU E → 𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero2 (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJA : t ^ (max5 n * 530) ≤ J)
    (hDepPos_3 : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Reg.resLog d Q n 10 2 (max5 n) (max5 n * 530) J t := by
  have hb : 1 ≤ max5 n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ max5 n - 1 ∧ max18 2000 n + 4 ≤ max5 n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ max5 n * 530 := by
    unfold max5 max18 ExpBd.max18; omega
  have m₁ : n ≤ max18 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ max18 2000 n := le_max_right _ _
  have m₃ : 10 ≤ max18 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : srA := ⟨max18 2000 n, max5 n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : Reg.Bd (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : Reg.Bd ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : Reg.Bd (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := iffIffSr.1 ((Arithmetic.Reg.mulLePow2 n (C₀ := 10) (by omega)).and (Arithmetic.Reg.lamBd2.and
    (Arithmetic.Reg.lamBd 2 1 (xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)))))
  have idealLeOne : (7 : ℝ) ≤ t := (xLeSr (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hPowLeJ_7 : (7 : ℝ) ≤ J := idealLeOne.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans hJA)
  have diffExp : Real.log J ≤ t := by
    have := depthLeMin (k := 1) (by linarith) hn hDepPos_3
    linarith [tBd3 (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ max5 n / 2 ≤ l → l ≤ t ^ max5 n → srA.SrLam ⟨J, l⟩ := fun l hl hl' => by
    have hpowA : t ^ (max5 n - 1) ≤ l :=
      calc t ^ (max5 n - 1) = t ^ (max5 n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (max5 n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ max5 n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, hpowA, ?_, diffExp⟩
    calc l ^ 530 ≤ (t ^ max5 n) ^ 530 := pow_le_pow_left₀ (le_trans (by positivity) hpowA) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, sumEv s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have existsCongr : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    matNeZero p _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hPowLeJ_7.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' htLeRk => ?_⟩
  have hok := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (max5 n * 530 : ℕ) := by exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := depthLeMin (k := (j : ℕ) + 1) (by linarith) hj hDepPos_3
  have adm : DnsEstimates.NatAbsMin n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, hok⟩
  obtain ⟨y, hy, hl⟩ := sizes (_K := K) (d := d) (C := 2000) (s := ⟨J, l⟩) (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) hDepPos_3 ((j : ℕ) + 1) hj z hz₀ hz' L htLeRk
  have hErrBd := numNonneg (show 1 ≤ t by linarith) hdj
  obtain ⟨suppLeLog, hUnivGtGood, hgood⟩ := hl.mono (ratMono_2 := erA ⟨J, l⟩ 5) (e' := erA ⟨J, l⟩ 5) hErrBd hErrBd
  refine ⟨y, suppLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := exceptionalLeHt (b := max5 n) (show 1 ≤ t by linarith) hdj (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [Arithmetic.Reg.val5, Arithmetic.Reg.srMem, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDependsOnE : DependsOn (fun ω => E ω ≠ sm2 _ L ω) (I : Set MAI) := fun ω ω' hω => by
      simp only [sm2, dependsIffInr.2 hI hω, dependsIffInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (smUnivEq hDependsOnE).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Arithmetic.Reg.erA, e_t]; linarith)
end Arithmetic.E.WidthExpThry
end
end

section -- P.M90697
open Filter
open scoped NNReal
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo APF.PPM RMA
open Arithmetic.Reg (srA sumEv erA)
open Arithmetic.E.DnsEstimates (Coeff2 NatAbsMin ArName EqvMvP)
namespace Ar91
variable [K : srA.{0}] {A : AGG} {d : ArakDeg A} {C : ℝ} {n : ℕ} {s : Sc} [Reg.Bd (n : ℝ)] [Reg.Bd ((10 : ℕ) : ℝ)] [Reg.Bd C]
/-- 选取 y 使 IsRat d y (sumEv s + 1) (s.lam ^ 256)。 -/ theorem isRatGt (num : DnsEstimates.SrSm) (zero : DnsEstimates.SrAr) (succ : DnsEstimates.SrAr3)
    (small : DnsEstimates.SrAr2) (𝒮 : Arithmetic.Reg.FamA A n 10 s) (hA : d.NumMap C) (adm : NatAbsMin n 6 s)
    (hMem_30 : ∀ p, Coeff2 (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : MSS → ℤ) (hV : MatPosBits s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n 10 (ex n j)) :
    ∃ y, IsRat d y (sumEv s + 1) (s.lam ^ 256) ∧ Arithmetic.Reg.RedFun 𝒮 (erA s 6) (erA s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := Arithmetic.Reg.iffIffSr.1 Arithmetic.Reg.lamBd2 s adm.ok
  have e : ((s.lamE : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : DigMod (𝒮 p).W) (L : GoodTower D (Arithmetic.Reg.srMem s) s.lamE), ∀ j, (𝒮 p).T.G j = (L.G j).up n := fun p => by rw [e]; exact hMem_30 p
  choose D L link using low
  let T : ArName 6 𝒮 := ⟨D, L, fun p => (strictEqUniv (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → EqvMvP d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz
end Ar91
end Arithmetic.E.WidthExpThry
end
end

section -- P.M61177
namespace Arithmetic.Variants.AbsCast
open Arithmetic.E.DnsEstimates
/-- 由 nameA2 推出 MaxLogCond_2。 -/ theorem dependsOnHbaseOrder_2 : MaxLogCond_2 := by
  have nameA2 : PrNeZero6 := spanNotErase
  have uXYAux : SmIndep2 := dependsOn7
  have ihxA : SrSm := hbaseOrder
  have rpowNonneg_2 : SrBMemH := orderBd
  have pre5 : PrNeZero8 := preHx hxMod
  have mean5 : PrNeZero9 := boxBox (hunifAckMem nameA2 hcInj hGStep) top10
  have stepsA : SrAr5 := arLeRfl neZeroMonomial ihxA rpowNonneg_2 mean5
  have hRoot6 : SrAr6 := arLeRfl2 ihxA rpowNonneg_2 namesSz stepsA
  have nameA : SrAr4 := arLeRfl3 ihxA rpowNonneg_2 uXYAux (locHat uXYAux)
  have leOfDvd_2 : SrAr := powZeroOneMul ihxA rpowNonneg_2 hRoot6 (insertNamePos nameA2) zModLoc nameA
    zModLoc3 zModLoc2 smZMod54
  have scheme5 : PrNeZero10 := succPre toNNRealToNNRealCoe pre5 (casesZero2 hxMod pre5) hEInd
  have hSmLam : SrAr3 := lamBd25 ihxA rpowNonneg_2 (accAdm ihxA rpowNonneg_2 uXYAux smLam) nameA
    hyZMod hyZMod2 hGStep2 scheme5 zAbel (valSz uXYAux) zModLoc zModLoc2 locLoc2
  have argument2 : SrAr2 := admRound ihxA rpowNonneg_2 tEqSupp
  exact @maxLeTrans_3 ihxA leOfDvd_2 hSmLam argument2
end Arithmetic.Variants.AbsCast
end

section -- P.M98521
namespace Arithmetic.E.WidthExpThry
open Arithmetic.E.DnsEstimates
/-- 由 mean 推出 SrAr9。 -/ theorem uniformResidueEstimates : SrAr9 := by
  have mean : PrNeZero9 := boxBox (hunifAckMem spanNotErase hcInj hGStep) top10
  have steps : SrAr5 := arLeRfl neZeroMonomial hbaseOrder orderBd mean
  have root : SrAr6 := arLeRfl2 hbaseOrder orderBd namesSz steps
  have base : SrAr4 := arLeRfl3 hbaseOrder orderBd dependsOn7 (locHat dependsOn7)
  have zeroStep : SrAr := powZeroOneMul hbaseOrder orderBd root
    (insertNamePos spanNotErase) zModLoc base zModLoc3 zModLoc2 smZMod54
  have pre : PrNeZero8 := preHx hxMod
  have inductionData : PrNeZero10 := succPre toNNRealToNNRealCoe pre (casesZero2 hxMod pre) hEInd
  have succStep : SrAr3 := lamBd25 hbaseOrder orderBd
    (accAdm hbaseOrder orderBd dependsOn7 smLam) base hyZMod hyZMod2 hGStep2
    inductionData zAbel (valSz dependsOn7) zModLoc zModLoc2 locLoc2
  have small : SrAr2 := admRound hbaseOrder orderBd tEqSupp
  exact @leastSymNe (numSucc hbaseOrder zeroStep succStep small)
    (fibreWide (logFm arLeRfl5
      (logRed arLeRfl5 arLeRfl4 haveLeRfl eval9 (htposBd logUnfold distA4) logLtLtLe)
      (smEvalIff logUnfold distA4 algClosZMod3 eval9 (unfoldCons smHj))))
end Arithmetic.E.WidthExpThry
end

section -- P.M74154
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits NumberField Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
section Values
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResGeo.ResGG p} {n : ℕ} (ξ : SubmodZModCarrier W n) (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) (σ : ℝ)
/-- 用矩阵定义 subAux_29。 -/ def subAux_29 (x : G.DepTight dep (ι → WittVectorSubfieldCarrier p)) : W.M.Sub Unit :=
  (ξ Z (Matrix.of (G.rkE dep x.y w)) (G.wt dep x.s x.t)).step (x.β * σ)
/-- 给出 subAux_57 的逐点定义。 -/ def subAux_57 (s : UFRep) {V : Type} (y : V → ι → WittVectorSubfieldCarrier p) (x : sm6 (IhCases ι V)) : W.M.Sub Unit :=
  (x.accCard fun a => G.UFRep.S dep s (G.ptA y a)).eval (subAux_29 ξ Z w σ)
/-- 用维特向量定义 relDep_2。 -/ def relDep_2 (s : UFRep) : ℝ :=
  RLat.rel ((G.UFRep.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ Z w σ))
    ((G.UFRep.psIdl dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ Z w σ))
end Values
/-- 要求存在 s 使 s.A ≤ D k。 -/ def DepCardCond_3 (D : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : UFRep, s.A ≤ D k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ D k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) {V : Type}
      (y : V → ι → WittVectorSubfieldCarrier p), ModuleRealization ζ ξ (σ ^ 2) l → LocU (fun ω α => Z α ω) → IsFrame (Matrix.of w) → D k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ D k * relDep_2 ξ Z w σ s ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
        saMvP2 x + saMvP2 x' ≤ k →
        |RLat.rel (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          relDep_2 ξ Z w σ s * evalSubmodSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ Z w σ s
/-- 要求存在 q 使 q.Prime。 -/ def NormFinrankPrimeCond (F : Type) [Field F] [NumberField F] (T : FinRules) (s : UFRep) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → logNorm M ≤ m * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧ ∀ y e, AdmLogSmallMachineData T Q J q M y e →
    ∃ L : RelativeAr T s m (fun v l => logNorm (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResGeo.ResGG p) (ζ : BotCases W T.n) (ξ : SubmodZModCarrier W T.n) (σ : ℝ)
        (l : ℝ≥0) (τ : 𝓞 F →+* WittVectorSubfieldCarrier p) (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Z : A → MSS → ZMod (p ^ T.n))
        (w : G.mat2 T.dep → A → WittVectorSubfieldCarrier p), p ≠ q ∧ IsUnit (τ M) ∧ ModuleRealization ζ ξ (σ ^ 2) l ∧ LocU (fun ω α => Z α ω) ∧
        IsFrame (Matrix.of w) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y' : T.V → T.ι → WittVectorSubfieldCarrier p, (∀ v l, (q : WittVectorSubfieldCarrier p) ^ e v l * y' v l = τ (y v l)) →
          ∀ x ∈ unifEqRoot T s, |RLat.val (x.eval L.val) - RLat.val ((x.map (G.DepTight.map fun v : Pt T => y' v.1)).eval (subAux_29 ξ Z w σ))| ≤
              saMvP2 x * (1 / (1200 * (m : ℝ) ^ 6))
/-- 要求满足 NormFinrankPrimeCond F T s m (P m) J。 -/ def NumFieldOrderReductionCond_8 (P : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (s : UFRep) (m : ℕ) (J : ℝ), OrderHypotheses T s m → RulesCond T →
    sizeMvPoly (P m) F ≤ J → NormFinrankPrimeCond F T s m (P m) J
/-- 要求满足 NumFieldRulesCondCond (constantM D P)。 -/
def AbcAt3 : Prop := ∀ D P : ℕ → ℕ, DepCardCond_3 D → NumFieldOrderReductionCond_8 P → NumFieldRulesCondCond (constantM D P)
open Classical in
/-- 用存在条件刻画与商有关的性质。 -/ def PrimeNeZeroCond_61 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → ResGeo.hiEnd η l ≤ ResGeo.lo η l') → 7 ≤ p →
    ∃ 𝒥 : ResGeo.ExpSr W n η Λ, (𝒥.SmMod2 ∧ LamCond_5 𝒥) ∧ ∀ l : Λ, ∃ S : ResGeo.DenseD W n l η, E.DnsEstimates.Coeff2 S ∧ ∀ (j : Fin n) E, LocU E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero2 (S.T.G (j + 1) E)
/-- 用存在条件刻画与对数有关的性质。 -/ def MaxLogCond_3 : Prop :=
  ∀ {A : AGG} (d : ArakDeg A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.WidthExpThry.max5 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t → (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : PrimesPmin d n, PowSqLe S (E.WidthExpThry.max5 n) J t ∧ LogScale n (E.WidthExpThry.max5 n) (E.WidthExpThry.max5 n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧ ∃ ξ : ∀ P : Nat.Primes, SubmodZModCarrier (p := P) (A.res P) n, ∀ P ∈ S.W, ModuleRealization (S.ζ' P) (ξ P) S.κ' S.lam
/-- 要求满足 MaxLogCond_3。 -/ def ArithAllDegreesFormCond_78 : Prop := PrimeNeZeroCond_61 → MaxLogCond_3
end Arithmetic.AllDegreesForm
end
end

section -- P.M51641
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
variable {T : FinRules} {p : ℕ} [Fact p.Prime] {W : ResGeo.ResGG p} {A : Type} [Fintype A]
/-- 求出 subAux_57 ξ Z w σ s Y x 的等价表达式。 -/ theorem evalEq_255 (ξ : SubmodZModCarrier W T.n) (Z : A → MSS → ZMod (p ^ T.n))
    (w : G.mat2 T.dep → A → WittVectorSubfieldCarrier p) (σ : ℝ) (s : UFRep) (Y : T.V → T.ι → WittVectorSubfieldCarrier p) (hY : Y T.o = 0)
    (b : Bool) (x : sm6 (IhCases T.ι T.V)) : subAux_57 ξ Z w σ s Y x = ((up T s b x).map (G.DepTight.map fun v : Pt T => Y v.1)).eval (subAux_29 ξ Z w σ) := by
  have hf : (fun v : Pt T => Y v.1) 0 = 0 := hY
  unfold subAux_57 up
  rw [accCardEq_4]
  congr 2
  funext a
  exact (depEq_43 s (fun v : Pt T => Y v.1) hf (fun v => ((v, b) : Pt T)) a).symm
end Arithmetic.AllDegreesForm
end

section -- P.M62180
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
variable {T : FinRules} {s : UFRep} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} {p : ℕ} [Fact p.Prime] {W : ResGeo.ResGG p} {A : Type} [Fintype A]
/-- 逐步推得积的比较关系。 -/ theorem rulesAux_8 (L : RelativeAr T s m dp w ε) (hH : OrderHypotheses T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) (ξ : SubmodZModCarrier W T.n) (Z : A → MSS → ZMod (p ^ T.n))
    (wr : G.mat2 T.dep → A → WittVectorSubfieldCarrier p) (σ : ℝ) (Y : T.V → T.ι → WittVectorSubfieldCarrier p) (hY : Y T.o = 0)
    (evalAux_33 : ∀ x ∈ unifEqRoot T s, |RLat.val (x.eval L.val) - RLat.val ((x.map (G.DepTight.map fun v : Pt T => Y v.1)).eval (subAux_29 ξ Z wr σ))| ≤
        saMvP2 x * ε) : ∀ r ∈ T.rules,
      |RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
          RLat.rel (subAux_57 ξ Z wr σ s Y r.S) (subAux_57 ξ Z wr σ s Y (r.K T.o))| ≤ 2 * (w * ε) ∧ ∀ f ∈ r.pl, |RLat.rel (L.ev T true r.S) (L.ev T false f.P) -
          RLat.rel (subAux_57 ξ Z wr σ s Y r.S) (subAux_57 ξ Z wr σ s Y f.P)| ≤ 2 * (w * ε) ∧
        |RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
          RLat.rel (subAux_57 ξ Z wr σ s Y r.S)
            (subAux_57 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε) := by
  obtain ⟨hsize, -, hOneBound_44⟩ := WinWt.rulesForAllData cardDep relativeInequalityAtDistCond hokRelativeInequalityAt ruleUnfold WinWt.ruleForAllData T s m hH
  have htLeRk : ∀ x ∈ unifEqRoot T s, (saMvP2 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hsize x hx).2.trans hw) hε
  have key : ∀ (b b' : Bool) (u u' : sm6 (IhCases T.ι T.V)), up T s b u ∈ unifEqRoot T s → (up T s b u ⊓ up T s b' u') ∈ unifEqRoot T s →
      |RLat.rel (L.ev T b u) (L.ev T b' u') -
          RLat.rel (subAux_57 ξ Z wr σ s Y u) (subAux_57 ξ Z wr σ s Y u')| ≤ 2 * (w * ε) := by
    intro b b' u u' h₁ h₂
    rw [evalEq_255 ξ Z wr σ s Y hY b u, evalEq_255 ξ Z wr σ s Y hY b' u']
    exact (relAbsSub _ _ _ _ (w * ε) (w * ε) ((evalAux_33 _ h₁).trans (htLeRk _ h₁))
      ((evalAux_33 _ h₂).trans (htLeRk _ h₂))).trans_eq (two_mul _).symm
  intro r hr
  obtain ⟨hS, hK, hplAux⟩ := hOneBound_44 r hr
  exact ⟨key _ _ _ _ hS hK, fun f hf => ⟨key _ _ _ _ hS (hplAux f hf).1, key _ _ _ _ hS (hplAux f hf).2⟩⟩
end Arithmetic.AllDegreesForm
end

section -- P.M03919
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (UFRep)
open APF.PPM.WittGeo (saMvP2)
variable {T : FinRules} {s : UFRep} {m : ℕ} {dp : T.V → T.ι → ℝ} {p : ℕ} [Fact p.Prime] {W : ResGeo.ResGG p} {A : Type} [Fintype A]
/-- 逐步推得商的等式。 -/ theorem relGt_4 (L : RelativeAr T s m dp (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)))
    (hH : OrderHypotheses T s m) (hdpImpl : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ ∧ dp r.z f.ϖ ≤ 1)
    (ξ : SubmodZModCarrier W T.n) (Z : A → MSS → ZMod (p ^ T.n)) (wr : G.mat2 T.dep → A → WittVectorSubfieldCarrier p) (σ : ℝ)
    (Y : T.V → T.ι → WittVectorSubfieldCarrier p) (hY : Y T.o = 0)
    (evalAux_33 : ∀ x ∈ unifEqRoot T s, |RLat.val (x.eval L.val) - RLat.val ((x.map (G.DepTight.map fun v : Pt T => Y v.1)).eval (subAux_29 ξ Z wr σ))| ≤
        saMvP2 x * (1 / (1200 * (m : ℝ) ^ 6))) : E.RulesSumCond T (fun x x' => RLat.rel (subAux_57 ξ Z wr σ s Y x) (subAux_57 ξ Z wr σ s Y x'))
      dp (1 / m) := by
  have hε : (0 : ℝ) ≤ (1 / (1200 * (m : ℝ) ^ 6)) := by positivity
  have hw : 14 * m ^ 3 ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  have hIntegrableOnEqBy := WinWt.hxSubmod WinWt.atomSup
  have hOneEq_19 := eqZeroOrPosAbsurd_2 hIntegrableOnEqBy depAux_43 hokRelativeInequalityAt relativeInequalityAtDistCond cardDep ruleUnfold WinWt.ruleForAllData
  have hPl := unfoldAtom hIntegrableOnEqBy hOneEq_19 relativeInequalityAtDistCond hokRelativeInequalityAt cardDep ruleUnfold WinWt.ruleForAllData WinWt.atomMemMap
  have hR := leRflValuePos hPl WinWt.atomSup relativeInequalityAtDistCond hokRelativeInequalityAt cardDep WinWt.submodEvalEq
    WinWt.univDep ruleUnfold WinWt.ruleForAllData WinWt.atomMemMap
  have hrd := rulesAux_8 L hH hε le_rfl ξ Z wr σ Y hY evalAux_33
  obtain ⟨-, -, hk⟩ := hH.wf.card
  intro r hr
  have hrule := hR T s m dp _ _ L hH hε hw r hr
  obtain ⟨-, -, -, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := WinWt.ruleForAllData T hH.wf T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ * f.g ∧ dp r.z f.ϖ * f.g ≤ T.k := by
    intro f hf
    obtain ⟨hd0Aux, hd1Aux⟩ := hdpImpl r hr f hf
    obtain ⟨hg0, hgk, -⟩ := hplAux f hf
    exact ⟨mul_nonneg hd0Aux hg0, (mul_le_mul hd1Aux hgk hg0 zero_le_one).trans_eq (one_mul _)⟩
  obtain ⟨hC0Aux, hC⟩ :=
    sumCond r.pl (fun f => dp r.z f.ϖ * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hr2Aux⟩ := hrd r hr
  have ht := sumCond_3 r.pl (fun f => dp r.z f.ϖ * f.g)
    (fun f => RLat.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => RLat.rel (subAux_57 ξ Z wr σ s Y r.S) (subAux_57 ξ Z wr σ s Y f.P))
    (fun f => RLat.rel (subAux_57 ξ Z wr σ s Y r.S)
      (subAux_57 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (RLat.rel (subAux_57 ξ Z wr σ s Y r.S) (subAux_57 ξ Z wr σ s Y (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity)
    (fun f hf => (hc f hf).1) hr1 hr2Aux hrule
  exact ht.trans (add_le_add le_rfl (leTransPushNeg T.k m _ r.γ s.N hk hH.k hH.subsetAdjoinInlMem hC0Aux hC hValueNonneg_24 hKBound_4))
end Arithmetic.AllDegreesForm
end

section -- P.M11843
namespace Arithmetic.AllDegreesForm
open APF
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
variable (p) in
/-- 用维特向量定义 wittVectorFrobeniusEquiv_2。 -/
private noncomputable abbrev wittVectorFrobeniusEquiv_2 : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p :=
  (WittVector.frobeniusEquiv p (ResGeo.PFC p)).symm
variable (p) in
/-- 用维特向量定义 wittVectorFrobeniusEquiv。 -/
noncomputable def wittVectorFrobeniusEquiv (n : ℕ) (τ : R →+* WittVectorSubfieldCarrier p) : R →+* WittVectorSubfieldCarrier p :=
  (((WittVector.frobeniusEquiv p (ResGeo.PFC p)).symm : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p) ^ (n - 1)).comp τ
/-- 证明 (wittVectorFrobeniusEquiv p n τ x) 的可逆性。 -/ theorem isUnitAux_37 {n : ℕ} {τ : R →+* WittVectorSubfieldCarrier p} {x : R} (h : IsUnit (τ x)) :
    IsUnit (wittVectorFrobeniusEquiv p n τ x) := h.map (wittVectorFrobeniusEquiv_2 p ^ (n - 1))
/-- 改写后证明维特向量的等式。 -/ private theorem wittVectorEqZ (k : ℕ) (z : WittVectorSubfieldCarrier p) :
    WittVector.frobenius^[k] ((wittVectorFrobeniusEquiv_2 p ^ k) z) = z := by
  rw [RingHom.coe_pow]
  exact Function.LeftInverse.iterate
    (WittVector.frobeniusEquiv p (ResGeo.PFC p)).apply_symm_apply k z
/-- 借助整数运算证明左端表达式等于 τ x。 -/ theorem wittVectorEq_57 {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (τ : R →+* WittVectorSubfieldCarrier p) (q e : ℕ) (x : R) (y : WittVectorSubfieldCarrier p)
    (h : (q : WittVectorSubfieldCarrier p) ^ e * y = WittVector.frobenius^[n - d] (wittVectorFrobeniusEquiv p n τ x)) :
    (q : WittVectorSubfieldCarrier p) ^ e * WittVector.frobenius^[d - 1] y = τ x := by
  have h' := congrArg WittVector.frobenius^[d - 1] h
  rw [← Function.iterate_add_apply, show d - 1 + (n - d) = n - 1 by omega, wittVectorFrobeniusEquiv, RingHom.comp_apply, wittVectorEqZ] at h'
  rw [← h', ← RingHom.coe_pow, map_mul, map_pow, map_natCast]
end Arithmetic.AllDegreesForm
end

section -- P.M39754
namespace Arithmetic.AllDegreesForm
open NumberField
/-- 证明 logNorm x 非负。 -/ theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)
/-- 用线性估计证明 logNorm (y r.z f.ϖ) / J ∈ Set.Icc 0 1。 -/ theorem iccMembership_7 {F : Type} [Field F] [NumberField F] {T : FinRules} {Q : ℕ} {J : ℝ}
    {q : ℕ} {M : 𝓞 F} {y : T.V → T.ι → 𝓞 F} {e : T.V → T.ι → ℕ} (hτ : ∀ l, T.τ l ≤ 1)
    (hJA : 0 < J) (hV : AdmLogSmallMachineData T Q J q M y e) : ∀ r ∈ T.rules, ∀ f ∈ r.pl, logNorm (y r.z f.ϖ) / J ∈ Set.Icc 0 1 := by
  intro r hr f hf
  have hLeadingCoeffEq := (hV.mvPIffVal r hr f hf).2
  have hCardEq_10 : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hτ f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hle : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ J := mul_le_of_le_one_left hJA.le (by linarith)
  have h0 := logNonneg_3 (y r.z f.ϖ)
  exact ⟨div_nonneg h0 hJA.le, (div_le_one hJA).2 (by linarith)⟩
end Arithmetic.AllDegreesForm
end

section -- P.M26648
namespace Arithmetic.AllDegreesForm
open APF Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 逐点验证条件 AbcAt3。 -/ theorem cardLeSelfPow : AbcAt3 := by
  intro D P hD hP F _ _ T J hOverEqAr hOverBd hτ hJA
  have hk : 1 ≤ T.k := hOverEqAr.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := by
    have := Nat.le_self_pow (n := 4) (by norm_num) T.k
    omega
  set k' := 20 * T.k ^ 4
  set m := 2 * T.k * D k'
  obtain ⟨s, hsA, hPolyEq_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := hD T.dep T.n k' hOverEqAr.ne hOverEqAr.dep
    (by have := hOverEqAr.card.1; omega) (by have := hOverEqAr.card.2.1; omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ := eqZeroOrPosLeSelfPow T.k (D k') m s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  have hH : OrderHypotheses T s m := ⟨hOverEqAr, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolyEq_3, hsN, hmN⟩
  intro M hM hMJ
  have hJ0Aux : 0 ≤ J := nonneg_of_mul_nonneg_right ((logNonneg_3 M).trans hMJ) (by exact_mod_cast hk)
  have monicAux_38 : logNorm M ≤ (m : ℝ) * J := hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Aux)
  obtain ⟨q, hq, hq2Aux, hy⟩ := hP F T s m J hH hOverBd hJA M hM monicAux_38
  have hIdealEqBy : 0 < J := primeCond q J hq hJ0Aux hq2Aux
  refine ⟨q, hq, hq2Aux, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, _, W, ζ, ξ, σ, l, τ, A, _, _, Z, w, hpq, inrInl_55, symplecticGroupAux_19, hU, hLinearIndependentGt, hMinpolyEq_5, hCardEqLeAddRight,
    hR⟩ := hy y e hV
  obtain ⟨hkN, hPowBd4, hkp, hHatom⟩ := eqZeroOrPos_2 T.k (D k') m p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyEq_5 hCardEqLeAddRight
  refine ⟨p, hp, wittVectorFrobeniusEquiv p T.n τ, s.N * σ, hpq, isUnitAux_37 inrInl_55, hkp, hkN, hPowBd4, fun y' hy' => ?_⟩
  have hYDvdQ : ∀ v l', (q : WittVectorSubfieldCarrier p) ^ e v l' * WittVector.frobenius^[T.dep l' - 1] (y' v l') = τ (y v l') := fun v l' =>
    wittVectorEq_57 (hOverEqAr.dep l').1 (hOverEqAr.dep l').2 τ q (e v l') (y v l')
      (y' v l') (hy' v l')
  have hY0Aux : (fun v l' => WittVector.frobenius^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hYDvdQ T.o l'
    rw [hV.zero, hV.small T.o hOverEqAr.zero] at h
    simpa using h
  have primeCond_24 := iccMembership_7 hτ hIdealEqBy hV
  have hRelGtEq := relGt_4 L hH primeCond_24 ξ Z w σ _ hY0Aux (hR _ hYDvdQ)
  obtain ⟨hAlgNeZero, hDepHalfPos⟩ := hs p W ζ ξ σ l Z w y' symplecticGroupAux_19 hU hLinearIndependentGt hHatom hCardEqLeAddRight
  have hRelDepEq : 0 < relDep_2 ξ Z w σ s := pos_of_mul_pos_right (zero_lt_one.trans_le hAlgNeZero) (Nat.cast_nonneg _)
  have hatom : ∀ a : IhCases T.ι T.V, saMvP2 (sm6.atom a) = 1 := fun _ => rfl
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := WinWt.ruleForAllData T hOverEqAr k' (by omega) r hr
  have hPowEqBy_10 : saMvP2 r.S = 1 := rfl
  have hc : ∀ f ∈ r.pl, 0 ≤ logNorm (y r.z f.ϖ) / J * f.g ∧ logNorm (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    obtain ⟨hd0Aux, hd1Aux⟩ := primeCond_24 r hr f hf
    obtain ⟨hg0, hgk, -⟩ := hplAux f hf
    have hk3 : (T.k : ℝ) ≤ 3 * T.k := by linarith [(Nat.cast_nonneg T.k : (0 : ℝ) ≤ T.k)]
    exact ⟨mul_nonneg hd0Aux hg0, ((mul_le_mul hd1Aux hgk hg0 zero_le_one).trans_eq (one_mul _)).trans hk3⟩
  obtain ⟨hC0Aux, hC⟩ := sumCond r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g) T.k (3 * T.k)
    hlen (by positivity) hc
  have hErrBd := eqZeroOrPos T.k (D k') m _ r.γ _ hk rfl hAlgNeZero hC0Aux hC hValueNonneg_24 hKBound_4
  have ht := WinWt.sumCond_2 r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g)
    (fun f => RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ f.P))
    (fun f => RLat.rel (subAux_57 ξ Z w σ s _ r.S)
      (subAux_57 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => evalSubmodSubfield p T.dep (s.N * σ) y' r.S f.P)
    (fun f => evalSubmodSubfield p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ (r.K T.o)))
    (evalSubmodSubfield p T.dep (s.N * σ) y' r.S (r.K T.o)) (relDep_2 ξ Z w σ s)
    (1 / (k' : ℝ)) (1 / (m : ℝ)) hRelDepEq (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => by
      obtain ⟨-, -, hMatrixEq_10, hLeRflEq_9, hHatom_2⟩ := hplAux f hf
      exact ⟨hDepHalfPos _ _ hS hMatrixEq_10 (by rw [hPowEqBy_10]; omega), hDepHalfPos _ _ hS hHatom_2 (by rw [hPowEqBy_10, hatom]; omega)⟩)
    (hRelGtEq r hr)
  exact ht.trans (add_le_add le_rfl hErrBd)
end Arithmetic.AllDegreesForm
end

section -- P.M57611
open scoped NNReal
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits Arithmetic.E
open Arithmetic.E.LeIffPrimes (srMem lePrimes)
/-- 用线性估计证明 (20 : ℝ) ≤ W.t。 -/ private theorem castNonnegLe {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) :
    (20 : ℝ) ≤ W.t := by
  linarith [W.containsSpecialLinearLog.hPowBd14.2.1, Nat.cast_nonneg (α := ℝ) n]
/-- 逐步推得 W.t ^ i ≤ W.J。 -/ private theorem powBoundAux_865 {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) {i : ℕ}
    (hi : i ≤ 500) : W.t ^ i ≤ W.J := by
  have hb := W.containsSpecialLinearLog.hBBd2
  exact (pow_le_pow_right₀ (by linarith [castNonnegLe W]) (by omega)).trans W.containsSpecialLinearLog.hPowLeJ_3
/-- 以 (BddDeg.idealNeZero J : ℝ) / 50 + J ^ 5 为上界。 -/ private theorem biUnionLePow {n : ℕ} {t J : ℝ} (ht : 0 < t) (hJA : 0 < J)
    (htJ : t ^ 3 ≤ J) {𝔖 : Finset ℝ} (hc : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3)
    (B : ℝ → Fin n → Finset Nat.Primes)
    (hB : ∀ z ∈ 𝔖, ∀ j, ((B z j).card : ℝ) ≤ 2 * t⁻¹ ^ 3 * BddDeg.idealNeZero J + 2 * J ^ 4) : ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤
      (BddDeg.idealNeZero J : ℝ) / 50 + J ^ 5 := by
  set bound : ℝ := 2 * t⁻¹ ^ 3 * BddDeg.idealNeZero J + 2 * J ^ 4 with hbound
  have hsum : (𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card ≤ ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
  have hZModEq_12 : ((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ) : ℝ) ≤ 𝔖.card * n * bound := by
    push_cast
    calc ∑ z ∈ 𝔖, ∑ j : Fin n, ((B z j).card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, bound := Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => hB z hz j
      _ = 𝔖.card * n * bound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hAlgOfSizeEq : t ^ 3 * t⁻¹ ^ 3 = 1 := by field_simp
  have hinv : (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ 1 / 100 := by
    calc (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ (t ^ 3 / 100) * t⁻¹ ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (t ^ 3 * t⁻¹ ^ 3) / 100 := by ring
      _ = 1 / 100 := by rw [hAlgOfSizeEq]
  have hprimes := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) (BddDeg.idealNeZero J))
  have extAux_18 : (n : ℝ) * 𝔖.card * (2 * J ^ 4) ≤ J / 100 * (2 * J ^ 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have isCM4 : 0 ≤ J ^ 5 := by positivity
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤ 𝔖.card * n * bound := le_trans (by exact_mod_cast hsum) hZModEq_12
    _ = 2 * ((n : ℝ) * 𝔖.card * t⁻¹ ^ 3 * BddDeg.idealNeZero J) + (n : ℝ) * 𝔖.card * (2 * J ^ 4) := by
        rw [hbound]; ring
    _ ≤ (BddDeg.idealNeZero J : ℝ) / 50 + J ^ 5 := by linarith
/-- 逐步推得 0 ≤ W.srCard2 等条件。 -/ private theorem powNonneg_12 {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) :
    0 ≤ W.srCard2 ∧ W.srCard2 ≤ ((lePrimes W.b W.t : ℕ) : ℝ) ^ 2 * W.J / W.t ^ 17 := by
  have hB := W.containsSpecialLinearLog
  have hb := hB.hBBd2
  have hLog12 := castNonnegLe W
  have ht0Aux : 0 ≤ W.t := by linarith
  have ht1Aux : 1 ≤ W.t := by linarith
  have hc₀ : 0 ≤ W.c₀ := W.hA.nonneg
  have hALeL : W.srCard2 = 2 * W.t ^ 2 * (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
    unfold LeIffPrimes.PairUpper.srCard2
    ring
  rw [hALeL]
  refine ⟨by positivity, ?_⟩
  have hPowEqBy_210 : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
    calc 4 * W.t ^ 19 ≤ W.t * W.t ^ 19 := by nlinarith [pow_nonneg ht0Aux 19]
      _ = W.t ^ 20 := by ring
      _ ≤ W.t ^ W.b := pow_le_pow_right₀ ht1Aux (by omega)
  have hPowEqBy_185 : 8 * W.t ^ 31 ≤ W.J := by
    calc 8 * W.t ^ 31 ≤ W.t * W.t ^ 31 := by nlinarith [pow_nonneg ht0Aux 31]
      _ = W.t ^ 32 := by ring
      _ ≤ W.J := powBoundAux_865 W (by norm_num)
  exact LeIffPrimes.PairUpper.powBd206 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ ht1Aux hPowEqBy_210
    (pow_nonneg ht0Aux _) hB.hPowLeJ_4 hPowEqBy_185 hc₀ hB.hPowBd14.2.2 LeIffPrimes.logBd17
/-- 选取 S 使 PowSqLe S W.b W.J W.t。 -/ theorem sizesEqSubringMembership (sizes7 : ExpBd) (isInt182 : LeIffPrimes.PrimesMonomial6) (sizes6 : LeIffPrimes.Primes3)
    (hZImpl : LeIffPrimes.SrMemSm) (hK : LeIffPrimes.SrMem)
    {A : AGG} {d : ArakDeg A} {n : ℕ} (W : LeIffPrimes.PairUpper d n) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) (hc : 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3) :
    ∃ S : PrimesPmin d n, PowSqLe S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ' ∧
      S.W ⊆ primes5 W.J ∧ S.κ' = PPM.zetaA (srMem W.t) W.Λ ∧ S.lam = (lePrimes W.b W.t : ℝ≥0) := by
  have hB := W.containsSpecialLinearLog
  have hb := hB.hBBd2
  have hLog12 := castNonnegLe W
  have ht0Aux : 0 ≤ W.t := by linarith
  have htposA : 0 < W.t := by linarith
  have hIdealEqBy : 0 < W.J := by linarith [hB.hJBound]
  have hJ1 : 1 ≤ W.J := by linarith [hB.hJBound]
  have hPowEqBy_246 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) hLog12 4
    have := powBoundAux_865 W (i := 4) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have hPowEqPowBound_30 : W.t ^ 2 ≤ 2 * W.J := by linarith [powBoundAux_865 W (i := 2) (by norm_num)]
  have hPowEqPowBound_22 : W.t ^ 3 ≤ W.J := powBoundAux_865 W (by norm_num)
  have hlift : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes), W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J → A.IsFinGenerated y ∧ BinFm.IntStep y W.srMem7 ∧
        d.D y ≤ (1 + W.srMem2) * ((j : ℕ) + 1) * LeIffPrimes.zilberHeights W.t W.Λ * z + W.srCard2 ∧
        (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * BddDeg.idealNeZero W.J + 2 * W.J ^ 4 ∧ ∀ P ∈ primes5 W.J, P ∉ B → ∃ E,
          ZMod2 ((P : ℕ) ^ n) (fun _ : Unit => ResGeo.sm60 z 0) E (W.J⁻¹ ^ 4) ∧ dist (A.reduceFil P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.srCard := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := isInt182 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := isInt182 W j (W.t ^ 2) le_rfl hPowEqPowBound_30
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B hyBAux using hlift
  set suppLeLog : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j
  have hUnivGtGood : (suppLeLog.card : ℝ) ≤ (BddDeg.idealNeZero W.J : ℝ) / 50 + W.J ^ 5 := biUnionLePow htposA hIdealEqBy hPowEqPowBound_22 hc B fun z hz j => by
      obtain ⟨-, -, -, hcard, -⟩ := hyBAux z j (h𝔖 z hz)
      exact hcard
  obtain ⟨hcard, hIcoInclusion⟩ := sizes7 W.J hPowEqBy_246 suppLeLog hUnivGtGood
  have hsub : primes5 W.J \ suppLeLog ⊆ primes5 W.J := Finset.sdiff_subset
  have hKW := hK W
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := primes5 W.J \ suppLeLog
    pmin := ⌈W.J ^ 10⌉₊
    real18 := 11 * W.t
    hP := fun P hP => by
      obtain ⟨-, -, hceil, diffExp⟩ := hIcoInclusion P (hsub hP)
      exact ⟨hceil, diffExp.trans (by linarith [hB.logBd7])⟩
    lam := (lePrimes W.b W.t : ℝ≥0)
    κ := LeIffPrimes.zilberHeights W.t W.Λ
    κ₁ := LeIffPrimes.srMem3 W.t W.Λ
    κ' := PPM.zetaA (srMem W.t) W.Λ
    hValueNonneg_3 := le_trans (by positivity) hKW.1
    eXA := W.srCard3
    ζ := W.ζ
    ζ' := W.ζ'
    lam3 := fun P hP => (hZImpl W P (hsub hP)).1
    unit := fun P hP => by
      obtain ⟨-, -, -, hunit⟩ := hZImpl W P (hsub hP)
      exact hunit
    exact := fun P hP => (hZImpl W P (hsub hP)).2.1
    opTgt := fun P hP => by
      obtain ⟨-, -, valuationAlgebraMap_5, -⟩ := hZImpl W P (hsub hP)
      exact valuationAlgebraMap_5
    srScale2 := W.srCard4
    cbA := fun P hP => (sizes6 W).1 P (hsub hP)
    sizes := 𝔖
    hZNonneg := fun z hz => le_trans (pow_nonneg ht0Aux 2) (h𝔖 z hz).1
    hEvenA := W.srMem7
    hL := W.srMem2
    logAck := W.srCard2
    eL := W.srCard
    real26 := W.J⁻¹ ^ 4
    lift := y
    lift_spec := by
      intro z hz j
      obtain ⟨hfin, hlab, hdegAux, -, valuationAlgebraMap_5⟩ := hyBAux z j (h𝔖 z hz)
      refine ⟨hfin, hlab, hdegAux, fun P hP => valuationAlgebraMap_5 P (hsub hP) fun logHt8 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, logHt8⟩⟩
    ratFuncSubmodule := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    TrdegOverCondition := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    hValuePos_2 := pow_pos (inv_pos.2 hIdealEqBy) 2 }, ?_, rfl, rfl, rfl, rfl, hsub, rfl, rfl⟩
  refine
    { card := hcard
      subA := fun P hP => by
        obtain ⟨hlo, hhi, -, -⟩ := hIcoInclusion P (hsub hP)
        exact ⟨hlo, hhi⟩
      pmin := Nat.le_ceil _
      real18 := rfl
      c₀ := hB.hPowBd14.2.2
      lam := NNReal.coe_natCast _
      zilberHeights := ?_
      eXA := ?_
      srScale2 := ?_
      hEvenA := Nat.floor_le (pow_nonneg ht0Aux _)
      hL := rfl
      logAck := ?_
      eL := ?_
      real26 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      ratFuncSubmodule := rfl
      TrdegOverCondition := rfl
      η := rfl }
  all_goals simp only [NNReal.coe_natCast]
  · exact hKW
  · unfold LeIffPrimes.PairUpper.srCard3 srMem
    refine ⟨by positivity, le_of_eq ?_⟩
    ring
  · exact (sizes6 W).2
  · exact powNonneg_12 W
  · unfold LeIffPrimes.PairUpper.srCard
    have hBernoulliEqBernoulli'EqZeroOfOdd : 5 ≤ W.b := by omega
    refine LeIffPrimes.PairUpper.powBd237 W.t _ (W.b - 5) hLog12 (by omega) ?_
    rw [← pow_add, Nat.sub_add_cancel hBernoulliEqBernoulli'EqZeroOfOdd]
    exact LeIffPrimes.logBd17
end Arithmetic.AllDegreesForm
end

section -- P.M34218
open scoped NNReal
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits APF.PPM APF.PPM.SideWindows
open Arithmetic.E.LeIffPrimes (srMem lePrimes PrimesResErr)
open APF.Ultralimits.BddDeg (cardLI)
/-- 选取 ζ' 使 PrNeZeroSide η Λ lam ζ' (limNe 𝒥)。 -/ theorem existsLam_3 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : ResGeo.ExpSr W n η Λ} (h : LamCond_5 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, ResGeo.window η l ⊆ PPM.windowRange p)
    (card : Λ.card * ResGeo.winMass η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, ResGeo.hiEnd η l ≤ lam) : ∃ (ζ' : BotCases W n) (ξ : SubmodZModCarrier W n),
      PrNeZeroSide η Λ lam ζ' (limNe 𝒥) ∧ ModuleRealization ζ' ξ (zetaA η Λ) lam := by
  obtain ⟨ζ', ξ, lam3, cont, opTgt⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨lam3, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((opTgt E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
/-- 证明 ModuleRealization ζ' finIdx κ lam。 -/ private theorem ModuleRealization.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : BotCases W n} {ξ finIdx : SubmodZModCarrier W n} (h : ModuleRealization ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @finIdx = @ξ) : ModuleRealization ζ' finIdx κ lam := by
  subst hζ hξ
  exact h
/-- 构造满足素数条件的 ζ、ζ'。 -/ theorem primesRes_2 {A : AGG} {d : ArakDeg A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * srMem t < 1 - θ)
    (range : t ^ b ≤ J) (hJA : 2 ≤ J)
    (matNeZero : Arithmetic.Reg.resLog d (fun p _ _ _ 𝒥 => LamCond_5 (p := p) 𝒥) n 10 2 b C J t) : ∃ (ζ ζ' : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, SubmodZModCarrier (p := P) (A.res P) n), PrimesResErr d b C J t (cardLI θ (srMem t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → PrNeZeroSide (srMem t) (cardLI θ (srMem t) (t ^ b)) (lePrimes b t) (ζ' P) (ζ P) ∧
        ModuleRealization (ζ' P) (ξ P) (zetaA (srMem t) (cardLI θ (srMem t) (t ^ b))) (lePrimes b t) := by
  set Λ := cardLI θ (srMem t) (t ^ b)
  obtain ⟨hη, existsCongr⟩ := Arithmetic.E.LeIffPrimes.valNonneg19 ht
  have hL : 0 < t ^ b := by positivity
  have hmem := BddDeg.memPosMem h0 h1 hη existsCongr hL
  have hpos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (hmem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := matNeZero Λ
    (fun l hl => ⟨(hmem l hl).1, le_trans (le_mul_of_one_le_right (hpos l hl).le (by linarith)) (hmem l hl).2⟩)
    (BddDeg.hlImMem h0 hη existsCongr hL)
  have hlowAux : 27 ≤ t ^ b := le_trans (by norm_num)
      ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have hAddBd17 : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let StepH (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ hComapSubmodEq_2 hcont using fun (P : Nat.Primes) (h : StepH P) =>
    existsLam_3 (hKN P h.1 h.2).2 hη.le (nonempIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
      (lowSubset h0 h1 hη existsCongr hlowAux (hAddBd17.trans h.1)) (cardBd21 h0 h1 hη existsCongr)
      (lam := lePrimes b t) fun l hl => (hmem l hl).2.trans Arithmetic.E.LeIffPrimes.logBd17
  refine ⟨fun P => if h : StepH P then limNe (𝒥 P h.1 h.2) else fun _ _ => 0, fun P => if h : StepH P then ζ' P h else fun _ _ => 0,
    fun P => if h : StepH P then ξ P h else fun _ _ _ => 0, ⟨ht, fun l hl => ⟨hpos l hl, (hmem l hl).2⟩, (BddDeg.cardBd16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ⟨?_, ?_⟩⟩
  · rw [srMem, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (hComapSubmodEq_2 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  · refine (hcont P ⟨h, h'⟩).congr ?_ ?_
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · funext A σ _ _
      exact dite_eq_left ⟨h, h'⟩
end Arithmetic.AllDegreesForm
end

section -- P.M78562
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p : ℕ} [Fact p.Prime]
/-- 用弗罗贝尼乌斯作用定义 subfieldAux_7。 -/ def subfieldAux_7 (D : ℕ) (t : PFC p) : PFC p := (iterateFrobeniusEquiv (PFC p) p D).symm t
/-- 用弗罗贝尼乌斯作用定义 adjoinRoot。 -/ def adjoinRoot (D : ℕ) (t : (PFC p)ˣ) : (PFC p)ˣ := Units.map (iterateFrobeniusEquiv (PFC p) p D).symm.toMonoidHom t
/-- 要求存在 c 使 SuccH (x D) y (c / (p : ℝ) ^ D)。 -/ def AtTopCond_2 (p : ℕ) {L : Type} [CRL L] (x : ℕ → L2F L) (y : L2F L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (x D) y (c / (p : ℝ) ^ D)
/-- 以 ℕ →₀ WittVectorSubfieldCarrier p 定义此量。 -/ abbrev IsUnitRealZMODCondCarrier (p : ℕ) [Fact p.Prime] : Type := ℕ →₀ WittVectorSubfieldCarrier p
/-- 要求存在 l 使 IsUnit (v l)。 -/ def IsUnitRealZMODCondCarrier.IsUnitRealZMODCondCond (v : IsUnitRealZMODCondCarrier p) : Prop := ∃ l, IsUnit (v l)
/-- 规定维特向量所需满足的全称条件。 -/
def IsUnitRealZMODCondCarrier.RealZMODCond (n : ℕ) (v v' : IsUnitRealZMODCondCarrier p) : Prop := ∀ l, (p : WittVectorSubfieldCarrier p) ^ n ∣ v l - v' l
/-- 给出 mvPolyAux_30 的逐点定义。 -/
def mvPolyAux_30 {m : ℕ} (a : VecPow p m) : IsUnitRealZMODCondCarrier p := a.mapRange (fun x => (x.val : WittVectorSubfieldCarrier p)) (by simp)
/-- 给出 sumMvPoly 的逐点定义。 -/
def sumMvPoly {m : ℕ} (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) : IsUnitRealZMODCondCarrier p := v.sum fun l x => x • mvPolyAux_30 (g.1 (bVec l))
/-- 给出 wittVectorTeichmuller 的逐点定义。 -/ def wittVectorTeichmuller {m : ℕ} (u : List (VecPow p m × PFC p)) : IsUnitRealZMODCondCarrier p :=
  (u.map fun l => WittVector.teichmuller p l.2 • mvPolyAux_30 l.1).sum
/-- 给出 submodSubfieldSubfield 的逐点定义。 -/
def submodSubfieldSubfield {m : ℕ} (D : ℕ) (u : List (VecPow p m × PFC p)) : List (VecPow p m × PFC p) := u.map fun l => (l.1, subfieldAux_7 D l.2)
section Abstract
variable {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
/-- 要求存在满足子域条件的 c。 -/ def SubmodSubfieldSubfieldCond_2 : Prop := ∀ u u' : List (VecPow p m × PFC p), (∀ l ∈ u, l.1 0 = 0) → (∀ l ∈ u', l.1 0 = 0) →
  (wittVectorTeichmuller u).RealZMODCond (m + 1) (wittVectorTeichmuller u') →
  ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (X.rkEqSm D (submodSubfieldSubfield D u)) (X.rkEqSm D (submodSubfieldSubfield D u')) (c / (p : ℝ) ^ D)
/-- 要求存在满足子域条件的 c。 -/ def SubmodSubfieldSubfieldCond_3 : Prop := ∀ u : List (VecPow p m × PFC p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
  SuccH (X.rkEqSm D (submodSubfieldSubfield D u)) (X.rkEqSm D' (submodSubfieldSubfield D' u)) (c / (p : ℝ) ^ D)
/-- 将 pt、word 等组织成一组数据。 -/ structure WordSubmodSubfieldSubfieldRule where
  pt : IsUnitRealZMODCondCarrier p → Ω.F
  word : ∀ (u : List (VecPow p m × PFC p)) w, (∀ l ∈ u, l.1 0 = 0) → (wittVectorTeichmuller u).RealZMODCond (m + 1) w →
    AtTopCond_2 p (fun D => X.rkEqSm D (submodSubfieldSubfield D u)) (pt w)
  move : ∀ (g : stabPow p m) (w : IsUnitRealZMODCondCarrier p), w 0 = 0 → g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    X.a g • pt w = pt (sumMvPoly g w)
  smLeSum : ∀ a (t : (PFC p)ˣ) (w : IsUnitRealZMODCondCarrier p), a ≠ 0 → w 0 = 0 → AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • pt w)
      (pt (w.update a (WittVector.teichmuller p (t : PFC p) * w a)))
/-- 将 line、congr 等组织成一组数据。 -/ structure LineRealZMODCondIntRuleData extends WordSubmodSubfieldSubfieldRule X where
  line : IsUnitRealZMODCondCarrier p → ℕ → Ω.F
  congr : ∀ (v v' : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v' 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 → v.RealZMODCond (m + 1) v' → line v j = line v' j
  int : ∀ (a : VecPow p m) j, a 0 = 0 → SgRk a → j ≤ m + 1 → line (mvPolyAux_30 a) j = X.ζ (isHomMap a j)
  hSubmodSubfieldEq : ∀ (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 → g.1 (bVec 0) = bVec 0 →
    valStrictBd g (hyp 1 0) = hyp 1 0 → X.a g • line v j = line (sumMvPoly g v) j
  hJLeAdd : ∀ a (t : (PFC p)ˣ) (v : IsUnitRealZMODCondCarrier p) j, a ≠ 0 → v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
    AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • line v j)
      (line (v.update a (WittVector.teichmuller p (t : PFC p) * v a)) j)
  swap : ∀ (g : stabPow p m) (i : ℕ) (v : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v i = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
    (∀ l, g.1 (bVec l) = bVec (Equiv.swap 0 i l)) → X.a g • line v j = line v j
  overLine : ∀ (v : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 → X.Over {N | RkH 1 0 N} (line v j)
  cNePow : ∀ (v : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
    (APF.RMA.box (APF.RMA.box (line v j) (X.ζ (isHomMap (bVec 0) (m + 1 - j)))) (X.ζ (eval2 (bVec 0)))) = (APF.RMA.box (pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v)) (X.ζ (eval2 (bVec 0))))
end Abstract
/-- 要求满足 Q X。 -/ def PrimeSubfieldCond_6 (Q : ∀ {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ}, SFModules m Ω κ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ), p ≠ 2 → Q X
/-- 用存在条件刻画与距离有关的性质。 -/ def PrimeSubfieldCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : FMS.{0} (PFC p)) (x : ℕ → M.F),
  ((∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, SuccH (x D) (x D') (c / (p : ℝ) ^ D)) → ∃ y, AtTopCond_2 p x y) ∧
  (∀ y y', AtTopCond_2 p x y → AtTopCond_2 p x y' → y = y') ∧ ∀ (y y' : M.F) (c : ℝ), M.mass = 1 → 0 ≤ c → SuccH y y' c → dist y y' ≤ c
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeMatrixCond_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type) [Fintype A] [DecidableEq A]
  (Q : Matrix A A (WittVectorSubfieldCarrier p) → Prop), (∀ a b (c : ℤ), a ≠ b → Q (Matrix.transvection a b (c : WittVectorSubfieldCarrier p))) →
  (∀ a (t : (PFC p)ˣ), Q (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : PFC p))))) → Q 1 →
  (∀ g h, Q g → Q h → Q (g * h)) → (∀ g h, (∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) → Q g → Q h) →
  (∀ a b (x : WittVectorSubfieldCarrier p), a ≠ b → Q (Matrix.transvection a b x)) ∧ ∀ g, g.det = 1 → Q g
/-- 要求存在满足行列式条件的 i。 -/ def PrimeMatrixCond_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A σ : Type) [Fintype A] [DecidableEq A] [Fintype σ]
  (w : Matrix σ A (WittVectorSubfieldCarrier p)), IsFrame w → ∃ (i : σ ↪ A) (g : Matrix (Option A) (Option A) (WittVectorSubfieldCarrier p)), g.det = 1 ∧
    ∀ α, g (some (i α)) none = 0 ∧ ∀ l, g (some (i α)) (some l) = w α l
/-- 要求 (WordSubmodSubfieldSubfieldRule X) 的非空性。 -/
def ArithAllDegreesFormCond_15 : Prop := PrimeSubfieldCond_2 → PrimeSubfieldCond_6 fun X => SubmodSubfieldSubfieldCond_2 X → SubmodSubfieldSubfieldCond_3 X → Nonempty (WordSubmodSubfieldSubfieldRule X)
/-- 要求 (LineRealZMODCondIntRuleData X) 的非空性。 -/ def ArithAllDegreesFormCond_17 : Prop := PrimeSubfieldCond_2 → PrimeMatrixCond_8 → PrimeMatrixCond_7 →
  PrimeSubfieldCond_6 fun X => Nonempty (WordSubmodSubfieldSubfieldRule X) → Nonempty (LineRealZMODCondIntRuleData X)
section Rule
variable [NeZero p] {W : ResGG p} {n : ℕ}
/-- 根据条件分段定义 matrixAux_90。 -/
def matrixAux_90 {A σ : Type} [DecidableEq A] (l : A) (t : (PFC p)ˣ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) : Matrix σ A (WittVectorSubfieldCarrier p) :=
  Matrix.of fun α k => if k = l then WittVector.teichmuller p (t : PFC p) * w α k else w α k
/-- 要求 (∀ a, N.DifferentiableIcc (ζ Z a)) 等条件。 -/
def MatrixSubfieldCond (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
    (l : A) (N : MatMod W.M) : Prop :=
  (∀ a, N.DifferentiableIcc (ζ Z a)) ∧ ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (t : (PFC p)ˣ), IsFrame w →
    AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D t)) • ξ Z w a) (ξ Z (matrixAux_90 l t w) a)
/-- 将 base、pull 等组织成一组数据。 -/ structure BaseSubmodZModRuleData (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a, LocU (fun ω α => E α ω) → ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → MSS → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a, LocU (fun ω α => Z α ω) →
    LocU (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IsFrame w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a = ξ Z (w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a
  zMod_5 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (g : sgEquiv), LocU (fun ω α => Z α ω) → IsFrame w → g • ξ Z w a = ξ (fun α => moveVar g (Z α)) w a
  congr : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (w w' : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    LocU (fun ω α => Z α ω) → IsFrame w → (∀ α l, (p : WittVectorSubfieldCarrier p) ^ n ∣ w α l - w' α l) → ξ Z w a = ξ Z w' a
  smLeSum : ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (l : A), LocU (fun ω α => Z α ω) → ∃ N, MatrixSubfieldCond ζ ξ Z l N
  indepFunGt : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → MSS → ZMod (p ^ n)),
    LocU (fun ω α => Z α ω) → LocU (fun ω α => Z' α ω) → ∃ V : B → MSS → ZMod (p ^ n), LocU (fun ω α => Sum.elim Z V α ω) ∧ LocU (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, MatrixSubfieldCond ζ ξ (Sum.elim Z V) (.inr b) N ∧ MatrixSubfieldCond ζ ξ (Sum.elim Z' V) (.inr b) N
  mvPDvdEval : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ : ZMod (p ^ n)),
    α ≠ γ → LocU (fun ω α => E α ω) → (∀ k, subMemL (fun j => a (α, j)) (k + i) ≤ subMemL (fun j => a (γ, j)) k) →
    ζ (Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * χ * E γ ω) a = ζ E a
end Rule
section LinearSystem
variable [NeZero p] {W : ResGG p} {D : DigMod W} (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ)
/-- 用存在条件刻画与矩阵有关的性质。 -/ def GamZModCond (ξ : SubmodZModCarrier W (m + 1)) : Prop :=
  BaseSubmodZModRuleData (S.gramEqDet (gam U) (m + 1)) ξ ∧ ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
    (c : A → ZMod (p ^ (m + 1))), c l = 1 → ∃ N, MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) ξ
        (Function.update (fun k => isHomE ι (bVec (i k) : VecPow p m)) l (isHomE ι (∑ k, c k • bVec (i k) : VecPow p m))) l N ∧
      N.up = S.wittLow (gam U) lam ι (eval2 (∑ k, c k • bVec (i k) : VecPow p m)) ∧ N.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) (i l))
/-- 要求 GamZModCond S U lam m ξ 等条件。 -/ def LamGamCond (ξ : SubmodZModCarrier W (m + 1)) : Prop :=
  GamZModCond S U lam m ξ ∧ BaseSubmodZModBotData (S.gramEqDet (gam U) (m + 1)) ξ (wtInner p (gam U) (gam U))
/-- 要求左端表达式等于 ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)。 -/ def LamSubmodCond_2 (ok : ∀ {A : Type}, (A → WittVectorSubfieldCarrier p) → Prop) : Prop :=
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmodZModCarrier W (m + 1)) (finIdx : SubmodZModCarrier W (o + 1)), LamGamCond S U lam m ξ →
    LamGamCond S U lam o finIdx → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (WittVectorSubfieldCarrier p)), LocU (fun ω α => Z α ω) → IsFrame w → ok (w ()) →
      finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) = ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)
/-- 要求存在 a、b 使 a ≠ b。 -/
def DerivationMatrixPosValData {A : Type} (w : A → WittVectorSubfieldCarrier p) : Prop := ∃ (a b : A) (c : ℕ) (t : PFC p), a ≠ b ∧ w a = 1 ∧
  w b = (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t ∧ ∀ k, k ≠ a → k ≠ b → w k = 0
end LinearSystem
/-- 要求满足 Q S U lam m。 -/ def PrimeNeZeroCond_3 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {D : DigMod W}, PrSys D → Set ℝ → ℝ≥0 → ℕ → Prop) :
    Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ),
    IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam → Q S U lam m
/-- 规定 h • isHomA hφ (Λ.line v j) 的等价表达式。 -/ def LamSubfieldCond : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ)
    (Λ : LineRealZMODCondIntRuleData X) (h : sgEquiv) (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (j : ℕ),
    (∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam ι N) → v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 → g.1 (bVec 0) = bVec 0 →
    valStrictBd g (hyp 1 0) = hyp 1 0 → (∀ l, v l ≠ 0 → moveVar h (isHomE ι (bVec l : VecPow p m)) = isHomE ι (g.1 (bVec l))) →
    h • isHomA hφ (Λ.line v j) = isHomA hφ (Λ.line (sumMvPoly g v) j)
/-- 用存在条件刻画与子域有关的性质。 -/ def LamCond_4 : Prop := PrimeSubfieldCond_2 → LamSubfieldCond → (PrimeSubfieldCond_6 fun X => Nonempty (LineRealZMODCondIntRuleData X)) →
  PrimeNeZeroCond_3 fun S U lam m => ∃ ξ, GamZModCond S U lam m ξ
/-- 要求满足 Q ζ ξ κ。 -/
def PrimeNeZeroCond_5 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ}, BotCases W n → SubmodZModCarrier W n → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ), 0 < n → p ≠ 2 →
    ValMvP ζ κ → BaseSubmodZModRuleData ζ ξ → Q ζ ξ κ
/-- 记录与矩阵有关的约束。 -/ def LamCond_3 : Prop := PrimeMatrixCond_8 → PrimeMatrixCond_7 → PrimeNeZeroCond_5 fun _ ξ _ => SubmodZModCond_4 ξ
/-- 要求满足 BaseSubmodZModBotData ζ ξ κ。 -/
def LamCond_2 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun ζ ξ κ => SubmodZModCond_4 ξ → BaseSubmodZModBotData ζ ξ κ
/-- 要求满足 SubmodZModCond_21 ξ l。 -/
def LamCond_9 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmodZModBotData ζ ξ κ → ∀ κ₁ l, SmOnePt ζ κ κ₁ l → SubmodZModCond_21 ξ l
/-- 记录与矩阵有关的约束。 -/ def LamCond_8 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_3 fun S U lam m => LamSubmodCond_2 S U lam m DerivationMatrixPosValData
/-- 记录与矩阵有关的约束。 -/
def LamGamCond_4 : Prop := PrimeNeZeroCond_3 fun S U lam m => LamSubmodCond_2 S U lam m DerivationMatrixPosValData → LamSubmodCond_2 S U lam m fun _ => True
/-- 用存在条件刻画与和有关的性质。 -/ def LamGamCond_2 : Prop := PrimeNeZeroCond_3 fun {p} _ _ _ _ S U lam m => (∀ o, ∃ finIdx, LamGamCond S U lam o finIdx) →
  (LamSubmodCond_2 S U lam m fun _ => True) → ∀ ξ, LamGamCond S U lam m ξ → SubmodZModCond_8 (S.gramEqDet (gam U) (m + 1)) ξ (wtInner p (gam U) (gam U))
/-- 要求满足 SubmodZModCond_15 ξ κ。 -/
def PrimeNeZeroCond_28 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun ζ ξ κ => SubmodZModCond_4 ξ → BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_8 ζ ξ κ →
  SubmodZModCond_15 ξ κ
/-- 要求满足 SubmodZModCond_25 ξ κ。 -/
def PrimeNeZeroCond_50 : Prop := PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_15 ξ κ → SubmodZModCond_25 ξ κ
/-- 规定SubmodZModCond_8所需满足的全称条件。 -/ def PrimeNeZeroCond_63 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (c : Core W) (n : ℕ) (ζ : BotCases c.W' n)
  (ξ : SubmodZModCarrier c.W' n) (κ : ℝ), (BaseSubmodZModRuleData ζ ξ → BaseSubmodZModRuleData (backA c ζ) fun Z w a => c.evalEqZero2 (ξ Z w a)) ∧
    (SubmodZModCond_8 ζ ξ κ → SubmodZModCond_8 (backA c ζ) (fun Z w a => c.evalEqZero2 (ξ Z w a)) κ)
/-- 用存在条件刻画与和有关的性质。 -/ def PrimeNeZeroCond_72 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (c : Core W) (D : DigMod c.W') (S : PrSys D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
    ∃ ξ, ModuleRealization (backA c (S.gramEqDet (gam U) (m + 1))) ξ (wtInner p (gam U) (gam U)) lam
/-- 要求满足 PrimeNeZeroCond_61。 -/ def ArithAllDegreesFormCond_71 : Prop := PrimeNeZeroCond_72 → PrimeNeZeroCond_61
/-- 借助整数运算证明条件 PrimeNeZeroCond_72。 -/ theorem lamOdd_2 (lim : PrimeSubfieldCond_2) (unifEqRoot : PrimeMatrixCond_8) (frame : PrimeMatrixCond_7)
    (congr : PrimeSubfieldCond_6 fun X => SubmodSubfieldSubfieldCond_2 X) (rangeBd2 : PrimeSubfieldCond_6 fun X => SubmodSubfieldSubfieldCond_3 X) (orbit : ArithAllDegreesFormCond_15)
    (line : ArithAllDegreesFormCond_17) (suppAlg : LamSubfieldCond) (rule : LamCond_4) (transport : LamCond_3) (bGt : LamCond_2)
    (modulus : LamCond_9) (leaf : LamCond_8) (cardIffValEq : LamGamCond_4) (action : LamGamCond_2) (evalEqMap : PrimeNeZeroCond_28)
    (fibre : PrimeNeZeroCond_50) (inc : PrimeNeZeroCond_63) : PrimeNeZeroCond_72 := by
  intro p _ _ W c D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.seven_le; omega
  have lines : PrimeSubfieldCond_6 fun X => Nonempty (LineRealZMODCondIntRuleData X) := fun p _ m Ω κ X h =>
    line lim unifEqRoot frame p m Ω κ X h (orbit lim p m Ω κ X h (congr p m Ω κ X h) (rangeBd2 p m Ω κ X h))
  have full : ∀ o, ∃ ξ, LamGamCond S U lam o ξ := fun o => by
    obtain ⟨ξ, hξ⟩ := rule lim suppAlg lines p c.W' D S U lam o hU hI ok
    have ex := S.exact hU hI ok (o + 1)
    exact ⟨ξ, hξ, bGt lim p _ _ _ ξ _ o.succ_pos odd ex hξ.1 (transport unifEqRoot frame p _ _ _ ξ _ o.succ_pos odd ex hξ.1)⟩
  obtain ⟨ξ, hξ⟩ := full m
  have act : SubmodZModCond_8 (S.gramEqDet (gam U) (m + 1)) ξ (wtInner p (gam U) (gam U)) := action p c.W' D S U lam m hU hI ok full
      (cardIffValEq p c.W' D S U lam m hU hI ok (leaf lim p c.W' D S U lam m hU hI ok)) ξ hξ
  have ex := (S.exact hU hI ok (m + 1)).evalEqZero2 c
  have rule' := (inc p W c _ _ ξ (wtInner p (gam U) (gam U))).1 hξ.1.1
  have act' : SubmodZModCond_8 _ (fun Z w a => c.evalEqZero2 (ξ Z w a)) _ := (inc p W c _ _ ξ _).2 act
  have tr : SubmodZModCond_4 fun Z w a => c.evalEqZero2 (ξ Z w a) := transport unifEqRoot frame p _ _ _ _ _ m.succ_pos odd ex rule'
  have fr := bGt lim p _ _ _ _ _ m.succ_pos odd ex rule' tr
  have isUnitComap : SubmodZModCond_15 (fun Z w a => c.evalEqZero2 (ξ Z w a)) _ := evalEqMap lim p _ _ _ _ _ m.succ_pos odd ex rule' tr fr act'
  exact ⟨_, ex, fr, modulus lim p _ _ _ _ _ m.succ_pos odd ex rule' fr _ _ (smulGram c (S.lam3 ok.pf ok.le)), isUnitComap,
    fibre p _ _ _ _ _ m.succ_pos odd ex rule' fr isUnitComap, tr, act'⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M63412
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm
/-- 记录与子域有关的约束。 -/ def ArithAllDegreesFormCond_9 : Prop := PrimeSubfieldCond_6 fun X => SubmodSubfieldSubfieldCond_2 X
/-- 记录与子域有关的约束。 -/ def ArithAllDegreesFormCond_41 : Prop := PrimeSubfieldCond_6 fun X => SubmodSubfieldSubfieldCond_3 X
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M95438
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
/-- 给出 topBot_3 的逐点定义。 -/ def topBot_3 (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, (eNNRealLeMetric n κ (fun j => a (top β, j)) - eNNRealLeMetric n κ fun j => a (bot β, j))
/-- 规定半径所需满足的全称条件。 -/ def SubmodZModCond_26 (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p),
    LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β, SubMem (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) → k * radius (ξ Z w a) ^ 2 - topBot_3 κ top bot a ≤
      cPair (evalE7 p (fun v => oneCl (N v : ZMod p)) (fun v => ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) (onePointSubfield_2 s))
        (ξ Z (matrixAux_83 top bot s w) a)
/-- 将 fin、fib 等组织成一组数据。 -/
structure SubmodZModMatrixBotData (ξ : SubmodZModCarrier W n) (κ : ℝ) {A σ B : Type} [Fintype A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) {k : ℕ} (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a b : σ × Fin n → ℝ≥0) (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M) : Prop where
  fin : c.MatEnd
  fib : c.rHBd (onePointSubfield_2 s) = ξ Z (matrixAux_83 top bot s w) b
  specIdentity : ∀ᶠ t in cofinite, c.rHBd (t : ResGeo.PFC p) = ξ Z (matrixAux_83 top bot (WittVector.teichmuller p t) w) b
  deg : ∑ v, cPair (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) b) -
      topBot_3 κ top bot b ≤ ∑ v, c.intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) - c.rHEqSupp
/-- 要求存在满足矩阵条件的 c。 -/ def SubmodZModCond_27 (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p),
    LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β, SubMem (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) → ∃ c, SubmodZModMatrixBotData ξ κ Z w top bot N s a a c
/-- 给出 matrixAux_163 的逐点定义。 -/
def matrixAux_163 {A σ : Type} [DecidableEq σ] (α γ : σ) (t : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p)) : Matrix σ A (WittVectorSubfieldCarrier p) :=
  matrixAux_83 (fun _ : Unit => α) (fun _ => γ) t w
/-- 将 fin、dg 等组织成一组数据。 -/ structure IsUnitRelativeInequalityAtCond (ξ : SubmodZModCarrier W n) (κ : ℝ) {A σ : Type} [Fintype A] [Fintype σ] [DecidableEq σ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (ResGeo.PFC p))
    (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M) : Prop where
  fin : c.MatEnd
  dg : c.rHEqSupp ≤ eNNRealLeMetric n κ (fun j => e (α, j)) - eNNRealLeMetric n κ fun j => e (γ, j)
  fib : ∃ B : Finset (ResGeo.PFC p), Disjoint B F ∧ ∀ t : ResGeo.PFC p, t ∉ B → ∀ t' : WittVectorSubfieldCarrier p, t'.coeff 0 = t →
    c.rHBd (t : ResGeo.PFC p) = ξ Z (matrixAux_163 α γ t' w) e ∧ radius (ξ Z w e) ^ 2 ≤ c.intSubr (t : ResGeo.PFC p) (ξ Z (matrixAux_163 α γ t' w) e)
/-- 根据条件分段定义 subAux_51。 -/ def subAux_51 {σ : Type} [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∨ x.1 = γ then a x else 0
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M05769
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
variable {p : ℕ} [Fact p.Prime] [NeZero p]
/-- 根据条件分段定义 arithmeticAllDegreesForm_10。 -/ def arithmeticAllDegreesForm_10 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0
/-- 给出 matrixAux_190 的逐点定义。 -/
def matrixAux_190 {A : Type} (t : WittVectorSubfieldCarrier p) (w : Matrix Bool A (WittVectorSubfieldCarrier p)) : Matrix Bool A (WittVectorSubfieldCarrier p) :=
  matrixAux_83 (fun _ : Unit => false) (fun _ => true) t w
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M48322
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC)
/-- 用存在条件刻画与维特向量有关的性质。 -/ def PrimeSubfieldCond_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : WittVectorSubfieldCarrier p), ∃ t : ℕ → PFC p,
  (p : WittVectorSubfieldCarrier p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c)
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M08571
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 要求 X.Over {N | RkH 1 0 N} y 等条件。 -/ def OverAevalEqCond (O : WordSubmodSubfieldSubfieldRule X) (v : IsUnitRealZMODCondCarrier p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | RkH 1 0 N} y ∧
    (APF.RMA.box (APF.RMA.box y (X.ζ (isHomMap (bVec 0) (m + 1 - j)))) (X.ζ (eval2 (bVec 0)))) = (APF.RMA.box (O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v)) (X.ζ (eval2 (bVec 0))))
/-- 要求 g.1 (bVec l) = bVec (Equiv.swap 0 i l)。 -/ def EquivSwapCond (g : stabPow p m) (i : ℕ) : Prop := ∀ l, g.1 (bVec l) = bVec (Equiv.swap 0 i l)
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M66329
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {D : DigMod W}
/-- 将 Ω、X 等组织成一组数据。 -/ structure LamSubfieldGamLamData (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : FMS.{0} (PFC p)
  X : SFModules m Ω (wtInner p (gam U) (gam U))
  φ : Ω.toSMS.Hom W.M.toSMS
  hφ : FMS.SubAppH φ
  val : ∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam (Function.Embedding.refl ℕ) N
  Λ : LineRealZMODCondIntRuleData X
/-- 给出 matA57 的逐点定义。 -/ def matA57 (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩
/-- 用和式定义 finsuppSingle_7。 -/
def finsuppSingle_7 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) : IsUnitRealZMODCondCarrier p := ∑ k, Finsupp.single (matA57 A k) (r k)
open Classical in
/-- 根据条件分段定义 act4。 -/ def act4 {A : Type} [Fintype A] (m : ℕ) (Z : A → MSS → ZMod (p ^ (m + 1))) : sgEquiv :=
  if h : ∃ g : sgEquiv, ∀ k, moveVar g (isHomE (Function.Embedding.refl ℕ) (bVec (matA57 A k) : VecPow p m)) = Z k then h.choose else 1
/-- 给出 actSpan 的逐点定义。 -/ def actSpan {S : PrSys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) : SubmodZModCarrier W (m + 1) :=
  fun {_ _} _ _ Z w a => act4 m Z • ResGeo.boxSum Finset.univ fun α => ResGeo.boxSum Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • isHomA R.hφ (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1))
/-- 用MatMod.map定义 arithmeticAllDegreesForm_54。 -/
def arithmeticAllDegreesForm_54 {S : PrSys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : sgEquiv) (a : ℕ) : MatMod W.M :=
  MatMod.map (R.hφ.comp (W.rank_act h)) (R.X.nlA a)
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M54798
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
/-- 要求 x = y。 -/ def ArithAllDegreesFormCond_33 : Prop := ∀ (L : Type) [CRL L] (x y : L2F L), SuccH x y 0 → x = y
/-- 要求满足 SuccH x y c。 -/
def PrimeSubfieldCond_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | RkH 1 0 N} x → X.Over {N | RkH 1 0 N} y →
  SuccH (APF.RMA.box (APF.RMA.box x (X.ζ (isHomMap (bVec 0) k))) (X.ζ (eval2 (bVec 0)))) (APF.RMA.box (APF.RMA.box y (X.ζ (isHomMap (bVec 0) k))) (X.ζ (eval2 (bVec 0)))) c → SuccH x y c
/-- 要求满足 X.Over 𝒩 y。 -/
def PrimeSubfieldCond_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (𝒩 : Set (sr5 p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → AtTopCond_2 p x y → X.Over 𝒩 y
/-- 要求存在 u 使 (∀ l ∈ u, l.1 0 = 0)。 -/ def PrimeSubmodSubfieldCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : IsUnitRealZMODCondCarrier p), w 0 = 0 →
  ∃ u : List (VecPow p m × PFC p), (∀ l ∈ u, l.1 0 = 0) ∧ (wittVectorTeichmuller u).RealZMODCond (m + 1) w
/-- 要求 O.pt w = O.pt w'。 -/
def PrimeSubfieldCond_12 : Prop := PrimeSubfieldCond_2 → PrimeSubmodSubfieldCond_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (O : WordSubmodSubfieldSubfieldRule X) (w w' : IsUnitRealZMODCondCarrier p),
  w 0 = 0 → w' 0 = 0 → w.RealZMODCond (m + 1) w' → O.pt w = O.pt w'
/-- 规定子域所需满足的全称条件。 -/
def PrimeSubfieldCond_7 : Prop := PrimeSubfieldCond_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (O : WordSubmodSubfieldSubfieldRule X) (a : VecPow p m) (j : ℕ),
  a 0 = 0 → SgRk a → j ≤ m + 1 → OverAevalEqCond O (mvPolyAux_30 a) j (X.ζ (isHomMap a j))
/-- 规定子域所需满足的全称条件。 -/
def PrimeSubfieldCond_11 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (O : WordSubmodSubfieldSubfieldRule X) (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 → OverAevalEqCond O v j y → OverAevalEqCond O (sumMvPoly g v) j (X.a g • y)
/-- 要求存在满足维特向量条件的 y'。 -/
def PrimeSubfieldCond_13 : Prop := PrimeSubfieldCond_2 → PrimeSubfieldCond_17 → PrimeSubfieldCond_15 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (O : WordSubmodSubfieldSubfieldRule X) (a : ℕ) (t : (PFC p)ˣ)
  (v : IsUnitRealZMODCondCarrier p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → OverAevalEqCond O v j y →
  ∃ y', OverAevalEqCond O (v.update a (WittVector.teichmuller p (t : PFC p) * v a)) j y' ∧
    AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) y'
/-- 规定 X.a g • X.ζ (isHomMap a j) 的等价表达式。 -/
def PrimeSubfieldCond_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (g : stabPow p m) (i : ℕ) (a : VecPow p m) (j : ℕ),
  a 0 = 0 → a i = 0 → EquivSwapCond g i → X.a g • X.ζ (isHomMap a j) = X.ζ (isHomMap a j)
/-- 要求 s * g = g * s。 -/
def PrimeSubgroupZModCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : stabPow p m) (i : ℕ), EquivSwapCond s i → g.1 (bVec 0) = bVec 0 →
  g.1 (bVec i) = bVec i → valStrictBd g (hyp 1 0) = hyp 1 0 → valStrictBd g (hyp 1 i) = hyp 1 i → s * g = g * s
/-- 要求 X.a s • y' = y'。 -/
def PrimeSubfieldCond_10 : Prop := PrimeSubfieldCond_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (s : stabPow p m) (i a : ℕ) (t : (PFC p)ˣ) (y y' : Ω.F),
  EquivSwapCond s i → a ≠ 0 → a ≠ i → X.a s • y = y → AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) y' → X.a s • y' = y'
/-- 要求 v ∈ C。 -/ def PrimeSubmodSubfieldCond : Prop := PrimeMatrixCond_8 → PrimeMatrixCond_7 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (IsUnitRealZMODCondCarrier p)), (∀ a : VecPow p m, SgRk a → (∀ f ∈ F, a f = 0) → mvPolyAux_30 a ∈ C) →
  (∀ v v' : IsUnitRealZMODCondCarrier p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.RealZMODCond (m + 1) v' → v' ∈ C) →
  (∀ (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (bVec f) = bVec f ∧ valStrictBd g (hyp 1 f) = hyp 1 f) → sumMvPoly g v ∈ C) →
  (∀ (a : ℕ) (t : (PFC p)ˣ) (v : IsUnitRealZMODCondCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F → v.update a (WittVector.teichmuller p (t : PFC p) * v a) ∈ C) →
  ∀ v : IsUnitRealZMODCondCarrier p, v.IsUnitRealZMODCondCond → (∀ f ∈ F, v f = 0) → v ∈ C
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M36253
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF.PPM
open APF.ResGeo (PFC)
/-- 化简后得到条件 PrimeSubfieldCond_4。 -/ theorem succWittVector : PrimeSubfieldCond_4 := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M11473
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
/-- 要求满足 PrimeSubmodSubfieldCond_2。 -/ def ArithAllDegreesFormCond_16 : Prop := PrimeSubfieldCond_4 → PrimeSubmodSubfieldCond_2
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M99225
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_10
variable {p m : ℕ}
/-- 改写后证明 s.1 (bVec a) = bVec a。 -/
theorem submodSubfieldEq_4 {s : stabPow p m} {i a : ℕ} (hs : EquivSwapCond s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (bVec a) = bVec a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]
variable [Fact p.Prime]
/-- 利用外延性证明 valStrictBd s (hyp 1 a) = hyp 1 a。 -/ theorem mulEqMulOneEq {s : stabPow p m} {i a : ℕ} (hs : EquivSwapCond s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    valStrictBd s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [mul72, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (bVec _) = bVec l
    rw [hs, Equiv.swap_apply_self]
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ}
/-- 利用外延性证明 X.sf8 s (X.nlA a) = X.nlA a。 -/
theorem subfieldEq_13 (X : SFModules m Ω κ) {s : stabPow p m} {i a : ℕ} (hs : EquivSwapCond s i) (ha0 : a ≠ 0) (hai : a ≠ i) : X.sf8 s (X.nlA a) = X.nlA a := by
  refine MatMod.ext ?_ ?_
  · change X.act.lmIff s (X.nlA a).up = (X.nlA a).up
    rw [X.aevalId2L, X.zMod_5 s _ (.inl (Submodule.fg_span_singleton _)), eval2, span21, Set.image_singleton, submodSubfieldEq_4 hs ha0 hai]
  · change X.act.lmIff s (X.nlA a).degEv = (X.nlA a).degEv
    rw [X.smBdEq, X.zMod_5 s _ (.inr (SupportedFrange.sgZMod11 a)), mulEqMulOneEq hs ha0 hai]
end PrimeSubfieldCond_10
open PrimeSubfieldCond_10 in
/-- 改写后证明条件 PrimeSubfieldCond_10。 -/ theorem commSubgroupSub : PrimeSubfieldCond_10 := by
  intro hNlt p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y = sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y := fun D => by
    rw [smul_smul, X.torEqSF, subfieldEq_13 X hs ha0 hai, mul_smul, hy]
  have hT' : AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((hNlt p Ω _).2.1 _ _ hT hT').symm
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end
