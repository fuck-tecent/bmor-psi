import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.UnipotentAverages2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DegreeContinuity
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DegreeUniformity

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

/-! 利用二元齐次型的消失阶，比较分式的高度与赋值满足限制的素理想之和。 把模素数幂的滤过延拓到维特系数，检验线性运算与行变换的相容性。 沿超滤子研究归一化随机变量的极限，比较概率分布和高度界。 -/

/- P.M38895 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA
open APF.PPM (SubEqCases SmModules SuccH sgSub)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def SubmodZModCarrier (W : ResGeo.ResGG p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → MSS → ZMod (p ^ n)) → Matrix σ A (WittVectorSubfieldCarrier p) →
      (σ × Fin n → ℝ≥0) → W.M.F

def IsFrame {A σ : Type} (w : Matrix σ A (WittVectorSubfieldCarrier p)) : Prop :=
  LinearIndependent (ResGeo.PFC p) fun α l => (w α l).coeff 0

def matrixAux_83 {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) :
    Matrix σ A (WittVectorSubfieldCarrier p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def arithmeticAllDegreesForm_4 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def onePointSubfield_2 (s : WittVectorSubfieldCarrier p) : OnePoint (ResGeo.PFC p) := (s.coeff 0 : ResGeo.PFC p)

variable {W : ResGeo.ResGG p} {n : ℕ}

/-- 将 base、pull 等组织成一组数据。 -/
structure BaseSubmodZModBotData (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a,
      LocU (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → MSS → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
        LocU (fun ω α => Z α ω) →
    LocU (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → IsFrame w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a
  zMod_5 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (g : sgEquiv), LocU (fun ω α => Z α ω) → IsFrame w → g • ξ Z w a = ξ (fun α => moveVar g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b,
    LocU (fun ω α => Z α ω) → IsFrame w → ξ Z w (a + b) = (APF.RMA.box (ξ Z w a) (ξ Z w b))
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (t : ℝ≥0) a, LocU (fun ω α => Z α ω) → IsFrame w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b, LocU (fun ω α => Z α ω) → IsFrame w →
    cPair (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ]
      (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (i : τ ↪ σ) a, LocU (fun ω α => Z α ω) → IsFrame w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    LocU (fun ω α => Z α ω) → IsFrame w → SubEqCases (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (u : σ → WittVectorSubfieldCarrier p), LocU (fun ω α => Z α ω) → IsFrame w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  mvPDvdEval : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (α γ : σ) (i : ℕ) (χ : WittVectorSubfieldCarrier p), α ≠ γ → LocU (fun ω α => Z α ω) →
        IsFrame w →
    (∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittVectorSubfieldCarrier p) ^ i * χ) • w γ)) a = ξ Z w a

def SubmodZModCond_21 (ξ : SubmodZModCarrier W n) (l : ℝ≥0) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z Z' : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    LocU (fun ω α => Z α ω) → LocU (fun ω α => Z' α ω) → IsFrame w →
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(ResGeo.H fun ω => Z α ω - Z' α ω)

def SubmodZModCond_15 (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (top bot : B → σ) (k : ℕ)
    (N : Fin k → ℤ)
    (u : Fin k → W.M.F) (s : WittVectorSubfieldCarrier p), LocU (fun ω α => Z α ω) → IsFrame w →
        Function.Injective (Sum.elim top bot) →
    (∀ β, SubMem (fun j => a (top β, j)) fun j => a (bot β, j)) →
        Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) →
    ∑ v, radius (ξ Z w a) * (radius (ξ Z w a) - dist (u v) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a)) -
        ∑ β, (eNNRealLeMetric n κ (fun j => a (top β, j)) - eNNRealLeMetric n κ fun j => a (bot β, j)) ≤
      cPair (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) (ξ Z (matrixAux_83 top bot s w) a)

def SubmodZModCond_25 (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix Bool A (WittVectorSubfieldCarrier p))
      (j : Fin n)
    (k : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : WittVectorSubfieldCarrier p), LocU (fun ω α => Z α ω) →
        IsFrame w →
    Function.Injective (fun v => (N v : ZMod p)) → (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) → c 0 = 1 →
        c 1 = 1 → (∀ v, c v ≤ 1) →
    dist (evalE7 p (fun v => oneCl (N v : ZMod p))
        (fun v => c v • ξ Z (matrixAux_83 (fun _ : Unit => false) (fun _ => true) (N v : WittVectorSubfieldCarrier p) w)
            (arithmeticAllDegreesForm_4 j))
        (onePointSubfield_2 s))
      ((∑ v, c v) • ξ Z (matrixAux_83 (fun _ : Unit => false) (fun _ => true) s w) (arithmeticAllDegreesForm_4 j)) ≤
          √(2 * κ)

def SubmodZModCond_4 (ξ : SubmodZModCarrier W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (L : ∀ i, Matrix (τ i) σ (WittVectorSubfieldCarrier p))
    (a : ∀ i, τ i × Fin n → ℝ≥0),
    LocU (fun ω α => Z α ω) → IsFrame w → (∀ i, IsFrame (L i)) →
    ∃ E : σ → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSMS.Hom W.M.toSMS) (hΦ : FMS.SubAppH Φ) (hΨ : FMS.SubAppH Ψ),
        (∀ y, PPM.isHomA hΦ (PPM.isHomA hΨ y) = y) ∧
        ∀ i, SuccH (PPM.isHomA hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

def matrixAux_177 {σ : Type} [DecidableEq σ] (β : σ) (z : WittVectorSubfieldCarrier p) : Matrix Unit (σ × Bool) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun _ x => if x = (β, false) then 1 else if x = (β, true) then z else 0

def SubmodZModCond_8 (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (hj : ∀ β, j β < n)
      (E : σ × Bool → MSS → ZMod (p ^ n)),
    LocU (fun ω α => E α ω) → ∃ b : SmModules ζ κ j E, ∀ β (z : WittVectorSubfieldCarrier p), ∃ c : ℝ, ∀ᶠ D in atTop,
        ∀ x : WittVectorSubfieldCarrier p,
      (WittVector.frobenius)^[D + j β] x = z →
        SuccH (sgSub (PPM.ofFnUnits (n := j β + 1) (fun y => ((b.X β).finsuppEqAdd y).map (b.logAbs β)) D x) •
            (((b.X β).finsuppEqAdd 0).map (b.logAbs β)).up)
          (ξ E (matrixAux_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)) (c / (p : ℝ) ^ D)

structure ModuleRealization (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) : Prop where
  exact : PPM.ValMvP ζ κ
  matNeZero : BaseSubmodZModBotData ζ ξ κ
  mod : SubmodZModCond_21 ξ l
  evalEqMap : SubmodZModCond_15 ξ κ
  fibre : SubmodZModCond_25 ξ κ
  transport : SubmodZModCond_4 ξ
  action : SubmodZModCond_8 ζ ξ κ

def LamCond_5 {η : ℝ} {Λ : Finset ℝ} (𝒥 : ResGeo.ExpSr W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, ResGeo.window η l ⊆ PPM.windowRange p) → ∀ lam : ℝ≥0,
      (∀ l ∈ Λ, ResGeo.hiEnd η l ≤ lam) →
    ∃ (ζ : BotCases W n) (ξ : SubmodZModCarrier W n), SmOnePt ζ (PPM.zetaA η Λ) (PPM.zeta2 η Λ) lam ∧
      ModuleRealization ζ ξ (PPM.zetaA η Λ) lam ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
        LocU (fun ω α => E α ω) →
        dist (ζ E a) (limNe 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 *
            ((η * lam) ^ 2 * (Λ.card * ResGeo.winMass η))

end Arithmetic.AllDegreesForm
end
end

/- P.M08771 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open Finset

private theorem rangeLePow_18 (d : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) ≤ (d - 7 / 8) * (8 * d) ^ (n + 1) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hx : 0 ≤ (8 * d) ^ (n + 1) := by positivity
    have hpowA : (8 * d) ^ (n + 1 + 1) = (8 * d) ^ (n + 1) * (8 * d) := pow_succ _ _
    rw [hpowA]
    nlinarith

private theorem evalLeMax (d K κ : ℝ) (hd : 1 ≤ d) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (n : ℕ) :
    d * (K + κ) + (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) * (K + κ + 1) ≤
      (8 * d) ^ (n + 1) * (K + κ + 1) * (d - 3 / 4) := by
  rw [← sum_mul]
  have hg := rangeLePow_18 d hd n
  have hE : 0 ≤ K + κ + 1 := by linarith
  have hx : 8 * d ≤ (8 * d) ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hg hE, mul_le_mul_of_nonneg_right hx hE]

private theorem addBound_326 (s m κ d q t : ℕ) (hd : 1 ≤ d) (hq : 3 ≤ q) :
    10 * d * (2 * submodMaxBeta_2 q m + 9 * d * q) ≤ arithmeticAbelianHeights_8 s m κ d q t := by
  have hr : 1 ≤ maxCandidateOrder q t ^ 4 := Nat.one_le_pow _ _ (by unfold maxCandidateOrder; positivity)
  have hE : 1 ≤ submodMaxBeta_5 q s (cardMaxCandidateOrder s q t) m κ := by unfold submodMaxBeta_5; omega
  have hx : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have hG : d ≤ submodMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ (d + 1) := by
    simp only [submodMaxBeta_3]; nlinarith
  unfold arithmeticAbelianHeights_8 cardAux
  set X := submodMaxBeta_4 s (cardMaxCandidateOrder s q t) m + submodMaxBeta q s (cardMaxCandidateOrder s q t) m
  set K' := submodMaxBeta_2 q m
  set G := submodMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ (d + 1)
  set R := maxCandidateOrder q t ^ 4
  have h1 : 2 * K' + 9 * d * q ≤ 10 * q * (K' + X + G) := by nlinarith
  calc 10 * d * (2 * K' + 9 * d * q) ≤ 10 * d * (10 * q * (K' + X + G)) := by gcongr
    _ = 100 * d * q * 1 * (K' + X + G) := by ring
    _ ≤ 100 * d * q * R * (K' + X + G) := by gcongr
    _ = _ := by simp only [X]; ring

private theorem maxCandidateOrderNonneg (q t : ℕ) (hq : 3 ≤ q) (h o A J : ℝ)
    (w : IhCases (maxCandidateOrder q t) → ℝ)
    (hJA : 0 < J) (hh : 0 < h) (ho : 0 ≤ o) :
    0 ≤ maxBeta q (maxCandidateOrder q t) (betaAux q (maxCandidateOrder q t) h o A J w) ∧
      maxBeta q (maxCandidateOrder q t) (betaAux q (maxCandidateOrder q t) h o A J w) ≤ (h + o) / J := by
  have hr : (0 : ℝ) < maxCandidateOrder q t := by unfold maxCandidateOrder; push_cast; positivity
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [maxBeta, betaAux]
  simp
  refine ⟨?_, ?_⟩
  · exact Or.inl (by positivity)
  have hβ : (maxCandidateOrder q t : ℝ) * ((q * h - A + o) / (maxCandidateOrder q t * J)) = (q * h - A + o) / J := by
    field_simp
  rw [hβ, ← add_div, div_div, div_le_div_iff₀ (by positivity) hJA]
  nlinarith [mul_nonneg (mul_nonneg ho hJA.le) (by linarith : (0 : ℝ) ≤ q - 2)]

/-- 逐步推得条件 MaxCandidateOrderInlCond_2。 -/
theorem hdUnfold : MaxCandidateOrderInlCond_2 := by
  intro d q t s m κ h o A w hd hq hh ho hsMem _ _ j hj1 hjd
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hJA : 0 < arithmeticAux_25 d q m h := by unfold arithmeticAux_25; positivity
  obtain ⟨hOneDivPosEq_2, hAevalEqPow⟩ := maxCandidateOrderNonneg q t hq h o A (arithmeticAux_25 d q m h) w hJA hh ho
  have hk : 10 * (d : ℝ) * (2 * (submodMaxBeta_2 q m : ℝ) + 9 * d * q) ≤ (arithmeticAbelianHeights_8 s m κ d q t : ℝ) := by
    exact_mod_cast addBound_326 s m κ d q t hd hq
  simp only [stageDegreeBound, submodMaxBeta_3, submodMaxBeta_5]
  push_cast
  set J := arithmeticAux_25 d q m h with hJdef
  set χ := maxBeta q (maxCandidateOrder q t) (betaAux q (maxCandidateOrder q t) h o A J w)
  set K := (submodMaxBeta q s (cardMaxCandidateOrder s q t) m : ℝ)
  set k := (arithmeticAbelianHeights_8 s m κ d q t : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set G := (8 * (d : ℝ)) ^ (i + 1) * (K + κ + 1)
  have hC := evalLeMax d K κ hd' hK hκ i
  have hC0Aux : 0 ≤ d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1),
      (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) := by
    have : 0 ≤ ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) :=
      sum_nonneg fun x _ => by positivity
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  refine ⟨mul_nonneg hC0Aux hOneDivPosEq_2, ?_⟩
  have hG : 8 ≤ G := by
    have h8Aux : 8 * (d : ℝ) ≤ (8 * d) ^ (i + 1) := le_self_pow₀ (by linarith) (by omega)
    have : 1 ≤ K + κ + 1 := by linarith
    nlinarith
  have hJLeLog : J ≤ h * k := by
    rw [hJdef, arithmeticAux_25]
    nlinarith [mul_le_mul_of_nonneg_right hk hh.le]
  have hk0Aux : 0 < k := by
    have : 0 < 10 * (d : ℝ) * (2 * (submodMaxBeta_2 q m : ℝ) + 9 * d * q) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    linarith
  have hKLeJ : 1 / k ≤ h / J := by
    rw [div_le_div_iff₀ hk0Aux hJA]
    linarith
  have hsize : (d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1),
      (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1)) * χ ≤
      G * (d - 3 / 4) * ((h + o) / J) :=
    mul_le_mul hC hAevalEqPow hOneDivPosEq_2 (by nlinarith)
  have key : G * (d - 3 / 4) * (h + o) + h ≤ G * (d * (h - o)) := by
    nlinarith [mul_le_mul_of_nonneg_left hsMem (by linarith : (0 : ℝ) ≤ G),
        mul_nonneg (by linarith : (0 : ℝ) ≤ G) ho,
      mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2) hh.le]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ G * (d - 3 / 4) * ((h + o) / J) + h / J := add_le_add hsize hKLeJ
    _ = (G * (d - 3 / 4) * (h + o) + h) / J := by ring
    _ ≤ G * (d * (h - o)) / J := div_le_div_of_nonneg_right key hJA.le
    _ = G * (d * (h - o) / J) := by ring

end Arithmetic.BinaryForms

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open APF MvPolynomial
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)

namespace PrimeCharPCond_16

variable {R : Type} [CommRing R]

/-- 用多项式估计证明 ∑ j, ex r j ≤ r ^ 4。 -/
theorem logBound_66 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have hs : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, hs]
  have hshift := Finset.sum_range_succ' (fun i => i) (r ^ 2)
  rw [add_zero] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2), ← hshift]
  have hg := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  simp only [Nat.add_sub_cancel] at hg
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

end PrimeCharPCond_16

end Arithmetic.BinaryForms

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Arithmetic.modularCard

namespace NumFieldMvPolyCond_56
variable {F : Type} [Field F] [NumberField F]

theorem mulLeAdd_3 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold varLocalHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _)
        (by positivity))

theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : varLocalHeight (-x) = varLocalHeight x := by
  unfold varLocalHeight house
  push_cast
  rw [map_neg, norm_neg]

theorem arithmeticEqLog (n : ℤ) : varLocalHeight (n : 𝓞 F) = intHt n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold varLocalHeight intHt
  rw [h, house_intCast, Int.cast_abs]

theorem endAux_5 : varLocalHeight (1 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog (F := F) 1
  push_cast at h
  rw [h]
  simp [intHt]

theorem valueEqZero_33 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog (F := F) 0
  push_cast at h
  rw [h]
  simp [intHt]

/-- 给出 varLocalHeight (x ^ n) 的上界。 -/
theorem powLeMul (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  induction n with
  | zero => simp [endAux_5]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [mulLeAdd_3 (x ^ n) x]

end NumFieldMvPolyCond_56

end Arithmetic.BinaryForms

end

end

section

noncomputable section
namespace Arithmetic.BinaryForms

open APF Polynomial

namespace PrimeMvPolyCond_16

section SubgroupCoreConditionCondition

variable {R : Type} [CommRing R] {q : ℕ}

theorem addEqQ_3 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (h : G.coeff d ≠ 0) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG h

theorem dEqE_3 {d e : Fin 2 →₀ ℕ} (hde : d 0 + d 1 = e 0 + e 1) (h1 : d 1 = e 1) :
    d = e := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; omega
  · simpa using h1

theorem supportEq_12 (G : MvPolynomial (Fin 2) R) :
    polynomialAux_7 G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * X ^ d 1 := by
  simp [polynomialAux_7, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
    Polynomial.algebraMap_eq]

theorem coeffEq_181 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 = q) : (polynomialAux_7 G).coeff (d 1) = G.coeff d := by
  rw [supportEq_12, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b hb hbdAux
    by_cases h1 : d 1 = b 1
    · exact absurd (dEqE_3 (by rw [addEqQ_3 hG
        (MvPolynomial.mem_support_iff.1 hb), hd]) h1.symm) hbdAux
    · simp [h1]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem coeffEqZero_32 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) {j : ℕ}
    (hj : q < j) : (polynomialAux_7 G).coeff j = 0 := by
  rw [supportEq_12, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := addEqQ_3 hG (MvPolynomial.mem_support_iff.1 hb)
  have hNeA : j ≠ b 1 := by omega
  simp [coeff_C_mul, coeff_X_pow, hNeA]

theorem coeffEqRangeCoeff {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (polynomialAux_7 G).coeff q = rangeCoeff G 0 1 := by
  have h := coeffEq_181 hG (Finsupp.single 1 q) (by simp)
  simp only [Finsupp.single_eq_same] at h
  rw [h, rangeCoeff, MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro b hb hbdAux
    have hsum := addEqQ_3 hG (MvPolynomial.mem_support_iff.1 hb)
    have h0 : b 0 ≠ 0 := fun h0 => hbdAux (dEqE_3 (by simp; omega) (by simp; omega))
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem gEqH_4 {G H : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (hH : H.IsHomogeneous q) (h : polynomialAux_7 G = polynomialAux_7 H) : G = H := by
  ext d
  by_cases hd : d 0 + d 1 = q
  · rw [← coeffEq_181 hG d hd, ← coeffEq_181 hH d hd, h]
  · have hG0Aux : G.coeff d = 0 := by
      by_contra h'; exact hd (addEqQ_3 hG h')
    have hH0 : H.coeff d = 0 := by
      by_contra h'; exact hd (addEqQ_3 hH h')
    rw [hG0Aux, hH0]

theorem natDegreeEqQ_2 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (h : rangeCoeff G 0 1 ≠ 0) : (polynomialAux_7 G).natDegree = q := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [coeffEqRangeCoeff hG])
  exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => coeffEqZero_32 hG hN

theorem mvPolyIsHomog_23 (c : R) (θ : Fin q → R) :
    (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R).IsHomogeneous q := by
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun v => (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0 : MvPolynomial (Fin 2) R))
    (fun _ => 1) fun v _ => (MvPolynomial.isHomogeneous_X R 1).sub
      (MvPolynomial.isHomogeneous_C_mul_X (θ v) 0)
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul hp

theorem mvPolyEqPoly_11 (c : R) (θ : Fin q → R) :
    polynomialAux_7 (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C
        (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R) = Polynomial.C c * ∏ v, (X - Polynomial.C (θ v)) := by
  simp [polynomialAux_7, map_prod, Polynomial.algebraMap_eq]

end SubgroupCoreConditionCondition

section Witt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem idealIffCoeff_2 (z : WittVector p k) :
    z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_zero]
  · intro h
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
    cases m with
    | zero => simp at h; exact absurd h hb
    | succ m => exact (dvd_pow_self _ (Nat.succ_ne_zero m)).mul_right _

/-- 选取 ρ 使 f.eval ρ = 0。 -/
theorem evalEqCoeff_3 (f : (WittVector p k)[X]) (hf : IsUnit f.leadingCoeff) (a : k)
    (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := WittVector.isAdicCompleteIdealSpanP (p := p) (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : (WittVector p k)[X]) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, eval_map, eval₂_hom]
  obtain ⟨u, hu⟩ := hf
  have hmonAux : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k)) * f.map
          WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, hTsupportEqBallSubsetBall⟩ := HenselianRing.is_henselian _ hmonAux (WittVector.teichmuller p a) (by
      rw [idealIffCoeff_2, c0, WittVector.teichmuller_coeff_zero, hgm, eval_mul, eval_C, ha,
          mul_zero])
    (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← derivative_map, hgm, derivative_C_mul, eval_mul,
        eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [eval_mul, eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (idealIffCoeff_2 p _).1 hTsupportEqBallSubsetBall
    have hs : (ρ - WittVector.teichmuller p a).coeff 0 = ρ.coeff 0 - a := by
      rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero]
    rw [hs, sub_eq_zero] at e
    exact e

end Witt

end PrimeMvPolyCond_16

open PrimeMvPolyCond_16

/-- 逐点验证条件 PrimeMvPolyCond_16。 -/
theorem hfdefWittVector : PrimeMvPolyCond_16 := by
  intro p _ q G _ hG hg wittVectorSubfield_16 u w hΔ hrel
  classical
  set f := polynomialAux_7 G with hfdefImpl
  set φ : WittVector p (ResGeo.PFC p) →+* ResGeo.PFC p := WittVector.constantCoeff
  have hg0 : rangeCoeff G 0 1 ≠ 0 := hg.ne_zero
  have hdegAux : f.natDegree = q := natDegreeEqQ_2 hG hg0
  have hlead : f.leadingCoeff = rangeCoeff G 0 1 := by
    rw [leadingCoeff, hdegAux, hfdefImpl, coeffEqRangeCoeff hG]
  have rEqZero : f ≠ 0 := fun h => hg0 (by rw [← hlead, h, leadingCoeff_zero])
  set fb := f.map φ with hfb
  have hφg : φ (rangeCoeff G 0 1) ≠ 0 := (hg.map φ).ne_zero
  have hMapRingHomEqNatDegree_2 : fb.natDegree = q := by
    rw [hfb, natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [hlead]), hdegAux]
  have hc : φ wittVectorSubfield_16 ≠ 0 := (hΔ.map φ).ne_zero
  have hEq34 : u.map φ * fb + w.map φ * fb.derivative = Polynomial.C (φ wittVectorSubfield_16) := by
    rw [hfb, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hrel,
      Polynomial.map_C]
  have hsep : fb.Separable := by
    refine ⟨Polynomial.C (φ wittVectorSubfield_16)⁻¹ * u.map φ, Polynomial.C (φ wittVectorSubfield_16)⁻¹ * w.map φ, ?_⟩
    calc Polynomial.C (φ wittVectorSubfield_16)⁻¹ * u.map φ * fb + Polynomial.C (φ wittVectorSubfield_16)⁻¹ * w.map φ * fb.derivative
        = Polynomial.C (φ wittVectorSubfield_16)⁻¹ * (u.map φ * fb + w.map φ * fb.derivative) := by ring
      _ = 1 := by rw [hEq34, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have hcard : fb.roots.card = q := by
    have := IsAlgClosed.card_aroots_eq_natDegree (A := ResGeo.PFC p) (B := ResGeo.PFC p)
        (p := fb)
    simpa [aroots, hMapRingHomEqNatDegree_2] using this
  set s := fb.roots.toFinset
  have hs : Fintype.card s = q := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard]
  set e := Fintype.equivFinOfCardEq hs
  set a : Fin q → ResGeo.PFC p := fun v => (e.symm v : ResGeo.PFC p)
  have ha : Function.Injective a := fun v v' h => e.symm.injective (Subtype.ext h)
  have hFbDistinct : fb ≠ 0 := fun h => by simp [h] at hMapRingHomEqNatDegree_2; omega
  have oneLeExpExp : ∀ v, fb.eval (a v) = 0 := fun v =>
    ((mem_roots hFbDistinct).1 (Multiset.mem_toFinset.1 (e.symm v).2))
  have hderAux : ∀ v, fb.derivative.eval (a v) ≠ 0 := by
    intro v h
    have := congrArg (eval (a v)) hEq34
    simp only [eval_add, eval_mul, oneLeExpExp v, h, mul_zero, add_zero, eval_C] at this
    exact hc this.symm
  have hL : ∀ v, ∃ ρ : WittVector p (ResGeo.PFC p), f.eval ρ = 0 ∧ ρ.coeff 0 = a v := fun v =>
    evalEqCoeff_3 p f (by rw [hlead]; exact hg) (a v) (oneLeExpExp v) (hderAux v)
  choose θ hToNNRealEqNNReal resAux_20 using hL
  have hValuePos_26 : (fun v => (θ v).coeff 0) = a := funext resAux_20
  have hInjectiveEq_29 : Function.Injective θ := fun v v' h => ha (by rw [← resAux_20, ← resAux_20, h])
  refine ⟨θ, by rw [hValuePos_26]; exact ha, ?_⟩
  have hnd : (Finset.univ.val.map θ).Nodup := Multiset.Nodup.map hInjectiveEq_29 Finset.univ.nodup
  have hle : Finset.univ.val.map θ ≤ f.roots := (Multiset.le_iff_subset hnd).2 fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots rEqZero).2 (hToNNRealEqNNReal v)
  have hUnivEq_19 : (Finset.univ.val.map θ).card = q := by simp
  have hroots : Finset.univ.val.map θ = f.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [hUnivEq_19, ← hdegAux]; exact card_roots' f)
  have hfac : f = Polynomial.C (rangeCoeff G 0 1) * ∏ v, (X - Polynomial.C (θ v)) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f) (by rw [← hroots, hUnivEq_19, hdegAux])
    rw [← hroots, Multiset.map_map, hlead] at this
    rw [Finset.prod_eq_multiset_prod]
    exact this.symm
  refine gEqH_4 hG (mvPolyIsHomog_23 _ θ) ?_
  rw [mvPolyEqPoly_11, ← hfdefImpl]
  exact hfac

end Arithmetic.BinaryForms

end

end
end

/- P.M57476 -/
section
section

noncomputable section
namespace Arithmetic.BinaryForms
open Arithmetic.modularCard

/-- 清除分母后证明商的比较关系。 -/
private theorem addBound_416 {T q s u r l K' h o A N : ℝ} (hT : 8 ≤ T) (hq : 3 ≤ q) (hs : 0 ≤ s)
    (hu : 1 ≤ u)
    (hr : r = 6 * q * u) (hl : l = 6 * u * (q + 1) * (s + 1)) (hK : 4 * q ≤ K') (hh : 0 < h)
    (ho : 0 ≤ o)
    (hOLeH : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h) (hA : A ≤ q * h + o)
    (hN : N ≤ (q - 2 - 1 / u) * h) :
    (K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o)
        - T * ((r - 1) * l - (s + 1) * r) / r * (q * h - A + o) + h ≤
      T * (l - (2 * s + 1)) * (K' * (h - o) + (1 - 2 / r) * A - N - o) := by
  have hu0 : 0 < u := by linarith
  replace hK : 12 ≤ K' := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2Aux : 2 ≤ r := by rw [hr]; nlinarith
  have h4 : 4 ≤ u * (q + 1) := by nlinarith
  have hPowEqPowLePowRight_48 : 24 * (s + 1) ≤ l := by
    rw [hl]; nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ s + 1)]
  have hT0Aux : 0 ≤ T := by linarith
  set G := T * (l - (2 * s + 1)) with hG
  have hG0Aux : 0 ≤ G := mul_nonneg hT0Aux (by linarith)
  set c := T * s + T * (l - 4 * s - 2) / r with hc
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg hT0Aux hs)
      (div_nonneg (mul_nonneg hT0Aux (by linarith)) hr0.le)
  have hA' : c * A ≤ c * (q * h + o) := mul_le_mul_of_nonneg_left hA hc0
  have hN' : G * N ≤ G * ((q - 2 - 1 / u) * h) := mul_le_mul_of_nonneg_left hN hG0Aux
  have h3 : G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o =
      G * (2 + 2 / (3 * u)) * h - 2 * G * o / r := by
    rw [hr]; field_simp; ring
  have h5 : G * (2 / (3 * u)) = T * (4 * (q + 1) * (s + 1)) - T * (2 * (2 * s + 1)) / (3 * u) := by
    rw [hG, hl]; field_simp; ring
  have h6Aux : T * (2 * (2 * s + 1)) / (3 * u) ≤ T * (2 * (2 * s + 1)) / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h7 : 13 * T ≤ G * (2 + 2 / (3 * u)) - 2 * T * (l + s) := by
    have e : G * (2 + 2 / (3 * u)) = 2 * G + G * (2 / (3 * u)) := by ring
    rw [e, h5, hG]
    nlinarith [mul_nonneg (mul_nonneg hT0Aux (by linarith : (0:ℝ) ≤ q - 3))
        (by linarith : (0:ℝ) ≤ s + 1),
      mul_nonneg hT0Aux hs]
  have h8Aux : 13 * T * h ≤ (G * (2 + 2 / (3 * u)) - 2 * T * (l + s)) * h :=
    mul_le_mul_of_nonneg_right h7 hh.le
  have h9Aux : 2 * G * o / r ≤ G * o := by
    rw [div_le_iff₀ hr0]; nlinarith [mul_nonneg hG0Aux ho]
  have h10Aux : 2 * T * (l + s) * o ≤ 3 * G * o := by
    apply mul_le_mul_of_nonneg_right _ ho; rw [hG]; nlinarith
  have h11Aux : 12 * G * o ≤ K' * G * o := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hG0Aux) ho
  have e : G * (K' * (h - o) + (1 - 2 / r) * A - N - o) -
      ((K' * G + 2 * T * (l + s)) * (h + o)
        - (T * (l - (s + 1)) - T * l / r) * (q * h - A + o) + h) =
      (c * (q * h + o) - c * A) + (G * ((q - 2 - 1 / u) * h) - G * N) +
      (G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o) - 2 * K' * G * o
        - 2 * T * (l + s) * (h + o) - h := by
    rw [hc, hG]; ring
  have hgr : T * ((r - 1) * l - (s + 1) * r) / r = T * (l - (s + 1)) - T * l / r := by
    field_simp; ring
  rw [hgr]
  rw [h3] at e
  have intermediateFieldAux_131 : 8 * h ≤ T * h := mul_le_mul_of_nonneg_right hT hh.le
  linarith

private theorem addNonneg_6 {K D g q h o A : ℝ} (hg : 0 ≤ g)
    (hToNatEq : g * (q * h + o) ≤ K * (h + o))
    (hD : 0 ≤ D) (hAddNonneg_2 : 0 ≤ h + o) (hA0Aux : 0 ≤ A) :
    0 ≤ (K + D) * (h + o) - g * (q * h - A + o) := by
  have h1 : g * (q * h - A + o) ≤ g * (q * h + o) := mul_le_mul_of_nonneg_left (by linarith) hg
  nlinarith [mul_nonneg hD hAddNonneg_2]

private theorem maxCandidateOrderNonnegLocal57476 {q r : ℕ} {h o A J : ℝ} (w : IhCases r → ℝ) (hq : 2 ≤ q)
    (hr : 0 < r)
    (hJA : 0 < J) (ho : 0 ≤ o) : maxBeta q r (betaAux q r h o A J w) = (h + o) / J := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e1 : betaAux q r h o A J w IhCases.polynomialMvPoly_4 = (h + o) / J := by simp [betaAux]
  have e2 : betaAux q r h o A J w IhCases.valuationEqSubring = (h + o) / J := by simp [betaAux]
  have e3A : betaAux q r h o A J w IhCases.beta = (q * h - A + o) / (r * J) := by simp [betaAux]
  have e4 : betaAux q r h o A J w IhCases.sEval = (A + o) / J := by simp [betaAux]
  have hb : ((r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J) / q ≤ (h + o) / J := by
    rw [show (r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J = (q * h + 2 * o) / J by
      field_simp; ring]
    rw [div_div, div_le_div_iff₀ (by positivity) hJA]
    nlinarith [mul_nonneg ho hJA.le]
  rw [maxBeta, e1, e2, e3A, e4, max_eq_left hb, max_self]

/-- 清除分母后证明条件 MaxCandidateOrderInlCond。 -/
theorem maxCandidateOrderUnfold_2 : MaxCandidateOrderInlCond := by
  intro d q t s m κ h o A N w hd hq hh ho hOLeH hA0Aux hA hN
  have hr0 : 0 < maxCandidateOrder q t := by unfold maxCandidateOrder; positivity
  have hr2Aux : 2 ≤ maxCandidateOrder q t := by unfold maxCandidateOrder; nlinarith
  have hOneBd36 : 6 * (s + 1) ≤ cardMaxCandidateOrder s q t := by
    have : 6 * 1 * 1 * (s + 1) ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega
    unfold cardMaxCandidateOrder; omega
  have hslAux : 2 * s + 1 ≤ cardMaxCandidateOrder s q t := by omega
  have hrlImpl : (s + 1) * maxCandidateOrder q t ≤ (maxCandidateOrder q t - 1) * cardMaxCandidateOrder s q t := by
    calc (s + 1) * maxCandidateOrder q t ≤ cardMaxCandidateOrder s q t := by
          unfold maxCandidateOrder cardMaxCandidateOrder
          calc (s + 1) * (6 * q * (t + 1)) = 6 * (t + 1) * q * (s + 1) := by ring
            _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr; omega
      _ ≤ (maxCandidateOrder q t - 1) * cardMaxCandidateOrder s q t := Nat.le_mul_of_pos_left _ (by omega)
  have hP : 4 * q ≤ submodMaxBeta_2 q m := by unfold submodMaxBeta_2; nlinarith
  have hk : 10 * (2 * submodMaxBeta_2 q m + 9 * d * q) ≤ arithmeticAbelianHeights_8 s m κ d q t := by
    have hDLtQ : 1 ≤ d * q := by nlinarith
    have h1 : 100 * d * q * submodMaxBeta_2 q m ≤ arithmeticAbelianHeights_8 s m κ d q t := by
      unfold arithmeticAbelianHeights_8 cardAux
      calc 100 * d * q * submodMaxBeta_2 q m = 100 * d * q * 1 * (submodMaxBeta_2 q m + 0 + 0 + 0) := by ring
        _ ≤ _ := by gcongr <;> first | exact Nat.one_le_pow _ _ hr0 | exact Nat.zero_le _
    nlinarith [Nat.mul_le_mul hDLtQ (show 12 ≤ submodMaxBeta_2 q m by omega)]
  set l := cardMaxCandidateOrder s q t with hl
  set T : ℝ := (sm26 m : ℝ) with hT
  set K' : ℝ := (submodMaxBeta_2 q m : ℝ) with hK'
  have hderivPowAt : 8 ≤ T := by rw [hT, sm26]; push_cast; nlinarith
                               [sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrR : (maxCandidateOrder q t : ℝ) = 6 * q * ((t : ℝ) + 1) := by rw [maxCandidateOrder]; push_cast; ring
  have logAux_159 : (l : ℝ) = 6 * ((t : ℝ) + 1) * (q + 1) * (s + 1) := by
    rw [hl, cardMaxCandidateOrder]; push_cast; ring
  have hG : (submodAux_77 s l m : ℝ) = T * (l - (2 * s + 1)) := by
    rw [submodAux_77, Nat.cast_mul, Nat.cast_sub hslAux]; push_cast; ring
  have hg : (submodAux_99 (maxCandidateOrder q t) s l m : ℝ) =
      T * ((maxCandidateOrder q t - 1) * l - (s + 1) * maxCandidateOrder q t) := by
    rw [submodAux_99, Nat.cast_mul, Nat.cast_sub hrlImpl, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ maxCandidateOrder q t)]
    push_cast; ring
  have hK : (submodMaxBeta q s l m : ℝ) = K' * (T * (l - (2 * s + 1))) := by rw [submodMaxBeta, Nat.cast_mul, hG]
  have hD : (totalDegreeNatDegree s l m : ℝ) = 2 * T * (l + s) := by rw [totalDegreeNatDegree]; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < maxCandidateOrder q t := by exact_mod_cast hr0
  have hJA : 0 < arithmeticAux_25 d q m h := by unfold arithmeticAux_25; positivity
  have hW := maxCandidateOrderNonnegLocal57476 (h := h) (A := A) w (by omega : 2 ≤ q) hr0 hJA ho
  have hS : stageDegreeBound d q (maxCandidateOrder q t) s l m κ
      (betaAux q (maxCandidateOrder q t) h o A (arithmeticAux_25 d q m h) w) 0 =
      d / arithmeticAux_25 d q m h * ((submodMaxBeta q s l m + totalDegreeNatDegree s l m) * (h + o)
        - submodAux_99 (maxCandidateOrder q t) s l m / (maxCandidateOrder q t : ℝ) * (q * h - A + o)) := by
    rw [stageDegreeBound, hW]; simp only [betaAux]; simp
    field_simp
  have hltAux : (l : ℝ) ≤ 4 * (l - (2 * s + 1)) := by
    have : ((6 * (s + 1) : ℕ) : ℝ) ≤ l := by exact_mod_cast hOneBd36
    push_cast at this; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hT0Aux : (0 : ℝ) ≤ T := by linarith
  have hG0Aux : 0 ≤ T * ((l : ℝ) - (2 * s + 1)) := mul_nonneg hT0Aux (by linarith)
  have hP' : 4 * (q : ℝ) ≤ K' := by rw [hK']; exact_mod_cast hP
  have hgl : (submodAux_99 (maxCandidateOrder q t) s l m : ℝ) / maxCandidateOrder q t ≤ T * l := by
    rw [div_le_iff₀ hr']
    have : submodAux_99 (maxCandidateOrder q t) s l m ≤ sm26 m * (l * maxCandidateOrder q t) := by
      unfold submodAux_99
      exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
          (by rw [Nat.mul_comm l]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    have : (submodAux_99 (maxCandidateOrder q t) s l m : ℝ) ≤ sm26 m * (l * maxCandidateOrder q t) := by exact_mod_cast this
    rw [hT]; linarith
  have hAddEq_138 : 0 ≤ (q : ℝ) * h + o := by positivity
  have hX : 0 ≤ ((submodMaxBeta q s l m : ℝ) + totalDegreeNatDegree s l m) * (h + o)
      - submodAux_99 (maxCandidateOrder q t) s l m / (maxCandidateOrder q t : ℝ) * (q * h - A + o) := by
    apply addNonneg_6 (by positivity) _ (by positivity) (by positivity) hA0Aux
    rw [hK]
    have e1 := mul_le_mul_of_nonneg_right hgl hAddEq_138
    have e2 := mul_le_mul_of_nonneg_right hltAux hT0Aux
    have e3A := mul_le_mul_of_nonneg_right hP' (mul_nonneg hG0Aux hh.le)
    have e4 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ K' by linarith) (mul_nonneg hG0Aux ho)
    have e5 := mul_le_mul_of_nonneg_right e2 hAddEq_138
    linarith only [e1, e3A, e4, e5]
  refine ⟨by rw [hS]; exact mul_nonneg (by positivity) hX, ?_⟩
  have hValueEqZero_15 : (10 * (2 * K' + 9 * d * q) : ℝ) ≤ arithmeticAbelianHeights_8 s m κ d q t := by
    rw [hK']; exact_mod_cast hk
  have hPowEqOneLePow_4 : 1 / (arithmeticAbelianHeights_8 s m κ d q t : ℝ) ≤ d / arithmeticAux_25 d q m h * h := by
    rw [show (d : ℝ) / arithmeticAux_25 d q m h * h = 1 / (10 * (2 * K' + 9 * d * q)) by
      unfold arithmeticAux_25; rw [hK']; field_simp]
    exact one_div_le_one_div_of_le (by positivity) hValueEqZero_15
  have hAddEqBy_68 : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h := by
    rw [hK] at hOLeH; linarith only [hOLeH, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) ho]
  have key := addBound_416 (u := (t : ℝ) + 1) hderivPowAt hq' hs0
      (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    hrR logAux_159 hP' hh ho hAddEqBy_68 hA hN
  have hDMemJ : 0 ≤ (d : ℝ) / arithmeticAux_25 d q m h := by positivity
  have keyA := mul_le_mul_of_nonneg_left key hDMemJ
  rw [hS, hK, hD, hG, hg]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ (d : ℝ) / arithmeticAux_25 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((maxCandidateOrder q t - 1) * l - (s + 1) * maxCandidateOrder q t) / maxCandidateOrder q t * (q * h - A + o)) +
          d / arithmeticAux_25 d q m h * h := by gcongr
    _ = (d : ℝ) / arithmeticAux_25 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((maxCandidateOrder q t - 1) * l - (s + 1) * maxCandidateOrder q t) / maxCandidateOrder q t *
              (q * h - A + o) + h) := by ring
    _ ≤ _ := keyA
    _ = _ := by ring

end Arithmetic.BinaryForms
end
end
end

/- P.M17004 -/
section
section

namespace Arithmetic.BinaryForms

namespace CardMaxCandidateOrderCond

theorem addBound_404 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  nlinarith

theorem addBound_261 {d q s l m κ j : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hj : j ≤ d + 1) :
    submodMaxBeta_3 d q s l m κ j ≤ submodMaxBeta q s l m + submodMaxBeta_3 d q s l m κ (d + 1) := by
  cases j with
  | zero =>
    have h : submodAux_77 s l m ≤ submodMaxBeta_2 q m * submodAux_77 s l m :=
      Nat.le_mul_of_pos_left _ (by unfold submodMaxBeta_2; positivity)
    simp only [submodMaxBeta_3, submodMaxBeta]
    omega
  | succ i =>
    have h : (8 * d) ^ (i + 1) ≤ (8 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) hj
    simp only [submodMaxBeta_3]
    exact le_add_left (Nat.mul_le_mul_right _ h)

theorem mulLeAdd_42 {d q s l m κ : ℕ} (hd : 1 ≤ d) : 8 * d ≤ submodMaxBeta_3 d q s l m κ (d + 1) := by
  have h₁ : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have h₂ : 1 ≤ submodMaxBeta_5 q s l m κ := by unfold submodMaxBeta_5; omega
  simp only [submodMaxBeta_3]
  calc 8 * d ≤ (8 * d) ^ (d + 1) := h₁
    _ ≤ (8 * d) ^ (d + 1) * submodMaxBeta_5 q s l m κ := Nat.le_mul_of_pos_right _ h₂

end CardMaxCandidateOrderCond

open CardMaxCandidateOrderCond in
/-- 逐步推得条件 CardMaxCandidateOrderCond。 -/
theorem maxCandidateOrderUnfold : CardMaxCandidateOrderCond := by
  intro s m κ d q t hd hq
  have hr : 18 ≤ maxCandidateOrder q t := by unfold maxCandidateOrder; nlinarith
  have hl : 5 * s + 2 ≤ cardMaxCandidateOrder s q t := by
    have h : 5 ≤ 6 * (t + 1) * (q + 1) := by nlinarith
    have h' := Nat.mul_le_mul_right (s + 1) h
    unfold cardMaxCandidateOrder
    omega
  have hK : 12 ≤ submodMaxBeta_2 q m := by unfold submodMaxBeta_2; nlinarith
  have hlast := mulLeAdd_42 (q := q) (s := s) (l := cardMaxCandidateOrder s q t) (m := m) (κ := κ) hd
  have hC : arithmeticAbelianHeights_8 s m κ d q t = 100 * d * q * maxCandidateOrder q t ^ 4 *
      (submodMaxBeta_2 q m + submodMaxBeta_4 s (cardMaxCandidateOrder s q t) m + submodMaxBeta q s (cardMaxCandidateOrder s q t) m +
        submodMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ (d + 1)) := rfl
  -- 用 r 代表上式，随后只需处理这个新变量。
  generalize maxCandidateOrder q t = r at hr hC ⊢
  generalize cardMaxCandidateOrder s q t = l at hl hC hlast ⊢
  generalize hS : submodMaxBeta_2 q m + submodMaxBeta_4 s l m + submodMaxBeta q s l m + submodMaxBeta_3 d q s l m κ
      (d + 1) = S at hC
  have hSK : submodMaxBeta_2 q m + submodMaxBeta_3 d q s l m κ (d + 1) ≤ S := by omega
  have hMvPolyEq_18 : ∀ j ≤ d, submodMaxBeta_3 d q s l m κ j ≤ S := fun j hj => by
    have := addBound_261 (s := s) (l := l) (m := m) (κ := κ) (by omega : 1 ≤ q) hd
        (by omega : j ≤ d + 1)
    omega
  have hr4 : r ^ 2 + 10 ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by omega : 0 ≤ 18) hr 2]
  generalize hR : r ^ 4 = R at hC hr4 ⊢
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  have hDLtQ : 1 ≤ d * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hMulLeM : 1 ≤ q * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hP : 100 * R ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * R * (d * q) by ring]; exact Nat.le_mul_of_pos_right _ hDLtQ
  have hNatDegreeLeN : 100 * d ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * d * (q * R) by ring]; exact Nat.le_mul_of_pos_right _ hMulLeM
  have realAux_31 : 100 * d * q ≤ 100 * d * q * R := Nat.le_mul_of_pos_right _ hR1
  have err14 : 100 * d * q * R ≤ arithmeticAbelianHeights_8 s m κ d q t := by
    rw [hC]; exact Nat.le_mul_of_pos_right _ hS1
  have hSC : S ≤ arithmeticAbelianHeights_8 s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  refine ⟨fun j hj => (hMvPolyEq_18 j hj).trans hSC, ?_, by omega, by omega, ?_, ?_, by omega, hl, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · have : m + 1 ≤ submodMaxBeta_2 q m := by unfold submodMaxBeta_2; nlinarith
    omega
  · have h := addBound_404 (a := 100 * d * q * R) (b := S) (by nlinarith) hS1
    rw [← hC] at h
    nlinarith
  · have h : 100 * d * q * R * (submodMaxBeta_2 q m + 8 * d) ≤ arithmeticAbelianHeights_8 s m κ d q t := by
      rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith
end Arithmetic.BinaryForms
end
end

/- P.M42504 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)

def logAux_25 (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * finrankExp F)

def logFinrank_3 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + logRootDiscr F

def evalInl {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : ArithAllDegreesFormCarrier r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (mvPolyAux_46 j G)

def NumFieldLogCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ logRootDiscr F ∧ 2 ≤
    finrankExp F ∧
  logAux_25 F ≤ 2 * logFinrank_3 F ∧ 1 ≤ logFinrank_3 F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤
      (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def NumFieldNormFinrankCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ logNorm x ∧ logNorm x ≤ varLocalHeight x ∧ logNorm (x * y) = logNorm x + logNorm y ∧
  (∀ k : ℕ, logNorm (x ^ k) = k * logNorm x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm x

def NumFieldLogCond_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ logFinrank_7 q r F H

def NumFieldInfinitePlaceCond_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) ≤
        max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * logAux_25 F

def NumFieldLogCond_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ varLocalHeight s₀ ≤ 2 * logAux_25 F ∧
    r * varLocalHeight β ≤ varLocalHeight y - logNorm y + r * logAux_25 F ∧ varLocalHeight (y * ζ ^ r) ≤ logNorm y + 2 * r * logAux_25 F

def NumFieldLogCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y =
      (∏ j, u j ^ ex r j) * y' ∧
    varLocalHeight n₀ ≤ (r ^ 4 + 1) * logAux_25 F ∧ varLocalHeight y' ≤ varLocalHeight y + (r ^ 4 + 1) * logAux_25 F ∧
    (∀ j, varLocalHeight (u j) ≤ logNorm y + logAux_25 F) ∧ varLocalHeight (∏ j, u j ^ (ex r j - 1)) ≤
        logNorm y + r ^ 4 * logAux_25 F ∧
    (1 - 2 / (r : ℝ)) * logNorm y - Arithmetic.F.uniqueFactorMonoidAux (Ideal.span {y}) / finrank ℚ F ≤
      logNorm (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def NumFieldInfinitePlaceCond_15 : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β =
    s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    varLocalHeight ζ' ≤ varLocalHeight φ + logAux_25 F ∧ varLocalHeight ρ' ≤ varLocalHeight β + varLocalHeight s₀ + logAux_25 F

def NumFieldInfinitePlaceCond_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logAux_25 F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ varLocalHeight M ≤ 2 * logAux_25 F ∧ varLocalHeight t' ≤ varLocalHeight x + logAux_25 F ∧
    varLocalHeight s' ≤ varLocalHeight y + 3 * logAux_25 F

def NumFieldMvPolyCond_66 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (mvPolyAux_46 j G) ≠ 0 ∧ eval ![x, y] (mvPolyAux_46 j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      AbcStatement.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    varLocalHeight x ≤ AbcStatement.ht ((a : F) / b) + logAux_25 F + Real.log (finrank ℚ F + q + 1) ∧
    varLocalHeight y ≤ AbcStatement.ht ((a : F) / b) + logAux_25 F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logAux_25 F ∧
    varLocalHeight (eval ![x, y] (mvPolyAux_46 j G)) ≤ H + Real.log (q + 1) + q *
             (AbcStatement.ht ((a : F) / b) + logAux_25 F) ∧
    Arithmetic.F.uniqueFactorMonoidAux (Ideal.span {eval ![x, y] (mvPolyAux_46 j G)}) / finrank ℚ F ≤
        heightOneSpectrumIntVal_2 q G a b + logAux_25 F ∧
    ∀ i, varLocalHeight ((mvPolyAux_46 j G).coeff i) ≤ H + q * Real.log
        (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

/-- 将 rel、shift 等组织成一组数据。 -/
structure NumFieldMvPolyRelInfinite {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (H h N : ℝ)
    (j : ℕ) (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvPolyAux_33 r K (mvPolyAux_46 j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (mvPolyAux_46 j G) ≠ 0
  iffBasicOpen : evalInl j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, varLocalHeight ((mvPolyAux_46 j G).coeff i) ≤
      H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : varLocalHeight s₀ ≤ 2 * logAux_25 F ∧ varLocalHeight n₀ ≤ (r ^ 4 + 1) * logAux_25 F ∧ varLocalHeight M ≤ 2 * logAux_25 F
  value : varLocalHeight (evalInl j G z) ≤ H + Real.log (q + 1) + q * (h + logAux_25 F)
  point : varLocalHeight (z (.inl 0)) ≤ h + logAux_25 F + Real.log (finrank ℚ F + q + 1) ∧ varLocalHeight (z (.inl 1)) ≤
      h + logAux_25 F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ logNorm (z (.inl 0))
  unit : r * varLocalHeight (z (.inl 2)) ≤ varLocalHeight (evalInl j G z) - logNorm (evalInl j G z) + r * logAux_25 F ∧
    varLocalHeight (z (.inl 3)) ≤ logNorm (evalInl j G z) + 2 * r * logAux_25 F
  mvP4 : K * logNorm (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * logNorm
      (evalInl j G z) - N - logAux_25 F) ≤
    logNorm (z (.inl 7))
  hInlBound : varLocalHeight (z (.inl 7)) ≤ K * varLocalHeight (z (.inl 0)) + logNorm
      (evalInl j G z) + r ^ 4 * logAux_25 F
  sizes : varLocalHeight (z (.inl 4)) ≤ varLocalHeight (z (.inl 7)) + logAux_25 F ∧ varLocalHeight (z (.inl 5)) ≤
      varLocalHeight (z (.inl 2)) + 3 * logAux_25 F ∧
    varLocalHeight (z (.inl 6)) ≤ varLocalHeight (evalInl j G z) + (r ^ 4 + 1) * logAux_25 F ∧
    varLocalHeight (z (.inl 8)) ≤ varLocalHeight (z (.inl 1)) + 3 * logAux_25 F ∧ varLocalHeight (z (.inl 9)) ≤
             varLocalHeight (z (.inl 0)) + logAux_25 F ∧
    ∀ i, varLocalHeight (z (.inr i)) ≤ logNorm (evalInl j G z) + logAux_25 F

def NumFieldMvPolyCond_75 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    NumFieldMvPolyRelInfinite q r K G H (AbcStatement.ht ((a : F) / b)) (heightOneSpectrumIntVal_2 q G a b) j z s₀ n₀ M

def NumFieldMvPolyCond_60 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H →
      logFinrank_7 q r F H ≤ h →
  NumFieldMvPolyRelInfinite q r K G H h N j z s₀ n₀ M →
  NumFieldMvPolyRelInlData q r K (mvPolyAux_46 j G) h N (logNorm (evalInl j G z)) (logFinrank_7 q r F H) z s₀ n₀ M

end Arithmetic.AllDegreesForm.FpDual.Data

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open Arithmetic.AllDegreesForm

theorem arithmeticAllDegreesForm_38 (hE : NumFieldLogCond_17) (hR : NumFieldMvPolyCond_75) (hF : NumFieldMvPolyCond_60) :
    NumFieldMvPolyCond_14 := by
  intro F _ _ q r K G H a b hr hG hH hc hb hvAux hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb hvAux ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end Arithmetic.AllDegreesForm.FpDual.Data

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.AllDegreesForm

private lemma expStrictBound_8 : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma logStrictBound_5 : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr expStrictBound_8

private lemma logStrictBound_4 : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [expStrictBound_8])

private lemma rkBd28 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma logEq_88 (F : Type) [Field F] [NumberField F] :
    logAux_25 F = Real.log 6 + 2 * Real.log (finrank ℚ F) + logRootDiscr F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [rkBd28 F]
  unfold logAux_25 finrankExp
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

/-- 逐步推得条件 NumFieldLogCond_3。 -/
theorem finrankBoundValueNonneg : NumFieldLogCond_3 := by
  intro F _ _
  have hd := rkBd28 F
  have hL := valueNonneg_11 F
  have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hprodA : 0 ≤ Real.log (finrank ℚ F) * logRootDiscr F := mul_nonneg hLogEqBy hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold finrankExp
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp hL
    nlinarith
  · rw [logEq_88]
    unfold logFinrank_3
    nlinarith [logStrictBound_5]
  · unfold logFinrank_3
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hq1Aux : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by
      nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) hq1Aux.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [logStrictBound_4, mul_nonneg hLogEqBy hlq]

end Arithmetic.AllDegreesForm.FpDual.Data

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm

namespace NumFieldNormFinrankCond

variable {F : Type} [Field F] [NumberField F]

theorem normEqInfinitePlace (x : 𝓞 F) (hx : x ≠ 0) :
    Arithmetic.intHt (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := Arithmetic.F.NormEqProdEmbeddingsHxyTheory.absNormBound x hx
  unfold Arithmetic.intHt
  rw [max_eq_right h1]

theorem logEqFinrank (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm
  rw [normEqInfinitePlace x hx, mul_div_cancel₀ _ hd.ne']

theorem arithmeticEqLog_2 (x : 𝓞 F) (hx : x ≠ 0) :
    logNorm x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold logNorm
  rw [normEqInfinitePlace x hx]

end NumFieldNormFinrankCond

open NumFieldNormFinrankCond in
/-- 改写后证明条件 NumFieldNormFinrankCond。 -/
theorem finrankFinrankPos_5 : NumFieldNormFinrankCond := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (Arithmetic.F.finrankBoundFinrankNonneg F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, logEqFinrank x hx⟩
  · rw [arithmeticEqLog_2 x hx]
    exact div_nonneg hlo hd.le
  · rw [arithmeticEqLog_2 x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [arithmeticEqLog_2 x hx, arithmeticEqLog_2 y hy, arithmeticEqLog_2 (x * y) (mul_ne_zero hx hy), ← add_div,
        map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [arithmeticEqLog_2 x hx, arithmeticEqLog_2 (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow,
        Real.log_pow,
      mul_div_assoc]

end Arithmetic.AllDegreesForm.FpDual.Data

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.AllDegreesForm

namespace NumFieldLogCond_17

private lemma logLePow_66 (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have diffExp : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end NumFieldLogCond_17

/-- 逐步推得条件 NumFieldLogCond_17。 -/
theorem finrankFinrankPos_13 (hC : NumFieldLogCond_3) : NumFieldLogCond_17 := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, diffExp⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hLdNonneg : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤
        q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := NumFieldLogCond_17.logLePow_66 q r hr
  have step1A : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      logFinrank_3 F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold logFinrank_3
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have step2Impl : logFinrank_3 F * (2 + Real.log ((q : ℝ) + 1)) ≤
      logFinrank_3 F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : logFinrank_3 F * (100 * ((q : ℝ) + r) ^ 5) ≤ logFinrank_7 q r F H := by
    unfold logFinrank_7
    rw [show (1 + Real.log (finrank ℚ F) + logRootDiscr F) = logFinrank_3 F from rfl]
    nlinarith
  exact (diffExp q).trans (step1A.trans (step2Impl.trans step3))

end Arithmetic.AllDegreesForm.FpDual.Data

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm

namespace NumFieldInfinitePlaceCond_15
variable {F : Type} [Field F] [NumberField F]

theorem houseBound (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem houseLeR (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem logBound_46 {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : varLocalHeight x ≤ Real.log C + Real.log K := by
  unfold varLocalHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (houseLeR _ (by positivity) h))

theorem logBound_296 (hμ : 2 ≤ finrankExp F) : Real.log (finrankExp F) ≤ logAux_25 F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem mulEq_223 (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem subLeMax (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end NumFieldInfinitePlaceCond_15

open NumFieldInfinitePlaceCond_15 in
/-- 逐步推得条件 NumFieldInfinitePlaceCond_15。 -/
theorem logBoundLeMaxLeft (hR : NumFieldInfinitePlaceCond) (hC : NumFieldLogCond_3) : NumFieldInfinitePlaceCond_15 := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  have diffExp := logBound_296 hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := logBound_46 (x := ζ - c * φ) (by linarith)
        (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((houseBound _ w).trans (le_max_right _ _))
          (by linarith))
    have e : varLocalHeight φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * finrankExp F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (houseBound (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (houseBound (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have hprodA := mulEq_223 w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at hprodA
      have hsub := subLeMax w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [mulEq_223] at hsub
      have hr := hc w
      have filter54 : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have kAux : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have hConstEqZero : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤
          w (φ : F) * (w (s₀ : F) + finrankExp F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr filter54]
      have key2Impl : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + finrankExp F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have prodEqMul : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have maxLeMaxRightMap : finrankExp F * w (β : F) ≤
          finrankExp F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans prodEqMul) (by linarith)
      have modelA : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := logBound_46 (by linarith)
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : varLocalHeight β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : varLocalHeight s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have e3A : logAux_25 F = Real.log (3 * finrankExp F) := rfl
    linarith

end Arithmetic.AllDegreesForm.FpDual.Data

end
end

/- P.M62111 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
open scoped nonZeroDivisors

namespace NumFieldInfinitePlaceCond_14
variable {F : Type} [Field F] [NumberField F]

theorem houseLeR (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem mulLeAdd_45 (w : InfinitePlace F) (a b c : F) : w (a - b * c) ≤ w a + w b * w c := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub, map_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_mul])

theorem logBound_76 (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : varLocalHeight x ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

theorem logBound_375 (x y : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : house (x : F) ≤ B * max 1 (house (y : F))) :
    varLocalHeight x ≤ Real.log B + varLocalHeight y := by
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  calc varLocalHeight x ≤ Real.log (B * max 1 (house (y : F))) :=
        logBound_76 x (one_le_mul_of_one_le_of_one_le hB hy) h
    _ = Real.log B + varLocalHeight y := Real.log_mul (by linarith) (by linarith)

/-- 逐步推得绝对范数的比较关系。 -/
theorem idealNeFractionalIdeal (x y : 𝓞 F) (hx : x ≠ 0) (hμ : 0 < finrankExp F)
    (hN : Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logAux_25 F) :
    ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 ∧
      ((FractionalIdeal.absNorm ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :
          ℚ) : ℝ) ≤
        ∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult := by
  refine ⟨?_, ?_⟩
  · rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    intro h
    have hmem : x ∈ (Ideal.span {x, y} : Ideal (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hmem
    exact hx hmem
  · rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    push_cast
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {x, y}))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc ((Ideal.absNorm (Ideal.span {x, y}) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * logAux_25 F) :=
            (Real.log_le_iff_le_exp hpos).1 hN
        _ = (3 * finrankExp F) ^ finrank ℚ F := by
            rw [logAux_25, ← Real.log_pow, Real.exp_log (by positivity)]

end NumFieldInfinitePlaceCond_14

open NumFieldInfinitePlaceCond_14 in
/-- 逐步推得条件 NumFieldInfinitePlaceCond_14。 -/
theorem hnormFractionalIdeal (hB : NumFieldFractionalIdealCond) (hR : NumFieldInfinitePlaceCond) (hC : NumFieldLogCond_3) :
    NumFieldInfinitePlaceCond_14 := by
  intro F _ _ x y hx hx1 hN
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  obtain ⟨hI0, hnorm⟩ := idealNeFractionalIdeal x y hx (by linarith) hN
  obtain ⟨u, hIntegerEq_2, hu⟩ := hB F _ (fun _ => 3 * finrankExp F) hI0 (fun _ => by positivity) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hIntegerEq_2
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hMI
  obtain ⟨c, hc⟩ := hR F t x hx
  set μ := finrankExp F with fractionalIdeal_5
  have hM : ∀ w : InfinitePlace F, 3 * μ ^ 2 ≤ w (M : F) ∧ w (M : F) ≤ 9 * μ ^ 2 := fun w => by
    have := hu w
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hℓ : logAux_25 F = Real.log (3 * μ) := rfl
  refine ⟨s + c * y, t - c * x, M, by rw [← hst]; ring, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    rintro rfl
    have := (hM w₀).1
    simp only [map_zero] at this
    nlinarith
  · have h9Aux : house (M : F) ≤ (3 * μ) ^ 2 :=
      houseLeR _ (by positivity) fun w => (hM w).2.trans (by nlinarith)
    calc varLocalHeight M ≤ Real.log ((3 * μ) ^ 2) := logBound_76 M (one_le_pow₀ (by linarith)) h9Aux
      _ = 2 * logAux_25 F := by rw [Real.log_pow, hℓ]; norm_num
  · have ht : house (((t - c * x : 𝓞 F)) : F) ≤ (3 * μ) * max 1 (house (x : F)) :=
      houseLeR _ (by positivity) fun w => (hc w).trans (by
        have h1 : w (x : F) ≤ max 1 (house (x : F)) := (houseBound w _).trans (le_max_right _ _)
        have h2 : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)])
    have := logBound_375 (t - c * x) x (by linarith) ht
    rw [hℓ]; linarith
  · have key : ∀ w : InfinitePlace F, w ((s + c * y : 𝓞 F) : F) ≤ 9 * μ ^ 2 + μ * w (y : F) :=
        fun w => by
      have e : ((s + c * y : 𝓞 F) : F) * (x : F) = (M : F) - ((t - c * x : 𝓞 F) : F) * (y : F) := by
        rw [← hst]; push_cast; ring
      have hmul : w (((s + c * y : 𝓞 F) : F) * (x : F)) =
          w ((s + c * y : 𝓞 F) : F) * w (x : F) := by
        simp only [← InfinitePlace.norm_embedding_eq, map_mul]
      have hy0 : 0 ≤ w (y : F) := (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq w _)
      have h1 : w ((s + c * y : 𝓞 F) : F) * w (x : F) ≤ 9 * μ ^ 2 + μ * w (x : F) * w (y : F) := by
        rw [← hmul, e]
        refine (mulLeAdd_45 w _ _ _).trans ?_
        nlinarith [(hM w).2, mul_le_mul_of_nonneg_right (hc w) hy0]
      have hHouse_8 := hx1 w
      rcases le_or_gt (w ((s + c * y : 𝓞 F) : F) - μ * w (y : F)) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left hHouse_8 h.le]
    have hs : house (((s + c * y : 𝓞 F)) : F) ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) := by
      refine houseLeR _ (by positivity) fun w => (key w).trans ?_
      have h1 : w (y : F) ≤ max 1 (house (y : F)) := (houseBound w _).trans (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
      calc 9 * μ ^ 2 + μ * w (y : F) ≤ (9 * μ ^ 2 + μ) * max 1 (house (y : F)) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)]
        _ ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have := logBound_375 (s + c * y) y (one_le_pow₀ (by linarith)) hs
    rw [Real.log_pow, ← hℓ] at this
    push_cast at this
    linarith

end Arithmetic.AllDegreesForm.FpDual.Data

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm

variable {F : Type} [Field F] [NumberField F]

private theorem mvPolyEq_5 {R : Type} [CommRing R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdegAux : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra hNeA
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero hNeA)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdegAux]
  ring

private theorem evalNeZero_23 {R : Type} [CommRing R] [IsDomain R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a)
    (hvAux : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have periodPair : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [periodPair]
  rw [mvPolyEq_5 hG, mvPolyEq_5 hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) hvAux h1.symm

private theorem logBound_46 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B)
    (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    varLocalHeight x ≤ Real.log B := by
  unfold varLocalHeight
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem hBoundAux_4 {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) :
    varLocalHeight x ≤ H := by
  unfold varLocalHeight
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

/-- 用反证法证明条件 NumFieldMvPolyCond_66。 -/
theorem hcoeffHnorm_2 (hB : NumFieldInfinitePlaceCond_10) (hC : NumFieldLogCond_3) (hSC : Arithmetic.BinaryForms.NumFieldMvPolyCond_26)
    (hSA : Arithmetic.BinaryForms.MvPolyIsHomogCond_17) (hSK : Arithmetic.BinaryForms.NumFieldMvPolyCond_27)
    (hV : Arithmetic.BinaryForms.NumFieldMvPolyCond_17)
    (hR : Arithmetic.BinaryForms.NumFieldMvPolyCond_23) (hTS : Arithmetic.BinaryForms.NumFieldMvPolyCond_19)
    (hTsubH : Arithmetic.BinaryForms.NumFieldMvPolyCond_28) : NumFieldMvPolyCond_66 := by
  intro F _ _ q G H a b hG hH hcoeff hb hvAux hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, hOverBd, hnorm⟩ := hB F a b hb
  set h := AbcStatement.ht ((a : F) / b)
  set μ := finrankExp F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have hG0Aux : G ≠ 0 := by rintro rfl; simp at hvAux
  have hMinpolyEq_3 : 0 < μ := by linarith
  have hLog3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogEq_23 : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have hL0Aux : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have listHeightLog : 0 ≤ h := by linarith
  have hLogBound_43 : Real.log (3 * μ * Real.exp h) = logAux_25 F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp listHeightLog]
  have hLogEqBy_182 : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul hMinpolyEq_3.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (hOverBd w).1
  obtain ⟨j, hj, hGj, hwx⟩ := hSC F q G hG0Aux hG a₁ b₁ _ hLogEqBy_182
  obtain ⟨-, hInfinitePlace_24, hInfinitePlace_23, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have hvalAux : eval ![a₁ + j * b₁, b₁] (mvPolyAux_46 j G) = eval ![a₁, b₁] G := hInfinitePlace_24 a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := evalNeZero_23 hG hb₁ hab hvAux
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have hspanA : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have hjR : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have hDPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hCoeffEqHBound : ∀ i, varLocalHeight (G.coeff i) ≤ H := fun i => hBoundAux_4 hH (hcoeff i)
  have finsuppSingle_53 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → varLocalHeight c ≤
      h + logAux_25 F :=
    fun c hc => (logBound_46 hB1 hc).trans hLogBound_43.le |>.trans (by linarith)
  have ha₁ : varLocalHeight a₁ ≤ h + logAux_25 F := finsuppSingle_53 a₁ fun w => (le_max_left _ _).trans (hOverBd w).2
  have hAddEqLeMaxRight : varLocalHeight b₁ ≤ h + logAux_25 F := finsuppSingle_53 b₁ fun w => (le_max_right _ _).trans (hOverBd w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, hAddEqLeMaxRight, ?_,
      ?_, ?_, ?_⟩
  · show Arithmetic.BinaryForms.rangeCoeff (Arithmetic.BinaryForms.mvPDvdEval (j : 𝓞 F) G) 0 1 ≠ 0
    rw [hInfinitePlace_23]
    exact hGj
  · rw [hvalAux]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤
        ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (hOverBd w).2
      have hBBound_6 := (le_max_right _ _).trans (hOverBd w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq,
          InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (logBound_46 (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), hLogBound_43]
    linarith [Real.log_le_log (by positivity) hjR]
  · rw [hspanA]; exact hnorm
  · rw [hvalAux]
    refine (hV F q G H a₁ b₁ hG hH hCoeffEqHBound).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ hAddEqLeMaxRight]
  · have hradAux := hR F q (Arithmetic.BinaryForms.mvPDvdEval (j : 𝓞 F) G) _ _ hb₁
      (show Arithmetic.BinaryForms.rangeCoeff _ _ _ ≠ 0 by rw [hInfinitePlace_24]; exact hv₁)
    rw [hTsubH, hTS F q G a b a₁ b₁ hG hb hb₁ hab, hspanA] at hradAux
    rw [div_le_iff₀ hDPos]
    have : heightOneSpectrumIntVal_2 q G a b = Arithmetic.BinaryForms.heightOneSpectrumIntVal q G a b := rfl
    rw [this]
    exact hradAux.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH hCoeffEqHBound i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hjR (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end Arithmetic.AllDegreesForm.FpDual.Data

end

noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)

private theorem evalEq_286 {R : Type} [CommRing R] {r : ℕ} (z : ArithAllDegreesFormCarrier r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : ArithAllDegreesFormCarrier r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : ArithAllDegreesFormCarrier r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem oneLeProd_5 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F)
    (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

/-- 用多项式估计证明 c ≤ logNorm x。 -/
private theorem cLeNormFinrank (hL : NumFieldNormFinrankCond) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤
        logNorm x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have diffExp : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F,
      w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [diffExp] at key
  nlinarith

/-- 在给定条件下推出 NumFieldMvPolyCond_75。 -/
theorem hcoefHlead : ∀ (_ : NumFieldLogCond_3) (_ : NumFieldNormFinrankCond) (_ : NumFieldMvPolyCond_66) (_ : NumFieldLogCond_6)
    (_ : NumFieldLogCond_4) (_ : NumFieldInfinitePlaceCond_15) (_ : NumFieldInfinitePlaceCond_14), NumFieldMvPolyCond_75 := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH hcoefA hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, hLogLeLx, hLogBound_51, hnorm, hLLeY, hradAux, hSubringClosure⟩ :=
    hP F q G H a b hG hH hcoefA hb hab hh
  set Y := eval ![x, y] (mvPolyAux_46 j G) with hAlgebraMapEqAeval
  obtain ⟨β, ζ, s₀, hMulEq_44, hs₀, hInfinitePlace_25, hPowEqMulBound, hInfinitePlace_26⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, hInfinitePlace_27, hLiouville, hlu, hInfinitePlace_22, hSphereMem, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have finsuppSingle_54 : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have hConstEqZero : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) finsuppSingle_54
  have hPowEq_44 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    oneLeProd_5 x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, hHsplit, hHsplit_2⟩ := hS F β ζ s₀ (x ^ K * ψ) hMulEq_44 hConstEqZero hPowEq_44
  obtain ⟨s', t', M, hrootsAux_8, hM0Aux, hMDivisibility_2, hlt', hAddEq_26⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have hLogEq_8 : AbcStatement.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ logNorm x :=
    cLeNormFinrank hL x hx0 _ fun w => (hw w).2
  have hlφ : logNorm (x ^ K * ψ) = K * logNorm x + logNorm ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) finsuppSingle_54).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have hPowEqBy_193 : varLocalHeight (x ^ K * ψ) ≤ K * varLocalHeight x + varLocalHeight ψ := by
    linarith [(Arithmetic.F.finrankBoundFinrankNonneg F (x ^ K) ψ).1, Arithmetic.F.powLeMul_21 Arithmetic.F.finrankBoundFinrankNonneg x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      iffBasicOpen := hY
      ne := ⟨hs₀, hn₀, hM0Aux, hx0, hConstEqZero⟩
      coeff := hSubringClosure
      const := ⟨hInfinitePlace_25, hInfinitePlace_27, hMDivisibility_2⟩
      value := hLLeY
      point := ⟨hLogLeLx, hLogBound_51, hLogEq_8⟩
      unit := ⟨hPowEqMulBound, hInfinitePlace_26⟩
      mvP4 := ?_
      hInlBound := ?_
      sizes := ⟨hHsplit, (by linarith : varLocalHeight ρ' ≤ varLocalHeight β + 3 * logAux_25 F), hLiouville, hAddEq_26, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [mvPolyAux_33, evalEq_286, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul,
          map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← hAlgebraMapEqAeval]
    · rw [← hMulEq_44]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr hrootsAux_8
  · show K * logNorm x + ((1 - 2 / (r : ℝ)) * logNorm Y - heightOneSpectrumIntVal_2 q G a b - logAux_25 F) ≤
      logNorm (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show varLocalHeight (x ^ K * ψ) ≤ K * varLocalHeight x + logNorm Y + r ^ 4 * logAux_25 F
    linarith

end Arithmetic.AllDegreesForm.FpDual.Data

end
end

/- P.M51874 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.Data
open NumberField Module Arithmetic.modularCard Arithmetic.AllDegreesForm
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
open scoped nonZeroDivisors

namespace NumFieldLogCond_4
variable {F : Type} [Field F] [NumberField F]

theorem logBound_238 (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    varLocalHeight x ≤ Real.log B := by
  have hh : house (x : F) ≤ B := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  exact Real.log_le_log (by positivity) (max_le hB hh)

theorem expBound_26 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (varLocalHeight x) := by
  rw [varLocalHeight, Real.exp_log (by positivity), ← InfinitePlace.norm_embedding_eq]
  exact (Arithmetic.F.NormEqProdEmbeddingsHxyTheory.normLeHouse _ _).trans (le_max_right _ _)

theorem idealLeFinrank (x : 𝓞 F) {B : ℝ} (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ B ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (((Algebra.norm ℤ x : ℤ) : ℚ)) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← h1, Rat.cast_abs, Rat.cast_intCast]
  rw [h3, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
      pow_le_pow_left₀ (by positivity) (h w) _

/-- 选取 u 使 u ≠ 0。 -/
theorem uNeIdeal (hB : NumFieldFractionalIdealCond) (hC : NumFieldLogCond_3) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧
        (∀ w : InfinitePlace F, 1 ≤ w (u : F)) ∧
      varLocalHeight u ≤ logAux_25 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logAux_25 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  have hIdealEqPosOfNeZero_2 : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 hIdealEqPosOfNeZero_2
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 hIdealEqPosOfNeZero_2
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with adicAbvAddLeMax_2
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have ht1Aux : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, hSupportEqBy_2, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
          htd]; simp)
  obtain ⟨u, hIntegerEq_2, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hSupportEqBy_2
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have hupAux : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * finrankExp F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * finrankExp F * t := by nlinarith
  have hLogEq_5 : Real.log (3 * finrankExp F * t) =
      logAux_25 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', adicAbvAddLeMax_2, Real.log_rpow hN, logAux_25]
    ring
  have hspImpl : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hIntegerEq_2
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 hspImpl
  have hubAux : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact hubAux (by rw [hm, Ideal.mul_bot])
  have hMatrixBound_9 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, hw1, hLogEq_5 ▸ logBound_238 u hB1 hupAux, hMatrixBound_9, ?_⟩
  have hnorm := idealLeFinrank u hupAux
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * finrankExp F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * finrankExp F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 hMatrixBound_9) hm'
    _ = finrank ℚ F * logAux_25 F := by rw [Real.log_pow, logAux_25]

omit [NumberField F] in
theorem oneLeProd_3 {ι : Type} [Fintype ι] (w : InfinitePlace F) (u : ι → 𝓞 F) (k : ι → ℕ)
    (h : ∀ j, 1 ≤ w (u j : F)) : 1 ≤ w ((∏ j, u j ^ k j : 𝓞 F) : F) := by
  push_cast
  rw [map_prod]
  exact Finset.one_le_prod₀ fun j _ => by rw [map_pow]; exact one_le_pow₀ (h j)

end NumFieldLogCond_4

open NumFieldLogCond_4 in
/-- 在给定条件下推出 NumFieldLogCond_4。 -/
theorem arithmeticAux_133 : NumFieldFractionalIdealCond → Arithmetic.F.PrimePowerGroupingBound → NumFieldLogCond_3 → NumFieldNormFinrankCond →
    NumFieldLogCond_4 := by
  intro hB hS hC hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hℓ : 0 ≤ logAux_25 F := Real.log_nonneg (by linarith [(hC F).2.1])
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := hS F r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory.mulMemBall (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := by
    intro j hj
    apply hyb
    have h : U j ^ ex r j ∣ Ideal.span {y} :=
      (Finset.dvd_prod_of_mem (fun i => U i ^ ex r i) (Finset.mem_univ j)).trans hdvd
    rw [hj, ← Ideal.zero_eq_bot, zero_pow (by have := hex j; omega), zero_dvd_iff] at h
    rw [h, Ideal.zero_eq_bot]
  have hInfinitePlaceEq_2 : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  have hAlgebraMapBound_8 : ∀ j, 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := fun j =>
    Real.log_nonneg (Nat.one_le_cast.2 (hInfinitePlaceEq_2 j))
  choose u m hu0 hum hw1 hlh hm0 hmdImpl using fun j => uNeIdeal hB hC (U j) (hU j)
  have indepAux_45 : Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ) = finrank ℚ F * logNorm y := by
    rw [← Arithmetic.F.normFinrankEqLog]
    exact (hL F y y hy hy).2.2.2.2
  have hAy : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ finrank ℚ F * logNorm y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) :=
      Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j,
        (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j :=
      Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (hInfinitePlaceEq_2 j)) _
    rw [← indepAux_45]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (hInfinitePlaceEq_2 j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  have hsum : ((∑ j, ex r j : ℕ) : ℝ) ≤ (r : ℝ) ^ 4 := by exact_mod_cast Arithmetic.F.sumLePow_8 hr
  set m' : Ideal (𝓞 F) := ∏ j, m j ^ ex r j with idealAux_79
  have hIdealEqBy_19 : 0 < Ideal.absNorm m' := by
    rw [idealAux_79, map_prod]
    exact Finset.prod_pos fun j _ => by rw [map_pow]; exact pow_pos (hm0 j) _
  have hNeEqDistinct : m' ≠ ⊥ := by rw [ne_eq, ← Ideal.absNorm_eq_zero_iff]; omega
  have hLogEqBy_116 : Real.log (Ideal.absNorm m' : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F * logAux_25 F) := by
    have diffExp : Real.log (Ideal.absNorm m' : ℝ) = ∑ j,
        (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [idealAux_79, map_prod]
      push_cast
      rw [Real.log_prod (fun j _ => by rw [map_pow]; exact_mod_cast (pow_pos (hm0 j) _).ne')]
      simp only [map_pow, Nat.cast_pow, Real.log_pow]
    rw [diffExp]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * logAux_25 F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmdImpl j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * logAux_25 F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (mul_nonneg hd.le hℓ)
  obtain ⟨n₀, mm, hn0Aux, hAbsNorm_10, -, hAbsNorm_9, -, -⟩ := uNeIdeal hB hC m' hNeEqDistinct
  have hLogEqBy_166 : varLocalHeight n₀ ≤ ((r : ℝ) ^ 4 + 1) * logAux_25 F := by
    have : Real.log (Ideal.absNorm m' : ℝ) / finrank ℚ F ≤ (r : ℝ) ^ 4 * logAux_25 F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  have hspanA : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * m' := by
    rw [← Ideal.prod_span_singleton, idealAux_79, ← Finset.prod_mul_distrib]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow]
  have argumentAux_7 : (∏ j, u j ^ ex r j) ∣ n₀ * y := by
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd, hspanA,
        ← Ideal.span_singleton_mul_span_singleton,
      mul_comm (Ideal.span {n₀})]
    exact mul_dvd_mul hdvd (by rw [hAbsNorm_10]; exact dvd_mul_right _ _)
  obtain ⟨y', hy'⟩ := argumentAux_7
  have hwy' : ∀ w : InfinitePlace F, w (y' : F) ≤ Real.exp (varLocalHeight n₀) * Real.exp (varLocalHeight y) := by
    intro w
    have hP := oneLeProd_3 w u (fun j => ex r j) fun j => hw1 j w
    have he : w (n₀ : F) * w (y : F) = w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := by
      calc w (n₀ : F) * w (y : F) = w ((n₀ * y : 𝓞 F) : F) := by rw [← map_mul w]; rfl
        _ = w (((∏ j, u j ^ ex r j) * y' : 𝓞 F) : F) := by rw [hy']
        _ = _ := by rw [← map_mul w]; rfl
    have hy0 : 0 ≤ w (y' : F) := apply_nonneg w _
    calc w (y' : F) ≤ w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := le_mul_of_one_le_left hy0 hP
      _ = w (n₀ : F) * w (y : F) := he.symm
      _ ≤ _ := mul_le_mul (expBound_26 w n₀) (expBound_26 w y) (apply_nonneg w _)
          (Real.exp_pos _).le
  have hAddEqBy_83 : varLocalHeight y' ≤ varLocalHeight n₀ + varLocalHeight y := by
    have h := logBound_238 y' (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (Arithmetic.F.finrankBoundFinrankNonneg F n₀ 0).2.2.2.1)
          (Real.one_le_exp (Arithmetic.F.finrankBoundFinrankNonneg F y 0).2.2.2.1)) hwy'
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
  have hUy : ∀ j, Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F ≤ logNorm y := by
    intro j
    rw [div_le_iff₀ hd, mul_comm]
    refine le_trans ?_ hAy
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hAlgebraMapBound_8 i))
        (Finset.mem_univ j))
    exact le_mul_of_one_le_left (hAlgebraMapBound_8 j) (Nat.one_le_cast.2 (hex j))
  have finsuppSingle_54 : (∏ j, u j ^ (ex r j - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hu0 j)
  refine ⟨u, n₀, y', hn0Aux, hu0, hy', hLogEqBy_166, ?_, fun j => (hlh j).trans (by linarith [hUy j]), ?_, ?_,
      fun w j => hw1 j w⟩
  · linarith [(Arithmetic.F.finrankBoundFinrankNonneg F y 0).2.2.2.1]
  · refine (Arithmetic.F.prodLeSum_4 Arithmetic.F.finrankBoundFinrankNonneg Finset.univ u (fun j => ex r j - 1)).trans ?_
    have hj : ∀ j, ((ex r j - 1 : ℕ) : ℝ) * varLocalHeight (u j) ≤
        (ex r j : ℝ) * logAux_25 F + (ex r j : ℝ) * Real.log
            (Ideal.absNorm (U j) : ℝ) / finrank ℚ F := by
      intro j
      have hb : 0 ≤ logAux_25 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F :=
        (add_nonneg) hℓ (div_nonneg (hAlgebraMapBound_8 j) hd.le)
      have hk : ((ex r j - 1 : ℕ) : ℝ) ≤ ex r j := by exact_mod_cast Nat.sub_le _ _
      calc ((ex r j - 1 : ℕ) : ℝ) * varLocalHeight (u j)
          ≤ ((ex r j - 1 : ℕ) : ℝ) * (logAux_25 F + Real.log
              (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ (ex r j : ℝ) * (logAux_25 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_right hk hb
        _ = _ := by ring
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    have h1 : (∑ j, (ex r j : ℝ)) * logAux_25 F ≤ (r : ℝ) ^ 4 * logAux_25 F :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) hℓ
    have h2 : (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F ≤
        logNorm y := by
      rw [div_le_iff₀ hd, mul_comm]; exact hAy
    linarith
  · have hF : Arithmetic.F.logNorm (∏ j, u j ^ (ex r j - 1)) =
        finrank ℚ F * logNorm (∏ j, u j ^ (ex r j - 1)) :=
      (hL F _ _ finsuppSingle_54 finsuppSingle_54).2.2.2.2
    have hG : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ) ≤
        Arithmetic.F.logNorm (∏ j, u j ^ (ex r j - 1)) := by
      rw [Arithmetic.F.normFinrankEq u (fun j => ex r j - 1) hu0]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Nat.cast_sub (hex j), Nat.cast_one]
      have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
      have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
      have hlu : Real.log (Ideal.absNorm (U j) : ℝ) ≤ Arithmetic.F.logNorm (u j) := by
        rw [Arithmetic.F.normFinrankEqLog, hum j, map_mul, Nat.cast_mul,
          Real.log_mul (Nat.cast_pos.2 (hInfinitePlaceEq_2 j)).ne' (Nat.cast_pos.2 (hm0 j)).ne']
        linarith
      exact mul_le_mul_of_nonneg_left hlu (by linarith)
    have key := hineq.trans (hG.trans hF.le)
    rw [indepAux_45] at key
    have e : (1 - 2 / (r : ℝ)) * logNorm y - Arithmetic.F.uniqueFactorMonoidAux (Ideal.span {y}) / finrank ℚ F =
        ((1 - 2 / (r : ℝ)) * (finrank ℚ F * logNorm y) - Arithmetic.F.uniqueFactorMonoidAux (Ideal.span {y})) / finrank
            ℚ F := by
      field_simp
    rw [e, div_le_iff₀ hd]
    linarith

end Arithmetic.AllDegreesForm.FpDual.Data
end
end

/- P.M35917 -/
section
noncomputable section
namespace Arithmetic.BinaryForms
open Polynomial NumberField Arithmetic.modularCard

private def absoluteValueAux_5 {K : Type} [Field K] (σ : K →+* ℂ) : AbsoluteValue K ℝ :=
  { toFun x := ‖σ x‖
    map_mul' x y := by simp
    nonneg' x := norm_nonneg _
    eq_zero' x := by simp
  , add_le' x y := by simpa using norm_add_le (σ x) (σ y) }

private theorem abvLeX {K : Type} [Field K] (abv : AbsoluteValue K ℝ) (f g : K[X])
    (m n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hf : ∀ k, abv (f.coeff k) ≤ x) (hg : ∀ k, abv (g.coeff k) ≤ x)
    (i j : Fin (m + n)) :
    abv (sylvester f g m n i j) ≤ x := by
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg, hx]

private theorem houseLeB {K : Type} [Field K] [NumberField K] (α : K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ σ : K →+* ℂ, ‖σ α‖ ≤ r) : house α ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun σ => h σ

/-- 以 Real.exp (8 * q ^ 2 * (B' + 1)) 为上界。 -/
private theorem factorialLeExp_2 (q : ℕ) (B' : ℝ) (hq : 1 ≤ q) (hB : 0 ≤ B') :
    ((q + (q - 1)).factorial : ℝ) * (q * Real.exp B') ^ (q + (q - 1)) ≤
      Real.exp (8 * q ^ 2 * (B' + 1)) := by
  set N := q + (q - 1)
  have hN2 : (N : ℝ) ≤ 2 * q := by
    have : N ≤ 2 * q := by omega
    exact_mod_cast this
  have hMulLeM : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hfac : (N.factorial : ℝ) ≤ (2 * q : ℝ) ^ N := by
    calc (N.factorial : ℝ) ≤ ((N ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow N
      _ = (N : ℝ) ^ N := by push_cast; ring
      _ ≤ (2 * q : ℝ) ^ N := by gcongr
  have hMulEqVal : (2 * q : ℝ) ≤ Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q : ℝ)]
  have hq' : (q : ℝ) ≤ Real.exp q := by linarith [Real.add_one_le_exp (q : ℝ)]
  calc ((N.factorial : ℕ) : ℝ) * (q * Real.exp B') ^ N
      ≤ (2 * q : ℝ) ^ N * (q * Real.exp B') ^ N := by gcongr
    _ = (2 * q * q * Real.exp B') ^ N := by rw [← mul_pow]; ring
    _ ≤ (Real.exp (2 * q) * Real.exp q * Real.exp B') ^ N := by gcongr
    _ = Real.exp (N * (3 * q + B')) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (8 * q ^ 2 * (B' + 1)) := by
        apply Real.exp_le_exp.2
        have h3 : 0 ≤ 3 * (q : ℝ) + B' := by positivity
        calc (N : ℝ) * (3 * q + B') ≤ 2 * q * (3 * q + B') := by gcongr
          _ ≤ 8 * q ^ 2 * (B' + 1) := by
            nlinarith [mul_nonneg (mul_nonneg hB (by positivity : (0 : ℝ) ≤ q))
                (by linarith : (0 : ℝ) ≤ 4 * q - 1)]

/-- 分情况证明条件 NumFieldPolyCond_4。 -/
theorem hcoefAlgebraMap : NumFieldPolyCond_4 := by
  intro F _ _ q f B' hq hdegAux hsep hB hcoefA
  set φ := algebraMap (𝓞 F) F
  have hφ : Function.Injective φ := RingOfIntegers.coe_injective
  set submoduleZMod_2 := f.map φ with hFMemIntermediateField
  have hNatDegreeEq_3 : submoduleZMod_2.natDegree = q := by rw [hFMemIntermediateField, natDegree_map_eq_of_injective hφ, hdegAux]
  have hDerivativeEqNatDegreeDerivative : (derivative submoduleZMod_2).natDegree = q - 1 := by rw [natDegree_derivative, hNatDegreeEq_3]
  obtain ⟨u, w, -, -, hidAux⟩ := exists_mul_add_mul_eq_C_resultant (m := q) (n := q - 1) f
      (derivative f)
    hdegAux.le ((natDegree_derivative_le f).trans (by rw [hdegAux])) (Or.inl (by omega))
  have hmapAux : φ (resultant f (derivative f) q (q - 1)) =
      resultant submoduleZMod_2 (derivative submoduleZMod_2) q (q - 1) := by
    rw [hFMemIntermediateField, derivative_map, resultant_map_map]
  refine ⟨resultant f (derivative f) q (q - 1), u, w, ?_, ?_, ?_⟩
  · intro h0
    have hNeA := resultant_ne_zero submoduleZMod_2 (derivative submoduleZMod_2) hsep
    rw [hNatDegreeEq_3, hDerivativeEqNatDegreeDerivative, ← hmapAux, h0, map_zero] at hNeA
    exact hNeA rfl
  · rw [← hidAux]; ring
  ·
    have hc : ∀ k, house (φ (f.coeff k)) ≤ Real.exp B' := by
      intro k
      have h1 := hcoefA k
      rw [varLocalHeight, Real.log_le_iff_le_exp (by positivity)] at h1
      exact (le_max_right _ _).trans h1
    set x : ℝ := q * Real.exp B' with hx
    have hMulLeM : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le hMulLeM (Real.one_le_exp hB)
    have hcf : ∀ k, house (submoduleZMod_2.coeff k) ≤ x := by
      intro k
      rw [hFMemIntermediateField, coeff_map]
      calc house (φ (f.coeff k)) ≤ 1 * Real.exp B' := by rw [one_mul]; exact hc k
        _ ≤ x := mul_le_mul_of_nonneg_right hMulLeM (Real.exp_pos _).le
    have hcd : ∀ k, house ((derivative submoduleZMod_2).coeff k) ≤ x := by
      intro k
      rw [coeff_derivative]
      by_cases hk : k + 1 ≤ q
      · have hcast : ((k : F) + 1) = ((k + 1 : ℕ) : F) := by push_cast; ring
        rw [hcast, mul_comm, house_nat_mul]
        have hk' : ((k + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hk
        calc ((k + 1 : ℕ) : ℝ) * house (submoduleZMod_2.coeff (k + 1)) ≤ q * Real.exp B' :=
              mul_le_mul hk' (by rw [hFMemIntermediateField, coeff_map]; exact hc (k + 1)) (house_nonneg _)
                  (by positivity)
          _ = x := rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        simp only [house, map_zero, norm_zero]
        linarith
    have logMax_18 : house (φ (resultant f (derivative f) q (q - 1))) ≤
        ((q + (q - 1)).factorial : ℝ) * x ^ (q + (q - 1)) := by
      rw [hmapAux]
      refine houseLeB _ (by positivity) fun σ => ?_
      have hdetAux := Matrix.det_le (abv := absoluteValueAux_5 σ)
          (A := sylvester submoduleZMod_2 (derivative submoduleZMod_2) q (q - 1)) (x := x)
        (abvLeX _ _ _ _ _ (by positivity)
          (fun k => (norm_embedding_le_house _ σ).trans (hcf k))
          (fun k => (norm_embedding_le_house _ σ).trans (hcd k)))
      simpa [absoluteValueAux_5, resultant, nsmul_eq_mul] using hdetAux
    have hpos : 0 < max 1 (house (φ (resultant f (derivative f) q (q - 1)))) := by positivity
    show Real.log (max 1 (house (φ _))) ≤ _
    rw [Real.log_le_iff_le_exp hpos]
    refine max_le ?_ ?_
    · exact Real.one_le_exp (by positivity)
    · exact logMax_18.trans (factorialLeExp_2 q B' hq hB)

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Arithmetic.modularCard

namespace NumFieldMvPolyCond_17
variable {F : Type} [Field F]

theorem rangeCoeffEqSupport (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F) :
    ((rangeCoeff G x y : 𝓞 F) : F) =
      ∑ m ∈ G.support, (G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1) := by
  rw [rangeCoeff, eval_eq']
  simp [Fin.prod_univ_two]

theorem addEqQ_2 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {m : Fin 2 →₀ ℕ} (hm : m ∈ G.support) : m 0 + m 1 = q := by
  have h := hG.degree_eq_sum_deg_support hm
  rw [Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)] at h
  simpa [Fin.sum_univ_two] using h.symm

theorem supportLeTotalDegree {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : G.support.card ≤ q + 1 := by
  have h := Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => m 1) (t := Finset.range (q + 1))
    (fun m hm => by
      have := addEqQ_2 hG hm
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
    (fun m hm m' hm' hmm => by
      have h1 := addEqQ_2 hG hm
      have h2 := addEqQ_2 hG hm'
      simp only at hmm
      ext i
      fin_cases i <;> simp <;> omega)
  simpa using h

variable [NumberField F]

theorem houseLeExp_2 {c : 𝓞 F} {B : ℝ} (h : varLocalHeight c ≤ B) : house (c : F) ≤ Real.exp B := by
  rw [varLocalHeight, Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
  exact le_trans (le_max_right _ _) h

/-- 给出 house ((rangeCoeff G x y : 𝓞 F) : F) 的上界。 -/
theorem houseLeExp_7 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (x y : 𝓞 F)
    (hG : G.IsHomogeneous q) (hB : ∀ i, varLocalHeight (G.coeff i) ≤ B) :
    house ((rangeCoeff G x y : 𝓞 F) : F) ≤
      (q + 1) * (Real.exp B * max 1 (max (house (x : F)) (house (y : F))) ^ q) := by
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have hAevalEqRange : house (x : F) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have toExt19 : house (y : F) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have htermA : ∀ m ∈ G.support,
      house ((G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1)) ≤ Real.exp B * M ^ q := by
    intro m hm
    rw [← NumFieldMvPolyCond_17.addEqQ_2 hG hm, pow_add]
    refine le_trans (house_mul_le _ _) (mul_le_mul (houseLeExp_2 (hB m)) ?_
      (house_nonneg _) (Real.exp_pos B).le)
    refine le_trans (house_mul_le _ _) (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) hAevalEqRange _)
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) toExt19 _)
  rw [rangeCoeffEqSupport]
  refine le_trans (house_sum_le_sum_house _ _) (le_trans (Finset.sum_le_card_nsmul _ _ _ htermA) ?_)
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast supportLeTotalDegree hG

theorem logLeMax_3 (x y : 𝓞 F) :
    Real.log (max 1 (max (house (x : F)) (house (y : F)))) ≤ max (varLocalHeight x) (varLocalHeight y) := by
  rcases le_total (house (x : F)) (house (y : F)) with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

end NumFieldMvPolyCond_17

open NumFieldMvPolyCond_17 in
/-- 用线性估计证明条件 NumFieldMvPolyCond_17。 -/
theorem maxHouse_2 : NumFieldMvPolyCond_17 := by
  intro F _ _ q G B x y hG hB0 hB
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have hM : 1 ≤ M := le_max_left _ _
  have hq : (1 : ℝ) ≤ q + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hbig : 1 ≤ (q + 1) * (Real.exp B * M ^ q) :=
    one_le_mul_of_one_le_of_one_le hq
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ hM))
  have hle : max 1 (house ((rangeCoeff G x y : 𝓞 F) : F)) ≤ (q + 1) * (Real.exp B * M ^ q) :=
    max_le hbig (houseLeExp_7 x y hG hB)
  have diffExp := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow] at diffExp
  have hMBd : (q : ℝ) * Real.log M ≤ q * max (varLocalHeight x) (varLocalHeight y) :=
    mul_le_mul_of_nonneg_left (logLeMax_3 x y) (Nat.cast_nonneg q)
  have hvAux : varLocalHeight (rangeCoeff G x y) = Real.log (max 1 (house ((rangeCoeff G x y : 𝓞 F) : F))) := rfl
  linarith
end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open NumberField Module IsDedekindDomain Arithmetic.F

namespace NumFieldMvPolyCond_23
variable {F : Type} [Field F] [NumberField F]

def expBd (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal : ℝ)

theorem logNonneg5 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ expBd v := Real.log_natCast_nonneg _

theorem vMemT {y : 𝓞 F} (hy : y ≠ 0) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, y ∈ v.asIdeal → v ∈ T := by
  have h : (Ideal.span {y} : Ideal (𝓞 F)) ≠ 0 := mt Ideal.span_singleton_eq_bot.1 hy
  exact ⟨(Ideal.finite_factors h).toFinset, fun v hvAux =>
    (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 hvAux)⟩

open Classical in
theorem idealLeAsIdeal_2 {y : 𝓞 F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (h : ∀ v, y ∈ v.asIdeal → v ∈ T) :
    uniqueFactorMonoidAux (Ideal.span {y}) ≤ ∑ v ∈ T, if y ∈ v.asIdeal then expBd v else 0 := by
  have e : ∑ v ∈ T.filter (fun v => y ∈ v.asIdeal), expBd v =
      ∑ P ∈ (T.filter fun v => y ∈ v.asIdeal).image (fun v => v.asIdeal),
          Real.log (Ideal.absNorm P : ℝ) := by
    rw [Finset.sum_image fun v _ w _ e => HeightOneSpectrum.ext e]
    rfl
  rw [← Finset.sum_filter, e, uniqueFactorMonoidAux]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P _ _ =>
      Real.log_natCast_nonneg _
  rw [Multiset.mem_toFinset] at hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hy : y ∈ P := Ideal.dvd_span_singleton.1
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  exact Finset.mem_image.2 ⟨⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩,
      Finset.mem_filter.2 ⟨h _ hy, hy⟩, rfl⟩

open Classical in
/-- 给出 ∑ v ∈ T, (if P v then expBd v else 0) 的上界。 -/
theorem expBoundLeLog {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {P : HeightOneSpectrum (𝓞 F) → Prop} (h : ∀ v, P v → I ≤ v.asIdeal) :
    ∑ v ∈ T, (if P v then expBd v else 0) ≤ Real.log (Ideal.absNorm I : ℝ) := by
  have h0 : ∀ {J : Ideal (𝓞 F)}, J ≠ ⊥ → Ideal.absNorm J ≠ 0 :=
      fun hJA => mt Ideal.absNorm_eq_zero_iff.1 hJA
  have h1 : ∏ v ∈ T.filter P, v.asIdeal ∣ I :=
    Finset.prod_dvd_of_coprime (fun v _ w _ ne => Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => ne (HeightOneSpectrum.ext e)))
      fun v hvAux => Ideal.dvd_iff_le.2 (h v (Finset.mem_filter.1 hvAux).2)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 hI)) (map_dvd Ideal.absNorm h1)
  rw [map_prod] at h2
  have h3 : ∀ v ∈ T.filter P, (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := fun v _ =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (h0 v.ne_bot))
  have h4 : ∑ v ∈ T.filter P, expBd v =
      Real.log (∏ v ∈ T.filter P, (Ideal.absNorm v.asIdeal : ℝ)) := by
    rw [Real.log_prod]
    · rfl
    · exact fun v hvAux => (h3 v hvAux).ne'
  rw [← Finset.sum_filter, h4]
  exact Real.log_le_log (Finset.prod_pos h3) (by exact_mod_cast h2)

theorem rangeCoeffMemAsIdeal (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F)
    (v : HeightOneSpectrum (𝓞 F))
    (h : v.intValuation (rangeCoeff G x y) < max (v.intValuation x) (v.intValuation y) ^ q) :
    rangeCoeff G x y ∈ v.asIdeal := by
  refine (v.intValuation_lt_one_iff_mem _).1 (h.trans_le (pow_le_one₀ zero_le ?_))
  exact max_le (v.intValuation_le_one x) (v.intValuation_le_one y)

theorem idealLeAsIdeal (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F)
    (v : HeightOneSpectrum (𝓞 F))
    (hvAux : rangeCoeff G x y ∈ v.asIdeal)
    (h : ¬ v.intValuation (rangeCoeff G x y) < max (v.intValuation x) (v.intValuation y) ^ q) :
    Ideal.span {x, y} ≤ v.asIdeal := by
  have h1 := (v.intValuation_lt_one_iff_mem _).2 hvAux
  have hm : max (v.intValuation x) (v.intValuation y) < 1 := by
    refine lt_of_le_of_ne (max_le (v.intValuation_le_one x) (v.intValuation_le_one y)) fun e => h ?_
    rw [e, one_pow]
    exact h1
  rw [Ideal.span_le]
  rintro _ (rfl | rfl)
  exacts [(v.intValuation_lt_one_iff_mem _).1 ((le_max_left _ _).trans_lt hm),
    (v.intValuation_lt_one_iff_mem _).1 ((le_max_right _ _).trans_lt hm)]

open Classical in
theorem finrankEqIntVal (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F)
    {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.intValuation (rangeCoeff G x y) < max (v.intValuation x) (v.intValuation y) ^ q →
        v ∈ T) :
    finrank ℚ F * heightOneSpectrumIntVal q G x y = ∑ v ∈ T,
      if v.intValuation (rangeCoeff G x y) < max (v.intValuation x)
          (v.intValuation y) ^ q then expBd v else 0 := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [heightOneSpectrumIntVal, mul_div_cancel₀ _ hd, finsum_congr fun v => finsum_eq_if]
  refine finsum_eq_sum_of_support_subset _ fun v hvAux => hT v ?_
  by_contra hb
  exact hvAux (ite_eq_right hb)

end NumFieldMvPolyCond_23
open NumFieldMvPolyCond_23

/-- 分情况证明条件 NumFieldMvPolyCond_23。 -/
theorem idealSpan_10 : NumFieldMvPolyCond_23 := by
  classical
  intro F _ _ q G x y hy h0
  obtain ⟨T, hT⟩ := vMemT h0
  have hJA : (Ideal.span {x, y} : Ideal (𝓞 F)) ≠ ⊥ := fun h => hy (Ideal.span_eq_bot.1 h y (by simp))
  have h1 := idealLeAsIdeal_2 hT
  have h2 := expBoundLeLog hJA T (P := fun v => Ideal.span {x, y} ≤ v.asIdeal) fun _ h => h
  rw [finrankEqIntVal q G x y fun v h => hT v (rangeCoeffMemAsIdeal q G x y v h)]
  refine h1.trans (le_trans ?_ (add_le_add le_rfl h2))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have w := logNonneg5 v
  by_cases hvAux : rangeCoeff G x y ∈ v.asIdeal
  · rw [ite_eq_left hvAux]
    by_cases hp : v.intValuation (rangeCoeff G x y) < max (v.intValuation x) (v.intValuation y) ^ q
    · rw [ite_eq_left hp]
      split_ifs <;> linarith
    · rw [ite_eq_right hp, ite_eq_left (idealLeAsIdeal q G x y v hvAux hp)]
      linarith
  · rw [ite_eq_right hvAux]
    split_ifs <;> linarith

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField IsDedekindDomain

namespace NumFieldMvPolyCond_19

theorem rangeCoeffEq_11 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (c x y : R) : rangeCoeff G (c * x) (c * y) = c ^ q * rangeCoeff G x y := by
  have hptAux : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    ext i; fin_cases i <;> rfl
  unfold rangeCoeff
  rw [hptAux, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegAux : ∑ i ∈ d.support, d i = q := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegAux]
  ring

/-- 改写后证明整赋值的等价条件。 -/
theorem intValIff {F : Type} [Field F] [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) {a b a₁ μ : 𝓞 F} (hb : b ≠ 0) (hμ : μ ≠ 0) (h : a₁ * b = μ * a)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.intValuation (rangeCoeff G a₁ μ) < max (v.intValuation a₁) (v.intValuation μ) ^ q ↔
      v.intValuation (rangeCoeff G a b) < max (v.intValuation a) (v.intValuation b) ^ q := by
  have hvalAux : b ^ q * rangeCoeff G a₁ μ = μ ^ q * rangeCoeff G a b := by
    rw [← rangeCoeffEq_11 hG, ← rangeCoeffEq_11 hG, mul_comm b a₁, h, mul_comm b μ]
  have e1 : v.intValuation b ^ q * v.intValuation (rangeCoeff G a₁ μ) =
      v.intValuation μ ^ q * v.intValuation (rangeCoeff G a b) := by
    simpa only [map_mul, map_pow] using congrArg v.intValuation hvalAux
  have e2 : v.intValuation b * max (v.intValuation a₁) (v.intValuation μ) =
      v.intValuation μ * max (v.intValuation a) (v.intValuation b) := by
    rw [← max_mul_mul_left, ← max_mul_mul_left, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        mul_comm b a₁, h,
      mul_comm b μ]
  have pb : 0 < v.intValuation b ^ q := zero_lt_iff.mpr
      (pow_ne_zero _ (v.intValuation_ne_zero _ hb))
  have hIntValEqZeroLtIff : 0 < v.intValuation μ ^ q := zero_lt_iff.mpr
      (pow_ne_zero _ (v.intValuation_ne_zero _ hμ))
  rw [← mul_lt_mul_iff_right₀ pb, e1, ← mul_pow, e2, mul_pow, mul_lt_mul_iff_right₀ hIntValEqZeroLtIff]

end NumFieldMvPolyCond_19

theorem unfoldFinsumCongr : NumFieldMvPolyCond_19 := by
  intro F _ _ q G a b a₁ μ hG hb hμ h
  unfold heightOneSpectrumIntVal
  congr 1
  refine finsum_congr fun v => ?_
  rw [propext (NumFieldMvPolyCond_19.intValIff hG hb hμ h v)]

end Arithmetic.BinaryForms

end

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField IsDedekindDomain

namespace ArithCond_166

variable {F : Type} [Field F] [NumberField F]

theorem intValLeMax (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    v.intValuation (x + j * y) ≤ max (v.intValuation x) (v.intValuation y) := by
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' (v.intValuation_le_one _)

theorem maxEq_37 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    max (v.intValuation (x + j * y)) (v.intValuation y) =
        max (v.intValuation x) (v.intValuation y) := by
  refine le_antisymm (max_le (intValLeMax v j x y) (le_max_right _ _))
      (max_le ?_ (le_max_right _ _))
  have h := intValLeMax v j (x + j * y) (-y)
  rw [Valuation.map_neg] at h
  simpa using h

end ArithCond_166

open ArithCond_166 in
theorem unfoldMaxEq : ArithCond_166 := by
  intro hS F _ _ q G j x y
  have hvalAux := (hS (𝓞 F) (j : 𝓞 F) G).2.1 x y
  unfold heightOneSpectrumIntVal
  simp only [hvalAux, maxEq_37]

end Arithmetic.BinaryForms

end
end

/- P.M52416 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH
open APF APF.Ultralimits RMA

variable {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def FamA (S : PrimesPmin d n) (Z : σ → sm16) (p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ E, ZMod2 ((P : ℕ) ^ n) Z E p

abbrev MvPolyIsAlgCond (A : AGG) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → MSS → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def SubApp2 (S : PrimesPmin d n) (w : MvPolyIsAlgCond A n σ) : Prop :=
  ∀ P ∈ S.W, ∀ E (g : sgEquiv), LocU (fun ω α => E α ω) → g • w P E = w P fun α => moveVar g (E α)

def ZModCondDistCond (S : PrimesPmin d n) (Z : σ → sm16) (w : MvPolyIsAlgCond A n σ) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∀ E, ZMod2 ((P : ℕ) ^ n) Z E p → dist (A.reduceFil P y) (w P E) ≤ e

def SmBd (S : PrimesPmin d n) (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  ZModCondDistCond S Z (fun P E => S.ζ P E a) y e p m

def singleLe (S : PrimesPmin d n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * cardEqT σ n S.κ x y * b y

def valLtOne (S : PrimesPmin d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(singleLe S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def htKImpl (S : PrimesPmin d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.logAck) +
    Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)

end Arithmetic.E.InlH
end
end

/- P.M71548 -/
namespace Arithmetic.WittVan

theorem polynomialIdealBounds : PrIdeal ∧ IsDomMvP ∧ Ar96 ∧ PrIsCl4 :=
  ⟨baseEqAddLe, wtFinsupp, outPr5, pushNot2⟩

end Arithmetic.WittVan
