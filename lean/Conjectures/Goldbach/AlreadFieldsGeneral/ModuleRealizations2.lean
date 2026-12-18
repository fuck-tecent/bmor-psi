import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants2
import Conjectures.Goldbach.AlreadFieldsGeneral.DenominatorBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives4
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives5
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives6
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectSums
import Conjectures.Goldbach.AlreadFieldsGeneral.LiftsAndGenerators
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry3
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry4
import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeResidueTransfer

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

/- P.M50401 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ}
/-- 按条件分段定义matrixFinrank。 -/
def matrixFinrank (y : WittField p) : Matrix Unit Bool (WittField p) := Matrix.of fun _ b => if b then y else 1
/-- 按条件分段定义submZMod_20。 -/
def submZMod_20 (Z X : MSS → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → MSS → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω
/-- 要求AtTopCond_2。 -/
def ZModTorCond (ξ : SubmZModCarrier W n) (V : Bool → MSS → ZMod (p ^ n))
    (L : ZMod (p ^ n) → MatMod W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (PFC p)ˣ) (y : WittField p) (a : Unit × Fin n → ℝ≥0),
    AtTopCond_2 p (fun D => sgSub ((L z).tor p D (adjoinRoot D t)) • ξ V (matrixFinrank y) a)
      (ξ V (matrixFinrank ((z.val : WittField p) + WittVector.teichmuller p ((t⁻¹ : (PFC p)ˣ) : PFC p) *
          (y - (z.val : WittField p)))) a)
/-- 要求AtTopCond_2。 -/
def ZModMatrixFinrankCond (ξ : SubmZModCarrier W n) (V : Bool → MSS → ZMod (p ^ n))
    (L : ZMod (p ^ n) → MatMod W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : PFC p) (y : WittField p) (a : Unit × Fin n → ℝ≥0),
    AtTopCond_2 p (fun D => sgSub (torUnits L D w (subfieldAux_7 D t)) • ξ V (matrixFinrank y) a)
      (ξ V (matrixFinrank (y + WittVector.teichmuller p t * (w.val : WittField p))) a)
/-- 要求所需的c存在。 -/
def GamLamCond {D : DigMod W} (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : SubmZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p))
      (X : SFModules o Ω (wtInner p (gam U) (gam U)))
    (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), LamGamCond S U lam o ξ →
    (∀ N, ModulesH N → FMS.mapF φ (hφ Unit) (X.ζ N) = S.wittLow (gam U) lam ι N) → ∀ z : WittField p, ∃ c : ℝ,
        ∀ᶠ D in atTop,
      ∀ x : WittField p, (WittVector.frobenius)^[D + o] x = z →
        SuccH (sgSub (ofFnUnits (fun y => (X.finsuppEqAdd y).map hφ) D x) • ((X.finsuppEqAdd 0).map hφ).up)
          (ξ (submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0) (matrixFinrank z)
              (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 要求和式恒等式。 -/
def LamSubmCond_9 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmZModCarrier W (m + 1)) (finIdx : SubmZModCarrier W (o + 1)),
      LamGamCond S U lam m ξ →
    LamGamCond S U lam o finIdx → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → MSS → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (WittField p)), LocU (fun ω α => Z α ω) → OrthonormalCond w →
      (∀ k, ∃ r : ℤ, (p : WittField p) ^ (o + 1) ∣ w () k - r) →
      finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)
/-- 要求所需的C存在。 -/
def LamSubfieldCond_4 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (PFC p)ˣ) (Za : MSS → ZMod (p ^ (m + 1)))
      (N N' : MatMod W.M), c ≤ o →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) →
    LocU (fun ω b => submZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    N.up = S.wittLow (gam U) lam ι (eval2 (bVec 1 : VecPow p m)) → N.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) 1) →
    N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) → N'.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      SuccH (sgSub (N'.tor p D (adjoinRoot D t⁻¹)) •
          S.G (gam U) (o + 1) (o + 1) (fun ω =>
              ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
            isHomE ι (bVec 1 : VecPow p m) ω)))
        (sgSub (N.tor p D (adjoinRoot D t)) •
          S.G (gam U) (o + 1) (o + 1) (fun ω =>
              ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
            isHomE ι (bVec 1 : VecPow p m) ω)))
        (C / (p : ℝ) ^ D)
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ}
/-- 逐点定义matrixAux_289。 -/
def matrixAux_289 {A : Type} (r : A → WittField p) : Matrix Unit A (WittField p) := Matrix.of fun _ => r
/-- 以求和定义singleWittVector。 -/
def singleWittVector {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → PFC p) : A →
    WittField p :=
  ∑ l, Pi.single (k l) ((p : WittField p) ^ c l * WittVector.teichmuller p (t l))
/-- 按条件分段定义elimMatrix_3。 -/
def elimMatrix_3 (ξ : SubmZModCarrier W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A]
    [DecidableEq L]
    [DecidableEq N] (Z : A → MSS → ZMod (p ^ n)) (V : N × L → MSS → ZMod (p ^ n)) (k : L → A)
        (c : L → ℕ)
    (t : L → PFC p) (j : Fin n) (i : N) : W.M.F :=
  APF.RMA.box (ξ (Sum.elim Z V) (matrixAux_289 (Sum.elim 0 fun q => if q.1 = i then 1 else 0))
      (Pi.single ((), j) 1)) (ResGeo.boxSum Finset.univ fun l => ξ (Sum.elim Z V)
      (matrixAux_289 (Sum.elim (Pi.single (k l) ((p : WittField p) ^ c l * WittVector.teichmuller p (t l)))
          (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1))
/-- 要求距离的上界。 -/
def PrimeNeZeroCond_41 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmZModCarrier W n)
      (κ : ℝ),
    BaseSubmZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
        (N L : ℕ)
      (V : Fin (N + 1) × Fin L → MSS → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ)
      (t : Fin L → PFC p) (j : Fin n),
      LocU (fun ω α => Sum.elim Z V α ω) → OrthonormalCond (matrixAux_289 (singleWittVector k c t)) →
      dist (ξ Z (matrixAux_289 (singleWittVector k c t)) (Pi.single ((), j) 1))
          (ResGeo.boxSum Finset.univ fun i =>
              ((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimMatrix_3 ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 要求MatMod等条件同时成立。 -/
def LamSubmCond_14 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : SubmZModCarrier W (m + 1)) (finIdx : SubmZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MSS → ZMod (p ^ (m + 1))), LamGamCond S U lam m ξ → LamGamCond S U lam o finIdx →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) →
    (∃ I : Finset MAI, elimBind p m ι 1 ∉ I ∧ DependsOn Za (I : Set MAI)) →
    LocU (fun ω b => submZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    (∃ N : MatMod W.M, MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) ξ
        (submZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0) true N ∧
      N.up = S.wittLow (gam U) lam ι (eval2 (bVec 1 : VecPow p m)) ∧ N.degEv =
          S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) 1)) ∧
    ∃ N' : MatMod W.M, MatrixSubfieldCond (S.gramEqDet (gam U) (o + 1)) finIdx
        (fun b ω => ResGeo.lowDigits p (o + 1) (submZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω)) false N' ∧
      N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) ∧ N'.degEv =
          S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0)
/-- 要求LamSubmCond_14。 -/
def ArithAllDegreesFormCond_53 : Prop := PrimeNeZeroCond_7 → PrimeNeZeroCond_4 → LamSubmCond_14
/-- 要求秩恒等式。 -/
def LamSubmCond_13 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmZModCarrier W (m + 1)) (finIdx : SubmZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MSS → ZMod (p ^ (m + 1))) (c : ℕ) (t : PFC p), LamGamCond S U lam m ξ →
             LamGamCond S U lam o finIdx →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) →
    (∃ I : Finset MAI, elimBind p m ι 1 ∉ I ∧ DependsOn Za (I : Set MAI)) →
    LocU (fun ω b => submZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    finIdx (fun b ω => ResGeo.lowDigits p (o + 1) (submZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω))
             (matrixFinrank ((p : WittField p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (submZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0)
          (matrixFinrank ((p : WittField p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)
/-- 要求LamSubmCond_13。 -/
def ArithAllDegreesFormCond_58 : Prop := PrimeSubfieldCond_2 → LamSubmCond_9 → LamSubmCond_14 → LamSubfieldCond_4 →
    LamSubmCond_13
/-- 要求PrimeNeZeroCond_3。 -/
def LamCond_12 : Prop := LamSubmCond_13 → PrimeNeZeroCond_3 fun S U lam m =>
    LamSubmCond_2 S U lam m DerivationMatrixPosValuationData
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 要求L2F.TopConst。 -/
def LamGamCond_3 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : MatMod W.M),
    N.up = S.wittLow (gam U) lam ι (eval2 (bVec 1 : VecPow p m)) → N.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) 1) →
    N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) → N'.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0) →
    L2F.TopConst (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.degEv else N'.degEv)
/-- 要求L2F.stepCan。 -/
def LamSubmCond_12 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (Za : MSS → ZMod (p ^ (m + 1)))
      (N N' : MatMod W.M), c ≤ o →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) →
    LocU (fun ω b => submZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    N.up = S.wittLow (gam U) lam ι (eval2 (bVec 1 : VecPow p m)) → N.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) 1) →
    N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) → N'.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0) →
    L2F.stepCan ((APF.RMA.box (N'.up) (N.up))) ((APF.RMA.box (N'.degEv) (N.degEv)))
      (S.G (gam U) (o + 1) (o + 1) (fun ω =>
          ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
        isHomE ι (bVec 1 : VecPow p m) ω)))
/-- 要求所需的c'存在。 -/
def LamSubmCond_11 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (Za : MSS → ZMod (p ^ (m + 1)))
      (N' : MatMod W.M), c ≤ o →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) →
    LocU (fun ω b => submZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) → N'.degEv =
        S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.TorH p D c'
      (S.G (gam U) (o + 1) (o + 1) (fun ω =>
          ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
        isHomE ι (bVec 1 : VecPow p m) ω)))
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
namespace ToLpAddSubAddEqSubSub
variable {K : Type} [Field K] {M : FMS.{0} K}
/-- 逐点验证SuccH。 -/
theorem torAux_5 {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : MatMod M}
    (hC : L2F.TopConst (fun b : Bool => if b then N₂.up else N₁.up)
        (fun b => if b then N₂.degEv else N₁.degEv))
    {y : M.F} (hk : L2F.stepCan ((APF.RMA.box (N₁.up) (N₂.up))) ((APF.RMA.box (N₁.degEv) (N₂.degEv))) y) {c : ℝ} (hF : N₁.TorH p D c y)
    (t : Kˣ) :
    SuccH (sgSub (N₁.tor p D t⁻¹) • y) (sgSub (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.cellIff
  have H₁ : SubCell C fun q => q false :=
    ⟨measurable_pi_apply _, MsCompl.memLp3 C (measurable_pi_apply _) fun a =>
        (coord false a).1⟩
  have H₂ : SubCell C fun q => q true :=
    ⟨measurable_pi_apply _, MsCompl.memLp3 C (measurable_pi_apply _) fun a =>
        (coord true a).1⟩
  have e₁ : subMemMem H₁ = N₁ := nId8 H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : subMemMem H₂ = N₂ := nId8 H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (subMemMem (H₁.add H₂)).up = (APF.RMA.box (N₁.up) (N₂.up)) := by
    rw [← e₁, ← e₂]
    show C.subMemL _ = (APF.RMA.box (C.subMemL _) (C.subMemL _))
    rw [← C.subMemE]
    exact congrArg C.subMemL eL
  have degEv : (subMemMem (H₁.add H₂)).degEv = (APF.RMA.box (N₁.degEv) (N₂.degEv)) := by
    rw [← e₁, ← e₂]
    show C.subMemL _ = (APF.RMA.box (C.subMemL _) (C.subMemL _))
    rw [← C.subMemE, ← neg_add]
    exact congrArg (fun f => C.subMemL (-f)) eL
  have comapBdL : (subMemMem (H₁.add H₂)).DifferentiableIcc y := by
    show L2F.stepCan _ _ y
    rw [up, degEv]
    exact hk
  have F₀ : (subMemMem (H₁.add H₂)).TorH p D 0 y := MatMod.TorH.zeroStab comapBdL
  have F₁ : (subMemMem H₁).TorH p D c y := e₁ ▸ hF
  have F₂ : (subMemMem H₂).TorH p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := powGt18 H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [comapCellEq H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : sgSub ((subMemMem (H₁.add H₂)).tor p D t) • y = y :=
    sgEqX fun a => by rw [MatMod.torEqPow]; exact MatMod.stabA (comapBdL a) _
  have opTgt := torA H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at opTgt
  have := opTgt.symm.smul (sgSub (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm
end ToLpAddSubAddEqSubSub
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
/-- 改写后证明LamSubfieldCond_4。 -/
theorem lamHunif_3 (comm : LamGamCond_3) (comapBdL : LamSubmCond_12) (coordPart : LamSubmCond_11) :
    LamSubfieldCond_4 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t Za N N' hc hred hunif hNu hNdCore hMulEqDivMulLeSelf lamHunif_5
  obtain ⟨c', hc'⟩ := coordPart p W Dg S U lam m hU hI ok o ho ι c Za N' hc hred hunif hMulEqDivMulLeSelf lamHunif_5
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' hNu hNdCore hMulEqDivMulLeSelf lamHunif_5
  have hk := comapBdL p W Dg S U lam m hU hI ok o ho ι c Za N N' hc hred hunif hNu hNdCore hMulEqDivMulLeSelf lamHunif_5
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : adjoinRoot D t⁻¹ = (adjoinRoot D t)⁻¹ := by simp [adjoinRoot]
  rw [e]
  exact ToLpAddSubAddEqSubSub.torAux_5 (Fact.out : p.Prime).ne_zero hC hk hD (adjoinRoot D t)
end Arithmetic.AllDegreesForm.FibreTransport
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm
/-- 由lim推出LamCond_8。 -/
theorem limStandard (mvPIffEval : LamSubmCond_9) (levels : ArithAllDegreesFormCond_53)
    (comm : LamGamCond_3)
    (comapBdL : LamSubmCond_12) (coordPart : LamSubmCond_11) (cardMembership : ArithAllDegreesFormCond_58)
    (standard : LamCond_12)
    (move : PrimeNeZeroCond_7) (lamSubmSubfield : PrimeNeZeroCond_4) : LamCond_8 :=
  fun lim => standard (cardMembership lim mvPIffEval (levels move lamSubmSubfield) (lamHunif_3 comm comapBdL coordPart))
end Arithmetic.AllDegreesForm.FibreTransport
end
end

/- P.M85496 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_41
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ}
/-- 按条件分段定义lastAux_3。 -/
def lastAux_3 {ρ : Type} (j : Fin n) (c : ρ → ℝ≥0) : ρ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j then c q.1 else 0
/-- 逐点验证lastAux_3恒等式。 -/
theorem smulApplySmulEqMulEq_5 {ρ : Type} (j : Fin n) (t : ℝ≥0) (c : ρ → ℝ≥0) : lastAux_3 j (t • c) =
    t • lastAux_3 j c := by
  funext q
  simp only [lastAux_3, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp
/-- 整理多项式得和式恒等式。 -/
theorem sumEq_295 {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (j : Fin n) (c d : ρ → ℝ≥0) :
    ∑ x, ∑ y, (lastAux_3 j c x : ℝ) * Ultralimits.cardEqT ρ n κ x y * lastAux_3 j d y =
      ((j : ℕ) + 1) * κ * ∑ r, (c r : ℝ) * d r := by
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ h => by simp [lastAux_3, h]) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r' _ h => by simp [Ultralimits.cardEqT, Ne.symm h]) (by simp),
    Finset.sum_eq_single j (fun j' _ h => by simp [lastAux_3, h]) (by simp)]
  simp [lastAux_3, Ultralimits.cardEqT]
  ring
omit [Fact p.Prime] in
/-- 由定义得LocU。 -/
theorem zModToFunGt_6 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z : A → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n))
    (hU : LocU fun ω α => Sum.elim Z V α ω) : LocU fun ω α => Z α ω := by
  let f : (A ⊕ B → ZMod (p ^ n)) →+ (A → ZMod (p ^ n)) :=
    { toFun := fun g a => g (Sum.inl a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact hU.comp (ResGeo.cardEqSubtype f fun g => ⟨Sum.elim g 0, rfl⟩)
omit [NeZero p] in
/-- 分情形证明OrthonormalCond。 -/
theorem updateRowAux {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (WittField p)}
    {α γ : σ}
    (hαγ : α ≠ γ) (s : WittField p) (hw : OrthonormalCond w) : OrthonormalCond (w.updateRow α (w α + s • w γ)) := by
  rw [OrthonormalCond, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, ((w.updateRow α (w α + s • w γ)) x l).coeff 0 =
      (w x l).coeff 0 + if x = α then s.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    by_cases hx : x = α
    · subst hx
      simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [hx]
  have key := hw (g + Pi.single γ (g α * s.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx
    simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x
variable {ζ : BotCases W n} {ξ : SubmZModCarrier W n} {κ : ℝ}
/-- 化简后证明两项为零。 -/
theorem matrixEqEqOne_2 (hξ : BaseSubmZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (hU : LocU fun ω α => Z α ω)
    (hw : OrthonormalCond w) :
    ξ Z w 0 = 0 := by
  simpa using hξ.smul Z w 0 0 hU hw
/-- 用归纳法证明ResGeo.boxSum恒等式。 -/
theorem spanEqSum_7 (hξ : BaseSubmZModBotData ζ ξ κ) {A σ ι : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (hU : LocU fun ω α => Z α ω)
    (hw : OrthonormalCond w)
    (s : Finset ι) (g : ι → σ × Fin n → ℝ≥0) :
    ResGeo.boxSum s (fun x => ξ Z w (g x)) = ξ Z w (∑ x ∈ s, g x) := by
  have key : ∀ l : List ι, (l.map fun x => ξ Z w (g x)).foldr APF.RMA.box 0 = ξ Z w (l.map g).sum := by
    intro l
    induction l with
    | nil => exact (matrixEqEqOne_2 hξ Z w hU hw).symm
    | cons x l ih => rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.sum_cons,
                       hξ.add Z w _ _ hU hw]
  rw [ResGeo.boxSum, key, Finset.sum_map_toList]
/-- 逐点验证lastAux_3恒等式。 -/
theorem singleEqMatrix_4 (hξ : BaseSubmZModBotData ζ ξ κ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [DecidableEq ρ]
    (Z : A → MSS → ZMod (p ^ n)) (M : Matrix ρ A (WittField p)) (hU : LocU fun ω α => Z α ω)
    (hM : OrthonormalCond M) (j : Fin n)
    (r : ρ) {v : A → WittField p} (hvAux : M r = v) :
    ξ Z M (lastAux_3 j (Pi.single r 1)) = ξ Z (matrixAux_289 v) (Pi.single ((), j) 1) := by
  rw [hξ.sub Z M ⟨fun _ : Unit => r, fun _ _ _ => rfl⟩ _ hU hM ?_]
  · subst hvAux
    congr 1
    funext q
    obtain ⟨⟨⟩, j'⟩ := q
    show lastAux_3 j (Pi.single r 1) (r, j') =
        (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) ((), j')
    simp [lastAux_3, Pi.single_apply]
  · rintro ⟨r', j'⟩ hr
    have : r' ≠ r := fun h => hr ⟨(), h.symm⟩
    simp [lastAux_3, this]
/-- 用外延性验证Sum.elim恒等式。 -/
theorem elimEq_67 (hξ : BaseSubmZModBotData ζ ξ κ) {A B σ : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p))
    (a : σ × Fin n → ℝ≥0) (hU : LocU fun ω α => Sum.elim Z V α ω) (hw : OrthonormalCond w) :
    ξ Z w a = ξ (Sum.elim Z V) (Matrix.of fun s => Sum.elim (w s) 0) a := by
  let P : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = Sum.inl α then 1 else 0
  have e : ∀ α ω, ∑ β, (P α β : ZMod (p ^ n)) * Sum.elim Z V β ω = Z α ω := fun α ω => by
    simp [P]
  have h := hξ.pull (Sum.elim Z V) P w a hU (by simp only [e]; exact zModToFunGt_6 Z V hU) hw
  simp only [e] at h
  rw [h]
  congr 1
  ext s β
  cases β <;> simp [P, Matrix.mul_apply]
/-- 用归纳法证明OrthonormalCond等条件同时成立。 -/
theorem updateRowEq_4 (hξ : BaseSubmZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (a : σ × Fin n → ℝ≥0) (α : σ)
    (χ : σ → WittField p)
    (hU : LocU fun ω α => Z α ω) (hw : OrthonormalCond w)
    (hlev : ∀ γ m, subMemL (fun j => a (α, j)) m ≤ subMemL (fun j => a (γ, j)) m) (s : Finset σ)
    (hs : α ∉ s) :
    OrthonormalCond (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero, Matrix.updateRow_eq_self]
    exact ⟨hw, rfl⟩
  | @insert γ s hγ ih =>
    have hNeA : α ≠ γ := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨hf, he⟩ := ih fun h => hs (Finset.mem_insert_of_mem h)
    have eq : w.updateRow α (w α + ∑ x ∈ insert γ s, χ x • w x) =
        (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)).updateRow α
          ((w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) α +
            ((p : WittField p) ^ 0 * χ γ) • (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) γ) := by
      ext r x
      by_cases hr : r = α
      · subst hr
        simp [Finset.sum_insert hγ, Matrix.updateRow_ne hNeA.symm, Finset.sum_apply]
        ring_nf
      · simp [Matrix.updateRow_ne hr]
    rw [eq]
    refine ⟨?_, (hξ.mvPDvdEval Z _ a α γ 0 (χ γ) hNeA hU hf fun m => by simpa using hlev γ m).trans he⟩
    simpa using updateRowAux hNeA (χ γ) hf
/-- 按条件分段定义elimAux_123。 -/
def elimAux_123 {A N L : Type} [DecidableEq N] (i : N) : A ⊕ N × L → WittField p :=
  Sum.elim 0 fun q => if q.1 = i then 1 else 0
/-- 用幂运算定义matEqCard。 -/
def matEqCard {A N L : Type} [DecidableEq A] [DecidableEq N] [DecidableEq L] (k : L → A) (c : L → ℕ)
    (t : L → PFC p)
    (i : N) (l : L) : A ⊕ N × L → WittField p :=
  Sum.elim (Pi.single (k l) ((p : WittField p) ^ c l * WittVector.teichmuller p (t l)))
      (Pi.single (i, l) 1)
section Frames
variable {A : Type} [DecidableEq A] {L : ℕ} (k : Fin (L + 1) → A) (c : Fin (L + 1) → ℕ)
  (t : Fin (L + 1) → PFC p)
/-- 按条件分段定义matrixAux_393。 -/
def matrixAux_393 (N : ℕ) : Matrix (Option (Fin (N + 1) × Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1))
    (WittField p) :=
  Matrix.of fun r => r.elim (Sum.elim (singleWittVector k c t) 0) fun q =>
    if q.2 = Fin.last L then elimAux_123 q.1 else matEqCard k c t q.1 q.2
/-- 按条件分段定义comapEqVal。 -/
def comapEqVal {N : ℕ} (i : Fin (N + 1)) (r : Option (Fin (L + 1))) :
    Option (Fin (N + 1) × Fin (L + 1)) :=
  r.elim (some (i, Fin.last L)) fun l => if l = Fin.last L then none else some (i, l)
omit [Fact p.Prime] [NeZero p] in
/-- 化简后证明Function.Injective。 -/
theorem injectiveAux_115 {N : ℕ} (i : Fin (N + 1)) : Function.Injective (comapEqVal (L := L) i) := by
  rintro (_ | l) (_ | l') h
  · rfl
  · simp only [comapEqVal, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [comapEqVal, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [comapEqVal, Option.elim] at h
    split_ifs at h with h1 h2 <;> simp_all
/-- 按条件分段定义matrixAux_517。 -/
def matrixAux_517 {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (WittField p) :=
  Matrix.of fun r => r.elim (elimAux_123 i) fun l => if l =
      Fin.last L then Sum.elim (singleWittVector k c t) 0 else matEqCard k c t i l
/-- 逐点定义matrixAux_546。 -/
def matrixAux_546 {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (WittField p) :=
  Matrix.of fun r => r.elim (elimAux_123 i) (matEqCard k c t i)
/-- 按条件分段定义该量。 -/
def castNonnegCoefficientNorm (r : Option (Fin (L + 1))) : WittField p :=
  r.elim 1 fun l => if l = Fin.last L then 0 else -1
omit [NeZero p] in
/-- 分情形证明matrixAux_517恒等式。 -/
theorem matrixEq_593 {N : ℕ} (i : Fin (N + 1)) : matrixAux_517 k c t i =
    (matrixAux_393 k c t N).submatrix (comapEqVal i) id := by
  ext r x : 2
  rcases r with _ | l
  · simp [matrixAux_517, matrixAux_393, comapEqVal]
  · by_cases hl : l = Fin.last L <;> simp [matrixAux_517, matrixAux_393, comapEqVal, hl]
omit [NeZero p] in
/-- 用归纳法证明matrixAux_546恒等式。 -/
theorem matrixEq_843 {N : ℕ} (i : Fin (N + 1)) : matrixAux_546 k c t i =
    (matrixAux_517 k c t i).updateRow (some (Fin.last L))
    (matrixAux_517 k c t i (some (Fin.last L)) +
      ∑ γ ∈ Finset.univ.erase (some (Fin.last L)),
          (castNonnegCoefficientNorm γ : WittField p) • matrixAux_517 k c t i γ) := by
  rw [Finset.sum_erase _ (by simp [castNonnegCoefficientNorm])]
  have hNeA : ∀ m : Fin L, Fin.last L ≠ m.castSucc := fun m => (Fin.castSucc_ne_last m).symm
  ext r x : 2
  rcases r with _ | l
  · simp [matrixAux_546, matrixAux_517, Matrix.updateRow_apply]
  · by_cases hl : l = Fin.last L
    · subst hl
      rcases x with a | ⟨i', l'⟩
      · simp [matrixAux_546, matrixAux_517, castNonnegCoefficientNorm, matEqCard, elimAux_123, singleWittVector, Fintype.sum_option,
            Finset.sum_apply,
          Fin.sum_univ_castSucc]
      · simp [matrixAux_546, matrixAux_517, castNonnegCoefficientNorm, matEqCard, elimAux_123, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc, Pi.single_apply]
        by_cases hi : i' = i
        · subst hi
          induction l' using Fin.lastCases with
          | last => simp [hNeA]
          | cast m => simp [Fin.castSucc_inj, Finset.filter_eq, Fin.castSucc_ne_last]
        · simp [hi]
    · simp [matrixAux_546, matrixAux_517, hl, Matrix.updateRow_apply]
omit [NeZero p] in
/-- 用归纳法证明OrthonormalCond。 -/
theorem matrixAux_352 (N : ℕ) (hw : OrthonormalCond (matrixAux_289 (singleWittVector k c t))) :
    OrthonormalCond (matrixAux_393 k c t N) := by
  have hw0 := LinearIndependent.ne_zero () hw
  unfold OrthonormalCond
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ x, ∑ r, g r * (matrixAux_393 k c t N r x).coeff 0 = 0 := fun x => by
    simpa [Finset.sum_apply] using congrFun hg x
  have hsetAux : ∀ i, g (some (i, Fin.last L)) = 0 := fun i => by
    have := ev (Sum.inr (i, Fin.last L))
    rw [Fintype.sum_eq_single (some (i, Fin.last L))] at this
    · simpa [matrixAux_393, elimAux_123] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [matrixAux_393]
      · by_cases hl : l' = Fin.last L
        · subst hl
          have hi : i' ≠ i := fun h => hr (h ▸ rfl)
          simp [matrixAux_393, elimAux_123, Ne.symm hi]
        · simp [matrixAux_393, matEqCard, hl]
  have coreAux_95 : ∀ i (m : Fin L), g (some (i, m.castSucc)) = 0 := fun i m => by
    have := ev (Sum.inr (i, m.castSucc))
    rw [Fintype.sum_eq_single (some (i, m.castSucc))] at this
    · simpa [matrixAux_393, matEqCard, Fin.castSucc_ne_last] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [matrixAux_393]
      · by_cases hl : l' = Fin.last L
        · subst hl
          by_cases hi : i' = i
          · subst hi
            simp [hsetAux]
          · simp [matrixAux_393, elimAux_123, Ne.symm hi]
        · have hq : (i, m.castSucc) ≠ (i', l') := fun h => hr (h ▸ rfl)
          simp [matrixAux_393, matEqCard, hl, Pi.single_eq_of_ne hq]
  have hsome : ∀ q, g (some q) = 0 := by
    rintro ⟨i, l⟩
    induction l using Fin.lastCases with
    | last => exact hsetAux i
    | cast m => exact coreAux_95 i m
  have hnone : g none = 0 := by
    by_contra h
    refine hw0 (funext fun a => ?_)
    have := ev (Sum.inl a)
    simpa [Fintype.sum_option, hsome, matrixAux_393, matrixAux_289, h] using this
  rintro (_ | q)
  · exact hnone
  · exact hsome q
/-- 按条件分段定义elimAux_118。 -/
def elimAux_118 (N : ℕ) (i : Fin (N + 1)) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun q => if q.1 = i then 1 else 0
/-- 逐点定义elimAux_105。 -/
def elimAux_105 (N : ℕ) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun _ => ((N + 1 : ℕ) : ℝ≥0)⁻¹
omit [Fact p.Prime] [NeZero p] in
/-- 分情形证明和式恒等式。 -/
theorem sumGeElim (N : ℕ) (j : Fin n) :
    ∑ i, lastAux_3 j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimAux_118 (L := L) N i) = lastAux_3 j (elimAux_105 N) := by
  funext ⟨r, j'⟩
  simp only [lastAux_3, Finset.sum_apply]
  by_cases h : j' = j
  · rcases r with _ | ⟨i', l⟩
    · simp [h, elimAux_118, elimAux_105]
    · simp [h, elimAux_118, elimAux_105]
  · simp [h]
variable {ζ : BotCases W n} {ξ : SubmZModCarrier W n} {κ : ℝ}
/-- 分情形证明elimMatrix_3恒等式。 -/
theorem elimMatrixEqElim (hξ : BaseSubmZModBotData ζ ξ κ) [Fintype A] (Z : A → MSS → ZMod (p ^ n)) {N : ℕ}
    (V : Fin (N + 1) × Fin (L + 1) → MSS → ZMod (p ^ n)) (j : Fin n)
    (hU : LocU fun ω α => Sum.elim Z V α ω)
    (hw : OrthonormalCond (matrixAux_289 (singleWittVector k c t))) (i : Fin (N + 1)) :
    elimMatrix_3 ξ Z V k c t j i = ξ (Sum.elim Z V) (matrixAux_393 k c t N) (lastAux_3 j (elimAux_118 N i)) := by
  have hB := matrixAux_352 k c t N hw
  have hF : OrthonormalCond (matrixAux_517 k c t i) := by
    rw [matrixEq_593]
    exact hB.comp _ (injectiveAux_115 i)
  obtain ⟨hG, logSc⟩ := updateRowEq_4 hξ (Sum.elim Z V) (matrixAux_517 k c t i) (lastAux_3 j 1)
      (some (Fin.last L)) castNonnegCoefficientNorm
    hU hF (fun _ _ => by simp [lastAux_3]) (Finset.univ.erase (some (Fin.last L)))
        (Finset.notMem_erase _ _)
  rw [← matrixEq_843] at hG logSc
  have mulLeAdd : (fun l => ξ (Sum.elim Z V) (matrixAux_289 (matEqCard k c t i l)) (Pi.single ((), j) 1)) =
      fun l => ξ (Sum.elim Z V) (matrixAux_546 k c t i) (lastAux_3 j (Pi.single (some l) 1)) :=
    funext fun l => (singleEqMatrix_4 hξ _ _ hU hG j (some l) (v := matEqCard k c t i l) rfl).symm
  change (APF.RMA.box (ξ (Sum.elim Z V) (matrixAux_289 (elimAux_123 i)) (Pi.single ((), j) 1)) (ResGeo.boxSum Finset.univ (fun l =>
        ξ (Sum.elim Z V) (matrixAux_289 (matEqCard k c t i l)) (Pi.single ((), j) 1)))) = _
  rw [mulLeAdd, ← singleEqMatrix_4 hξ _ _ hU hG j none (v := elimAux_123 i) rfl, spanEqSum_7 hξ _ _ hU hG,
      ← hξ.add _ _ _ _ hU hG]
  have hsum : lastAux_3 j (Pi.single none 1) + ∑ l, lastAux_3 j (Pi.single (some l) 1) =
      lastAux_3 j (1 : Option (Fin (L + 1)) → ℝ≥0) := by
    funext ⟨r, j'⟩
    simp only [lastAux_3, Pi.add_apply, Finset.sum_apply]
    by_cases h : j' = j
    · rcases r with _ | l <;> simp [h, Pi.single_apply]
    · simp [h]
  rw [hsum, logSc, hξ.sub _ (matrixAux_393 k c t N) ⟨comapEqVal i, injectiveAux_115 i⟩ _ hU hB ?_]
  · congr 1
    · exact matrixEq_593 k c t i
    funext ⟨r, j'⟩
    show lastAux_3 j 1 (r, j') = lastAux_3 j (elimAux_118 N i) (comapEqVal i r, j')
    by_cases h : j' = j
    · rcases r with _ | l
      · simp [lastAux_3, elimAux_118, comapEqVal, h]
      · by_cases hl : l = Fin.last L <;> simp [lastAux_3, elimAux_118, comapEqVal, h, hl]
    · simp [lastAux_3, h]
  · rintro ⟨r, j'⟩ hr
    rcases r with _ | ⟨i', l⟩
    · exact absurd ⟨some (Fin.last L), by simp [comapEqVal]⟩ hr
    · by_cases hi : i' = i
      · subst hi
        by_cases hl : l = Fin.last L
        · exact absurd ⟨none, by simp [comapEqVal, hl]⟩ hr
        · exact absurd ⟨some l, by simp [comapEqVal, hl]⟩ hr
      · simp [lastAux_3, elimAux_118, hi]
end Frames
end PrimeNeZeroCond_41
open PrimeNeZeroCond_41 in
/-- 逐点验证PrimeNeZeroCond_41。 -/
theorem absurdMatrix : PrimeNeZeroCond_41 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z N L V k c t j hU hw
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := by
    rcases L with _ | L
    · exact absurd (funext fun a => by simp [matrixAux_289, singleWittVector]) (LinearIndependent.ne_zero () hw)
    · exact ⟨L, rfl⟩
  have hB := matrixAux_352 k c t N hw
  have hfunCore : (fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimMatrix_3 ξ Z V k c t j i) =
      fun i => ξ (Sum.elim Z V) (matrixAux_393 k c t N) (lastAux_3 j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimAux_118 N i)) :=
    funext fun i => by rw [elimMatrixEqElim k c t hξ Z V j hU hw i, smulApplySmulEqMulEq_5, hξ.smul _ _ _ _ hU hB]
  rw [hfunCore, spanEqSum_7 hξ _ _ hU hB, sumGeElim,
    (elimEq_67 hξ Z V _ _ hU hw).trans (singleEqMatrix_4 hξ _ _ hU hB j none
        (v := Sum.elim (singleWittVector k c t) 0) rfl).symm,
    intIoi, ← matEqPow, ← matEqPow, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB,
        hξ.gram _ _ _ _ hU hB,
    sumEq_295, sumEq_295, sumEq_295]
  apply le_of_eq
  simp [Fintype.sum_option, elimAux_105, Pi.single_apply]
  field_simp
  ring
end Arithmetic.AllDegreesForm.FibreTransport
end
end

/- P.M35071 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamSubmCond_9
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
/-- 改写后证明系数恒等式。 -/
theorem coeffEqRange_2 {i : ℕ} (hi : i ≠ 0) {x y : WittField p} (h : (p : WittField p) ^ i ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg WittVector.constantCoeff hc
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hi, zero_mul,
      sub_eq_zero] at e
  exact e
/-- 改写后证明IsUnit。 -/
theorem isUnitZMod_4 {z : ℤ} (hz : ((z : WittField p)).coeff 0 ≠ 0) (N : ℕ) :
    IsUnit (z : ZMod (p ^ (N + 1))) := by
  have hz' : (z : PFC p) ≠ 0 := by
    have e : ((z : WittField p)).coeff 0 = (z : PFC p) :=
        map_intCast (WittVector.constantCoeff (p := p) (R := PFC p)) z
    rwa [e] at hz
  rw [ResGeo.isUnitIffMod, ResGeo.digitAt, pow_zero, Nat.div_one, ZMod.natCast_val,
    ZMod.cast_intCast (dvd_pow_self p N.succ_ne_zero)]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hz' ((CharP.intCast_eq_zero_iff (PFC p) p z).2 h0)
/-- 逐点验证LocU。 -/
theorem zModGt6 {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) :
    LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (↑ha.unit⁻¹ * y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same,
        ← mul_assoc,
      ha.mul_val_inv, one_mul]⟩
  exact hZImpl.comp (ResGeo.cardEqSubtype f hf)
/-- 化简后证明OrthonormalCond。 -/
theorem matrixAux_136 : OrthonormalCond (1 : Matrix Unit Unit (WittField p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this
/-- 逐点验证OrthonormalCond。 -/
theorem matrixSingle_4 {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → WittField p)
    (hr : (r a).coeff 0 ≠ 0) :
    OrthonormalCond (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (WittField p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → WittField p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold OrthonormalCond
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply, hab,
        ite_false,
      WittVector.zero_coeff, mul_zero, add_zero] at ha
    exact (mul_eq_zero.1 ha).resolve_right hr
  subst hs
  have hb := congrFun h b
  simpa using hb
section Rule
variable [NeZero p] {W : ResGG p} {ζ : BotCases W n} {ξ : SubmZModCarrier W n} {κ : ℝ}
/-- 改写后证明Matrix.of恒等式。 -/
theorem matrixEqZMod (F : BaseSubmZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n)))
    (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : WittField p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hZImpl (zModGt6 hZImpl L ha) matrixAux_136
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (zModGt6 hZImpl L ha)] at h
  rw [h]
  rfl
/-- 分情形证明Matrix.of恒等式。 -/
theorem matrixEq_489 (F : BaseSubmZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (r s : A → WittField p) (hw : OrthonormalCond (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) =
        ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i →
      (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ hZImpl hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]
/-- 分情形证明幂恒等式。 -/
theorem matrixEq_657 (F : BaseSubmZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) {a b : A} (hab : a ≠ b) (r : A → WittField p) (hr : (r a).coeff 0 ≠ 0)
    (x : WittField p)
    {i : ℕ} (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => r + ((p : WittField p) ^ i * x) • Pi.single b 1)
        (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  have hr' : ((r + ((p : WittField p) ^ i * x) • Pi.single b 1 : A → WittField p) a).coeff 0 ≠ 0 := by
    simpa [Pi.single_apply, hab] using hr
  have hlev : ∀ k, subMemL (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + i) ≤
      subMemL (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold subMemL
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.mvPDvdEval Z (Matrix.of ![r, Pi.single b 1]) _ 0 1 i x (by decide) hZImpl
      (matrixSingle_4 hab r hr) hlev
  have row : (Matrix.of ![r, Pi.single b 1]).updateRow 0
      ((Matrix.of ![r, Pi.single b 1]) 0 + ((p : WittField p) ^ i * x) •
          (Matrix.of ![r, Pi.single b 1]) 1) =
      Matrix.of ![r + ((p : WittField p) ^ i * x) • Pi.single b 1, Pi.single b 1] := by
    ext α l
    fin_cases α <;> simp
  rw [row] at sh
  rw [← matrixEq_489 F hZImpl _ _ (matrixSingle_4 hab r hr), ← sh,
      matrixEq_489 F hZImpl _ _ (matrixSingle_4 hab _ hr')]
/-- 用归纳法证明Matrix.of恒等式。 -/
theorem matrixEq_854 (F : BaseSubmZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (w : A → WittField p) (r : A → ℤ) {k₀ : A}
    (hk₀ : (w k₀).coeff 0 ≠ 0) {i : ℕ}
    (hi : i ≠ 0) (hwr : ∀ k, (p : WittField p) ^ i ∣ w k - r k) (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ β => (r β : WittField p)) (Pi.single ((), j) 1) := by
  have hc : IsUnit (w k₀) := WittVector.isUnit_of_coeff_zero_ne_zero _ hk₀
  have hrc : ((r k₀ : WittField p)).coeff 0 = (w k₀).coeff 0 := (coeffEqRange_2 hi (hwr k₀)).symm
  obtain ⟨v, hvAux⟩ : ∃ v : WittField p, w k₀ * v = 1 := ⟨_, hc.mul_val_inv⟩
  obtain ⟨u, starProjectionAux⟩ : ∃ u : WittField p, u = (r k₀ : WittField p) * v := ⟨_, rfl⟩
  have huc : u * w k₀ = r k₀ := by rw [starProjectionAux, mul_assoc, mul_comm v, hvAux, mul_one]
  have hu : IsUnit u := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero u fun h0 => hk₀ ?_
    have e := congrArg WittVector.constantCoeff huc
    rw [map_mul] at e
    change u.coeff 0 * (w k₀).coeff 0 = ((r k₀ : WittField p)).coeff 0 at e
    rw [h0, zero_mul, hrc] at e
    exact e.symm
  have hw : OrthonormalCond (Matrix.of fun _ : Unit => w) :=
    linearIndependent_unique_iff.2 fun h => hk₀ (by simpa using congrFun h k₀)
  have scale : ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) :=
    F.unit Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) (fun _ => u) hZImpl hw fun _ => hu
  rw [← scale]
  have hd : ∀ k, (p : WittField p) ^ i ∣ (r k : WittField p) - u * w k := by
    intro k
    have e : (r k : WittField p) - u * w k = -(w k - r k) + (w k₀ - r k₀) * v * w k := by
      linear_combination (-(w k)) * starProjectionAux + (-(w k)) * hvAux
    rw [e]
    exact (hwr k).neg_right.add (((hwr k₀).mul_right _).mul_right _)
  choose y hy using hd
  obtain ⟨x, hx⟩ : ∃ x : A → WittField p, x = fun k => if k = k₀ then 0 else y k := ⟨_, rfl⟩
  have hx₀ : x k₀ = 0 := by simp [hx]
  have hCoeffDistinct_7 : (u * w k₀).coeff 0 ≠ 0 := by
    rw [huc, hrc]
    exact hk₀
  have step : ∀ T : Finset A, ξ Z (Matrix.of fun _ : Unit =>
      (fun k => u * w k) + ∑ b ∈ T, ((p : WittField p) ^ i * x b) • Pi.single b 1)
          (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert b T hbT ih =>
      rw [Finset.sum_insert hbT, add_left_comm, add_comm (((p : WittField p) ^ i * x b) • Pi.single b 1)]
      by_cases hb : b = k₀
      · subst hb
        rw [hx₀, mul_zero, zero_smul, add_zero, ih]
      · have zero : (∑ b' ∈ T, ((p : WittField p) ^ i * x b') • (Pi.single b' 1 : A → WittField p))
            k₀ = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun b' _ => ?_
          by_cases e : b' = k₀
          · subst e
            simp [hx₀]
          · simp [Ne.symm e]
        rw [matrixEq_657 F hZImpl (Ne.symm hb) _
            (by rw [Pi.add_apply, zero, add_zero]; exact hCoeffDistinct_7) _ j hj, ih]
  rw [← step Finset.univ]
  congr 2
  funext _ k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hk : k = k₀
  · subst hk
    rw [hx₀, mul_zero, add_zero]
    exact huc
  · rw [show x k = y k by simp [hx, hk], ← hy k]
    ring
end Rule
/-- 化简后证明和式恒等式。 -/
theorem polynomialEqEqZMod_6 {A : Type} [Fintype A] {j N : ℕ} (h : j ≤ N) (L : A → ℤ) (Z : A → ZMod (p ^ N)) :
    ResGeo.lowDigits p j (∑ β, (L β : ZMod (p ^ N)) * Z β) = ∑ β,
        (L β : ZMod (p ^ j)) * ResGeo.lowDigits p j (Z β) := by
  simp only [ResGeo.polyEqMod h, map_sum, map_mul, map_intCast]
section Dense
variable [NeZero p] {W : ResGG p} {D : DigMod W} (S : PrSys D) (U : Set ℝ) [W.IsDense]
/-- 由整数约束推出和式恒等式。 -/
theorem gamEq_28 (hγ : WinWt p (gam U)) {m o : ℕ} (ho : o < m + 1) {L : MSS → ZMod (p ^ (m + 1))}
    (hL : LocU fun ω (_ : Unit) => L ω) :
    S.gramEqDet (gam U) (o + 1) (fun _ : Unit => fun ω => ResGeo.lowDigits p (o + 1) (L ω))
        (Pi.single ((), Fin.last o) 1) =
      S.gramEqDet (gam U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : LocU fun ω (_ : Unit) => ResGeo.lowDigits p (o + 1) (L ω) :=
    polyIdGt hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.finsupp3 hγ hL', S.finsupp3 hγ hL, Fin.val_last]
  rw [← S.addFilterEq (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl
end Dense
end LamSubmCond_9
open LamSubmCond_9 in
/-- 用反证法证明LamSubmCond_9。 -/
theorem lamCoeff : LamSubmCond_9 := by
  intro p _ _ W _ D S U lam m _ _ ok o ho ξ finIdx hξ hAevalIffEval A _ _ Z w hZImpl hw hr
  choose r hr using hr
  obtain ⟨k₀, hk₀⟩ : ∃ k, (w () k).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact (linearIndependent_unique_iff.1 hw) (funext fun k => h k)
  have hrk : ((r k₀ : WittField p)).coeff 0 ≠ 0 := by
    rwa [← coeffEqRange_2 (Nat.succ_ne_zero o) (hr k₀)]
  have hZ' : LocU fun ω α => ResGeo.lowDigits p (o + 1) (Z α ω) :=
    polyIdGt hZImpl (k := fun _ => o + 1) fun _ => by omega
  have low := hAevalIffEval.1.1.congr (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w
      (Matrix.of fun _ β => (r β : WittField p))
    (Pi.single ((), Fin.last o) 1) hZ' hw fun _ l => hr l
  have h1 := low.trans (matrixEqZMod hAevalIffEval.2 hZ' r (isUnitZMod_4 hrk o) _)
  have h2 := (matrixEq_854 hξ.2 hZImpl (w ()) r hk₀ (Nat.succ_ne_zero o) hr ⟨o, ho⟩ (by simp)).trans
    (matrixEqZMod hξ.2 hZImpl r (isUnitZMod_4 hrk m) _)
  have e : (fun ω => ∑ β, (r β : ZMod (p ^ (o + 1))) * ResGeo.lowDigits p (o + 1) (Z β ω)) =
      fun ω => ResGeo.lowDigits p (o + 1) (∑ β, (r β : ZMod (p ^ (m + 1))) * Z β ω) :=
    funext fun ω => (polynomialEqEqZMod_6 (by omega) r fun β => Z β ω).symm
  rw [e] at h1
  exact h1.trans ((gamEq_28 S U ok.pf ho (zModGt6 hZImpl r (isUnitZMod_4 hrk m))).trans h2.symm)
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace ArithAllDegreesFormCond_53
variable {p : ℕ}
/-- 逐点定义toNatSimpAll。 -/
def toNatSimpAll : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
/-- 由定义得toNatSimpAll为零。 -/
@[simp] theorem valueEqZero_630 : toNatSimpAll false = 0 := rfl
/-- 由定义得toNatSimpAll为一。 -/
@[simp] theorem oneEq_147 : toNatSimpAll true = 1 := rfl
/-- 化简后证明和式恒等式。 -/
theorem finsupp7 {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • bVec (toNatSimpAll k) : VecPow p m) =
        bVec (toNatSimpAll l) := by
  cases l <;> simp
/-- 逐点验证和式恒等式。 -/
theorem updateEqSubmZMod {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => isHomE ι (bVec (toNatSimpAll k) : VecPow p m)) l
      (isHomE ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • bVec (toNatSimpAll k) :
               VecPow p m)) =
      submZMod_20 (isHomE ι (bVec 0 : VecPow p m)) (isHomE ι (bVec 1 : VecPow p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [submZMod_20, Function.update]
/-- 逐点验证LocU。 -/
theorem submZModGt_6 [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    LocU (fun ω b => submZMod_20 (isHomE ι (bVec 0 : VecPow p m)) (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) := by
  have h := (matModGt (ι := ι) (1 : stabPow p m) 2).comp
    (ResGeo.uniqueSymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submZMod_20, ResGeo.column, Equiv.arrowCongr, finTwoEquiv]
variable [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W}
/-- 改写后证明S.wittLow恒等式。 -/
theorem lamEqAdd (S : PrSys D) {γ : ℝ → ℝ≥0} (hγ : WinWt p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ)
    {u : VecPow p m}
    (hu : SgRk u) : S.wittLow γ lam ι (eval2 u) = S.G γ (m + 1) (m + 1) (isHomE ι u) := by
  rw [show eval2 u = isHomMap u (m + 1) from (addEqSpan u).symm, S.lamEqVec (smSingleton _ _), S.wittEqAdd hγ hu le_rfl]
end ArithAllDegreesFormCond_53
open ArithAllDegreesFormCond_53 in
/-- 逐点验证该结论。 -/
theorem lamHunif : ArithAllDegreesFormCond_53 := by
  intro lamHunif_4 hz p _ _ W _ D S U lam m hU hI ok o ho ξ finIdx ι Za hξ hAevalIffEval hred hDepPos_3 hunif
  classical
  have hNeA : ∀ a b, elimBind p a ι 1 ≠ elimBind p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := isHomE ι (bVec 1 : VecPow p m)
  have hAlgebraMapEqBy : ResGeo.LocU Za := by
    have := (ResGeo.iffIndep.1 hunif).1 false
    convert this using 1
    funext ω
    simp [submZMod_20]
  obtain ⟨I, hI1, hFinTwoEquiv⟩ := hDepPos_3
  obtain ⟨h, hAevalEq_4, hh⟩ := ResGeo.conj (Z := isHomE ι (bVec 0 : VecPow p m)) (Z' := Za)
      (I := insert (elimBind p m ι 0) I)
    (dependsSF (Finset.mem_insert_self _ _))
        (hFinTwoEquiv.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (ResGeo.ExpDep.bothA (lowDepends smSF7) hAlgebraMapEqBy)
  have hd1Core : Disjoint ({elimBind p m ι 1} : Finset MAI) (insert (elimBind p m ι 0) I) := by
    simp [hI1, hNeA]
  have hX : ResGeo.moveVar h X = X :=
    ResGeo.Renaming.zId2 hAevalEq_4 hd1Core.symm (dependsSF (Finset.mem_singleton_self _))
  obtain ⟨N, hN, hupAux, hdn⟩ := hξ.1.2 ι toNatSimpAll true (fun k => if k = true then 1 else 0) (by simp)
  rw [updateEqSubmZMod] at hN
  have hM := lamHunif_4 p W (m + 1) (S.gramEqDet (gam U) (m + 1)) ξ _ true N h (submZModGt_6 ι)
    (fun a => (S.lam3 ok.pf ok.le).zMod_5 _ a h (submZModGt_6 ι))
        (fun w a hw => hξ.2.zMod_5 _ w a h (submZModGt_6 ι) hw) hN
  have heq : (fun α => ResGeo.moveVar h (submZMod_20 (isHomE ι (bVec 0 : VecPow p m)) X 0 α)) =
      submZMod_20 Za X 0 := by
    funext b ω
    cases b
    · simpa [submZMod_20] using congrFun hh ω
    · simpa [submZMod_20] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨MatMod.map (W.rank_act h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [hupAux, finsupp7, oneEq_147, lamEqAdd S ok.pf lam ι smSF7,
      (S.eqvReflMat ok.pf le_rfl).eqv h _ (lowDepends smSF7)]
    exact congrArg _ hX
  · change h • N.degEv = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ hAevalEq_4 hd1Core
  have hredX : ResGeo.LocU fun ω => ResGeo.lowDigits p (o + 1) (X ω) := by
    have := (ResGeo.iffIndep.1 (polyIdGt hunif
        (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [submZMod_20] using this
  obtain ⟨h', hHhConj, hh'⟩ := ResGeo.conj (Z := isHomE ι (bVec 1 : VecPow p o))
      (Z' := fun ω => ResGeo.lowDigits p (o + 1) (X ω))
    (I := {elimBind p o ι 1, elimBind p m ι 1}) (dependsSF (by simp))
    (fun x y hxy => congrArg (ResGeo.lowDigits p (o + 1))
        (dependsSF (I := {elimBind p o ι 1, elimBind p m ι 1}) (by simp) hxy))
    (ResGeo.ExpDep.bothA (lowDepends smSF7) hredX)
  have hd2Core : Disjoint ({elimBind p o ι 0} : Finset MAI) {elimBind p o ι 1, elimBind p m ι 1} := by
    simp [fun a b => (hNeA a b).symm]
  have hE0 : ResGeo.moveVar h' (isHomE ι (bVec 0 : VecPow p o)) = isHomE ι (bVec 0 : VecPow p o) :=
    ResGeo.Renaming.zId2 hHhConj hd2Core.symm (dependsSF (Finset.mem_singleton_self _))
  obtain ⟨N', hN', hNormEq, hDistEqBy_17⟩ := hAevalIffEval.1.2 ι toNatSimpAll false (fun k => if k = false then 1 else 0)
      (by simp)
  rw [updateEqSubmZMod] at hN'
  have hM' := lamHunif_4 p W (o + 1) (S.gramEqDet (gam U) (o + 1)) finIdx _ false N' h' (submZModGt_6 ι)
    (fun a => (S.lam3 ok.pf ok.le).zMod_5 _ a h' (submZModGt_6 ι))
    (fun w a hw => hAevalIffEval.2.zMod_5 _ w a h' (submZModGt_6 ι) hw) hN'
  have heq' : (fun α => ResGeo.moveVar h'
      (submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 α)) =
      fun b ω => ResGeo.lowDigits p (o + 1) (submZMod_20 Za X 0 b ω) := by
    funext b ω
    cases b
    · simpa [submZMod_20] using (congrFun hE0 ω).trans (congrFun hred ω).symm
    · simpa [submZMod_20] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨MatMod.map (W.rank_act h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [hNormEq, finsupp7, valueEqZero_630, lamEqAdd S ok.pf lam ι smSF7,
      (S.eqvReflMat ok.pf le_rfl).eqv h' _ (lowDepends smSF7), hE0]
  · change h' • N'.degEv = _
    rw [hDistEqBy_17]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ hHhConj hd2Core
end Arithmetic.AllDegreesForm.FibreTransport
end
end
end

/- P.M34899 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamCond_12
variable {p : ℕ} [Fact p.Prime] [NeZero p]
/-- 按条件分段定义matrixAux_544。 -/
def matrixAux_544 {A : Type} [DecidableEq A] (a b : A) : Matrix Bool A ℤ :=
  Matrix.of fun β k => if k = (bif β then b else a) then 1 else 0
omit [Fact p.Prime] [NeZero p] in
/-- 逐点验证和式恒等式。 -/
theorem matrixEqSubmZMod {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (Z : A → MSS → ZMod (p ^ n))
    (a b : A) :
    (fun β ω => ∑ k, ((matrixAux_544 a b β k : ℤ) : ZMod (p ^ n)) * Z k ω) =
        submZMod_20 (Z a) (Z b) 0 := by
  funext β ω
  cases β <;> simp [matrixAux_544, submZMod_20]
omit [NeZero p] in
/-- 分情形证明秩恒等式。 -/
theorem wEq_37 {A : Type} [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b)
    (y : WittField p)
    (w : Matrix Unit A (WittField p)) (ha : w () a = 1) (hb : w () b = y)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) :
    matrixFinrank y * (matrixAux_544 a b).map (Int.cast : ℤ → WittField p) = w := by
  ext u k
  obtain rfl : u = () := rfl
  by_cases hka : k = a
  · subst hka
    simp [Matrix.mul_apply, matrixFinrank, matrixAux_544, hab, ha]
  · by_cases hkbCore : k = b
    · subst hkbCore
      simp [Matrix.mul_apply, matrixFinrank, matrixAux_544, hka, hb]
    · simp [Matrix.mul_apply, matrixFinrank, matrixAux_544, hka, hkbCore, h0 k hka hkbCore]
omit [NeZero p] in
/-- 化简后证明OrthonormalCond。 -/
theorem matrixFinrank_2 (y : WittField p) : OrthonormalCond (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h0 => ?_
  simpa [matrixFinrank] using congrFun h0 false
omit [Fact p.Prime] in
/-- 逐点验证LocU。 -/
theorem submZModGt_16 {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) {a b : A} (hab : a ≠ b) : LocU fun ω β =>
             submZMod_20 (Z a) (Z b) 0 β ω := by
  have h := hZImpl.comp (ResGeo.cardEqSubtype (AddMonoidHom.pi fun β : Bool =>
    Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (bif β then b else a)) fun c =>
      ⟨fun k => if k = b then c true else if k = a then c false else 0, by
        funext β
        cases β <;> simp [hab]⟩)
  convert h using 1
  funext ω β
  cases β <;> simp [submZMod_20]
/-- 用幂运算定义zMod_45。 -/
def zMod_45 (o m : ℕ) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) : ZMod (p ^ (m + 1)) :=
  ((x.val + p ^ (o + 1) * v.val : ℕ) : ZMod (p ^ (m + 1)))
omit [Fact p.Prime] in
/-- 由整数约束推出幂的上界。 -/
theorem powStrictBound_33 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    x.val + p ^ (o + 1) * v.val < p ^ (m + 1) := by
  have hx := ZMod.val_lt x
  have hvAux : v.val + 1 ≤ p ^ (m - o) := ZMod.val_lt v
  calc x.val + p ^ (o + 1) * v.val < p ^ (o + 1) * (v.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ p ^ (o + 1) * p ^ (m - o) := Nat.mul_le_mul_left _ hvAux
    _ = p ^ (m + 1) := by rw [← pow_add]; congr 1; omega
omit [Fact p.Prime] in
/-- 改写后证明zMod_45恒等式。 -/
theorem zModEqPow_7 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    (zMod_45 o m x v).val = x.val + p ^ (o + 1) * v.val := by
  rw [zMod_45, ZMod.val_natCast, Nat.mod_eq_of_lt (powStrictBound_33 h x v)]
/-- 用外延性验证Function.Bijective。 -/
theorem bijectiveGtZMod_6 {o m : ℕ} (h : o ≤ m) :
    Function.Bijective fun nodeA : ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o)) =>
        zMod_45 o m nodeA.1 nodeA.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => ?_, ?_⟩
  · have e' := congrArg ZMod.val e
    simp only [zModEqPow_7 h] at e'
    have pos : 0 < p ^ (o + 1) := pow_pos (Fact.out : p.Prime).pos _
    have h1 : a.1.val = b.1.val := by
      have := congrArg (· % p ^ (o + 1)) e'
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : a.2.val = b.2.val := by
      rw [h1] at e'
      exact Nat.eq_of_mul_eq_mul_left pos (by omega)
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add]
    congr 1
    omega
omit [NeZero p] in
/-- 改写后证明和式恒等式。 -/
theorem polynomialEqEqX_2 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    ResGeo.lowDigits p (o + 1) (zMod_45 o m x v) = x := by
  rw [ResGeo.lowDigits, zModEqPow_7 h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      (add_zero),
    ZMod.natCast_zmod_val]
/-- 逐点定义submZMod_97。 -/
def submZMod_97 (p o m : ℕ) : MSS → ZMod (p ^ (m + 1)) := fun ω =>
  zMod_45 o m (ResGeo.coordVar (p ^ (o + 1)) 0 ω)
    (ZMod.castHom (pow_dvd_pow p (by omega : m - o ≤ m + 1)) (ZMod (p ^ (m - o)))
        (ResGeo.coordVar (p ^ (m + 1)) 2 ω))
omit [Fact p.Prime] [NeZero p] in
/-- 改写后证明DependsOn。 -/
theorem dependsOnSubmZMod_3 (o m : ℕ) :
    DependsOn (submZMod_97 p o m) (({ResGeo.coordIdx (p ^ (o + 1)) 0, ResGeo.coordIdx (p ^ (m + 1)) 2} :
        Finset MAI) : Set MAI) :=
  fun x y e => by
    simp only [submZMod_97, ResGeo.coordVar]
    rw [e _ (by simp), e _ (by simp)]
/-- 改写后证明DependsOn。 -/
theorem dependsCoord2 (q l : ℕ) :
    DependsOn (ResGeo.coordVar q l) (({ResGeo.coordIdx q l} : Finset MAI) : Set MAI) :=
  fun x y e => by
    simp only [ResGeo.coordVar]
    rw [e _ (by simp)]
/-- 由2推出Disjoint。 -/
theorem disjoint4 {q q' l l' : ℕ} (h : l ≠ l') :
    Disjoint ({ResGeo.coordIdx q l} : Finset MAI) {ResGeo.coordIdx q' l'} :=
  Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
/-- 逐点验证LocU。 -/
theorem submZModGt_13 {o m : ℕ} (h : o ≤ m) :
    LocU fun ω b => submZMod_20 (submZMod_97 p o m) (ResGeo.coordVar (p ^ (m + 1)) 1) 0 b ω := by
  have two : ∀ k, 2 ≤ p ^ (k + 1) := fun k =>
    (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero k) p)
  have submAux_54 : ∀ k l : ℕ, LocU (ResGeo.coordVar (p ^ (k + 1)) l) := fun k l =>
    (ResGeo.iffIndep.1 (ResGeo.coordGt (two k) (σ := Unit)
        ⟨fun _ => l, fun _ _ _ => rfl⟩)).1 ()
  have hAddSubgroupBound : LocU (ResGeo.pairV (ResGeo.coordVar (p ^ (o + 1)) 0)
      (ResGeo.coordVar (p ^ (m + 1)) 2)) :=
    ResGeo.indepIff.2 ⟨submAux_54 o 0, submAux_54 m 2,
      ResGeo.indepA (dependsCoord2 _ _) (dependsCoord2 _ _)
          (disjoint4 (by decide))⟩
  have hallAux : LocU (ResGeo.pairV (ResGeo.pairV (ResGeo.coordVar (p ^ (o + 1)) 0)
      (ResGeo.coordVar (p ^ (m + 1)) 2))
      (ResGeo.coordVar (p ^ (m + 1)) 1)) :=
    ResGeo.indepIff.2 ⟨hAddSubgroupBound, submAux_54 m 1, ResGeo.indepA
      (ResGeo.ExpDep.dependsOnA (dependsCoord2 _ _) (dependsCoord2 _ _))
          (dependsCoord2 _ _)
      (Finset.disjoint_union_left.2 ⟨disjoint4 (by decide), disjoint4 (by decide)⟩)⟩
  have hd : p ^ (m - o) ∣ p ^ (m + 1) := pow_dvd_pow p (by omega)
  let φ : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m + 1))) × ZMod (p ^ (m + 1)) →+
      (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) :=
    ((AddMonoidHom.id _).prodMap (ZMod.castHom hd (ZMod (p ^ (m - o)))).toAddMonoidHom).prodMap
        (AddMonoidHom.id _)
  have hφ : Function.Surjective φ := by
    rintro ⟨⟨x, v⟩, w⟩
    obtain ⟨u, rfl⟩ := ZMod.castHom_surjective hd v
    exact ⟨((x, u), w), rfl⟩
  let e : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) ≃
      (Bool → ZMod (p ^ (m + 1))) :=
    ((Equiv.ofBijective _ (bijectiveGtZMod_6 h)).prodCongr (Equiv.refl _)).trans
        (Equiv.boolArrowEquivProd _).symm
  have hu := (hallAux.comp (ResGeo.cardEqSubtype φ hφ)).comp (ResGeo.uniqueSymmApply e)
  convert hu using 1
  funext ω b
  cases b <;> simp [submZMod_20, submZMod_97, φ, e]
end LamCond_12
open LamCond_12 in
/-- 逐点验证LamCond_12。 -/
theorem lamCond_3 : LamCond_12 := by
  intro hS p _ _ W _ D S U lam m hU hI ok o ho ξ finIdx hξ hAevalIffEval A _ _ Z w hZImpl _ coreAux_95
  obtain ⟨a, b, c, t, hab, ha, hb, h0⟩ := coreAux_95
  set y := (p : WittField p) ^ c * WittVector.teichmuller p t
  have hm : o + 1 ≤ m + 1 := ho
  have hom : o ≤ m := Nat.lt_succ_iff.mp ho
  have hInrEq := wEq_37 hab y w ha hb h0
  have hV : LocU fun ω β => submZMod_20 (Z a) (Z b) 0 β ω := submZModGt_16 hZImpl hab
  have hInrEqElim : LocU fun ω α => ResGeo.lowDigits p (o + 1) (Z α ω) :=
      polyIdGt hZImpl (k := fun _ => o + 1) fun _ => hm
  have hVr : LocU fun ω β => ResGeo.lowDigits p (o + 1) (submZMod_20 (Z a) (Z b) 0 β ω) :=
    polyIdGt hV (k := fun _ => o + 1) fun _ => hm
  have e1 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ (submZMod_20 (Z a) (Z b) 0) (matrixFinrank y) (Pi.single ((), ⟨o, ho⟩) 1) := by
    have e := hξ.2.pull Z (matrixAux_544 a b) (matrixFinrank y) (Pi.single ((), ⟨o, ho⟩) 1) hZImpl
      (by convert hV using 1; funext ω β; exact congrFun (congrFun (matrixEqSubmZMod Z a b) β) ω)
          (matrixFinrank_2 y)
    rw [matrixEqSubmZMod, hInrEq] at e
    exact e.symm
  have e2 : finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      finIdx (fun β ω => ResGeo.lowDigits p (o + 1) (submZMod_20 (Z a) (Z b) 0 β ω)) (matrixFinrank y)
        (Pi.single ((), Fin.last o) 1) := by
    have hr : submZMod_20 (fun ω => ResGeo.lowDigits p (o + 1) (Z a ω))
        (fun ω => ResGeo.lowDigits p (o + 1) (Z b ω)) 0 =
        fun β ω => ResGeo.lowDigits p (o + 1) (submZMod_20 (Z a) (Z b) 0 β ω) := by
      funext β ω
      cases β <;> simp [submZMod_20]
    have e := hAevalIffEval.2.pull (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) (matrixAux_544 a b) (matrixFinrank y)
      (Pi.single ((), Fin.last o) 1) hInrEqElim
      (by
        convert hVr using 1
        funext ω β
        exact (congrFun (congrFun (matrixEqSubmZMod (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) a b) β)
            ω).trans
          (congrFun (congrFun hr β) ω))
      (matrixFinrank_2 y)
    rw [matrixEqSubmZMod, hInrEq, hr] at e
    exact e.symm
  rw [e1, e2]
  let ι : ℕ ↪ ℕ := Function.Embedding.refl ℕ
  have pairEq : isHomE ι (bVec 0 : VecPow p o) = ResGeo.coordVar (p ^ (o + 1)) 0 := ResGeo.finsuppEqCoord ι 0
  have f1 : isHomE ι (bVec 1 : VecPow p m) = ResGeo.coordVar (p ^ (m + 1)) 1 := ResGeo.finsuppEqCoord ι 1
  have H2 : LocU fun ω β => submZMod_20 (submZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β ω := by
    rw [f1]
    exact submZModGt_13 hom
  obtain ⟨g, hg⟩ := ResGeo.conj' H2.1 hV.1 (ResGeo.ExpDep.bothA H2 hV)
  have back : ∀ β ω, submZMod_20 (submZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β (g.1.symm ω) =
      submZMod_20 (Z a) (Z b) 0 β ω :=
    fun β ω => congrFun (congrFun hg ω) β
  have H1 : (fun ω => ResGeo.lowDigits p (o + 1) (submZMod_97 p o m ω)) = isHomE ι (bVec 0 : VecPow p o) := by
    funext ω
    rw [pairEq]
    exact polynomialEqEqX_2 hom _ _
  have hElimBindEq : ∃ I : Finset MAI, elimBind p m ι 1 ∉ I ∧ DependsOn (submZMod_97 p o m) (I : Set MAI) :=
    by
    refine ⟨_, fun hmem => ?_, dependsOnSubmZMod_3 o m⟩
    rcases Finset.mem_insert.1 hmem with e | e
    · have e' : (1 : ℕ) = 0 := congrArg Prod.snd e
      omega
    · have e' : (1 : ℕ) = 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
      omega
  have hPolyEqEq_12 : LocU fun ω β => ResGeo.lowDigits p (o + 1)
      (submZMod_20 (submZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β ω) :=
    polyIdGt H2 (k := fun _ => o + 1) fun _ => hm
  have q1A := hξ.2.zMod_5 (submZMod_20 (submZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0) (matrixFinrank y)
      (Pi.single ((), ⟨o, ho⟩) 1) g H2
    (matrixFinrank_2 y)
  have q2A := hAevalIffEval.2.zMod_5 (fun β ω => ResGeo.lowDigits p (o + 1)
      (submZMod_20 (submZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β ω))
    (matrixFinrank y) (Pi.single ((), Fin.last o) 1) g hPolyEqEq_12 (matrixFinrank_2 y)
  have v1 : (fun β => moveVar g (submZMod_20 (submZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β)) =
      submZMod_20 (Z a) (Z b) 0 := by
    funext β ω
    exact back β ω
  have v2 : (fun β => moveVar g fun ω => ResGeo.lowDigits p (o + 1)
      (submZMod_20 (submZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β ω)) =
      fun β ω => ResGeo.lowDigits p (o + 1) (submZMod_20 (Z a) (Z b) 0 β ω) := by
    funext β ω
    exact congrArg (ResGeo.lowDigits p (o + 1)) (back β ω)
  rw [v1] at q1A
  rw [v2] at q2A
  refine (q2A.symm.trans ?_).trans q1A
  exact congrArg (g • ·) (hS p W D S U lam m hU hI ok o ho ξ finIdx ι
      (submZMod_97 p o m) c t hξ hAevalIffEval H1 hElimBindEq H2)
end Arithmetic.AllDegreesForm.FibreTransport
end
end

/- P.M30167 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
namespace Arithmetic.AllDegreesForm
open APF
/-- 化简后证明所需的r存在。 -/
theorem existsMatrixSub_3 (A : AGG) (P : Nat.Primes) :
    ∃ r : NumRk A.toGsGeo (A.grpPrimes2 P) (AlgClosZMod P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (AlgClosZMod P)) (S : A.M.Sub ι),
      FMS.rank (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) =
          FMS.rank (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := existsMatrixSub_2 (K' := AlgClosZMod P)
      (resResMonotone (ZMod P) (resRed_3 A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩
/-- 取arithAllDegreesForm_60为(existsMatrixSub_3 A P).choose。 -/
noncomputable def arithAllDegreesForm_60 (A : AGG) (P : Nat.Primes) :
    NumRk A.toGsGeo (A.grpPrimes2 P) (AlgClosZMod P) :=
  (existsMatrixSub_3 A P).choose
end Arithmetic.AllDegreesForm
namespace APF.AGG
open Arithmetic.AllDegreesForm
/-- 逐点定义resRed_7。 -/
noncomputable def resRed_7 (A : AGG) : AGG :=
  { A with
    res := fun P => (arithAllDegreesForm_60 A P).res
    red := fun P => (arithAllDegreesForm_60 A P).red
    rank_red := fun P => (arithAllDegreesForm_60 A P).finrankBoundPolynomialIdentity
    red_step_F := fun P => (arithAllDegreesForm_60 A P).polynomialIdentityMemResidueField
    red_act := fun P => (arithAllDegreesForm_60 A P).polynomialIdentityEqFinrankBound
    red_directSum := fun P => (arithAllDegreesForm_60 A P).poly3
    map_red_le_and_rel_le := fun P => (arithAllDegreesForm_60 A P).polyIdBd }
end APF.AGG
namespace Arithmetic.AllDegreesForm
open APF
/-- 由choose_spec推出PrimesMatrixCond。 -/
theorem resRed_6 (A : AGG) : PrimesMatrixCond A.resRed_7 :=
  fun P _ _ _ _ t S => (existsMatrixSub_3 A P).choose_spec t S
end Arithmetic.AllDegreesForm
namespace APF.ArakDeg
open Arithmetic.AllDegreesForm
/-- 取resRed_7为{ d with }。 -/
def resRed_7 {A : AGG} (d : ArakDeg A) : ArakDeg A.resRed_7 :=
  { d with }
end APF.ArakDeg
namespace Arithmetic.AllDegreesForm
open APF
/-- 由A.resRed_7推出DegCond。 -/
theorem resRed_2 : DegCond :=
  fun ⟨A⟩ => ⟨A.resRed_7, resRed_6 A⟩
end Arithmetic.AllDegreesForm
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF SMS
section Closed
variable (T : CSys) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
/-- 改写后证明属于T.C。 -/
theorem ClA.comapSubmMembership_2 {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.comap (selA ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.comapSmE (selEqOne e) (by simpa using selEqOne e.symm)]
  exact T.map_mem_C _ X hX
/-- 由flat构造sublatticeSub_10。 -/
def sublatticeSub_10 (ι : Type) [Fintype ι] : Sublattice ((T.toSMS.exSubalgAlgIndep n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB
/-- 取subAux_165为flat.symm (T.scale t (flat A))。 -/
def subAux_165 (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) : (T.toSMS.exSubalgAlgIndep n).Sub ι :=
  flat.symm (T.scale t (flat A))
variable {ι κ : Type} [Fintype ι] [Fintype κ]
omit [DecidableEq n] [Nonempty n] in
/-- 由定义得属于sublatticeSub_10。 -/
theorem sublatticeSubIffFlat_2 {A : (T.toSMS.exSubalgAlgIndep n).Sub ι} : A ∈ sublatticeSub_10 T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl
omit [DecidableEq n] [Nonempty n] in
/-- 验证flat恒等式。 -/
theorem flatEq_12 (t : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) : flat (subAux_165 T n t A) =
    T.scale t (flat A) :=
  flat.apply_symm_apply _
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明flat恒等式。 -/
theorem flatEq_16 (t : ℝ) (ι : Type) [Fintype ι] :
    flat (subAux_165 T n t ((subAux_106 n T.o).pow ι)) = T.scale t (T.o.pow (ι × n)) := by
  rw [flatEq_12, flatEq_8]
omit [DecidableEq n] [Nonempty n] in
/-- 由hA推出sublatticeSub_5的上界。 -/
theorem sublatticeSubBound_2 (ι : Type) [Fintype ι] : sublatticeSub_5 T.toLatSys n ι ≤ sublatticeSub_10 T n ι :=
  fun _ hA => T.L_le_C _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_10。 -/
theorem botMemSublatticeSub (ι : Type) [Fintype ι] : ⊥ ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, OrderIso.map_bot]
  exact T.bot_mem' _
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_10。 -/
theorem sublatticeSubMembership_4 (t : Matrix κ ι ℤ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    A.map t ∈ sublatticeSub_10 T n κ := by
  rw [sublatticeSubIffFlat_2, flatmap]
  exact T.map_mem_C _ _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_10。 -/
theorem comapSubmMemSublatticeSub_2 (t : Matrix κ ι ℤ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSMS.exSubalgAlgIndep n).Sub κ) (hB : B ∈ sublatticeSub_10 T n κ) : A ⊓ B.comap t ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, OrderIso.map_inf, flat2]
  exact T.inf_comap_mem_C _ _ hA _ hB
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_10。 -/
theorem directSumSubmsMemSublattice (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSMS.exSubalgAlgIndep n).Sub κ)
    (hB : B ∈ sublatticeSub_10 T n κ) : A.directSum B ∈ sublatticeSub_10 T n (ι ⊕ κ) := by
  rw [sublatticeSubIffFlat_2, flatEq_4]
  exact ClA.comapSubmMembership_2 T _ (T.directSum_mem_C _ hA _ hB)
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_10。 -/
theorem sublatticeSubMembership_10 (t : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subAux_165 T n t A ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, flatEq_12]
  exact T.scaleC t _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明subAux_165恒等式。 -/
theorem flatInjectiveEq (t : ℝ) (A : sublatticeSub_5 T.toLatSys n ι) :
    subAux_165 T n t A.1 = (sublatticeSub_7 T.toLatSys n (-t) ι A).1 := flat.injective <| by
  rw [flatEq_12, flatEqShift]
  exact T.scale_eq_shift_neg t ⟨flat A.1, A.2⟩
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明subAux_165的上界。 -/
theorem aBound_12 (t : ℝ) (ht : 0 ≤ t) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subAux_165 T n t A ≤ A := by
  rw [← flat.le_iff_le, flatEq_12]
  exact T.scale_le t ht _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明并恒等式。 -/
theorem subEq_150 (t φ : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subAux_165 T n t A ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι) =
      subAux_165 T n t (A ⊔ subAux_165 T n (φ - t) ((subAux_106 n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, flatEq_12, flatEq_16, flatEq_12, OrderIso.map_sup,
      flatEq_16]
  exact T.scale_sup_scale t φ _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明属于sublatticeSub_5。 -/
theorem orderIsoMapSupMem (φ : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    A ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι) ∈ sublatticeSub_5 T.toLatSys n ι := by
  rw [sublatticeSubIffFlat, OrderIso.map_sup, flatEq_16]
  exact T.sup_scale_mem_L φ _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明relFlat恒等式。 -/
theorem orderIsoMapSupEq_2 (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSMS.exSubalgAlgIndep n).Sub ι)
    (hB : B ∈ sublatticeSub_10 T n ι) : relFlat T.toCMS n A B = ⨆ φ : ℕ, relFlat T.toCMS n
      (A ⊔ B ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι))
          (B ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι)) := by
  simp only [relFlat, OrderIso.map_sup, flatEq_16]
  rw [← ENNReal.iSup_div, T.rel_eq_iSup_rel_sup_scale _ hA _ hB]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明所需的B存在。 -/
theorem existsSublatticeSub (A : ℕ → (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : ∀ k, A k ∈ sublatticeSub_5 T.toLatSys n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ subAux_165 T n k ((subAux_106 n T.o).pow ι)) :
    ∃ B ∈ sublatticeSub_10 T n ι, ∀ k : ℕ, B ⊔ subAux_165 T n k ((subAux_106 n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, flatEq_16]
  refine ⟨flat.symm B, by rw [sublatticeSubIffFlat_2, OrderIso.apply_symm_apply]; exact hB, fun k =>
      flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, flatEq_16]
  exact hk k
omit [DecidableEq n] in
/-- 化简后证明Tendsto。 -/
theorem tendstoGtAtTop_78 (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 T.toLatSys n ι) :
    Tendsto (fun φ : ℝ => relFlat T.toCMS n A (subAux_165 T n (-φ) ((subAux_106 n T.o).pow ι)) +
      relFlat T.toCMS n (subAux_165 T n φ ((subAux_106 n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [relFlat, flatEq_16, ← ENNReal.add_div]
  exact (tendstoIff (n := n)).2 (T.tails _ hA)
/-- 逐点定义exSubalgAlgIndep。 -/
def CSys.exSubalgAlgIndep : CSys where
  toLatSys := LatSys.exSubalgAlgIndep T.toLatSys n
  C := sublatticeSub_10 T n
  L_le_C := sublatticeSubBound_2 T n
  bot_mem' := botMemSublatticeSub T n
  map_mem_C := fun {_ _} [_] [_] t A hA => sublatticeSubMembership_4 T n t A hA
  inf_comap_mem_C := fun {_ _} [_] [_] t A hA B hB => comapSubmMemSublatticeSub_2 T n t A hA B hB
  directSum_mem_C := fun {_ _} [_] [_] A hA B hB => directSumSubmsMemSublattice T n A hA B hB
  scale := subAux_165 T n
  scaleC := fun t {_} [_] A hA => sublatticeSubMembership_10 T n t A hA
  scale_eq_shift_neg := fun t {_} [_] A => flatInjectiveEq T n t A
  scale_le := fun t ht {_} [_] A hA => aBound_12 T n t ht A hA
  scale_sup_scale := fun t φ {_} [_] A hA => subEq_150 T n t φ A hA
  sup_scale_mem_L := fun φ {_} [_] A hA => orderIsoMapSupMem T n φ A hA
  rel_eq_iSup_rel_sup_scale := fun {_} [_] A hA B hB => orderIsoMapSupEq_2 T n A hA B hB
  limit := fun {_} [_] A hA h => existsSublatticeSub T n A hA h
  tails := fun {_} [_] A hA => tendstoGtAtTop_78 T n A hA
/-- 由flat构造closedAux_21。 -/
def CSys.closedAux_21 : ClosedSubMatrixActData T (CSys.exSubalgAlgIndep T n) n where
  e _ _ := flat
  map t S := by rw [matrixEq_281]; exact flatmap t S
  comap t S := by rw [matrixEq_281]; exact flat2 t S
  rel S S' := cardEqA_2 _
  o ι _ := flatEq_8 ι
  mem _ := Iff.rfl
  scale t _ _ S := flatEq_12 T n t S
end Closed
/-- 由closedAux_21推出ClosedCond_3。 -/
theorem closedClosed : ClosedCond_3 := fun T n _ _ _ => ⟨CSys.exSubalgAlgIndep T n, ⟨CSys.closedAux_21 T n⟩⟩
end Arithmetic.AllDegreesForm
end
end
section
open APF
open scoped ENNReal
namespace Arithmetic.AllDegreesForm
/-- 分情形证明matrixAux_109恒等式。 -/
private theorem selectorProduct {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrixAux_109 n (selA ℤ f) = selA ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i =
      f k <;> simp [matrixAux_109, selA, Prod.ext_iff, hj, hi, eq_comm]
/-- 逐点验证交恒等式。 -/
private theorem comapSubmEqDirectSum_2 {M : SMS ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.comap (matrixAux_109 n (selA ℤ Sum.inl)) ⊓ Y.comap (matrixAux_109 n (selA ℤ Sum.inr)) =
      (X.directSum Y).map (selA ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [selectorProduct, selectorProduct]
  refine SMS.Sub.ext (fun y => ?_)
  simp only [SMS.Sub.subMatEq, Submodule.mem_inf, SMS.Sub.comapSmIff2, SMS.Sub.selIff,
      SMS.Sub.dirIffInl]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩
section Power
variable {T T' : CSys} {n : Type} [Fintype n] [DecidableEq n] (h : ClosedSubMatrixActData T T' n)
  (a : T.Action (renamingGroup MAI))
/-- 由h.e构造subAux_169。 -/
private def subAux_169 (g : renamingGroup MAI) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))
/-- 由h.e推出h.e恒等式。 -/
private theorem appEq_51 (g : renamingGroup MAI) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (subAux_169 h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _
/-- 改写后证明h.e恒等式。 -/
private theorem directSumSubmsEqEquiv {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.directSum B) = ((h.e ι S).directSum (h.e κ B)).map
        (selA ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [SMS.Sub.dirEqComap, OrderIso.map_inf, h.comap, h.comap, comapSubmEqDirectSum_2]
end Power
/-- 改写后证明该结论。 -/
theorem cardCardNeZero : ClosedSubgroupEquivCond := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := subAux_169 h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, inf_comap := ?_,
    directSum := ?_, scale := ?_ }, fun g ι _ S => appEq_51 h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [appEq_51]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [appEq_51, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [appEq_51]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (subAux_169 h a g S) (subAux_169 h a g S')
    rw [appEq_51, appEq_51, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [appEq_51, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [appEq_51, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [appEq_51, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [appEq_51, OrderIso.map_inf, h.comap]
    exact a.inf_comap g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [appEq_51, directSumSubmsEqEquiv]
    rw [a.map g _ _ (T.directSum_mem_C _ (hC hS) _ (hC hB)), a.directSum g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [appEq_51, h.scale]
    exact a.scale g t _ (hC hS)
end Arithmetic.AllDegreesForm
end
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
section
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)
/-- 改写后证明A.localReal为零。 -/
private theorem valueEqZero_787 (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (hpmAux : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) :
        A.localReal p (matrixAux_293 ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := mulEqAdd_20 E S p hx hy0
  rw [← hy, eNNRealEq_6 E S p hm, padicValInt.eq_zero_of_not_dvd hpmAux] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1
/-- 用归纳法证明幂恒等式。 -/
private theorem powEqMul_36 (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.localReal p (matrixAux_293 ω ι (x ^ k)) (E.st.e ι S) =
        k * A.localReal p (matrixAux_293 ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := eNNRealEq_6 E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, mulEqAdd_20 E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end
/-- 用外延性验证该结论。 -/
theorem charPrime : ArithAllDegreesFormCond_48 := by
  intro char unifEqRoot A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S) = _
  have hw : A.StepGen (E.st.e ι S) := (unifEqRoot A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have hd0Aux : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have hLogEqLogPos_8 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, hMem_24, hβ⟩ := powEq_101 (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have filter54 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := valueEqZero_787 E S ℓ filter54 hm hMem_24 hβ
  have hPowNePowNeZero_5 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have hMMembership : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.localReal p (matrixAux_293 ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine valueEqZero_787 E S p hα0 hPowNePowNeZero_5 ?_ hMMembership
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have hNormEqBy_20 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := hMMembership
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank,
      pow_mul]
  have hNormEqBy_23 : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 hNormEqBy_20
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 hNormEqBy_23
  have hElimEqWithZero : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have hNormEqPow_2 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have hLogEq_40 : normFinrank α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [normFinrank, intHt, hNormEqPow_2, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)),
        Real.log_pow]
  have hτ := finrankEq_17 E S char hw hα0
  rw [AGG.globalDefect, tsum_eq_single ℓ (fun p
      hp => by rw [AGG.toRealE, tα p hp, ENNReal.toReal_zero, mul_zero]),
    AGG.toRealE, hLogEq_40] at hτ
  have hα' : (A.localReal ℓ (matrixAux_293 ω ι α) (E.st.e ι S)).toReal = j * FMS.rank S := by
    field_simp at hτ
    nlinarith [hτ]
  have hpowA := powEqMul_36 E S ℓ ha h
  rw [hab, mulEqAdd_20 E S ℓ hα0 filter54, tβ, add_zero] at hpowA
  have hRealEqTrue : (h : ℝ) * (A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S)).toReal = j * FMS.rank S := by
    rw [← hα', hpowA, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hMulMemO : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
          RingOfIntegers.rank]
    exact hMem_24 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have hNormNeNormNeZeroIff : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hvAux : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 filter54), hElimEqWithZero,
      padicValInt.eq_zero_of_not_dvd hMulMemO, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * FMS.rank S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast hvAux
    apply mul_left_cancel₀ hh'.ne'
    rw [hRealEqTrue, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (topDistinct E S hw ℓ a)]
end Arithmetic.AllDegreesForm
end

/- P.M28942 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明绝对范数恒等式。 -/
theorem fractionalIdealEqDiscr :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) = |(discr F : ℚ)|⁻¹ := by
  have h := congrArg FractionalIdeal.absNorm (coeIdeal_differentIdeal ℤ ℚ F (𝓞 F))
  rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F), map_inv₀] at h
  rw [← inv_inv (FractionalIdeal.absNorm _), ← h]
  simp [Nat.cast_natAbs]
/-- 改写后证明判别式恒等式。 -/
theorem discrEq_3 :
    6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^
        (finrank ℚ F : ℝ)⁻¹ *
      (6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹) = 36 := by
  have hD0 : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
  have hs : √|(discr F : ℝ)| * (√|(discr F : ℝ)| * |(discr F : ℝ)|⁻¹) = 1 := by
    rw [← mul_assoc, Real.mul_self_sqrt hD0.le, mul_inv_cancel₀ hD0.ne']
  rw [FractionalIdeal.absNorm_one, fractionalIdealEqDiscr]
  push_cast
  rw [mul_one, div_mul_div_comm, ← Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), hs, Real.one_rpow]
  norm_num
/-- 用反证法证明所需的e存在。 -/
theorem existsBasisFinrank (wide : NumberFieldFractionalIdealCond_4) (reduced : NormedAddCommGroupInnerProduct_5) (hd : 2 ≤ finrank ℚ F) :
    ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ReprExpCond e := by
  have hI' : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  obtain ⟨x, ε, hε, h1, h2⟩ := wide F 1 _ one_ne_zero hI'
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := Module.finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  let v : Basis (Fin (finrank ℚ F + finrank ℚ F)) ℤ (𝓞 F × 𝓞 F) := (ω.prod ω).reindex finSumFinEquiv
  let ψ : 𝓞 F × 𝓞 F →+ withLpEuclidean F := (mvPDvdEval F x ε).comp
    ((algebraMap (𝓞 F) F).toAddMonoidHom.prodMap (algebraMap (𝓞 F) F).toAddMonoidHom)
  have hψ (p : 𝓞 F × 𝓞 F) : ψ p = mvPDvdEval F x ε ((p.1 : F), (p.2 : F)) := rfl
  let b : Fin (finrank ℚ F + finrank ℚ F) → withLpEuclidean F := fun i => mvPDvdEval F x ε (((v i).1 : F), ((v i).2 : F))
  have hb : LinearIndependent ℝ b := linearIndependentEqBot x hε.ne' v
  have hspanA : Submodule.span ℤ (Set.range b) =
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => mvPDvdEval F x ε ((p.1 : F), (p.2 : F))) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact (submIff_33 x ε v _).2 ⟨p, rfl⟩
  set ρ := 6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^
    (finrank ℚ F : ℝ)⁻¹ with hρ
  set ρ' := 6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm
    (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹ with hLamBd4
  have hMinLeLeftEq : ρ * ρ' = 36 := discrEq_3
  have kAux : 0 ≤ ρ := by
    rw [hρ, FractionalIdeal.absNorm_one]
    positivity
  have hValuePos_38 : 0 ≤ ρ' := by
    rw [hLamBd4, fractionalIdealEqDiscr]
    push_cast
    positivity
  have hNeA (p : 𝓞 F × 𝓞 F) (hp : mvPDvdEval F x ε ((p.1 : F), (p.2 : F)) ≠ 0) : (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (by rw [h.1, h.2, Prod.mk_zero_zero, map_zero])
  have smSpan52 : ∀ z ∈ Submodule.span ℤ (Set.range b), z ≠ 0 → 1 ≤ ρ * ‖z‖ := by
    intro z hz hz0Aux
    obtain ⟨p, rfl⟩ := (submIff_33 x ε v z).1 hz
    exact oneLeDiscr hε h1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.1, rfl⟩)
      (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.2, rfl⟩) (hNeA p hz0Aux)
  have hSpanGtWithLp : ∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (Submodule.span ℤ (Set.range b)) y →
      1 ≤ ρ' * ‖y‖ := by
    intro y _ hy0 hy
    rw [hspanA] at hy
    obtain ⟨a, ha, c, hc, hac, hle⟩ := fractionalIdealLeNorm x hε y hy0 hy
    exact (oneLeDiscr hε h2 ha hc hac).trans (mul_le_mul_of_nonneg_left hle hValuePos_38)
  obtain ⟨b', hspan', hlen, hcoord⟩ := reduced (withLpEuclidean F) _ b ρ ρ' hb smSpan52 hSpanGtWithLp
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hp1 : (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0 := by
      by_contra h
      push Not at h
      exact hp0 (Prod.ext (by simpa using h.1) (by simpa using h.2))
    have := oneLeDiscr hε h1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.1, rfl⟩)
      (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.2, rfl⟩) hp1
    rw [← hψ, hp, norm_zero, mul_zero] at this
    linarith
  obtain ⟨e', heAux⟩ := existsBasis_2 ψ hinj v hb b' hspan'
  refine ⟨e'.reindex finSumFinEquiv.symm, fun a i j => ?_⟩
  simp only [Basis.reindex_apply, Basis.repr_reindex_apply, Equiv.symm_symm]
  generalize finSumFinEquiv i = i'
  generalize finSumFinEquiv j = j'
  set c : Fin (finrank ℚ F + finrank ℚ F) → ℝ := fun k => (e'.repr (a • e' j') k : ℝ) with hc
  have hsum : ∑ k, c k • b' k = ψ (a • e' j') := by
    conv_rhs => rw [← e'.sum_repr (a • e' j')]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, heAux k, hc, Int.cast_smul_eq_zsmul]
  have hmul : ψ (a • e' j') = mvPDvdEval F x ε ((a : F) * (e' j').1, (a : F) * (e' j').2) := by
    rw [hψ]
    simp
  have hj : ‖ψ (a • e' j')‖ ≤ house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^
      (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ') := by
    rw [hmul]
    refine (normLeHouse_4 x ε _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
    rw [← hψ, heAux j']
    exact hlen j'
  have hK : 0 ≤ (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 1) *
      Real.exp (Real.log (finrank ℚ F + finrank ℚ F : ℕ) * (1 + Real.log (finrank ℚ F + finrank ℚ F : ℕ) / 2)) := by
    positivity
  change |c i'| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)
  calc |c i'| ≤ _ := hcoord c i'
    _ ≤ _ * ρ * (house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^
        (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ')) := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_left hj (mul_nonneg hK kAux)
    _ = 36 * (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 1) *
        Real.exp (Real.log (finrank ℚ F + finrank ℚ F : ℕ) * (1 + Real.log (finrank ℚ F + finrank ℚ F : ℕ) / 2)) *
        (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * house (a : F) := by
      rw [← hMinLeLeftEq]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (house_nonneg _)
      have := clogLeExp_2 (finrank ℚ F) hd
      simpa only [mul_assoc] using this
end Arithmetic.AllDegreesForm
end
end

/- P.M26126 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
namespace Arithmetic.AllDegreesForm
open Module
/-- 由整数约束推出该结论。 -/
theorem wideReduced : NumberFieldBasisCond_6 := by
  intro wide reduced F _ _
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · exact existsBasisFinrank_2 (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  · exact existsBasisFinrank wide reduced h
end Arithmetic.AllDegreesForm
end

/- P.M03921 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明q.IsPrime等条件同时成立。 -/
private theorem isPrimeMemQ (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽)) :
    q.IsPrime ∧ q.LiesOver (Ideal.span {((P : ℕ) : ℤ)}) ∧ ((P : ℕ) : 𝓞 𝔽) ∈ q := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hp0 : Ideal.span {((P : ℕ) : ℤ)} ≠ ⊥ := by simp [P.2.ne_zero]
  obtain ⟨hpr, hlo⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq
  refine ⟨hpr, hlo, ?_⟩
  have h : ((P : ℕ) : ℤ) ∈ q.under ℤ := by
    rw [← Ideal.over_def q (Ideal.span {((P : ℕ) : ℤ)})]
    exact Ideal.mem_span_singleton_self _
  simpa using h
/-- 改写后证明不属于给定集合。 -/
private theorem powNotMem_2 (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽))
    (he : q.ramificationIdx ℤ = 1) : ((P : ℕ) : 𝓞 𝔽) ∉ q ^ 2 := by
  obtain ⟨hpr, hlo, hP⟩ := isPrimeMemQ P hq
  have hS : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) =
      Ideal.span {((P : ℕ) : 𝓞 𝔽)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hS0 : (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) ≠ ⊥ := by
    rw [hS]
    simp [P.2.ne_zero]
  have hq0Aux : q ≠ ⊥ := by
    rintro rfl
    simp [P.2.ne_zero] at hP
  intro hsq
  have hdvd : q ^ 2 ∣ (Ideal.span {((P : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 𝔽)) := by
    rw [hS, Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    exact hsq
  have h2 := le_emultiplicity_of_pow_dvd hdvd
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      (Ideal.prime_of_isPrime hq0Aux hpr).irreducible hS0,
    normalize_eq, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count _ q hS0,
        he] at h2
  norm_num at h2
/-- 用外延性验证所需的s存在。 -/
private theorem cardEqInertiaDeg (lift : NumberFieldPrimesCond_3) (P : Nat.Primes) {q : Ideal (𝓞 𝔽)}
    (hq : q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽))
    (he : q.ramificationIdx ℤ = 1) :
    ∃ s : Finset (𝓞 𝔽 →+* WittField P), s.card = q.inertiaDeg ℤ ∧ ∀ τ ∈ s,
        RingHom.ker (Pair.rkBd ⟨P, τ⟩) = q := by
  classical
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hsq := powNotMem_2 P hq he
  obtain ⟨hpr, hlo, hP⟩ := isPrimeMemQ P hq
  have hq0Aux : q ≠ ⊥ := by
    rintro rfl
    simp [P.2.ne_zero] at hP
  have : q.IsMaximal := hpr.isMaximal hq0Aux
  let : Field (𝓞 𝔽 ⧸ q) := Ideal.Quotient.field q
  have : CharP (𝓞 𝔽 ⧸ q) P := by
    refine (CharP.charP_iff_prime_eq_zero P.2).mpr ?_
    simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hP
  let : Algebra (ZMod P) (𝓞 𝔽 ⧸ q) := ZMod.algebra _ _
  have : Module.Finite (ZMod P) (𝓞 𝔽 ⧸ q) := Module.Finite.of_finite
  have hf : Module.finrank (ZMod P) (𝓞 𝔽 ⧸ q) = q.inertiaDeg ℤ := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod P) (V := 𝓞 𝔽 ⧸ q)
    have h2 := Ideal.pow_inertiaDeg (P : ℕ) q
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, h1, Nat.card_zmod] at h2
    exact Nat.pow_right_injective P.2.two_le h2.symm
  let ψ : (𝓞 𝔽 ⧸ q →ₐ[ZMod P] AlgClosZMod P) → (𝓞 𝔽 →+* AlgClosZMod P) := fun φ =>
    (φ : 𝓞 𝔽 ⧸ q →+* AlgClosZMod P).comp (Ideal.Quotient.mk q)
  have hkerAux : ∀ φ, RingHom.ker (ψ φ) = q := by
    intro φ
    rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot (φ : 𝓞 𝔽 ⧸ q →+* AlgClosZMod P)).mp
        (RingHom.injective _),
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hψ : Function.Injective ψ := by
    intro φ₁ φ₂ h
    refine AlgHom.coe_ringHom_injective (RingHom.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun h y
  have hlift : ∀ φ, ∃ τ : 𝓞 𝔽 →+* WittField P, Pair.rkBd ⟨P, τ⟩ = ψ φ := fun φ =>
    lift 𝔽 P (ψ φ) (by rw [hkerAux]; exact hsq)
  choose t ht using hlift
  have hInjectiveEq_9 : Function.Injective t := fun φ₁ φ₂ h => hψ (by rw [← ht, ← ht, h])
  refine ⟨Finset.univ.image t, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hInjectiveEq_9, Finset.card_univ, AlgHom.card, hf]
  · intro τ hτ
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp hτ
    rw [ht, hkerAux]
/-- 用外延性验证所需的s存在。 -/
theorem isDedekindDomainLeCard (lift : NumberFieldPrimesCond_3) (P : Nat.Primes) :
    ∃ s : Finset (𝓞 𝔽 →+* WittField P),
      ∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
        (if q.ramificationIdx ℤ = 1 then q.inertiaDeg ℤ else 0) ≤ s.card := by
  classical
  let S := (IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽)).filter
    (fun q => q.ramificationIdx ℤ = 1)
  have key : ∀ q ∈ S, ∃ s : Finset (𝓞 𝔽 →+* WittField P),
      s.card = q.inertiaDeg ℤ ∧ ∀ τ ∈ s, RingHom.ker (Pair.rkBd ⟨P, τ⟩) = q := fun q hq =>
    cardEqInertiaDeg lift P (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  choose F hF using key
  refine ⟨S.attach.biUnion fun q => F q.1 q.2, ?_⟩
  rw [Finset.card_biUnion, ← Finset.sum_filter, ← Finset.sum_attach S]
  · exact le_of_eq (Finset.sum_congr rfl fun q _ => (hF q.1 q.2).1.symm)
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun τ h1 h2 => hab (Subtype.ext ?_)
    rw [← (hF a.1 a.2).2 τ h1, (hF b.1 b.2).2 τ h2]
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 逐步推得所需的s存在。 -/
theorem finrankLeCard_6 (lift : NumberFieldPrimesCond_3) (P : Nat.Primes) :
    ∃ s : Finset (𝓞 𝔽 →+* WittField P), finrank ℚ 𝔽 ≤ s.card + 2 * padicValInt P (discr 𝔽) := by
  classical
  obtain ⟨s, hs⟩ := isDedekindDomainLeCard (𝔽 := 𝔽) lift P
  refine ⟨s, ?_⟩
  have hr := isDedekindDomainLePadicValInt (𝔽 := 𝔽) P
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hp
  have hprime : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hp0 : p ≠ ⊥ := by
    rw [hp, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast P.2.ne_zero
  have : p.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  have : p.IsMaximal := this.isMaximal hp0
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 𝔽)
  rw [RingOfIntegers.rank] at hsum
  rw [← hsum]
  have hsub : ∑ q : p.primesOver (𝓞 𝔽), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ := by
    rw [Finset.sum_subtype (IsDedekindDomain.primesOverFinset p (𝓞 𝔽))
      (fun q => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽))]
  rw [hsub]
  calc ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.ramificationIdx ℤ * q.inertiaDeg ℤ
      ≤ ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽),
          ((if q.ramificationIdx ℤ = 1 then q.inertiaDeg ℤ else 0) +
            (if q.ramificationIdx ℤ = 1 then 0 else q.ramificationIdx ℤ * q.inertiaDeg ℤ)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        split_ifs with h
        · simp [h]
        · simp
    _ = _ := Finset.sum_add_distrib
    _ ≤ s.card + 2 * padicValInt P (discr 𝔽) := Nat.add_le_add hs hr
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 由prime推出SubCondCond_2。 -/
theorem primeLift : SubCondCond_2 := fun prime lift _ _ _ =>
  ⟨fun P s => cardLeFinrank_6 P s, fun P => finrankLeCard_6 lift P,
    fun P a s ha hs => cardLePadicValInt prime P a s ha hs⟩
end Arithmetic.AllDegreesForm
end
end

/- P.M06613 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
/-- 用外延性验证秩恒等式。 -/
private theorem keySumConstEq_2 {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (U : A.M.Sub Unit) :
    FMS.rank (E.ext Unit U) = FMS.rank U := by
  have key := E.st.logAbs (E.ext Unit U)
  rw [E.zEqW, FMS.smsEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm
/-- 用外延性验证NumberFieldBasisCond。 -/
theorem powerAct : NumberFieldBasisCond := by
  intro power act A 𝔽 _ _ ω E unifEqRoot scalar powerAct_4 heightAux_8 powerAct_3
  have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose T' hT' using fun ℓ : Nat.Primes => power (A.pl ℓ).T (Fin (finrank ℚ 𝔽))
  let h : ∀ ℓ, ClosedSubMatrixActData (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) := fun ℓ => (hT' ℓ).some
  choose a ha using fun ℓ => act (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) (h ℓ) (A.localAct ℓ)
  have hEqAux_11 : ∀ U, FMS.rank (E.ext Unit U) = FMS.rank U := keySumConstEq_2 E
  refine ⟨{ toGsGeo := E.B
            pl := fun ℓ => GeoPlace.placeAux_4 (T' ℓ) E.B.mass (E.subAux_84 ℓ (h ℓ) Unit)
              (fun S => (E.keyCardEq ℓ (h ℓ) S).1)
                  (fun S => (E.keyCardEq ℓ (h ℓ) S).2.trans (FMS.subCardEq S).symm)
            B_pl_eq_univ := fun _ => rfl
            map_smul_eq_scale_padicValInt := fun ℓ => (h ℓ).sgProd (A.sgProd ℓ)
            realize := fun ℓ ι _ => E.subAux_84 ℓ (h ℓ) ι
            realize_eq_pl := fun _ _ => rfl
            isPurerank := fun ℓ _ _ S => E.keyCardEq ℓ (h ℓ) S
            realize_directSum := fun ℓ _ _ _ _ S S' => E.directSumSubmsEq_10 ℓ (h ℓ) S S'
            realize_inf_comap := fun ℓ _ _ _ _ t S S' => E.comapSubmEq_26 ℓ (h ℓ) t S S'
            localAct := a
            localAct_realize := fun ℓ g ι _ S => E.appEqAct ℓ (h ℓ) (a ℓ) (ha ℓ) g ι S
            op := fun ℓ _ _ _ _ t X => (h ℓ).subAux_88 ω t X
            matrixAux_101 := fun ℓ _ _ _ _ t X => (h ℓ).matrixFinrankEq ω t X
            op_mul := fun ℓ _ _ _ _ _ _ t s X => (h ℓ).mulEq_248 ω t s X
            op_sup := fun ℓ _ _ _ _ t X X' => (h ℓ).mapSupSubmSystemEq ω t X X'
            op_add := fun ℓ _ _ _ _ t t' X => (h ℓ).addBound_109 ω t t' X
            matrixSub_2 := fun ℓ _ _ _ _ t S => E.grpOverLeIffLeLe ℓ (h ℓ) t S
            hADistinct := fun ℓ b S hb => E.relEqENNReal_15 ℓ (h ℓ) scalar b S hb
            red := fun π ι _ => ⟨fun S => E.polyE π S, fun _ _ hS =>
              SMS.Sub.monoE _ ((A.red π.1).monotone (OrderHomClass.mono (E.st.e ι) hS))⟩
            rank_red := fun π ι _ S => powerAct_4 π ι S
            red_act := fun π g ι _ S => (heightAux_8 π).1 g ι S
            red_directSum := fun π ι κ _ _ S S' => (heightAux_8 π).2.1 ι κ S S'
            pairMatrix := fun π ι κ _ _ t S => (heightAux_8 π).2.2.1 ι κ t S
            polyIdBd := fun P s ι κ _ _ t S =>
              (powerAct_3 P s ι κ t S).trans_eq (E.finrankEq_15 P (h P) t S).symm
            ext := E.ext Unit
            hEqAux_11 := hEqAux_11
            ext_top := CRL.aEqTop (((hEqAux_11 ⊤).trans A.mass).trans E.B.mass.symm).ge
            hMap_44 := fun U hU => unifEqRoot.2.1 Unit U hU
            hRedEq := fun π U => (heightAux_8 π).2.2.2 U },
    ⟨{ toNumberFieldBasisFinrankActData_2 := ⟨E.b, E.b_eq, E.st, E.act, unifEqRoot.1, E.zEqW Unit,
          fun ℓ _ _ _ _ t S => E.finrankEq_15 ℓ (h ℓ) t S⟩
       pow := h
       hGrpOverEq_5 := fun ℓ _ _ S => E.grpOverEq_10 ℓ (h ℓ) S
       e_op := fun ℓ _ _ _ _ t X => OrderIso.apply_symm_apply _ _ }⟩⟩
end Arithmetic.AllDegreesForm
end
end

/- P.M95654 -/
/- 比较域次数、理想与饱和格的界。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace BasisENNReal
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} {e : Basis (ComputableIrr F) ℤ (𝓞 F × 𝓞 F)}
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mulLeLog_12 (m n : ℕ) (hn : 0 < n) :
    lamBinEnt (m * (2 * n)) ≤ 2 * n * (lamBinEnt m + m * (1 + Real.log n)) := by
  unfold lamBinEnt
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have diffExp : Real.log (2 * ((m * (2 * n) : ℕ) : ℝ)) = Real.log 2 + Real.log (2 * m) + Real.log n := by
    push_cast
    rw [show (2 : ℝ) * (m * (2 * n)) = 2 * (2 * m) * n by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  rw [diffExp]
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 hmn]
/-- 改写后证明matrixAux_198的上界。 -/
private theorem natAbsLeExp_2 (he : ReprExpCond e) {ι κ : Type}
    (t : Matrix κ ι (𝓞 F)) {c : ℝ} (ht : ∀ k i, localHeight (t k i) ≤ c) (k : κ × ComputableIrr F) (i : ι × ComputableIrr F) :
    (matrixAux_198 e t k i).natAbs ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
  have hh : house ((t k.1 i.1 : 𝓞 F) : F) ≤ Real.exp (localHeight (t k.1 i.1)) := by
    rw [localHeight, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have h := (matrixExp e he t k i).trans
    (mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.2 (ht k.1 i.1))) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_comm (8 * _)] at h
  have h' : ((matrixAux_198 e t k i).natAbs : ℝ) ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans (Nat.le_ceil _)
  exact_mod_cast h'
/-- 由线性关系推出对数的上界。 -/
private theorem logBd106 {x : ℝ} (hx : 0 ≤ x) : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ x + Real.log 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
  have hle : (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    linarith
  calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (2 * Real.exp x) := Real.log_le_log hpos hle
    _ = x + Real.log 2 := by rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp, add_comm]
/-- 清分母后证明MatrixSubCond_2。 -/
theorem finrankFinrankPos_15 (d : ArakDeg A) (rkEqSm : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (he : ReprExpCond e) :
    MatrixSubCond_2 (degFinrank rkEqSm.toNumberFieldBasisFinrankActData_2 e d he) := by
  intro ι κ _ _ t S c s hS hc ht
  set parAux_2 := rkEqSm.toNumberFieldBasisFinrankActData_2
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD' : (finrank ℚ F : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  set Y := subAux_51 parAux_2 e S
  have hY : A.StepGen Y := wordAux_2 parAux_2 e hS
  have hsum := d.summable (matrixAux_198 e t) Y hY
  have hidx : ∀ ℓ, A.localReal ℓ (matrixAux_198 e t) Y = 2 * ((finrank ℚ F : ℝ≥0∞) * B.relGrpOver_4 ℓ t S) := fun ℓ => by
    rw [matrixEqMul_32, primesMatrix_4 rkEqSm]
  have hfin : ∀ ℓ, B.relGrpOver_4 ℓ t S ≠ ∞ := fun ℓ htop => AGG.matNe ℓ hsum (by
    rw [hidx, htop, ENNReal.mul_top hD', ENNReal.mul_top two_ne_zero])
  refine ⟨hfin, ?_⟩
  have hRealEqTrue : ∀ ℓ, A.localDefect ℓ (matrixAux_198 e t) Y = 2 * finrank ℚ F * (B.relGrpOver_4 ℓ t S).toReal := fun ℓ => by
    rw [AGG.toRealE, hidx, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      mul_assoc]
  have hs : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (matrixAux_198 e t) Y ≤ A.globalDefect (matrixAux_198 e t) Y :=
    (AGG.summGtLog hsum).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs' : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (matrixAux_198 e t) Y =
      2 * finrank ℚ F * ∑ ℓ ∈ s, Real.log ℓ * (B.relGrpOver_4 ℓ t S).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hRealEqTrue]
    ring
  set x : ℝ := c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2
  have hx : 0 ≤ x := by positivity
  have hq : ⌈Real.exp x⌉₊ ≠ 0 := (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  have hvol := MatCalculus.intLeEvalNe d hY hq (natAbsLeExp_2 he t ht)
  rw [ArakDeg.intDefect, ← submSystemEqMatrix parAux_2 e t S, ← subEqEvalDistinct parAux_2 e t S, finrankEq_10] at hvol
  have diffExp := logBd106 hx
  have hl : Real.log 2 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
    nlinarith
  have logAux_150 : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ c + logFinrank_6 F := by
    unfold logFinrank_6
    linarith
  have hlg := FMS.valNonneg5 (S.map (mvPolyFractionRing t) : B.M.Sub κ)
  have hprodA := mul_le_mul_of_nonneg_left logAux_150 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ F) hlg)
  have hcard : Fintype.card (ι × ComputableIrr F) + Fintype.card (κ × ComputableIrr F) =
      (Fintype.card ι + Fintype.card κ) * (2 * finrank ℚ F) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have hmgCore := mulLeLog_12 (Fintype.card ι + Fintype.card κ) (finrank ℚ F) Module.finrank_pos
  rw [← hcard] at hmgCore
  push_cast at hmgCore
  simp only [degFinrankEqDeg]
  set D : ℝ := (finrank ℚ F : ℝ)
  set σ := ∑ ℓ ∈ s, Real.log ℓ * (B.relGrpOver_4 ℓ t S).toReal
  set R := FMS.rank (S.map (mvPolyFractionRing t) : B.M.Sub κ) * (c + logFinrank_6 F) +
      2 * (lamBinEnt (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))
  have key : 2 * D * (d.deg Y / (2 * D) - d.deg (subAux_51 parAux_2 e (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) ⊥)) / (2 * D) -
      d.deg (subAux_51 parAux_2 e (S.map (mvPolyFractionRing t))) / (2 * D) + σ) ≤ 2 * D * R := by
    have e1 : 2 * D * (d.deg Y / (2 * D) - d.deg (subAux_51 parAux_2 e (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) ⊥)) / (2 * D) -
        d.deg (subAux_51 parAux_2 e (S.map (mvPolyFractionRing t))) / (2 * D) + σ) = d.deg Y -
        d.deg (subAux_51 parAux_2 e (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) ⊥)) -
        d.deg (subAux_51 parAux_2 e (S.map (mvPolyFractionRing t))) + 2 * D * σ := by
      field_simp
    rw [e1]
    have eRCore : 2 * D * R = 2 * D * FMS.rank (S.map (mvPolyFractionRing t) : B.M.Sub κ) * (c + logFinrank_6 F) +
        2 * (2 * D * (lamBinEnt (Fintype.card ι + Fintype.card κ) +
          (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))) := by
      ring
    rw [eRCore]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)
end BasisENNReal
end Arithmetic.AllDegreesForm
end
end

/- P.M37887 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
namespace Arithmetic.AllDegreesForm
open InnerProductSpace Module Submodule
/-- 用反证法证明该结论。 -/
theorem upperLower : ClosedCondSubCondCond := by
  intro mulLeCast upper lower _ E _ _ n b ρ ρ' hb hminAux hSpanGtWithLp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, hspanA, hLogLeZ_2⟩ := mulLeCast E n b hb
  have hSpanEq_4 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), hspanA, span_span_of_tower]
  have hupAux : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ hLogLeZ_2 fun y hy hy0 hy' => hSpanGtWithLp y (hSpanEq_4 ▸ hy) hy0 (hspanA ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have hLtOfLtOfLeEq_4 : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi))
      (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact hminAux _ (hspanA ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have hlowAux : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ hLogLeZ_2 ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, mulLeAdd, hcoord⟩ := clogBound b₁ (by positivity) hupAux hlowAux
  set L := span ℤ (Set.range b₁)
  have hZImpl : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := sumEq_54 L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span hZImpl) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply hZImpl i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, hspanA]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := mulLeAdd j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j,
          (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := hcoord c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring
end Arithmetic.AllDegreesForm
section
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
variable {F : Type} [Field F] [NumberField F]
/-- 用反证法证明该结论。 -/
theorem resolveLeftMapZero {J : FractionalIdeal (𝓞 F)⁰ F} {x : mixedSpace F} {ε : ℝ}
    (hε : 0 < ε)
    (hD : √|(discr F : ℝ)| ≤ (6 / ε) ^ finrank ℚ F) (hx : x ∉ mixedSpaceAux J ε) :
        InfinitePlaceDiscrCond x ε J := by
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have hb0Aux : b ≠ 0 := hab.resolve_left (by simp)
    obtain ⟨w, hw⟩ := fractionalIdealLeFinrank hb hb0Aux
    refine ⟨w, ?_⟩
    simp only [map_zero, mul_zero, add_zero, normAtPlace_apply]
    calc √|(discr F : ℝ)| * ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≤
          (6 / ε) ^ finrank ℚ F * w b ^ finrank ℚ F :=
          mul_le_mul hD hw (by exact_mod_cast FractionalIdeal.absNorm_nonneg J) (by positivity)
      _ = (6 * (w b / ε)) ^ finrank ℚ F := by rw [← mul_pow]; ring_nf
      _ ≤ (6 * max 0 (w b / ε)) ^ finrank ℚ F := by gcongr; exact le_max_right _ _
  · by_contra h
    push Not at h
    exact hx ⟨a, ha, ha0, b, hb, h⟩
/-- 用反证法证明该结论。 -/
theorem hIDiscr : NumberFieldFractionalIdealCond_4 := by
  intro F _ _ I I' hI hI'
  obtain ⟨ε₁, hε₁, h₁⟩ := volumeBound_3 hI
  obtain ⟨ε₂, hε₂, h₂⟩ := volumeBound_3 hI'
  set s := √|(discr F : ℝ)|
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set ε := min ε₁ (min ε₂ (6 / (s + 1)))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (by positivity))
  have hD : s ≤ (6 / ε) ^ finrank ℚ F := by
    have h6Aux : s + 1 ≤ 6 / ε := by
      rw [le_div_iff₀ hε]
      calc (s + 1) * ε ≤ (s + 1) * (6 / (s + 1)) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = 6 := by field_simp
    calc s ≤ 6 / ε := by linarith
      _ ≤ (6 / ε) ^ finrank ℚ F := le_self_pow₀ (by linarith) finrank_pos.ne'
  set D := fundamentalDomain (latticeBasis F)
  have hA := h₁ ε hε (min_le_left _ _)
  have hB := h₂ ε hε ((min_le_right _ _).trans (min_le_left _ _))
  have hlt : volume ((mixedSpaceAux I ε ∪ mixedSpaceAux I' ε) ∩ D) < volume D := by
    have hle : volume ((mixedSpaceAux I ε ∪ mixedSpaceAux I' ε) ∩ D) ≤
        volume (mixedSpaceAux I ε ∩ D) + volume (mixedSpaceAux I' ε ∩ D) := by
      rw [Set.union_inter_distrib_right]; exact measure_union_le _ _
    refine hle.trans_lt ?_
    have hDt : volume D ≠ ⊤ := (fundamentalDomain_isBounded (latticeBasis F)).measure_lt_top.ne
    have hA' : volume (mixedSpaceAux I ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top hDt (measure_mono Set.inter_subset_right)
    have hB' : volume (mixedSpaceAux I' ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top hDt (measure_mono Set.inter_subset_right)
    rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hA', hB'⟩) hDt,
        ENNReal.toReal_add hA' hB']
    rw [← ENNReal.toReal_lt_toReal (by finiteness) hDt, ENNReal.toReal_mul] at hA hB
    norm_num at hA hB
    linarith
  obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x ∉ mixedSpaceAux I ε ∪ mixedSpaceAux I' ε := by
    by_contra h
    push Not at h
    exact (lt_irrefl _) (hlt.trans_le (measure_mono fun y hy => ⟨h y hy, hy⟩))
  rw [Set.mem_union, not_or] at hx
  exact ⟨x, ε, hε, resolveLeftMapZero hε hD hx.1,
      resolveLeftMapZero hε hD hx.2⟩
end Arithmetic.AllDegreesForm
end
namespace Arithmetic.AllDegreesForm
/-- 由h.primesMatrix推出该结论。 -/
theorem primesMatrix_5 : NumberFieldBasisCond_8 := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.primesMatrix ℓ t X Y, fun ℓ _ _ _ t t' S n httAux hn =>
      h.primesMatrix_3 ℓ t t' S n httAux hn,
    fun ℓ y hy => h.primesMatrixCond ℓ y hy⟩
end Arithmetic.AllDegreesForm
noncomputable section
namespace Arithmetic.AllDegreesForm
/-- 由he推出该结论。 -/
theorem degFinrank_2 : NumberFieldBasisCond_3 := fun _A d _F _ _ _ω e _B he scale =>
  ⟨BasisENNReal.degFinrank scale.toNumberFieldBasisFinrankActData_2 e d he,
      BasisENNReal.finrankFinrankPos_15 d scale he⟩
end Arithmetic.AllDegreesForm
end
end

/- P.M34501 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
namespace Arithmetic.AllDegreesForm
/-- 由wideReduced推出该结论。 -/
theorem wideReducedHIDiscr : NumberFieldBasisCond_7 :=
  wideReduced hIDiscr
    (upperLower succNormBound isLtLeDef logGramSchmidt clogLePowClog)
/-- 由frobBasis推出NumberFieldCond_23。 -/
theorem basisFinrankCharPrime : NumberFieldCond_23 :=
  frobBasis wideReducedHIDiscr closedClosed cardCardNeZero basisCond basisFinrank_3
      normNormNeZeroIff arithAllDegreesForm_13
    submSystem_10 charPrime normNatAbs hprimePrime polynomialEqAct primeMatrix powerAct
        primesMatrix_5 degFinrank_2
end Arithmetic.AllDegreesForm
end

/- P.M63459 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
/-- 由matrixBound_52推出PrimesMatrixCond_6。 -/
theorem arithAux_122 : PrimesMatrixCond_6 := fun A q x Θ T => Arithmetic.E.ValMvP.matrixBound_52 (A.natNeEval2 q) x Θ T
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
