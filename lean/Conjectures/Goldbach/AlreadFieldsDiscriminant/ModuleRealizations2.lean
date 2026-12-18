import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations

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

/- P.M97292 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace ArithAllDegreesFormCond_10
variable {p : ℕ} [Fact p.Prime]
/-- 分情形证明OrthonormalCond。 -/
theorem matrixAux_136 (σ : Type) [Fintype σ] [DecidableEq σ] : OrthonormalCond (1 : Matrix σ σ (WittField p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (WittField p)) α l).coeff 0) = fun α =>
      Pi.single α (1 : ResGeo.PFC p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold OrthonormalCond
  rw [key]
  convert (Pi.basisFun (ResGeo.PFC p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]
/-- 由多项式不等式推出非正。 -/
theorem tNonpos_2 {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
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
/-- 由线性关系推出差的上界。 -/
theorem matrixMulLeMulOfNonnegLeft {X : Type*} [MetricSpace X] [RMA X] [CAT0 X] (x y x' y' : X)
    {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |cPair x y - cPair x' y'| ≤ radius x * ε + (radius y + ε) * ε := by
  have first : |cPair x y - cPair x y'| ≤ radius x * ε :=
    (matLeDist2 x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (valNN x))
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
/-- 由多项式不等式推出该结论。 -/
theorem hruleZeta : ArithAllDegreesFormCond_10 := by
  intro hNlt p _ _ W n ζ ξ κ _ _ hex hrule htrAux A σ _ _ _ _ Z w a b hZImpl hw
  obtain ⟨κ₁, l, hZetaDistinct⟩ := hex.zeta
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := htrAux (I := Bool) (τ := fun _ => σ) Z w
      (fun _ => (1 : Matrix σ σ (WittField p)))
    (fun i => if i then a else b) hZImpl hw fun _ => matrixAux_136 σ
  have hG := hZetaDistinct.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |cPair (ξ Z w a) (ξ Z w b) - G| ≤
      (radius (ξ Z w a) + radius (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := valuationAlgebraMap_5 ε hε
    have hHomogGe : ∀ c : σ × Fin n → ℝ≥0, SuccH (isHomA hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (isHomA hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [hrule.base E c hE] at h
      exact (hNlt p W.M fun _ => isHomA hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have uniformPointsSucc := hHomogGe a (by simpa using hN true)
    have dbCore := hHomogGe b (by simpa using hN false)
    have hip : cPair (isHomA hΦ (ζ E a)) (isHomA hΦ (ζ E b)) = G := by
      rw [FMS.mat43]; exact hG
    have := matrixMulLeMulOfNonnegLeft (ξ Z w a) (ξ Z w b) _ _ uniformPointsSucc dbCore
    rw [hip] at this
    nlinarith
  have h0 := tNonpos_2 (add_nonneg (valNN _) (valNN _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace ArithAllDegreesFormCond_2
variable {p : ℕ} [Fact p.Prime]
/-- 逐点验证两项恒等式。 -/
theorem xEqY_2 {L : Type*} [CRL L] {x y : L2F L} (h : ∀ ε > 0, SuccH x y ε) : x = y := by
  have le : ∀ {x y : L2F L}, (∀ ε > 0, SuccH x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact L2F.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))
/-- 逐点验证LocU。 -/
theorem zModToFunGt_2 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {q : ℕ} [NeZero q] {E : σ → MSS → ZMod q}
    (hE : LocU fun ω α => E α ω) (i : τ ↪ σ) : LocU fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (ResGeo.cardEqSubtype f hf)
/-- 逐点验证OrthonormalCond。 -/
theorem coeffBasisFun {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ)
    (M : Matrix τ σ (WittField p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : OrthonormalCond M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (ResGeo.PFC p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold OrthonormalCond
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective
end ArithAllDegreesFormCond_2
open ArithAllDegreesFormCond_2 in
/-- 分情形证明该结论。 -/
theorem ruleZeta : ArithAllDegreesFormCond_2 := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a hZImpl hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let submAux_51 : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (WittField p) := fun b => match b with
    | false => (1 : Matrix σ σ (WittField p))
    | true => S.map (Int.cast : ℤ → WittField p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have isTranscendenceBasisElim_2 : OrthonormalCond (S.map (Int.cast : ℤ → WittField p)) := coeffBasisFun i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have singleEqOne : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], OrthonormalCond (1 : Matrix ρ ρ (WittField p)) :=
      fun {ρ} _ _ =>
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
  have pulled := rule.pull E S (1 : Matrix τ τ (WittField p)) a' hE hU singleEqOne
  rw [evalEqZero_3, rule.base _ a' hEi, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have hMulEqSubmatrix : S.map (Int.cast : ℤ → WittField p) * w = w.submatrix i id := by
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
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → WittField p)) a' := sub.trans pulled
    rw [e, ← hMulEqSubmatrix]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace MatrixIsUnitCond
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明OrthonormalCond。 -/
theorem isUnitWittVector {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittField p))
    (hM : IsUnit M.det) : OrthonormalCond M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit
/-- 化简后证明两项恒等式。 -/
theorem xEqY_2 (hNlt : PrimeSubfieldCond_2) {M : FMS.{0} (ResGeo.PFC p)} {x y : M.F}
    (h : ∀ ε > 0, SuccH x y ε) : x = y := by
  have hx : AtTopCond_2 p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using PPM.SuccH.reflA x le_rfl⟩
  have hy : AtTopCond_2 p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D :=
              pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (hNlt p M (fun _ => x)).2.1 x y hx hy
end MatrixIsUnitCond
open MatrixIsUnitCond in
/-- 改写后证明MatrixIsUnitCond。 -/
theorem hruleHbase : MatrixIsUnitCond := by
  intro hNlt p _ _ W n ζ ξ κ _ _ _ hrule hT σ _ _ M a hM hbase A _ _ Z w hZImpl hw
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1)
      (fun _ => a) hZImpl hw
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
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SuccH sgSub MatMod)
namespace SubmZModCond_6
variable {p : ℕ} [Fact p.Prime]
/-- 按条件分段定义matrixAux_426。 -/
def matrixAux_426 {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (ResGeo.PFC p)ˣ) :
    Matrix σ σ (WittField p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : ResGeo.PFC p) else 1
/-- 化简后证明matrixAux_426为一。 -/
theorem matrixEqOne_42 {σ : Type} [DecidableEq σ] (t : σ → (ResGeo.PFC p)ˣ) :
    matrixAux_426 ∅ t = 1 := by
  simp [matrixAux_426]
/-- 化简后证明matrixAux_426恒等式。 -/
theorem matrixEq_432 {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (ResGeo.PFC p)ˣ) :
    matrixAux_426 Finset.univ t = Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : ResGeo.PFC p) := by
  simp [matrixAux_426]
/-- 分情形证明matrixAux_426恒等式。 -/
theorem matrixEq_444 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ}
    (hβ : β ∉ s)
    (t : σ → (ResGeo.PFC p)ˣ) : matrixAux_426 (insert β s) t =
        matrixAux_90 β (t β) (matrixAux_426 s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [matrixAux_426, matrixAux_90, hβ]
    · simp [matrixAux_426, matrixAux_90, Matrix.diagonal_apply_ne _ hα]
  · simp [matrixAux_426, matrixAux_90, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all
/-- 分情形证明OrthonormalCond。 -/
theorem matrixAux_434 [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (t : σ → (ResGeo.PFC p)ˣ) :
    OrthonormalCond (matrixAux_426 s t) := by
  let u : σ → (ResGeo.PFC p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (matrixAux_426 s t α l).coeff 0) = u • fun α =>
      Pi.basisFun (ResGeo.PFC p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [matrixAux_426, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [matrixAux_426, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold OrthonormalCond
  rw [e]
  exact (Pi.basisFun (ResGeo.PFC p) σ).linearIndependent.units_smul u
/-- 逐点验证两项恒等式。 -/
theorem yEq_6 (lim : PrimeSubfieldCond_2) {M : FMS.{0} (ResGeo.PFC p)} (N : MatMod M) {y z : M.F}
    (hy : N.DifferentiableIcc y)
    (s : ℕ → (ResGeo.PFC p)ˣ) (h : AtTopCond_2 p (fun D => sgSub (N.tor p D (s D)) • y) z) :
        z = y := by
  have fix : (fun D => sgSub (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => APF.PPM.sgEqX fun a => MatMod.stabA (hy a) _
  rw [fix] at h
  have const : AtTopCond_2 p (fun _ => y) y := ⟨0, .of_forall fun _ => SuccH.reflA y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const
end SubmZModCond_6
open SubmZModCond_6 in
/-- 用归纳法证明SubmZModCond_6。 -/
theorem limKey : SubmZModCond_6 := by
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
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace ArithAllDegreesFormCond_4
/-- 由Matrix构造matrixAux_266。 -/
def matrixAux_266 {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))
/-- 用外延性验证matrixAux_266为一。 -/
theorem matrixEqOne_27 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ)
    (c : R) :
    (matrixAux_266 α γ c).det = 1 := by
  have mulLeAdd : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold matrixAux_266
  rw [mulLeAdd α, mulLeAdd γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]
/-- 分情形证明和式恒等式。 -/
theorem updateRowEqMatrix_2 {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = matrixAux_266 α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixAux_266, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply,
        Finset.sum_add_distrib,
      (add_mul)]
  · simp [matrixAux_266, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]
end ArithAllDegreesFormCond_4
/-- 改写后证明该结论。 -/
theorem hruleMatrix_2 : ArithAllDegreesFormCond_4 := by
  intro hN primeCond_23 hSB p _ _ W n ζ ξ κ hn hp hex hrule hT hU A σ _ _ _ _ Z w a α γ i χ hNeA hZImpl hw hlev
  rw [ArithAllDegreesFormCond_4.updateRowEqMatrix_2]
  refine primeCond_23 hN p W n ζ ξ κ hn hp hex hrule hT
      (ArithAllDegreesFormCond_4.matrixAux_266 α γ ((p : WittField p) ^ i * χ)) a ?_ ?_ Z w hZImpl hw
  · rw [ArithAllDegreesFormCond_4.matrixEqOne_27 hNeA]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex hrule hT hU E a α γ i χ hNeA hE hlev
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
end

/- P.M19389 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace SubfieldMatrixCond
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明IsUnit。 -/
theorem isUnitMatrix {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (ResGeo.PFC p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l
        (WittVector.teichmuller p (t : ResGeo.PFC p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_202 {A σ : Type} [Fintype A] [DecidableEq A] (l : A)
    (t : (ResGeo.PFC p)ˣ)
    (w : Matrix σ A (WittField p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : ResGeo.PFC p))) =
        matrixAux_90 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, matrixAux_90, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]
/-- 逐点验证所需的Φ存在。 -/
theorem isHomogeneousEq_3 {W : ResGeo.ResGG p} (u : (APF.PPM.mvMat W.M)ˣ) :
    ∃ (Φ : W.M.toSMS.Hom W.M.toSMS) (hΦ : FMS.SubAppH Φ), ∀ x, isHomA hΦ x =
        APF.PPM.sgSub u • x := by
  obtain ⟨Φ, hΦ, app⟩ := FMS.app12 u
  exact ⟨Φ, hΦ, fun x => L2F.ext (funext
      fun s => by rw [APF.PPM.isHomEqApp, APF.PPM.sgEqStep, app])⟩
/-- 由div_atTop推出幂的上界。 -/
theorem powBoundAux_241 (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop,
    c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)
end SubfieldMatrixCond
open SubfieldMatrixCond in
/-- 改写后证明SubfieldMatrixCond。 -/
theorem ruleEventuallyAll : SubfieldMatrixCond := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨isUnitMatrix l t, fun Z I τ _ _ L a hZImpl hL => ⟨Z, hZImpl, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, tendstoGtEval⟩ := rule.smLeSum Z l hZImpl
  choose c hc using fun i => tendstoGtEval (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and
      (eventually_all.2 fun i => powBoundAux_241 (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, polynomialAeval_27⟩ := isHomogeneousEq_3 (N.tor p D (adjoinRoot D t))
  obtain ⟨Ψ, hΨ, hSingleEq_3⟩ := isHomogeneousEq_3 (N.tor p D (adjoinRoot D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [hSingleEq_3, polynomialAeval_27, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [polynomialAeval_27, matrixEq_202]
    exact (hD.1 i).mono (hD.2 i)
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
open APF.ResGeo (LocU cardEqSubtype)
namespace MatrixDetCond_9
/-- 按条件分段定义matrixAux_505。 -/
def matrixAux_505 {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0
/-- 化简后证明和式恒等式。 -/
theorem matrixEqInl_6 {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((matrixAux_505 i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [matrixAux_505]
/-- 改写后证明乘积恒等式。 -/
theorem inlEq_47 {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (matrixAux_505 i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [matrixAux_505]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [matrixAux_505, this]
  · simp
variable {p : ℕ} [Fact p.Prime]
/-- 逐点验证OrthonormalCond。 -/
theorem matrixCast_7 {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (WittField p)} (hM : OrthonormalCond M) :
        OrthonormalCond (M * (matrixAux_505 i).map (Int.cast : ℤ → WittField p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (ResGeo.PFC p) (ResGeo.PFC p) fun β =>
      Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (ResGeo.PFC p) (ResGeo.PFC p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (matrixAux_505 i).map (Int.cast : ℤ → WittField p)) γ l).coeff 0) = fun γ β =>
          (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, inlEq_47]
  rw [h]
  exact hM
/-- 逐点验证OrthonormalCond。 -/
theorem wittVectorConstantCoeff_2 {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (WittField p)} {w : Matrix σ A (WittField p)}
    (hL : OrthonormalCond L) (hw : OrthonormalCond w) : OrthonormalCond (L * w) := by
  let f : WittField p →+* ResGeo.PFC p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l =>
      ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f,
        ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this
end MatrixDetCond_9
open MatrixDetCond_9 in
/-- 逐点验证MatrixDetCond_9。 -/
theorem ruleEquiv : MatrixDetCond_9 := by
  intro traceEqZero p _ _ W n ζ ξ κ _ _ _ rule move_coordinatePartition A σ I τ _ _ _ _ _ _ Z w L a hZImpl hw hL
  classical
  obtain ⟨i, g, hdetAux, hg⟩ := traceEqZero p A σ w hw
  obtain ⟨V, hZV, -, -⟩ := rule.indepFunGt (B := Unit) Z Z hZImpl hZImpl
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (WittField p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (WittField p) := (matrixAux_505 i).map (Int.cast : ℤ → WittField p)
  let Q : Matrix A (A ⊕ Unit) (WittField p) :=
      (matrixAux_505 (Function.Embedding.refl A)).map (Int.cast : ℤ → WittField p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, hdetAux]
  have boundedDegree_141 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, inlEq_47]
      simp [g', e, P, Matrix.mul_apply, matrixAux_505, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, matrixAux_505, (hg α).1]
  obtain ⟨-, algMap147⟩ := move_coordinatePartition g' hdet'
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := algMap147 (Sum.elim Z V) (fun j => L j * P) a hZV fun j =>
      matrixCast_7 i (hL j)
  have hsub : LocU fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (cardEqSubtype (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := valuationAlgebraMap_5 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have hEImpl : (fun α ω => ∑ β, ((matrixAux_505 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α =>
      E (Sum.inl (i α)) := by
    funext α ω
    exact matrixEqInl_6 i (fun β => E β ω) α
  have hE'' : (fun ω α => ∑ β, ((matrixAux_505 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α =>
      E (Sum.inl (i α)) ω := by
    funext ω α
    exact matrixEqInl_6 i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((matrixAux_505 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact matrixEqInl_6 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have hZCore_2 : (fun ω l => ∑ β, ((matrixAux_505 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact matrixEqInl_6 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (matrixAux_505 i) (L j) (a j) hE (by rw [hE'']; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (matrixAux_505 (Function.Embedding.refl A)) (L j * w) (a j) hZV
    (by rw [hZCore_2]; exact hZImpl) (wittVectorConstantCoeff_2 (hL j) hw)
  rw [hEImpl] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← boundedDegree_141, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
/-- 要求幂恒等式。 -/
def SubmZModCond_14 : Prop := PrimeSubfieldCond_2 → MatrixIsUnitCond → SubmZModCond_6 →
    PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ =>
  SubmZModCond_4 ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a
      (α γ : σ) (i : ℕ)
    (t : ResGeo.PFC p), α ≠ γ → LocU (fun ω α => E α ω) →
        (∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittField p)).updateRow α
      (Pi.single α (1 : WittField p) + ((p : WittField p) ^ i * WittVector.teichmuller p t) •
          (Pi.single γ (1 : WittField p) : σ → WittField p)))
      a = ζ E a
/-- 要求Matrix.diagonal恒等式。 -/
def SubmZModCond_5 : Prop := PrimeSubfieldCond_2 → ArithAllDegreesFormCond_11 → ArithAllDegreesFormCond_2 → ArithAllDegreesFormCond_10 → MatrixIsUnitCond → SubmZModCond_6 →
    SubmZModCond_14 →
  PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmZModCond_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (u : σ → WittField p),
    LocU (fun ω α => E α ω) → (∀ α, (p : WittField p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open Arithmetic.AllDegreesForm
/-- 由lim推出SubmZModCond_18。 -/
theorem limGram (gramAux_6 : ArithAllDegreesFormCond_11) (gram : ArithAllDegreesFormCond_10) (sub : ArithAllDegreesFormCond_2) (gramAux_8 : MatrixIsUnitCond)
    (lamVec : SubmZModCond_6) (gramAux_9 : SubmZModCond_14) (one : SubmZModCond_5) :
        SubmZModCond_18 :=
  fun lim => one lim gramAux_6 sub gram gramAux_8 lamVec gramAux_9
/-- 由limRule推出LamCond_2。 -/
theorem gramNormal (gramAux_6 : ArithAllDegreesFormCond_11) (gram : ArithAllDegreesFormCond_10) (sub : ArithAllDegreesFormCond_2) (normal : SystemLeadCond_2)
    (gramAux_8 : MatrixIsUnitCond)
    (lamVec : SubmZModCond_6) (gramAux_9 : SubmZModCond_14) (one : SubmZModCond_5)
    (unit : ArithAllDegreesFormCond_3)
    (gramAux_7 : SubmZModCond_9) (mvPDvdEval : ArithAllDegreesFormCond_4) : LamCond_2 :=
  limRule gramAux_6 gram sub normal gramAux_8 lamVec
    (limGram gramAux_6 gram sub gramAux_8 lamVec gramAux_9 one) unit gramAux_7 mvPDvdEval
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
/-- 化简后证明两项恒等式。 -/
private theorem xEqY_2 (lim : PrimeSubfieldCond_2) {p : ℕ} [Fact p.Prime] {M : FMS.{0} (ResGeo.PFC p)}
    {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, SuccH x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => SuccH.reflA x (by simp)⟩
      ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e
/-- 清分母后证明SuccH。 -/
private theorem sfGe {p : ℕ} [Fact p.Prime] {M : FMS.{0} (ResGeo.PFC p)} {x y : M.F} {c : ℝ}
    (t : ℝ≥0) (h : SuccH x y c) : SuccH (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RMA.valEqZero3, RMA.valEqZero3]
    exact SuccH.reflA _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [L2F.stepBd ht, L2F.stepBd ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp
/-- 用外延性验证OrthonormalCond。 -/
private theorem matrixAux_136 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    OrthonormalCond (1 : Matrix σ σ (WittField p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (WittField p)) α l).coeff 0) = fun α =>
      Pi.basisFun (ResGeo.PFC p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold OrthonormalCond
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent
/-- 由多项式不等式推出该结论。 -/
theorem limRule_2 : ArithAllDegreesFormCond_11 := by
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
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons,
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
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [isHomA, FMS.cone2] at n1
    have := n1.symm.trans (sfGe t n0)
    exact this.mono (by nlinarith)
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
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
