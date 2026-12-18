import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations6
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations7
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ImageDefectBasics3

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

/- P.M62413 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
open ArithAllDegreesFormCond_56 in
/-- 分情形证明该结论。 -/
theorem limLevels : ArithAllDegreesFormCond_58 := by
  intro lim mvPIffEval levels faceAux p _ _ W _ D S U lam m hU hI ok o ho ξ finIdx ι Za c t hξ hAevalIffEval hred
      hoff hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine mvPIffEval p W D S U lam m hU hI ok o ho ξ finIdx hξ hAevalIffEval _ _ hunif (matrixFinrank_2 _) fun k => ?_
    cases k
    · exact ⟨1, by simp [matrixFinrank]⟩
    · refine ⟨0, ?_⟩
      simp only [matrixFinrank, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have hcoAux : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (PFC p)ˣ := Units.mk0 t ht
  set X := isHomE ι (bVec 1 : VecPow p m)
  set V := submZMod_20 Za X 0 with hV
  set V' : Bool → MSS → ZMod (p ^ (o + 1)) := fun b ω => ResGeo.lowDigits p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with heAux
  set finsuppStrictBd : Matrix Unit Bool (WittField p) := matrixFinrank ((p : WittField p) ^ c) with hw0
  have hHunifEq : LocU fun ω b => V' b ω := polyIdGt hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, hNu, hNdCore⟩, N', hN', hMulEqDivMulLeSelf, lamHunif_5⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ finIdx ι Za hξ hAevalIffEval hred hoff hunif
  obtain ⟨C, hC⟩ := faceAux p W D S U lam m hU hI ok o ho ι c u Za N N' hcoAux hred hunif hNu hNdCore
      hMulEqDivMulLeSelf lamHunif_5
  have hint : finIdx V' finsuppStrictBd e' = ξ V finsuppStrictBd e :=
    mvPIffEval p W D S U lam m hU hI ok o ho ξ finIdx hξ hAevalIffEval V finsuppStrictBd hunif (matrixFinrank_2 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, matrixFinrank]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, matrixFinrank]⟩
  have hy : finIdx V' finsuppStrictBd e' = S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have hL1Aux : L false = 1 := rfl
    have mulLeAdd : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : WittField p)) = finsuppStrictBd := by
      ext _ b
      cases b <;> simp [hL, hw0, matrixFinrank]
    have hY := RuleZeroHom.zModGt_12 hHunifEq L hL1Aux
    rw [← mulLeAdd, RuleZeroHom.matrixEqZMod hAevalIffEval.2 hHunifEq L hL1Aux, heAux, S.finsupp3 ok.pf hY,
        Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, submZMod_20, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [ResGeo.polyId2L hle, ResGeo.polyIdL hle, ResGeo.polyEqMod hle (_ ^ c), map_pow,
        map_natCast]
    ring
  have htu : ((u : (PFC p)ˣ) : PFC p) = t := rfl
  have hx : AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D u)) • S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (matrixFinrank ((p : WittField p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D u)) • ξ V finsuppStrictBd e)
        (ξ V (matrixAux_90 true u finsuppStrictBd) e) :=
      hN.2 finsuppStrictBd e u (matrixFinrank_2 _)
    have hscAux : matrixAux_90 true u finsuppStrictBd = matrixFinrank ((p : WittField p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [matrixAux_90, hw0, matrixFinrank, htu, mul_comm]
    rw [hscAux, ← hint, hy] at h
    exact h
  have hx' : AtTopCond_2 p (fun D => sgSub (N'.tor p D (adjoinRoot D u⁻¹)) • S.G (gam U)
      (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (finIdx V' (matrixFinrank ((p : WittField p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : AtTopCond_2 p (fun D => sgSub (N'.tor p D (adjoinRoot D u⁻¹)) • finIdx V' finsuppStrictBd e')
        (finIdx V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e') :=
      hN'.2 finsuppStrictBd e' u⁻¹ (matrixFinrank_2 _)
    have hfr : OrthonormalCond (matrixAux_90 false u⁻¹ finsuppStrictBd) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [matrixAux_90, hw0, matrixFinrank, htu, ht] at this
    have hunit : finIdx V' (Matrix.of fun α l =>
        WittVector.teichmuller p t * matrixAux_90 false u⁻¹ finsuppStrictBd α l) e' =
        finIdx V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e' := hAevalIffEval.2.unit V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e'
            (fun _ => WittVector.teichmuller p t) hHunifEq hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have mulLeAdd : (Matrix.of fun α l => WittVector.teichmuller p t * matrixAux_90 false u⁻¹ finsuppStrictBd α l) =
        matrixFinrank ((p : WittField p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [matrixAux_90, hw0, matrixFinrank, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [matrixAux_90, hw0, matrixFinrank, mul_comm]
    rw [← hunit, mulLeAdd, hy] at h
    exact h
  exact RuleZeroHom.yEq_6 lim hx' hx ⟨C, hC⟩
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
/-- 要求ZModTorCond。 -/
def PrimeNeZeroCond_66 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n)
      (ξ : SubmZModCarrier W n) (κ : ℝ)
    (Z X : MSS → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatMod W.M), BaseSubmZModBotData ζ ξ κ → BaseSubmZModRuleData ζ ξ →
    LocU (fun ω b => submZMod_20 Z X 0 b ω) → (∀ z, MatrixSubfieldCond ζ ξ (submZMod_20 Z X z) false (L z)) →
    ZModTorCond ξ (submZMod_20 Z X 0) L
/-- 要求该结论。 -/
def PrimeNeZeroCond_64 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmZModCarrier W n)
    (V : Bool → MSS → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatMod W.M), p ≠ 2 → BaseSubmZModRuleData ζ ξ →
    LocU (fun ω b => V b ω) → ZModTorCond ξ V L → ZModMatrixFinrankCond ξ V L
/-- 要求所需的c存在。 -/
def PrimeNeZeroCond_60 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (m : ℕ) (ζ : BotCases W (m + 1))
      (ξ : SubmZModCarrier W (m + 1))
    (V : Bool → MSS → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → MatMod W.M), BaseSubmZModRuleData ζ ξ →
    LocU (fun ω b => V b ω) → ZModMatrixFinrankCond ξ V L → ∀ (z y : WittField p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : WittField p, (WittVector.frobenius)^[D + m] x = z →
        SuccH (sgSub (ofFnUnits L D x) • ξ V (matrixFinrank y) a) (ξ V (matrixFinrank (y + z)) a) (c / (p : ℝ) ^ D)
/-- 要求LocU等条件同时成立。 -/
def LamSubfieldCond_2 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : SubmZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p))
      (X : SFModules o Ω (wtInner p (gam U) (gam U)))
    (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), LamGamCond S U lam o ξ →
    (∀ N, ModulesH N → FMS.mapF φ (hφ Unit) (X.ζ N) = S.wittLow (gam U) lam ι N) →
    LocU (fun ω b => submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 b ω) ∧
    ∀ z, MatrixSubfieldCond (S.gramEqDet (gam U) (o + 1)) ξ
        (submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) z) false
      ((X.finsuppEqAdd z).map hφ)
/-- 要求X.finsuppEqAdd恒等式。 -/
def LamSubfieldCond_3 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : SubmZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p))
      (X : SFModules o Ω (wtInner p (gam U) (gam U)))
    (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), LamGamCond S U lam o ξ →
    (∀ N, ModulesH N → FMS.mapF φ (hφ Unit) (X.ζ N) = S.wittLow (gam U) lam ι N) →
    ((X.finsuppEqAdd 0).map hφ).up =
      ξ (submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0) (matrixFinrank 0)
          (Pi.single ((), Fin.last o) 1)
/-- 要求SubmZModCond_8。 -/
def LamGamCond_5 : Prop := PrimeNeZeroCond_3 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ finIdx, LamGamCond S U lam o finIdx) → (LamSubmCond_2 S U lam m fun _ => True) →
      GamLamCond S U lam →
    ∀ ξ, LamGamCond S U lam m ξ → SubmZModCond_8 (S.gramEqDet (gam U) (m + 1)) ξ (wtInner p (gam U) (gam U))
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
/-- 由整数约束推出PrimeNeZeroCond_3。 -/
theorem lamGt_19 (faceAux : PrimeNeZeroCond_66) (zMod_57 : PrimeNeZeroCond_64)
    (product : PrimeNeZeroCond_60) (levels : LamSubfieldCond_2) (base : LamSubfieldCond_3) :
    PrimeNeZeroCond_3 fun S U lam _ => GamLamCond S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.seven_le; omega
  obtain ⟨valE2, subMemL⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := faceAux p W (o + 1) _ ξ _ (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o))
      (fun y => (X.finsuppEqAdd y).map hφ)
    hξ.2 hξ.1.1 valE2 subMemL
  have subfieldAux_2 := zMod_57 p W (o + 1) _ ξ _ _ odd hξ.1.1 valE2 T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 valE2 subfieldAux_2 z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx
/-- 由Dg推出LamGamCond_2。 -/
theorem lamFull_3 (faceAux : PrimeNeZeroCond_66) (zMod_57 : PrimeNeZeroCond_64)
    (product : PrimeNeZeroCond_60) (levels : LamSubfieldCond_2) (base : LamSubfieldCond_3)
    (ackGt_2 : LamGamCond_5) :
    LamGamCond_2 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact ackGt_2 p W Dg S U lam m hU hI ok full agree
    (lamGt_19 faceAux zMod_57 product levels base p W Dg S U lam m hU hI ok) ξ hξ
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
namespace PrimeNeZeroCond_66
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}
/-- 按条件分段定义matrixAux_259。 -/
def matrixAux_259 (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)
omit [Fact p.Prime] in
/-- 逐点验证submZMod_20恒等式。 -/
theorem submZModEqMatrix_2 (Z X : MSS → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    submZMod_20 Z X z = fun α ω => ∑ β, ((matrixAux_259 (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * submZMod_20 Z
        X 0 β ω := by
  funext α ω
  cases α <;> simp [submZMod_20, matrixAux_259]
  ring
omit [Fact p.Prime] in
/-- 改写后证明LocU。 -/
theorem submZModGt_6 {Z X : MSS → ZMod (p ^ n)} (h : LocU fun ω b => submZMod_20 Z X 0 b ω)
    (z : ZMod (p ^ n)) :
    LocU fun ω b => submZMod_20 Z X z b ω :=
  h.surjRightInverse fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, submZMod_20, zero_mul, add_zero, Bool.false_eq_true,
        ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩
omit [NeZero p] in
/-- 化简后证明OrthonormalCond。 -/
theorem coeffBasisFun {w : Matrix Unit Bool (WittField p)} (h : (w () false).coeff 0 ≠ 0) :
    OrthonormalCond w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false
omit [NeZero p] in
/-- 化简后证明OrthonormalCond。 -/
theorem matrixFinrank_2 (y : WittField p) : OrthonormalCond (matrixFinrank y) :=
  coeffBasisFun (by simp [matrixFinrank])
omit [NeZero p] in
/-- 用外延性验证秩恒等式。 -/
theorem matrixFinrankEq_3 (r : ℤ) (s : WittField p) :
    matrixFinrank s * (matrixAux_259 r).map (Int.cast : ℤ → WittField p) = matrixFinrank ((r : WittField p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, matrixFinrank, matrixAux_259]
  ring
end PrimeNeZeroCond_66
open PrimeNeZeroCond_66 in
/-- 用外延性验证PrimeNeZeroCond_66。 -/
theorem pullSubmZMod : PrimeNeZeroCond_66 := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have mvPolyEval_44 := submZModGt_6 hU z
  have pull : ∀ s, ξ (submZMod_20 Z X z) (matrixFinrank s) a =
      ξ (submZMod_20 Z X 0) (matrixFinrank ((z.val : WittField p) + s)) a := by
    intro s
    have e := hF.pull (submZMod_20 Z X 0) (matrixAux_259 (z.val : ℤ)) (matrixFinrank s) a hU
      (by rw [submZModEqMatrix_2 Z X z] at mvPolyEval_44; exact mvPolyEval_44) (matrixFinrank_2 s)
    rw [← submZModEqMatrix_2, matrixFinrankEq_3] at e
    simpa using e
  have hframe : OrthonormalCond (matrixAux_90 false t (matrixFinrank (y - (z.val : WittField p)))) :=
    coeffBasisFun (by simp [matrixAux_90, matrixFinrank])
  have e1 : ξ (submZMod_20 Z X 0) (matrixFinrank y) a =
      ξ (submZMod_20 Z X z) (matrixFinrank (y - (z.val : WittField p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (submZMod_20 Z X 0) (matrixFinrank ((z.val : WittField p) + WittVector.teichmuller p
      ((t⁻¹ : (PFC p)ˣ) : PFC p) *
      (y - (z.val : WittField p)))) a = ξ (submZMod_20 Z X z)
          (matrixAux_90 false t (matrixFinrank (y - (z.val : WittField p)))) a := by
    rw [← pull, ← hF.unit (submZMod_20 Z X z) _ a
        (fun _ => WittVector.teichmuller p ((t⁻¹ : (PFC p)ˣ) : PFC p)) mvPolyEval_44 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [matrixAux_90, matrixFinrank, ← mul_assoc, ← map_mul]
    · simp [matrixAux_90, matrixFinrank]
  have h := (hL z).2 _ a t (matrixFinrank_2 (y - (z.val : WittField p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)
namespace PrimeNeZeroCond_64
/-- 沿滤子验证AtTopCond_2。 -/
theorem hcFilterUpwardsGt {p : ℕ} {L : Type} [CRL L] {e f : ℕ → sg17 L} {x : ℕ → L2F L}
    {y z : L2F L}
    (h : AtTopCond_2 p (fun D => e D • x D) y) (h' : AtTopCond_2 p (fun D => f D • y) z) :
    AtTopCond_2 p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明teichmuller恒等式。 -/
theorem wittVec42 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PFC p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PFC p) * WittVector.teichmuller p (-1 : PFC p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : WittField p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : PFC p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (PFC p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)
/-- 用外延性验证adjoinRoot恒等式。 -/
theorem adjoinRootEq_3 (D : ℕ) : adjoinRoot D (-1 : (PFC p)ˣ) = -1 :=
  Units.ext (by simp [adjoinRoot])
variable {W : ResGG p} {n : ℕ}
/-- 用外延性验证sgSub恒等式。 -/
theorem torEqTor (L : ZMod (p ^ n) → MatMod W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (PFC p)ˣ) :
    sgSub (torUnits L D w (subfieldAux_7 D (u : PFC p))) =
      sgSub ((L 0).tor p D (adjoinRoot D u⁻¹)) * sgSub ((L (w * 2⁻¹)).tor p D (adjoinRoot D (-1))) *
        sgSub ((L 0).tor p D (adjoinRoot D (-1))) * sgSub ((L 0).tor p D (adjoinRoot D u)) := by
  have h : subfieldAux_7 D (u : PFC p) ≠ 0 := (adjoinRoot D u).ne_zero
  have hu : Units.mk0 (subfieldAux_7 D (u : PFC p)) h = adjoinRoot D u := Units.ext rfl
  have hi : adjoinRoot D u⁻¹ = (adjoinRoot D u)⁻¹ := map_inv (Units.map _) u
  unfold torUnits
  simp only [h, ↓reduceDIte]
  rw [hu, torZMod, hi, adjoinRootEq_3]
  simp only [map_mul, map_inv, mul_assoc]
end PrimeNeZeroCond_64
open PrimeNeZeroCond_64 in
/-- 分情形证明PrimeNeZeroCond_64。 -/
theorem hruleOfForall : PrimeNeZeroCond_64 := by
  intro p _ _ W n ζ ξ V L hp hrule hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : subfieldAux_7 D (0 : PFC p) = 0 := map_zero _
    beta_reduce
    simp only [root, torEqOne, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul,
        (add_zero)]
    exact SuccH.reflA _ le_rfl
  · set u := Units.mk0 t ht
    have step := hcFilterUpwardsGt (hcFilterUpwardsGt
        (hcFilterUpwardsGt (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : PFC p) from rfl, torEqTor, mul_smul, mul_smul, mul_smul]
    · have hframe : OrthonormalCond (matrixFinrank (y + WittVector.teichmuller p t * (w.val : WittField p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [matrixFinrank] at h1
      refine hrule.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [matrixFinrank]
      · simp only [matrixFinrank, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero,
            zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one,
              wittVec42 hp]
        rw [show (u : PFC p) = t from rfl]
        have hTT : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : WittField p) ^ n ∣ (w.val : WittField p) - 2 * ((w * 2⁻¹).val : WittField p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (WittField p))
              ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * hTT
end Arithmetic.AllDegreesForm.FibreTransport
end
end
end

/- P.M81718 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
namespace PrimeNeZeroCond_60
variable {p : ℕ} [Fact p.Prime]
/-- 用归纳法证明幂恒等式。 -/
theorem frobeniusEquivEqS (j : ℕ) (s : PFC p) :
    (frobeniusEquiv (PFC p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def,
        frobeniusEquiv_symm_apply_frobenius]
/-- 用归纳法证明系数恒等式。 -/
theorem wittEqCoeff13 (k j : ℕ) (x : WittField p) :
    ((WittVector.frobenius : WittField p →+* WittField p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   ← pow_succ]
/-- 由整数约束推出系数恒等式。 -/
theorem frobeniusEquivEqCoeff {m D j : ℕ} (hj : j ≤ m) {x z : WittField p}
    (hx : (WittVector.frobenius : WittField p →+* WittField p)^[D + m] x = z) :
    subfieldAux_7 D ((frobeniusEquiv (PFC p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [subfieldAux_7, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    wittEqCoeff13, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, frobeniusEquivEqS]
/-- 改写后证明幂恒等式。 -/
theorem zModEqPow_10 {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : WittField p) =
    (p : WittField p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt
      (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]
/-- 化简后证明OrthonormalCond。 -/
theorem matrixFinrank_2 [NeZero p] (y : WittField p) : OrthonormalCond (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [matrixFinrank] at h0
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ξ : SubmZModCarrier W n}
  {V : Bool → MSS → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → MatMod W.M}
/-- 用归纳法证明所需的c存在。 -/
theorem atTopGtProd (hU : ZModMatrixFinrankCond ξ V L) (a : Unit × Fin n → ℝ≥0)
    (l : List (ZMod (p ^ n) × PFC p)) (y : WittField p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (sgSub (l.map fun q => torUnits L D q.1 (subfieldAux_7 D q.2)).prod • ξ V
        (matrixFinrank y) a)
      (ξ V (matrixFinrank (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : WittField p)).sum)) a)
          (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using SuccH.reflA _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q =>
        WittVector.teichmuller p q.2 * (q.1.val : WittField p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D hPowBd73 hPowBd75
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : WittField p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (hPowBd73.smul _).trans hPowBd75
end PrimeNeZeroCond_60
open PrimeNeZeroCond_60 in
/-- 逐点验证PrimeNeZeroCond_60。 -/
theorem subfieldFrobeniusEquiv : PrimeNeZeroCond_60 := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → PFC p := fun j => (frobeniusEquiv (PFC p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := atTopGtProd hU a (List.ofFn fun j : Fin (m + 1) =>
      ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : WittField p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittField p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [zModEqPow_10 j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : WittField p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have sumEqMatrix_2 : ξ V (matrixFinrank (y + z)) a =
      ξ V (matrixFinrank (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittField p) ^ i)) a := by
    refine hT.congr V _ _ a hV (matrixFinrank_2 _) fun _ b => ?_
    cases b
    · simp [matrixFinrank]
    · simpa [matrixFinrank, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [sumEqMatrix_2, ← sum_eq]
  convert hD using 3
  rw [ofFnUnits, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, frobeniusEquivEqCoeff (Nat.lt_succ_iff.1 j.2) hx,
      Nat.add_sub_cancel]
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
variable {p o : ℕ}
/-- 逐点验证LocU。 -/
private theorem submZModGt_6 [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    LocU (fun ω b => submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 b ω) := by
  have h := (matModGt (ι := ι) (1 : stabPow p o) 2).comp
    (ResGeo.uniqueSymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submZMod_20, ResGeo.column, Equiv.arrowCongr, finTwoEquiv]
/-- 逐点验证和式恒等式。 -/
private theorem updateEqSubmZMod (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => isHomE ι (bVec k.toNat : VecPow p o)) false
      (isHomE ι (∑ k : Bool, (if k then z else 1) • bVec k.toNat : VecPow p o)) =
      submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, isHomE, ResGeo.fmEqSym, ResGeo.mulEqMvP]
  cases b <;> simp [submZMod_20, add_comm]
/-- 化简后证明和式恒等式。 -/
private theorem smEqEval (z : ZMod (p ^ (o + 1))) :
    isHomMap (bVec 0 + z • bVec 1 : VecPow p o) (o + 1) =
             eval2 (∑ k : Bool, (if k then z else 1) • bVec k.toNat : VecPow p o) := by
  simp [isHomMap, eval2, add_comm]
/-- 用外延性验证LamSubfieldCond_2。 -/
theorem lamToNat : LamSubfieldCond_2 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨submZModGt_6 ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, degEv⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.finsuppEqAdd z).map hφ := by
    refine MatMod.ext ?_ ?_
    · rw [up]
      change _ = isHomA hφ (X.finsuppEqAdd z).up
      rw [SFModules.algEqRk, isHomA, val _ (.inl (smSingleton _ _)), smEqEval]
      rfl
    · rw [degEv]
      change _ = isHomA hφ (X.finsuppEqAdd z).degEv
      rw [SFModules.stabEq2, isHomA, val _ (.inr (filterNeTop _ _))]
      rfl
  rw [← hNX, ← updateEqSubmZMod ι z]
  exact hN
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
/-- 逐点验证LocU。 -/
private theorem submZModGt_12 {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    LocU (fun ω b => submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 b ω) := by
  have h := ResGeo.LocU.comp (matModGt (ι := ι) (1 : stabPow p o) 2)
    (ResGeo.uniqueSymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submZMod_20, Equiv.arrowCongr, ResGeo.column] <;> rfl
/-- 逐点验证LamSubfieldCond_3。 -/
theorem lamGam : LamSubfieldCond_3 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have hupAux : ((X.finsuppEqAdd 0).map hφ).up = S.G (gam U) (o + 1) (o + 1) (isHomE ι (bVec 0 : VecPow p o)) := by
    show isHomA hφ (X.finsuppEqAdd 0).up = _
    rw [X.algEqRk, zero_smul, add_zero]
    refine (hX _ (.inl (smSingleton _ _))).trans ?_
    rw [S.lamEqVec (smSingleton _ _), S.wittEqAdd ok.pf smSF7 le_rfl]
  rw [hupAux]
  have hE : LocU fun ω (_ : Unit) => isHomE ι (bVec 0 : VecPow p o) ω :=
    ResGeo.LocU.comp (lowDepends smSF7) (ResGeo.uniqueSymmApply (Equiv.funUnique Unit _).symm)
  have hvar : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) =>
      if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 β ω) =
      fun _ => isHomE ι (bVec 0 : VecPow p o) := by
    funext α ω
    simp [submZMod_20]
  have hframe : OrthonormalCond (1 : Matrix Unit Unit (WittField p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have hpullCore := hξ.2.pull (A := Unit) (σ := Unit)
    (submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1)
        (submZModGt_12 ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun hvar α) ω]; exact hE) hframe
  have mulLeAdd : (1 : Matrix Unit Unit (WittField p)) *
      (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → WittField p) = matrixFinrank 0 := by
    ext _ b
    cases b <;> simp [matrixFinrank]
  have hbase : ξ (fun _ : Unit => isHomE ι (bVec 0 : VecPow p o)) (1 : Matrix Unit Unit (WittField p))
      (Pi.single ((), Fin.last o) 1) =
      S.G (gam U) (o + 1) (o + 1) (isHomE ι (bVec 0 : VecPow p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.finsupp3 ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → MSS → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (WittField p)) (Pi.single ((), Fin.last o) 1)) hvar.symm).trans
        (hpullCore.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (WittField p) =>
    ξ (submZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0) w
        (Pi.single ((), Fin.last o) 1)) mulLeAdd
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
section Blocks
open APF.ResGeo
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {Dg : DigMod W} [W.IsDense] (S : PrSys Dg) {U : Set ℝ}
  {lam : ℝ≥0}
  (ok : SrLam p (gam U) lam)
include ok
/-- 改写后证明S.wittLow恒等式。 -/
private theorem gam5 {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResGeo.MixRen) {a : VecPow p m}
    (ha : SgRk a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.wittLow (gam U) lam ι (isHomMap a i) =
        S.G (gam U) (m + 1) i (moveVar g (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]
/-- 由on推出cPair为零。 -/
private theorem matEqZero51 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : sr5 p m}
    {N' : sr5 p m'}
    (hN : ModulesH N) (hN' : ModulesH N') : cPair (S.wittLow (gam U) lam ι N) (S.wittLow (gam U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.lamIm ok hN
  let ⟨_, _, hcovA⟩ := S.lamIm ok hN'
  ResGeo.matEqZero6 (disjointA h _ _ _ _) (S.lamIm ok hN).1 on hcovA
variable [NeZero p]
/-- 改写后证明和式恒等式。 -/
private theorem gam16 {m n : ℕ} (hm : m < n) {L : MSS → ZMod (p ^ n)}
    (hL : LocU fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (gam U) (m + 1) (i + 1) (ResGeo.lowDigits p (m + 1) ∘ L) =
      S.gramEqDet (gam U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.finsupp3 ok.pf hL, ← S.addFilterEq (Nat.succ_le_succ hi) hm]
/-- 逐点定义gam_10。 -/
private def gam_10 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
    {E : σ × Bool → MSS → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : LocU fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : ResGeo.MixRen)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, moveVar g (ResGeo.coordVar (p ^ (j β + 1)) (ι β (Bool.toNat b))) =
        ResGeo.lowDigits p (j β + 1) ∘ E (β, b))
    (Ω : σ → FMS.{0} (PFC p)) (X : ∀ β, SFModules (j β) (Ω β) (wtInner p (gam U) (gam U)))
    (φ : ∀ β, (Ω β).toSMS.Hom W.M.toSMS) (hφ : ∀ β, FMS.SubAppH (φ β))
    (e : ∀ β N, ModulesH N → FMS.mapF (φ β) (hφ β Unit) ((X β).ζ N) = S.wittLow (gam U) lam (ι β) N) :
    SmModules (S.gramEqDet (gam U) n) (wtInner p (gam U) (gam U)) j E :=
  have val : ∀ β N, ModulesH N → FMS.mapF ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.rank_act g)) Unit)
      ((X β).ζ N) =
      g • S.wittLow (gam U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), logAbs := fun β => (hφ β).comp (W.rank_act g)
    suppE := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', mat11]
      exact matEqZero51 S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    zMod_27 := fun β y i hi => by
      rw [val β _ (.inl (smSingleton _ _)), gam5 S ok _ g (smSF16 _) (Nat.succ_le_succ hi),
        ← gam16 S ok (hj β) (addGt26 hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [isHomE, fmEqSym, mulEqMvP, finsuppEqCoord, Function.comp_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul,
        ResGeo.polyId2L (hj β), ResGeo.polyIdL (hj β), Z, X]
    pairA := fun β i hi => by
      rw [val β _ (.inl (smSingleton _ _)), gam5 S ok _ g smSF19 (Nat.succ_le_succ hi),
        ← gam16 S ok (hj β) (amHomGt hE β) hi, isHomE, finsuppEqCoord, ← hg β true, Bool.toNat_true] }
end Blocks
section Action
variable {p : ℕ} [Fact p.Prime]
/-- 化简后证明OrthonormalCond。 -/
private theorem matrixFinrank_2 (z : WittField p) : OrthonormalCond (matrixFinrank z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixFinrank] at this
/-- 化简后证明OrthonormalCond。 -/
private theorem linearIndependentUniqueIff {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittField p) :
    OrthonormalCond (matrixAux_177 β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [matrixAux_177] at this
/-- 按条件分段定义comapEqVal。 -/
private def comapEqVal {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0
/-- 分情形证明秩恒等式。 -/
private theorem matrixFinrankCast {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittField p) :
    matrixFinrank z * (comapEqVal β).map (Int.cast : ℤ → WittField p) = matrixAux_177 β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, matrixFinrank, matrixAux_177, comapEqVal, h]
/-- 化简后证明和式恒等式。 -/
private theorem zMod52 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ)
    (Z : σ × Bool → MSS → ZMod q)
    (b : Bool) (ω : MSS) : ∑ α, ((comapEqVal β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [comapEqVal]
end Action
/-- 逐点验证LamGamCond_5。 -/
theorem lamFull : LamGamCond_5 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ackGt_2 ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := pairwiseGtDisjoint hj hE
  choose Ω X φ hφ e using fun β => S.gam4 hU hI ok (j β) (ι β)
  refine ⟨gam_10 S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨finIdx, hAevalIffEval⟩ := full (j β)
  obtain ⟨c, hc⟩ := ackGt_2 (j β) finIdx (ι β) (Ω β) (X β) (φ β) (hφ β) hAevalIffEval (e β) z
  have hZImpl : LocU fun ω α => ResGeo.lowDigits p (j β + 1) (E α ω) := polyIdGt hE fun _ => hj β
  have pair27 : LocU fun ω b => ResGeo.lowDigits p (j β + 1) (E (β, b) ω) :=
    hZImpl.comp (ResGeo.cardEqSubtype (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have hnAux : ∀ b ω, submZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β))) (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0 b
      (g.1.symm ω) =
      ResGeo.lowDigits p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [submZMod_20, isHomE, ResGeo.finsuppEqCoord] using this
  have hV0 : LocU fun ω b => submZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β)))
      (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0 b ω := by
    convert pair27.locA g⁻¹ using 1
    funext ω b
    simp [← hnAux, Equiv.Perm.inv_def]
  have rhs : ξ E (matrixAux_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • finIdx (submZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β))) (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0) (matrixFinrank z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (matrixAux_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = finIdx (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω)) (matrixAux_177 β z)
            (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ finIdx hξ hAevalIffEval E (matrixAux_177 β z) hE (linearIndependentUniqueIff β z) trivial).symm
      _ = finIdx (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω))
          (matrixFinrank z * (comapEqVal β).map (Int.cast : ℤ → WittField p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [matrixFinrankCast]
      _ = finIdx (fun b ω => ∑ α, ((comapEqVal β b α : ℤ) : ZMod (p ^ (j β + 1))) * ResGeo.lowDigits p (j β + 1)
          (E α ω))
          (matrixFinrank z) (Pi.single ((), Fin.last (j β)) 1) :=
          (hAevalIffEval.2.pull _ _ _ _ hZImpl
              (by convert pair27 using 1; funext ω b; exact zMod52 β
                    (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω)) b ω) (matrixFinrank_2 z)).symm
      _ = finIdx (fun b => moveVar g (submZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β)))
          (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0 b))
          (matrixFinrank z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (zMod52 β (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω)) b ω).trans
              (hnAux b ω).symm
      _ = _ := (hAevalIffEval.2.zMod_5 _ _ _ g hV0 (matrixFinrank_2 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have opTgt := (isHomIff (W.rank_act g)).2 (hD x hx)
  rw [isHomEqSgSub (W.rank_act g), unitsE _ _ (W.rank_act g)] at opTgt
  beta_reduce
  rw [rhs]
  exact opTgt
end Arithmetic.AllDegreesForm.FibreTransport
end
end
end

/- P.M91103 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm
/-- 由limStandard推出LamCond_8。 -/
theorem lamCond_4 : LamCond_8 :=
  limStandard lamCoeff lamHunif lamHu lamHunif_2 lamElimBind
      limLevels
    lamCond_3 comapBoundTor lamSubmSubfield
end Arithmetic.AllDegreesForm.FibreTransport
end

/- P.M09841 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil.SubmZModCond_23
variable {p : ℕ} [Fact p.Prime]
/-- 化简后证明c.hom的上界。 -/
theorem actBound {M M' : FMS.{0} (PFC p)} {Λ : BinFm.Frobenius (PFC p)} (φ : M.toSMS.Hom M'.toSMS)
    (hφ : FMS.SubAppH φ)
    (c : BinFm.monEnd Λ M) : (c.hom φ (hφ Unit)).mat16 ≤ c.mat16 :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [BinFm.monEnd.hom, L2F.stepE2]
    exact BinFm.monEnd2.genSubmonoidEndLe _ _ _
/-- 用归纳法证明幂恒等式。 -/
theorem wittVectorEq_94 (k : ℕ) (u : PFC p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) =
        WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul,
          ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
          WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]
/-- 改写后证明幂恒等式。 -/
theorem wittVectorEq_92 (k : ℕ) (t : PFC p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (subfieldAux_7 k t)) =
        WittVector.teichmuller p t := by
  rw [wittVectorEq_94, subfieldAux_7, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]
/-- 化简后证明两项恒等式。 -/
theorem yEq_6 (lim : PrimeSubfieldCond_2) {M : FMS.{0} (PFC p)} {x y : M.F}
    (h : AtTopCond_2 p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall
      fun _ => by simpa using SuccH.reflA x le_rfl⟩ h
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil.SubmZModCond_23
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open SubmZModCond_23 OmegaMulInvOfUnit OmegaSpanSingletonSmulEq AndCongrRightIffToNatFalse
open Classical in
/-- 分情形证明SubmZModCond_23。 -/
theorem limRule_4 : SubmZModCond_23 := by
  intro lim fixedFieldMemIcc p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ hZImpl
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (submZMod_81 Z α γ)
      (submZModGt_10 hZImpl hαγ)
  set X := b.X ()
  have hX : SubmSubfieldSubfieldCond_2 X := fixedFieldMemIcc p _ _ _ X hp
  have cardLeMinpoly : ((X.finsuppEqAdd 0).map (b.logAbs ())).up = isHomA (b.logAbs ()) (X.ζ (eval2 (bVec 0))) := by
    simp [MatMod.map, SFModules.algEqRk, PPM.isHomMap]
  have fibre : ∀ t : PFC p, isHomA (b.logAbs ()) (ValNegSingleton.wfDvdComap X 0 1 (t : OnePoint (PFC p))) =
      ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithAllDegreesForm_8 α γ j) := by
    intro t
    rw [submZModEq_13 fr hZImpl hαγ, ← isHomogeneousEq_5 b fr hZImpl]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : isHomA (b.logAbs ()) (X.ζ (eval2 (bVec 0))) =
          ξ (submZMod_81 Z α γ) (matrixAux_177 () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine yEq_6 lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed
                           (map_zero _) _)
        rwa [one35, map_one, one_smul, cardLeMinpoly] at this
      rw [subfieldEqAevalEq, isHomA, FMS.coneE, ← isHomA, ← isHomA, h0]
    · obtain ⟨c₁, hc₁⟩ := wittVectorGt_4 X hp hX (Units.mk0 t ht)
      refine (yEq_6 lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (wittVectorEq_92 (D + j) t)).symm.box (SuccH.reflA (isHomA (b.logAbs ())
        ((b.X ()).ζ (eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • bVec 1)))) le_rfl)
      have e₁ := (isHomIff (b.logAbs ())).2 h₁
      rw [isHomA, FMS.coneE, ← isHomA, ← isHomA, isHomogeneousEq_4, ← cardLeMinpoly] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have submEqZero_3 : matrixAux_163 α γ (WittVector.teichmuller p (0 : PFC p)) (1 : Matrix A A (WittField p)) = 1 := by
    ext x l
    simp [matrixAux_163, matrixAux_83, WittVector.teichmuller_zero]
  have coeffEqEval : isHomA (b.logAbs ()) (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) =
      ξ Z 1 (arithAllDegreesForm_8 α γ j) := by
    rw [fibre, submEqZero_3]
  have existsToHomUnitsRange : radius (OmegaSpanSingletonSmulEq.evalEqMap X) = radius (ξ Z 1 (arithAllDegreesForm_8 α γ j)) := by
    rw [← coeffEqEval, isHomA, distEqEq, ← OmegaSpanSingletonSmulEq.star7, BinFm.monEnd.matMatEq]
  have hMatrixEq_32 : ∀ x y : (b.Ω ()).F, cPair x y = cPair (isHomA (b.logAbs ()) x) (isHomA (b.logAbs ()) y) := fun x y =>
    (FMS.mat43 _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := matrixEq_266 (j := j) fr hZImpl hαγ
  have hsum : cPair (X.nlA 0).up (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) +
      cPair (X.nlA 0).degEv (ValNegSingleton.wfDvdComap X 0 1 ∞) ≤ κ := by
    have topA : cPair (ValNegSingleton.wfDvdComap X 0 1 ∞) (X.nlA 0).up + cPair (ValNegSingleton.wfDvdComap X 0 1 ∞)
        (X.nlA 0).degEv ≤ 0 := by
      have := matBd (ValNegSingleton.wfDvdComap X 0 1 ∞) (X.nlA 0).up (X.nlA 0).degEv
      rwa [(X.nlA 0).topA, matEqZero] at this
    rw [matE (X.nlA 0).degEv, hMatrixEq_32, SFModules.aevalId2L, isHomogeneousEqSingle b fr hZImpl, coeffEqEval, g₁]
    rw [matE, hMatrixEq_32 (X.nlA 0).up, SFModules.aevalId2L, isHomogeneousEqSingle b fr hZImpl, aevalEqEq_35, isHomogeneousEq_6 b fr hZImpl,
        g₂] at topA
    rw [aevalEqEq_35]
    linarith
  have hgen : ∃ a c : PFC p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ radius (OmegaSpanSingletonSmulEq.evalEqMap X) ^ 2 - cPair (ValNegSingleton.wfDvdComap X 0 1 (a : PFC p))
          (ValNegSingleton.wfDvdComap X 0 1 (c : PFC p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PFC p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (PFC p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [hMatrixEq_32, fibre, fibre, matrixEqMul_33 fr hZImpl hαγ (Ne.symm hc.2.2), existsToHomUnitsRange, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := OmegaSpanSingletonSmulEq.subfieldBound X (aevalEqEq_35 X) hsum hgen
  have hCastSuccEq := actBound (b.φ ()) (b.logAbs ()) (OmegaSpanSingletonSmulEq.evalEqMap X)
  refine ⟨(OmegaSpanSingletonSmulEq.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit), ne_top_of_le_ne_top fin hCastSuccEq, ?_, ∅,
      Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [subEq_57 hαγ]
    exact (ENNReal.toReal_mono fin hCastSuccEq).trans dg
  · have hf : ((OmegaSpanSingletonSmulEq.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit)).rHBd (t : OnePoint (PFC p)) =
        ξ Z (matrixAux_163 α γ t' 1) (arithAllDegreesForm_8 α γ j) := by
      rw [BinFm.monEnd.app5, OmegaSpanSingletonSmulEq.star7, ← isHomA, fibre,
          wittVectorEq_47 fr hZImpl hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : radius (OmegaSpanSingletonSmulEq.evalEqMap X) ^ 2 ≤
        ((OmegaSpanSingletonSmulEq.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit)).intSubr t
            (((OmegaSpanSingletonSmulEq.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit)).rHBd t) := by
      rw [BinFm.monEnd.app5, BinFm.monEnd.monotoneZeroLeOneEq]
      exact con t
    rw [hf, existsToHomUnitsRange] at key
    exact key
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace ArithAllDegreesFormCond_67
variable {n : ℕ} {σ B : Type}
/-- 分情形证明subMemL恒等式。 -/
theorem subMembershipEq_13 (a : Fin n → ℝ≥0) (i : Fin n) : subMemL a i = a i + subMemL a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hvAux : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [subMemL, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
/-- 由整数约束推出subMemL为零。 -/
theorem subMemEqZero2 (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : subMemL a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
/-- 逐点定义subMembershipTop。 -/
def subMembershipTop (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  subMemL (fun j => a (top β, j)) l - subMemL (fun j => a (bot β, j)) l
/-- 以求和定义addEqMin。 -/
def addEqMin [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, subMembershipTop top bot a x.1 x.2 • arithAllDegreesForm_8 (top x.1) (bot x.1) x.2
variable [DecidableEq σ] [Fintype B]
/-- 改写后证明addEqMin恒等式。 -/
theorem topEq_44 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : addEqMin top bot a (top β, i) = subMembershipTop top bot a β i := by
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [arithAllDegreesForm_8]
  · rintro ⟨β', j⟩ _ hNeA
    simp only [arithAllDegreesForm_8]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact hNeA (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h
/-- 分情形证明addEqMin恒等式。 -/
theorem topEq_53 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : addEqMin top bot a (bot β, i) = subMembershipTop top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have htermA : ∀ x : B × Fin n, subMembershipTop top bot a x.1 x.2 * arithAllDegreesForm_8 (top x.1) (bot x.1) x.2
      (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then subMembershipTop top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [arithAllDegreesForm_8]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [htermA]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ hNeA
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact hNeA (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, subMembershipTop, subMemEqZero2 _ (by omega), subMemEqZero2 _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega
/-- 改写后证明addEqMin为零。 -/
theorem topEqZero_6 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : addEqMin top bot a (r, i) = 0 := by
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [arithAllDegreesForm_8]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]
/-- 由线性关系推出差的上界。 -/
theorem completionEqLeSize {x y : Fin n → ℝ≥0} (hI : SubMem x y) (i : Fin n) :
    subMemL x i - subMemL y i ≤ x i ∧ x i - (subMemL x i - subMemL y i) = subMemL y i - subMemL x ((i : ℕ) + 1) ∧
    subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) ≤ y i ∧
    y i - (subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1)) = subMemL y i - subMemL x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h1Core, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := subMembershipEq_13 x i
  have hy := subMembershipEq_13 y i
  have r1 : ((subMemL x i - subMemL y i : ℝ≥0) : ℝ) = subMemL x i - subMemL y i := NNReal.coe_sub h1
  have r2 : ((subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) : ℝ≥0) : ℝ) =
      subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) :=
    NNReal.coe_sub h1Core
  have addBound : ((subMemL y i - subMemL x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = subMemL y i - subMemL x ((i : ℕ) + 1) :=
      NNReal.coe_sub h3
  have hx' : (subMemL x i : ℝ) = x i + subMemL x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (subMemL y i : ℝ) = y i + subMemL y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h3Aux : (subMemL x ((i : ℕ) + 1) : ℝ) ≤ subMemL y i := NNReal.coe_le_coe.mpr h3
  have hSubMembershipEqNNReal : (subMemL y ((i : ℕ) + 1) : ℝ) ≤ subMemL x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h1Core
  have l1 : subMemL x i - subMemL y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have expLeNorm : subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, expLeNorm, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, addBound]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub expLeNorm, r2, addBound]; linarith
/-- 分情形证明addEqMin的上界。 -/
theorem topLeA (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, SubMem (fun i => a (top β, i)) fun i => a (bot β, i)) : addEqMin top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [topEq_44 top bot hinj]
      exact (completionEqLeSize (hI β) i).1
    · rw [topEq_53 top bot hinj]
      exact (completionEqLeSize (hI β) i).2.2.1
  · push Not at h
    rw [topEqZero_6 top bot a r h]
    simp
/-- 改写后证明差恒等式。 -/
theorem topEq_45 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, SubMem (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - addEqMin top bot a) (top β, i) = (a - addEqMin top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, topEq_44 top bot hinj, topEq_53 top bot hinj]
  exact (completionEqLeSize (hI β) i).2.1.trans (completionEqLeSize (hI β) i).2.2.2.symm
end ArithAllDegreesFormCond_67
open ArithAllDegreesFormCond_67
/-- 用归纳法证明该结论。 -/
theorem topBot_15 : ArithAllDegreesFormCond_67 := by
  intro botAux_4 hFW shiftAux_6 iSupConstZero_3 hOW aevalSubalgebraCoe_3 dvdTrans_2 hCoeffAux_12 hNlt p _ _ W n ζ ξ κ hn hp2 hEx htraceAux hTr hSubMemIdeal hAMembership
  refine botAux_4 p W n ξ κ ζ hSubMemIdeal (hFW p W n ξ κ ζ hSubMemIdeal ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have honeA : ∀ x : B × Fin n, ∃ c, SubmZModMatrixBotData ξ κ Z w top bot N s a
      (subMembershipTop top bot a x.1 x.2 • arithAllDegreesForm_8 (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have hNeA : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := dvdTrans_2 hNlt p W n ζ ξ κ hn hp2 hEx htraceAux hTr hSubMemIdeal
      (aevalSubalgebraCoe_3 hNlt hCoeffAux_12 p W n ζ ξ κ hn hp2 hEx htraceAux hTr hSubMemIdeal hAMembership) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : ResGeo.PFC p))
          (Finset.univ.image fun v => ((N v : WittField p).coeff 0 : ResGeo.PFC p)))
      hNeA hU hF
    exact ⟨_, hOW p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using honeA
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, SubmZModMatrixBotData ξ κ Z w top bot N s a
      (∑ x ∈ S, subMembershipTop top bot a x.1 x.2 • arithAllDegreesForm_8 (top x.1) (bot x.1) x.2 +
          (a - addEqMin top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, iSupConstZero_3 p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a _ hU hF hinj
          (topEq_45 top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, shiftAux_6 p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← addEqMin, add_tsub_cancel_of_le (topLeA top bot hinj a hI)] at hd
  exact ⟨d, hd⟩
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_62
variable {p : ℕ} [Fact p.Prime] [NeZero p]
omit [NeZero p] in
/-- 逐点验证OrthonormalCond。 -/
theorem matrixAux_297 {A : Type} (t : WittField p) {w : Matrix Bool A (WittField p)} (hw : OrthonormalCond w) :
    OrthonormalCond (matrixAux_190 t w) := by
  unfold OrthonormalCond at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (matrixAux_190 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [matrixAux_190, matrixAux_83, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have bindEqAdd := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := bindEqAdd false
  have h1 := bindEqAdd true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1
/-- 改写后证明subMemL恒等式。 -/
theorem subMembershipEq_24 {n : ℕ} (j : Fin n) (l : ℕ) :
    subMemL (fun i => arithAllDegreesForm_4 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold subMemL arithAllDegreesForm_4
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp
/-- 用外延性验证subMemL恒等式。 -/
theorem subMembershipEqAdd_3 {n : ℕ} (j : Fin n) (l : ℕ) :
    subMemL (fun i => arithAllDegreesForm_4 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold subMemL arithAllDegreesForm_4
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have hNeA : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [hNeA]
/-- 由整数约束推出SubMem。 -/
theorem falseEqTrueGt {n : ℕ} (j : Fin n) :
    SubMem (fun i => arithAllDegreesForm_4 j (false, i)) fun i => arithAllDegreesForm_4 j (true, i) := by
  intro l
  rw [subMembershipEq_24, subMembershipEq_24, subMembershipEqAdd_3]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
/-- 用外延性验证差恒等式。 -/
theorem subEq_169 {n : ℕ} (j : Fin n) (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun i => arithAllDegreesForm_4 j (false, i)) - Ultralimits.eNNRealLeMetric n κ
        (fun i => arithAllDegreesForm_4 j (true, i)) = κ := by
  have hX : Ultralimits.eNNRealLeMetric n κ (fun i => arithAllDegreesForm_4 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold Ultralimits.eNNRealLeMetric arithAllDegreesForm_4
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : Ultralimits.eNNRealLeMetric n κ (fun i => arithAllDegreesForm_4 j (true, i)) = (j : ℕ) * κ := by
    unfold Ultralimits.eNNRealLeMetric arithAllDegreesForm_4
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have hNeA : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [hNeA]
  rw [hX, hY]; ring
/-- 改写后证明radius恒等式。 -/
theorem gramHwEq {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
    {ξ : SubmZModCarrier W n} {κ : ℝ}
    (hR : BaseSubmZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n))
    {w w' : Matrix Bool A (WittField p)} (j : Fin n) (hZImpl : LocU (fun ω α => Z α ω)) (hw : OrthonormalCond w)
    (hw' : OrthonormalCond w') :
    radius (ξ Z w (arithAllDegreesForm_4 j)) = radius (ξ Z w' (arithAllDegreesForm_4 j)) := by
  have h := hR.gram Z w (arithAllDegreesForm_4 j) (arithAllDegreesForm_4 j) hZImpl hw
  have h' := hR.gram Z w' (arithAllDegreesForm_4 j) (arithAllDegreesForm_4 j) hZImpl hw'
  rw [ZeroSpace.matEqPow] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ZeroSpace.valNN _) (ZeroSpace.valNN _) two_ne_zero).1 h
/-- 整理多项式得距离恒等式。 -/
theorem distEqMul_4 {X : Type*} [MetricSpace X] [RMA X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * radius x := by
  have h := RMA.dist_smul_smul_eq_abs_sub c 1 x
  rw [one_smul] at h
  rw [h, RMA.radius, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring
end PrimeNeZeroCond_62
open PrimeNeZeroCond_62 in
/-- 整理多项式得PrimeNeZeroCond_62。 -/
theorem injInjective_3 : PrimeNeZeroCond_62 := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s hZImpl hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (arithAllDegreesForm_4 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (matrixAux_190 (N v : WittField p) w) (arithAllDegreesForm_4 j)) s hZImpl hw inj
    (fun _ => falseEqTrueGt j) hN hs
  have dualAux_3 : ∀ t : WittField p, radius (ξ Z (matrixAux_190 t w) (arithAllDegreesForm_4 j)) =
      radius (ξ Z w (arithAllDegreesForm_4 j)) :=
    fun t => gramHwEq hR Z j hZImpl (matrixAux_297 t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, subEq_169]
  change _ = ∑ v, radius (ξ Z w (arithAllDegreesForm_4 j)) * (radius (ξ Z w (arithAllDegreesForm_4 j)) -
    dist (c v • ξ Z (matrixAux_190 (N v : WittField p) w) (arithAllDegreesForm_4 j))
        (ξ Z (matrixAux_190 (N v : WittField p) w) (arithAllDegreesForm_4 j))) - κ
  simp only [distEqMul_4 (hc _), dualAux_3, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
end

/- P.M18427 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm
/-- 由lamFull_3推出LamGamCond_2。 -/
theorem lamFull_2 : LamGamCond_2 :=
  lamFull_3 pullSubmZMod hruleOfForall subfieldFrobeniusEquiv lamToNat
      lamGam
    lamFull
end Arithmetic.AllDegreesForm.FibreTransport
namespace Arithmetic.AllDegreesForm
/-- 由hunitDist推出PrimeNeZeroCond_50。 -/
theorem hunitDistKeyMatrix : PrimeNeZeroCond_50 :=
  FibreTransport.SaturatedFil.hunitDist FibreTransport.SaturatedFil.isUnitNeg FibreTransport.SaturatedFil.keyMatrix
      FibreTransport.SaturatedFil.distDistTriangle
    FibreTransport.SaturatedFil.injInjective_3 FibreTransport.SaturatedFil.injectiveZMod_4
end Arithmetic.AllDegreesForm
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC ResGG Core)
namespace PrimeNeZeroCond_63
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} (c : Core W) {n : ℕ}
/-- 由c.logAbs推出FMS.SubAppH。 -/
theorem torAux_7 : FMS.SubAppH c.φ := c.logAbs
/-- 改写后证明c.evalEqZero2恒等式。 -/
theorem torEq_8 (N : MatMod c.W'.M) (D : ℕ) (t : (PFC p)ˣ) (x : c.W'.M.F) :
    c.evalEqZero2 (sgSub (N.tor p D t) • x) = sgSub ((N.map (torAux_7 c)).tor p D t) • c.evalEqZero2 x := by
  rw [← N.unitsEqTor (torAux_7 c)]
  exact isHomEqSgSub (torAux_7 c) _ x
/-- 由isHomIff推出SuccH的等价刻画。 -/
theorem iffTor {x y : c.W'.M.F} {δ : ℝ} : SuccH (c.evalEqZero2 x) (c.evalEqZero2 y) δ ↔ SuccH x y δ :=
  isHomIff (torAux_7 c)
/-- 由ResGeo.cone4推出N.map。 -/
theorem coneAux_29 (N : MatMod c.W'.M) {x : c.W'.M.F} (h : N.DifferentiableIcc x) :
    (N.map (torAux_7 c)).DifferentiableIcc (c.evalEqZero2 x) :=
  (ResGeo.cone4 c.φ ((torAux_7 c) Unit)).2 h
/-- 改写后证明MatrixSubfieldCond。 -/
theorem coneMonoGt {ζ : BotCases c.W' n} {ξ : SubmZModCarrier c.W' n} {A : Type} [Fintype A]
    [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)} {l : A} {N : MatMod c.W'.M} (h : MatrixSubfieldCond ζ ξ Z l N) :
    MatrixSubfieldCond (backA c ζ) (fun Z w a => c.evalEqZero2 (ξ Z w a)) Z l (N.map (torAux_7 c)) := by
  refine ⟨fun a => coneAux_29 c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← torEq_8]
  exact (iffTor c).2 hD
variable [NeZero p]
/-- 由congrArg推出BaseSubmZModRuleData。 -/
theorem basePullGt {ζ : BotCases c.W' n} {ξ : SubmZModCarrier c.W' n} (h : BaseSubmZModRuleData ζ ξ) :
    BaseSubmZModRuleData (backA c ζ) fun Z w a => c.evalEqZero2 (ξ Z w a) where
  base E a hE := congrArg c.evalEqZero2 (h.base E a hE)
  pull Z L w a hZImpl hL hw := congrArg c.evalEqZero2 (h.pull Z L w a hZImpl hL hw)
  zMod_5 Z w a g hZImpl hw := (c.smLocEq g _).symm.trans (congrArg c.evalEqZero2 (h.zMod_5 Z w a g hZImpl hw))
  congr Z w w' a hZImpl hw hd := congrArg c.evalEqZero2 (h.congr Z w w' a hZImpl hw hd)
  smLeSum Z l hZImpl := by
    obtain ⟨_, hN⟩ := h.smLeSum Z l hZImpl
    exact ⟨_, coneMonoGt c hN⟩
  indepFunGt := by
    intro _ B _ _ _ _ Z Z' hZImpl hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.indepFunGt (B := B) Z Z' hZImpl hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, coneMonoGt c k, coneMonoGt c k'⟩
  mvPDvdEval E a α γ i χ ne hE hl := congrArg c.evalEqZero2 (h.mvPDvdEval E a α γ i χ ne hE hl)
omit [NeZero p] in
/-- 用外延性验证FMS.mapF恒等式。 -/
theorem cone21 {Ω : FMS.{0} (PFC p)} {φ : Ω.toSMS.Hom c.W'.M.toSMS} (h : FMS.SubAppH φ)
    (x : Ω.F) :
    FMS.mapF (c.φ.comp φ) (h.comp (torAux_7 c) Unit) x = c.evalEqZero2 (FMS.mapF φ (h Unit) x) :=
        L2F.ext rfl
/-- 由b.Ω构造suppHN。 -/
def suppHN {ζ : BotCases c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → MSS → ZMod (p ^ n)}
    (b : SmModules ζ κ j E) : SmModules (backA c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  logAbs β := (b.logAbs β).comp (torAux_7 c)
  suppE β β' N N' ne hN hN' := by
    rw [cone21 c (b.logAbs β), cone21 c (b.logAbs β'), (c.isoEqEq2 _ _).1,
        b.suppE β β' N N' ne hN hN']
  zMod_27 β y i hi := by rw [cone21 c (b.logAbs β), b.zMod_27 β y i hi]; rfl
  pairA β i hi := by rw [cone21 c (b.logAbs β), b.pairA β i hi]; rfl
/-- 改写后证明SubmZModCond_8。 -/
theorem monoKeyGt {ζ : BotCases c.W' n} {ξ : SubmZModCarrier c.W' n} {κ : ℝ}
    (h : SubmZModCond_8 ζ ξ κ) :
    SubmZModCond_8 (backA c ζ) (fun Z w a => c.evalEqZero2 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨suppHN c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (isHomIff (torAux_7 c)).2 (hD x hx)
  rw [isHomEqSgSub (torAux_7 c), unitsE _ _ (torAux_7 c)] at key
  exact key
end PrimeNeZeroCond_63
/-- 由basePullGt推出PrimeNeZeroCond_63。 -/
theorem torAux_2 : PrimeNeZeroCond_63 := fun _ _ _ _ c _ _ _ _ =>
  ⟨PrimeNeZeroCond_63.basePullGt c, PrimeNeZeroCond_63.monoKeyGt c⟩
end Arithmetic.AllDegreesForm
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM RMA ResGeo
/-- 逐点定义towerA。 -/
private def towerA {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {D : DigMod W}
    {n : ℕ} {η l : ℝ}
    (T : SubRead D n η l) (h : ResGeo.WinOK p η l) : TowerConstsAux W n l η where
  G := T.G
  q := T.q
  f := T.f
  valEqZero21 E _ := T.valEqZero21 E
  eqvReflMat := T.eqvReflMat
  hLe_15 j hj := T.diffHj j j le_rfl hj
  hLe_22 j hj E hE := by simpa using T.mul30 j hj (-1) E hE
  zMod_24 j hj E E' _ _ := T.zMod_24 j hj E E'
  diffHj := T.lamGt2
  hPowEqMul j hj E hE := ⟨(T.matEqMul2 j hj E hE).2, SrcSrc.hELeRfl T (by linarith [h.seven_le]) hj hE⟩
  zModGt2 j hj α hα := by
    simpa only [SrcSrc.toNNRealId4 _ _ hα.1] using (T.zModGt2 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  zModGt_5 j hj α hα := by
    simpa only [SrcSrc.toNNRealId4 _ _ hα.1] using (T.zModGt2 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  toNNRealEqPow _ hj _ hα _ hE := SrcSrc.toNNRealEqPow T hj h hα hE
  hLt2 := T.hLt2
  diagonalLePow := T.diagonalLePow
  hLamBd := T.hLamBd
  eqvInd := T.eqvInd
  valuationLeOne_2 := T.eqvEqv
  hPowEqLog := T.hPowEqLog
  lam12 j hj E₁ E₂ hE := (T.spanGtIndicator j hj 1 le_rfl E₁ E₂ hE).2.2.2
  hSubDvd j hj _ _ _ _ hE hs := SrcSrc.OnePt.stepModEq (y := PPF.mul (hiEndNNReal η l) (T.G j))
      (T.hLt3 j hj) hE hs
  toNNRealSubm4 _ hj _ hr _ _ hE := SrcSrc.toNNRealSubm4 T hj hE h.seven_le hr
  hLamGt j hj ρ hρ E hE := ⟨(T.toNNRealLePow j hj ρ hρ).1.isCentered E hE,
      (T.toNNRealLePow j hj ρ hρ).2 E hE⟩
  lam13 j hj ϱ hLamBd3 E E' hE := by
    have line : ResGeo.isHomMap E E' p = fun ω => E ω + p * E' ω := funext fun ω => by
      rw [ResGeo.isHomMap, Int.cast_natCast]
    exact line ▸ T.submoduleZMod_38 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hLamBd3) E E' hE
  toNNRealDist _ hj _ _ s _ _ _ hk hc hα hα₁ hE := SrcSrc.toNNRealDist T hj hE hk hc h hα hα₁ s
  distLeMul6 _ hj _ _ s _ _ hk hc hE := SrcSrc.distLeMul6 T hj hE hk hc s
section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
/-- 取sm132为⋃ l ∈ Λ, window η l。 -/
private def sm132 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, window η l
/-- 由isOpen_biUnion推出IsOpen。 -/
private theorem isOpenSubm : IsOpen (sm132 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo
omit [Fact p.Prime] [NeZero p] in
/-- 由hI推出sm132的包含关系。 -/
private theorem submInclusion (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) : sm132 η Λ ⊆ windowRange p :=
  Set.iUnion₂_subset hI
omit [Fact p.Prime] [NeZero p] in
/-- 由多项式不等式推出zetaA为正。 -/
private theorem valuePos_55 (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty) : 0 < zetaA η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNeA
  obtain ⟨-, eta_pos, eta_lt, two_le_l, -⟩ := h.par l hl
  have valPos9 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < hiEnd η l := by rw [lo, hiEnd]; nlinarith
  nlinarith
omit [NeZero p] in
/-- 由filterGam推出SrLam。 -/
private theorem gamSubm (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) : SrLam p (gam (sm132 η Λ)) lam where
  pf := filterGam isOpenSubm.measurableSet (submInclusion hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hSubmEq_14, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hSubmEq_14))
  pos := (mesPr4 h hl).1 ▸ valuePos_55 h hNeA
omit [NeZero p] in
/-- 由mesPr4推出wtInner恒等式。 -/
private theorem gamEq_33 (h : IsDnsHj.ParSpan p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) :
    wtInner p (gam (sm132 η Λ)) (gam (sm132 η Λ)) = zetaA η Λ ∧ wtMass p (gam (sm132 η Λ)) = zeta2 η Λ :=
  ⟨(mesPr4 h hl).1, (mesPr4 h hl).2.1⟩
open Classical in
/-- 改写后证明距离的上界。 -/
private theorem distLeLam_9 [W.IsDense] {D : DigMod W} (S : PrSys D) (h : IsDnsHj.ParSpan p η Λ)
    (L : ∀ l : Λ, GoodTower D η l) (𝒥 : ExpSr W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, LocU E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
          ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0} (ok : SrLam p (gam (sm132 η Λ)) lam)
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : LocU (fun ω α => E α ω)) :
    dist (S.gramEqDet (gam (sm132 η Λ)) n E a) (Ultralimits.limNe 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * winMass η)) := by
  obtain ⟨-, -, opTgt⟩ := mesPr4 h hl
  have link : ∀ (l : Λ) (j : Fin n) E, LocU E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (winInd η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (PrP3.poly4 j.2 hE)).symm
  have steps : WinWt p (∑ l ∈ Λ, (lo η l).toNNReal • winInd η l) :=
      WinWt.mprA fun l hl => (filterBase (hI l hl)).smul _
  rw [S.toNNRealId5 hI 𝒥 link hE a]
  exact (S.distLeSum ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left opTgt (by positivity))
end Windows
open Classical in
/-- 由整数约束推出该结论。 -/
theorem coreExpBound : ArithAllDegreesFormCond_71 := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := core6 (exAlgClosZMod p) W
  obtain ⟨D⟩ := nonempModel (W := c.W')
  obtain ⟨S⟩ := nonemple D hp
  have h : ∀ l ∈ Λ, ResGeo.WinOK p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, GoodTower D η l := fun l => (strictEqUniv (h l l.2)).some
  choose T hT using fun l : Λ => exZeta (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := combEqAdd h hd T hp ⟨h0, h4⟩
  obtain ⟨zeta4, hK', e'⟩ := c.zEqComb 𝒥 hK
  have hw : IsDnsHj.ParSpan p η Λ := ⟨h, hd⟩
  refine ⟨zeta4, ⟨hK', fun hNeA hI lam hlam => ?_⟩, fun l =>
      ⟨⟨c.W', c.φ, c.logAbs Unit, c.g, c.F, towerA (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.evalEqZero2 (e l j E hE))⟩⟩
  have ok := gamSubm hw hNeA hI hlam
  obtain ⟨ξ, hξ⟩ := sc p W c D S (sm132 η Λ) lam m isOpenSubm (submInclusion hI) ok
  obtain ⟨zilberHeights, srMem3⟩ := gamEq_33 hw hlam
  have zeta := S.lam3 (n := m + 1) ok.pf ok.le
  rw [zilberHeights, srMem3] at zeta
  rw [zilberHeights] at hξ
  refine ⟨backA c (S.gramEqDet (gam (sm132 η Λ)) (m + 1)), ξ, smulGram c zeta, hξ, fun E a hE => ?_⟩
  have limNe : Ultralimits.limNe zeta4 E a = c.evalEqZero2 (Ultralimits.limNe 𝒥 E a) := e' _ _
  rw [limNe]
  exact (congrArg (· ^ 2) (c.isoA.dist_eq _ _)).trans_le
    (distLeLam_9 S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok hlam E a hE)
end Arithmetic.AllDegreesForm
end
end
end

/- P.M14689 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_69
section Weights
variable {n : ℕ} {σ : Type} [DecidableEq σ]
/-- 按条件分段定义extIffAux_3。 -/
def extIffAux_3 (q : σ × Fin n) : σ × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0
/-- 以求和定义extIffAux_2。 -/
def extIffAux_2 [Fintype σ] (κ : ℝ) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * cardEqT σ n κ x y * b y
/-- 以求和定义minAux_9。 -/
def minAux_9 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, (r (ρ, i) : ℝ) * (((min (i : ℕ) k : ℕ) : ℝ) + 1)
/-- 化简后证明和式恒等式。 -/
theorem addEq_223 [Fintype σ] (κ : ℝ) (a b b' : σ × Fin n → ℝ≥0) :
    extIffAux_2 κ a (b + b') = extIffAux_2 κ a b + extIffAux_2 κ a b' := by
  simp only [extIffAux_2, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
/-- 整理多项式得和式恒等式。 -/
theorem addEq_605 [Fintype σ] (κ : ℝ) (θ : ℝ≥0) (b r e : σ × Fin n → ℝ≥0) :
    extIffAux_2 κ (θ • b + r) e = θ * extIffAux_2 κ b e + extIffAux_2 κ r e := by
  simp only [extIffAux_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
      (add_mul),
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
/-- 整理多项式得extIffAux_2恒等式。 -/
theorem applyIteNNRealEq [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) (q : σ × Fin n) :
    extIffAux_2 κ r (extIffAux_3 q) = κ * minAux_9 r q.1 q.2 := by
  simp only [extIffAux_2, extIffAux_3, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [minAux_9, Ultralimits.cardEqT, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro ρ _ hρ
    exact Finset.sum_eq_zero fun i _ => by simp [Ultralimits.cardEqT, hρ]
  · simp
omit [DecidableEq σ] in
/-- 化简后证明minAux_9恒等式。 -/
theorem minEqSubMembership (r : σ × Fin n → ℝ≥0) (ρ : σ) :
    minAux_9 r ρ 0 = (subMemL (fun i => r (ρ, i)) 0 : ℝ) := by
  simp [minAux_9, subMemL]
omit [DecidableEq σ] in
/-- 分情形证明和式恒等式。 -/
theorem minEq_6 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) :
    minAux_9 r ρ (k + 1) = minAux_9 r ρ k + (subMemL (fun i => r (ρ, i)) (k + 1) : ℝ) := by
  simp only [minAux_9, subMemL, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_zero,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k + 1 ≤ (i : ℕ)
  · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega : k ≤ (i : ℕ))]
    push_cast
    ring
  · rw [ite_eq_right h, min_eq_left (by omega : (i : ℕ) ≤ k + 1),
        min_eq_left (by omega : (i : ℕ) ≤ k)]
    ring
/-- 逐点验证Fin恒等式。 -/
theorem extIffEq_2 (α γ : σ) (h : 0 < n) :
    arithAllDegreesForm_8 α γ (⟨0, h⟩ : Fin n) = extIffAux_3 (α, ⟨0, h⟩) := by
  funext ⟨l, i⟩
  simp [arithAllDegreesForm_8, extIffAux_3, Fin.ext_iff]
/-- 分情形证明和式恒等式。 -/
theorem addEq_402 {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (h : k + 1 < n) :
    arithAllDegreesForm_8 α γ (⟨k + 1, h⟩ : Fin n) =
        extIffAux_3 (α, ⟨k + 1, h⟩) + extIffAux_3 (γ, ⟨k, by omega⟩) := by
  funext ⟨l, i⟩
  by_cases hl : l = α
  · subst hl
    simp [arithAllDegreesForm_8, extIffAux_3, Fin.ext_iff, hαγ]
  · by_cases hl' : l = γ
    · subst hl'
      simp [arithAllDegreesForm_8, extIffAux_3, Fin.ext_iff, hl]
    · simp [arithAllDegreesForm_8, extIffAux_3, hl, hl']
/-- 整理多项式得extIffAux_2恒等式。 -/
theorem nNRealToRealEq [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) {α γ : σ} (hαγ : α ≠ γ)
    (j : Fin n)
    (hj : subMemL (fun i => r (α, i)) j = subMemL (fun i => r (γ, i)) j) :
    extIffAux_2 κ r (arithAllDegreesForm_8 α γ j) = extIffAux_2 κ r (arithAllDegreesForm_8 γ α j) := by
  obtain ⟨k, hk⟩ := j
  cases k with
  | zero =>
    rw [extIffEq_2, extIffEq_2, applyIteNNRealEq, applyIteNNRealEq]
    simp only [minEqSubMembership]
    exact congrArg _ (congrArg NNReal.toReal hj)
  | succ k =>
    rw [addEq_402 hαγ, addEq_402 hαγ.symm, addEq_223, addEq_223,
      applyIteNNRealEq, applyIteNNRealEq, applyIteNNRealEq, applyIteNNRealEq]
    simp only [minEq_6]
    have h := congrArg NNReal.toReal hj
    simp only at h
    rw [h]
    ring
/-- 改写后证明subMemL恒等式。 -/
theorem subMembershipEq_34 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    subMemL (fun i => arithAllDegreesForm_8 α γ j (α, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
  unfold subMemL
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [arithAllDegreesForm_8, hαγ, hi]) (by simp)]
  simp [arithAllDegreesForm_8]
/-- 由整数约束推出subMemL恒等式。 -/
theorem subMembershipEqAdd_4 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    subMemL (fun i => arithAllDegreesForm_8 α γ j (γ, i)) m = if m + 1 ≤ (j : ℕ) then 1 else 0 := by
  obtain ⟨k, hk⟩ := j
  unfold subMemL
  cases k with
  | zero => simp [arithAllDegreesForm_8, hαγ.symm]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun i _ hi => by
      simp only [Ne, Fin.ext_iff] at hi
      simp [arithAllDegreesForm_8, hαγ.symm]
      omega) (by simp)]
    simp [arithAllDegreesForm_8, hαγ.symm]
/-- 化简后证明乘积恒等式。 -/
theorem subMembershipEq_22 (θ : ℝ≥0) (f g : Fin n → ℝ≥0) (m : ℕ) :
    subMemL (fun i => θ * f i + g i) m = θ * subMemL f m + subMemL g m := by
  simp only [subMemL, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
/-- 分情形证明subMemL恒等式。 -/
theorem subMembershipEq_13 (f : Fin n → ℝ≥0) (i : Fin n) : subMemL f i = f i + subMemL f ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then f j else 0) =
      (if i = j then f j else 0) + if (i : ℕ) + 1 ≤ j then f j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hvAux : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [subMemL, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
/-- 分情形证明所需的θ存在。 -/
theorem subMembershipEq_21 {n : ℕ} {σ : Type} [DecidableEq σ] {X Y : σ} (hXY : X ≠ Y) {a : σ × Fin n → ℝ≥0}
    (hI : SubMem (fun i => a (X, i)) fun i => a (Y, i)) (j : Fin n) :
    ∃ (θ : ℝ≥0) (r : σ × Fin n → ℝ≥0), θ ≤ 1 ∧ a = θ • arithAllDegreesForm_8 X Y j + r ∧
      (∀ m, subMemL (fun i => r (Y, i)) m ≤ subMemL (fun i => r (X, i)) m) ∧
      subMemL (fun i => r (X, i)) j = subMemL (fun i => r (Y, i)) j := by
  set e := arithAllDegreesForm_8 X Y j with he
  set θ : ℝ≥0 := subMemL (fun i => a (X, i)) j - subMemL (fun i => a (Y, i)) j with hθ
  have hToNNRealEqNNReal : (θ : ℝ) = subMemL (fun i => a (X, i)) j - subMemL (fun i => a (Y, i)) j :=
    NNReal.coe_sub (hI j).1
  have hle : ∀ x, θ * e x ≤ a x := by
    rintro ⟨l, i⟩
    simp only [he, arithAllDegreesForm_8]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      have h3 := subMembershipEq_13 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6Aux := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6Aux ⊢
      linarith
    · obtain ⟨rfl, hi⟩ := h2
      have h3 := subMembershipEq_13 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [hi] at h3 h4
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6Aux := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6Aux ⊢
      linarith
    · simp
  set r : σ × Fin n → ℝ≥0 := fun x => a x - θ * e x with hr
  have hsplit : a = θ • e + r := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    exact (add_tsub_cancel_of_le (hle x)).symm
  have hlev : ∀ ρ m, (subMemL (fun i => a (ρ, i)) m : ℝ) =
      θ * subMemL (fun i => e (ρ, i)) m + subMemL (fun i => r (ρ, i)) m := by
    intro ρ m
    have h := subMembershipEq_22 θ (fun i => e (ρ, i)) (fun i => r (ρ, i)) m
    have h' : (fun i => a (ρ, i)) = fun i => θ * e (ρ, i) + r (ρ, i) :=
        funext fun i => congrFun hsplit (ρ, i)
    rw [h', h]
    push_cast
    ring
  refine ⟨θ, r, tsub_le_iff_left.2 (hI j).2.1, hsplit, fun m => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    have h1 := hlev X m
    have h2 := hlev Y m
    rw [he, subMembershipEq_34 hXY] at h1
    rw [he, subMembershipEqAdd_4 hXY] at h2
    have h3 := NNReal.coe_le_coe.2 (hI m).1
    have h4 := NNReal.coe_le_coe.2 (hI j).1
    by_cases hm : m + 1 ≤ (j : ℕ)
    · rw [ite_eq_left hm] at h2
      rw [ite_eq_left (by omega : m ≤ (j : ℕ))] at h1
      push_cast at h1 h2
      linarith
    · rw [ite_eq_right hm] at h2
      by_cases hmjAux : m ≤ (j : ℕ)
      · have sideAux_8 : m = j := by omega
        rw [ite_eq_left hmjAux] at h1
        subst sideAux_8
        push_cast at h1 h2
        linarith
      · rw [ite_eq_right hmjAux] at h1
        push_cast at h1 h2
        linarith
  · rw [← NNReal.coe_inj]
    have h1 := hlev X j
    have h2 := hlev Y j
    rw [he, subMembershipEq_34 hXY, ite_eq_left le_rfl] at h1
    rw [he, subMembershipEqAdd_4 hXY, ite_eq_right (by omega)] at h2
    push_cast at h1 h2
    linarith
end Weights
section Frames
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {ξ : SubmZModCarrier W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
  {Z : A → MSS → ZMod (p ^ n)}
omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] in
/-- 逐点验证OrthonormalCond。 -/
theorem matrixGtMul {M : Matrix σ A (WittField p)} (hM : OrthonormalCond M) (v : σ → WittField p)
    (hvAux : ∀ α, IsUnit (v α)) :
    OrthonormalCond (Matrix.of fun α l => v α * M α l) := by
  have hc : ∀ α, IsUnit ((v α).coeff 0) := fun α => by
    obtain ⟨y, hy⟩ := (hvAux α).exists_right_inv
    exact IsUnit.of_mul_eq_one (y.coeff 0)
        (by rw [← WittVector.mul_coeff_zero, hy, WittVector.one_coeff_zero])
  have h := hM.units_smul fun α => (hc α).unit
  unfold OrthonormalCond
  convert h using 1
  funext α l
  simp [WittVector.mul_coeff_zero]
omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] in
/-- 分情形证明和式恒等式。 -/
theorem updateRowEqMatrix {M : Matrix σ A (WittField p)} {X Y : σ} (hXY : X ≠ Y) (d : WittField p) :
    M.updateRow Y (d • M Y + M X) =
      (Matrix.of fun α l => Function.update (fun _ => (1 : WittField p)) Y d α * M α l).updateRow Y
        ((Matrix.of fun α l => Function.update (fun _ => (1 : WittField p)) Y d α * M α l) Y +
          ((p : WittField p) ^ 0 * 1) • (Matrix.of fun α l =>
              Function.update (fun _ => (1 : WittField p)) Y d α * M α l) X) := by
  ext α l
  by_cases h : α = Y
  · subst h
    simp [Matrix.updateRow_apply, hXY]
  · simp [Matrix.updateRow_apply, h]
omit [NeZero p] [Fintype σ] in
/-- 分情形证明IsUnit。 -/
theorem isUnitGt {Y : σ} {d : WittField p} (hd : IsUnit d) :
    ∀ α, IsUnit (Function.update (fun _ => (1 : WittField p)) Y d α) := by
  intro α
  by_cases h : α = Y
  · subst h
    simpa using hd
  · simp [h]
omit [NeZero p] [Fintype A] [DecidableEq A] in
/-- 改写后证明OrthonormalCond。 -/
theorem updateRowAux {M : Matrix σ A (WittField p)} (hM : OrthonormalCond M) {X Y : σ} (hXY : X ≠ Y)
    {d : WittField p}
    (hd : IsUnit d) : OrthonormalCond (M.updateRow Y (d • M Y + M X)) := by
  rw [updateRowEqMatrix hXY d]
  exact BigOperatorsLam.TypCond_2.updateRowAux (matrixGtMul hM _ (isUnitGt hd)) (Ne.symm hXY) _
/-- 改写后证明和式恒等式。 -/
theorem updateRowEq (hr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {M : Matrix σ A (WittField p)}
    (hM : OrthonormalCond M) {X Y : σ} (hXY : X ≠ Y) {d : WittField p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, subMemL (fun i => b (Y, i)) m ≤ subMemL (fun i => b (X, i)) m) :
    ξ Z (M.updateRow Y (d • M Y + M X)) b = ξ Z M b := by
  rw [updateRowEqMatrix hXY d, hr.mvPDvdEval Z _ b Y X 0 1 (Ne.symm hXY) hZImpl
      (matrixGtMul hM _ (isUnitGt hd))
    (fun m => by simpa using hb m)]
  exact hr.unit Z M b _ hZImpl hM (isUnitGt hd)
/-- 分情形证明matrixAux_163恒等式。 -/
theorem updateRowEq_3 (hr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {M : Matrix σ A (WittField p)}
    (hM : OrthonormalCond M) {X Y : σ} (hXY : X ≠ Y) {d : WittField p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, subMemL (fun i => b (Y, i)) m ≤ subMemL (fun i => b (X, i)) m) :
    ξ Z (matrixAux_163 X Y d M) b = ξ Z (M.updateRow Y (d • M Y + M X)) fun q =>
        b (Equiv.swap X Y q.1, q.2) := by
  have hH : OrthonormalCond (matrixAux_163 X Y d M) :=
      BigOperatorsLam.SubmTopCond.matrixTop (PrimeNeZeroCond_51.injectiveGt_8 hXY) d hM
  rw [← updateRowEq hr hZImpl hH hXY hd.neg hb,
    hr.sub Z _ (Equiv.swap X Y).toEmbedding _ hZImpl (updateRowAux hM hXY hd) fun q hq =>
        absurd ⟨Equiv.swap X Y q.1, by simp⟩ hq]
  congr 1
  · ext α l
    by_cases h1 : α = Y
    · subst h1
      simp [Matrix.updateRow_apply, matrixAux_163, matrixAux_83, hXY]
    · by_cases h2 : α = X
      · subst h2
        simp [Matrix.updateRow_apply, matrixAux_163, matrixAux_83, hXY]
        rw [add_comm]
      · simp [Matrix.updateRow_apply, matrixAux_163, matrixAux_83, h1, Equiv.swap_apply_of_ne_of_ne h2 h1,
            Ne.symm h2]
  · funext q
    simp
/-- 分情形证明cPair恒等式。 -/
theorem matrixEq_851 (hr : BaseSubmZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω))
    {M : Matrix σ A (WittField p)}
    (hM : OrthonormalCond M) {X Y : σ} (hXY : X ≠ Y) {d : WittField p} (hd : IsUnit d) {r : σ × Fin n → ℝ≥0}
    (hr₁ : ∀ m, subMemL (fun i => r (Y, i)) m ≤ subMemL (fun i => r (X, i)) m) (j : Fin n)
    (hr₂ : subMemL (fun i => r (X, i)) j = subMemL (fun i => r (Y, i)) j) :
    cPair (ξ Z M r) (ξ Z (matrixAux_163 X Y d M) (arithAllDegreesForm_8 X Y j)) =
             extIffAux_2 κ r (arithAllDegreesForm_8 X Y j) := by
  have he : ∀ m, subMemL (fun i => arithAllDegreesForm_8 X Y j (Y, i)) m ≤
      subMemL (fun i => arithAllDegreesForm_8 X Y j (X, i)) m := by
    intro m
    rw [subMembershipEq_34 hXY, subMembershipEqAdd_4 hXY]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hswap : (fun q : σ × Fin n => arithAllDegreesForm_8 X Y j (Equiv.swap X Y q.1, q.2)) =
      arithAllDegreesForm_8 Y X j := by
    funext ⟨l, i⟩
    by_cases h1 : l = X
    · subst h1
      simp [arithAllDegreesForm_8, hXY, Ne.symm hXY]
    · by_cases h2 : l = Y
      · subst h2
        simp [arithAllDegreesForm_8, hXY, Ne.symm hXY]
      · simp [arithAllDegreesForm_8, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  rw [updateRowEq_3 hr hZImpl hM hXY hd he, hswap, ← updateRowEq hr hZImpl hM hXY hd hr₁,
    hr.gram Z _ r _ hZImpl (updateRowAux hM hXY hd)]
  exact (nNRealToRealEq κ r hXY j hr₂).symm
end Frames
end PrimeNeZeroCond_69
open Classical in
/-- 用归纳法证明PrimeNeZeroCond_69。 -/
theorem topBot_10 : PrimeNeZeroCond_69 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β j θ c hZImpl hw hinj hI hP
  obtain ⟨B₀, uniformPoints_4, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ :=
      fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hXY : top β ≠ bot β := hsep β β
  have hframe : ∀ t, OrthonormalCond (matrixAux_83 top bot t w) :=
      fun t => BigOperatorsLam.SubmTopCond.matrixTop hinj t hw
  have hTopEq_14 : ∀ (t : WittField p) {M : Matrix σ A (WittField p)}, OrthonormalCond M →
      OrthonormalCond (matrixAux_163 (top β) (bot β) t M) :=
    fun t _ hM => BigOperatorsLam.SubmTopCond.matrixTop (PrimeNeZeroCond_51.injectiveGt_8 hXY) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := arithAllDegreesForm_8 (top β) (bot β) j with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => by
    simp only [he, arithAllDegreesForm_8]
    rw [ite_eq_right (fun h => hx (Or.inl h.1)), ite_eq_right (fun h => hx (Or.inr h.1))]
  have onePoint_33 : ∀ t, ξ Z (matrixAux_83 top bot t w) e = ξ Z (matrixAux_163 (top β) (bot β) t w) e :=
      fun t =>
    PrimeNeZeroCond_51.rangeEmbeddingEq hr hZImpl S (hframe t) (hTopEq_14 t hw)
        (PrimeNeZeroCond_51.matrixEqTop_2 hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_self _ _)
  have hsmulA : ∀ t, ξ Z (matrixAux_83 top bot t w) (θ • e) = θ • ξ Z (matrixAux_83 top bot t w) e :=
      fun t =>
    hr.smul Z _ θ e hZImpl (hframe t)
  refine ⟨hP.fin.smul θ, ?_, ?_, ?_⟩
  · rw [BinFm.monEnd.matMatIdEq, hsmulA]
    exact congrArg (θ • ·) ((hB _ hsB s rfl).1.trans (onePoint_33 s).symm)
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra htBCore
    apply ht
    rw [BinFm.monEnd.matMatIdEq, hsmulA]
    exact congrArg (θ • ·) ((hB t htBCore _ (WittVector.teichmuller_coeff_zero p t)).1.trans
        (onePoint_33 _).symm)
  have torsionPoints : (θ • c).rHEqSupp ≤ θ * (eNNRealLeMetric n κ (fun i => e (top β, i)) - eNNRealLeMetric n κ fun i =>
      e (bot β, i)) := by
    have h : (θ • c).rHEqSupp = θ * c.rHEqSupp := by
      simp [BinFm.monEnd.rHEqSupp, BinFm.monEnd.mat64, ENNReal.toReal_mul]
    rw [h]
    exact mul_le_mul_of_nonneg_left hP.dg θ.coe_nonneg
  have hpmAux : topBot_3 κ top bot (θ • e) =
      θ * (eNNRealLeMetric n κ (fun i => e (top β, i)) - eNNRealLeMetric n κ fun i => e (bot β, i)) := by
    unfold topBot_3
    rw [Finset.sum_eq_single β]
    · simp only [Ultralimits.eNNRealLeMetric, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · intro β' _ hNeA
      have h1 : ∀ i, e (top β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hNeA (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ i, e (bot β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact hNeA (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [Ultralimits.eNNRealLeMetric, h1, h2]
    · simp
  have hvAux : ∀ v, cPair (ξ Z (matrixAux_83 top bot (N v : WittField p) w) a)
      (ξ Z (matrixAux_83 top bot (N v : WittField p) w) e) ≤
      c.intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittField p) w) a) := by
    intro v
    set u : WittField p := (N v : WittField p) with hu
    set M := matrixAux_83 top bot u w with hM
    obtain ⟨realAux_3, r, hθ₁, hsplit, hr₁, hr₂⟩ := PrimeNeZeroCond_69.subMembershipEq_21 hXY (hI β) j
    have hptAux : oneCl (N v : ZMod p) = ((u.coeff 0 : ResGeo.PFC p) : OnePoint (ResGeo.PFC p)) := by
      simp only [oneCl, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hSLeUniv := hB _ huB u rfl
    have sqrtLog_7 : radius (ξ Z M e) ^ 2 = PrimeNeZeroCond_69.extIffAux_2 κ e e := by
      rw [← matEqPow]
      exact hr.gram Z M e e hZImpl (hframe u)
    have hLamEqAbsLeOfSqLeSq : radius (ξ Z w e) ^ 2 = PrimeNeZeroCond_69.extIffAux_2 κ e e := by
      rw [← matEqPow]
      exact hr.gram Z w e e hZImpl hw
    have hHframe : radius c = radius (ξ Z M e) := by
      rw [← BinFm.monEnd.matMatEq c ((u.coeff 0 : ResGeo.PFC p) : OnePoint (ResGeo.PFC p)), hSLeUniv.1,
          hM, onePoint_33]
    have hcon : PrimeNeZeroCond_69.extIffAux_2 κ e e ≤ c.intSubr (oneCl (N v : ZMod p)) (ξ Z M e) := by
      rw [← hLamEqAbsLeOfSqLeSq, hptAux, hM, onePoint_33]
      exact hSLeUniv.2
    have hlip := BinFm.monEnd.subLeDist c (oneCl (N v : ZMod p)) (ξ Z M e) (realAux_3 • ξ Z M e)
    have hdist : dist (ξ Z M e) (realAux_3 • ξ Z M e) = (1 - realAux_3) * radius (ξ Z M e) := by
      have h1 : (0 : ℝ) ≤ 1 - realAux_3 := by
        have := NNReal.coe_le_coe.2 hθ₁
        push_cast at this
        linarith
      have h2 : dist (ξ Z M e) (realAux_3 • ξ Z M e) ^ 2 = ((1 - realAux_3) * radius (ξ Z M e)) ^ 2 := by
        rw [intIoi, val3, matE2, matEqPow]
        ring
      exact (pow_left_inj₀ dist_nonneg (mul_nonneg h1 (valNN _)) two_ne_zero).1 h2
    have hcst : cPair (BinFm.monEnd.coeffEqSupp (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) (ξ Z M r)) c =
        PrimeNeZeroCond_69.extIffAux_2 κ r e := by
      refine tendsto_nhds_unique (BinFm.monEnd.tendstoGtMat _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
          ((Set.Finite.insert OnePoint.infty ((insert (u.coeff 0) B₀).finite_toSet.image
        fun t : ResGeo.PFC p => (t : OnePoint (ResGeo.PFC p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra htBCore
        apply hx
        have hMemInsertOfMemEq_2 : t ∉ B₀ := fun h => htBCore (Finset.mem_insert_of_mem h)
        have htu : t ≠ u.coeff 0 := fun h => htBCore (h ▸ Finset.mem_insert_self _ _)
        set t' := WittVector.teichmuller p t
        have hd : IsUnit (t' - u) := by
          refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
          rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
            WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
          exact sub_ne_zero.2 htu
        have h2 := PrimeNeZeroCond_51.rangeEmbeddingEq hr hZImpl S (hTopEq_14 (t' - u) (hframe u))
            (hTopEq_14 t' hw)
          (PrimeNeZeroCond_51.topEq_22 hinj β t' u w) he0
        beta_reduce
        rw [BinFm.monEnd.zId3, (hB t hMemInsertOfMemEq_2 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h2]
        exact (PrimeNeZeroCond_69.matrixEq_851 hr hZImpl (hframe u) hXY hd hr₁ j hr₂).symm
    have hza : ξ Z M a = (APF.RMA.box (realAux_3 • ξ Z M e) (ξ Z M r)) := by
      conv_lhs => rw [hsplit]
      rw [hr.add Z _ _ r hZImpl (hframe u), hr.smul Z _ realAux_3 e hZImpl (hframe u)]
    have prodMulDistribHprod := BinFm.monEnd.addBd8 c (oneCl (N v : ZMod p)) (realAux_3 • ξ Z M e) (ξ Z M r)
    rw [hcst, ← hza] at prodMulDistribHprod
    have hip : cPair (ξ Z M a) (ξ Z M e) = realAux_3 * PrimeNeZeroCond_69.extIffAux_2 κ e e + PrimeNeZeroCond_69.extIffAux_2 κ
        r e := by
      rw [hr.gram Z M a e hZImpl (hframe u)]
      conv_lhs => rw [hsplit]
      exact PrimeNeZeroCond_69.addEq_605 κ realAux_3 e r e
    have hsq : (1 - (realAux_3 : ℝ)) * radius (ξ Z M e) * radius (ξ Z M e) =
        (1 - realAux_3) * PrimeNeZeroCond_69.extIffAux_2 κ e e := by
      rw [mul_assoc, ← sq, sqrtLog_7]
    rw [hdist, hHframe, hsq] at hlip
    rw [hip]
    linarith
  have hv' : ∀ v, cPair (ξ Z (matrixAux_83 top bot (N v : WittField p) w) a)
      (ξ Z (matrixAux_83 top bot (N v : WittField p) w) (θ • e)) ≤
      (θ • c).intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittField p) w) a) := by
    intro v
    rw [hsmulA, matE2, BinFm.monEnd.mul37]
    exact mul_le_mul_of_nonneg_left (hvAux v) θ.coe_nonneg
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv' v
  linarith
end Arithmetic.AllDegreesForm.FibreTransport.SaturatedFil
end
end
