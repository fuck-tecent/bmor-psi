import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations4
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations5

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

/- P.M41287 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SuccH sgSub MatMod)
namespace SubmZModCond_14
variable {p : ℕ} [Fact p.Prime]
open ArithAllDegreesFormCond_4
/-- 分情形证明matrixAux_266为一。 -/
theorem matrixEqOne_51 {σ : Type} [DecidableEq σ] (α γ : σ) :
    matrixAux_266 α γ (0 : WittField p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixAux_266, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [matrixAux_266, Matrix.updateRow_ne hk]
/-- 分情形证明幂恒等式。 -/
theorem matrixEq_472 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
    (h : α ≠ γ) (i : ℕ)
    (t : (ResGeo.PFC p)ˣ) :
    matrixAux_266 α γ ((p : WittField p) ^ i) * Matrix.diagonal
        (Function.update 1 γ (WittVector.teichmuller p (t : ResGeo.PFC p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : ResGeo.PFC p))) *
        matrixAux_266 α γ ((p : WittField p) ^ i * WittVector.teichmuller p (t : ResGeo.PFC p)) := by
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
/-- 分情形证明幂恒等式。 -/
theorem matrixEq_433 {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (matrixAux_266 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittField p) =
        matrixAux_266 α γ ((p : WittField p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixAux_266, Pi.single_apply]
  · simp [matrixAux_266, Matrix.updateRow_ne hk, Matrix.one_apply]
omit [Fact p.Prime] in
/-- 分情形证明和式恒等式。 -/
theorem matrixEqUpdate_3 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → MSS → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((matrixAux_266 α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [matrixAux_266, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [matrixAux_266, Matrix.one_apply, hk]
/-- 分情形证明LocU。 -/
theorem updateGt_4 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {E : σ → MSS → ZMod q}
    (hE : LocU fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    LocU fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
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
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k =>
      E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (ResGeo.uniqueSymmApply f)
end SubmZModCond_14
open SubmZModCond_14 ArithAllDegreesFormCond_4 in
/-- 分情形证明SubmZModCond_14。 -/
theorem limMatrix : SubmZModCond_14 := by
  intro lim primeCond_23 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t hNeA hE hlev
  show ξ E (matrixAux_266 α γ ((p : WittField p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : WittField p, OrthonormalCond (matrixAux_266 α γ c) := fun c =>
    MatrixIsUnitCond.isUnitWittVector _ (by rw [matrixEqOne_27 hNeA]; exact isUnit_one)
  have hU := updateGt_4 hE hNeA ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := matrixEqUpdate_3 (p := p) hNeA i E
  have int : ξ E (matrixAux_266 α γ ((p : WittField p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → MSS → ZMod (p ^ n) => LocU fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (matrixAux_266 α γ ((p : ℤ) ^ i)) 1 a hE hU'
        (MatrixIsUnitCond.isUnitWittVector 1 (by simp))
    have e : 1 * (matrixAux_266 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittField p) =
        matrixAux_266 α γ ((p : WittField p) ^ i) := by
      rw [Matrix.one_mul, matrixEq_433]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans
          (hR.mvPDvdEval E a α γ i 1 hNeA hE hlev)
  by_cases ht : t = 0
  · subst ht
    have e : matrixAux_266 α γ ((p : WittField p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, matrixEqOne_51]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (ResGeo.PFC p)ˣ := Units.mk0 t ht
  have submAux_36 : WittVector.teichmuller p t = WittVector.teichmuller p (u : ResGeo.PFC p) := rfl
  have diag : ∀ E' : σ → MSS → ZMod (p ^ n), LocU (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResGeo.PFC p))))
          a = ζ E' a := by
    intro E' hEImpl
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a
        (Function.update (1 : σ → (ResGeo.PFC p)ˣ) γ u) hEImpl
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (ResGeo.PFC p)ˣ) γ u k : (ResGeo.PFC p)ˣ) :
            ResGeo.PFC p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResGeo.PFC p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := primeCond_23 lim p W n ζ ξ κ hn hp hex hR hT _ a
      (SubfieldMatrixCond.isUnitMatrix γ u) diag E _ hE
    (frame ((p : WittField p) ^ i * WittVector.teichmuller p (u : ResGeo.PFC p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : ResGeo.PFC p))) *
      matrixAux_266 α γ ((p : WittField p) ^ i * WittVector.teichmuller p (u : ResGeo.PFC p)) =
      matrixAux_90 γ u (matrixAux_266 α γ ((p : WittField p) ^ i)) := by
    rw [← matrixEq_472 hNeA i u, SubfieldMatrixCond.matrixEq_202]
  obtain ⟨N, keep, tor⟩ := hR.smLeSum E γ hE
  have h := tor (matrixAux_266 α γ ((p : WittField p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [submAux_36]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| SubmZModCond_6.yEq_6
      lim N (keep a) _ h
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF Arithmetic.AllDegreesForm
namespace ArithAllDegreesFormCond_3
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明WittField。 -/
theorem zDivisibility {x : WittField p} (hx : x.coeff 0 = 0) : (p : WittField p) ∣ x := by
  have hkerAux : x ∈ RingHom.ker (WittVector.constantCoeff : WittField p →+* ResGeo.PFC p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hkerAux
/-- 由hu.map构造subfieldAux_84。 -/
def subfieldAux_84 {u : WittField p} (hu : IsUnit u) : (ResGeo.PFC p)ˣ :=
  (hu.map (WittVector.constantCoeff : WittField p →+* ResGeo.PFC p)).unit
/-- 化简后证明subfieldAux_84恒等式。 -/
theorem subfieldEqCoeff {u : WittField p} (hu : IsUnit u) : (subfieldAux_84 hu : ResGeo.PFC p) =
    u.coeff 0 := by
  simp [subfieldAux_84, WittVector.constantCoeff_apply]
/-- 由teichmuller构造该量。 -/
def wittVectorTeichmuller_4 {u : WittField p} (hu : IsUnit u) : WittField p :=
  WittVector.teichmuller p (((subfieldAux_84 hu)⁻¹ : (ResGeo.PFC p)ˣ) : ResGeo.PFC p) * u
/-- 改写后证明乘积恒等式。 -/
theorem wittVectorEqU {u : WittField p} (hu : IsUnit u) :
    WittVector.teichmuller p (subfieldAux_84 hu : ResGeo.PFC p) * wittVectorTeichmuller_4 hu = u := by
  rw [wittVectorTeichmuller_4, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
/-- 改写后证明系数为一。 -/
theorem coeffEqOne_8 {u : WittField p} (hu : IsUnit u) : (wittVectorTeichmuller_4 hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, wittVectorTeichmuller_4, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← subfieldEqCoeff hu,
        Units.inv_mul]
/-- 改写后证明WittField。 -/
theorem subDivisibility_6 {u : WittField p} (hu : IsUnit u) : (p : WittField p) ∣ wittVectorTeichmuller_4 hu - 1 := by
  apply zDivisibility
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
      coeffEqOne_8, sub_self]
/-- 由subfieldAux_84推出IsUnit。 -/
theorem isUnitAux_36 {u : WittField p} (hu : IsUnit u) : IsUnit (wittVectorTeichmuller_4 hu) :=
  ((subfieldAux_84 hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu
/-- 逐点验证OrthonormalCond。 -/
theorem matrixDiagonal_2 {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → WittField p}
    (hvAux : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (WittField p)} (hw : OrthonormalCond w) :
             OrthonormalCond (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul,
        WittVector.constantCoeff_apply, hvAux, one_mul,
      WittVector.constantCoeff_apply]
  unfold OrthonormalCond
  rw [hrows]
  exact hw
end ArithAllDegreesFormCond_3
open ArithAllDegreesFormCond_3 in
/-- 用外延性验证该结论。 -/
theorem subfieldMatrix : ArithAllDegreesFormCond_3 := by
  intro hNlt lamAux_84 constantCoeffApply hOne p _ _ W n ζ ξ κ hn hp2 hex hdescAux hT A σ _ _ _ Z w a u hZImpl hw hu
  classical
  set t : σ → (ResGeo.PFC p)ˣ := fun α => subfieldAux_84 (hu α)
  set v : σ → WittField p := fun α => wittVectorTeichmuller_4 (hu α)
  have hmat : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : ResGeo.PFC p)) *
          (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc,
        wittVectorEqU]
  have matrixAux_964 : IsUnit (Matrix.diagonal fun α =>
      WittVector.teichmuller p (t α : ResGeo.PFC p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have hIsUnitEqBy_2 : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => isUnitAux_36 (hu α)
  rw [hmat, lamAux_84 hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT _ a matrixAux_964
      (fun E hE => constantCoeffApply hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT E a t hE) Z _ hZImpl
      (matrixDiagonal_2 (fun α => coeffEqOne_8 (hu α)) hw),
    lamAux_84 hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT _ a hIsUnitEqBy_2
      (fun E hE => hOne hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT E a v hE fun α =>
          subDivisibility_6 (hu α)) Z w hZImpl hw]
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
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
/-- 逐点定义matrixAux_460。 -/
def matrixAux_460 {A : Type} (r : A → WittField p) : Matrix Unit A (WittField p) := Matrix.of fun _ => r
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
/-- 要求SubmZModCond_21。 -/
def ArithAllDegreesFormCond_60 : Prop := PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmZModBotData ζ ξ κ → ∀ l, SubmZModCond_20 ξ l →
    SubmZModCond_21 ξ l
/-- 要求距离的上界。 -/
def SubmZModCond_22 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ κ => BaseSubmZModBotData ζ ξ κ →
  ∀ κ₁ l, SmOnePt ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n)),
    LocU (fun ω α => Sum.elim Z V α ω) → LocU (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, MatrixSubfieldCond ζ ξ (Sum.elim Z V) (.inr b) N ∧
        MatrixSubfieldCond ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : ResGeo.PFC p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (matrixAux_184 b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (matrixAux_184 b k c t) (Pi.single ((), j) 1)) ≤
            4 * l * √(ResGeo.H fun ω => Z k ω - Z' k ω)
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF.Ultralimits Arithmetic.AllDegreesForm
/-- 要求SubmZModCond_20。 -/
def ArithAllDegreesFormCond_55 : Prop := PrimeSubfieldCond_2 → PrimeSubfieldCond_4 → PrimeNeZeroCond_41 → SubmZModCond_22 →
  PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmZModBotData ζ ξ κ → ∀ κ₁ l, SmOnePt ζ κ κ₁ l → SubmZModCond_20 ξ l
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open Arithmetic.AllDegreesForm
/-- 由lim推出LamCond_9。 -/
theorem limRule_5 (digits : PrimeSubfieldCond_4) (meanA : PrimeNeZeroCond_41) (leaf : SubmZModCond_22)
    (matrixAux_460 : ArithAllDegreesFormCond_55) (reduce : ArithAllDegreesFormCond_60) : LamCond_9 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (matrixAux_460 lim digits meanA leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace ArithAllDegreesFormCond_60
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {ξ : SubmZModCarrier W n} {κ : ℝ}
/-- 逐点验证距离的上界。 -/
theorem distLeSum_11 (rule : BaseSubmZModBotData ζ ξ κ) {l : ℝ≥0} (one : SubmZModCond_20 ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → MSS → ZMod (p ^ n))
        (w : Matrix σ A (WittField p))
    (hZImpl : LocU fun ω α => Z α ω) (hZ' : LocU fun ω α => Z' α ω) (hw : OrthonormalCond w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(ResGeo.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have valuationCond_11 : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have hNeA : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne hNeA 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) =
        (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : OrthonormalCond (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ hZImpl hw valuationCond_11, rule.sub Z' w i _ hZ' hw valuationCond_11, restrict]
  exact one Z Z' _ x.2 hZImpl hZ' frame
/-- 由rule.smul推出两项恒等式。 -/
theorem matrixEqEqOne_2 (rule : BaseSubmZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)) (hY : LocU fun ω α => Y α ω)
    (hw : OrthonormalCond w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [smul_zero] at h
/-- 用归纳法证明距离的上界。 -/
theorem filterLeDist (rule : BaseSubmZModBotData ζ ξ κ) {l : ℝ≥0} (one : SubmZModCond_20 ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p))
        (a : σ × Fin n → ℝ≥0)
    (hZImpl : LocU fun ω α => Z α ω) (hZ' : LocU fun ω α => Z' α ω) (hw : OrthonormalCond w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(ResGeo.H fun ω => Z α ω - Z' α ω) := by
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
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ hZImpl hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ hZImpl hw,
          rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (RMA.distBd _ _ _ _).trans ?_
      rw [RMA.distE]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
          a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (distLeSum_11 rule one Z Z' w hZImpl hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ
end ArithAllDegreesFormCond_60
/-- 由rule推出该结论。 -/
theorem ruleHZ : ArithAllDegreesFormCond_60 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a hZImpl hZ' hw
  exact ArithAllDegreesFormCond_60.filterLeDist rule one Z Z' w a hZImpl hZ' hw
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
end

/- P.M43590 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace SubmZModCond_5
variable {p : ℕ} [Fact p.Prime]
/-- 逐点验证OrthonormalCond。 -/
theorem isUnitWittVector {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (WittField p)}
    (hM : IsUnit M.det) : OrthonormalCond M := by
  have hdetAux : IsUnit ((WittVector.constantCoeff : WittField p →+* ResGeo.PFC p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hdetAux)
  unfold OrthonormalCond
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]
/-- 改写后证明OrthonormalCond。 -/
theorem matrixDiagonal {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → WittField p}
    (hd : ∀ r, IsUnit (d r)) :
    OrthonormalCond (Matrix.diagonal d) :=
  isUnitWittVector (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)
/-- 改写后证明IsUnit。 -/
theorem isUnitAux_21 {v : WittField p} (hvAux : (p : WittField p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := hvAux
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero
/-- 分情形证明和式的上界。 -/
theorem subMembershipBound_3 {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : subMemL f (m + c) ≤ subMemL f m := by
  unfold subMemL
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]
/-- 分情形证明Matrix.transvection恒等式。 -/
theorem matrixTransvection_2 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (s : WittField p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (WittField p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → WittField p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases hLogBound_51 : l = y
      · subst hLogBound_51; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, hLogBound_51, Ne.symm hl, Ne.symm hLogBound_51]
  · simp [Matrix.transvection, hr, Ne.symm hr]
/-- 按条件分段定义transvectionAux_2。 -/
def transvectionAux_2 {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (WittField p)ˣ) : ρ → WittField p :=
  fun r => if r = x then (v : WittField p) else if r = y then ((v⁻¹ : (WittField p)ˣ) : WittField p) else 1
/-- 分情形证明Matrix.diagonal恒等式。 -/
theorem matrixEq_395 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y)
    (v : (WittField p)ˣ) :
    Matrix.diagonal (transvectionAux_2 x y v) = Matrix.transvection x y (v : WittField p) *
      (Matrix.transvection y x (-((v⁻¹ : (WittField p)ˣ) : WittField p)) *
          (Matrix.transvection x y (v : WittField p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y
            (-1))))) := by
  rw [show Matrix.transvection x y (-1 : WittField p) *
      (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 *
          (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have hvAux : (v : WittField p) * ((v⁻¹ : (WittField p)ˣ) : WittField p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, transvectionAux_2,
          Matrix.diagonal_apply]
    by_cases hLogLeLx : l = x
    · rw [hLogLeLx]; simp [hxy.symm]
    · by_cases hLogBound_51 : l = y
      · rw [hLogBound_51]; simp [hxy, hvAux]
      · simp [Ne.symm hLogLeLx, Ne.symm hLogBound_51]
  · by_cases hryCore : r = y
    · rw [hryCore]
      simp only [Matrix.transvection_mul_apply_same,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, transvectionAux_2,
            Matrix.diagonal_apply]
      by_cases hLogLeLx : l = x
      · rw [hLogLeLx]; simp [hxy.symm]
      · by_cases hLogBound_51 : l = y
        · rw [hLogBound_51]; simp [hxy, hxy.symm]
        · simp [Ne.symm hLogLeLx, Ne.symm hLogBound_51]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hryCore,
        transvectionAux_2, Matrix.diagonal_apply, Matrix.one_apply, hrx, hryCore, ite_false]
section DifferentiableIcc
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} (ζ : BotCases W n) (ξ : SubmZModCarrier W n)
  {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0)
/-- 要求IsUnit等条件同时成立。 -/
def DifferentiableIcc (M : Matrix ρ ρ (WittField p)) : Prop :=
  IsUnit M.det ∧ ∀ E : ρ → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) → ξ E M b = ζ E b
/-- 要求乘积恒等式。 -/
def MatrixSubmCond_15 : Prop :=
  ∀ M : Matrix ρ ρ (WittField p), DifferentiableIcc ζ ξ b M →
      ∀ (Z : ρ → MSS → ZMod (p ^ n)) (w : Matrix ρ ρ (WittField p)),
    LocU (fun ω α => Z α ω) → OrthonormalCond w → ξ Z (M * w) b = ξ Z w b
/-- 要求幂恒等式。 -/
def SubfieldSubMembershipCond : Prop :=
  ∀ (x y : ρ) (c : ℕ) (t : ResGeo.PFC p), x ≠ y →
    (∀ m, subMemL (fun j => b (x, j)) (m + c) ≤ subMemL (fun j => b (y, j)) m) →
    ∀ E : ρ → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) →
      ξ E ((1 : Matrix ρ ρ (WittField p)).updateRow x (Pi.single x (1 : WittField p) +
        ((p : WittField p) ^ c * WittVector.teichmuller p t) •
            (Pi.single y (1 : WittField p) : ρ → WittField p))) b = ζ E b
variable {ζ ξ b}
/-- 化简后证明DifferentiableIcc。 -/
theorem baseAux_10 (h : BaseSubmZModRuleData ζ ξ) : DifferentiableIcc ζ ξ b 1 :=
  ⟨by simp, fun E hE => h.base E b hE⟩
/-- 改写后证明DifferentiableIcc。 -/
theorem DifferentiableIcc.mul (hR : MatrixSubmCond_15 ζ ξ b) {M M' : Matrix ρ ρ (WittField p)} (hM : DifferentiableIcc ζ ξ b M)
    (hM' : DifferentiableIcc ζ ξ b M') : DifferentiableIcc ζ ξ b (M * M') :=
  ⟨by rw [Matrix.det_mul]; exact hM.1.mul hM'.1, fun E hE => by
    rw [hR M hM E M' hE (isUnitWittVector hM'.1)]; exact hM'.2 E hE⟩
/-- 由hdetAux推出DifferentiableIcc。 -/
theorem DifferentiableIcc.transvectionA (h : BaseSubmZModRuleData ζ ξ) {M M' : Matrix ρ ρ (WittField p)} (hM : DifferentiableIcc ζ ξ b M)
    (hdetAux : IsUnit M'.det)
    (hc : ∀ x y, (p : WittField p) ^ n ∣ M x y - M' x y) : DifferentiableIcc ζ ξ b M' :=
  ⟨hdetAux, fun E hE => (h.congr E M M' b hE (isUnitWittVector hM.1) hc).symm.trans (hM.2 E hE)⟩
/-- 改写后证明DifferentiableIcc。 -/
theorem matrixTransvection_3 (hS : SubfieldSubMembershipCond ζ ξ b) {x y : ρ} (hxy : x ≠ y)
    (hb : ∀ j, b (x, j) = b (y, j)) (c : ℕ)
    (t : ResGeo.PFC p) : DifferentiableIcc ζ ξ b (Matrix.transvection x y
        ((p : WittField p) ^ c * WittVector.teichmuller p t)) := by
  refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact isUnit_one, fun E hE => ?_⟩
  rw [matrixTransvection_2 hxy]
  exact hS x y c t hxy (fun m => by simp only [hb]; exact subMembershipBound_3 _ m c) E hE
/-- 用归纳法证明DifferentiableIcc。 -/
theorem matrixTransvection (h : BaseSubmZModRuleData ζ ξ) (hR : MatrixSubmCond_15 ζ ξ b) (hS : SubfieldSubMembershipCond ζ ξ b)
    {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (s : WittField p) :
        DifferentiableIcc ζ ξ b (Matrix.transvection x y s) := by
  suffices key : ∀ d j, n ≤ j + d → ∀ s : WittField p,
      DifferentiableIcc ζ ξ b (Matrix.transvection x y ((p : WittField p) ^ j * s)) by
    simpa using key n 0 (by omega) s
  intro d
  induction d with
  | zero =>
    intro j hj s
    refine (baseAux_10 h).transvectionA h (by rw [Matrix.det_transvection_of_ne _ _ hxy]; exact
                                          isUnit_one) fun r l => ?_
    have hdvd : (p : WittField p) ^ n ∣ (p : WittField p) ^ j * s := (pow_dvd_pow _ (by omega)).mul_right s
    simp only [Matrix.transvection, Matrix.add_apply, sub_add_cancel_left, Matrix.single_apply]
    split_ifs <;> simp [hdvd]
  | succ d ih =>
    intro j hj s
    obtain ⟨s', hs'⟩ := ArithAllDegreesFormCond_3.zDivisibility
        (x := s - WittVector.teichmuller p (s.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    have hsplit : (p : WittField p) ^ j * s =
        (p : WittField p) ^ j * WittVector.teichmuller p (s.coeff 0) + (p : WittField p) ^ (j + 1) * s' := by
      rw [pow_succ, mul_assoc, ← hs']; ring
    rw [hsplit, ← Matrix.transvection_mul_transvection_same _ _ hxy]
    exact (matrixTransvection_3 hS hxy hb j _).mul hR (ih (j + 1) (by omega) s')
/-- 改写后证明DifferentiableIcc。 -/
theorem matrixDiagonal_3 (h : BaseSubmZModRuleData ζ ξ) (hR : MatrixSubmCond_15 ζ ξ b) (hS : SubfieldSubMembershipCond ζ ξ b) {x y : ρ}
    (hxy : x ≠ y) (hb : ∀ j, b (x, j) = b (y, j)) (v : (WittField p)ˣ) :
        DifferentiableIcc ζ ξ b (Matrix.diagonal (transvectionAux_2 x y v)) := by
  have T := matrixTransvection h hR hS hxy hb
  have T' := matrixTransvection h hR hS hxy.symm fun j => (hb j).symm
  rw [matrixEq_395 hxy]
  exact (T _).mul hR ((T' _).mul hR ((T _).mul hR ((T _).mul hR ((T' _).mul hR (T _)))))
/-- 用归纳法证明DifferentiableIcc。 -/
theorem matrixGtProd_2 (h : BaseSubmZModRuleData ζ ξ) (hR : MatrixSubmCond_15 ζ ξ b) {ι : Type} (s : Finset ι)
    (f : ι → ρ → WittField p)
    (hf : ∀ k ∈ s, DifferentiableIcc ζ ξ b (Matrix.diagonal (f k))) :
    DifferentiableIcc ζ ξ b (Matrix.diagonal fun r => ∏ k ∈ s, f k r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using baseAux_10 h
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    rw [← Matrix.diagonal_mul_diagonal]
    exact (hf k (Finset.mem_insert_self k s)).mul hR
        (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk'))
end DifferentiableIcc
section Points
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmZModCarrier W n}
/-- 以求和定义transvectionAux_3。 -/
def transvectionAux_3 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, ∑ j, ∑ j', (a (β, j) : ℝ) * Ultralimits.cardEqT σ n κ (β, j) (β, j') * a (β, j')
/-- 逐点定义frameAux_41。 -/
def frameAux_41 {σ B : Type} (a : σ × Fin n → ℝ≥0) : (σ ⊕ B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun _ => 0) q.1
/-- 逐点定义elimAux_87。 -/
def elimAux_87 {σ B : Type} (a : σ × Fin n → ℝ≥0) (t : ℝ≥0) : (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun _ => 0) (fun r => t * a (r.1, q.2)) q.1
/-- 按条件分段定义elimAux_52。 -/
def elimAux_52 {σ B : Type} [DecidableEq B] (a : σ × Fin n → ℝ≥0) (i : B) :
    (σ ⊕ σ × B) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun β => a (β, q.2)) (fun r => if r.2 = i then a (r.1, q.2) else 0) q.1
/-- 逐步推得两项为零。 -/
theorem valueEqZero_436 (hsmulA : SubmZModCond_12 ξ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix ρ A (WittField p)) (hZImpl : LocU (fun ω α => Z α ω))
    (hw : OrthonormalCond w) :
    ξ Z w 0 = 0 := by
  have h0 : (0 : ρ × Fin n → ℝ≥0) = (0 : ℝ≥0) • (0 : ρ × Fin n → ℝ≥0) := (zero_smul _ _).symm
  calc ξ Z w 0 = ξ Z w ((0 : ℝ≥0) • 0) := congrArg (ξ Z w) h0
    _ = (0 : ℝ≥0) • ξ Z w 0 := hsmulA Z w 0 0 hZImpl hw
    _ = 0 := zero_smul' _
/-- 用外延性验证w'恒等式。 -/
theorem submatrixMatrixEq (hsub : SubmZModCond_17 ξ) {A ρ τ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [Fintype τ]
    (Z : A → MSS → ZMod (p ^ n)) {w w' : Matrix ρ A (WittField p)} (e : τ ↪ ρ) {b : ρ × Fin n → ℝ≥0}
    (hZImpl : LocU (fun ω α => Z α ω)) (hw : OrthonormalCond w) (hw' : OrthonormalCond w')
    (hb : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (mulLeAdd : ∀ t, w (e t) = w' (e t)) : ξ Z w b = ξ Z w' b := by
  have hsmCore : w.submatrix e id = w'.submatrix e id := Matrix.ext fun t l => congrFun (mulLeAdd t) l
  exact (hsub Z w e b hZImpl hw hb).trans ((congrArg (fun M => ξ Z M _) hsmCore).trans
      (hsub Z w' e b hZImpl hw' hb).symm)
/-- 分情形证明Sum.elim恒等式。 -/
theorem elimEqMatrix_2 (h : BaseSubmZModRuleData ζ ξ) (hsub : SubmZModCond_17 ξ) {σ B : Type} [Fintype σ] [DecidableEq σ]
    [Fintype B]
    [DecidableEq B] (E : σ → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n))
        (hE : LocU (fun ω α => E α ω))
    (hEV : LocU (fun ω α => Sum.elim E V α ω)) {d : σ → WittField p} {g : B → WittField p}
    (hd : ∀ β, IsUnit (d β))
    (hg : ∀ r, IsUnit (g r)) (a : σ × Fin n → ℝ≥0) :
    ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim d g)) (frameAux_41 a) =
        ξ E (Matrix.diagonal d) a := by
  have torsionPoints : ∀ r, IsUnit (Sum.elim d g r) := fun r => by rcases r with β | r; exacts [hd β, hg r]
  refine (hsub (Sum.elim E V) _ (Function.Embedding.inl) _ hEV (matrixDiagonal torsionPoints)
      (fun q hq => by
    rcases q with ⟨β | r, j⟩
    · exact absurd ⟨β, rfl⟩ hq
    · rfl)).trans ?_
  set L : Matrix σ (σ ⊕ B) ℤ := Matrix.of fun β x => if x = Sum.inl β then 1 else 0
  have hLE : ∀ β ω, ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω = E β ω := by
    intro β ω
    simp [L]
  have hLU : LocU (fun ω β => ∑ x, (L β x : ZMod (p ^ n)) * Sum.elim E V x ω) := by
    simp only [hLE]; exact hE
  have hpullCore := h.pull (Sum.elim E V) L (Matrix.diagonal d) a hEV hLU (matrixDiagonal hd)
  simp only [hLE] at hpullCore
  refine (Eq.trans ?_ hpullCore.symm)
  congr 1
  refine Matrix.ext fun β x => ?_
  rcases x with β' | r
  · by_cases hβ : β = β' <;> simp [L, Matrix.diagonal_apply, hβ, Matrix.mul_apply]
  · simp [L, Matrix.diagonal_apply, Matrix.mul_apply]
/-- 改写后证明和式恒等式。 -/
theorem sumEqMin {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (c : ρ × Fin n → ℝ≥0) :
    ∑ x, ∑ y, (c x : ℝ) * Ultralimits.cardEqT ρ n κ x y * c y =
      ∑ r, ∑ j, ∑ j', (c (r, j) : ℝ) * Ultralimits.cardEqT ρ n κ (r, j) (r, j') * c (r, j') := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single r fun r' hr' =>
    Finset.sum_eq_zero fun j' _ => by simp [Ultralimits.cardEqT, Ne.symm hr']]
/-- 整理多项式得和式恒等式。 -/
theorem elimAux_88 {σ : Type} [Fintype σ] [DecidableEq σ] (κ : ℝ) (a : σ × Fin n → ℝ≥0)
    (N : ℕ) (t : ℝ≥0) :
    ∑ x, ∑ y, (elimAux_87 (B := Fin N) a t x : ℝ) * Ultralimits.cardEqT (σ ⊕ σ × Fin N) n κ x y *
      elimAux_87 (B := Fin N) a t y = (t : ℝ) ^ 2 * N * transvectionAux_3 κ a := by
  rw [sumEqMin, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [elimAux_87, transvectionAux_3, Ultralimits.cardEqT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
  ring
omit [NeZero p] in
/-- 逐点验证Matrix.diagonal恒等式。 -/
theorem matrixEq_459 {ρ : Type} [DecidableEq ρ] {f f' : ρ → WittField p} {r : ρ} (h : f r = f' r) :
    Matrix.diagonal f r = Matrix.diagonal f' r := by
  funext l
  simp only [Matrix.diagonal_apply, h]
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_483 (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]
/-- 用归纳法证明距离的上界。 -/
theorem oneLeCard {κ : ℝ} (h : BaseSubmZModRuleData ζ ξ) (haddAux : SubmZModCond_11 ξ) (hsmulA : SubmZModCond_12 ξ)
    (hsub : SubmZModCond_17 ξ)
    (transvectionAux_6 : SubmZModCond_13 ξ κ) (hR : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0),
        MatrixSubmCond_15 ζ ξ b)
    (hS : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (b : ρ × Fin n → ℝ≥0), SubfieldSubMembershipCond ζ ξ b)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    {u : σ → WittField p}
    (hE : LocU (fun ω α => E α ω)) (hu : ∀ β, IsUnit (u β)) (N : ℕ) (hN : 0 < N) :
    dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 ≤ 4 * transvectionAux_3 κ a / N := by
  classical
  obtain ⟨V, hV, -, -⟩ := h.indepFunGt (B := σ × Fin N) E E hE hE
  set g : σ × Fin N → WittField p := fun r => (((hu r.1).unit⁻¹ : (WittField p)ˣ) : WittField p) with finitePlaceLog_9
  have hg : ∀ r, IsUnit (g r) := fun r => Units.isUnit _
  have hUf : OrthonormalCond (Matrix.diagonal (Sum.elim u g)) :=
    matrixDiagonal fun r => by rcases r with β | r; exacts [hu β, hg r]
  have h1f : OrthonormalCond (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittField p)) :=
      isUnitWittVector (by simp)
  have hElimEq_3 : ∀ i, ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (elimAux_52 a i) =
      ξ (Sum.elim E V) 1 (elimAux_52 a i) := by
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
  have hallAux : ∀ s : Finset (Fin N), ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (∑ i ∈ s, elimAux_52 a i) =
      ξ (Sum.elim E V) 1 (∑ i ∈ s, elimAux_52 a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (valueEqZero_436 hsmulA _ _ hV hUf).trans (valueEqZero_436 hsmulA _ _ hV h1f).symm
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (haddAux _ _ _ _ hV hUf).trans ((congrArg₂ APF.RMA.box (hElimEq_3 i) ih).trans
          (haddAux _ _ _ _ hV h1f).symm)
  have spanUniv_33 : ((N : ℝ≥0)⁻¹) • ∑ i : Fin N, elimAux_52 a i =
      frameAux_41 a + elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹ := by
    funext q
    rcases q with ⟨β | ⟨β, i'⟩, j⟩
    · simp [elimAux_52, frameAux_41, elimAux_87, Finset.sum_apply]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne') _
    · simp [elimAux_52, frameAux_41, elimAux_87, Finset.sum_apply]
  have heq : ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
      (frameAux_41 a + elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹) =
      ξ (Sum.elim E V) 1 (frameAux_41 a + elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹) := by
    rw [← spanUniv_33]
    exact (hsmulA _ _ _ _ hV hUf).trans ((congrArg _ (hallAux Finset.univ)).trans
        (hsmulA _ _ _ _ hV h1f).symm)
  have prodMulDistribHprod : (APF.RMA.box (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (frameAux_41 a)) (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹))) =
      (APF.RMA.box (ξ (Sum.elim E V) 1 (frameAux_41 a)) (ξ (Sum.elim E V) 1
          (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹))) :=
    (haddAux _ _ _ _ hV hUf).symm.trans (heq.trans (haddAux _ _ _ _ hV h1f))
  have hX := elimEqMatrix_2 h hsub E V hE hV hu hg a
  have h1 : (1 : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittField p)) =
      Matrix.diagonal (Sum.elim (fun _ : σ => (1 : WittField p)) fun _ : σ × Fin N => 1) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext r
    rcases r with β | r <;> rfl
  have hY : ξ (Sum.elim E V) 1 (frameAux_41 a) = ζ E a :=
    (congrArg (fun M => ξ (Sum.elim E V) M (frameAux_41 a)) h1).trans
      ((elimEqMatrix_2 h hsub E V hE hV (fun _ => isUnit_one) (fun _ => isUnit_one) a).trans
        (by rw [Matrix.diagonal_one]; exact h.base E a hE))
  have hm : ∀ w : Matrix (σ ⊕ σ × Fin N) (σ ⊕ σ × Fin N) (WittField p), OrthonormalCond w →
      radius (ξ (Sum.elim E V) w (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 =
              1 / N * transvectionAux_3 κ a := by
    intro w hw
    rw [← ZeroSpace.matEqPow]
    refine (transvectionAux_6 _ _ _ _ hV hw).trans ((elimAux_88 κ a N _).trans ?_)
    have hLogBound : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    push_cast
    field_simp
  have hXY : dist (ξ E (Matrix.diagonal u) a) (ζ E a) ≤
      radius (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
              (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
        radius (ξ (Sum.elim E V) 1 (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) := by
    rw [← hX, ← hY]
    refine (dist_triangle _ ((APF.RMA.box (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g)) (frameAux_41 a)) (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)))) _).trans ?_
    rw [dist4, prodMulDistribHprod, dist_comm, dist4]
  calc dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2
      ≤ (radius (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
          (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) +
          radius (ξ (Sum.elim E V) 1 (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹))) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hXY 2
    _ ≤ 2 * (radius (ξ (Sum.elim E V) (Matrix.diagonal (Sum.elim u g))
        (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2 +
          radius (ξ (Sum.elim E V) 1 (elimAux_87 (B := Fin N) a (N : ℝ≥0)⁻¹)) ^ 2) :=
                  powBoundAux_483 _ _
    _ = 4 * transvectionAux_3 κ a / N := by
      rw [hm _ hUf, hm _ h1f]
      ring
end Points
end SubmZModCond_5
open SubmZModCond_5 in
/-- 由多项式不等式推出SubmZModCond_5。 -/
theorem keyAux : SubmZModCond_5 := by
  intro hNlt hASCore hSub fderivAux_19 lamAux_84 hTU hTS p _ _ W n ζ ξ κ hn hp2 hex hdescAux hT σ _ _ E a u hE hu1
  obtain ⟨hAdd, hVarArithEq⟩ := hASCore hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT
  have key := fun (N : ℕ) (hN : 0 < N) =>
      oneLeCard hdescAux hAdd hVarArithEq (hSub hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT)
    (fderivAux_19 hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT) 
    (fun b M hM Z w hZImpl hw => lamAux_84 hNlt p W n ζ ξ κ hn hp2 hex hdescAux hT M b hM.1 hM.2 Z w hZImpl hw)
    (fun b x y c t hxy hl E' hEImpl => hTS hNlt lamAux_84 hTU p W n ζ ξ κ hn hp2 hex hdescAux hT E' b x y c t
        hxy hEImpl hl)
    E a hE (fun β => isUnitAux_21 (hu1 β)) N hN
  refine eq_of_dist_eq_zero (le_antisymm (not_lt.1 fun hpos => ?_) dist_nonneg)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * transvectionAux_3 κ a / dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2)
  have h1 := key (N + 1) N.succ_pos
  have hd2Core : 0 < dist (ξ E (Matrix.diagonal u) a) (ζ E a) ^ 2 := by positivity
  rw [div_lt_iff₀ hd2Core] at hN
  rw [le_div_iff₀ (by positivity)] at h1
  push_cast at h1
  nlinarith
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end

/- P.M04258 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace SubmZModCond_9
variable {p : ℕ} {σ : Type} [DecidableEq σ]
section htsAux_4
variable [Fact p.Prime]
/-- 取matrixAux_247为1 + Matrix.single α γ y。 -/
def matrixAux_247 (α γ : σ) (y : WittField p) : Matrix σ σ (WittField p) := 1 + Matrix.single α γ y
/-- 化简后证明乘积恒等式。 -/
theorem matrixEq_485 [Fintype σ] {α γ : σ} (hNeA : α ≠ γ) (x y : WittField p) : matrixAux_247 α γ x * matrixAux_247 α γ y =
    matrixAux_247 α γ (x + y) := by
  simp only [matrixAux_247, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hNeA.symm, add_zero,
    Matrix.single_add]
  abel
/-- 改写后证明IsUnit。 -/
theorem isUnitMatrix_4 [Fintype σ] {α γ : σ} (hNeA : α ≠ γ) (y : WittField p) : IsUnit (matrixAux_247 α γ y) :=
  IsUnit.of_mul_eq_one (matrixAux_247 α γ (-y)) (by
      rw [matrixEq_485 hNeA, add_neg_cancel, matrixAux_247, Matrix.single_zero, add_zero])
/-- 逐点验证OrthonormalCond。 -/
theorem wittVectorConstantCoeff_3 [Fintype σ] {w : Matrix σ σ (WittField p)} (h : IsUnit w) : OrthonormalCond w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold OrthonormalCond
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]
/-- 分情形证明和式恒等式。 -/
theorem updateRowEqMatrix {α γ : σ} (hNeA : α ≠ γ) (y : WittField p) :
    (1 : Matrix σ σ (WittField p)).updateRow α
        (Pi.single α (1 : WittField p) + y • (Pi.single γ (1 : WittField p) : σ → WittField p)) =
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
/-- 取matrixAux_444为1 + Matrix.single α γ c。 -/
def matrixAux_444 (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c
/-- 用外延性验证matrixAux_444恒等式。 -/
theorem matrixEq_436 (α γ : σ) (c : ℤ) :
    (matrixAux_444 α γ c).map (Int.cast : ℤ → WittField p) = matrixAux_247 α γ (c : WittField p) := by
  refine Matrix.ext fun r c => ?_
  simp only [matrixAux_444, matrixAux_247, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp
omit [Fact p.Prime] in
/-- 分情形证明和式恒等式。 -/
theorem matrixEqUpdate_2 [Fintype σ] {n : ℕ} (E : σ → MSS → ZMod (p ^ n)) {α γ : σ} (hNeA : α ≠ γ)
    (c : ℕ) :
    (fun β ω => ∑ δ, ((matrixAux_444 α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [matrixAux_444, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul,
        Finset.sum_add_distrib]
  · simp [matrixAux_444, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]
/-- 由整数约束推出subMemL的上界。 -/
theorem subMembershipBound_4 {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : subMemL b l' ≤ subMemL b l := by
  unfold subMemL
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega
/-- 按条件分段定义matrixAux_274。 -/
def matrixAux_274 (γ : σ) (s : WittField p) (w : Matrix σ σ (WittField p)) : Matrix σ σ (WittField p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c
/-- 用外延性验证IsUnit。 -/
theorem isUnitMatrix_3 [Fintype σ] (γ : σ) {s : WittField p} (hs : IsUnit s) {w : Matrix σ σ (WittField p)}
    (hw : IsUnit w) :
    IsUnit (matrixAux_274 γ s w) := by
  have e : matrixAux_274 γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [matrixAux_274, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one
/-- 分情形证明matrixAux_90恒等式。 -/
theorem matrixEq_421 {α γ : σ} (hNeA : α ≠ γ) (t : (ResGeo.PFC p)ˣ) (z : WittField p) :
    matrixAux_90 γ t (matrixAux_274 γ (WittVector.teichmuller p
        ((t⁻¹ : (ResGeo.PFC p)ˣ) : ResGeo.PFC p)) (matrixAux_247 α γ z)) =
      matrixAux_247 α γ (z * WittVector.teichmuller p (t : ResGeo.PFC p)) := by
  have ht : WittVector.teichmuller p (t : ResGeo.PFC p) * WittVector.teichmuller p
      ((t⁻¹ : (ResGeo.PFC p)ˣ) : ResGeo.PFC p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.of_apply, Matrix.add_apply,
          Matrix.single_apply, ite_true, hNeA,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases hEvalEqZero_3 : r = α
      · subst hEvalEqZero_3; simp [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.single_apply, hr, mul_comm]
      · simp [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.single_apply, hr, Ne.symm hEvalEqZero_3,
            Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.single_apply, hc, Ne.symm hc,
          Matrix.one_apply_ne (Ne.symm hc)]
    · simp [matrixAux_90, matrixAux_274, matrixAux_247, Matrix.single_apply, hc, Ne.symm hc, hr]
/-- 分情形证明matrixAux_90恒等式。 -/
theorem matrixEq_513 (γ : σ) (t : (ResGeo.PFC p)ˣ) :
    matrixAux_90 γ t (1 : Matrix σ σ (WittField p)) =
        matrixAux_274 γ (WittVector.teichmuller p (t : ResGeo.PFC p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [matrixAux_90, matrixAux_274]
    · simp [matrixAux_90, matrixAux_274, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [matrixAux_90, matrixAux_274, hc]
    · simp [matrixAux_90, matrixAux_274, hc, Matrix.one_apply_ne hr]
end htsAux_4
section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmZModCarrier W n}
/-- 由hU推出matrixAux_274恒等式。 -/
theorem matrixEq_457 (hU : SubmZModCond_10 ξ) (E : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ)
    {s : WittField p}
    (hs : IsUnit s) {w : Matrix σ σ (WittField p)} (hE : LocU fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (matrixAux_274 γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (wittVectorConstantCoeff_3 hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one
/-- 用归纳法证明幂恒等式。 -/
theorem zModEq_109 (lim : PrimeSubfieldCond_2) (hξ : BaseSubmZModRuleData ζ ξ) (hU : SubmZModCond_10 ξ) (a : σ × Fin n → ℝ≥0)
    {α γ : σ}
    (hNeA : α ≠ γ) (i : ℕ) (hlev : ∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m)
    (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → MSS → ZMod (p ^ n)) (χ : WittField p), (LocU fun ω β => E β ω) →
      ξ E (matrixAux_247 α γ ((p : WittField p) ^ (i + j) * χ)) a = ζ E a := by
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (wittVectorConstantCoeff_3 (isUnitMatrix_4 hNeA _)) ?_, hξ.base E a hE]
    intro r c
    have e : matrixAux_247 α γ ((p : WittField p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (WittField p)) r c =
        Matrix.single α γ ((p : WittField p) ^ (i + j) * χ) r c := by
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
    · have e : (p : WittField p) ^ (i + j) * χ = (p : WittField p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (ResGeo.PFC p)ˣ := Units.mk0 (t 0) h0
    set s : WittField p := WittVector.teichmuller p ((u⁻¹ : (ResGeo.PFC p)ˣ) : ResGeo.PFC p)
    have htsAux : WittVector.teichmuller p (u : ResGeo.PFC p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact htsAux)
    set z : WittField p := (p : WittField p) ^ (i + j) + (p : WittField p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : ResGeo.PFC p) = (p : WittField p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := htsAux
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : WittField p) ^ (i + (j + 1)) * χ') * hts'
    have hF := matrixEqUpdate_2 (p := p) E hNeA (i + j)
    have hEImpl : LocU fun ω β => ∑ δ, ((matrixAux_444 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E
        δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((matrixAux_444 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω :=
              fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert CombToNNRealThry.updateGt hE hNeA isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have hInsert : ∀ m, subMemL (fun l => a (α, l)) (m + (i + j)) ≤ subMemL (fun l => a (γ, l)) m := fun m =>
      (subMembershipBound_4 _ (by omega)).trans (hlev m)
    have hmid : ξ E (matrixAux_247 α γ z) a = ζ E a := by
      have e : matrixAux_247 α γ z = matrixAux_247 α γ ((p : WittField p) ^ (i + (j + 1)) * (χ' * s)) *
          (matrixAux_444 α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → WittField p) := by
        have hz' : (p : WittField p) ^ (i + (j + 1)) * (χ' * s) +
            (((p : ℤ) ^ (i + j) : ℤ) : WittField p) = z := by
          simp only [z]; push_cast; ring
        rw [matrixEq_436, matrixEq_485 hNeA, hz']
      rw [e, ← hξ.pull E _ _ a hE hEImpl (wittVectorConstantCoeff_3 (isUnitMatrix_4 hNeA _)),
        ih (j + 1) (by omega) _ (χ' * s) hEImpl, hF, hξ.mvPDvdEval E a α γ (i + j) 1 hNeA hE hInsert]
    obtain ⟨N, -, hN⟩ := hξ.smLeSum E γ hE
    have hA := hN (matrixAux_274 γ s (matrixAux_247 α γ z)) a u
        (wittVectorConstantCoeff_3 (isUnitMatrix_3 γ hs (isUnitMatrix_4 hNeA z)))
    beta_reduce at hA
    rw [matrixEq_421 hNeA, hz, matrixEq_457 hU E a γ hs hE (isUnitMatrix_4 hNeA z),
        hmid] at hA
    have hB := hN (1 : Matrix σ σ (WittField p)) a u (wittVectorConstantCoeff_3 isUnit_one)
    beta_reduce at hB
    rw [matrixEq_513, matrixEq_457 hU E a γ (IsUnit.of_mul_eq_one _ htsAux) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB
end Rule
end SubmZModCond_9
open SubmZModCond_9 in
/-- 由整数约束推出SubmZModCond_9。 -/
theorem limAux : SubmZModCond_9 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ hNeA hE hlev
  rw [updateRowEqMatrix hNeA]
  simpa using zModEq_109 lim hξ hU a hNeA i hlev n 0 (by omega) E χ hE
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
namespace SubmZModCond_22
variable {p : ℕ} [Fact p.Prime]
/-- 由L2F.dist50推出距离恒等式。 -/
theorem distEq_101 {L : Type*} [CRL L] (e : APF.PPM.sg17 L) (x y : L2F L) :
    dist (e • x) (e • y) = dist x y :=
  L2F.dist50 _ _ _ (APF.PPM.sg17.mat9 e x y)
/-- 逐点定义matrixAux_420。 -/
def matrixAux_420 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) :
    Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d *
      (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x
/-- 化简后证明和式恒等式。 -/
theorem matrixEqInr_3 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((matrixAux_420 b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [matrixAux_420, add_mul, Finset.sum_add_distrib, Pi.single_apply]
/-- 整理多项式得LocU。 -/
theorem inrGt_11 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    [NeZero q]
    {Y : A ⊕ B → MSS → ZMod q} (hY : LocU fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    LocU fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (ResGeo.cardEqSubtype f hf)
/-- 逐点验证LocU。 -/
theorem zModToFunGt_5 {q : ℕ} [NeZero q] {E : MSS → ZMod q} (hE : LocU E) : LocU fun ω (_ : Unit) =>
    E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (ResGeo.cardEqSubtype f hf)
/-- 由2推出OrthonormalCond。 -/
theorem matrixGt_28 {C : Type} (w : Matrix Unit C (WittField p)) (x : C) (h : (w () x).coeff 0 ≠ 0) :
    OrthonormalCond w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x
/-- 逐点验证matrixAux_420恒等式。 -/
theorem inrEq_30 {W : ResGeo.ResGG p} [NeZero p] {n : ℕ} {ζ : BotCases W n}
    {ξ : SubmZModCarrier W n} {κ : ℝ}
    (rule : BaseSubmZModBotData ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → MSS → ZMod (p ^ n)} (hY : LocU fun ω α => Y α ω) (b : B) (l : A) (d : ℤ)
    (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((matrixAux_420 b l d).map (Int.cast : ℤ → WittField p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := zModToFunGt_5 (inrGt_11 hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((matrixAux_420 b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => matrixEqInr_3 b l d (fun x => Y x ω) u
  have pull := rule.pull Y (matrixAux_420 b l d) (1 : Matrix Unit Unit (WittField p)) a hY
    (by simpa only [matrixEqInr_3] using hU)
    (matrixGt_28 _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm
/-- 逐点验证乘积的上界。 -/
theorem subLeLog_6 {q : ℕ} {U X X' : MSS → ZMod q} (hX : ResGeo.Loc X) (hX' : ResGeo.Loc X')
    (d : ℤ) :
    ResGeo.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ ResGeo.H fun ω =>
        X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact ResGeo.logBdLe ((hX.evalEqZero hX').rootConjecture fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h
/-- 改写后证明距离的上界。 -/
theorem singleLeMul_2 {W : ResGeo.ResGG p} [NeZero p] {n : ℕ} {ζ : BotCases W n}
    {ξ : SubmZModCarrier W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : BaseSubmZModBotData ζ ξ κ) (hz : SmOnePt ζ κ κ₁ l) {A B : Type} [Fintype A]
        [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → MSS → ZMod (p ^ n)} {V : B → MSS → ZMod (p ^ n)}
    (hY : LocU fun ω α => Sum.elim Z V α ω) (hY' : LocU fun ω α => Sum.elim Z' V α ω) (b : B)
    (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((matrixAux_420 b k d).map (Int.cast : ℤ → WittField p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((matrixAux_420 b k d).map (Int.cast : ℤ → WittField p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(ResGeo.H fun ω => Z k ω - Z' k ω) := by
  rw [inrEq_30 rule hY, inrEq_30 rule hY']
  refine (hz.mod _ _ _ (inrGt_11 hY b k d) (inrGt_11 hY' b k d)).trans ?_
  have hZImpl : ResGeo.Loc fun ω => Z k ω := hY.1.rootConjecture fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : ResGeo.Loc fun ω => Z' k ω := hY'.1.rootConjecture fun ω ω' e => congrFun e (Sum.inl k)
  have hH := subLeLog_6 (U := V b) hZImpl hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)
/-- 用外延性验证matrixAux_184恒等式。 -/
theorem matrixSubfield_2 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    matrixAux_184 b k c (0 : ResGeo.PFC p) = (matrixAux_420 b k 0).map (Int.cast : ℤ → WittField p) := by
  ext u x
  rcases x with x | x <;> simp [matrixAux_184, matrixAux_420, Pi.single_apply]
/-- 用外延性验证matrixAux_90恒等式。 -/
theorem inrMatrix {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (ResGeo.PFC p)ˣ) :
    matrixAux_90 (Sum.inr b) t (matrixAux_184 b k c (t : ResGeo.PFC p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : ResGeo.PFC p) * (matrixAux_420 b k ((p : ℤ) ^ c)).map
          (Int.cast : ℤ → WittField p) u x := by
  ext u x
  rcases x with x | x <;> simp [matrixAux_184, matrixAux_420, matrixAux_90, Pi.single_apply] <;> split_ifs <;>
      simp [mul_comm]
end SubmZModCond_22
open SubmZModCond_22 SubfieldMatrixCond in
/-- 分情形证明SubmZModCond_22。 -/
theorem ruleHY : SubmZModCond_22 := by
  intro hNlt p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' hdescAux b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [matrixSubfield_2]
    exact singleLeMul_2 rule hz hY hY' b k 0 j
  set submAux_36 : (ResGeo.PFC p)ˣ := Units.mk0 t ht
  set r := (matrixAux_420 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → WittField p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := hdescAux b
  have coreAux_95 : OrthonormalCond (matrixAux_184 b k c t) := matrixGt_28 _ (Sum.inr b) (by simp [matrixAux_184])
  have mulLeAdd : OrthonormalCond r := matrixGt_28 _ (Sum.inr b) (by simp [r, matrixAux_420])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) :=
      fun _ => submAux_36.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → MSS → ZMod (p ^ n)}, (LocU fun ω α => Y α ω) →
      ξ Y (matrixAux_90 (Sum.inr b) submAux_36 (matrixAux_184 b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (submAux_36 : ResGeo.PFC p) from rfl, inrMatrix]
    exact rule.unit _ _ _ _ hY mulLeAdd hu
  set T := fun D => APF.PPM.sgSub (N.tor p D (adjoinRoot D submAux_36))
  have tendstoGtEval : ∀ {Y : A ⊕ B → MSS → ZMod (p ^ n)}, (LocU fun ω α => Y α ω) →
      MatrixSubfieldCond ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, SuccH (T D • ξ Y (matrixAux_184 b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (matrixAux_184 b k c t) a submAux_36 coreAux_95
  obtain ⟨c₁, h₁⟩ := tendstoGtEval hY hN
  obtain ⟨c₂, h₂⟩ := tendstoGtEval hY' hN'
  have hDistEq_18 : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → SuccH y y' e → dist y y' ≤ e :=
    fun y y' e he h => (hNlt p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, hPowBd73, hPowBd75, hValueNonnegEq, hComputable_16⟩ := (h₁.and
      (h₂.and ((powBoundAux_241 (p := p) c₁ (half_pos hε)).and
    (powBoundAux_241 (p := p) c₂ (half_pos hε))))).exists
  have d₁ := hDistEq_18 _ _ _ (half_pos hε).le (hPowBd73.mono hValueNonnegEq)
  have d₂ := hDistEq_18 _ _ _ (half_pos hε).le (hPowBd75.mono hComputable_16)
  have bound := singleLeMul_2 rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← distEq_101 (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (matrixAux_184 b k c t) a) (ξ (Sum.elim Z V) r a)
      (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (matrixAux_184 b k c t) a)]
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
end

/- P.M71807 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FibreTransport
open APF.ResGeo (PFC)
namespace ArithAllDegreesFormCond_55
section Witt
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明系数恒等式。 -/
theorem coeffEq_199 {x y : WittField p} {n : ℕ} (hn : 0 < n) (h : (p : WittField p) ^ n ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨z, hz⟩ := h
  have e := congrArg WittVector.constantCoeff hz
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hn.ne', zero_mul,
      sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at e
  exact e
/-- 逐点验证OrthonormalCond。 -/
theorem coeffCoeffEq_2 {A σ : Type} {w w' : Matrix σ A (WittField p)} (hw : OrthonormalCond w) {n : ℕ}
    (hn : 0 < n)
    (h : ∀ α l, (p : WittField p) ^ n ∣ w α l - w' α l) : OrthonormalCond w' := by
  have e : (fun α l => (w α l).coeff 0) = fun α l => (w' α l).coeff 0 := by
    funext α l
    exact coeffEq_199 hn (h α l)
  unfold OrthonormalCond
  rw [← e]
  exact hw
/-- 化简后证明OrthonormalCond。 -/
theorem matrixAux_641 {A : Type} {r : A → WittField p} (a : A) (ha : r a = 1) :
    OrthonormalCond (matrixAux_289 r) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h a
  simp [matrixAux_289, ha] at this
/-- 改写后证明所需的L存在。 -/
theorem sumEq_433 (hcongAux_3 : PrimeSubfieldCond_4) {A : Type} [Fintype A] [DecidableEq A] (n : ℕ)
    (r : A → WittField p) :
    ∃ (L : ℕ) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → PFC p),
      (∀ a, (p : WittField p) ^ n ∣ r a - singleWittVector k c t a) ∧ ∀ f : A → ℝ, ∑ q, f (k q) = n * ∑ a,
          f a := by
  choose T hT using fun a => hcongAux_3 p n (r a)
  let e := Fintype.equivFin (A × Fin n)
  refine ⟨Fintype.card (A × Fin n), fun q => (e.symm q).1, fun q => (e.symm q).2,
    fun q => T (e.symm q).1 (e.symm q).2, fun a => ?_, fun f => ?_⟩
  · have hs : singleWittVector (fun q => (e.symm q).1) (fun q => ((e.symm q).2 : ℕ))
        (fun q => T (e.symm q).1 (e.symm q).2) a =
        ∑ c ∈ Finset.range n, (p : WittField p) ^ c * WittVector.teichmuller p (T a c) := by
      simp only [singleWittVector, Finset.sum_apply]
      rw [Equiv.sum_comp e.symm (fun q : A × Fin n =>
        (Pi.single q.1 ((p : WittField p) ^ (q.2 : ℕ) * WittVector.teichmuller p (T q.1 q.2)) : A →
            WittField p) a),
        Fintype.sum_prod_type, Finset.sum_eq_single a, ← Fin.sum_univ_eq_sum_range]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hs]
    exact hT a
  · rw [Equiv.sum_comp e.symm (fun q : A × Fin n => f q.1), Fintype.sum_prod_type]
    simp [Finset.mul_sum]
end Witt
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
/-- 用归纳法证明距离的上界。 -/
theorem distBound_28 {σ : Type} (s : Finset σ) (u v : σ → X) :
    dist (ResGeo.boxSum s u) (ResGeo.boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold ResGeo.boxSum
  rw [← Finset.sum_map_toList s fun i => dist (u i) (v i)]
  generalize s.toList = m
  induction m with
  | nil => simp
  | cons a m ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBd _ _ _ _).trans (add_le_add le_rfl ih)
/-- 清分母后证明距离的上界。 -/
theorem distLeD {N : ℕ} (x y : Fin (N + 1) → X) {D : ℝ} (h : ∀ i, dist (x i) (y i) ≤ D) :
    dist (ResGeo.boxSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • x i)
      (ResGeo.boxSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • y i) ≤ D := by
  refine (distBound_28 _ _ _).trans ?_
  simp only [RMA.distE]
  calc ∑ i, (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * dist (x i) (y i)
      ≤ ∑ _i : Fin (N + 1), (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * D :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast
        field_simp
end Cone
/-- 用反证法证明大小关系。 -/
theorem dBound_8 {d D B : ℝ}
    (h : ∀ N : ℕ, ∃ a b : ℝ, d ≤ a + D + b ∧ a ^ 2 * ((N : ℝ) + 1) ≤ B ∧ b ^ 2 * ((N : ℝ) + 1) ≤
        B) : d ≤ D := by
  by_contra hlt
  rw [not_le] at hlt
  have he : 0 < d - D := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B / (d - D) ^ 2)
  obtain ⟨a, b, hd, ha, hb⟩ := h N
  have h0 : (d - D) ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ he.le (by linarith) 2
  have h1 : (d - D) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hs : (0 : ℝ) < N + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hs.le
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith
section Rule
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {ξ : SubmZModCarrier W n}
/-- 用外延性验证Sum.elim恒等式。 -/
theorem elimEqMatrix_4 (hT : BaseSubmZModRuleData ζ ξ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    (Z : A → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n)) (hZV : LocU fun ω α => Sum.elim Z V α ω)
    (g : B → WittField p) (hg : OrthonormalCond (matrixAux_289 g)) (a : Unit × Fin n → ℝ≥0) :
    ξ (Sum.elim Z V) (matrixAux_289 (Sum.elim 0 g)) a = ξ V (matrixAux_289 g) a := by
  have hV : LocU fun ω b => V b ω := hZV.reindexA (i := Sum.inr) Sum.inr_injective
  let M : Matrix B (A ⊕ B) ℤ := Matrix.of fun b γ => if γ = Sum.inr b then 1 else 0
  have eVA : ∀ b ω, ∑ γ, (M b γ : ZMod (p ^ n)) * Sum.elim Z V γ ω = V b ω := by
    intro b ω
    simp [M]
  have vAddRingChar : matrixAux_289 g * M.map (Int.cast : ℤ → WittField p) = matrixAux_289 (Sum.elim 0 g) := by
    refine Matrix.ext fun u γ => ?_
    rcases γ with γ | γ <;> simp [M, matrixAux_289, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  have h := hT.pull (Sum.elim Z V) M (matrixAux_289 g) a hZV (by simp only [eVA]; exact hV) hg
  simp only [eVA, vAddRingChar] at h
  exact h.symm
omit [NeZero p] in
/-- 用外延性验证幂恒等式。 -/
theorem matrixEq_599 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : PFC p) :
    matrixAux_289 (Sum.elim (Pi.single k ((p : WittField p) ^ c * WittVector.teichmuller p t))
        (Pi.single b 1)) =
      matrixAux_184 b k c t := by
  refine Matrix.ext fun u x => ?_
  rcases x with x | x <;> simp [matrixAux_289, matrixAux_184, Pi.single_apply]
/-- 改写后证明距离的上界。 -/
theorem distLeSum_12 (hT : BaseSubmZModRuleData ζ ξ) {A : Type} [Fintype A] [DecidableEq A]
    (Z Z' : A → MSS → ZMod (p ^ n))
    {N L : ℕ} (V : Fin (N + 1) × Fin L → MSS → ZMod (p ^ n)) (hZV : LocU fun ω α => Sum.elim Z V α ω)
    (hElimGt_2 : LocU fun ω α => Sum.elim Z' V α ω) (hL : 0 < L) (k : Fin L → A) (c : Fin L → ℕ)
    (t : Fin L → PFC p)
    (j : Fin n) (i : Fin (N + 1)) {D : Fin L → ℝ}
    (hD : ∀ q, dist (ξ (Sum.elim Z V) (matrixAux_184 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1))
      (ξ (Sum.elim Z' V) (matrixAux_184 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1)) ≤ D q) :
    dist (elimMatrix_3 ξ Z V k c t j i) (elimMatrix_3 ξ Z' V k c t j i) ≤ ∑ q, D q := by
  have hg := matrixAux_641
    (r := fun q : Fin (N + 1) × Fin L => if q.1 = i then (1 : WittField p) else 0) (i, ⟨0, hL⟩) (by simp)
  unfold elimMatrix_3
  beta_reduce
  rw [elimEqMatrix_4 hT Z V hZV _ hg, elimEqMatrix_4 hT Z' V hElimGt_2 _ hg]
  refine (distBd _ _ _ _).trans ?_
  rw [dist_self, zero_add]
  refine (distBound_28 _ _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [matrixEq_599]
  exact hD q
end Rule
end ArithAllDegreesFormCond_55
/-- 逐点验证该结论。 -/
theorem hZBetaReduce : ArithAllDegreesFormCond_55 := by
  intro hlim hcongAux_3 spanUniv_33 coreAux_95 p _ _ W n ζ ξ κ hn hp hex hT hfr κ₁ l hz A _ _ Z Z' v j hZImpl hZ' hvAux
  beta_reduce at hfr hz ⊢
  obtain ⟨L, k, c, t, zeroLeCardDistinct, hsum⟩ := ArithAllDegreesFormCond_55.sumEq_433 hcongAux_3 n (v ())
  have hcong : ∀ α q, (p : WittField p) ^ n ∣ v α q - matrixAux_289 (singleWittVector k c t) α q := fun _ q => zeroLeCardDistinct q
  have hv' : OrthonormalCond (matrixAux_289 (singleWittVector k c t)) := ArithAllDegreesFormCond_55.coeffCoeffEq_2 hvAux hn hcong
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      exact absurd (funext fun q => by simp [matrixAux_289, singleWittVector]) (hv'.ne_zero ())
    · exact h
  rw [hT.congr Z v _ _ hZImpl hvAux hcong, hT.congr Z' v _ _ hZ' hvAux hcong]
  have e : 4 * ((l : ℝ) * n) * ∑ α, √(ResGeo.H fun ω => Z α ω - Z' α ω) =
      ∑ q, 4 * (l : ℝ) * √(ResGeo.H fun ω => Z (k q) ω - Z' (k q) ω) := by
    rw [hsum fun α => 4 * (l : ℝ) * √(ResGeo.H fun ω => Z α ω - Z' α ω), ← Finset.mul_sum]
    ring
  rw [e]
  refine ArithAllDegreesFormCond_55.dBound_8 (B := L * ((j : ℝ) + 1) * κ) fun N => ?_
  obtain ⟨V, hZV, hElimGt_2, hdescAux⟩ := hT.indepFunGt (B := Fin (N + 1) × Fin L) Z Z' hZImpl hZ'
  have h1 := spanUniv_33 p W n ζ ξ κ hfr Z N L V k c t j hZV hv'
  have h2 := spanUniv_33 p W n ζ ξ κ hfr Z' N L V k c t j hElimGt_2 hv'
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [le_div_iff₀ hN] at h1 h2
  have hmid := ArithAllDegreesFormCond_55.distLeD (elimMatrix_3 ξ Z V k c t j)
      (elimMatrix_3 ξ Z' V k c t j) fun i =>
    ArithAllDegreesFormCond_55.distLeSum_12 hT Z Z' V hZV hElimGt_2 hL k c t j i
      (D := fun q => 4 * (l : ℝ) * √(ResGeo.H fun ω => Z (k q) ω - Z' (k q) ω)) fun q =>
        coreAux_95 hlim p W n ζ ξ κ hn hp hex hT hfr κ₁ l hz Z Z' V hZV hElimGt_2 hdescAux (i, q) (k q)
            (c q) (t q) j
  refine ⟨_, _, ?_, h1, h2⟩
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add le_rfl hmid)
      (le_of_eq (dist_comm _ _)))
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end

/- P.M54571 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
namespace Arithmetic.AllDegreesForm
open FibreTransport FibreTransport.IsAlgZero
/-- 由limUniq推出该结论。 -/
theorem limOutWord : ArithAllDegreesFormCond_17 :=
  limUniq succWittVector subZeroLeAntisymm aevalEqTop limOut supportToList_2 wordAux_3 zModSubmSubfield overLineLaw
      limCancel
    inlAux_23 subtypeLinearEquiv commSubgroupSub hclosureHcong
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open FibreTransport FibreTransport.IsAlgZero
/-- 由limLam推出LamSubfieldCond。 -/
theorem fixLineLamHa : LamSubfieldCond :=
  limLam fixLine equivEq_8 submSubfieldSubgroupZMod disjointElimBind_2 lamAevalEq lamHa
      (supportToList succWittVector)
    lamAct limLam_2 lamSubmSubfield lamInlInr topAux_14 lamComapBound
end Arithmetic.AllDegreesForm
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm
/-- 由linesLam推出LamCond_4。 -/
theorem lamHZ : LamCond_4 :=
  linesLam lamGamEq namesEmbedding lamKey lamUnfold lamLine lamHZ_2 zModCEq
      specMove lamSpan
    moveLam zModIdeal lamMeasurableSet moveComapBound lamSubmSubfield comapBoundTor
end Arithmetic.AllDegreesForm.FibreTransport
end
namespace Arithmetic.AllDegreesForm
/-- 由frameRule推出LamCond_3。 -/
theorem lamCond_2 : LamCond_3 :=
  FibreTransport.FramesCore.frameRule FibreTransport.FramesCore.matrixCond_21 FibreTransport.FramesCore.wittVectorIsUnitOfCoeffZeroNeZero
    FibreTransport.FramesCore.matrixDetTransvectionOfNe FibreTransport.FramesCore.ruleEventuallyAll
        FibreTransport.FramesCore.ruleEquiv
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open FibreTransport.FramesCore
/-- 由gramNormal推出LamCond_2。 -/
theorem gramNormalLimRule : LamCond_2 :=
  gramNormal limRule_2 hruleZeta ruleZeta hruleMatrix hruleHbase limKey limMatrix
      keyAux subfieldMatrix
    limAux hruleMatrix_2
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
open FibreTransport FibreTransport.FramesCore
/-- 由limRule_5推出LamCond_9。 -/
theorem limRule_3 : LamCond_9 :=
  limRule_5 succWittVector absurdMatrix ruleHY hZBetaReduce ruleHZ
end Arithmetic.AllDegreesForm
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace RuleZeroHom
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {n : ℕ}
/-- 逐点验证LocU。 -/
theorem zModGt_12 {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact hZImpl.comp (ResGeo.cardEqSubtype f hf)
/-- 化简后证明OrthonormalCond。 -/
theorem matrixAux_136 : OrthonormalCond (1 : Matrix Unit Unit (WittField p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this
section Rule
variable [NeZero p] {ζ : BotCases W n} {ξ : SubmZModCarrier W n} {κ : ℝ}
/-- 改写后证明Matrix.of恒等式。 -/
theorem matrixEqZMod (F : BaseSubmZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : WittField p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hZImpl (zModGt_12 hZImpl L ha) matrixAux_136
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (zModGt_12 hZImpl L ha)] at h
  rw [h]
  rfl
end Rule
/-- 改写后证明y'恒等式。 -/
theorem yEq_6 (lim : PrimeSubfieldCond_2) {M : FMS.{0} (PFC p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : AtTopCond_2 p x y) (hx' : AtTopCond_2 p x' y')
    (opTgt : ∃ C : ℝ, ∀ᶠ D in atTop, SuccH (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := opTgt
  obtain ⟨c', hc'⟩ := hx'
  have hy' : AtTopCond_2 p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'
end RuleZeroHom
end Arithmetic.AllDegreesForm
end
end
end

/- P.M60068 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamGamCond_3
open ResGeo
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {D : DigMod W} (S : PrSys D)
  {U : Set ℝ}
  {lam : ℝ≥0}
omit [NeZero p] in
/-- 改写后证明IsPolar等条件同时成立。 -/
theorem matrixCondGam_2 (ok : SrLam p (gam U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    IsPolar (S.wittLow (gam U) lam ι (eval2 (bVec l : VecPow p m))) ∧
      RenamingDisjoint {elimBind p m ι l} (S.wittLow (gam U) lam ι (eval2 (bVec l : VecPow p m))) := by
  have e : eval2 (bVec l : VecPow p m) = PPM.isHomMap (bVec l) (m + 1) := by simp [eval2, PPM.isHomMap]
  have eqvRefl := S.eqvReflMat ok.pf (le_refl (m + 1))
  rw [e, S.lamEqVec (smSingleton _ _), S.wittEqAdd ok.pf smSF7 le_rfl]
  exact ⟨eqvRefl.isCentered _ smSF,
    (eqvRefl.eqv.evalEqU (smSF (ι := ι) (l := l))).renamingZ
        (dependsSF (Finset.mem_singleton_self _))⟩
/-- 由S.lamIm推出IsPolar等条件同时成立。 -/
theorem matrixCondGam (hU : IsOpen U) (hI : U ⊆ windowRange p) (ok : SrLam p (gam U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : IsPolar (S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l)) ∧
      RenamingDisjoint {elimBind p m ι l} (S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l)) :=
  ⟨(S.lamIm ok (.inr (filterNeTop 1 l))).1, (lamSubmSubfield p W D S U lam m ι l hU hI ok).2⟩
omit [NeZero p] in
/-- 改写后证明L2F.stepCan。 -/
theorem topHd {I I' : Finset MAI} (hd : Disjoint I I') (N : MatMod W.M)
    (hu : RenamingDisjoint I N.up)
    (hd' : RenamingDisjoint I N.degEv) {z : W.M.F} (hz : IsPolar z) (on : RenamingDisjoint I' z) :
        L2F.stepCan N.up N.degEv z := by
  rw [N.topA.sEqStep, matEqZero6 hd.symm hz on hu, matEqZero6 hd.symm hz on hd', add_zero]
end LamGamCond_3
open ResGeo LamGamCond_3 in
/-- 改写后证明LamGamCond_3。 -/
theorem lamHu : LamGamCond_3 := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({elimBind p m ι 1} : Finset MAI) {elimBind p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := matrixCondGam_2 S ok m ι 1
  have valLePow := matrixCondGam S hU hI ok m ι 1
  have hTransLeEq_3 := matrixCondGam_2 S ok o ι 0
  have sumGtNorm := matrixCondGam S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.topA, N.topA]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.topA.constSmul, N'.topA.constConst⟩
    · exact ⟨topHd ne.symm N' hTransLeEq_3.2 sumGtNorm.2 bu.1 bu.2,
          topHd ne.symm N' hTransLeEq_3.2 sumGtNorm.2 valLePow.1 valLePow.2⟩
    · exact ⟨topHd ne N bu.2 valLePow.2 hTransLeEq_3.1 hTransLeEq_3.2,
          topHd ne N bu.2 valLePow.2 sumGtNorm.1 sumGtNorm.2⟩
    · exact ⟨N.topA.constSmul, N.topA.constConst⟩
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
open ResGeo IioEqUniv SuppIsDns in
/-- 逐点验证LamSubmCond_12。 -/
theorem lamHunif_2 : LamSubmCond_12 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c Za N N' _ hred hunif hNu hNdCore hMulEqDivMulLeSelf lamHunif_5
  have hγ := ok.pf
  have hγ' : WinWt p (lam • indicatorPr p - gam U) := (filterPr.smul lam).midFldGt hγ.1.1
  have hj : o + 1 ≤ m + 1 := ho
  set V := isHomE ι (bVec 0 : VecPow p o)
  set E := isHomE ι (bVec 1 : VecPow p m)
  set I₀ := imInj (p ^ (o + 1)) ι {0}
  set I₁ := imInj (p ^ (m + 1)) ι {1}
  have hd : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [I₀, I₁, Finset.image_singleton, Finset.mem_singleton] at h₁ h₂
    rw [h₁, coordIdx, coordIdx] at h₂
    exact absurd (ι.injective (Prod.ext_iff.1 h₂).2) (by decide)
  have mvPolyAux_44 : DependsOn V (I₀ : Set MAI) := dependsInj ι Finsupp.support_single_subset
  have contDiffAtA : DependsOn E (I₁ : Set MAI) := dependsInj ι Finsupp.support_single_subset
  have hV : LocU V := smSF 0
  have hE : LocU E := smSF 1
  have hIndepEqMvPoly_2 : Indep V E := indepA mvPolyAux_44 contDiffAtA hd
  have zMod14 : N'.up = S.G (gam U) (o + 1) (o + 1) V := by
    rw [hMulEqDivMulLeSelf, S.lamEqVec (Submodule.fg_span_singleton _), ← addEqSpan,
      S.wittEqAdd hγ (show SgRk (bVec 0 : VecPow p o) from rk4 1 0) le_rfl]
  have depAux_51 : N.up = S.G (gam U) (m + 1) (m + 1) E := by
    rw [hNu, S.lamEqVec (Submodule.fg_span_singleton _), ← addEqSpan,
      S.wittEqAdd hγ (show SgRk (bVec 1 : VecPow p m) from rk4 1 1) le_rfl]
  have hGamEq_8 : N'.degEv = (APF.RMA.box (S.co (gam U) lam (o + 1) V) (lam • negFil W I₀)) :=
    lamHunif_5.trans (lamSubmSubfield p W Dg S U lam o ι 0 hU hI ok).1
  have hGamEq_10 : N.degEv = (APF.RMA.box (S.co (gam U) lam (m + 1) E) (lam • negFil W I₁)) :=
    hNdCore.trans (lamSubmSubfield p W Dg S U lam m ι 1 hU hI ok).1
  have cVCore := coneLam S hγ hV lam
  have subalgebraMatrixOfReal := coneLam S hγ hE lam
  have gVCore := cone11 S hγ hV
  have inlAux_2 := cone11 S hγ hE
  have degEv : (APF.RMA.box (N'.degEv) (N.degEv)) =
      (APF.RMA.box (((APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E)))) (lam • negFil W (I₀ ∪ I₁))) := by
    rw [hGamEq_8, hGamEq_10, UnionSdiff.lamSm2 hd (cVCore.2.renamingZ mvPolyAux_44) (subalgebraMatrixOfReal.2.renamingZ contDiffAtA)]
  have top : (APF.RMA.box (((APF.RMA.box (S.G (gam U) (o + 1) (o + 1) V) (S.G (gam U) (m + 1) (m + 1) E)))) (((APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E))))) = lam • entF W (smSz (I₀ ∪ I₁)) := by
    have hLamEq_35 := lam25 S hγ ok.le hV
    rw [(dist2 hIndepEqMvPoly_2 gVCore.1 cVCore.1 hLamEq_35.box gVCore.2 cVCore.2 inlAux_2.2 subalgebraMatrixOfReal.2).2.2, S.lam10 hγ ok.le hV,
      S.lam10 hγ ok.le hE, ← boxE, smEqSz, smEqSz, ← smSzId2 hd]
  have hZE : LocU (pairV Za E) := by
    have e : submZMod_20 Za E 0 false = Za := funext fun ω => by simp [submZMod_20]
    have := SuppIsDns.coordGt2 hunif (a := false) (b := true) (by decide)
    rwa [e] at this
  set κ : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ c
  set Y : MSS → ZMod (p ^ (m + 1)) := fun ω => Za ω + κ * E ω
  set submZMod_147 : MSS → ZMod (p ^ (o + 1)) := fun ω => lowDigits p (o + 1) (Y ω)
  have hYE : LocU (pairV Y E) := IsDnsHj.addGt4 hZE κ
  have hY : LocU Y := (indepIff.1 hYE).1
  have hYSubsetMulAction : LocU submZMod_147 := PrP3.poly4 hj hY
  have split : ∀ ω, submZMod_147 ω = V ω + lowDigits p (o + 1) κ * lowDigits p (o + 1) (E ω) := fun ω => by
    simp only [submZMod_147, Y]
    rw [polyId2L hj, polyIdL hj, ← congrFun hred ω]
  have hIndepEq_62 : Indep submZMod_147 E :=
    (indepIff.1 hYE).2.2.mono (fun ω ω' e => congrArg (lowDigits p (o + 1)) e) fun _ _ e => e
  have hGamEq_3 : S.G (gam U) (o + 1) (o + 1) submZMod_147 = S.G (gam U) (m + 1) (o + 1) Y := by
    rw [S.addFilterEq2]
    rfl
  have low : ∀ γ, S.G γ (m + 1) (o + 1) Za = S.G γ (o + 1) (o + 1) V := fun γ => by
    rw [← S.addFilterEq le_rfl hj]
    exact congrArg _ hred
  have mvPDvdEval : ∀ γ, WinWt p γ → (APF.RMA.box (S.G γ (o + 1) (o + 1) V) (S.G γ (m + 1) (m + 1) E)) =
      (APF.RMA.box (S.G γ (m + 1) (o + 1) Y) (S.G γ (m + 1) (m + 1) E)) := fun γ linkA2 => by
    have sh := S.smZMod25 linkA2 hj le_rfl (by omega : o + 1 ≤ m + 1 + c) 1 Za E hZE
    simp only [mul_one] at sh
    rw [← low γ]
    exact sh.symm
  have hSubmZMod_4 : ∀ n (Z : MSS → ZMod (p ^ n)),
      S.co (gam U) lam n Z = (APF.RMA.box (S.G (lam • indicatorPr p - gam U) n n Z) (lam • sumSm2 Dg n Z)) := fun n Z => by
    rw [S.addFilterEq2]
    rfl
  have hValuationBoundEq : IsPolar (lam • sumSm2 Dg (o + 1) V) ∧ StabFix V (lam • sumSm2 Dg (o + 1) V) :=
    ⟨((PrSys.spanRange18 (D := Dg) _).isCentered _ hV).smul lam,
        (smMatCl _).1.smul lam _ ((PrSys.spanRange18 (D := Dg) _).eqv.evalEqU hV)⟩
  have matrixZModEqEval : IsPolar (lam • sumSm2 Dg (m + 1) E) ∧ StabFix E (lam • sumSm2 Dg (m + 1) E) :=
    ⟨((PrSys.spanRange18 (D := Dg) _).isCentered _ hE).smul lam,
        (smMatCl _).1.smul lam _ ((PrSys.spanRange18 (D := Dg) _).eqv.evalEqU hE)⟩
  have hConeEq_6 := cone11 S hγ' hV
  have hConeEq_7 := cone11 S hγ' hE
  have zMod8 : (APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E)) =
      (APF.RMA.box (((APF.RMA.box (S.G (lam • indicatorPr p - gam U) (o + 1) (o + 1) V) (S.G (lam • indicatorPr p - gam U) (m + 1)
          (m + 1) E)))) (((APF.RMA.box (lam • sumSm2 Dg (o + 1) V) (lam • sumSm2 Dg (m + 1) E))))) := by
    rw [hSubmZMod_4, hSubmZMod_4, (dist2 hIndepEqMvPoly_2 hConeEq_6.1 hValuationBoundEq.1 (hSubmZMod_4 _ V ▸ cVCore.1) hConeEq_6.2 hValuationBoundEq.2 hConeEq_7.2 matrixZModEqEval.2).2.2]
  have hUnionEqCoeSubset : (I₀ : Set MAI) ⊆ (I₀ ∪ I₁ : Finset MAI) :=
      Finset.coe_subset.2 Finset.subset_union_left
  have hUnionEqCoeSubset_2 : (I₁ : Set MAI) ⊆ (I₀ ∪ I₁ : Finset MAI) :=
      Finset.coe_subset.2 Finset.subset_union_right
  have hx : RenamingDisjoint (I₀ ∪ I₁) ((APF.RMA.box (S.G (gam U) (o + 1) (o + 1) V) (S.G (gam U) (m + 1) (m + 1) E))) :=
    (clA _).1.box _ (gVCore.2.renamingZ (mvPolyAux_44.mono hUnionEqCoeSubset)) _ (inlAux_2.2.renamingZ (contDiffAtA.mono hUnionEqCoeSubset_2))
  have hxc : IsPolar ((APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E))) ∧
      RenamingDisjoint (I₀ ∪ I₁) ((APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E))) :=
    ⟨AddEquivEquiv.topEqv (S.lam15 hγ lam (o + 1)) (S.lam15 hγ lam (m + 1))
        (indepIff.2 ⟨hV, hE, hIndepEqMvPoly_2⟩),
      (clA _).1.box _ (cVCore.2.renamingZ (mvPolyAux_44.mono hUnionEqCoeSubset)) _ (subalgebraMatrixOfReal.2.renamingZ (contDiffAtA.mono hUnionEqCoeSubset_2))⟩
  obtain ⟨-, -, -, comapBdL⟩ := ptMat (B := InrD.cardLeMul (I₀ ∪ I₁)) ⟨hxc.1, srIff3.2 hxc.2⟩
      (srIff3.2 hx)
    (by rw [topEqSz2]; exact top)
  rw [zMod14, depAux_51, degEv, ← oneSrEq]
  have hConeEq_10 := (cone11 S hγ hYSubsetMulAction).2
  refine comapBdL _ (srIff3.2 (hConeEq_10.renamingZ fun ω ω' h => ?_)) ?_
  · rw [split, split, mvPolyAux_44 fun n hn => h n (hUnionEqCoeSubset hn), contDiffAtA fun n hn => h n (hUnionEqCoeSubset_2 hn)]
  have mass : RMA.cPair (S.G (gam U) (o + 1) (o + 1) submZMod_147) (entF W (smSz (I₀ ∪ I₁))) =
      ((o + 1 : ℕ) : ℝ) * wtMass p (gam U) := by
    have eVA : entF W V = entF W (smSz I₀) := smEqSz 0
    have cardAux_2 : entF W E = entF W (smSz I₁) := smEqSz 1
    have e : entF W (smSz (I₀ ∪ I₁)) = entF W (pairV submZMod_147 E) := by
      rw [smSzId2 hd, ← eVA, ← cardAux_2, ← (entropyindep hIndepEqMvPoly_2).1]
      refine leBdEq (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        have h₁ := split ω
        have h₂ := split ω'
        rw [show submZMod_147 ω = submZMod_147 ω' from e₁, show E ω = E ω' from e₂] at h₁
        exact add_right_cancel (h₁.symm.trans h₂)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        show submZMod_147 ω = submZMod_147 ω'
        rw [split, split, show V ω = V ω' from e₁, show E ω = E ω' from e₂]
    rw [e, (matE19 hIndepEq_62 hConeEq_10).1, matE, S.matEqMul2 hγ le_rfl hYSubsetMulAction]
  rw [topEqSz2, mass, hGamEq_3, mvPDvdEval _ hγ, zMod8, mvPDvdEval _ hγ']
  have pos : ∀ u, SmSz u → 0 ≤ RMA.cPair (S.G (gam U) (m + 1) (o + 1) Y) u := fun u hu =>
    matNonneg (S.eqvReflMat hγ hj) (S.diffHj hγ hγ le_rfl le_rfl hj) hY hu
  have n₁ := pos _ ⟨I₁, inlAux_2.2.mono (smSz2 contDiffAtA)⟩
  have n₂ := pos _ ⟨I₁, hConeEq_7.2.mono (smSz2 contDiffAtA)⟩
  have n₃ := pos _ ⟨I₀ ∪ I₁, (smMatCl _).1.box _ (hValuationBoundEq.2.mono (smSz2 (mvPolyAux_44.mono hUnionEqCoeSubset))) _
    (matrixZModEqEval.2.mono (smSz2 (contDiffAtA.mono hUnionEqCoeSubset_2)))⟩
  have b₁ := matBd (S.G (gam U) (m + 1) (o + 1) Y) (S.G (gam U) (m + 1) (o + 1) Y)
    (S.G (gam U) (m + 1) (m + 1) E)
  have b₂ := matBd (S.G (gam U) (m + 1) (o + 1) Y)
    ((APF.RMA.box (S.G (lam • indicatorPr p - gam U) (m + 1) (o + 1) Y) (S.G (lam • indicatorPr p - gam U) (m + 1) (m + 1) E)))
    ((APF.RMA.box (lam • sumSm2 Dg (o + 1) V) (lam • sumSm2 Dg (m + 1) E)))
  have b₃ := matBd (S.G (gam U) (m + 1) (o + 1) Y) (S.G (lam • indicatorPr p - gam U) (m + 1) (o + 1) Y)
    (S.G (lam • indicatorPr p - gam U) (m + 1) (m + 1) E)
  have g₁ := S.gram (gam U) (gam U) (m + 1) (o + 1) (o + 1) Y hγ hγ hj hj hY
  have g₂ := S.gram (gam U) (lam • indicatorPr p - gam U) (m + 1) (o + 1) (o + 1) Y hγ hγ' hj hj hY
  rw [min_self] at g₁ g₂
  have key : (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * wtMass p (gam U)) =
      ((o + 1 : ℕ) : ℝ) * wtInner p (gam U) (gam U) + ((o + 1 : ℕ) : ℝ) * wtInner p (gam U)
          (lam • indicatorPr p - gam U) := by
    rw [← mul_add, mesEqLam hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * wtMass p (gam U)) ≤ _
  linarith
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
namespace LamSubmCond_11
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W} (S : PrSys D) {U : Set ℝ}
  {lam : ℝ≥0}
/-- 改写后证明S.wittLow恒等式。 -/
theorem gam5 (ok : SrLam p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResGeo.MixRen) {a : VecPow p m}
    (ha : SgRk a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.wittLow (gam U) lam ι (isHomMap a i) = S.G (gam U) (m + 1) i (ResGeo.moveVar g (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]
/-- 用外延性验证所需的c存在。 -/
theorem existsAtTopGam (hU : IsOpen U) (hI : U ⊆ windowRange p) (ok : SrLam p (gam U) lam) {o : ℕ} (ι : ℕ ↪ ℕ)
    {a : VecPow p o}
    (ha : a 0 = 1) (N' : MatMod W.M) (hu : N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)))
    (hd : N'.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.TorH p D c (S.wittLow (gam U) lam ι (eval2 a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.gam4 hU hI ok o ι
  have hN : N' = (X.nlA 0).map hφ := MatMod.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.aevalId2L]; rfl)
    (by rw [hd, ← e _ (.inr (filterNeTop _ _)), ← X.smBdEq]; rfl)
  obtain ⟨c, hc⟩ := X.srFinsupp ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (MatMod.TorH.isHomIff2 hφ).2 (hD ())
end LamSubmCond_11
open LamSubmCond_11 in
/-- 逐点验证LamSubmCond_11。 -/
theorem lamElimBind : LamSubmCond_11 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c Za N' _ hred _ hMulEqDivMulLeSelf lamHunif_5
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({elimBind p o ι 1, elimBind p m ι 1} : Finset _)
  have hPolyEqEqBy_2 : ResGeo.LocU fun ω => ResGeo.lowDigits p (o + 1) (isHomE ι (bVec 1 : VecPow p m) ω) := by
    have := (smSF (ι := ι) (l := 1) (m := m)).comp
      (ResGeo.cardEqSubtype (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [ResGeo.polyEqMod hle]
    exact this
  obtain ⟨g, hg, hgvCore⟩ := ResGeo.conj (Z := isHomE ι (bVec 1 : VecPow p o))
    (Z' := fun ω => ResGeo.lowDigits p (o + 1) (isHomE ι (bVec 1 : VecPow p m) ω)) (I := I)
    (dependsSF (by simp [I]))
    (fun _ _ h => congrArg (ResGeo.lowDigits p (o + 1)) (dependsSF (by simp [I]) h))
    (ResGeo.ExpDep.bothA smSF hPolyEqEqBy_2)
  have hd : Disjoint {elimBind p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have hLocEq_12 : ResGeo.moveVar g (isHomE ι (bVec 0 : VecPow p o)) = isHomE ι (bVec 0) :=
    IsAlgZero.PrimeNeZeroCond_16.locEqZ_3 hg hd (dependsSF (Finset.mem_singleton_self _))
  set a : VecPow p o := bVec 0 + (p : ZMod (p ^ (o + 1))) ^ c • bVec 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (gam U) (o + 1) (o + 1) (fun ω =>
      ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
      isHomE ι (bVec 1 : VecPow p m) ω)) = g • S.wittLow (gam U) lam ι (eval2 a) := by
    rw [show eval2 a = isHomMap a (o + 1) from (addEqSpan a).symm,
        gam5 S ok ι g (isUnitOneLike ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun hLocEq_12 ω
    have e1 := congrFun hgvCore ω
    have ez := congrFun hred ω
    simp only [ResGeo.moveVar, Function.comp_apply] at e0 e1 ez ⊢
    simp only [a, isHomE, ResGeo.fmEqSym, ResGeo.mulEqMvP] at e0 e1 ⊢
    have hp : ResGeo.lowDigits p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) =
        (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [ResGeo.polyEqMod hle, map_pow, map_natCast]
    rw [ResGeo.polyId2L hle, ResGeo.polyIdL hle, ez, e0, e1, hp]
  have up := (IsAlgZero.lamAevalEq p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have degEv := (lamSubmSubfield p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.rank_act g) = N' := MatMod.ext (by show g • N'.up = N'.up; rw [hMulEqDivMulLeSelf]; exact up)
    (by show g • N'.degEv = N'.degEv; rw [lamHunif_5]; exact degEv)
  obtain ⟨c', hc'⟩ := existsAtTopGam S hU hI ok ι ha N' hMulEqDivMulLeSelf lamHunif_5
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (MatMod.TorH.isHomIff2 (W.rank_act g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key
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
namespace ArithAllDegreesFormCond_56
variable {p : ℕ} [Fact p.Prime]
/-- 化简后证明OrthonormalCond。 -/
theorem matrixFinrank_2 [NeZero p] (y : WittField p) : OrthonormalCond (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixFinrank] at this
end ArithAllDegreesFormCond_56
end Arithmetic.AllDegreesForm.FibreTransport
end
end
end
