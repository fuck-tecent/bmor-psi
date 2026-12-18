import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants3
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsGeneral.ArtinHasseExponentials2
import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination3
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations5
import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm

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

/- P.M04602 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 ZModCond)
/-- 逐点验证OrthonormalCond的等价刻画。 -/
private theorem matrixIff_25 {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (WittField p)) (c : σ → WittField p) (hc : ∀ α, IsUnit (c α)) :
    OrthonormalCond (Matrix.of fun α l => c α * w α l) ↔ OrthonormalCond w := by
  let v : σ → (ResGeo.PFC p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold OrthonormalCond
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold OrthonormalCond
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]
variable {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.prodMes) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]
omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
/-- 化简后证明MatrixCond_2的等价刻画。 -/
private theorem matrixCondIff_2 (w : σ → 𝒜 → A.psIdl) (u : σ → A.psIdl)
    (hu : ∀ α, IsUnit (P.2 (u α))) : MatrixCond_2 P (submEqCard u w) ↔ MatrixCond_2 P w := by
  have h := matrixIff_25 (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [MatrixCond_2, submEqCard, map_mul] using h
omit [DecidableEq σ] in
/-- 改写后证明S.MatrixCondZModCond的等价刻画。 -/
private theorem iffMatrixCondZModCond (hP : P ∈ S.W) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (u : σ → A.psIdl)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.MatrixCondZModCond P Z (submEqCard u w) a y e p ↔ S.MatrixCondZModCond P Z w a y e p := by
  have hptAux : MatrixCond_2 P w → ∀ E : FilterPrimesPrimes A n P 𝒜, ZModCond ((P.1 : ℕ) ^ n) Z E p →
      S.mvPEqEval (submEqCard u w) a P E = S.mvPEqEval w a P E := by
    intro hw E hE
    have h := (S.cont P hP).matNeZero.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [SubRead.mvPEqEval, submEqCard, map_mul] using h
  rw [SubRead.MatrixCondZModCond, SubRead.MatrixCondZModCond, matrixCondIff_2 P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← hptAux hw E hE]
    exact h E hE
  · rw [hptAux hw E hE]
    exact h E hE
omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
/-- 化简后证明系数恒等式。 -/
private theorem matrixEqCoeff_7 (w : σ → 𝒜 → A.psIdl) (c : A.psIdl) (α γ β : σ) (l : 𝒜) :
    (P.2 (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [matrixAux_31, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
/-- 分情形证明MatrixCond_2。 -/
private theorem topBot_4 [Finite σ] (w : σ → 𝒜 → A.psIdl) (c : A.psIdl) {α γ : σ} (hαγ : α ≠ γ)
    (hw : MatrixCond_2 P w) : MatrixCond_2 P (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [MatrixCond_2, OrthonormalCond, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, matrixEqCoeff_7,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β
/-- 由定义得S.MatrixCondZModCond。 -/
private theorem equivGt_3 (hPK : TypCond_2) (hP : P ∈ S.W) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.MatrixCondZModCond P Z w a y e p) :
    S.MatrixCondZModCond P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'
/-- 改写后证明S.MatrixCondZModCond。 -/
private theorem matrixGt_47 (hPK : TypCond_2) (hP : P ∈ S.W) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.psIdl) {α γ : σ} (hαγ : α ≠ γ)
    (hlev : ∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l)
    (h : S.MatrixCondZModCond P Z w a y e p) :
    S.MatrixCondZModCond P Z (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨topBot_4 P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).mvPDvdEval _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr hlev]
  exact h E hE
/-- 分情形证明TypCondCond_3。 -/
theorem isUnitCastMul : TypCondCond_3 := by
  intro hPK hAdjoinEqBy_2 A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => iffMatrixCondZModCond S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ hMemInsertSelfEq hM boundedDegree_139 h
  have aevalAux_81 : IsUnit ((N : WittField P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact boundedDegree_139
  have hN : IsUnit (P.2 (-(N : A.psIdl))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left aevalAux_81).neg
  have hvAux : IsUnit (P.2 (v : A.psIdl)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right aevalAux_81
  have hlev : ∀ l, subMemL (fun j => cardIffValuationEq (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      subMemL (fun j => cardIffValuationEq (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (hAdjoinEqBy_2 S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hMemInsertSelfEq) h2
    · exact zero_le
    · exact le_rfl
  have h2 := equivGt_3 S P hPK hP Z _ _ y e p α γ h
  have h3 := (iffMatrixCondZModCond S P hP Z _ (Function.update 1 α (-(N : A.psIdl)))
    (cardIffValuationEq (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := matrixGt_47 S P hPK hP Z _ _ y e p 1 hαγ hlev h3
  have h5 := (iffMatrixCondZModCond S P hP Z _ (Function.update 1 γ (v : A.psIdl))
    (cardIffValuationEq (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using hvAux
      · simp [hβ]).2 h4
  convert h5 using 2
  have hMaxEqMax'Mem : ((M : ℤ) : A.psIdl) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [matrixAux_31, submEqCard, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases hNeAux_8 : β = γ
    · subst hNeAux_8
      simp [hαγ, hβα, Equiv.swap_apply_right, hMaxEqMax'Mem]
      ring
    · simp [hβα, hNeAux_8, Ne.symm hβα, Ne.symm hNeAux_8, Equiv.swap_apply_of_ne_of_ne hβα hNeAux_8]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId)
namespace TopBotCond_3
variable {𝒜 𝒜' : Type} [Fintype 𝒜']
/-- 以求和定义shift。 -/
private def shift (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : 𝒜 ⊕ 𝒜' → ℤ :=
  Sum.elim (fun l => ∑ b, v (.inr b) * F b l) 0
/-- 逐点验证和式恒等式。 -/
private theorem shiftEq_14 (F : 𝒜' → 𝒜 → ℤ) (v v' : 𝒜 ⊕ 𝒜' → ℤ) :
    shift F (v + v') = shift F v + shift F v' := by
  funext l
  cases l with
  | inl l => simp [shift, add_mul, Finset.sum_add_distrib]
  | inr b => simp [shift]
/-- 逐点验证shift为零。 -/
private theorem shiftEqZero_2 (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : shift F (shift F v) = 0 := by
  funext l
  cases l with
  | inl l => simp [shift]
  | inr b => simp [shift]
/-- 改写后证明shift。 -/
private theorem gEqInl (F : 𝒜' → 𝒜 → ℤ) : ValFinty fun v : 𝒜 ⊕ 𝒜' → ℤ => v + shift F v := by
  refine ⟨fun v v' => ?_, fun u => ⟨u - shift F u, ?_⟩⟩
  · simp only [shiftEq_14]
    abel
  · have h : shift F (u - shift F u) = shift F u := by
      have := shiftEq_14 F (u - shift F u) (shift F u)
      rw [sub_add_cancel, shiftEqZero_2, add_zero] at this
      exact this.symm
    simp only [h, sub_add_cancel]
/-- 改写后证明DependsOn。 -/
private theorem dependsOnGtShift (F : 𝒜' → 𝒜 → ℤ) (α : 𝒜 ⊕ 𝒜') :
    DependsOn (fun v => shift F v α) (Set.range Sum.inl)ᶜ := by
  intro v v' hvAux
  cases α with
  | inl l =>
    simp only [shift, Sum.elim_inl]
    exact Finset.sum_congr rfl fun b _ => by rw [hvAux (.inr b) (by simp)]
  | inr b => rfl
/-- 由定义得shift为零。 -/
private theorem shiftEqZero (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) :
    ∀ α ∉ Set.range (Sum.inl : 𝒜 → 𝒜 ⊕ 𝒜'), shift F v α = 0 := by
  intro α hα
  cases α with
  | inl l => exact absurd ⟨l, rfl⟩ hα
  | inr b => rfl
/-- 借助单调性证明shift的上界。 -/
private theorem shiftLeAdd {z : 𝒜 → ℝ} {z' : 𝒜' → ℝ} {x : ℝ} (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b l, |(F b l : ℝ)| * Real.exp (z' b + 2 * x) ≤ Real.exp (z l))
    (hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp x) (v : 𝒜 ⊕ 𝒜' → ℤ)
    (hvAux : ∀ β, |(v β : ℝ)| ≤ Real.exp (Sum.elim z z' β)) (α : 𝒜 ⊕ 𝒜') :
    |(shift F v α : ℝ)| ≤ Real.exp (Sum.elim z z' α - x) := by
  cases α with
  | inr b => simpa [shift] using (Real.exp_pos _).le
  | inl l =>
    have htermA : ∀ b, |((v (.inr b) * F b l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * x) := by
      intro b
      have h1 : |(v (.inr b) : ℝ)| ≤ Real.exp (z' b) := by simpa using hvAux (.inr b)
      rw [Int.cast_mul, abs_mul]
      calc |(v (.inr b) : ℝ)| * |(F b l : ℝ)| ≤ Real.exp (z' b) * |(F b l : ℝ)| := by gcongr
        _ = |(F b l : ℝ)| * Real.exp (z' b + 2 * x) * Real.exp (-(2 * x)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right, mul_comm]
        _ ≤ Real.exp (z l) * Real.exp (-(2 * x)) := by gcongr; exact hF b l
        _ = Real.exp (z l - 2 * x) := by rw [← Real.exp_add, sub_eq_add_neg]
    calc |(shift F v (.inl l) : ℝ)| = |∑ b, ((v (.inr b) * F b l : ℤ) : ℝ)| := by
          simp [shift]
      _ ≤ ∑ b, |((v (.inr b) * F b l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : 𝒜', Real.exp (z l - 2 * x) := Finset.sum_le_sum fun b _ => htermA b
      _ = Fintype.card 𝒜' * Real.exp (z l - 2 * x) := by simp [Finset.card_univ]
      _ ≤ Real.exp x * Real.exp (z l - 2 * x) := by gcongr
      _ = Real.exp (Sum.elim z z' (.inl l) - x) := by
          rw [← Real.exp_add, Sum.elim_inl]
          congr 1
          ring
/-- 整理多项式得TopBotCond。 -/
private theorem shiftGt_2 [Fintype 𝒜] {R σ σ' B : Type} [CommRing R] [DecidableEq σ] [DecidableEq σ']
    [Fintype B] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) (top : B → σ) (bot : B → σ') (N : R)
    (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b α, natDeg w α (F b) = ∑ β, if top β = α then N * w' (bot β) b else 0) :
    TopBotCond (fun v => v + shift F v) (inlInr_4 w w')
      (matrixAux_31 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => N) (inlInr_4 w w')) := by
  refine ⟨gEqInl F, fun α v => ?_⟩
  cases α with
  | inl a =>
    simp only [natDeg, matrixAux_31, Fintype.sum_sum_type, inlInr_4, Function.comp_apply, Sum.inl.injEq,
      mul_zero, ite_self, Finset.sum_const_zero, add_zero, zero_add, Pi.add_apply, shift,
      Sum.elim_inl, Sum.elim_inr, Int.cast_add, mul_add, Finset.sum_add_distrib]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, add_right_inj]
    simp_rw [← hF]
    simp only [natDeg, Finset.sum_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | inr a =>
    simp [natDeg, matrixAux_31, Fintype.sum_sum_type, inlInr_4, shift]
/-- 由多项式不等式推出L.N的上界。 -/
private theorem cardBound_57 {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) :
    (L.N : ℝ) ≤ Real.exp L.x ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨-, primrecSuccPoly, hIsProbabilityMeasureEqUnfold, hValueNonneg_30, -, -⟩ := hL.arithmeticOrder
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithAllDegreesFormLe.1
  have hLogEq_149 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    calc (2 : ℝ) ≤ L.U := by linarith
      _ ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
  have hex : Real.exp (-L.x) ≤ Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hValueNonneg_30])
  have h2 : 2 * L.N * Real.exp (-L.x) ≤ L.π :=
    calc 2 * L.N * Real.exp (-L.x) ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) := by
          gcongr
      _ ≤ L.π := hIsProbabilityMeasureEqUnfold
  refine ⟨?_, h2⟩
  have h1 : (L.N : ℝ) * Real.exp (-L.x) ≤ 1 := by linarith
  calc (L.N : ℝ) = L.N * Real.exp (-L.x) * Real.exp L.x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp L.x := by gcongr
    _ = Real.exp L.x := one_mul _
end TopBotCond_3
open TopBotCond_3 in
/-- 分情形证明TypCondCond_4。 -/
theorem topBot_8 : TypCondCond_4 := by
  intro hB A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' B _ _ _ _ _ z z' w w' top bot Y hcard hF Z hZImpl
  obtain ⟨isIntegralAux_183, hByEq_110⟩ := cardBound_57 hL
  have hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp L.x :=
    (Nat.cast_le.2 ((Nat.le_add_left _ _).trans hcard)).trans isIntegralAux_183
  have hoff : 2 * (Fintype.card (𝒜 ⊕ 𝒜') : ℝ) * Real.exp (-L.x) ≤ L.π := by
    refine le_trans ?_ hByEq_110
    rw [Fintype.card_sum]
    gcongr
  have key : ∀ N : ℤ, ∃ g : APF.Ultralimits.sgEquiv, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, saMvP (submAux_21 g Z) (eNNRealId φ Z) L.π ∧
      TopBotCond φ (inlInr_4 w w')
        (matrixAux_31 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => (N : A.psIdl)) (inlInr_4 w w')) := by
    intro N
    by_cases hN : |(N : ℝ)| ≤ Real.exp Y
    · choose F depAux_134 hContinuousEq using hF N hN
      obtain ⟨g, hg⟩ := (hB Z (Sum.elim z z') L.x hZImpl).2 (Set.range Sum.inl) (shift F)
        (dependsOnGtShift F) (shiftEqZero F) (shiftLeAdd F depAux_134 hc)
      exact ⟨g, fun _ => ⟨_, le_trans hg hoff, shiftGt_2 w w' top bot _ F hContinuousEq⟩⟩
    · exact ⟨1, fun h => absurd h hN⟩
  choose g hg using key
  exact ⟨g, hg⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA CAT0
namespace BoundedDegreeCond_5
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 清分母后证明幂的上界。 -/
theorem addLtCard (h : L.FieldEqSubmatrixCond) : L.U ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule ∧ (L.U : ℝ) ^ 45 * L.top ≤ L.S.TrdegOverCondition ∧
    16 * L.J ≤ L.μ₁ ∧
    (((L.U ^ 13 : ℕ) : ℝ) + 1) * log7 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) +
        (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) ^ 2 * logFinrank_5 A.F ≤
      (L.U ^ 13 : ℕ) * L.h ∧
    ∃ a : ℝ, ((L.U ^ 13).factorial : ℝ) ≤ Real.exp a ∧ a + L.x ≤ (L.U : ℝ) ^ 15 * L.x ∧
        L.S.κ * (a + L.x) ≤ L.logA / 2 := by
  have un := TopBotCond_2.addLtCard h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, ex, x1, hLeTransEq_7⟩ := un.range
  obtain ⟨⟨u, -, -⟩, ⟨lam, -, k₂⟩, ⟨low, -⟩, lamBinEnt, ⟨-, -, l₃, -⟩, -, ⟨sz, -, H1, -⟩,
      ⟨-, dl, TrdegOverCondition, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Core : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Core hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Core
  have LamAlgebraicNumbersCondition : 1 ≤ L.J := x1.trans hLeTransEq_7
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have coeffIffRange : L.U ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))).trans low
  refine ⟨coeffIffRange, le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ U1Core (by norm_num))
      (h0.trans hT)) TrdegOverCondition, ?_, ?_,
    (L.U : ℝ) ^ 13 * L.x, ?_, ?_, ?_⟩
  · linarith [w (zero_le_one.trans LamAlgebraicNumbersCondition) (show 0 < 15 by norm_num),
      mul_le_mul_of_nonneg_left (le_self_pow₀ LamAlgebraicNumbersCondition two_ne_zero) (zero_le_one.trans (one 15))]
  · have hMulEq_17 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
    have facBd : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=      one_le_mul_of_one_le_of_one_le (one 9) lamEqInl
    have realAux_37 : (1 : ℝ) ≤ L.ρ := facBd.trans (Nat.le_ceil _)
    have impCastHomEq : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
        (Nat.ceil_lt_add_one (by linarith)).le.trans         (by linarith)
    have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
    have c0 := L.S.bGt.nonneg
    have term : ∀ {a : ℝ}, a ≤ 2 * ((L.U : ℝ) ^ 26 * L.S.ratFuncSubmodule) →
        L.S.c₀ * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * a ≤
        2 * ((L.U : ℝ) ^ 26 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := fun ha =>
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hMulEq_17 2) c0) (by positivity))).trans_eq (by ring)
    have t₁ := term (a := (L.U : ℝ) ^ 13 * Real.log (2 * (L.U : ℝ) ^ 13))
        ((mul_le_mul_of_nonneg_left
      (Real.log_le_self (by positivity)) (by positivity)).trans (by
        linarith [le_mul_of_one_le_right (show 0 ≤ (L.U : ℝ) ^ 26 by positivity) R1A]))
    have t₂ := term (a := Real.log (2 * (L.U : ℝ) ^ 13 * L.ρ))
        ((Real.log_le_self (by positivity)).trans (by
      linarith [le_mul_of_one_le_left (zero_le_one.trans R1A) (one 26)]))
    have t₃ := w (show 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 by positivity) (show 26 < 60 by norm_num)
    have hJA : L.J ≤ L.h := by
      rw [LiftData.h, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ U1Core (show 3 ≤ 30 by norm_num)).trans
          lam).trans
        (le_self_pow₀ lamEqInl two_ne_zero)) (by linarith)
    have err : log7 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ L.h / 4 := by
      rw [log7]
      push_cast
      linarith
    have b₂ : L.H ≤ L.J / (8 * (L.U : ℝ) ^ 34) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [w (zero_le_one.trans H1) (show 34 < 36 by norm_num),
          mul_nonneg (zero_le_one.trans (one 36))
        (zero_le_one.trans x1), mul_nonneg (zero_le_one.trans (one 34)) (zero_le_one.trans H1)]
    have t₄ : ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * logFinrank_5 A.F ≤ (L.U : ℝ) ^ 13 * L.h / 2 := by
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left impCastHomEq (by positivity)) 2)
            (by positivity))).trans_eq ?_
      rw [LiftData.h]
      field_simp
      ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left err (show 0 ≤ (L.U : ℝ) ^ 13 + 1 by positivity),
        le_mul_of_one_le_left h0 (one 13)]
  · rw [← Nat.cast_pow, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.factorial_le_pow _)
        (pow_le_pow_left₀ (by positivity) ex _)
  · linarith [w (zero_le_one.trans x1) (show 13 < 15 by norm_num),
        le_mul_of_one_le_left (zero_le_one.trans x1) (one 13)]
  · have a : (L.U : ℝ) ^ 13 * L.x + L.x ≤ L.J / L.U := by
      rw [le_div_iff₀ (by positivity)]
      have b := w (zero_le_one.trans x1) (show 1 < 36 by norm_num)
      rw [pow_one] at b
      linarith [w (zero_le_one.trans x1) (show 14 < 36 by norm_num),
        mul_nonneg (zero_le_one.trans (one 36)) (zero_le_one.trans H1)]
    exact (mul_le_mul (show _ ≤ (L.S.lam : ℝ) ^ 2 / 2 by linarith [sq_nonneg (L.S.lam : ℝ)]) a
        (by positivity)
      (by positivity)).trans_eq (by rw [LiftData.logA]; ring)
end BoundedDegreeCond_5
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA CAT0
/-- 由线性关系推出TypCondCond_6。 -/
theorem lawClose : TypCondCond_6 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu opTgt close algebraMapPrimrecSucc
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have tendstoGtAtTop : 0 ≤ r := hr ▸ valNN _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.natNeEval2 q).b (t • x) n = t * (A.natNeEval2 q).b x n :=
      fun t x n => by
    rw [← (A.natNeEval2 q).natAbsEqMul t 0, L2F.natAbsEqX]
  have evalBd : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.natNeEval2 q).b x ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) - (A.natNeEval2 q).b x' ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y))| ≤
          e * (m * r) := fun x x' e he => by
    have := ((A.natNeEval2 q).intgIdL x x').2.2.2.2 _ L2Pt.o
        ((A.natNeEval2 q).intgIdL ((m : ℝ≥0) • y) x).2.1 (A.natNeEval2 q).intEqZero
    rw [(A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).valEqZero16, sub_zero, sub_zero, (A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3,
        hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((L2F.distBd2 hm _ _).trans he)
        (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤
      (A.natNeEval2 q).b (u i) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) := fun i => by
    have norm : radius (g i • y).negShift = r := by
      rw [← hr, ← (A.natNeEval2 q).dist5, ← (A.natNeEval2 q).dist5, show (A.natNeEval2 q).isUnitIffEval (g i • y) =
          g i • (A.natNeEval2 q).isUnitIffEval y from
        (A.placeEq q (g i) y y L2Pt.o).1, ← dist_smul (g i) ((A.natNeEval2 q).isUnitIffEval y),
            (A.intE3 q (g i) L2Pt.o).2]
    have own := ((A.natNeEval2 q).matEqDist (g i • y) ((m : ℝ≥0) • g i • y)).1
    have exMatFull := (abs_le.1 (E.ValMvP.subLeDist_10 (A.natNeEval2 q) (g i • y) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y))
      ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g i • y)))).1
    rw [L2F.eqNeSimpEq, matE2, matEqPow, norm, NNReal.coe_natCast] at own
    rw [norm] at exMatFull
    have low : m * (r ^ 2 - δ * r) ≤ (A.natNeEval2 q).b (g i • y) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (opTgt i) tendstoGtAtTop]
    have := (abs_le.1 (evalBd _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have oneInf := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at oneInf
  have fibre := (abs_le.1 (evalBd _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.natNeEval2 q).b h ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) - ∑ i,
      (A.natNeEval2 q).b (u i) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left algebraMapPrimrecSucc (∑ i, c i).coe_nonneg]
  simp only [SmMask.logAux_2, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M87676 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA CAT0
open NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
namespace SubmTopCond_2
/-- 用反证法证明所需的q存在。 -/
theorem oneStrictBound_7 {g : Nat.Primes → ℝ} {X : ℝ} {𝒬 : Finset Nat.Primes}
    (sum : ∑ q ∈ 𝒬, g q * Real.log (q : ℕ) ≤ X)
    (h : 2 * X < 𝒬.card) : ∃ q ∈ 𝒬, g q < 1 := by
  by_contra! all
  have := Finset.card_nsmul_le_sum 𝒬 (fun q => g q * Real.log (q : ℕ)) (1 / 2) fun q hq =>
    le_trans (le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (by exact_mod_cast q.2.two_le)))
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (all q hq))
  rw [nsmul_eq_mul] at this
  linarith
/-- 改写后证明IsCoprime。 -/
theorem isCoprimeAux_8 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} (hs : s ≠ 0)
    {q : Nat.Primes}
    (h : (padicValInt q (Algebra.norm ℤ s) : ℝ) < 1) : IsCoprime s ((q : ℕ) : 𝓞 F) := by
  have zero : padicValInt q (Algebra.norm ℤ s) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h)
  have not : ¬ (q : ℕ) ∣ (Algebra.norm ℤ s).natAbs :=
      ((padicValNat.eq_zero_iff.1 zero).resolve_left q.2.ne_one).resolve_left
    (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hs))
  refine ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q.2).2 not)).cast
      (R := 𝓞 F)).of_isCoprime_of_dvd_left ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_mem _
/-- 分情形证明乘积恒等式。 -/
theorem botEqTop_2 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (inj : Function.Injective (Sum.elim top bot)) (w : σ → 𝒜 → R) (t N : R) :
    submEqCard (fun α => if ∃ β, bot β = α then t else 1) (matrixAux_31 top bot (fun _ => t * N) w) =
      matrixAux_31 top bot (fun _ => N) (submEqCard (fun α => if ∃ β, bot β = α then t else 1) w) := by
  funext α l
  simp only [submEqCard, matrixAux_31, mul_add, Finset.mul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : top β = α
  · rw [if_pos h, if_pos h, if_neg fun ⟨β', e⟩ =>
        Sum.inl_ne_inr (inj (a₁ := .inl β) (a₂ := .inr β') (h.trans e.symm)),
      if_pos ⟨β, rfl⟩]
    ring
  · rw [if_neg h, if_neg h, mul_zero]
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 由多项式不等式推出乘积的上界。 -/
theorem addLtCard (h : L.FieldEqSubmatrixCond) : (2 * L.U + 2) * L.μ₁ < L.S.card ∧ 12 * L.ρ + 8 ≤ L.ε ^ 2 ∧
    (1 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 ∧
    12 * ((L.U : ℝ) ^ 6 * L.top + (L.U : ℝ) ^ 32 * L.top + L.S.c₀ * (L.U ^ 6 * L.ρ : ℕ) * Real.log
        (2 * (L.U ^ 6 * L.ρ : ℕ)) +
      (L.U : ℝ) ^ 13 * ((L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ
          (L.U ^ 13))) ≤ L.μ₁ ∧
    0 ≤ logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) := by
  have un := TopBotCond_2.addLtCard h
  obtain ⟨coeffIffRange, -, hPowEq_41, -⟩ := BoundedDegreeCond_5.addLtCard h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, -, x1, hLeTransEq_7⟩ := un.range
  have hObj := un.lamBinEntropy_2.2.2.1
  obtain ⟨⟨u, -, -⟩, ⟨lam, -⟩, -, lamBinEnt, ⟨-, -, -, l₄⟩, -, -, ⟨-, -, TrdegOverCondition, hOneBd26⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Core : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Core hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Core
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have facBd : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one 9) lamEqInl
  have realAux_37 : (1 : ℝ) ≤ L.ρ := facBd.trans (Nat.le_ceil _)
  have impCastHomEq : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have c0 := L.S.bGt.nonneg
  have pSL := h0.trans hT
  have sq : (L.U : ℝ) ^ 30 * L.S.lam ≤ (L.S.lam : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right lam (by positivity)).trans_eq (sq _).symm
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) l₄, ?_,
      ?_, ?_, ?_⟩
  · rw [LiftData.ε, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 12 * (L.ρ : ℝ) + 8 ≤
        40 * ((L.U : ℝ) ^ 9 * L.S.lam) by linarith)
      (show 0 ≤ ((L.U : ℝ) ^ 5) ^ 2 by positivity)
    linarith [w (zero_le_one.trans lamEqInl) (show 19 < 30 by norm_num),
        mul_nonneg (zero_le_one.trans (one 19)) (zero_le_one.trans lamEqInl)]
  · rw [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)]
    linarith [w zero_le_one (show 3 < 30 by norm_num),
        le_mul_of_one_le_right (zero_le_one.trans (one 30)) lamEqInl, one 3]
  · have hMulEq_17 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
    have hPowEq_252 : (L.U : ℝ) ^ 6 * L.ρ ≤ L.S.ratFuncSubmodule :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀         U1Core (by norm_num)) (by positivity)).trans hMulEq_17
    have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
    have xNeZeroIsHomogeneousXNotMem : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
    have SubmInrInlCond : L.J ≤ L.top := by
      rw [LiftData.top]
      exact le_mul_of_one_le_left (by linarith)
          (one_le_mul_of_one_le_of_one_le U1Core (one_le_pow₀ lamEqInl))
    have t₁ : L.S.c₀ * ((L.U : ℝ) ^ 6 * L.ρ) * Real.log      (2 * ((L.U : ℝ) ^ 6 * L.ρ)) ≤
        2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left ((Real.log_le_self         (by positivity)).trans
          (show _ ≤ 2 * (L.S.ratFuncSubmodule : ℝ) ^ 2 by
        linarith [le_self_pow₀ R1A two_ne_zero])) (by    positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPowEq_252 c0) (by positivity))).trans_eq (by ring)
    have t₂ : logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U             ^ 13) ≤
        2 * ((L.U : ℝ) ^ 13 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ)    ^ 3)) := by
      rw [logAux_6]
      push_cast
      exact ((mul_le_mul_of_nonneg_left ((Real.log_le_self   (by positivity)).trans
          (mul_le_mul_of_nonneg_left hMulEq_17
        (by positivity))) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hMulEq_17 2) c0)     (by positivity))).trans_eq (by ring)
    have t₃ := mul_le_mul_of_nonneg_left t₂ (zero_le_one.trans (one 13))
    have lamBinEntropy_2 : 12 * L.S.TrdegOverCondition ≤ L.S.lamBinEntropy_2 := by
      have D0Aux : 0 ≤ L.S.TrdegOverCondition := le_trans (by positivity) TrdegOverCondition
      rw [SubRead.lamBinEntropy_2, le_div_iff₀ L.S.hValuePos_2, SubRead.lamBinEnt]
      linarith [mul_le_of_le_one_right D0Aux hOneBd26, show 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 2 by positivity]
    push_cast
    linarith [w xNeZeroIsHomogeneousXNotMem (show 0 < 60 by norm_num), w xNeZeroIsHomogeneousXNotMem (show 26 < 60 by norm_num),
        w pSL (show 0 < 50 by norm_num),
      w pSL (show 6 < 50 by norm_num), w pSL (show 26 < 50 by norm_num),
          w pSL (show 32 < 50 by norm_num)]
  · rw [logAux_6]
    push_cast
    exact mul_nonneg (by positivity) (Real.log_nonneg
        (one_le_mul_of_one_le_of_one_le (by linarith [one 13])
      (one_le_mul_of_one_le_of_one_le (one 13) realAux_37)))
end SubmTopCond_2
open SubmTopCond_2
/-- 逐点验证TypCondCond_9。 -/
theorem houseMove_2 : TypCondCond_9 := by
  intro algMapGt house move boxFrame metric gram swap full A n L hN 𝒜 σ _ _ _ _ B ι _ _ Z z w o top bot y
      y' g t s Y c hElimGt logBd cUA
    ackGt_2 obj rep nullH hY ackGtObj ht obj' norm sne hs
  classical
  obtain ⟨K, k, un⟩ : ∃ K k, TopBotCond_2.NumHt L K k := ⟨_, _, TopBotCond_2.addLtCard hN⟩
  obtain ⟨coeffIffRange, TrdegOverCondition, hPowEq_41, -⟩ := BoundedDegreeCond_5.addLtCard hN
  obtain ⟨space, root, one, total, powLeAdd⟩ := addLtCard hN
  obtain ⟨𝒬, offAux, many⟩ := hN.aux
  have M := algMapGt L.S
  obtain ⟨h0, -, hT, -, -, -, -, ArithActionSpanBoundCond⟩ := un.height
  obtain ⟨-, -, -, x1, hLeTransEq_7⟩ := un.range
  have hObj := un.lamBinEntropy_2.2.2.1
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have hMulLeftCancel := un.placeForm.1
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithAllDegreesFormLe.1
  have hAddEqAddMul : c * L.ε ≤ L.U * L.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 cUA) (by linarith)
  have twoAux : c * L.μ₁ ≤ L.U * L.μ₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 cUA) (by linarith)
  have evalEqZero_3 : L.S.GradedFam Z (95 * L.π) := fun P hP =>
      ((boxFrame Z _ L.x hElimGt).1 L.S logBd.exists_ne_zero_ne_one P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_of_add_le_left logBd.card))
      zero_le_two) (Real.exp_pos _).le).trans un.arithmeticOrder).trans (by linarith))⟩
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have K2 : 2 ≤ L.U ^ 13 := le_trans (by omega) un.weight.2.2.1
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast one_le_two.trans K2
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have int := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1
  have scale : ∀ (N : ℕ) (x : A.M.F), A.D ((N : ℝ≥0) • x) = N * A.D x := fun N x => by
    rw [← A.natAbs5 _ 0, A.natAbsEqMul2, NNReal.coe_natCast]
  have exMatFull : ∀ a : sgEquiv, A.D (a • y) = A.D y := fun a => A.actAbsEq a obj.1
  have steps : ∀ i, ∃ f : Nat.Primes → ℝ,
      PrimePadicValNatCond f ((L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13)) ∧
      ∀ (q : Nat.Primes) (m : ℕ), 0 < m → f q ≤ 1 → |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
          Real.exp Y → dist
        ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤
            m * (5 * (L.U * L.ε)) := fun i => by
    have t0 : t i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (ht i).1
    have t1 : (1 : ℝ) ≤ |(t i : ℝ)| := by exact_mod_cast Int.one_le_abs t0
    obtain ⟨u, hu⟩ : ∃ u : σ → A.psIdl, u = fun α => if ∃ β, bot β = α then (t i : A.psIdl) else 1 :=
        ⟨_, rfl⟩
    have good := M.mono (M.and rep (M.unit (t i : A.psIdl) (2 * L.J) (by exact_mod_cast t0)
        ((house _ 0).2.1.trans
      (int _ _ (by linarith) (((le_mul_of_one_le_right (abs_nonneg _)
          (one_le_pow₀ (by linarith))).trans (ht i).2).trans
        (Real.exp_le_exp.2 hY)))))) le_rfl
      (q' := fun P => L.S.MatrixCondZModCond P Z (submEqCard u w) (cardIffValuationEq o) y (c * L.ε) (95 * L.π) ∧ ∀ N :
          ℤ, |(t i : ℝ)| * |(N : ℝ)| ≤
        Real.exp Y → L.S.MatrixCondZModCond P Z (matrixAux_31 top bot (fun _ => N) (submEqCard u w)) (cardIffValuationEq o)
            (g (t i * N) • y) (c * L.ε)
          (95 * L.π)) fun P hP ⟨h, unit⟩ => by
      have units : ∀ α, IsUnit (P.2 (u α)) := fun α => by
        rw [hu]
        simp only
        split_ifs
        exacts [unit, map_one P.2 ▸ isUnit_one]
      refine ⟨((swap L.S P Z w o y _ _ hP logBd.order).1 u units).2
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩, fun N hN' => ?_⟩
      obtain ⟨φ, o₁, o₂⟩ := nullH (t i * N) (by rwa [Int.cast_mul, abs_mul])
      have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t i * N)) _ hElimGt.1 o₁ o₂
      rw [hu, ← botEqTop_2 ackGt_2.1, ← hu, ← Int.cast_mul]
      exact ((swap L.S P Z _ o _ _ _ hP logBd.order).1 u units).2
        ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
    obtain ⟨C, hC⟩ := full L hN Z (submEqCard u w) o top bot y
        (fun v => g (t i * -((v : ℕ) + 1))) c _ logBd.order
      (le_of_add_le_left logBd.sum) ackGt_2 obj
          (M.mono good le_rfl fun P _ h => ⟨h.1.1, fun v => h.2 _
        ((mul_le_mul_of_nonneg_left (by
          rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast v.2) (abs_nonneg _)).trans (ht i).2)⟩)
    have close : ∀ (N : ℕ) (a : sgEquiv), (N : ℝ) ≤ Real.exp Y →
        L.S.SmBd Z (matrixAux_31 top bot (fun _ => (N : A.psIdl)) (submEqCard u w))
        (cardIffValuationEq o) (a • y) (c * L.ε) (95 * L.π) (c * L.μ₁ + 2 * (2 * L.J)) →
            ∀ (q : Nat.Primes) (m : ℕ),
        dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹ • C.fiber N))
            ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • a • y)) ≤
          m * (2 * (L.U * L.ε) + 2 * L.ε) := fun N a hN' r q m => by
      obtain ⟨hHouse_15, hHouse_12⟩ := hC N (by simpa using int N _ (by linarith) (by
        simpa using hN'.trans (Real.exp_le_exp.2 hY))) fun v _ h => by
          have : (N : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
          omega
      have mat15 := (abs_le.1 (metric L.S Z _ _ _ _ (((L.U ^ 13 : ℕ) : ℝ≥0) • a • y) _ _ _ _ _ evalEqZero_3
        ⟨hHouse_15.1, hHouse_15.2.1.mono coeffIffRange, hHouse_15.2.2.trans TrdegOverCondition⟩
        ⟨(obj.1.valStrictBd a).smul _, ((TransIsLtOne.mapTopBot obj.2.1 a).smul _).mono coeffIffRange, by
          rw [scale, exMatFull]
          refine ((mul_le_mul_of_nonneg_left
              (obj.2.2.trans (show _ ≤ (L.U : ℝ) ^ 32 * L.top by linarith))
            (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)).trans TrdegOverCondition⟩ hHouse_12
        (M.mono r le_rfl fun P hP h => (move L.S P Z _ _ _ _ _ hP h).smul _) (by linarith)).1).2
      rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast, ← Nat.cast_pow] at mat15
      refine ((A.natNeEval2 q).intgIdL _ _).1.trans ((L2F.distBd2 hm _ _).trans ?_)
      rw [RMA.distE, NNReal.coe_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (one_pos.trans_le K1))
          (Nat.cast_nonneg _)
      rw [← NNReal.coe_natCast, ← RMA.distE, ← mul_smul, mul_inv_cancel₀ Kne, one_smul,
          NNReal.coe_natCast]
      refine mat15.trans ?_
      linarith [hN.low.2.2.1, mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + c * L.ε + 1 ≤ 2 * (L.U * L.ε) + 2 * L.ε by
        linarith) (zero_le_one.trans K1)]
    obtain ⟨f, sum, step⟩ := L.S.bGt.evalEqMap.step C K2 fun v => by omega
    refine ⟨f, ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (add_le_add ?_ le_rfl)⟩, fun q m m0 small mulEqCard => ?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => exMatFull _, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left obj.2.2 (by positivity)
    · have d₀ := close 0 1 (by simpa using (Real.exp_pos Y).le) (M.mono good le_rfl fun P _ h => by
        rw [one_smul, show matrixAux_31 top bot (fun _ => ((0 : ℕ) : A.psIdl)) (submEqCard u w) =
            submEqCard u w by
          funext α l; simp [matrixAux_31]]
        exact h.1) q m
      have d₁ := close ((q : ℕ) ^ m) (g (t i * (q : ℕ) ^ m)) (by
        rw [Nat.cast_pow]
        exact (le_mul_of_one_le_left (by positivity) t1).trans mulEqCard)
            (M.mono good le_rfl fun P _ h => by
          have := h.2 ((q : ℕ) ^ m) (by rwa [Int.cast_pow, Int.cast_natCast,
                                          abs_of_nonneg (a := _ ^ _) (by positivity)])
          rwa [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow (q : ℕ) m (α := A.psIdl)] at this) q m
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d₂ := (step q m).trans (add_le_add le_rfl
          (show _ ≤ m * L.ε from Real.sqrt_le_iff.2 ⟨by positivity, by
        have a := (div_le_self (mul_nonneg (by positivity) (sum.1 q)) K1).trans
          (mul_le_of_le_one_right (show 0 ≤ 4 * (m : ℝ) * (L.ρ + 1) by positivity) small)
        have b := mul_le_mul_of_nonneg_right (le_self_pow₀ m1 two_ne_zero)
            (show 0 ≤ (L.ρ : ℝ) + 1 by positivity)
        linarith [mul_le_mul_of_nonneg_left root (sq_nonneg (m : ℝ))]⟩))
      rw [one_smul, Nat.cast_zero, dist_comm] at d₀
      rw [Nat.cast_pow (q : ℕ) m] at d₁
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d₀ d₂) d₁).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (show 2 + 5 * L.ε ≤ L.U * L.ε by nlinarith)
          (zero_le_one.trans m1)]
  choose f sumsA opTgt using steps
  have primrecAux_3 : 0 < L.U ^ 6 := pow_pos (by have := hN.arithAllDegreesFormLe.1; omega) 6
  have hObjEq := obj.1.smul ((L.U ^ 6 : ℕ) : ℝ≥0)
  have col := (L.S.bGt.box.box _ y' (L.U ^ 6 * L.ρ)
      (Nat.mul_pos primrecAux_3 (by have := un.weight.2.2.2; omega)) hObjEq obj'.1
    (obj.2.1.smul _) (obj'.2.1.mono (Nat.le_mul_of_pos_left _ primrecAux_3))).1
  have d1 := A.one_le_dim
  obtain ⟨q, hq, small⟩ := oneStrictBound_7 (𝒬 := 𝒬) (X := L.μ₁ / 12 + A.dim * (2 * L.J))
      (g := fun q =>
    A.B.scalarIm q (((L.U ^ 6 : ℕ) : ℝ≥0) • y) y' + ∑ i, f i q + padicValInt q (Algebra.norm ℤ s)) (by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine add_le_add ?_ ?_
      · have a := col.2 𝒬
        have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (sumsA i).2 𝒬
        rw [scale, Nat.cast_pow (α := ℝ)] at a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at b
        have pSL := h0.trans hT
        linarith [A.valNonneg4 (hObjEq.box obj'.1), obj'.2.2,
            mul_le_mul_of_nonneg_left obj.2.2 (show 0 ≤ (L.U : ℝ) ^ 6 by positivity),
          mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤
              (L.U : ℝ) ^ 13 by exact_mod_cast ackGtObj)
            (show 0 ≤ (L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ
                (L.U ^ 13) by positivity)]
      · have a := sum_le_hasSum 𝒬 (fun q _ =>
            mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (hasInt (Algebra.norm ℤ s))
        have b := (div_le_iff₀' (one_pos.trans_le d1)).1 ((house s 0).2.1.trans hs)
        simp only [mul_comm (Real.log _)] at a
        exact a.trans ((Real.log_le_log (abs_pos.2
            (by exact_mod_cast Algebra.norm_ne_zero_iff.2 sne))
          (le_max_right 1 _)).trans b)) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_left hPowEq_41 (zero_le_one.trans d1),
        le_mul_of_one_le_left (show 0 ≤ L.μ₁ by linarith) d1]) many)
  have s₁ := col.1 q
  have s₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (sumsA i).1 q
  have s₃ := Nat.cast_nonneg (α := ℝ) (padicValInt q (Algebra.norm ℤ s))
  refine ⟨q, (offAux q hq).1, (offAux q hq).2, isCoprimeAux_8 sne (by linarith), fun m m0 =>
      ⟨?_, fun i =>
    opTgt i q m m0 (by linarith [Finset.single_le_sum (fun i _ => (sumsA i).1 q)
                           (Finset.mem_univ i)])⟩⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have cross : (A.natNeEval2 q).b ((m : ℝ≥0) • y') ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) - cPair ((m : ℝ≥0) • y).negShift
      ((m : ℝ≥0) • y').negShift ≤ _ :=
    L.S.bGt.twist.cross q y y' L.ρ (L.U ^ 6) m obj.1 obj'.1 obj.2.1 obj'.2.1 primrecAux_3
  rw [← L2F.natAbsEqX ((m : ℝ≥0) • y'), (A.natNeEval2 q).natAbsEqMul, L2F.natAbsEqX, L2F.eqNeSimpEq,
      L2F.eqNeSimpEq, mat9, mul_assoc,
    ← mul_sub, NNReal.coe_natCast, mul_div_assoc] at cross
  have bound : radius y'.negShift ^ 2 / (2 * (L.U ^ 6 : ℕ)) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 := by
    rw [div_div, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (valNN _) norm 2)
        (show 0 ≤ (L.U : ℝ) ^ 3 * 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ L.U by linarith)
        (show 5 ≤ 6 by norm_num))
      (sq_nonneg (L.S.lam : ℝ))]
  linarith [le_of_mul_le_mul_left cross (one_pos.trans_le m1),
      mul_le_mul_of_nonneg_left bound (zero_le_one.trans m1),
    one_le_mul_of_one_le_of_one_le m1 one]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId)
namespace StdLogCond
/-- 改写后证明距离的上界。 -/
theorem distBound_98 {A : SmMask} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • x)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.natNeEval2 q).intgIdL _ _).1.trans ?_
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2F.distBd2 (A.natNeEval2 q).totalRank_eq_one x y) (Nat.cast_nonneg m)
/-- 改写后证明距离恒等式。 -/
theorem distEq_82 {A : SmMask} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [RMA.distE, NNReal.coe_inv, NNReal.coe_natCast]
/-- 由多项式不等式推出距离的上界。 -/
theorem distLeMul_26 {A : SmMask} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [distEq_82 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hk1Aux he zero_le_one (by linarith : (0 : ℝ) ≤ k)]
/-- 由多项式不等式推出幂的上界。 -/
theorem coeffLeCard {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.tiA 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.oneLePow 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.cardGt2.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hK.cardGt2.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have h6Aux := hK.cardGt2.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith
end StdLogCond
open StdLogCond in
set_option maxRecDepth 4096 in
/-- 逐点验证该结论。 -/
theorem varArithVar : HeightTransferDepCondCond_2 := by
  intro finishAux arithAllDegreesForm_7 liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3 liouvilleAux_29 A n K hK σ _ _ _ Z z α γ a y hc
    maxNonnegative_9 hcard hNeA hSubalgebraMemArith hMatBd hFilterGt hrp hilAux
  have hM := finishAux K.S
  have mulLeAdd := (liouvilleAux_6 K).1 σ
  have prodMulDistribHprod := (liouvilleAux_5 K hK).2 Z z hc hcard
  have hL := liouvilleAux_2 K hK Z (K.mvPIffEval σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, hNodes_4, -, -⟩ := arithAllDegreesForm_7 (F := A.F) 0 0
  have hk1Aux : 1 ≤ K.k := le_trans (hK.oneLePow 122) hK.nodes.1
  have hk2Aux : 2 ≤ K.k := by
    have := hK.powBoundAux_13 (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have hValueEqZero_15 : (0 : ℝ) < K.k := by exact_mod_cast hk1Aux
  have he1 : 1 ≤ K.tiA 60 := hK.oneBound_7 le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.arithmeticOrder.1.le (hK.oneLeLam 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have saturatedFam : K.S.GradedFam Z ((10 : ℕ) * K.π) := prodMulDistribHprod.1 maxNonnegative_9 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have hCasesm : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have hInjectiveEq_13 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have hNle : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have hExpEq_41 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.realAux_2 := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast hNle v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp K.realAux_2 * Real.exp (z γ + K.realAux_2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.realAux_2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 hMatBd
  choose g hg using fun v => prodMulDistribHprod.2.1 α γ (N v) hNeA (hExpEq_41 v)
  obtain ⟨C, hDEqRange, hSLeUniv⟩ := liouvilleAux_29 K hK Z (K.mvPIffEval σ) (K.mvPIffEval σ) α γ a y N g
    (fun v => powNeZero (updateTop α γ (N v))) hloc hNeA hilAux hInjectiveEq_13 hNle hFilterGt hrp mulLeAdd.frame
    fun v => ⟨le_trans (hg v) hπ, mulLeAdd.add α γ (N v) hNeA hSubalgebraMemArith⟩
  obtain ⟨G, hRangeEqBy_4, hBGtStep⟩ := K.S.bGt.evalEqMap.step C hk2Aux hCasesm
  rw [hDEqRange] at hRangeEqBy_4
  have hOneBound_25 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.cardGt2.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hK.cardGt2.1)
    exact_mod_cast this
  have hDivPosEq_2 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have hDepGtEq := hM.of_prime hRangeEqBy_4 hDivPosEq_2
  have hX :
      2 * (K.k * A.D y + logAux_6 K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have hFacE := hK.valuePos_12
    have h1 : K.k * A.D y + logAux_6 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left hFilterGt.2.2 hValueEqZero_15.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have sqrtAux_22 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have memComplSingletonIff : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.powLeF (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.lamBinEntropy_2.2.2
      have hη := hK.levelLeOne
      have hμ := hK.valueNonneg_10
      have hPowEqPowPos_7 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at memComplSingletonIff
      nlinarith [mul_le_mul_of_nonneg_right sqrtAux_22 hFacE.le]
    rw [div_le_iff₀ hDivPosEq_2, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hk1' : (1 : ℝ) ≤ K.k := by exact_mod_cast hk1Aux
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.valueNonneg_10 hk1'
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono hDepGtEq hX fun P _ hP m hm hIsLocalRingEqIdeal => ?_
  have hq1Aux : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have diffExp : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hq1Aux.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have hExpEqBy_35 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := prodMulDistribHprod.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) hNeA hExpEqBy_35
  refine ⟨g', hg', ?_⟩
  have hy : K.ssrMvP Z (K.mvPIffEval σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.tiA 60) 100 1 :=
    hL.cardGt2 a y (K.tiA 60) 100 hFilterGt hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.psIdl) ≠ (N v : A.psIdl) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [hCasesm v]
  have hUnfoldEq_3 : localHeight (0 : A.psIdl) ≤ 3 * K.J := by
    have := hNodes_4 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.valuePos_3]
  have h0 := hSLeUniv 0 hUnfoldEq_3 (by simpa using hsN 0 le_rfl)
  have hAddNonneg :
      matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.psIdl)) (K.mvPIffEval σ) = K.mvPIffEval σ := by
    funext β l
    simp [matrixAux_31]
  rw [hAddNonneg] at h0
  have d0 := liouvilleAux_3 K hK Z _ _ _ _ _ _ _ 100 99 1 2 saturatedFam hy h0 (by norm_num) (by norm_num) hcc
  have A0A : dist y ((K.k : ℝ≥0)⁻¹ • C.fiber 0) ≤ 4 * K.tiA 60 := by
    refine distLeMul_26 hk1Aux he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hLogEqBy_29 : localHeight (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.psIdl) ≤ 3 * K.J := by
    have := hNodes_4 _ _ diffExp hu.le
    linarith [hK.valuePos_3]
  have hU := hSLeUniv _ hLogEqBy_29 (hsN _ (by positivity))
  have hgy := hL.carry Z (powNeZero (updateTop α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (mulLeAdd.add α γ _ hNeA hSubalgebraMemArith) hy
  have d1 := liouvilleAux_3 K hK Z _ _ _ _ _ _ _ 99 99 1 2 saturatedFam hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toGsGeo.sgAbsEq g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.fiber (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.psIdl)) ≤ 4 * K.tiA 60 := by
    refine distLeMul_26 hk1Aux he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have hnuCore : g' • (A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • y) = (A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.placeEq P.1 g' ((m : ℝ≥0) • y) 0 L2Pt.o).1]
    exact congrArg _ (A.toGsGeo.sgAbsEq g' _ y)
  have hstepA := (hBGtStep P.1 m).trans (coeffLeCard hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.psIdl) = ((P.1 : ℕ) : A.psIdl) ^ m := by push_cast; rfl
  have e1 := (distBound_98 P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have e3A := (distBound_98 P.1 m y _).trans (mul_le_mul_of_nonneg_left A0A (Nat.cast_nonneg m))
  rw [dist_comm] at e3A hstepA
  rw [hcast] at e1
  have hMulLeMulOfNonnegLeftEq_5 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have hme : 0 ≤ (m : ℝ) * K.tiA 60 := mul_nonneg (Nat.cast_nonneg m) (hK.valPos4 60).le
  rw [hnuCore]
  calc _ ≤ _ := dist_triangle4 _
        ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.fiber (((P.1 : ℕ) : A.psIdl) ^ m)))
        ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.fiber 0)) _
    _ ≤ m * (4 * K.tiA 60) + m * K.tiA 60 + m * (4 * K.tiA 60) := add_le_add (add_le_add e1 hstepA) e3A
    _ ≤ m * K.tiA 59 := by linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M60593 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace PrimesSupportMonomialCond_7
variable (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k)
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero5 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.grpPrimes ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 ℓ).subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero4 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.natNeEval2 ℓ).intE n = 0) :
    A.B.grpPrimes ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at top
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 ℓ).subE2, top]
  exact mul_eq_zero_of_right _ hn
/-- 改写后证明A.natNeEval2恒等式。 -/
theorem ioc3 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : IntStep y R) {n : A.X ℓ}
    (hn : (A.natNeEval2 ℓ).intE n = 0) :
    (A.natNeEval2 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.grpPrimes ℓ (y.step i) n := by
  rw [(A.natNeEval2 ℓ).grpOver2 y ((suppMonomialIff.2 hy).finFldRange one_pos) n hn]
  simp only [← A.B.realize_eq_pl]
  exact hy.stepEqIoc (fun S => A.B.grpPrimes ℓ S n) (subEqZero5 A ℓ n) (subEqZero4 A ℓ hn)
/-- 用外延性验证matZ恒等式。 -/
theorem matrixEq_728 (u : ℤ) (e : ℕ) : matZ A.F (PadicPure.ev u e) = monomialRow ((u : A.F), 1) e := by
  ext r i
  simp [monomialRow]
/-- 由整数约束推出属于Finset.Ioc。 -/
theorem iocEqRange3 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, f (E.sectionAt i) =
    ∑ e ∈ Finset.range (2 * E.sumR), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.sumR - i).toNat) (fun e => E.sumR - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data.sectionAt, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)
/-- 改写后证明属于Finset.range。 -/
theorem rangeEqSum2 : ∑ e ∈ Finset.range (2 * E.sumR), E.matZMod (e + 1) = E.sumR + ∑ v, (E.z v).mom1 := by
  have largeAux := E.addEqSum2 0
  have zero : FMS.rank (E.sections 0) = 0 := by rw [SMS.Sub.sId2 (E.sections 0) ⊥, FMS.rank_bot]
  rw [zero_add (2 * E.sumR)] at largeAux
  refine (Finset.sum_range_sub (fun e => FMS.rank (E.sections e)) _).trans ?_
  rw [zero, largeAux, A.mass, Finset.sum_add_distrib]
  simp [Data.sumR, add_comm]
/-- 逐点验证E.saturatedHull为零。 -/
theorem valEqZero243 (z : A.M.F) (R : ℕ) : (E.saturatedHull 0).matUnder 1 z R = 0 := by
  have e : E.saturatedHull 0 = SatF.const ⊥ := SatF.ext
      (funext fun e' => (E.bot3 e').trans (SatF.constEqBot2 e').symm)
  rw [e, SatF.matUnder, SatF.constE _ (by simp), SatF.constE3, subEqBot6, bot_inf_eq, FMS.rank_bot,
      FMS.rank_bot,
    mul_zero, sub_zero]
/-- 逐点验证E.saturatedHull恒等式。 -/
theorem topConstEq {z : A.M.F} {R : ℕ} (hz : IntStep z R) {e : ℕ} (he : 2 * E.sumR < e) :
    (E.saturatedHull e).matUnder 1 z R = z.mom1 := by
  have top : E.saturatedHull e = SatF.const ⊤ := SatF.ext
      (funext fun e' => (E.top5 he e').trans (SatF.constEqTop e').symm)
  rw [top, SatF.matUnder, SatF.constE _ (by simp), SatF.constE3, subEqTop, top_inf_eq, mulEqPr, sum7,
    Fin.sum_univ_eq_sum_range fun i => FMS.rank (z.step (R - i)), ← hz.addEqRange, FMS.mass,
        (add_sub_cancel_right)]
/-- 用外延性验证E.h恒等式。 -/
theorem massEqRange {z : A.M.F} {R : ℕ} (hz : IntStep z R) : (E.h A.mass).matUnder 1 z R =
    ∑ e ∈ Finset.range (2 * E.sumR), (E.saturatedHull (e + 1)).matUnder 1 z R - E.sumR * z.mom1 := by
  have ae : (fun a : ℝ => (E.saturatedHull (E.sectionAt a)).matUnder 1 z R - if a < 0 then z.mom1 else 0) =ᵐ[volume]
      fun a => (E.saturatedHull (E.sectionAt a)).matUnder 1 z R - if a ≤ 0 then z.mom1 else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, (if (i : ℝ) ≤ 0 then z.mom1 else 0) =
      E.sumR * z.mom1 := by
    have : (Finset.Ioc (-(E.sumR : ℤ)) E.sumR).filter (fun i : ℤ => (i : ℝ) ≤ 0) =
        Finset.Ioc (-(E.sumR : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [intEqIoc one_pos (r := E.sumR) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, iocEqRange3 A E fun e => (E.saturatedHull e).matUnder 1 z R]
  · simp only [div_one, one_mul, Data.sectionAt, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.sumR : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [topConstEq A E hz (by rw [Data.sectionAt]; omega), ite_eq_left (ha.trans (by simp)),
        sub_self]
  · have : (E.sumR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.sectionAt a = 0 by rw [Data.sectionAt]; omega, valEqZero243,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]
end PrimesSupportMonomialCond_7
open PrimesSupportMonomialCond_7 in
/-- 整理多项式得该结论。 -/
theorem finLab (h : PrimesSupportMonomialCond) : PrimesSupportMonomialCond_7 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have lab := E.oneInfty hoff.1
  rw [E.stepVarEq hoff] at lab
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.sumR)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [ioc3 A ℓ lab ((A.natNeEval2 ℓ).intgIdL _ 0).2.1]
  simp only [E.stepEqComapNe hoff, ← matrixEq_728]
  rw [iocEqRange3 A E fun e => A.B.grpPrimes ℓ ((E.sections e).map (matZ A.F (PadicPure.ev u e))) _,
      massEqRange A E hz, rangeToReal]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum,
    rangeEqSum2 A E]
  ring
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.BinFm RMA APF.SMS.Sub Arithmetic.AllDegreesForm
/-- 用外延性验证该结论。 -/
theorem matrixDet_13 : SupportMonomialStepCond_2 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : oneMat g = (s, 1) := by simp [hg, oneMat]
  have idx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    rw [Data.sectionAt, show ((E.sumR : ℝ) - j : ℝ) =
        ((E.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have suppIdeal := sm28.stepBd8 E.toData hk det (pt ▸ hs) ((E.sumR : ℝ) - j) (j + 1)
  rw [pt, E.stepVarEq hs, show E.saturatedFil.step ((E.sumR : ℝ) - j) =
      E.saturatedHull (j + 1) from congrArg E.saturatedHull idx] at suppIdeal
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sections (j + 1)).comap (symMat g (j + 1)) ≤ (E.saturatedHull (j + 1)).suppIdeal g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SMS.Sub.matEqS]; exact monotoneSetoid _ (E.leMonotoneLe le_rfl))
  have unit := (matNeZero2 det (j + 1)).isUnit
  have back : E.sections (j + 1) = ((E.sections (j + 1)).comap (symMat g (j + 1))).map
      (symMat g (j + 1)) := by
    rw [comapSmE (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comapEqV,
      Matrix.mul_nonsing_inv _ unit, comapIffVal4]
  refine back.le.trans (monoE _ ((low.trans suppIdeal).trans (subTopUniqueLe fun i => L2F.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesRelCond
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_324 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_387 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ :
        Unit => b := by
  ext x y
  simp [Matrix.mul_apply]
/-- 用外延性验证BinFm.monomialRow恒等式。 -/
theorem supportMonomialEqMatrix {R : Type} [CommRing R] (a : R) (e : ℕ) :
    BinFm.monomialRow (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • BinFm.coordA R e i := by
  ext x c
  simp [BinFm.monomialRow, BinFm.coordA, Matrix.sum_apply, Fin.val_inj]
/-- 逐点验证BinFm.piSp的上界。 -/
theorem supportMonomialBound_2 {K : Type} [Field K] {M : FMS.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit)
    (i : Fin e) :
    (BinFm.piSp V).map (BinFm.coordA K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (BinFm.iffEquiv V x).1 hx i
  convert hx' using 1
  funext k
  simp [arEqSum, BinFm.coordA, Fin.val_inj]
variable (A : SmMask) (ℓ : Nat.Primes)
/-- 改写后证明A.B.op的上界。 -/
theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl) {S S' : (A.natNeEval2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left
/-- 改写后证明A.B.op的上界。 -/
theorem grpOverBound_7 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.psIdl) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.realize ℓ S) ≤ (A.natNeEval2 ℓ).T.o := by
  refine (A.B.matrixSub_2 ℓ t S).trans ?_
  rw [← (A.natNeEval2 ℓ).subE2, ← A.B.realize_eq_pl]
  exact (A.B.realize ℓ).mono le_top
/-- 逐点验证V.map的上界。 -/
theorem matrixLeV (a : A.psIdl) (V : A.M.Sub Unit) :
    V.map (mvPolyFractionRing (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arAct A.M.W (mvPolyFractionRing (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [arEqSum]
  rw [e]
  exact V.1.smul_mem _ hx
end PrimesRelCond
open PrimesRelCond in
/-- 用外延性验证PrimesRelCond。 -/
theorem hsSub : ∀ (h : SupportMonomialStepCond_2), PrimesRelCond := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.rHBd ((s : A.F), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.realize ℓ ((E.rHBd ((s : A.F), 1)).step ((E.sumR : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.natNeEval2 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.psIdl := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.psIdl :=
      fun i => BinFm.coordA A.psIdl (j + 1) i * BinFm.symMat g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.realize ℓ (E.sections (j + 1))) ≤ A.B.realize ℓ (V i) := by
    intro i
    refine (A.B.matrixSub_2 ℓ _ _).trans ((A.B.realize ℓ).mono ((SMS.Sub.monoE _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map
        (algebraMap A.psIdl A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (BinFm.coordA A.psIdl (j + 1) i).map (algebraMap A.psIdl A.F) = BinFm.coordA A.F (j + 1) i := by
      ext x c
      simp [BinFm.coordA, apply_ite (algebraMap A.psIdl A.F)]
    have ht : mvPolyFractionRing (C i) * BinFm.symMat !![1, -(s : A.F); 0, 1] (j + 1) =
        BinFm.coordA A.F (j + 1) i := by
      rw [mvPolyFractionRing, Matrix.map_mul, hc, BinFm.mat35, Matrix.mul_assoc, ← BinFm.matE16, hg,
          BinFm.matEqOne3,
        Matrix.mul_one]
    rw [SMS.Sub.hIdL, ht]
    exact supportMonomialBound_2 _ i
  have htRank : matZ A.psIdl (PadicPure.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : BinFm.symMat !![1, -s; 0, 1] (j + 1) * BinFm.symMat g (j + 1) = 1 := by
      rw [← BinFm.matE16]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, BinFm.matEqOne3]
    have h0 : matZ A.psIdl (PadicPure.ev 0 (j + 1)) = BinFm.monomialRow ((0 : A.psIdl), 1) (j + 1) := by
      simpa [matZ] using BinFm.mat69 (Int.castRingHom A.psIdl) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc matZ A.psIdl (PadicPure.ev 0 (j + 1))
        = BinFm.monomialRow ((0 : A.psIdl), 1) (j + 1) * BinFm.symMat !![1, -s; 0, 1] (j + 1) * BinFm.symMat g
            (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = BinFm.monomialRow (-s, 1) (j + 1) * BinFm.symMat g (j + 1) := by
          rw [BinFm.mat38]
          simp
      _ = _ := by
          rw [supportMonomialEqMatrix, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrixEq_324]
  have key : (A.B.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.matrixAux_101, htRank]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.realize ℓ (E.sections (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.psIdl))
          (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((opSupSupEqRightLe A ℓ _ (coef i)).trans ((A.B.matrixSub_2 ℓ _ _).trans
        ((A.B.realize ℓ).mono ((matrixLeV A _ _).trans (L2F.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, matrixEq_387, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (opSupSupEqRightLe A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact grpOverBound_7 A ℓ _ _
  have e0 : (E.rHBd (0, 1)).step ((E.sumR : ℝ) - j) =
      (E.sections (j + 1)).map (matZ A.F (PadicPure.ev 0 (j + 1))) := by
    rw [RedEmptyLeft.stepEqAdd E.toData h₀ j]
    congr 1
    simpa [matZ] using (BinFm.mat69 (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j))) Y
      ≤ (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j)))
          ((A.B.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) +
        (A.natNeEval2 ℓ).T.rel ((A.B.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) Y :=
        MSys.relBd2 _ _ _ _
    _ = A.B.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := by
        rw [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le key, add_zero, e0]
        rfl
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace KposCeilNatCast
/-- 由线性关系推出幂恒等式。 -/
theorem powEqRange_2 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : A.F × A.F} (hp : E.saMvP p) :
    radius (E.rHBd p).negShift ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.sumR), FMS.rank (E.sections (e + 1)) -
        (2 * E.sumR + 1) * ∑ v, (E.z v).mom1 - E.sumR *
            (E.sumR + 1) * A.M.mass - (∑ v, (E.z v).mom1) ^ 2 := by
  have a := BinFm.Data.rangeEqSum E.toData hp.1
  have b := BinFm.Data.sum3 E.toData hp.1
  rw [BinFm.Data.stepVarEq E.toData hp] at a b
  have hm : totalRank (A.M.Sub Unit) = 1 := A.mass
  rw [L2F.pow3 hm, b]
  linarith
/-- 改写后证明radius恒等式。 -/
theorem sqrtSqValueNonnegEq (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p p' : A.F × A.F} (hp : E.saMvP p)
    (hp' : E.saMvP p') :
    radius (E.rHBd p).negShift = radius (E.rHBd p').negShift := by
  rw [← Real.sqrt_sq (valNN (E.rHBd p).negShift), ← Real.sqrt_sq (valNN (E.rHBd p').negShift),
    powEqRange_2 A E hp, powEqRange_2 A E hp']
end KposCeilNatCast
open KposCeilNatCast in
/-- 清分母后证明PrimesLogCond_5。 -/
theorem kposSupportMonomial (hclosedAux : PadicValIntENNReal.PrimesLogCond_4) (hOneEq_19 : PadicValIntENNReal.PrimesSupportMonomialCond_7) : PrimesLogCond_5 := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hCardLeR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  have hs0 : ∀ v, (0 : A.psIdl) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hAlgebraicClosureEq_2 : C.E.saMvP (0, 1) := by simpa using SubBigOperators.SupportMonomialCond_3.exMvPEval C hs0
  have powMemSubm_2 : A.IsFinGenerated (C.E.rHBd (0, 1)) := by
    simpa [SmMask.SaturatedFil.fiber] using SubBigOperators.SupportMonomialCond_3.fin C hs0
  have isIntegralAux_15 : BinFm.IntStep (C.E.rHBd (0, 1)) (k * R) := by
    simpa [SmMask.SaturatedFil.fiber] using SubBigOperators.SupportMonomialCond_3.mulGeVal C hs0
  refine ⟨PadicValIntENNReal.rangeToReal A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
      fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (hclosedAux A C.E hAlgebraicClosureEq_2 s).trans ?_
    have hD := A.valNonneg4 powMemSubm_2
    have diffExp : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [logAux_6, C.lab, hCardLeR, C.diteEqLeftConstEq]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) diffExp]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have vMemSubmodule_2 : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have hsuAux : ∀ v, (((q : ℕ) ^ m : ℕ) : A.psIdl) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hKposAux : C.E.saMvP ((u : A.F), 1) := by simpa [hu] using SubBigOperators.SupportMonomialCond_3.exMvPEval C hsuAux
  have e0 : C.fiber 0 = C.E.rHBd (0, 1) := by simp [SmMask.SaturatedFil.fiber]
  have e1 : C.fiber ((q : ℕ) ^ m) = C.E.rHBd ((u : A.F), 1) := by simp [SmMask.SaturatedFil.fiber, hu]
  obtain ⟨z', sr8, isIntegralAux, -, totalDegreeEqElim⟩ := A.suppLeDist powMemSubm_2 (BinFm.IntStep.exComputableCase isIntegralAux_15) ((k : ℝ≥0)⁻¹)
  have hSupportMonomialEqBy : BinFm.IntStep z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at isIntegralAux
  have G := hOneEq_19 A C.E q hAlgebraicClosureEq_2 vMemSubmodule_2.ne' hKposAux sr8 hSupportMonomialEqBy
  rw [hvu] at G
  push_cast at G
  have addBd2 := BinFm.addBd2 A.mass C.E.toData hk 1 (by simp) (by simpa using hAlgebraicClosureEq_2) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) hSupportMonomialEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at addBd2
  have hm : totalRank (A.M.Sub Unit) = 1 := A.mass
  have short := L2F.distBd2 hm z' ((k : ℝ≥0)⁻¹ • C.E.rHBd (0, 1))
  rw [L2F.eqNeSimpEq] at short
  have ContainsSpecialLinearPtsCond : 0 ≤ radius (C.E.rHBd (0, 1)).negShift := valNN _
  have hQ : radius (C.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (C.E.rHBd (0, 1)).negShift ≤
      (C.E.h A.mass).matUnder 1 z' (R + 1) - z'.mom1 * ∑ v, (C.E.z v).mom1 := by
    nlinarith [addBd2, mul_le_mul_of_nonneg_right (short.trans totalDegreeEqElim) ContainsSpecialLinearPtsCond]
  have hb : ((m : ℝ≥0) : ℝ) * ((radius (C.E.rHBd (0, 1)).negShift / k) ^ 2 - 2 *
      (radius (C.E.rHBd (0, 1)).negShift / k)) -
      2 * ((R : ℝ) + 1) * PadicValIntENNReal.rangeToReal A C.E q / k ≤
      (A.natNeEval2 q).b ((k : ℝ≥0)⁻¹ • C.E.rHBd ((u : A.F), 1)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • z')) := by
    have h := (A.natNeEval2 q).natAbsEqMul (k : ℝ≥0)⁻¹ 0 (C.E.rHBd ((u : A.F), 1)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • z'))
    rw [L2F.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * PadicValIntENNReal.rangeToReal A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hClosedBallMembership : radius ((k : ℝ≥0)⁻¹ • C.E.rHBd (0, 1)).negShift = radius (C.E.rHBd (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : radius ((k : ℝ≥0)⁻¹ • C.E.rHBd ((u : A.F), 1)).negShift = radius (C.E.rHBd (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, sqrtSqValueNonnegEq A C.E hKposAux hAlgebraicClosureEq_2, NNReal.coe_inv,
        NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : radius (C.E.rHBd (0, 1)).negShift / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := CastSeparable.rBd7 hm (Nat.cast_nonneg _) (suppMonomialIff.2 isIntegralAux_15)
    push_cast at h
    linarith
  have step := Arithmetic.E.PminBigOperators.WinWt.SubmPrimesCond.geodesicPt (A.natNeEval2 q) _ _ z' (m : ℝ≥0) _ _ hClosedBallMembership hX1 totalDegreeEqElim hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hinAux : (m : ℝ) ^ 2 * (8 * (radius (C.E.rHBd (0, 1)).negShift / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * PadicValIntENNReal.rangeToReal A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * PadicValIntENNReal.rangeToReal A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (radius (C.E.rHBd (0, 1)).negShift / k) + 4) ≤
        (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * PadicValIntENNReal.rangeToReal A C.E q / k) =
        4 * m * (R + 1) * PadicValIntENNReal.rangeToReal A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt hinAux]
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
end

/- P.M80518 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesMatrixCond_3
variable (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明A.B.realize恒等式。 -/
theorem subE2 : A.B.realize ℓ (⊤ : A.M.Sub ι) = (A.natNeEval2 ℓ).T.o.pow ι :=
  EvalNeZero.xEqY6 (A.B.isPurerank ℓ ⊤).1 EvalNeZero.card5 (A.B.isPurerank ℓ ⊤).1.2.1 (by
    rw [(A.B.isPurerank ℓ ⊤).2, EvalNeZero.card25, FMS.rankmass, A.mass, mul_one])
/-- 改写后证明A.B.realize恒等式。 -/
theorem subEqBot : A.B.realize ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalNeZero.xEqY6 EvalNeZero.subEqZero3 (A.B.isPurerank ℓ ⊥).1 bot_le
    (by rw [(A.B.isPurerank ℓ ⊥).2, EvalNeZero.subEqZero10, FMS.rank_bot])).symm
/-- 改写后证明交恒等式。 -/
theorem sms4 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.B.realize ℓ (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) =
        A.B.realize ℓ S ⊓ SMS.Sub.comap t ⊥ := by
  rw [A.B.realize_inf_comap, subEqBot]
omit [Fintype ι] [Fintype κ] in
/-- 用外延性验证mvPolyFractionRing恒等式。 -/
theorem matrixEq_108 (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 A.F) t) = matZ A.F t := by
  ext k i
  simp [mvPolyFractionRing, matZ]
/-- 逐步推得A.B.realize的上界。 -/
theorem grpOverBound_5 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.realize ℓ S).map t ≤ A.B.realize ℓ (S.map (matZ A.F t)) :=
  calc (A.B.realize ℓ S).map t = A.B.op ℓ (matZ (𝓞 A.F) t) (A.B.realize ℓ S) := (A.B.matrixAux_101 ℓ t _).symm
    _ ≤ A.B.realize ℓ (S.map (mvPolyFractionRing (matZ (𝓞 A.F) t))) := A.B.matrixSub_2 ℓ _ S
    _ = A.B.realize ℓ (S.map (matZ A.F t)) := by rw [matrixEq_108]
end PrimesMatrixCond_3
/-- 由subE2推出PrimesMatrixCond_3。 -/
theorem subEq_23 : PrimesMatrixCond_3 := fun A ℓ _ _ _ _ t S =>
  ⟨PrimesMatrixCond_3.subE2 A ℓ, PrimesMatrixCond_3.subEqBot A ℓ, PrimesMatrixCond_3.sms4 A ℓ t S,
      PrimesMatrixCond_3.grpOverBound_5 A ℓ t S⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end

/- P.M88198 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace MatrixCondCond_9
open SMS SMS.Sub Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
variable (A : SmMask) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 改写后证明A.B.op的上界。 -/
theorem opSupSupEqRightLe (t : Matrix κ ι A.psIdl) {X Y : (A.natNeEval2 ℓ).T.toSMS.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left
omit [Fintype ι] [Fintype μ] in
/-- 由Matrix.map_mul推出乘积恒等式。 -/
theorem mulEq_230 (s : Matrix μ κ A.psIdl) (t : Matrix κ ι A.psIdl) : mvPolyFractionRing (s * t) =
    mvPolyFractionRing s * mvPolyFractionRing t :=
  Matrix.map_mul (f := algebraMap A.psIdl A.F)
omit [Fintype ι] in
/-- 用外延性验证mvPolyFractionRing为一。 -/
theorem matrixEqOne_80 [DecidableEq ι] : mvPolyFractionRing (1 : Matrix ι ι A.psIdl) = 1 := by
  ext i j
  simp only [mvPolyFractionRing, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp
omit [Fintype ι] in
/-- 用外延性验证mvPolyFractionRing恒等式。 -/
theorem matrixEq_269 [DecidableEq ι] (c : A.psIdl) :
    mvPolyFractionRing (c • (1 : Matrix ι ι A.psIdl)) = (c : A.F) • (1 : Matrix ι ι A.F) := by
  ext i j
  simp only [mvPolyFractionRing, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp
omit [Fintype ι] [Fintype κ] in
/-- 用外延性验证mvPolyFractionRing恒等式。 -/
theorem matrixEq_108 (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 A.F) t) = matZ A.F t := by
  ext i j
  simp [mvPolyFractionRing, matZ]
/-- 由matrixAux_101推出A.B.op恒等式。 -/
theorem matrixEqX [DecidableEq ι] (X : (A.natNeEval2 ℓ).T.toSMS.Sub ι) :
    A.B.op ℓ (1 : Matrix ι ι A.psIdl) X = X := by
  have e := A.B.matrixAux_101 ℓ (1 : Matrix ι ι ℤ) X
  rwa [show matZ (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    SMS.Sub.matEqS] at e
/-- 逐步推得A.B.realize恒等式。 -/
theorem leAntisymmMulEqOneCommEq [DecidableEq ι] {t t' : Matrix ι ι A.psIdl} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.realize ℓ (S.map (mvPolyFractionRing t)) = A.B.op ℓ t (A.B.realize ℓ S) := by
  refine le_antisymm ?_ (A.B.matrixSub_2 ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.realize ℓ (S.map (mvPolyFractionRing t)) = A.B.op ℓ t
        (A.B.op ℓ t' (A.B.realize ℓ (S.map (mvPolyFractionRing t)))) := by
        rw [← A.B.op_mul, h', matrixEqX]
    _ ≤ A.B.op ℓ t (A.B.realize ℓ ((S.map (mvPolyFractionRing t)).map (mvPolyFractionRing t'))) :=
        opSupSupEqRightLe A ℓ t (A.B.matrixSub_2 ℓ t' _)
    _ = A.B.op ℓ t (A.B.realize ℓ S) := by
        rw [SMS.Sub.hIdL, ← mulEq_230, h, matrixEqOne_80, SMS.Sub.matEqS]
/-- 用外延性验证BinFm.linMat恒等式。 -/
theorem matrixMapApplyEq_2 (e : ℕ) : BinFm.linMat (1 : A.psIdl) 0 e =
    matZ (𝓞 A.F) (BinFm.linMat (1 : ℤ) 0 e) := by
  ext i j
  simp only [BinFm.linMat, matZ, Matrix.map_apply]
  split_ifs <;> simp
/-- 由matEqOne15推出所需的r存在。 -/
theorem mulEqOne_63 (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ,
    r * BinFm.linMat (1 : ℤ) 0 e = 1 :=
  BinFm.matEqOne15 isCoprime_one_left e
/-- 改写后证明A.B.realize恒等式。 -/
theorem arithAllDegreesFormEq (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.realize ℓ (Y.map (mvPolyFractionRing (BinFm.linMat (1 : A.psIdl) 0 e))) =
        (A.B.realize ℓ Y).map (BinFm.linMat (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := mulEqOne_63 e
  rw [matrixMapApplyEq_2, matrixEq_108]
  exact Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal.PrimesPadicValIntCond.grpOverEq_8 A ℓ hr Y
/-- 改写后证明所需的u存在。 -/
theorem evalEqEval (hM : IsCoprimeMatrixCond) {s Q : A.psIdl} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.psIdl) (w w' : Matrix (Fin e) (Fin e) A.psIdl),
      u' * u = 1 ∧ w' * w = 1 ∧ BinFm.linMat Q (-s) e = u' * (BinFm.linMat (1 : A.psIdl) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.psIdl s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]
/-- 改写后证明A.B.realize恒等式。 -/
theorem mulEqSubmSystemEq (hM : IsCoprimeMatrixCond) {s Q : A.psIdl} (hc : IsCoprime s Q) (e : ℕ)
    (S : A.M.Sub (Fin e)) :
    A.B.realize ℓ (S.map (mvPolyFractionRing (BinFm.linMat Q (-s) e))) =
        A.B.op ℓ (BinFm.linMat Q (-s) e) (A.B.realize ℓ S) := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := evalEqEval A hM hc e
  rw [hl, mulEq_230, mulEq_230, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL,
    leAntisymmMulEqOneCommEq A ℓ (mul_eq_one_comm.1 hu), arithAllDegreesFormEq, leAntisymmMulEqOneCommEq A ℓ hw,
    ← A.B.matrixAux_101, ← matrixMapApplyEq_2, ← A.B.op_mul, ← A.B.op_mul, Matrix.mul_assoc]
/-- 改写后证明A.B.grpPrimes恒等式。 -/
theorem mulEqSubmSystemEq_2 (hM : IsCoprimeMatrixCond) (hL : RelMatrixSubMixedEmbeddingData A.B) {q : Nat.Primes} {n : A.X q}
    (hn : A.B.MatrixCond_4 q n) {s Q : A.psIdl} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.grpPrimes q (S.map (mvPolyFractionRing (BinFm.linMat Q (-s) e))) n = A.B.grpPrimes q S n := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := evalEqEval A hM hc e
  obtain ⟨r, hr⟩ := mulEqOne_63 e
  rw [hl, mulEq_230, mulEq_230, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL,
    hL.hMulEq_2 q u' u _ n (mul_eq_one_comm.1 hu) hn, NumberFieldPrimesPlaceDegData.grpPrimes, arithAllDegreesFormEq,
    CSys.limEqInfCommEq hr (A.B.isPurerank q _).1 n.pt.2, ← NumberFieldPrimesPlaceDegData.grpPrimes,
        hL.hMulEq_2 q w w' S n hw hn]
omit [Fintype ι] in
/-- 用外延性验证matZ恒等式。 -/
theorem matrixEq_165 [DecidableEq ι] (c : ℤ) :
    matZ (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.psIdl) • (1 : Matrix ι ι A.psIdl) := by
  ext i j
  simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp
/-- 改写后证明S.map恒等式。 -/
theorem sEq_26 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.psIdl}
    {r : Matrix (Fin e) (Fin (e + 1)) A.psIdl} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.psIdl) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (mvPolyFractionRing l)).map (mvPolyFractionRing r) = S := by
  have hu : IsUnit ((((Q : A.psIdl) ^ e : A.psIdl) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [SMS.Sub.hIdL, ← mulEq_230, hr, matrixEq_269, SMS.Sub.smulSmulEq hu,
      SMS.Sub.matEqS]
/-- 改写后证明交恒等式。 -/
theorem smsEqBot {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.psIdl}
    {r : Matrix (Fin e) (Fin (e + 1)) A.psIdl}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.psIdl) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (mvPolyFractionRing l) ⊓ SMS.Sub.comap (mvPolyFractionRing r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.psIdl) ^ e : A.psIdl) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← SMS.Sub.comapSm2, SMS.Sub.comapEqV, ← mulEq_230, hr, matrixEq_269,
    SMS.Sub.comapSm6 hu, SMS.Sub.comapIffVal4, inf_bot_eq, SMS.Sub.subEqBot2]
/-- 改写后证明A.B.relGrpOver_4恒等式。 -/
theorem eNNRealEq_14 (hM : IsCoprimeMatrixCond) {s : A.psIdl} {Q : ℕ} (hQ : 0 < Q)
    (hc : IsCoprime s (Q : A.psIdl)) {e : ℕ}
    {r : Matrix (Fin e) (Fin (e + 1)) A.psIdl} (hr : r * BinFm.linMat (Q : A.psIdl) (-s) e = (Q : A.psIdl) ^ e • 1)
    (S : A.M.Sub (Fin e)) :
    A.B.relGrpOver_4 ℓ r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e))) =
      ENNReal.ofReal (padicValInt ℓ ((Q : ℤ) ^ e) * FMS.rank S) := by
  have hq : ((Q : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  have hk := PrimesMatrixCond_5.relEqReal14 A ℓ (1 : Matrix (Fin e) (Fin e) ℤ) S (subEq_23 A ℓ 1 S).2.2.1
    (Nat.cast_nonneg (padicValInt ℓ ((Q : ℤ) ^ e)))
  rw [SMS.Sub.matEqS, show matZ A.F (1 : Matrix (Fin e) (Fin e) ℤ) = 1 from
    Matrix.map_one _ Int.cast_zero Int.cast_one, SMS.Sub.matEqS] at hk
  rw [NumberFieldPrimesPlaceDegData.relGrpOver_4, sEq_26 A hQ hr, mulEqSubmSystemEq A ℓ hM hc, ← A.B.op_mul, hr,
    show ((Q : A.psIdl) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.psIdl) by
      push_cast; rfl, ← matrixEq_165, A.B.matrixAux_101,
    A.B.map_smul_eq_scale_padicValInt ℓ _ (A.B.isPurerank ℓ S).1.1 _ hq]
  exact hk
/-- 由Finset.range构造primesAux_6。 -/
def primesAux_6 (Q : ℕ) : Finset Nat.Primes := (Finset.range (Q + 1)).subtype Nat.Prime
/-- 由整数约束推出属于primesAux_6。 -/
theorem primesEqLog_2 {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    ∑ ℓ ∈ primesAux_6 Q, Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) = e * Real.log Q := by
  rw [← (hasInt ((Q : ℤ) ^ e)).unique (hasSum_sum_of_ne_finset_zero ?_)]
  · push_cast
    rw [abs_of_nonneg (by positivity), Real.log_pow]
  · intro ℓ hℓ
    have hlt : Q < (ℓ : ℕ) := by
      have h : ¬ (ℓ : ℕ) < Q + 1 := fun h => hℓ (Finset.mem_subtype.2 (Finset.mem_range.2 h))
      omega
    have hnd : ¬ ((ℓ : ℕ) : ℤ) ∣ (Q : ℤ) ^ e := by
      intro hd
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
      exact absurd (Nat.le_of_dvd hQ (ℓ.2.dvd_of_dvd_pow hd)) (by omega)
    rw [padicValInt.eq_zero_of_not_dvd hnd]
    simp
/-- 由整数约束推出localHeight的上界。 -/
theorem logBound_127 {s : A.psIdl} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) {e : ℕ} {x : A.psIdl}
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.psIdl) ^ (e - 1 - a)) : localHeight x ≤
        ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ hQ1Aux) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.psIdl) ^ (e - 1 - a) : A.psIdl) : A.F) =
          ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤
            (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
            push_cast
            exact mul_le_mul_of_nonneg_left ((house_pow _ a).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hs a)) (by positivity)
        _ = (Q : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  calc localHeight x = Real.log (max 1 (house (x : A.F))) := rfl
    _ ≤ Real.log ((Q : ℝ) ^ (e - 1)) := Real.log_le_log (by positivity) key
    _ = ((e - 1 : ℕ) : ℝ) * Real.log Q := Real.log_pow _ _
/-- 由monotone推出秩的上界。 -/
theorem cardBound_204 (S : A.M.Sub ι) : FMS.rank S ≤ Fintype.card ι := by
  have h := FMS.strictrank.monotone (le_top : S ≤ ⊤)
  rwa [FMS.rankmass, A.mass, mul_one] at h
end MatrixCondCond_9
open MatrixCondCond_9 in
/-- 由多项式不等式推出MatrixCondCond_9。 -/
theorem logMulNonneg : MatrixCondCond_9 := by
  intro hM hD A q n s Q e S himageA hn hQ hc hs hS
  obtain ⟨r, hr, hNormLeX⟩ := hD A.psIdl s (Q : A.psIdl) e
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hQ1Aux)
  obtain ⟨-, K⟩ := himageA.2 r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e))) _ (primesAux_6 Q)
    (SMS.GeneratedBy.map _ hS) hc0 fun k i => logBound_127 A hQ hs (hNormLeX k i)
  have hsum : ∑ ℓ ∈ primesAux_6 Q, Real.log ℓ *
      (A.B.relGrpOver_4 ℓ r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e)))).toReal =
          e * Real.log Q * FMS.rank S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.relGrpOver_4 ℓ r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * FMS.rank S := fun ℓ => by
      rw [eNNRealEq_14 A ℓ hM hQ hc hr, ENNReal.toReal_ofReal
          (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, primesEqLog_2 hQ]
  rw [smsEqBot A hQ hr, sEq_26 A hQ hr,
      (Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond.degEqEquivFin A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold degLog logFinrank_10
  rw [mulEqSubmSystemEq_2 A hM himageA.1 hn hc]
  have hlg := cardBound_204 A S
  rw [Fintype.card_fin] at hlg
  have hValueNonneg_53 := FMS.valNonneg5 S
  have hσ : 0 ≤ logFinrank_6 A.F := by unfold logFinrank_6; positivity
  have diffExp := Real.log_nonneg hQ1Aux
  have hmid : FMS.rank S * Real.log Q ≤ e * Real.log Q * FMS.rank S - FMS.rank S *
      (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
    rcases e with _ | e
    · have : FMS.rank S = 0 := le_antisymm (by simpa using hlg) hValueNonneg_53
      simp [this]
    · rw [Nat.add_sub_cancel]
      push_cast
      linarith
  have hσ' : FMS.rank S * logFinrank_6 A.F ≤ e * logFinrank_6 A.F := mul_le_mul_of_nonneg_right hlg hσ
  push_cast at K ⊢
  nlinarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 用外延性验证乘积恒等式。 -/
private theorem matrixEq_324 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]
/-- 用外延性验证乘积恒等式。 -/
private theorem matrixEq_387 {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ :
        Unit => d := by
  ext x y
  simp [Matrix.mul_apply]
/-- 用外延性验证BinFm.monomialRow恒等式。 -/
private theorem supportMonomialEqMatrix {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    BinFm.monomialRow (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • BinFm.coordA R e i := by
  ext x c
  simp [BinFm.monomialRow, BinFm.coordA, Matrix.sum_apply, Fin.val_inj]
/-- 逐点验证BinFm.piSp的上界。 -/
private theorem supportMonomialBound_2 {K : Type} [Field K] {M : FMS.{0} K} {e : ℕ}
    (V : Fin e → M.Sub Unit) (i : Fin e) :
    (BinFm.piSp V).map (BinFm.coordA K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (BinFm.iffEquiv V x).1 hx i
  convert hx' using 1
  funext k
  simp [arEqSum, BinFm.coordA, Fin.val_inj]
variable (A : SmMask) (ℓ : Nat.Primes)
/-- 改写后证明A.B.op的上界。 -/
private theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl)
    {S S' : (A.natNeEval2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left
/-- 改写后证明A.B.op的上界。 -/
private theorem grpOverBound_7 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.psIdl) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.realize ℓ S) ≤ (A.natNeEval2 ℓ).T.o := by
  refine (A.B.matrixSub_2 ℓ t S).trans ?_
  rw [← (A.natNeEval2 ℓ).subE2, ← A.B.realize_eq_pl]
  exact (A.B.realize ℓ).mono le_top
/-- 逐点验证V.map的上界。 -/
private theorem matrixLeV (c : A.psIdl) (V : A.M.Sub Unit) :
    V.map (mvPolyFractionRing (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arAct A.M.W (mvPolyFractionRing (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [arEqSum]
  rw [e]
  exact V.1.smul_mem _ hx
/-- 由A.B.matrixSub_2推出A.B.op的上界。 -/
private theorem matrixLeGrpOver (c : A.psIdl) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.realize ℓ V) ≤ A.B.realize ℓ V :=
  (A.B.matrixSub_2 ℓ _ _).trans ((A.B.realize ℓ).mono (matrixLeV A _ _))
/-- 用外延性验证A.B.op恒等式。 -/
private theorem matrixEqGrpOver_2 {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.psIdl)) (A.B.realize ℓ V) = A.B.realize ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.psIdl)) =
      matZ A.psIdl ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Matrix.of_apply]
    push_cast
    rfl
  have hvAux : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.matrixAux_101, A.B.map_smul_eq_scale_padicValInt ℓ _ (A.B.isPurerank ℓ V).1.1 _ hm0, hvAux, Nat.cast_zero,
    CSys.sId (A.B.isPurerank ℓ V).1.1]
/-- 逐步推得A.B.op恒等式。 -/
private theorem matrixEq_822 (c d : A.psIdl) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m)
    (h : (m : A.psIdl) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.realize ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.realize ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.realize ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.psIdl)) (A.B.realize ℓ V)) := by
            rw [matrixEqGrpOver_2 A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.psIdl))
        (A.B.realize ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.realize ℓ V) := by
      rw [← matrixEq_387, mul_comm, h]
/-- 用外延性验证PrimesStepCond_2。 -/
theorem subStep : PrimesStepCond_2 := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.psIdl := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with hZImpl
  set g : Matrix (Fin 2) (Fin 2) A.psIdl := !![1, (N v : A.psIdl); 0, 1] with hg
  set srMvP2 : Fin e → Matrix Unit (Fin e) A.psIdl := fun i => BinFm.coordA A.psIdl e i * BinFm.symMat g e with hCf
  have hG : C.E.sections e ≤ (BinFm.piSp fun j : Fin e => Z j).map
      (BinFm.symMat (matZ A.F (PrimesMass.exMvIdeal (N v))) e) := by
    have h0 : C.E.sections e ≤ (BinFm.piSp fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map
        (BinFm.symMat (C.E.g v) e) :=
      iInf_le (fun w => (BinFm.piSp fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map
          (BinFm.symMat (C.E.g w) e)) v
    rwa [C.E.cast v, C.exIsFac v, C.lab v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (srMvP2 i) (A.B.realize ℓ (C.E.sections e)) ≤ A.B.realize ℓ (Z i) := by
    intro i
    refine (A.B.matrixSub_2 ℓ _ _).trans ((A.B.realize ℓ).mono ((SMS.Sub.monoE _ hG).trans ?_))
    have hgn : matZ A.F (PrimesMass.exMvIdeal (N v)) * g.map (algebraMap A.psIdl A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, matZ, PrimesMass.exMvIdeal, Matrix.mul_apply,
          Fin.sum_univ_two]
    have hc : (BinFm.coordA A.psIdl e i).map (algebraMap A.psIdl A.F) = BinFm.coordA A.F e i := by
      ext x c
      simp [BinFm.coordA, apply_ite (algebraMap A.psIdl A.F)]
    have ht : mvPolyFractionRing (srMvP2 i) * BinFm.symMat (matZ A.F (PrimesMass.exMvIdeal (N v))) e =
        BinFm.coordA A.F e i := by
      rw [mvPolyFractionRing, Matrix.map_mul, hc, BinFm.mat35, Matrix.mul_assoc, ← BinFm.matE16, hgn,
          BinFm.matEqOne3,
        Matrix.mul_one]
    rw [SMS.Sub.hIdL, ht]
    exact supportMonomialBound_2 _ i
  have htRank : BinFm.monomialRow (s, (Q : A.psIdl)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.psIdl) ^ (e - 1 - i)) * srMvP2 i := by
    have h1 : BinFm.symMat !![1, -(N v : A.psIdl); 0, 1] e * BinFm.symMat g e = 1 := by
      rw [← BinFm.matE16]
      have : g * !![1, -(N v : A.psIdl); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, BinFm.matEqOne3]
    calc BinFm.monomialRow (s, (Q : A.psIdl)) e
        = BinFm.monomialRow (s, (Q : A.psIdl)) e * BinFm.symMat !![1, -(N v : A.psIdl); 0, 1] e * BinFm.symMat g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = BinFm.monomialRow (u, (Q : A.psIdl)) e * BinFm.symMat g e := by
          rw [BinFm.mat38]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [supportMonomialEqMatrix, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrixEq_324]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have hcmCore : ∀ i : ℕ, ((m ^ i : ℕ) : A.psIdl) * (u ^ i * (Q : A.psIdl) ^ (e - 1 - i)) =
      a ^ i * (b ^ i * (Q : A.psIdl) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [htRank]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.realize ℓ (C.E.sections e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.psIdl))
        (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))
  rw [A.B.op_mul]
  refine (opSupSupEqRightLe A ℓ _ (coef i)).trans ?_
  rw [matrixEq_822 A ℓ _ _ (hm' i) (hcmCore i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [matrixEq_387, A.B.op_mul]
    refine le_sup_of_le_left ((opSupSupEqRightLe A ℓ _ (matrixLeGrpOver A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j)
        (A.B.realize ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.psIdl) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, matrixEq_387, A.B.op_mul]
    exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M46014 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace NeTopOfTsumNeTopCardIoc
variable {A : SmMask} {k : ℕ}
/-- 改写后证明A.B.localReal不等。 -/
theorem topDistinct_3 (E : A.B.SuppDeg k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.localReal ℓ (PadicPure.ev 0 e) (E.sections e) ≠ ⊤ := by
  have sum := A.dg.summable (PadicPure.ev 0 e) (E.sections e) (E.submSys2 (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])
/-- 用反证法证明属于A.B.relReal2。 -/
theorem stepBoundAux_39 (frobFiber : PadicValIntENNReal.PrimesRelCond) (E : A.B.SuppDeg k) {s u : A.psIdl} {G : ℕ}
    (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.saMvP (0, 1)) (h1 : E.saMvP ((s : A.F), 1)) (ℓ : Nat.Primes)
    (W : Finset ℤ) :
    ∑ a ∈ W, A.B.relReal2 ℓ (u ^ G) ((E.rHBd (0, 1)).step a)
        ((E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      PadicValIntENNReal.rangeToReal A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.relReal2 ℓ (u ^ G) ((E.rHBd (0, 1)).step a)
    ((E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : BinFm.IntStep (E.rHBd (0, 1)) E.sumR := E.stepVarEq h0 ▸ E.oneInfty h0.1
  have hI1 : BinFm.IntStep (E.rHBd ((s : A.F), 1)) E.sumR := E.stepVarEq h1 ▸ E.oneInfty h1.1
  have hEBd2 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.sumR)).image (fun j : ℕ => (E.sumR : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.sumR : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.sumR : ℝ) := by exact_mod_cast h
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.rHBd ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.sumR : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, NumberFieldPrimesPlaceDegData.relReal2, e0, e1]
      rw [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.sumR : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.sumR - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.sumR : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, NumberFieldPrimesPlaceDegData.relReal2, e0]
      rw [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le (((A.B.realize ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have hinAux : ∀ j ∈ Finset.range (2 * E.sumR),
      f ((E.sumR : ℤ) - j) ≤ (A.B.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))).toReal := by
    intro j _
    have hstepA := frobFiber A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, NumberFieldPrimesPlaceDegData.relReal2]
    push_cast
    exact ENNReal.toReal_mono (topDistinct_3 E ℓ (j + 1)) hstepA
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.sumR), (A.B.localReal ℓ (PadicPure.ev 0 (j + 1))
        (E.sections (j + 1))).toReal :=
        Finset.sum_le_sum hinAux
    _ = PadicValIntENNReal.rangeToReal A E ℓ := rfl
/-- 由多项式不等式推出对数的上界。 -/
theorem logBd9 (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤
        logAux_6 2000 k R H := by
  have diffExp : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold logAux_6
  push_cast at diffExp hsq ⊢
  nlinarith [mul_nonneg hsq diffExp]
end NeTopOfTsumNeTopCardIoc
open NeTopOfTsumNeTopCardIoc in
/-- 由线性关系推出PrimesStepCond。 -/
theorem toRealZero (hclosedAux : PadicValIntENNReal.PrimesLogCond_4) (frobFiber : PadicValIntENNReal.PrimesRelCond) : PrimesStepCond := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.saMvP (0, 1) := by
    have h := SubBigOperators.SupportMonomialCond_3.exMvPEval C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.saMvP ((s : A.F), 1) := SubBigOperators.SupportMonomialCond_3.exMvPEval C hsN
  have hSummableEqBy : C.fiber 0 = C.E.rHBd (0, 1) := by simp [SmMask.SaturatedFil.fiber]
  have hCardLeR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  set inrEqSubm : ℝ := ∑ v, A.D (z v) - A.D (C.fiber 0) + logAux_6 2000 k R H with hBelowMemRange
  set f : ℤ → ℝ := fun a => A.B.indepCondNorm q (u ^ G) ((C.fiber 0).step a)
      ((C.fiber s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ inrEqSubm := by
    classical
    set S := (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := hclosedAux A C.E h0 S
    rw [hCardLeR, C.diteEqLeftConstEq] at hT
    simp only [C.lab] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            A.B.relReal2 ℓ (u ^ G) ((C.E.rHBd (0, 1)).step a)
            ((C.E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, NumberFieldPrimesPlaceDegData.indepCondNorm, Finset.mul_sum, SmMask.SaturatedFil.fiber, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * PadicValIntENNReal.rangeToReal A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (stepBoundAux_39 frobFiber C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, PadicValIntENNReal.rangeToReal A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ inrEqSubm := by
          rw [hBelowMemRange, hSummableEqBy]
          linarith [logBd9 k R H]
  have hNeA : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hNeA (f := fun a => (L : ℝ) * f a)
    (g := fun _ => inrEqSubm) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace CardUnitLogOne
/-- 改写后证明PadicPure.ev至多为一。 -/
theorem natAbsLeOne (e : ℕ) (k : Unit) (i : Fin e) : (PadicPure.ev 0 e k i).natAbs ≤ 1 := by
  rw [PadicPure.dep2]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']
end CardUnitLogOne
/-- 由线性关系推出SubDegCond_4。 -/
theorem arithAllDegreesForm_41 : ∀ (_ : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.MatrixSubCond), SubDegCond_4 := by
  intro comonAux A e S hS
  have h := comonAux A (PadicPure.ev 0 e) S 1 hS one_ne_zero (CardUnitLogOne.natAbsLeOne e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit,
      Fintype.card_fin] at h
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace NotIsCoprimeZeroZeroCeilIntCast
/-- 由E.submSys2推出A.B.toGsGeo.StepGen。 -/
theorem finAux_5 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 用反证法证明max至少为一。 -/
theorem oneLeMax2 {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h
/-- 由整数约束推出和式的上界。 -/
theorem matrixLeMax (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (monomialRow p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [monomialRow, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)
/-- 由整数约束推出和式恒等式。 -/
theorem addEqStepAux (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : ℤ × ℤ}
    (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.sections (j + 1)).map (matZ A.F (monomialRow p (j + 1))) =
      (E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j) := by
  have hidx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.sumR : ℝ) - j⌉ = (E.sumR : ℤ) - j := by
      rw [show (E.sumR : ℝ) - j = (((E.sumR : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapNe hp, hidx]
  exact congrArg (fun t => (E.sections (j + 1)).map t) (mat69 (Int.castRingHom A.F) p (j + 1))
end NotIsCoprimeZeroZeroCeilIntCast
open NotIsCoprimeZeroZeroCeilIntCast in
/-- 由线性关系推出该结论。 -/
theorem arithAllDegreesForm_35 : ∀ (_ : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.MatrixSubCond), IsCoprimeSupportMonomialCond := by
  intro comonAux A k E p j hcop hp hj
  have pos := oneLeMax2 hcop
  have K := comonAux A (monomialRow p (j + 1)) (E.sections (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (finAux_5 A E (j + 1)) (pow_ne_zero j (by omega)) (matrixLeMax p j)
  rw [addEqStepAux A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : lamBinEnt (j + 1 + 1) ≤ lamBinEnt (4 * E.sumR + 1) := monotone4 (by omega)
  have h₀ := valNonneg22 (4 * E.sumR + 1)
  have hK : addLeCard A (E.sections (j + 1)) (monomialRow p (j + 1)) ≤
      FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) * (j * ht p) + 2 * lamBinEnt
          (j + 1 + 1) := by
    unfold addLeCard
    rw [ht, addEqStepAux A E hp j]
    exact K
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace TopAddHasSumLe
open Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
/-- 改写后证明幂的上界。 -/
theorem natAbsLePow_2 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)
/-- 由整数约束推出BinFm.matA290的上界。 -/
theorem natAbsLePow_7 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (BinFm.matA290 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold BinFm.matA290
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := natAbsLePow_2 hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp
/-- 由整数约束推出BinFm.mat296的上界。 -/
theorem natAbsLePow_6 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (BinFm.mat296 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold BinFm.mat296
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := natAbsLePow_2 hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp
variable (A : SmMask) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
omit [Fintype ι] [Fintype μ] in
/-- 由Matrix.map_mul推出乘积恒等式。 -/
theorem mul45 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matZ A.F (s * t) =
    matZ A.F s * matZ A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)
omit [Fintype ι] [Fintype κ] in
/-- 用外延性验证matZ恒等式。 -/
theorem matrixEq_165 [DecidableEq ι] (q : ℤ) : matZ A.F (q • (1 : Matrix ι ι ℤ)) =
    (q : A.F) • 1 := by
  ext i j
  simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp
/-- 改写后证明S.map恒等式。 -/
theorem sEq_26 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (matZ A.F l)).map (matZ A.F t) = S := by
  rw [SMS.Sub.hIdL, ← mul45, h, matrixEq_165,
    SMS.Sub.smulSmulEq (Int.cast_ne_zero.2 hq).isUnit, SMS.Sub.matEqS]
/-- 改写后证明交恒等式。 -/
theorem smsEqBot [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (matZ A.F l) ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← SMS.Sub.comapSm2, SMS.Sub.comapEqV, ← mul45, h, matrixEq_165,
    SMS.Sub.comapSm6 (Int.cast_ne_zero.2 hq).isUnit, SMS.Sub.comapIffVal4, inf_bot_eq,
        SMS.Sub.subEqBot2]
/-- 改写后证明S.map的上界。 -/
theorem submSystemBound_13 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (matZ A.F l) ≤ SMS.Sub.comap (matZ A.F t - matZ A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [SMS.Sub.comapSmIff3, SMS.Sub.comapEqV, ← PrimesMatrixCond_7.subEq_48, ← mul45,
      Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show matZ A.F (0 : Matrix ι ι ℤ) =
        0 from Matrix.map_zero _ Int.cast_zero,
    SMS.Sub.comapEqTop]
  exact le_top
/-- 改写后证明秩的上界。 -/
theorem padicValIntLeToReal [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ}
    {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toGsGeo.StepGen (S.map (matZ A.F l))) :
    padicValInt ℓ q * FMS.rank S ≤ (A.B.localReal ℓ t (S.map (matZ A.F l))).toReal := by
  have hNeA : A.B.localReal ℓ t (S.map (matZ A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have hslCore : (S.map (matZ A.F l)).map (matZ A.F s) = S := by
    simpa using sEq_26 A one_ne_zero (by rw [hs, one_smul]) S
  have e := grpOver_4 subEq_23 A ℓ t (q • s) (S.map (matZ A.F l)) (submSystemBound_13 A h hs S)
  rw [e, matrixGrpOver subEq_23 A ℓ q s _ hq, hslCore] at hNeA ⊢
  rw [ENNReal.toReal_add (fun h' => hNeA (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg
/-- 由线性关系推出对数的上界。 -/
theorem logBound_265 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toGsGeo.StepGen (S.map (matZ A.F l))) :
    FMS.rank S * Real.log |(q : ℝ)| ≤ A.B.globalDefect t (S.map (matZ A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (A.B.localReal ℓ t (S.map (matZ A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((hasInt q).mul_left (FMS.rank S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (padicValIntLeToReal A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith
/-- 由线性关系推出乘积的上界。 -/
theorem mulBoundAux_180 (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith
/-- 由多项式不等式推出A.dg.deg的上界。 -/
theorem degBoundAux_7 (comonAux : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.MatrixSubCond) {e : ℕ}
    {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1)
    (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)}
    (hS : A.B.toGsGeo.StepGen S) :
    A.dg.deg (S.map (matZ A.F l)) ≤ A.dg.deg S - FMS.rank S * Real.log (c.natAbs : ℝ) + 2 * lamBinEnt
        (2 * e + 1) := by
  have hX : A.B.toGsGeo.StepGen (S.map (matZ A.F l)) := SMS.GeneratedBy.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := comonAux A t (S.map (matZ A.F l)) (c.natAbs ^ (e - 1)) hX
      (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [smsEqBot A hq h, sEq_26 A hq h, (degEqEquivFin A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := logBound_265 A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast] at T
  have hm := mulBoundAux_180 e (L := FMS.rank S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [SMS.Sub.sId2 S ⊥, FMS.rank_bot]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith
end TopAddHasSumLe
open TopAddHasSumLe in
/-- 由整数约束推出SubIsCoprimeCond。 -/
theorem arithAllDegreesForm_42 : ∀ (_ : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.MatrixSubCond), SubIsCoprimeCond := by
  intro comonAux A p e S hcop hS
  obtain ⟨s, hs⟩ := BinFm.matEqOne15 hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degBoundAux_7 A comonAux hc hs (BinFm.matEqPow6 _ _ e)
      (natAbsLePow_7 le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degBoundAux_7 A comonAux hc hs (BinFm.matEqPow3 _ _ e)
      (natAbsLePow_6 (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end
end
end
