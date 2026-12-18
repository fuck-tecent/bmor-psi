import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates4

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

/-! 从相依矩阵的一层提升到下一层，核对移位和坐标扩张所需的界。 -/

section -- P.M66824
open scoped NNReal BigOperators
open Matrix
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)
namespace CardCond_9
/-- 逐点验证 K r 的线性无关性。 -/ theorem linearIndependentAux_13 {K σ σ' 𝒜 ι : Type} [Field K] [Finite σ] [Fintype σ']
    [Finite 𝒜] [Finite ι] [DecidableEq ι] [DecidableEq σ'] (u : σ ⊕ σ' → 𝒜 → K)
    (M : Matrix σ' σ' K)
    (r : σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → K) (hu : LinearIndependent K u) (hM : M.det ≠ 0)
    (h1 : ∀ α l, r (.inl α) (.inl l) = u (.inl α) l) (h2 : ∀ α m, r (.inl α) (.inr m) = 0)
    (h3 : ∀ i β l, r (.inr (i, β)) (.inl l) = u (.inr β) l)
    (h4 : ∀ i β i' β', r (.inr (i, β)) (.inr (i', β')) = if i' = i then M β β' else 0) : LinearIndependent K r := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite 𝒜
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg
  have col : ∀ m, ∑ α, g α * r α m = 0 := fun m => by
    simpa using congrFun hg m
  have hinr : ∀ i β, g (.inr (i, β)) = 0 := by
    intro i
    have hvAux : (fun β => g (.inr (i, β))) ᵥ* M = 0 := by
      funext β'
      have e := col (.inr (i, β'))
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
      simp only [h2, h4, mul_zero, Finset.sum_const_zero, zero_add, mul_ite] at e
      simpa [Matrix.vecMul, dotProduct] using e
    intro β
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM hvAux) β
  have hinl : ∀ α, g (.inl α) = 0 := by
    have key := hu (Sum.elim (fun α => g (.inl α)) 0) ?_
    · intro α
      simpa using key (.inl α)
    funext l
    have e := col (.inl l)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
    simp only [h1, h3, hinr, zero_mul, Finset.sum_const_zero, add_zero] at e
    simpa [Fintype.sum_sum_type] using e
  rintro (α | ⟨i, β⟩)
  exacts [hinl α, hinr i β]
variable {R 𝒜 σ σ' ι : Type} [CommRing R] [Fintype 𝒜] [Fintype σ'] [DecidableEq ι]
/-- 用σ定义 inlInr_103。 -/ def inlInr_103 (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → R
  | .inl α, .inl l => w α l
  | .inl _, .inr _ => 0
  | .inr (_, β), .inl l => w' β l
  | .inr (i, β), .inr (i', β') => if i' = i then natDeg w' β (k β') else 0
/-- 给出 shift 的逐点定义。 -/ def shift (k : σ' → 𝒜 → ℤ) (i : ι) (v : 𝒜 ⊕ ι × σ' → ℤ) : 𝒜 → ℤ :=
  fun l => v (.inl l) + ∑ β, v (.inr (i, β)) * k β l
omit [DecidableEq ι] in
/-- 求出 natDeg u α (shift k i v) 的等价表达式。 -/ theorem shiftEqInl (u : σ → 𝒜 → R) (k : σ' → 𝒜 → ℤ) (i : ι) (α : σ) (v : 𝒜 ⊕ ι × σ' → ℤ) :
    natDeg u α (shift k i v) = ∑ l, u α l * (v (.inl l) : R) + ∑ β, (v (.inr (i, β)) : R) * natDeg u α (k β) := by
  simp only [natDeg, shift, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring
/-- 逐点验证TopBotCond的等式。 -/ theorem shiftGt_3 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ)
    (hk : ∀ α β, natDeg w α (k β) = 0) (i : ι) : TopBotCond (shift k i) (Sum.elim w w') fun α => inlInr_103 w w' k (Sum.map id (Prod.mk i) α) := by
  refine ⟨⟨fun v v' => ?_, fun u => ⟨Sum.elim u 0, ?_⟩⟩, ?_⟩
  · funext l
    simp only [shift, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext l
    simp [shift]
  · rintro (α | β) v
    · have hk' : ∀ β, natDeg (Sum.elim w w') (.inl α) (k β) = 0 := fun β => hk α β
      rw [shiftEqInl]
      simp only [hk', mul_zero, Finset.sum_const_zero, add_zero]
      simp [natDeg, Fintype.sum_sum_type, inlInr_103]
    · rw [shiftEqInl]
      simp [natDeg, Fintype.sum_sum_type, Fintype.sum_prod_type, inlInr_103, mul_comm]
/-- 分情况证明矩阵的等式。 -/ theorem matrixCondInlInr {A : SmMask} (P : A.PrA) [Finite σ] [Finite ι] [DecidableEq σ']
    (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (k : σ' → 𝒜 → ℤ) (hw : MatrixCond_2 P (Sum.elim w w'))
    (hu : IsUnit (P.2 (Matrix.of fun β β' => natDeg w' β (k β')).det)) : MatrixCond_2 P (inlInr_103 (ι := ι) w w' k) := by
  set f : A.psIdl →+* ResGeo.PFC P.1 := WittVector.constantCoeff.comp P.2 with hf
  have hdetAux : (Matrix.of fun β β' => f (natDeg w' β (k β'))).det ≠ 0 := by
    have e := f.map_det (Matrix.of fun β β' => natDeg w' β (k β'))
    have e' : f.mapMatrix (Matrix.of fun β β' => natDeg w' β (k β')) = Matrix.of fun β β' => f (natDeg w' β (k β')) := by
      ext β β'
      simp
    rw [e', hf] at e
    rw [← e]
    exact (hu.map WittVector.constantCoeff).ne_zero
  refine linearIndependentAux_13 (fun α l => (P.2 (Sum.elim w w' α l)).coeff 0) _ _ hw hdetAux
    (fun α l => rfl) (fun α m => ?_) (fun i β l => rfl) (fun i β i' β' => ?_)
  · simp [inlInr_103]
  · simp only [Matrix.of_apply, inlInr_103, hf, RingHom.comp_apply, WittVector.constantCoeff_apply]
    split_ifs <;> simp
variable {n : ℕ}
/-- 用σ定义 inlInr_93。 -/ def inlInr_93 (a : (σ ⊕ σ') × Fin n → ℝ≥0) (i : ι) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (.inl α, j)
  | (.inr (i', β), j) => if i' = i then a (.inr β, j) else 0
/-- 用σ定义 inlInr_108。 -/ def inlInr_108 (N : ℝ≥0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => N * a (.inl α, j)
  | (.inr _, _) => 0
/-- 逐步推得和式的比较关系。 -/ theorem inlInr_95 {A : SmMask} (S : SubRead A n) [Fintype σ] [DecidableEq σ] [DecidableEq σ']
    (hG : ArithAllDegreesFormCond_12) (N : ℕ) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (s : ℝ) (hs : ∑ x, (a x : ℝ) ≤ s) :
    valLtOne S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ^ 2 ≤ n * S.κ * (N * s ^ 2) := by
  refine (hG S _ _).1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg n.cast_nonneg S.hValueNonneg_3))
  set t : σ' → ℝ := fun β => ∑ j, (a (.inr β, j) : ℝ)
  have t0 : ∀ β, 0 ≤ t β := fun β => Finset.sum_nonneg fun j _ => (a _).2
  have tsum : ∑ β, t β ≤ s := by
    refine le_trans ?_ hs
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => (a _).2)
  have sq : ∑ β, t β ^ 2 ≤ s ^ 2 := by
    calc ∑ β, t β ^ 2 ≤ ∑ β, t β * ∑ β', t β' := Finset.sum_le_sum fun β _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun β' _ => t0 β') (Finset.mem_univ β)) (t0 β)
      _ = (∑ β, t β) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun β _ => t0 β) tsum 2
  have h1 : ∀ α j, ((∑ i : Fin N, inlInr_93 a i) (.inl α, j) : ℝ) - inlInr_108 (ι := Fin N) (N : ℝ≥0) a (.inl α, j) = 0 := by
    intro α j
    simp [Finset.sum_apply, inlInr_93, inlInr_108]
  have h2 : ∀ i β j, |((∑ i' : Fin N, inlInr_93 a i') (.inr (i, β), j) : ℝ) - inlInr_108 (ι := Fin N) (N : ℝ≥0) a (.inr (i, β), j)| = a (.inr β, j) := by
    intro i β j
    simp [Finset.sum_apply, inlInr_93, inlInr_108]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h1, h2, abs_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left sq N.cast_nonneg
/-- 化简后得到TopBotCond的等式。 -/ theorem elimGt_14 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    TopBotCond (fun (v : 𝒜 ⊕ ι × σ' → ℤ) l => v (.inl l)) w (inlInr_103 (ι := ι) w w' k ∘ Sum.inl) :=
  ⟨⟨fun _ _ => rfl, fun u => ⟨Sum.elim u 0, rfl⟩⟩, fun α v => by
    simp [natDeg, Fintype.sum_sum_type, inlInr_103]⟩
/-- 逐步推得 S.MatrixCondZModCond P Z w a y e' p'。 -/
theorem botAux (arithmeticElimInr_2 : Arithmetic.E.NeZeroSubmodCond_2) {A : SmMask} {n : ℕ} {S : SubRead A n} {P : A.PrA}
    {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl}
    {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e e' p p' : ℝ} (h : S.MatrixCondZModCond P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) : S.MatrixCondZModCond P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E (arithmeticElimInr_2 _ _ _ _ _ hE hp)).trans he⟩
set_option maxRecDepth 6000 in
/-- 清除分母后证明 100 ≤ L.ε 等条件。 -/ theorem topEqLam {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) :
    100 ≤ L.ε ∧ L.S.lamBinEnt ≤ L.h ∧ L.top = (L.U : ℝ) ^ 4 * L.h ∧ 0 ≤ L.h ∧
    (L.U : ℝ) ^ 14 * L.ε = (L.U : ℝ) ^ 9 * L.S.lam ∧ 25 * (n * L.S.κ) ≤ L.U * (L.S.lam : ℝ) ^ 2 ∧ 2 * L.J ^ 2 + (L.U : ℝ) ^ 14 * L.S.lamBinEntropy_2 ≤ L.μ₁ := by
  obtain ⟨⟨hU, hn0Aux, hnU⟩, ⟨hlam, -, real51⟩, -, hZeroLeLogHeight, ⟨hByEq_2, -, hJ2, -⟩, -,
    ⟨hsize, -, hH, hUx⟩⟩ := hL
  have U1Impl : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have U0A : (0 : ℝ) < L.U := by linarith
  have instIsUltrametricDistMat : 10 * (n : ℝ) ≤ L.U := by exact_mod_cast hnU
  have lamEqInl : (L.U : ℝ) ^ 6 ≤ L.S.lam := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hlam
  have primrecAux_3 : (100 : ℝ) * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 6 := by
    rw [pow_succ]; nlinarith [pow_pos U0A 5]
  have J0A : 0 ≤ L.J := by
    have : 0 ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) := mul_nonneg (by positivity) (by linarith)
    linarith
  have c0 := L.S.bGt.nonneg
  have hOneLeEq : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have hMap_41 := pow_pos U0A 5
  have submonoidAux_8 := pow_pos U0A 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LiftData.ε, le_div_iff₀ hMap_41]
    linarith
  · have hmgAux : L.S.lamBinEnt * (L.U : ℝ) ^ 3 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      have e1 : L.S.lamBinEnt ≤ 2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := by
        rw [SubRead.lamBinEnt]
        have : (L.S.ratFuncSubmodule : ℝ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 3 := pow_le_pow_right₀ hOneLeEq (by norm_num)
        nlinarith
      have e2 : (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have getAux_2 : (L.U : ℝ) ≤ L.S.lam := (le_self_pow₀ (by linarith) (by norm_num)).trans lamEqInl
      have e3A : (2 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by nlinarith
      have e4 : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
      have e5 : 0 ≤ L.S.lamBinEnt := by rw [SubRead.lamBinEnt]; positivity
      calc L.S.lamBinEnt * (L.U : ℝ) ^ 3 ≤ 2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) * (L.U : ℝ) ^ 60 := mul_le_mul e1 e2 submonoidAux_8.le (by positivity)
        _ = 2 * ((L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := by ring
        _ ≤ 2 * L.J := by linarith
        _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_right e3A J0A
    rw [LiftData.h, le_div_iff₀ submonoidAux_8]
    exact hmgAux
  · rw [LiftData.top, LiftData.h]
    field_simp
  · rw [LiftData.h]
    positivity
  · rw [LiftData.ε]
    field_simp
  · nlinarith
  · have szpiro_3 : (4 : ℝ) ≤ (L.U : ℝ) ^ 15 := by
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := (L.U : ℝ)) (n := 14) (by linarith), pow_succ (L.U : ℝ) 14]
    have e : (L.U : ℝ) ^ 15 = (L.U : ℝ) ^ 14 * L.U := pow_succ _ 14
    have hMap_56 := pow_pos U0A 14
    have NumFieldIsCMCond := sq_nonneg L.J
    have a1 : 4 * L.J ^ 2 ≤ L.μ₁ := (mul_le_mul_of_nonneg_right szpiro_3 NumFieldIsCMCond).trans hJ2
    rcases le_or_gt L.S.lamBinEntropy_2 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hMap_56.le h]
    · have a2 : 2 * ((L.U : ℝ) ^ 14 * L.S.lamBinEntropy_2) ≤ (L.U : ℝ) ^ 15 * L.S.lamBinEntropy_2 := by
        rw [e]
        nlinarith [mul_pos hMap_56 h]
      nlinarith
/-- 逐步推得指数函数的比较关系。 -/ theorem expBound_94 {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) {m : ℕ}
    (hm : m ≤ L.N + L.U ^ 15) : 2 * (m : ℝ) * Real.exp (n * L.S.real18 - L.x) ≤ L.π ∧ 2 * (m : ℝ) * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨⟨hU, -, -⟩, -, -, -, -, ⟨-, -, hπ, hValueNonneg_30, hN, -⟩, -⟩ := hL
  have U1Impl : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have submoduleMatrix : (1 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ L.N + (L.U : ℝ) ^ 15 := by exact_mod_cast hm
  have szpiro_3 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have hMap_41 : (4 : ℝ) ≤ (L.U : ℝ) ^ 5 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have hPowEqBy_312 : 4 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 20 := by
    rw [show (L.U : ℝ) ^ 20 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 5 by ring]
    nlinarith
  have key : 2 * (m : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have E := Real.exp_pos (n * L.S.real18 - L.x)
  have first : 2 * (m : ℝ) * Real.exp (n * L.S.real18 - L.x) ≤ L.π := (mul_le_mul_of_nonneg_right key E.le).trans hπ
  have e0 : Real.exp (-L.x) ≤ Real.exp (n * L.S.real18 - L.x) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hValueNonneg_30])
  exact ⟨first, (mul_le_mul_of_nonneg_left e0 (by positivity)).trans first⟩
/-- 构造满足指数函数条件的 g。 -/ theorem existsSubgroupEquivSubmod {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) (shift6 : SubmodFamCond)
    (unfoldLeTrans : Arithmetic.E.SubmodCond_30) {𝒜 σ' : Type} [Fintype 𝒜] [Fintype σ'] {N : ℕ}
    (z : 𝒜 → ℝ) (k : σ' → 𝒜 → ℤ) (Z : 𝒜 → sm16) (V : Fin N × σ' → sm16)
    (elimAux_171 : LocMes (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0) (hσ' : Fintype.card σ' ≤ L.U)
    (hk : ∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) (i : Fin N) : ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (shift k i) (Sum.elim Z V))
      (2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
  classical
  have hCardEqBy_63 : (Fintype.card σ' : ℝ) ≤ Real.exp L.x := by
    have : (Fintype.card σ' : ℝ) ≤ L.U := by exact_mod_cast hσ'
    linarith [hL.size.2.2.2, Real.add_one_le_exp L.x]
  refine (fun ⟨g, hg⟩ => ⟨g, unfoldLeTrans _ _ _ hg fun l v => v (.inl l)⟩)
    ((shift6 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x elimAux_171).2 (Set.range Sum.inl)
    (fun v => Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0) (fun α => ?_) (fun v α hα => ?_)
    (fun v hvAux α => ?_))
  · rcases α with l | m
    · intro v v' h
      exact Finset.sum_congr rfl fun β _ => by rw [h (.inr (i, β)) (by simp)]
    · intro v v' _
      rfl
  · rcases α with l | m
    · exact absurd ⟨l, rfl⟩ hα
    · rfl
  · rcases α with l | m
    · have hb : ∀ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * L.x) := by
        intro β
        have h1 : |(v (.inr (i, β)) : ℝ)| ≤ Real.exp L.x := hvAux _
        have h2 : |(k β l : ℝ)| ≤ Real.exp (z l) / Real.exp (3 * L.x) := (le_div_iff₀ (Real.exp_pos _)).2 (hk β l)
        have e3A : Real.exp (z l - 2 * L.x) = Real.exp L.x * (Real.exp (z l) / Real.exp (3 * L.x)) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          ring_nf
        rw [Int.cast_mul, abs_mul, e3A]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      calc |((Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0 (.inl l) : ℤ) : ℝ)|
          = |∑ β, ((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := by simp
        _ ≤ ∑ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β : σ', Real.exp (z l - 2 * L.x) := Finset.sum_le_sum fun β _ => hb β
        _ = Fintype.card σ' * Real.exp (z l - 2 * L.x) := by simp
        _ ≤ Real.exp L.x * Real.exp (z l - 2 * L.x) := mul_le_mul_of_nonneg_right hCardEqBy_63 (Real.exp_pos _).le
        _ = Real.exp (Sum.elim z (fun _ => L.x) (.inl l) - L.x) := by
          rw [← Real.exp_add]
          simp only [Sum.elim_inl]
          ring_nf
    · simp
/-- 改写后证明关于矩阵的断言。 -/ theorem elimInlInr (typCond_2 : TypCond_2) (lamAux_85 : SubmodDecCond) {A : SmMask} {n : ℕ} {S : SubRead A n}
    {P : A.PrA} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype σ'] [DecidableEq σ'] {N : ℕ} {Z : 𝒜 → sm16} (hZImpl : ∀ l, ResGeo.Loc (Z l))
    (V : Fin N × σ' → sm16) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (k : σ' → 𝒜 → ℤ)
    (hkerAux : ∀ α β, natDeg w α (k β) = 0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (y : A.M.F) (e p p' : ℝ)
    (i : Fin N) (g : sgEquiv) (hrep : S.MatrixCondZModCond P Z (Sum.elim w w') a y e p)
    (hu : IsUnit (P.2 (Matrix.of fun β β' => natDeg w' β (k β')).det))
    (hoff : saMvP (submodAux_21 g Z) (eNNRealId (shift k i) (Sum.elim Z V)) p') :
    S.MatrixCondZModCond P (Sum.elim Z V) (inlInr_103 w w' k) (inlInr_93 a i) (g • y) e (p - p') := by
  classical
  have hfr : MatrixCond_2 P (inlInr_103 (ι := Fin N) w w' k) := matrixCondInlInr P w w' k hrep.1 hu
  refine ⟨hfr, fun E hE => ?_⟩
  have hc := (lamAux_85 S P Z (Sum.elim w w') a y e p hP hrep).carry (Sum.elim Z V) (shift k i) _ g
    p' hZImpl hoff (shiftGt_3 w w' k hkerAux i)
  have hs := ((typCond_2 S P (inlInr_103 w w' k) E hP hfr hE.1).sub (Sum.map id (Prod.mk i))
    (inlInr_93 a i) a (Sum.map_injective.2 ⟨Function.injective_id, Prod.mk_right_injective i⟩)
    (fun β j => ?_) (fun x hx => ?_)).2
  · rw [hs]
    exact hc.2 E hE
  · rcases β with α | β
    · rfl
    · simp [inlInr_93]
  · rcases x with ⟨α | ⟨i', β⟩, j⟩
    · exact absurd ⟨.inl α, rfl⟩ hx
    · have : i' ≠ i := fun e => hx ⟨.inr β, by simp [e]⟩
      simp [inlInr_93, this]
/-- 逐步推得矩阵的比较关系。 -/ theorem inlInrInl_2 (typCond_2 : TypCond_2) (arithmeticElimInr_2 : Arithmetic.E.NeZeroSubmodCond_2) {A : SmMask} {n : ℕ}
    {S : SubRead A n} {P : A.PrA} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {N : ℕ}
    (Z : 𝒜 ⊕ Fin N × σ' → sm16) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (k : σ' → 𝒜 → ℤ)
    (a : (σ ⊕ σ') × Fin n → ℝ≥0) (x : A.M.F) (e δ p p' : ℝ)
    (hrep : S.MatrixCondZModCond P Z (inlInr_103 w w' k) (∑ i : Fin N, inlInr_93 a i) x e p)
    (hgd : valLtOne S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ≤ δ)
    (hp : p' ≤ p) : S.MatrixCondZModCond P Z (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) x (e + δ) p' := by
  refine ⟨hrep.1.comp Sum.inl Sum.inl_injective, fun E hE => ?_⟩
  have hEImpl := arithmeticElimInr_2 _ _ _ _ _ hE hp
  have bGt := typCond_2 S P (inlInr_103 (ι := Fin N) w w' k) E hP hrep.1 hE.1
  have hs : S.mvPEqEval (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) P E = S.mvPEqEval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E :=
    (bGt.sub (τ := σ) Sum.inl (inlInr_108 (N : ℝ≥0) a)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2))
      Sum.inl_injective (fun β j => by simp [inlInr_108]) fun x hx => ?_).2.symm
  · rw [hs]
    calc dist (A.reduceFil P x) (S.mvPEqEval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E)
        ≤ dist (A.reduceFil P x) (S.mvPEqEval (inlInr_103 w w' k) (∑ i, inlInr_93 a i) P E) + dist (S.mvPEqEval (inlInr_103 w w' k) (∑ i, inlInr_93 a i) P E)
            (S.mvPEqEval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E) := dist_triangle _ _ _
      _ ≤ e + δ := add_le_add (hrep.2 E hEImpl) (by rw [(bGt.metric _ _).1]; exact hgd)
  · rcases x with ⟨α | m, j⟩
    · exact absurd ⟨α, rfl⟩ hx
    · rfl
end CardCond_9
open CardCond_9 in
/-- 逐点验证条件 TypCondCardCondCond_3。 -/ theorem cardCond_10 : TypCondCardCondCond_3 := by
  intro parAux_21 fderivAux_19 typCond_2 lamAux_85 shift6 hclosedAux onePtD A n L hL 𝒜 σ _ _ _ _ σ' _ _ z w w' a k D c ep3 hσ'
    hkerAux hdetAux hDetEq_2 hk liftAux_39 Z hZImpl
  obtain ⟨y, hShift_5, hShift_7⟩ := liftAux_39 Z hZImpl
  obtain ⟨-, -, -, -, unfoldLeTrans, -, -, hShift_4, derivationDetLaw, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, arithmeticElimInr_2, -, arithmeticAux_377, -, -⟩ := Arithmetic.E.arithmeticElimInr
  obtain ⟨hε, hmgAux, htop, hh, hMulNonnegEq_2, hκ, hμ⟩ := topEqLam hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have htrAux : L.S.algIndepEqZero ≤ 1 := hL.low.2.2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L.U ^ 14 := ⟨_, rfl⟩
  have inlInr : 0 < N := hN ▸ pow_pos (by have := hL.arithmeticAllDegreesFormLe.1; omega) _
  have real33 : (N : ℝ) = (L.U : ℝ) ^ 14 := by rw [hN]; push_cast; ring
  choose mvPolyAux_205 hIndepEqMono_2 using hZImpl.1
  have submodSize_26 : ∀ l, DependsOn (Z l) ((Finset.univ.biUnion mvPolyAux_205 : Finset MAI) : Set MAI) := fun l =>
    (hIndepEqMono_2 l).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem mvPolyAux_205 (Finset.mem_univ l)))
  obtain ⟨V, I', disjointAux_23, hV⟩ := hShift_4 (τ := Fin N × σ') (Finset.univ.biUnion mvPolyAux_205) fun _ => L.x
  have elimAux_171 : LocMes (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0 := by
    have h := derivationDetLaw Z z 0 0 V 0 (fun _ => L.x) 0 _ I' hV disjointAux_23 (fun _ _ _ _ => rfl) submodSize_26 hZImpl
      (fun _ => le_rfl) (ResGeo.ExpDep.valEqZero26 fun ω ⟨β, hβ⟩ => by simp at hβ).le
    have e : (fun β ω => V β ω + (0 : Fin N × σ' → sm16) β ω) = V := by
      funext β ω
      simp
    rw [e] at h
    exact arithmeticAux_377 _ _ _ _ h (by simp)
  have hcard : Fintype.card (𝒜 ⊕ Fin N × σ') ≤ L.N + L.U ^ 15 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hN, pow_succ]
    exact Nat.add_le_add ep3.card (Nat.mul_le_mul_left _ hσ')
  obtain ⟨hExpBoundHcard, matrixAux_956⟩ := expBound_94 hL hcard
  have hfam := (shift6 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x elimAux_171).1 L.S
    (by rintro (l | m); exacts [ep3.facBd l, le_rfl])
  choose g hoff using existsSubgroupEquivSubmod hL shift6 unfoldLeTrans z k Z V elimAux_171 hσ' hk
  have hunit := (parAux_21 L.S).unit _ (L.J ^ 2) hdetAux hDetEq_2
  have hgood : L.S.EvalGtNcard (c * L.μ₁ + 2 * L.J ^ 2) fun P => MatrixCond_2 P (inlInr_103 (ι := Fin N) w w' k) ∧
      ∀ i, L.S.MatrixCondZModCond P (Sum.elim Z V) (inlInr_103 w w' k) (inlInr_93 a i) (g i • y) (c * L.ε)
        (100 * L.π - 2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
    refine (parAux_21 L.S).mono ((parAux_21 L.S).and hShift_7 hunit) le_rfl fun P hP ⟨hrep, hu⟩ =>
      ⟨matrixCondInlInr P w w' k hrep.1 hu, fun i => ?_⟩
    exact elimInlInr typCond_2 lamAux_85 hP hZImpl.1 V w w' k hkerAux a y _ _ _ i (g i) hrep hu (hoff i)
  have hAddEq_114 : ∀ i, A.FamInter L.ρ (D + c * L.h) (g i • y) := fun i =>
    ⟨hShift_5.1.valStrictBd _, TransIsLtOne.mapTopBot hShift_5.2.1 _, (A.actAbsEq _ hShift_5.1).trans_le hShift_5.2.2⟩
  have hUnivEqHcard : Fintype.card (Fin N) * L.ρ ≤ L.S.ratFuncSubmodule := by
    rw [Fintype.card_fin, hN]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hL.arithmeticAllDegreesFormLe.1; omega)
      (by norm_num))) hL.low.1
  have hstepA : D + c * L.h + L.S.lamBinEnt ≤ L.top := by
    have hc : (c : ℝ) ≤ L.U := by exact_mod_cast ep3.logLeRk
    have hU2Impl : 4 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 2 := by nlinarith
    have hPowEqPowLePowRight_110 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hc hh
    have h2 : 2 * ((L.U : ℝ) + 1) * L.h ≤ (L.U : ℝ) ^ 4 * L.h := mul_le_mul_of_nonneg_right (by linarith) hh
    have := ep3.ht
    rw [htop] at this ⊢
    nlinarith
  have hTopEqPosOfNeZero : 0 ≤ L.top := by rw [htop]; positivity
  have hDEqRange : ∑ _i : Fin N, (D + c * L.h + L.S.lamBinEnt) ≤ L.S.TrdegOverCondition := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, real33]
    have hPowEqPowLePowRight_20 : (L.U : ℝ) ^ 14 ≤ (L.U : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (L.U : ℝ) ^ 14 * (D + c * L.h + L.S.lamBinEnt) ≤ (L.U : ℝ) ^ 14 * L.top := mul_le_mul_of_nonneg_left hstepA (by positivity)
      _ ≤ (L.U : ℝ) ^ 16 * L.top := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_20 hTopEqPosOfNeZero
      _ ≤ L.S.TrdegOverCondition := hL.low.2.1
  obtain ⟨x, hElimInlInr, hElimInlInr_2⟩ := hclosedAux L.S (Sum.elim Z V) (inlInr_103 w w' k) (inlInr_93 a)
    (fun i => g i • y) L.ρ (fun _ => D + c * L.h) (fun _ => c * L.ε) _ _ hAddEq_114 hUnivEqHcard hDEqRange hgood
  have hgd : valLtOne L.S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ≤ N * (L.ε / 5) := by
    have h := inlInr_95 L.S fderivAux_19 N a L.U (by exact_mod_cast ep3.sum)
    have h0 : 0 ≤ valLtOne L.S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) := Real.sqrt_nonneg _
    have h1 : (n : ℝ) * L.S.κ * (N * (L.U : ℝ) ^ 2) ≤ (N * (L.ε / 5)) ^ 2 := by
      have e : (N * (L.ε / 5)) ^ 2 = (L.U : ℝ) ^ 18 * (L.S.lam : ℝ) ^ 2 / 25 := by
        rw [real33, mul_div_assoc', hMulNonnegEq_2]
        ring
      rw [e, real33]
      have hMap_42 : (0 : ℝ) ≤ (L.U : ℝ) ^ 16 := by positivity
      have U1Impl : (L.U : ℝ) ^ 17 ≤ (L.U : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hκ hMap_42, sq_nonneg (L.S.lam : ℝ)]
    nlinarith [h.trans h1, mul_pos (show (0 : ℝ) < N by exact_mod_cast inlInr)
      (show 0 < L.ε / 5 by linarith)]
  have spanUniv_33 : L.S.SmBd (Sum.elim Z V) (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q => a (.inl q.1, q.2)) x ((N : ℝ≥0) * (c * L.ε + L.S.algIndepEqZero + L.ε / 5))
      (90 * L.π) (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lamBinEntropy_2) := by
    refine (parAux_21 L.S).mono hElimInlInr_2 (by simp) fun P hP hrep => ?_
    have h := inlInrInl_2 typCond_2 arithmeticElimInr_2 hP _ w w' k a x _ _ _ (90 * L.π) hrep hgd
      (by linarith [matrixAux_956, hL.arithmeticOrder.1])
    refine botAux arithmeticElimInr_2 h (le_of_eq ?_) le_rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_natCast]
    ring
  have hD : A.D x ≤ ((N : ℝ≥0) : ℝ) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    have h1 : A.D x ≤ ∑ _i : Fin N, (D + c * L.h + L.S.lamBinEnt) := hElimInlInr.2.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [NNReal.coe_natCast]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    push_cast
    linarith
  have hCardEqBy_49 : L.S.FamA (Sum.elim Z V) L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := hfam P hP
    exact ⟨E, arithmeticElimInr_2 _ _ _ _ _ hE hExpBoundHcard⟩
  have hsum : ∑ q : σ × Fin n, (a (.inl q.1, q.2) : ℝ) ≤ L.U := by
    have := ep3.sum
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type] at this
    rw [Fintype.sum_prod_type]
    have h0 : 0 ≤ ∑ β : σ', ∑ j, (a (.inr β, j) : ℝ) := by positivity
    linarith
  obtain ⟨y', hElimInl, hElimInl_2⟩ := onePtD L hL (Sum.elim Z V) Z (fun v l => v (.inl l))
    (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl) w (fun q => a (.inl q.1, q.2)) x 1 (N : ℝ≥0)
    (D + ((c + 1 : ℕ) : ℝ) * L.h) (c * L.ε + L.S.algIndepEqZero + L.ε / 5)
    (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lamBinEntropy_2) (by exact_mod_cast inlInr) hElimInlInr.1 hD spanUniv_33 hCardEqBy_49 elimAux_171.1
    ((ResGeo.ExpDep.valEqZero26 fun ω ⟨α, h⟩ => h rfl).le.trans hL.arithmeticOrder.1.le)
    (elimGt_14 w w' k) ep3.card hsum
  have hErrBd : c * L.ε + L.S.algIndepEqZero + L.ε / 5 + L.ε / 2 ≤ ((c + 1 : ℕ) : ℝ) * L.ε := by
    push_cast
    linarith
  have hm : c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lamBinEntropy_2 ≤ ((c + 1 : ℕ) : ℝ) * L.μ₁ := by
    rw [real33]
    push_cast
    linarith
  exact ⟨y', hElimInl, (parAux_21 L.S).mono hElimInl_2 hm fun P _ h => botAux arithmeticElimInr_2 h hErrBd le_rfl⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M46663
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH dep3 DepCond_2)
open Arithmetic.G (InrD mat2)
namespace ToBlocksCond
/-- 选取 b₀ 使 G.InrD.submatId b₀ = l。 -/ private theorem existsDepSubmatrixEq {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : InrD dep, G.InrD.submatId b₀ = l ∧ G.InrD.matDep b₀ = 0 ∧ ∀ β : InrD dep, G.InrD.submatId β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl
/-- 分情况证明dep3的比较关系。 -/ private theorem depAux_47 {n o : ℕ} (ho : o < n) (i : ℕ) :
    (dep3 (n := n) o i : Fin n → ℝ≥0) = infA ⟨o, ho⟩ i := by
  funext j
  unfold dep3 infA
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]
variable {A : SmMask} {n : ℕ}
/-- 化简后得到 K.val (c + d) = K.val c + K.val d。 -/ private theorem addNeRat (K : RealDep A n) (c d : K.C → ℤ) : K.val (c + d) = K.val c + K.val d := by
  simp [RealDep.val, add_mul, Finset.sum_add_distrib]
/-- 化简后得到 K.val (0 : K.C → ℤ) = 0。 -/ private theorem valEqZero2 (K : RealDep A n) : K.val (0 : K.C → ℤ) = 0 := by
  simp [RealDep.val]
/-- 求出 K.val (Pi.single (∅ : K.C) m) 的等价表达式。 -/ private theorem singleEq_48 (K : RealDep A n) (m : ℤ) : K.val (Pi.single (∅ : K.C) m) = (m : A.psIdl) := by
  simp [RealDep.val, Pi.single_apply, K.hMonEqOne]
/-- 分情况证明左端表达式等于 matrixDep_4 K dep z'。 -/ private theorem matrixEqMatrixDep {ι : Type} [DecidableEq ι] (K : RealDep A n) {dep : ι → ℕ} {l : ι}
    {b₀ : InrD dep} (hb₀ : G.InrD.submatId b₀ = l) (huniq : ∀ β : InrD dep, G.InrD.submatId β = l → β = b₀)
    (z z' : ι → K.C → ℤ) (c : A.psIdl) (hoff : ∀ l', l' ≠ l → z' l' = z l')
    (hvalAux : K.val (z' l) = K.val (z l) + c) : matrixAux_31 (fun _ : Unit => ((b₀, false) : mat2 dep)) (fun _ => (b₀, true)) (fun _ => c)
      (matrixDep_4 K dep z) = matrixDep_4 K dep z' := by
  funext x x'
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [matrixAux_31, matrixDep_4, G.rkE]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp only [matrixAux_31, matrixDep_4, G.rkE, hb₀, hvalAux, Finset.univ_unique, Finset.sum_singleton, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hl : G.InrD.submatId β ≠ l := fun h => hβ (huniq β h)
      have hNeA : ((b₀, false) : mat2 dep) ≠ (β, false) := fun h => hβ (Prod.mk.inj h).1.symm
      simp [matrixAux_31, matrixDep_4, G.rkE, hNeA, hoff _ hl]
/-- 用线性估计证明 RLat.rel X Y ≤ 1。 -/ private theorem relLeOne (X Y : A.M.Sub Unit) : RLat.rel X Y ≤ 1 := by
  have mass : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have h₁ := CRL.leTopNonnegLe X
  have h₂ := CRL.padicNonneg (X ⊓ Y)
  rw [RLat.rel]
  linarith
/-- 给出 varLocalHeight (K.val c) 的上界。 -/ private theorem addBound_359 (house : NumFieldExpCond_2) (K : RealDep A n) (hN : K.LamLowDepData) (c : K.C → ℤ) (X : ℝ)
    (hX : ∀ I, 0 ≤ X - K.exMvPEval I) (hc : ∀ I, |(c I : ℝ)| ≤ Real.exp (X - K.exMvPEval I)) : varLocalHeight (K.val c) ≤ X + 2 * (K.J / K.Q) + 1 := by
  have isCoprimeIdeal_4 : 0 ≤ K.J / K.Q := div_nonneg hN.valuePos_3.le hN.starPos.le
  have hClBallMem : 0 ≤ X := by linarith [hX ∅, (hN.valueNonneg_291 ∅).1]
  have htermA : ∀ I, varLocalHeight ((c I : A.psIdl) * K.mon I) ≤ X + K.J / K.Q := fun I => by
    have h₁ := (house ((c I : ℤ) : A.psIdl) (K.mon I)).2.2.1
    have h₂ := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 (c I) (X - K.exMvPEval I) (hX I) (hc I)
    have h₃ := hN.field.2.2 I
    linarith
  have hsum := ((house (0 : A.psIdl) 0).2.2.2.2.2.2.2.2 (fun I => (c I : A.psIdl) * K.mon I)
    (X + K.J / K.Q) (add_nonneg hClBallMem isCoprimeIdeal_4) htermA).1
  have hcard : Real.log (Fintype.card K.C + 1) ≤ K.J / K.Q + 1 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hpowA : ((2 ^ K.r : ℕ) : ℝ) + 1 ≤ Real.exp (K.r + 1) := by
      push_cast
      have h1 : (1 : ℝ) ≤ 2 ^ K.r := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ K.r + 1 ≤ 2 ^ (K.r + 1) := by rw [pow_succ]; linarith
        _ ≤ Real.exp 1 ^ (K.r + 1) := pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp (K.r + 1) := by rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
    have := (Real.log_le_iff_le_exp (by positivity)).2 hpowA
    have hr := hN.field.2.1
    linarith
  simp only [RealDep.val]
  linarith
set_option maxRecDepth 6000 in
/-- 清除分母后证明 len ≤ 3 * K.erA 2 * K.J。 -/ private theorem lenLeMul {K : RealDep A n} (hN : K.LamLowDepData) {len G lieSubalgebraLieSpan r : ℝ}
    (hlen : len ≤ G * lieSubalgebraLieSpan * r) (hG0Aux : 0 ≤ G) (hGLeLam : G ≤ K.Q * K.lam) (hValueNonneg_92 : 0 ≤ lieSubalgebraLieSpan)
    (hlu : lieSubalgebraLieSpan ≤ K.realAux_2) (hr : r ≤ 1) : len ≤ 3 * K.erA 2 * K.J := by
  have hIdealEqBy := hN.valuePos_3
  have maxNonneg_9 : K.realAux_2 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [hN.logDetEqMax.2.1, hN.logDetEqMax.2.2.1]
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.erA 59 * K.J := by
    rw [RealDep.LamLowDepData.lamEq_4]
    have := (hN.powBd2 59).ne'
    field_simp
  have h₁ : G * lieSubalgebraLieSpan * r ≤ G * K.realAux_2 := by
    have := mul_le_mul_of_nonneg_left hlu hG0Aux
    have h0 : 0 ≤ G * lieSubalgebraLieSpan := mul_nonneg hG0Aux hValueNonneg_92
    nlinarith
  have h₂ : G * K.realAux_2 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul hGLeLam maxNonneg_9 (by linarith [hN.logDetEqMax.1]) (mul_nonneg hN.starPos.le hN.lamStrictBd.le)
  have h₃ := mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (i := 2) (j := 59) (by norm_num)) hIdealEqBy.le
  have h₄ := mul_pos (hN.valPos4 2) hIdealEqBy
  linarith
/-- 用线性估计证明 mid ≤ 5 * K.erA 5 * K.J。 -/ private theorem midLeMul {K : RealDep A n} (hN : K.LamLowDepData) {mid Lw rangeNatDegree_2 logDet hg lamBinEnt : ℝ}
    (hk : (1 : ℝ) ≤ K.k) (h0 : 0 ≤ mid) (hL : K.k * K.erA 4 ≤ Lw)
    (hAlgebraMapLeT : Lw * mid ≤ K.k * rangeNatDegree_2 - logDet + lamBinEnt) (hHL : K.k * (hg - 3 * K.erA 9 * K.lam * K.J) ≤ logDet)
    (hDx : rangeNatDegree_2 ≤ hg + K.erA 60 * K.lam * K.J) (hmgAux : lamBinEnt ≤ K.J) : mid ≤ 5 * K.erA 5 * K.J := by
  have hValueEqZero_15 : (0 : ℝ) < K.k := one_pos.trans_le hk
  have hIdealEqBy := hN.valuePos_3
  have hprodA : K.erA 4 * K.erA 5 = K.erA 9 * K.lam := RealDep.LamLowDepData.mulEqLam 4 5
  have hKBound_5 : K.J ≤ K.k * K.erA 9 * K.lam * K.J := by
    have h₂ : (1 : ℝ) ≤ K.k * K.erA 9 * K.lam := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
        (hN.oneBound_7 (by norm_num))) hN.lamBound_3
    exact le_mul_of_one_le_left hIdealEqBy.le h₂
  have relIndexAux_2 : (K.k : ℝ) * (K.erA 60 * K.lam * K.J) ≤ K.k * (K.erA 9 * K.lam * K.J) := by
    have h₁ := hN.powLeLeOneInvPosLe (i := 9) (j := 60) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.lamStrictBd.le) hIdealEqBy.le
    exact mul_le_mul_of_nonneg_left h₂ hValueEqZero_15.le
  have hValueEqZero_19 := mul_le_mul_of_nonneg_left hDx hValueEqZero_15.le
  have primeFactorsAux_7 : (K.k : ℝ) * K.erA 4 * mid ≤ Lw * mid := mul_le_mul_of_nonneg_right hL h0
  have key : (K.k : ℝ) * K.erA 4 * mid ≤ (K.k : ℝ) * K.erA 4 * (5 * K.erA 5 * K.J) := by
    have e : (K.k : ℝ) * K.erA 4 * (5 * K.erA 5 * K.J) = 5 * (K.k * K.erA 9 * K.lam * K.J) := by
      rw [show (K.k : ℝ) * K.erA 4 * (5 * K.erA 5 * K.J) = 5 * (K.k * (K.erA 4 * K.erA 5) * K.J) by
        ring, hprodA]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key (mul_pos hValueEqZero_15 (hN.valPos4 4))
/-- 清除分母后证明 hValEqEq_6 ≤ 3 * K.erA 2 * K.J。 -/ private theorem primrecSuccNonneg_7 {K : RealDep A n} (hN : K.LamLowDepData)
    {hValEqEq_6 shapeAux_4 shapeAux_3 shapeAux_2 shapeAux_5 G r₁ r₂ d₁ d₂ : ℝ} (t₁ : hValEqEq_6 ≤ shapeAux_4 + shapeAux_3) (t₂ : shapeAux_3 ≤ shapeAux_2 + shapeAux_5)
    (l₁ : shapeAux_4 ≤ G * r₁) (l₂ : shapeAux_5 ≤ G * r₂) (hmid : shapeAux_2 ≤ 5 * K.erA 5 * K.J)
    (hG : G ≤ K.Q * K.lam * (3 * K.J)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₁ : r₁ ≤ d₁)
    (hd₂ : r₂ ≤ d₂)
    (dA : d₁ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + (1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.erA 4) / K.lam) + 1 / (K.Q : ℝ) ^ 60))
    (dBImpl : d₂ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + 2 * (5 * K.erA 4) / K.lam + 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60)) : hValEqEq_6 ≤ 3 * K.erA 2 * K.J := by
  have hIdealEqBy := hN.valuePos_3
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.powBoundAux_20 (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.powBoundAux_20 (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hq4 := (hN.powBd2 4).ne'
  have hAlgNeZero := hN.lamStrictBd.ne'
  have hr₁' : 2 * (2 * K.erA 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [RealDep.LamLowDepData.lamEq_4]
    field_simp
    ring
  have hr₂' : 2 * (5 * K.erA 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [RealDep.LamLowDepData.lamEq_4]
    field_simp
    ring
  rw [hr₁'] at dA
  rw [hr₂'] at dBImpl
  have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
  have hsum : r₁ + r₂ ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by linarith
  have realAux_73 : 0 ≤ K.Q * K.lam * (3 * K.J) := by
    have := hN.starPos
    have := hN.lamStrictBd
    positivity
  have h₂ := mul_le_mul hG hsum (add_nonneg hr₁ hr₂) realAux_73
  have e : K.Q * K.lam * (3 * K.J) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.erA 3 * K.J := by
    rw [RealDep.LamLowDepData.lamEq_4]
    have := (hN.powBd2 3).ne'
    field_simp
    ring
  have hfin : 90 * K.erA 3 * K.J + 5 * K.erA 5 * K.J ≤ 3 * K.erA 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 2) (j := 3) (by norm_num)) hIdealEqBy.le
    have h₃ := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 2) (j := 5) (by norm_num)) hIdealEqBy.le
    have h₄ := mul_pos (hN.valPos4 2) hIdealEqBy
    linarith
  linarith
end ToBlocksCond
set_option maxRecDepth 6000 in
/-- 用反证法证明条件 DepCondLiouvilleCond_6。 -/ theorem varArithDep_8 : DepCondLiouvilleCond_6 := by
  intro house arithmeticCond liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_29 liouvilleAux_19 liouvilleAux_20 liouvilleAux_8 liouvilleAux_7 A n ι
    _ _ K dep τ a hN shape V z l u G₀ g b s hz hDepPos_3 hvAux hu depShape hgQImpl hG₁ hG₂ hs
  obtain ⟨b₀, hSigAux_3, hSigAux_4, hSigAux_5⟩ := ToBlocksCond.existsDepSubmatrixEq hDepPos_3
  have hsbAux : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [hSigAux_3]
    · have hFalseEq_2 : G.InrD.submatId β ≠ l := fun h => hβ (hSigAux_5 β h)
      simp [hβ, hFalseEq_2]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : InrD dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [hsbAux β]
    constructor
    · split_ifs <;> simp
    · simp
  have hInlEq_28 : DepCond_2 s (0 : InrD dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [hsbAux b₀]; simp)⟩
  have mk := arithmeticCond K hN
  obtain ⟨-, hframe⟩ := liouvilleAux_6 K
  have bGt := K.S.bGt
  obtain ⟨hFilterGt, hRep_4, hDx, -, -⟩ := V.rep s 0 hwk
  have hloc : ∀ α, APF.ResGeo.Loc (a.F α) := a.hElimGt.1
  have hQPos := hN.starPos
  have hIdealEqBy := hN.valuePos_3
  have hk2Aux : 2 ≤ K.k := by
    have h₁ := hN.nodes.1
    have h₂ := hN.powBoundAux_13 (i := 0) (j := 122) (by norm_num)
    simp at h₂
    omega
  have hkAux : 0 < K.k := by omega
  have hValueEqZero_15 : (0 : ℝ) < K.k := by exact_mod_cast hkAux
  have hExpEqNodes : (K.k : ℝ) ≤ Real.exp K.realAux_2 := hN.nodes.2.2.2.2.1
  have hRealEqBy_4 : K.realAux_2 ≤ K.J / (K.Q : ℝ) ^ 12 := by
    have := div_le_div_of_nonneg_left hIdealEqBy.le (hN.powBd2 12)
      (hN.relLe (i := 12) (j := 60) (by norm_num))
    linarith [hN.logDetEqMax.2.1, hN.logDetEqMax.2.2.1]
  have hsigAux : K.sig ≤ K.lam := by linarith [hN.lamLeSig.2, hN.lamStrictBd]
  have hSigPosEq := hN.sigPosAux
  have hGLeLam : (G₀ : ℝ) ≤ K.Q * K.lam := hG₁.trans (mul_le_mul hgQImpl hsigAux hSigPosEq.le hQPos.le)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hvAux (zero_dvd_iff.1 hu)
  have huG : u ^ G₀ ≠ 0 := pow_ne_zero _ hu0
  have hBGtEq_8 := bGt.len.le a.q (u ^ G₀)
  have hSubAux : ∀ X Y : A.M.Sub Unit, A.B.indepCondNorm a.q (u ^ G₀) X Y ≤ G₀ * logNorm u * RLat.rel X Y := by
    intro X Y
    rw [← depShape]
    exact (hBGtEq_8 X Y huG).2
  have hadm2 : ∀ z' : ι → K.C → ℤ, a.IntLog z' → ExpLogCond K a.q a.PrimrecConstCond 2 z' := fun z' h l' I =>
    (h l' I).trans (by gcongr; norm_num)
  have hValueNonneg_92 : 0 ≤ logNorm u := (house u 0).1
  have hCastPos : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have hValEqBy_5 : 3 * K.x ≤ a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ) := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    apply hvAux
    have h0 : z l = 0 := by
      funext I
      have h₁ := hz l I
      rw [← Real.exp_log (pow_pos hCastPos (a.PrimrecConstCond l)), Real.log_pow] at h₁
      exact hN.zEqZero_2 hlt (by norm_num) h₁
    rw [h0]
    exact ToBlocksCond.valEqZero2 K
  have hLogBoundEqPow : K.logBd (a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ)) ∅ = K.J / (K.Q : ℝ) ^ 12 := by
    rw [RealDep.logBd, if_pos hValEqBy_5, RealDep.exMvPEval, if_pos rfl, sub_zero]
  let toSubmodAux : Fin K.k → ι → K.C → ℤ := fun v => z + Pi.single l (Pi.single ∅ ((v : ℤ) + 1))
  let ValuationSubringRelativeInequality : Fin K.k → ℤ := fun v => (v : ℤ) + 1
  have inlInr : ∀ v, ValuationSubringRelativeInequality v ≠ 0 := fun v => by simp only [ValuationSubringRelativeInequality]; omega
  -- 按条件 elimNode 是否成立分支。
  by_cases elimNode : ∃ v, -K.val (z l) = ((ValuationSubringRelativeInequality v : ℤ) : A.psIdl)
  ·
    obtain ⟨v, hv'⟩ := elimNode
    have hval' : K.val (z l) = ((-(ValuationSubringRelativeInequality v) : ℤ) : A.psIdl) := by rw [Int.cast_neg, ← hv', neg_neg]
    have finsuppSingle_53 : logNorm u ≤ K.realAux_2 := by
      have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 hvAux hu
      have h₂ := (house (K.val (z l)) 0).2.1
      have h₃ := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 (-(ValuationSubringRelativeInequality v)) K.realAux_2 (by linarith [hN.logDetEqMax.1]) (by
        have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
        simp only [ValuationSubringRelativeInequality]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith)
      rw [hval'] at h₁ h₂
      linarith
    exact ToBlocksCond.lenLeMul hN (hSubAux _ _) (Nat.cast_nonneg G₀) hGLeLam hValueNonneg_92 finsuppSingle_53
      (ToBlocksCond.relLeOne _ _)
  simp only [not_exists] at elimNode
  have hzvImpl : ∀ v, ExpLogCond K a.q a.PrimrecConstCond 2 (toSubmodAux v) := by
    intro v l' I
    have h₁ := hz l' I
    have hq1Aux : (1 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' := one_le_pow₀ (by exact_mod_cast a.q.2.one_lt.le)
    have he1 : Real.exp K.realAux_2 ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 hRealEqBy_4
    have hB : (0 : ℝ) ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := (Real.exp_pos _).le
    have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
    have hsingle : |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| ≤
        ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' * Real.exp (K.logBd (a.PrimrecConstCond l' * Real.log ((a.q : ℕ) : ℝ)) I) := by
      by_cases hl' : l' = l
      · subst hl'
        by_cases hI : I = ∅
        · subst hI
          rw [hLogBoundEqPow]
          simp only [Pi.single_eq_same]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne hI, Int.cast_zero, abs_zero]
          positivity
      · rw [Pi.single_eq_of_ne hl', Pi.zero_apply, Int.cast_zero, abs_zero]
        positivity
    simp only [Nat.cast_one, one_mul] at h₁
    calc |((toSubmodAux v l' I : ℤ) : ℝ)| ≤ |((z l' I : ℤ) : ℝ)| +
          |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| := by
          simp only [toSubmodAux, Pi.add_apply]
          push_cast
          exact abs_add_le _ _
      _ ≤ 2 * (((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' * Real.exp (K.logBd (a.PrimrecConstCond l' * Real.log ((a.q : ℕ) : ℝ)) I)) := by
        linarith
  have hToSubmodEqAdd : ∀ v, K.val (toSubmodAux v l) = K.val (z l) + ((ValuationSubringRelativeInequality v : ℤ) : A.psIdl) := by
    intro v
    simp only [toSubmodAux, ValuationSubringRelativeInequality, Pi.add_apply, Pi.single_eq_same]
    rw [ToBlocksCond.addNeRat, ToBlocksCond.singleEq_48]
  have hpullImpl : ∀ v, saMvP (submodAux_21 (a.mv (toSubmodAux v)) a.F) (eNNRealId (matrixDep_3 K dep (toSubmodAux v)) a.F) K.π ∧
      TopBotCond (matrixDep_3 K dep (toSubmodAux v)) (K.mvPIffEval (mat2 dep))
        (matrixAux_31 (fun _ : Unit => ((b₀, false) : mat2 dep)) (fun _ => (b₀, true))
          (fun _ => ((ValuationSubringRelativeInequality v : ℤ) : A.psIdl)) (matrixDep_4 K dep z)) := by
    intro v
    refine ⟨a.submodMatrixDep _ (hzvImpl v), ?_⟩
    have hp := (hframe dep (toSubmodAux v) 0).2.2.2.1
    rw [(hframe dep 0 0).1, zero_add] at hp
    rwa [ToBlocksCond.matrixEqMatrixDep K hSigAux_3 hSigAux_5 z (toSubmodAux v) _ (fun l' hl' => by
      simp [toSubmodAux, Pi.single_eq_of_ne hl']) (hToSubmodEqAdd v)]
  have hilAux : SubMem (fun j : Fin n => G.wt dep s 0 (((b₀, false) : mat2 dep), j))
      (fun j : Fin n => G.wt dep s 0 (((b₀, true) : mat2 dep), j)) := by
    have ho : G.InrD.matDep b₀ < n := by rw [hSigAux_4]; exact hN.nStrictBound
    have e₁ : (fun j : Fin n => G.wt dep s 0 (((b₀, false) : mat2 dep), j)) = dep3 (G.InrD.matDep b₀) (0 + 1) := by
      funext j
      simp [G.wt, dep3, hSigAux_4, hsbAux]
    have e₀ : (fun j : Fin n => G.wt dep s 0 (((b₀, true) : mat2 dep), j)) = dep3 (G.InrD.matDep b₀) 0 := by
      funext j
      simp [G.wt, dep3, hSigAux_4]
    rw [e₁, e₀, ToBlocksCond.depAux_47 ho, ToBlocksCond.depAux_47 ho]
    exact leLtOrGe _ 0
  obtain ⟨C, hCD, hLiouvilleMatrix⟩ := liouvilleAux_29 K hN a.F (K.mvPIffEval (mat2 dep)) (matrixDep_4 K dep z) (b₀, false)
    (b₀, true) (G.wt dep s 0) (V.x s 0) ValuationSubringRelativeInequality (fun v => a.mv (toSubmodAux v)) (fun v => matrixDep_3 K dep (toSubmodAux v))
    hloc (by simp) hilAux (fun v w h => by simpa [ValuationSubringRelativeInequality, Fin.ext_iff] using h)
    (fun v => by
      have := v.2
      simp only [ValuationSubringRelativeInequality]
      rw [abs_of_nonneg (by positivity)]
      omega)
    hFilterGt hRep_4 (fun P => (hframe dep z z).2.2.2.2.1 P) hpullImpl
  have hUnfoldEq_3 : varLocalHeight (0 : A.psIdl) ≤ 3 * K.J := by
    have := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 0 0 le_rfl (by simp)
    simp only [Int.cast_zero] at this
    linarith
  have hShape_2 : ∀ v, (0 : A.psIdl) ≠ ((ValuationSubringRelativeInequality v : ℤ) : A.psIdl) := fun v h => by
    have h' : ((ValuationSubringRelativeInequality v : ℤ) : A.psIdl) = 0 := h.symm
    exact inlInr v (by exact_mod_cast h')
  have logAux_150 : 0 ≤ Real.log ((a.q : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hMulEqBy_89 : varLocalHeight (K.val (z l)) ≤ 3 * K.J := by
    have hX : ∀ I, 0 ≤ a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 - K.exMvPEval I :=
      fun I => by linarith [(hN.valueNonneg_291 I).2, hN.logDetEqMax.2.2.2.2.2, div_pos hIdealEqBy (hN.powBd2 12)]
    have hb := ToBlocksCond.addBound_359 house K hN (z l) _ hX (fun I => by
      have h₁ := hz l I
      simp only [Nat.cast_one, one_mul] at h₁
      rw [RealDep.logBd, if_pos hValEqBy_5] at h₁
      rwa [add_sub_assoc, Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hCastPos _)])
    have h₁ := (a.valuationBound l).2
    have h₂ : K.J / K.Q ≤ K.J / 100 := div_le_div_of_nonneg_left hIdealEqBy.le (by norm_num) hN.leTransOnePosLe
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J / K.Q := div_le_div_of_nonneg_left hIdealEqBy.le hQPos
        (by simpa using hN.relLe (i := 1) (j := 12) (by norm_num))
    have h₄ : (1 : ℝ) ≤ K.J / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      have := hN.hJBound
      have := hN.powLeF (i := 1) (j := 60) (by norm_num)
      nlinarith [hN.leTransOnePosLe]
    linarith
  have logNumField_4 : logNorm u ≤ 3 * K.J := by
    have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 hvAux hu
    have h₂ := (house (K.val (z l)) 0).2.1
    linarith
  have hAddZeroEq_3 := ToBlocksCond.matrixEqMatrixDep K hSigAux_3 hSigAux_5 z z 0 (fun _ _ => rfl) (by rw [add_zero])
  have hUpdateEq_3 := ToBlocksCond.matrixEqMatrixDep K hSigAux_3 hSigAux_5 z (Function.update z l 0) (-K.val (z l))
    (fun l' hl' => Function.update_of_ne hl' _ _) (by
      rw [Function.update_self, ToBlocksCond.valEqZero2, add_neg_cancel])
  have hlhs : varLocalHeight (-K.val (z l)) ≤ 3 * K.J := by
    rw [(house (K.val (z l)) 0).2.2.2.2.1]
    exact hMulEqBy_89
  have hFinrankEqGeDep := hLiouvilleMatrix 0 hUnfoldEq_3 hShape_2
  rw [hAddZeroEq_3] at hFinrankEqGeDep
  have hFrameGeDep := hLiouvilleMatrix (-K.val (z l)) hlhs elimNode
  rw [hUpdateEq_3] at hFrameGeDep
  have hcondImpl : ∀ β, s β ≤ (0 : InrD dep → ℝ≥0) β ∨ Function.update z l 0 (G.InrD.submatId β) = (0 : ι → K.C → ℤ) (G.InrD.submatId β) := by
    intro β
    by_cases hβ : G.InrD.submatId β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β]
      simp [hβ]
  have hDepEqBy_2 := liouvilleAux_9 K hN a.F (Function.update z l 0) 0 s 0 _ _ _ _ _ hcondImpl hFrameGeDep
  have rk := liouvilleAux_2 K hN a.F (matrixDep_4 K dep z)
  have finrankIntermediateField := liouvilleAux_2 K hN a.F (K.mvPIffEval (mat2 dep))
  have bMemV := liouvilleAux_2 K hN a.F (matrixDep_4 K dep 0)
  have hHframeEq := (hframe dep (-z) z).2.2.2.1
  rw [add_neg_cancel, (hframe dep 0 0).1] at hHframeEq
  have hback := rk.back (matrixDep_3 K dep z) (matrixDep_3 K dep (-z)) (K.mvPIffEval (mat2 dep)) (a.mv z) _ _ _ 98 _ hloc
    (a.submodMatrixDep z (hadm2 z hz)) ((hframe dep z z).2.2.1) hHframeEq hFinrankEqGeDep
  have hExpPosEq_2 : (K.k : ℝ) * (2 * K.erA 60) ≤ K.k * K.erA 50 := by
    have h₁ := hN.mulBoundAux_6 (i := 50) (j := 60) (by norm_num)
    have h₂ := hN.valPos4 60
    exact mul_le_mul_of_nonneg_left (by linarith) hValueEqZero_15.le
  have hMulEqBy_21 : (K.k : ℝ) * (2 * K.erA 60) ≤ K.k * K.erA 52 := by
    have h₁ := hN.mulBoundAux_6 (i := 52) (j := 60) (by norm_num)
    have h₂ := hN.valPos4 60
    exact mul_le_mul_of_nonneg_left (by linarith) hValueEqZero_15.le
  have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 := by
    have := hN.powBoundAux_13 (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hHL := liouvilleAux_19 a hN shape K.k s 0 ((a.mv z)⁻¹ • C.rHBd 0) hkAux hwk
    (finrankIntermediateField.mono _ _ _ _ _ _ _ _ hback hExpPosEq_2 (by norm_num) hAevalNeZero_4)
  rw [(mk.mv (a.mv z)⁻¹ (C.rHBd 0) hFinrankEqGeDep.1.1).1] at hHL
  have hce := hN.mulBoundAux_13
  obtain ⟨c, hc₁, hc₂, hAlgebraMapLeT⟩ := bGt.evalEqMap.level C a.q (-K.val (z l)) u G₀ (K.k * ⌈K.erA 4⌉₊)
    ((K.k : ℤ) * V.subMemL s 0 b - ((K.k * ⌈K.erA 4⌉₊ : ℕ) : ℤ)) hk2Aux (neg_ne_zero.2 hvAux)
    (dvd_neg.2 hu) inlInr elimNode (Nat.mul_pos hkAux hce.2.2.1)
  have hSLeMul_2 : ∑ v, A.D (a.mv (toSubmodAux v) • V.x s 0) = K.k * A.D (V.x s 0) := hCD
  simp only [hSLeMul_2] at hAlgebraMapLeT
  have hMaxEqLeTrans_3 : (K.k : ℤ) * V.subMemL s 0 b - (K.k : ℤ) * (⌈K.erA 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have hMaxEqLeTrans_4 : c ≤ (K.k : ℤ) * V.subMemL s 0 b := by
    push_cast at hc₂
    linarith
  have hLevelEqBy_2 : (K.k : ℝ) * (V.subMemL s 0 b : ℝ) - (K.k : ℝ) * (⌈K.erA 4⌉₊ : ℝ) < c := by
    exact_mod_cast hMaxEqLeTrans_3
  have hLevelEqBy : (c : ℝ) ≤ (K.k : ℝ) * (V.subMemL s 0 b : ℝ) := by exact_mod_cast hMaxEqLeTrans_4
  have hAevalEq_42 : -(⌈K.erA 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.subMemL s 0 b ∧ (c : ℝ) / K.k - V.subMemL s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.subMemL s 0 b = ((c : ℝ) - K.k * V.subMemL s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ hValueEqZero_15]
      linarith
    · rw [div_le_iff₀ hValueEqZero_15]
      linarith
  have hSubMembershipEqBy : |(c : ℝ) / K.k - V.subMemL s 0 b| ≤ 2 * K.erA 4 := by
    rw [abs_le]
    constructor <;> linarith [hAevalEq_42.1, hAevalEq_42.2, hce.2.1]
  have hw₁ := V.subA s 0 b
  have hw₂ := V.subA s 0 (b - g)
  have hSigEq : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - G₀ * K.k := by
    push_cast
    ring
  have hSigEqBy : |(((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.subMemL s 0 (b - g)| ≤ 5 * K.erA 4 := by
    have e : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - G₀ := by
      rw [hSigEq]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    have h4 := hN.oneBound_7 (i := 4) (by norm_num)
    constructor <;> linarith [hAevalEq_42.1, hAevalEq_42.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2, hce.2.1]
  have ts₁ := liouvilleAux_20 a hN shape K.k 2 z s 0 (C.rHBd 0) c (V.subMemL s 0 b) (2 * K.erA 4) hkAux hInlEq_28
    (rk.mono _ _ _ _ _ _ _ _ hFinrankEqGeDep hMulEqBy_21 (by norm_num) le_rfl) hSubMembershipEqBy
  have ts₂ := liouvilleAux_20 a hN shape K.k 2 0 s 0 (C.rHBd (-K.val (z l))) (c - (G₀ : ℤ) * (K.k : ℤ))
    (V.subMemL s 0 (b - g)) (5 * K.erA 4) hkAux hInlEq_28
    (bMemV.mono _ _ _ _ _ _ _ _ hDepEqBy_2 hMulEqBy_21 (by norm_num) le_rfl) hSigEqBy
  rw [hSigEq] at ts₂
  have hadm0 : a.IntLog 0 := fun l' I => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hShapeEq_2 := ((liouvilleAux_7 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, hInlEq_28⟩).1
  have hShapeEq := ((liouvilleAux_7 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨hadm0, hInlEq_28⟩).1
  have hPowEqBy_38 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.powBoundAux_13 (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  have dA := (liouvilleAux_8 a hN shape).2 _ _ _ _ _ _ _ hShapeEq_2 ts₁ hPowEqBy_38.1
  have dBImpl := (liouvilleAux_8 a hN shape).2 _ _ _ _ _ _ _ ts₂ hShapeEq hPowEqBy_38.2
  have hmid := ToBlocksCond.midLeMul hN (by exact_mod_cast hkAux) (hBGtEq_8 _ _ huG).1
    (by push_cast; exact mul_le_mul_of_nonneg_left hce.1 hValueEqZero_15.le) hAlgebraMapLeT hHL hDx
    hN.nodes.2.2.2.2.2.1
  have hLamEq_34 : (G₀ : ℝ) * logNorm u ≤ K.Q * K.lam * (3 * K.J) := mul_le_mul hGLeLam logNumField_4 hValueNonneg_92 (mul_nonneg hQPos.le hN.lamStrictBd.le)
  have hd₁ := RLat.relBd10 (V.val ⟨z, s, 0, b⟩) ((C.rHBd 0).step c)
  have hd₂ := RLat.relBd10 ((C.rHBd (-K.val (z l))).step ((c : ℝ) - G₀ * K.k))
    (V.val ⟨0, s, 0, b - g⟩)
  exact ToBlocksCond.primrecSuccNonneg_7 hN (bGt.len.triA _ _ _ _ _ huG) (bGt.len.triA _ _ _ _ _ huG)
    (hSubAux _ _) (hSubAux _ _) hmid hLamEq_34 (RLat.relNonneg _ _) (RLat.relNonneg _ _) hd₁ hd₂
    dA dBImpl
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M67090
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submodAux_21)
open APF APF.Ultralimits
open Arithmetic.G (InrD mat2)
section EqSelfIffTrueSqrtEqZeroTheory
variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 分情况证明积的比较关系。 -/ theorem minIsLt {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |cardEqT σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : min (x.2 : ℕ) (y.2 : ℕ) + 1 ≤ n := by have := x.2.isLt; omega
  have hm' : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hm
  unfold cardEqT
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm') hκ
  · simp
/-- 改写后证明左端表达式等于 ∑ α, ∑ j, ∑ k, f (α, j) (α, k)。 -/ theorem sumEq_152 (f : σ × Fin n → σ × Fin n → ℝ) :
    ∑ x, ∑ y, (if x.1 = y.1 then f x y else 0) = ∑ α, ∑ j, ∑ k, f (α, j) (α, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp
/-- 给出 singleLe S v v 的上界。 -/ theorem sumBound_26 (S : SubRead A n) (v : σ × Fin n → ℝ) :
    singleLe S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  calc singleLe S v v = ∑ x, ∑ y, v x * cardEqT σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        calc v x * cardEqT σ n S.κ x y * v y ≤ |v x * cardEqT σ n S.κ x y * v y| := le_abs_self _
          _ = |v x| * |cardEqT σ n S.κ x y| * |v y| := by rw [abs_mul, abs_mul]
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (minIsLt hκ x y) (abs_nonneg _))
                (abs_nonneg _)
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := sumEq_152 _
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
/-- 逐步推得 valLtOne S a b ≤ c。 -/ theorem cBound_8 (S : SubRead A n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : valLtOne S a b ≤ c := by
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg (Nat.cast_nonneg n) S.hValueNonneg_3
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 := Finset.sum_le_sum fun α _ =>
      pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) (hB α) 2
  unfold valLtOne
  calc √(singleLe S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x) ≤ √(c ^ 2) :=
        Real.sqrt_le_sqrt ((sumBound_26 S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))
    _ = c := Real.sqrt_sq hc
end EqSelfIffTrueSqrtEqZeroTheory
section Weights
variable {n : ℕ}
/-- 以 c 为上界。 -/ theorem sumLeC {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  calc ((Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card : ℝ) * c ≤ 1 * c := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hc
    _ = c := one_mul c
/-- 利用单调性证明 ∑ j, f j ≤ c + n。 -/ theorem sumLeAdd_2 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) := Finset.sum_le_sum fun j _ => hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact sumLeC hc o
/-- 给出 (dep3 o i j : ℝ) 的上界。 -/ theorem depLeAdd_3 (o i : ℕ) (j : Fin n) : (dep3 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold dep3
  split_ifs <;> simp
/-- 证明 ∑ j : Fin n, (dep3 o i j : ℝ) ≤ i + n。 -/ theorem depLeAdd (o i : ℕ) : ∑ j : Fin n, (dep3 o i j : ℝ) ≤ i + n :=
  sumLeAdd_2 (Nat.cast_nonneg i) o _ (depLeAdd_3 o i)
end Weights
section Laws
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
/-- 求出 ∑ x : mat2 dep, (if x.2 then M else 0) ^ 2 的等价表达式。 -/ theorem matrixEqCard_5 (M : ℝ) :
    ∑ x : mat2 dep, (if x.2 then M else 0) ^ 2 = Fintype.card (InrD dep) * M ^ 2 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool]
/-- 以 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam 为上界。 -/ theorem depLeLam_3 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) :
    valLtOne K.S (aevalEqCoeff K dep τ) (depAux_5 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine cBound_8 K.S _ _ (Sum.elim (fun _ => 0) fun x : mat2 dep => if x.2 then 0 else (n : ℝ)) ?_
    (by have := hN.lamStrictBd; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [aevalEqCoeff, depAux_5]
    · calc ∑ j, |(aevalEqCoeff K dep τ (.inr (β, false), j) : ℝ) - depAux_5 K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by simpa [aevalEqCoeff, depAux_5] using depLeAdd_3 (n := n) (G.InrD.matDep β) 0 j
        _ = _ := by simp
    · simp [aevalEqCoeff, depAux_5]
  · have hs : ∑ α : toLexA K dep, (Sum.elim (fun _ : DepMatrixCarrier K dep => (0 : ℝ)) (fun x : mat2 dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (InrD dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hs]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (InrD dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) := mul_le_mul hN.mulLeLam
            (mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg n) hN.addBoundPowPosLe 2) (by positivity) hQ.le)
            (by positivity) (by positivity)
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]
/-- 给出 (K.Q : ℝ) ^ 13 + K.Q + 1 的上界。 -/ theorem powBoundAux_272 (hN : K.LamLowDepData) : (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h := hN.powLeF (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h
  linarith [hN.leTransOnePosLe_2]
/-- 给出 K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 的上界。 -/
theorem depLeLam_2 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (pderivGt : RangeInclusionDepDepData K dep τ) :
    K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := powBoundAux_272 K hN
  have hq1Aux : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [hN.oneLeLam 13]
  have hgd : valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine cBound_8 K.S _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_ (by have := hN.lamStrictBd; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((top K τ (G.InrD.submatId β) - i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
          exact_mod_cast (Nat.sub_le _ _).trans (pderivGt.top_mem _).2.2.1
        calc ∑ j, |(aevalEqCoeff K dep τ (.inl (β, i), j) : ℝ) - (0 : toLexA K dep × Fin n → ℝ≥0) (.inl (β, i), j)|
              ≤ ∑ j : Fin n, (dep3 (G.InrD.matDep β) (top K τ (G.InrD.submatId β) - i) j : ℝ) := Finset.sum_le_sum fun j _ => by
                rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [aevalEqCoeff, rangeInclusionDep]
                split_ifs
                · exact le_rfl
                · simp
          _ ≤ ((top K τ (G.InrD.submatId β) - i : ℕ) : ℝ) + n := depLeAdd _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; linarith [hN.addBoundPowPosLe]
      · simp [aevalEqCoeff]
    · have hs : ∑ α : toLexA K dep, (Sum.elim (fun _ : DepMatrixCarrier K dep => (K.Q : ℝ) ^ 13 + K.Q + 1) (fun _ : mat2 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (InrD dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod] <;> ring
      rw [hs]
      have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
      have idealAux_67 : 0 ≤ (K.Q : ℝ) ^ 41 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (Fintype.card (InrD dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (2 * (K.Q : ℝ) ^ 13) * ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
            refine mul_le_mul hN.mulLeLam (mul_le_mul (mul_le_mul hc hq1Aux (by positivity) hQ.le) ?_
              (by positivity) (by positivity)) (by positivity) (by positivity)
            calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 := pow_le_pow_left₀ h0 hM 2
              _ = _ := by ring
        _ ≤ ((K.Q : ℝ) ^ 21 * K.lam / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 hN.leTransOnePosLe) idealAux_67]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ K.L * ((K.Q : ℝ) ^ 21 * K.lam / 2) := mul_le_mul_of_nonneg_left hgd hN.valuePos_8.le
    _ = (K.Q : ℝ) ^ 13 * K.L * ((K.Q : ℝ) ^ 8 * K.lam / 2) := by ring
    _ = _ := by rw [hN.powEq_14]; ring
/-- 给出 valLtOne K.S (polyMvP K dep τ ω) 0 的上界。 -/
theorem depLeLam_4 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (pderivGt : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0) :
    valLtOne K.S (polyMvP K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := powBoundAux_272 K hN
  refine cBound_8 K.S _ _ (fun x : mat2 dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0) ?_
    (by have := hN.lamStrictBd; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [polyMvP]
    · have hr : ((rangeInc K τ (G.InrD.submatId β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (pderivGt.ringHomMembership_2 (G.InrD.submatId β)).2.1
      calc ∑ j, |(polyMvP K dep τ ω ((β, true), j) : ℝ) - (0 : mat2 dep × Fin n → ℝ≥0) ((β, true), j)|
            ≤ ∑ j : Fin n, (dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j : ℝ) := Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [polyMvP]
              split_ifs
              · exact le_rfl
              · simp
        _ ≤ ((rangeInc K τ (G.InrD.submatId β) : ℕ) : ℝ) + n := depLeAdd _ _
        _ ≤ _ := by simp only [if_true]; linarith [hN.addBoundPowPosLe]
  · rw [matrixEqCard_5]
    have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
    have pointsAux_14 : 0 ≤ (K.Q : ℝ) ^ 28 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (InrD dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
          refine mul_le_mul hN.mulLeLam (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 := pow_le_pow_left₀ h0 hM 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.lam) ^ 2 := by nlinarith [pointsAux_14]
/-- 以 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam 为上界。 -/
theorem depLeLam_5 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (pderivGt : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0) (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    valLtOne K.S (polyMvP K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.InrD.submatId β)) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine cBound_8 K.S _ _ (fun x : mat2 dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := hN.lamStrictBd; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [polyMvP, G.wt]
    · refine sumLeAdd_2 (by norm_num) (G.InrD.matDep β) _ fun j => ?_
      simp only [polyMvP, G.wt, Pi.smul_apply, smul_eq_mul, if_true]
      by_cases hτ : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
      · obtain ⟨-, -, h1, h2⟩ := pderivGt.ringHomMembership_2 (G.InrD.submatId β)
        by_cases hj : (j : ℕ) = G.InrD.matDep β
        · simp only [hτ, hj, dep3, if_true]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, dep3, if_true, if_false, mul_zero]
          split_ifs <;> simp
      · have h0 : ω (G.InrD.submatId β) = 0 := (hω _).resolve_left hτ
        rw [if_neg hτ, h0]
        split_ifs <;> norm_num
  · rw [matrixEqCard_5]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [hN.addBoundPowPosLe, hN.leTransOnePosLe]
    calc n * K.S.κ * (Fintype.card (InrD dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * (K.Q : ℝ) ^ 2)) := by
          refine mul_le_mul hN.mulLeLam (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc (2 + (n : ℝ)) ^ 2 ≤ (11 / 10 * (K.Q : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hn2 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]
/-- 分情况证明G.wt的比较关系。 -/ theorem depEqMatrixDep {s t : InrD dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : InrD dep) (b : Bool)
    (j : Fin n) : (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.InrD.matDep β then 1 else 0 := by
  unfold G.wt
  dsimp only
  split_ifs <;> simp [(hst β).1, (hst β).2]
/-- 分情况证明和式的比较关系。 -/ theorem depLeLam (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (N : ℕ) (s t : InrD dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) : valLtOne K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hcard : ∑ _x : mat2 dep, (1 : ℝ) = 2 * Fintype.card (InrD dep) := by
    simp [Fintype.card_prod] <;> ring
  constructor
  · refine cBound_8 K.S _ _ (fun _ : mat2 dep => (N : ℝ)) ?_ (by have := hN.lamStrictBd; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : mat2 dep × Fin n → ℝ≥0) ((β, b), j)|
            ≤ ∑ j : Fin n, if (j : ℕ) = G.InrD.matDep β then (N : ℝ) else 0 := Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
              calc (N : ℝ) * (G.wt dep s t ((β, b), j) : ℝ) ≤ N * (if (j : ℕ) = G.InrD.matDep β then 1 else 0) :=
                    mul_le_mul_of_nonneg_left (depEqMatrixDep dep hst β b j) (Nat.cast_nonneg N)
                _ = _ := by split_ifs <;> simp
        _ ≤ N := sumLeC (Nat.cast_nonneg N) _
    · have hs : ∑ _x : mat2 dep, (N : ℝ) ^ 2 = 2 * Fintype.card (InrD dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hs]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (2 * Fintype.card (InrD dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) := mul_le_mul hN.mulLeLam (by gcongr) (by positivity) (by positivity)
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.lam)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ) = ∑ α : mat2 dep, ∑ j : Fin n, (G.wt dep s t (α, j) : ℝ) := Fintype.sum_prod_type _
      _ ≤ ∑ _α : mat2 dep, (1 : ℝ) := Finset.sum_le_sum fun α _ =>
          (Finset.sum_le_sum fun j _ => depEqMatrixDep dep hst α.1 α.2 j).trans (sumLeC zero_le_one _)
      _ = 2 * Fintype.card (InrD dep) := hcard
      _ ≤ 2 * K.Q := by linarith
end Laws
/-- 由 hLtAux_13 推出 DepCondHeightTransferCond_5。 -/ theorem depPderivGt : DepCondHeightTransferCond_5 := by
  intro _ hLtAux_13 A n ι _ _ K dep τ hN hS
  have pderivGt := hLtAux_13 K dep τ hN hS
  exact ⟨depLeLam_3 K dep τ hN hS, depLeLam_2 K dep τ hN hS pderivGt, depLeLam_4 K dep τ hN hS pderivGt,
    depLeLam_5 K dep τ hN hS pderivGt, fun N s t hst => depLeLam K dep τ hN hS N s t hst⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M03305
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)
/-- 化简后得到 saMvP Z Z 0。 -/ private theorem arithmeticAllDegreesForm_14 {𝒜 : Type} (Z : 𝒜 → sm16) : saMvP Z Z 0 := by
  simp [saMvP, ResGeo.eventProb]
/-- 逐点验证TopBotCond的等式。 -/ private theorem rowGt_2 {A : SmMask} {n : ℕ} (K : RealDep A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) :
    TopBotCond (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (IntMetricSpaceMulActionDepClass.int α))
      (fun _ : Unit => K.mvPIffEval σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [natDeg, RealDep.mvPIffEval, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp
/-- 构造满足矩阵条件的 y。 -/ private theorem pderivEqEval3 (typCond_2 : TypCond_2) (lamAux_85 : SubmodDecCond) (lamAux_84 : DepMatrixDepCond) {A : SmMask}
    {n : ℕ} {K : RealDep A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ]
    (Z : σ × K.C → sm16) (z : σ → ℝ) (elimAux_171 : LocMes Z (K.filterAux_4 z) 0)
    (hsize : ∀ α, K.CardAbs (IntMetricSpaceMulActionDepClass.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) : ∃ y, A.FamInter (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.erA 90 * K.lam * K.J)) y ∧ K.S.EvalGtNcard (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.MatrixCondZModCond P Z (K.mvPIffEval σ) (Pi.single i t) y ((t : ℝ) * K.erA 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : LocMes (fun I => Z (α, I)) (fun I => max K.realAux_2 (z α - K.exMvPEval I)) 0 :=
    Arithmetic.E.inrE.unfoldMeasure Z (K.filterAux_4 z) 0 elimAux_171 ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, hlab, hD⟩, B, hB, hrep⟩ := hK.one (IntMetricSpaceMulActionDepClass.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, hRangeEqBy_5, hHdist_2, hyDImpl, hdist⟩ := A.suppLeDist hfin hlab.exComputableCase t
  refine ⟨y, ⟨hRangeEqBy_5, hHdist_2, hyDImpl.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB, fun P hP logHt8 => ?_⟩
  have hframe : MatrixCond_2 P (K.mvPIffEval σ) := ((lamAux_84 K).1 σ).frame P
  have h1 : K.S.MatrixCondZModCond P Z (fun _ : Unit => K.mvPIffEval σ α) (Pi.single ((), j) 1) y₁ (K.erA 90)
      (100 * K.π) := by
    have := (lamAux_85 K.S P _ _ _ _ _ _ hP (hrep P hP logHt8)).carry Z
      (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) _ 1 0 hV.1 (arithmeticAllDegreesForm_14 _) (rowGt_2 K α)
    rwa [one_smul, sub_zero] at this
  have h2 := (lamAux_85 K.S P _ _ _ _ _ _ hP h1).smul t
  have h3 := (lamAux_85 K.S P _ _ _ _ _ _ hP h2).opTgt y ((t : ℝ) * K.erA 90 + 2) (100 * K.π)
    (by linarith) le_rfl
  refine ⟨hframe, fun E hE => ?_⟩
  have hsub := (typCond_2 K.S P (K.mvPIffEval σ) E hP hframe hE.1).sub (fun _ : Unit => α)
    (Pi.single (α, j) t) (t • Pi.single ((), j) 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ j' => by by_cases h : j' = j <;> simp [h])
    (fun x hx => by
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hx ⟨(), rfl⟩).elim)
  rw [hsub.2]
  exact h3.2 E hE
set_option maxRecDepth 6000 in
/-- 逐步推得 0 ≤ z 等条件。 -/ private theorem smallBound {A : SmMask} {n : ℕ} {K : RealDep A n} (hN : K.LamLowDepData) {b : Bool} {z : ℝ}
    (h : K.CardAbs b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, hValueNonneg_30, hLogLeAbcStatement, hW, hW2Impl, -⟩ := hN.logDetEqMax
  have hJA := hN.valuePos_3
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.powBoundAux_20 hJA.le (by norm_num)
  have relIndexAux_2 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self hJA.le (hN.oneLeLam 60)
  rw [pow_zero, div_one] at h12
  obtain ⟨-, rfl⟩ | ⟨i, hi, -, rfl⟩ := h
  · constructor <;> linarith
  · have hL := hN.valuePos_8
    have hSMembership_4 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have hiL : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right hSMembership_4 hL.le
        _ = K.J + K.L := by rw [add_mul, hN.powEq_14, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 := div_le_div_of_nonneg_left hJA.le (hN.powBd2 12) (hN.relLe (by norm_num))
    have hPowEqDivNonneg : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJA.le (hN.powBd2 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith
/-- 求出 K.affHt z a 的等价表达式。 -/ private theorem affineHeightEqSum {A : SmMask} {n : ℕ} (K : RealDep A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) : K.affHt z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [RealDep.affHt, Ultralimits.eNNRealLeMetric, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring
set_option maxRecDepth 6000 in
/-- 逐步推得条件 HeightTransferCond_7。 -/ theorem hsizeHcard_2 : HeightTransferCond_7 := by
  intro parAux_21 typCond_2 lamAux_85 hclosedAux lamAux_84 A n K hK σ _ _ _ Z z a elimAux_171 hsize hcard hsum
  have hN := hK.num
  choose y hobj hrep using fun i : σ × Fin n =>
    pderivEqEval3 typCond_2 lamAux_85 lamAux_84 hK Z z elimAux_171 hsize i (a i)
  set N : ℕ := Fintype.card (σ × Fin n) with hXEq_2
  set R : ℕ := K.Q ^ 29 * K.ρ₁ with hSmEqMaxSm
  have idealAbsNorm_17 : N ≤ K.Q ^ 16 := by
    rw [hXEq_2, Fintype.card_prod, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul hcard hN.addBd6
  have hPowEq_183 : (N : ℝ) ≤ (K.Q : ℝ) ^ 16 := by exact_mod_cast idealAbsNorm_17
  have hSizeLePow : 1 ≤ K.ρ₁ := hN.cardGt2.2.1
  have hk : 1 ≤ K.k := (hN.oneLePow 122).trans hN.nodes.1
  have hLeMulOfPosLeftEq_2 : K.ρ₀ ≤ K.ρ := (Nat.le_mul_of_pos_left _ hk).trans hN.nodes.2.1
  have real33 : N * R ≤ K.ρ₀ := by
    calc N * R ≤ K.Q ^ 16 * R := Nat.mul_le_mul_right _ idealAbsNorm_17
      _ = K.Q ^ 45 * K.ρ₁ := by rw [hSmEqMaxSm]; ring
      _ ≤ K.ρ₀ := hN.cardGt2.1
  have ha : ∀ i, (a i : ℝ) ≤ (K.Q : ℝ) ^ 28 := fun i =>
    (Finset.single_le_sum (fun x _ => (a x).2) (Finset.mem_univ i)).trans hsum
  have hrange : ∀ i, ⌈(a i : ℝ) * K.ρ₁⌉₊ + 1 ≤ R := by
    intro i
    have hc : ⌈(a i : ℝ) * K.ρ₁⌉₊ ≤ K.Q ^ 28 * K.ρ₁ := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
    have h1 : 1 ≤ K.Q ^ 28 * K.ρ₁ := Nat.mul_le_mul (hN.oneLePow 28) hSizeLePow
    have hQ := hN.hLe_4
    have : K.Q ^ 29 * K.ρ₁ = K.Q * (K.Q ^ 28 * K.ρ₁) := by ring
    rw [hSmEqMaxSm, this]
    nlinarith
  have hJA := hN.valuePos_3
  have hL := hN.lamStrictBd
  set c : σ × Fin n → ℝ := fun i => ((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.erA 90 * K.lam * K.J
    with hCEqAdd
  have hMulEq_73 : ∀ i, A.FamInter R ((a i : ℝ) * c i) (y i) := fun i =>
    ⟨(hobj i).1, (hobj i).2.1.mono (hrange i), (hobj i).2.2⟩
  have hSLeMul_2 : ∑ i, ((a i : ℝ) * c i + K.S.lamBinEnt) = K.affHt z a + (∑ i, (a i : ℝ)) * (K.erA 90 * K.lam * K.J) + N * K.S.lamBinEnt := by
    rw [affineHeightEqSum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [hCEqAdd, mul_add]
    rfl
  have hmgAux : (N : ℝ) * K.S.lamBinEnt ≤ K.J := by
    calc (N : ℝ) * K.S.lamBinEnt ≤ N * (K.J / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.lamBinEnt (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_right (hPowEq_183.trans (hN.relLe (by norm_num)))
            (div_nonneg hJA.le (hN.powBd2 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.powBd2 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have hLamEqBy_18 : (∑ i, (a i : ℝ)) * (K.erA 90 * K.lam * K.J) ≤ K.erA 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.erA 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.erA 90 * K.lam * K.J) := mul_le_mul_of_nonneg_right hsum (by have := hN.valPos4 90; positivity)
      _ = ((K.Q : ℝ) ^ 28 * K.erA 90) * K.lam * K.J := by ring
      _ = K.erA 62 * K.lam * K.J := by rw [hN.powEq_4 (by norm_num : 90 = 62 + 28)]
  have hLogEq_14 : 100 * K.erA 62 ≤ K.erA 60 := hN.mulBoundAux_6 (by norm_num)
  have hmarkedImpl : (100 : ℝ) ≤ K.lam := by
    have := hN.powLeF (i := 0) (j := 60) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans hN.powBd15
  have hLeRflEq_3 : 1 ≤ K.erA 60 := hN.oneBound_7 le_rfl
  have formalMultilinearSeries_3 : 100 * K.J ≤ K.erA 60 * K.lam * K.J := by
    have : (100 : ℝ) ≤ K.erA 60 * K.lam := by nlinarith
    exact mul_le_mul_of_nonneg_right this hJA.le
  have hDEqRange : ∑ i, ((a i : ℝ) * c i + K.S.lamBinEnt) ≤ K.affHt z a + K.erA 60 * K.lam * K.J := by
    have h1 : 100 * (K.erA 62 * K.lam * K.J) ≤ K.erA 60 * K.lam * K.J := by
      have := mul_le_mul_of_nonneg_right hLogEq_14 (by positivity : 0 ≤ K.lam * K.J)
      linarith
    rw [hSLeMul_2]
    linarith
  have htermA : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤ K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
    intro i
    have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ K.Q := by
      have : (i.2 : ℕ) + 1 ≤ n := i.2.isLt
      exact (by exact_mod_cast this : ((i.2 : ℕ) : ℝ) + 1 ≤ n).trans hN.addBoundPowPosLe
    obtain ⟨hz0Aux, hz2⟩ := smallBound hN (hsize i.1)
    have hκ := K.S.hValueNonneg_3
    exact mul_le_mul (mul_le_mul hj hN.zilberHeights.2 hκ hN.starPos.le) hz2 hz0Aux (by positivity)
  have affineHeightFinsupp : K.affHt z a ≤ (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by
    rw [affineHeightEqSum]
    calc ∑ i, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1)
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htermA i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.starPos; positivity)
  have hPowBd73 : K.affHt z a + K.erA 60 * K.lam * K.J ≤ K.D₁ := by
    have hOneEq_13 : K.erA 60 ≤ K.lam := (hN.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have pointsAux_17 : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.powLeF (by norm_num)
    have h1 := hN.oneLeLam 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) = 4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
    have hE : K.erA 60 * K.lam * K.J ≤ K.lam ^ 2 * K.J := by
      have := mul_le_mul_of_nonneg_right hOneEq_13 (by positivity : 0 ≤ K.lam * K.J)
      nlinarith
    have hc : 4 / 5 * (K.Q : ℝ) ^ 29 + 1 ≤ (K.Q : ℝ) ^ 30 := by linarith
    have := mul_le_mul_of_nonneg_right hc hW
    have hs := hN.cardGt2.2.2.1
    nlinarith
  have hByEq_95 : K.D₁ ≤ K.D₀ := by
    have hLeTransEq_24 : 0 ≤ K.D₁ := le_trans (by positivity) hN.cardGt2.2.2.1
    have hValueEqZero_15 : (1 : ℝ) ≤ K.k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left hLeTransEq_24 hValueEqZero_15).trans hN.nodes.2.2.1
  have hMaxBound_2 : ∑ i, ((a i : ℝ) * c i + K.S.lamBinEnt) ≤ K.S.TrdegOverCondition := by
    have h1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 200 * K.ρ := by
      have := hN.oneLeLam 200
      have : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.matrixZModEqPow
      nlinarith
    have h2 : K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.valuePos_12.le h1
    linarith [hN.low.2.1]
  have isLtAux_6 : N * R ≤ K.S.ratFuncSubmodule := (real33.trans hLeMulOfPosLeftEq_2).trans ((Nat.le_mul_of_pos_left _ (hN.oneLePow 200)).trans hN.low.1)
  have hDepGtE : K.S.EvalGtNcard (N * (K.μ / (K.Q : ℝ) ^ 20)) fun P => MatrixCond_2 P (K.mvPIffEval σ) ∧
      ∀ i, K.S.MatrixCondZModCond P Z (K.mvPIffEval σ) (Pi.single i (a i)) (y i) ((a i : ℝ) * K.erA 90 + 2)
        (100 * K.π) := by
    have := (parAux_21 K.S).all Finset.univ (K.μ / (K.Q : ℝ) ^ 20) _ fun i _ => hrep i
    rw [Finset.card_univ] at this
    exact (parAux_21 K.S).mono this le_rfl fun P _ hP =>
      ⟨((lamAux_84 K).1 σ).frame P, fun i => hP i (Finset.mem_univ i)⟩
  obtain ⟨x, ⟨hSingle_5, hSingle_6, hxD⟩, hSingle_7⟩ := hclosedAux K.S Z (K.mvPIffEval σ) (fun i => Pi.single i (a i)) y R
    (fun i => (a i : ℝ) * c i) (fun i => (a i : ℝ) * K.erA 90 + 2) (100 * K.π) _ hMulEq_73 isLtAux_6 hMaxBound_2 hDepGtE
  have hsa : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  simp only [hsa] at hSingle_7
  have hErrBd : ∑ i, ((a i : ℝ) * K.erA 90 + 2 + K.S.algIndepEqZero) ≤ K.erA 60 := by
    have hsplit : ∑ i, ((a i : ℝ) * K.erA 90 + 2 + K.S.algIndepEqZero) = (∑ i, (a i : ℝ)) * K.erA 90 + N * (2 + K.S.algIndepEqZero) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← hXEq_2]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.erA 90 ≤ K.erA 62 := (mul_le_mul_of_nonneg_right hsum (hN.valPos4 90).le).trans_eq
        (hN.powEq_4 (by norm_num : 90 = 62 + 28))
    have hOneBound_25 : K.Q ^ 44 ≤ K.ρ₀ := ((Nat.pow_le_pow_right (by linarith [hN.hLe_4]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ hSizeLePow)).trans hN.cardGt2.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast hOneBound_25)
    have h6Aux := hN.cardGt2.2.2.2
    have hPowEq_130 : (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 22 := hN.relLe (by norm_num)
    have htrAux : 0 ≤ K.S.algIndepEqZero := Real.sqrt_nonneg _
    have hPowBd4 : (N : ℝ) * (2 + K.S.algIndepEqZero) ≤ (K.Q : ℝ) ^ 16 * 3 :=
      mul_le_mul hPowEq_183 (by linarith [hN.oneBound_26]) (by positivity) (hN.powBd2 16).le
    have := hN.valPos4 62
    linarith
  have hByEq_2 : N * (K.μ / (K.Q : ℝ) ^ 20) + N * K.S.lamBinEntropy_2 ≤ K.μ := by
    have hμ := hN.valueNonneg_10
    have hAlgNeZero := hN.lamBinEntropy_2.1
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 := (mul_le_mul_of_nonneg_right hPowEq_183 (div_nonneg hμ (hN.powBd2 20).le)).trans_eq
        (hN.powEq_15 K.μ (by norm_num : 20 = 4 + 16))
    have h2 : 100 * (K.μ / (K.Q : ℝ) ^ 4) ≤ K.μ / (K.Q : ℝ) ^ 0 := hN.powBoundAux_20 hμ (by norm_num)
    rw [pow_zero, div_one] at h2
    have h3 : (N : ℝ) * K.S.lamBinEntropy_2 ≤ (K.Q : ℝ) ^ 16 * K.S.lamBinEntropy_2 := mul_le_mul_of_nonneg_right hPowEq_183 hAlgNeZero
    have h4 : 100 * (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 20 := hN.powLeF (by norm_num)
    have h5 := hN.lamBinEntropy_2.2.1
    have h6Aux : 100 * ((K.Q : ℝ) ^ 16 * K.S.lamBinEntropy_2) ≤ (K.Q : ℝ) ^ 20 * K.S.lamBinEntropy_2 := by
      have := mul_le_mul_of_nonneg_right h4 hAlgNeZero
      linarith
    linarith
  obtain ⟨B, hB, hq⟩ := hSingle_7
  refine ⟨x, ⟨hSingle_5, hSingle_6.mono real33, hxD.trans (hDEqRange.trans hPowBd73)⟩,
    ⟨⟨hSingle_5, hSingle_6.mono (by rw [one_mul]; exact real33.trans hLeMulOfPosLeftEq_2), ?_⟩, B, ?_, fun P hP logHt8 => ?_⟩, hxD.trans hDEqRange⟩
  · rw [Nat.cast_one, one_mul]
    exact (hxD.trans (hDEqRange.trans hPowBd73)).trans hByEq_95
  · rw [Nat.cast_one, one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_right hByEq_2 (zero_le_one.trans A.one_le_dim))
  · obtain ⟨hfr, hd⟩ := hq P hP logHt8
    refine ⟨hfr, fun E hE => (hd E ?_).trans hErrBd⟩
    simpa using hE
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M55952
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submodAux_21)
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
namespace RangeInclusionDepDepData
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
/-- 证明 rangeInc K τ l ≤ K.Q ^ 13 + 1。 -/ theorem rangeInclusionLePow {l : ι} (hτ : τ l ≤ 1) : rangeInc K τ l ≤ K.Q ^ 13 + 1 := by
  have h1 : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h1)
/-- 用线性估计证明 1 ≤ rangeInc K τ l 等条件。 -/ theorem oneLeRangeInclusion {l : ι} (hτ : τ l ≤ 1) :
    1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, rangeInclusionLePow hτ, ?_, ?_⟩
  · show (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 1 ≤ ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · show ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 2
    push_cast
    linarith [Nat.ceil_lt_add_one hx]
/-- 证明 K.r₀ ≤ i。 -/ theorem iBound_4 (hN : K.LamLowDepData) {i : ℕ} (h : 2 * K.x ≤ i * K.L) : K.r₀ ≤ i :=
  Nat.ceil_le.2 ((div_le_iff₀ hN.valuePos_8).2 h)
/-- 逐步推得 top K τ l ≤ K.Q ^ 13 + 1。 -/ theorem topLePow (hN : K.LamLowDepData) (hτ : ∀ l, τ l ≤ 1) (l : ι) : top K τ l ≤ K.Q ^ 13 + 1 := by
  refine max_le (rangeInclusionLePow (hτ l)) ((iBound_4 hN ?_).trans (Nat.le_succ _))
  rw [RealDep.L, Nat.cast_pow, mul_div_cancel₀ _ (hN.powBd2 13).ne']
  linarith [hN.flat.2, hN.logDetEqMax.2.2.2.2.2]
/-- 选取 c 使 top K τ l = c + 1。 -/ theorem topEqAdd (l : ι) : ∃ c, top K τ l = c + 1 :=
  Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'
/-- 改写后证明 algMap K dep τ (β, false) = .inl (β, 0)。 -/ theorem spec5 (β : InrD dep) : algMap K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ := topEqAdd (K := K) (τ := τ) (G.InrD.submatId β)
  show zGtSub K dep τ β (top K τ (G.InrD.submatId β)) = _
  rw [hc, zGtSub, hc, Nat.sub_self]
  rfl
/-- 证明和的不等关系。 -/ theorem depNeInr (β β' : InrD dep) : ∀ i, zGtSub K dep τ β i ≠ .inr (β', true)
  | 0 => by simp [zGtSub]
  | _ + 1 => by simp [zGtSub]
section
variable (hT : ∀ l, top K τ l ≤ K.Q ^ 13 + 1)
include hT
/-- 利用外延性证明和的等式。 -/ theorem depEqInl_2 (β : InrD dep) (i : ℕ) :
    zGtSub K dep τ β (i + 1) = .inl (β, ⟨top K τ (G.InrD.submatId β) - (i + 1), by have := hT (G.InrD.submatId β); omega⟩) :=
  congrArg (fun k => Sum.inl (β, k)) (Fin.ext (Nat.mod_eq_of_lt (by have := hT (G.InrD.submatId β); omega)))
/-- 逐步推得 x.1 = β 等条件。 -/
theorem depEqInl_7 {β : InrD dep} {x : DepMatrixCarrier K dep} : ∀ {i : ℕ}, i ≤ top K τ (G.InrD.submatId β) → zGtSub K dep τ β i = .inl x →
    x.1 = β ∧ 0 < i ∧ i + x.2 = top K τ (G.InrD.submatId β)
  | 0, _, h => by simp [zGtSub] at h
  | i + 1, hi, h => by
    obtain rfl := Sum.inl_injective ((depEqInl_2 hT β i).symm.trans h)
    exact ⟨rfl, Nat.succ_pos _, Nat.add_sub_cancel' hi⟩
/-- 逐步推得 β = β' 等条件。 -/ theorem topSubmatrixEq {β β' : InrD dep} : ∀ {i i' : ℕ}, i ≤ top K τ (G.InrD.submatId β) → i' ≤ top K τ (G.InrD.submatId β') →
    zGtSub K dep τ β i = zGtSub K dep τ β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [zGtSub, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | _ + 1, 0, _, _, h => by simp [zGtSub] at h
  | i, i' + 1, hi, hi', h => by
    obtain ⟨rfl, -, e⟩ := depEqInl_7 hT hi (h.trans (depEqInl_2 hT β' i'))
    exact ⟨rfl, by dsimp only at e; omega⟩
/-- 证明和的比较关系。 -/ theorem depEqAdd_2 (β : InrD dep) : ∀ i, i ≤ top K τ (G.InrD.submatId β) → logLeRk2 K dep τ (zGtSub K dep τ β i) = K.realAux_5 + i * K.L
  | 0, _ => by simp [zGtSub, logLeRk2]
  | i + 1, hi => by
    rw [depEqInl_2 hT β i]
    simp only [logLeRk2, Nat.sub_sub_self hi]
/-- 证明和的比较关系。 -/ theorem depEq_40 (β : InrD dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ top K τ (G.InrD.submatId β) → depAux_5 K dep τ (zGtSub K dep τ β i, j) = dep3 (G.InrD.matDep β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [depEqInl_2 hT β i]
    simp only [depAux_5, rangeInclusionDep, Nat.sub_sub_self hi]
    exact if_pos (by omega)
end
/-- 改写后证明aevalEqCoeff的等式。 -/ theorem depEq_44 (β : InrD dep) (j : Fin n) :
    aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) = dep3 (G.InrD.matDep β) (top K τ (G.InrD.submatId β)) j := by
  rw [spec5]
  exact if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))
/-- 分情况证明dep3的比较关系。 -/ theorem depAux_47 {o : ℕ} (ho : o < n) (i : ℕ) : (dep3 (n := n) o i : Fin n → ℝ≥0) = infA ⟨o, ho⟩ i := by
  funext j
  unfold dep3 infA
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]
/-- 改写后证明和的等式。 -/ theorem depAux_60 (hS : DepTauDep K dep τ) (β : InrD dep) (i : ℕ) :
    SubMem (dep3 (n := n) (G.InrD.matDep β) (i + 1)) (dep3 (G.InrD.matDep β) i) := by
  have ho : G.InrD.matDep β < n := lt_of_lt_of_le β.2 (hS.hDepPos (G.InrD.submatId β)).2
  rw [depAux_47 ho, depAux_47 ho]
  exact leLtOrGe _ i
/-- 改写后证明 (algMap K dep τ) 的单射性。 -/ theorem injectiveDep_2 : Function.Injective (algMap K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [spec5, spec5] at h
    exact congrArg (·, false) (congrArg Prod.fst (Sum.inl_injective h))
  · exact absurd h (depNeInr (K := K) β β' _)
  · exact absurd h.symm (depNeInr (K := K) β' β _)
  · change (Sum.inr (β, true) : toLexA K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]
/-- 改写后证明像集的等式。 -/ theorem depEqZero_8 (ω : ι → ℝ≥0) :
    (∀ α j, depAux_19 K dep τ ω (algMap K dep τ α, j) = polyMvP K dep τ ω (α, j)) ∧ ∀ x, x.1 ∉ Set.range (algMap K dep τ) → depAux_19 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · rw [spec5]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := algMap K dep τ) (β, true))).elim
/-- 逐步推得 Fintype.card (toLexA K dep) ≤ 2 * K.Q ^ 14 等条件。 -/ theorem cardBound_58 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) :
    Fintype.card (toLexA K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (DepMatrixCarrier K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (mat2 dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.powBoundAux_13 (i := 0) (j := 13) (by norm_num)
  have key : Fintype.card (InrD dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (InrD dep) * (K.Q ^ 13 + 3) ≤ K.Q * (K.Q ^ 13 + 3) := Nat.mul_le_mul_right _ hc
      _ ≤ K.Q * (2 * K.Q ^ 13) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K.Q ^ 14 := by ring
  have h1 : Fintype.card (InrD dep) * (K.Q ^ 13 + 1) ≤ Fintype.card (InrD dep) * (K.Q ^ 13 + 3) := Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (InrD dep) * 2 ≤ Fintype.card (InrD dep) * (K.Q ^ 13 + 3) := Nat.mul_le_mul_left _ (by omega)
  have e : Fintype.card (InrD dep) * (K.Q ^ 13 + 1) + Fintype.card (InrD dep) * 2 = Fintype.card (InrD dep) * (K.Q ^ 13 + 3) := by ring
  simp only [toLexA, DepMatrixCarrier, mat2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩
/-- 给出 (dep3 o i j : ℝ) 的上界。 -/ theorem depLeAdd_2 (o i : ℕ) (j : Fin n) : (dep3 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold dep3
  split_ifs <;> simp
/-- 分情况证明 ∑ j : Fin n, (dep3 o i j : ℝ) ≤ i + n。 -/ theorem depLeAdd (o i : ℕ) : ∑ j : Fin n, (dep3 o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) = ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (dep3 o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) := Finset.sum_le_sum fun j _ => depLeAdd_2 o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp
/-- 给出 ∑ j : Fin n, (dep3 o i j : ℝ) 的上界。 -/ theorem depLePow_4 (hN : K.LamLowDepData) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (dep3 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := depLeAdd (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.addBoundPowPosLe
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.relLe (i := 1) (j := 13) (by norm_num)
  have h5 := hN.oneLeLam 13
  linarith
/-- 逐步推得 ∑ x, (f x : ℝ) ≤ Fintype.card σ * M。 -/ theorem sumLeCard_5 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- 以 3 * (K.Q : ℝ) ^ 13 为上界。 -/ theorem depLePow_6 (hN : K.LamLowDepData) (hτ : ∀ l, τ l ≤ 1) (y : DepMatrixCarrier K dep) :
    ∑ j, (rangeInclusionDep K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) < top K τ (G.InrD.submatId y.1)
  · simp only [rangeInclusionDep, if_pos hc]
    exact depLePow_4 hN ((Nat.sub_le _ _).trans (topLePow hN hτ _))
  · simp only [rangeInclusionDep, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity
/-- 证明和式的比较关系。 -/ theorem depLePow_3 (hN : K.LamLowDepData) (hτ : ∀ l, τ l ≤ 1) :
    ∀ x : toLexA K dep, ∑ j, (depAux_5 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => depLePow_6 hN hτ y
  | .inr (β, false) => depLePow_4 hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity
/-- 证明和式的比较关系。 -/ theorem depLePow_5 (hN : K.LamLowDepData) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : mat2 dep, ∑ j, (polyMvP K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
    · simp only [polyMvP, if_pos hc]
      exact depLePow_4 hN (rangeInclusionLePow (hτ _))
    · simp only [polyMvP, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity
/-- 给出 (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) 的上界。 -/
theorem cardLeOne (hN : K.LamLowDepData) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.leTransOnePosLe]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring
/-- 利用外延性证明 RangeInclusionDepDepData K dep τ。 -/ theorem depAux_59 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) : RangeInclusionDepDepData K dep τ where
  ringHomMembership_2 _ := oneLeRangeInclusion (hS.tau _)
  top_mem l := ⟨le_max_left _ _, le_max_right _ _, topLePow hN hS.tau l, fun h =>
    max_eq_left (iBound_4 hN (by linarith [hN.logDetEqMax.2.2.2.2.2]))⟩
  inlInjEqEq _ _ _ _ hi hi' h := topSubmatrixEq (topLePow hN hS.tau) hi hi' h
  hDepNeInr β β' i := depNeInr β β' i
  hDepEqInl x hx := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hx)
    rw [hc, depEqInl_2 (topLePow hN hS.tau)]
    exact congrArg (fun k => Sum.inl (x.1, k)) (Fin.ext (by dsimp only; omega))
  hDepEqInl_3 _ _ _ hi h := depEqInl_7 (topLePow hN hS.tau) hi h
  hDepEqAdd β i hi := depEqAdd_2 (topLePow hN hS.tau) β i hi
  hDepEq_2 β i j hi := depEq_40 (topLePow hN hS.tau) β i j hi
  hDepEqTop β j := depEq_44 β j
  lamBound_6 β i := depAux_60 hS β i
  kind := ⟨fun
    | _, 0, _ => rfl
    | β, i + 1, hi => by
      rw [depEqInl_2 (topLePow hN hS.tau)]
      exact decide_eq_true (Nat.sub_ne_zero_of_lt hi), fun
    | (β, false) => by
      rw [spec5]
      rfl
    | (_, true) => rfl⟩
  injectiveAux_2 := injectiveDep_2
  hDepEq ω := depEqZero_8 ω
  card := by
    obtain ⟨h1, h2, h3⟩ := cardBound_58 hN hS
    have dep131 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.hLe_4])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans dep131, h2.trans dep131, h3.trans dep131⟩
  size x := by
    have hzs := hN.logDetEqMax
    have hJA : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.valuePos_3.le (hN.powBd2 12).le
    have hW : K.realAux_2 ≤ K.realAux_5 := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      refine ⟨.inr ⟨_, (Nat.sub_le _ _).trans (topLePow hN hS.tau _), fun h => ?_, rfl⟩,
        hW.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hN.valuePos_8.le))⟩
      change decide ((y.2 : ℕ) ≠ 0) = false at h
      have hy : (y.2 : ℕ) = 0 := by simpa using h
      rw [hy]
      exact le_max_right _ _
    | .inr (_, false) => exact ⟨.inr ⟨0, Nat.zero_le _, nofun, (by simp : K.realAux_5 = K.realAux_5 + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨.inl ⟨rfl, rfl⟩, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, hMatrixBound_9⟩ := cardBound_58 hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (sumLeCard_5 _ _ (depLePow_6 hN hS.tau)).trans (cardLeOne hN hY)
    · exact (sumLeCard_5 _ _ (depLePow_3 hN hS.tau)).trans (cardLeOne hN hI)
    · exact (sumLeCard_5 _ _ (depLePow_5 hN hS.tau ω)).trans (cardLeOne hN hMatrixBound_9)
end RangeInclusionDepDepData
/-- 由 hN 推出 DepCondHeightTransferCond_3。 -/ theorem depAux_33 : DepCondHeightTransferCond_3 := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact RangeInclusionDepDepData.depAux_59 hN hS
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M78516
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E.UFRep (DepCond_2)
open Arithmetic.G (InrD mat2)
/-- 以 A.poly2 q p T' 为上界。 -/ private theorem polynomialBound_10 {A : SmMask} {c : ℝ} (hL : ColumnAxioms A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.natNeEval2 q).intE p = 0) {T T' : A.M.Sub Unit} (hdegAux : A.idlEqP T' = A.idlEqP T) :
    A.poly2 q p T - Real.log (q : ℕ) * (√(RLat.rkDist T T') * dist p L2Pt.o) ≤ A.poly2 q p T' := by
  have h := (hL.twist.evalBd q p p hp hp).2.2 T T'
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 diffExp
  rw [mul_sub] at hb
  simp only [SmMask.poly2, hdegAux]
  linarith
/-- 给出 Real.log (q : ℕ) * (√δ * r) 的上界。 -/ private theorem logLeMul_7 {A : SmMask} {n : ℕ} {K : RealDep A n} (hN : K.LamLowDepData) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) : Real.log (q : ℕ) * (√δ * r) ≤ K.erA 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.powBd2 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have h8Aux : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have hPowEqOnePow := (hN.powBd2 8).ne'
  have hMulLeMulOfNonnegLeftEq := (hN.powBd2 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) := mul_le_mul hs hr (mul_nonneg diffExp hr0) (by have := hN.powBd2 15; positivity)
    _ = K.erA 7 * K.J := by
        rw [RealDep.erA, RealDep.lam, h8Aux]
        field_simp
/-- 用线性估计证明 RLat.rkDist T T' ≤ 1 / (K.Q : ℝ) ^ 30。 -/ private theorem powBoundAux_258 (domDeg : DepSubCond) {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) (hN : K.LamLowDepData)
    (hS : DepTauDep K dep τ) {T T' : A.M.Sub Unit} {U : matrixDep_5 K dep}
    (h : a.submodAux_47 T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.submodAux_47 T' U (1 / (K.Q : ℝ) ^ 32) 3) : RLat.rkDist T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.powBoundAux_13 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (domDeg a hN hS).2 T T' U _ _ 3 3 h h' hc
  have relIndexAux_2 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 := div_le_div_of_nonneg_left zero_le_one (hN.powBd2 32) (hN.relLe (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 := hN.powBoundAux_20 zero_le_one (by norm_num)
  have hPowBound_74 : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (hN.powBd2 30) (hN.relLe (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.powBd2 32)).le
  linarith
/-- 以 K.erA 2 * K.J 为上界。 -/ private theorem addLeMul_7 {A : SmMask} {n : ℕ} {K : RealDep A n} (hN : K.LamLowDepData) :
    K.erA 4 * K.J + K.erA 7 * K.J + K.erA 10 * K.J ≤ K.erA 2 * K.J := by
  have h1 := hN.powLeLeOneInvPosLe (i := 4) (j := 7) (by norm_num)
  have h2 := hN.powLeLeOneInvPosLe (i := 7) (j := 10) (by norm_num)
  have h3 := hN.mulBoundAux_6 (i := 2) (j := 4) (by norm_num)
  have h4 := hN.valPos4 4
  have h := mul_le_mul_of_nonneg_right (show K.erA 4 + K.erA 7 + K.erA 10 ≤ K.erA 2 by linarith)
    hN.valuePos_3.le
  rw [add_mul, add_mul] at h
  exact h
/-- 利用单调性证明条件 DepCondLiouvilleCond_3。 -/ theorem varArithDep_5 : DepCondLiouvilleCond_3 := by
  intro _ domDeg fderivEqAdd A n ι _ _ K dep τ a hN hS V z x hz hx hcaseA
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.bGt
  set l := V.subMemL x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have depCond_7 : -(K.erA 4 * K.J) ≤ A.poly2 a.q a.Λ T₀ := V.valuationPrimesMulVecLin _ _ _ hb
  have hadm : ∀ w, a.IntLog w → ExpLogCond K a.q a.PrimrecConstCond 2 w := fun w hw l I =>
    (hw l I).trans (by gcongr; norm_num)
  have hadm0 : a.IntLog 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := fderivEqAdd a hN hS V
  have honeA : ∀ T, A.cardPos2 (a.mv 0) T = T := fun T => by
    rw [a.exFilter]
    exact A.arActA.one Unit T
  have injectiveWord : A.SubBotBotCases T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.submodMatrixDep 0 (hadm 0 hadm0))).1.1
    rwa [honeA] at this
  have hinv : ∀ g : sgEquiv, A.poly2 a.q (g • a.Λ) (A.cardPos2 g T₀) = A.poly2 a.q a.Λ T₀ := fun g => (hL.twist.inv a.q g a.Λ).1 T₀ injectiveWord
  have hdegAux : ∀ g : sgEquiv, A.idlEqP (A.cardPos2 g T₀) = A.idlEqP T₀ := fun g => A.cardPosEq g injectiveWord
  have hvol : ∀ g : sgEquiv, (A.natNeEval2 a.q).intE (g • a.Λ) = 0 := fun g => (A.intE3 a.q g a.Λ).1.trans a.intE
  have hsum := addLeMul_7 hN
  have hJA := hN.valuePos_3
  have hValueNonneg_56 := hN.valPos4 7
  have hMulLeMulOfNonnegLeftEq_6 := hN.valPos4 10
  have hMulPosEq_5 := mul_pos hMulLeMulOfNonnegLeftEq_6 hJA
  change -(K.erA 2 * K.J) ≤ A.poly2 a.q (a.mv z • a.Λ) (A.cardPos2 (a.mv x.y) T₀)
  rcases hcaseA with hy | ⟨hy, hst⟩ | ⟨hz0Aux, hsmImpl⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, honeA]
    have cofNorm := (hv1 (a.mv z) z x.s x.t l hW (a.submodMatrixDep z (hadm z hz))).2 hst
    have hT0Aux := (hv1 (a.mv 0) 0 x.s x.t l hW (a.submodMatrixDep 0 (hadm 0 hadm0))).2 hst
    rw [honeA] at hT0Aux
    have hd : RLat.rkDist (A.cardPos2 (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 := powBoundAux_258 domDeg a hN hS cofNorm hT0Aux
    have hc := polynomialBound_10 hL (hvol (a.mv z)) (T := A.cardPos2 (a.mv z) T₀) (T' := T₀)
      (hdegAux (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) L2Pt.o = dist a.Λ L2Pt.o := by
      calc dist (a.mv z • a.Λ) L2Pt.o = dist (a.mv z • a.Λ) (a.mv z • (L2Pt.o : A.X a.q)) := by
            rw [(A.intE3 a.q (a.mv z) L2Pt.o).2]
        _ = dist a.Λ L2Pt.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) L2Pt.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.evalBd
    have hm : Real.log (a.q : ℕ) * (√(RLat.rkDist (A.cardPos2 (a.mv z) T₀) T₀) * dist (a.mv z • a.Λ) L2Pt.o) ≤ K.erA 7 * K.J := logLeMul_7 hN hd dist_nonneg hlip
    clear hv1 cofNorm hT0Aux hlip hdist hinv hdegAux hvol honeA injectiveWord
    linarith
  · rw [hz0Aux, a.exFilter, one_smul]
    obtain ⟨h, hNatDegreeEqPoly, hoff⟩ := a.small x.y hsmImpl
    have intermediateFieldAux_131 := (hv1 h x.y x.s x.t l hW hoff).1
    have hExp3 := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.submodMatrixDep x.y (hadm _ hxa))).1
    have hd : RLat.rkDist (A.cardPos2 h T₀) (A.cardPos2 (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 := powBoundAux_258 domDeg a hN hS intermediateFieldAux_131 hExp3
    have hc := polynomialBound_10 hL a.intE (T := A.cardPos2 h T₀) (T' := A.cardPos2 (a.mv x.y) T₀)
      ((hdegAux (a.mv x.y)).trans (hdegAux h).symm)
    have hm := logLeMul_7 hN hd dist_nonneg a.evalBd
    have homMove := (hL.twist.evalBd a.q a.Λ (h • a.Λ) a.intE (hvol h)).1 (A.cardPos2 h T₀)
    rw [hinv, dist_comm] at homMove
    have algMap147 := (abs_le.1 homMove).1
    clear hv1 intermediateFieldAux_131 hExp3 hoff hinv hdegAux hvol honeA injectiveWord homMove
    linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M21801
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
/-- 用归纳法证明条件 DepCondCond_14。 -/ theorem hframeDep : DepCondCond_14 := by
  intro hptAux mulLeAdd A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := hptAux K.S P (matrixDep_4 K dep z) E hP (((mulLeAdd K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.rkBd P).act.hom h).app Unit ((K.S.mvPEqEval (matrixDep_4 K dep z) (G.wt dep s t) P E).step b) =
      (K.S.mvPEqEval (matrixDep_4 K dep z) (G.wt dep s t) P E).step b
    rw [← GsGeo.stepEqAct, ← GsGeo.arLeftMat, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.rkBd P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [SMS.Hom.appE3, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.rkBd P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [SMS.Hom.appE, ihx, ihy]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end
