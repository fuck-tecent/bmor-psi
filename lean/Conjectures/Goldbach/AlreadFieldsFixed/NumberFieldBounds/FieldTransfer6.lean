import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer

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

/-! 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 移动坐标使支撑不交，借此验证随机变量的独立性与剩余条件。 -/

/- P.M25296 -/
section
open scoped NNReal BigOperators
open Matrix

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)

namespace CardCond_9

/-- 逐点验证 K r 的线性无关性。 -/
theorem linearIndependentAux_13 {K σ σ' 𝒜 ι : Type} [Field K] [Finite σ] [Fintype σ']
    [Finite 𝒜] [Finite ι] [DecidableEq ι] [DecidableEq σ'] (u : σ ⊕ σ' → 𝒜 → K)
    (M : Matrix σ' σ' K)
    (r : σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → K) (hu : LinearIndependent K u) (hM : M.det ≠ 0)
    (h1 : ∀ α l, r (.inl α) (.inl l) = u (.inl α) l) (h2 : ∀ α m, r (.inl α) (.inr m) = 0)
    (h3 : ∀ i β l, r (.inr (i, β)) (.inl l) = u (.inr β) l)
    (h4 : ∀ i β i' β', r (.inr (i, β)) (.inr (i', β')) = if i' = i then M β β' else 0) :
    LinearIndependent K r := by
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

def inlInr_103 (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → R
  | .inl α, .inl l => w α l
  | .inl _, .inr _ => 0
  | .inr (_, β), .inl l => w' β l
  | .inr (i, β), .inr (i', β') => if i' = i then natDeg w' β (k β') else 0

def shift (k : σ' → 𝒜 → ℤ) (i : ι) (v : 𝒜 ⊕ ι × σ' → ℤ) : 𝒜 → ℤ :=
  fun l => v (.inl l) + ∑ β, v (.inr (i, β)) * k β l

omit [DecidableEq ι] in
theorem shiftEqInl (u : σ → 𝒜 → R) (k : σ' → 𝒜 → ℤ) (i : ι) (α : σ) (v : 𝒜 ⊕ ι × σ' → ℤ) :
    natDeg u α (shift k i v) =
      ∑ l, u α l * (v (.inl l) : R) + ∑ β, (v (.inr (i, β)) : R) * natDeg u α (k β) := by
  simp only [natDeg, shift, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring

theorem shiftGt_3 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ)
    (hk : ∀ α β, natDeg w α (k β) = 0) (i : ι) :
    TopBotCond (shift k i) (Sum.elim w w') fun α => inlInr_103 w w' k (Sum.map id (Prod.mk i) α) := by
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

/-- 分情况证明矩阵的等式。 -/
theorem matrixCondInlInr {A : SmMask} (P : A.PrA) [Finite σ] [Finite ι] [DecidableEq σ']
    (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (k : σ' → 𝒜 → ℤ) (hw : MatrixCond_2 P (Sum.elim w w'))
    (hu : IsUnit (P.2 (Matrix.of fun β β' => natDeg w' β (k β')).det)) :
    MatrixCond_2 P (inlInr_103 (ι := ι) w w' k) := by
  set f : A.psIdl →+* ResGeo.PFC P.1 := WittVector.constantCoeff.comp P.2 with hf
  have hdetAux : (Matrix.of fun β β' => f (natDeg w' β (k β'))).det ≠ 0 := by
    have e := f.map_det (Matrix.of fun β β' => natDeg w' β (k β'))
    have e' : f.mapMatrix (Matrix.of fun β β' => natDeg w' β (k β')) =
        Matrix.of fun β β' => f (natDeg w' β (k β')) := by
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

def inlInr_93 (a : (σ ⊕ σ') × Fin n → ℝ≥0) (i : ι) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (.inl α, j)
  | (.inr (i', β), j) => if i' = i then a (.inr β, j) else 0

def inlInr_108 (N : ℝ≥0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => N * a (.inl α, j)
  | (.inr _, _) => 0

/-- 逐步推得和式的比较关系。 -/
theorem inlInr_95 {A : SmMask} (S : SubRead A n) [Fintype σ] [DecidableEq σ] [DecidableEq σ']
    (hG : ArithAllDegreesFormCond_12) (N : ℕ) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (s : ℝ) (hs : ∑ x, (a x : ℝ) ≤ s) :
    valLtOne S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ^ 2 ≤
      n * S.κ * (N * s ^ 2) := by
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
  have h1 : ∀ α j, ((∑ i : Fin N, inlInr_93 a i) (.inl α, j) : ℝ) -
      inlInr_108 (ι := Fin N) (N : ℝ≥0) a (.inl α, j) = 0 := by
    intro α j
    simp [Finset.sum_apply, inlInr_93, inlInr_108]
  have h2 : ∀ i β j, |((∑ i' : Fin N, inlInr_93 a i') (.inr (i, β), j) : ℝ) -
      inlInr_108 (ι := Fin N) (N : ℝ≥0) a (.inr (i, β), j)| = a (.inr β, j) := by
    intro i β j
    simp [Finset.sum_apply, inlInr_93, inlInr_108]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h1, h2, abs_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left sq N.cast_nonneg

theorem elimGt_14 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    TopBotCond (fun (v : 𝒜 ⊕ ι × σ' → ℤ) l => v (.inl l)) w (inlInr_103 (ι := ι) w w' k ∘ Sum.inl) :=
  ⟨⟨fun _ _ => rfl, fun u => ⟨Sum.elim u 0, rfl⟩⟩, fun α v => by
    simp [natDeg, Fintype.sum_sum_type, inlInr_103]⟩

theorem botAux (arithmeticElimInr_2 : Arithmetic.E.NeZeroSubmodCond_2) {A : SmMask} {n : ℕ} {S : SubRead A n} {P : A.PrA}
    {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl}
    {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e e' p p' : ℝ} (h : S.MatrixCondZModCond P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.MatrixCondZModCond P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E (arithmeticElimInr_2 _ _ _ _ _ hE hp)).trans he⟩

set_option maxRecDepth 4096 in
/-- 清除分母后证明 100 ≤ L.ε 等条件。 -/
theorem topEqLam {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) :
    100 ≤ L.ε ∧ L.S.lamBinEnt ≤ L.h ∧ L.top = (L.U : ℝ) ^ 4 * L.h ∧ 0 ≤ L.h ∧
    (L.U : ℝ) ^ 14 * L.ε = (L.U : ℝ) ^ 9 * L.S.lam ∧ 25 * (n * L.S.κ) ≤ L.U * (L.S.lam : ℝ) ^ 2 ∧
    2 * L.J ^ 2 + (L.U : ℝ) ^ 14 * L.S.lamBinEntropy_2 ≤ L.μ₁ := by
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
      calc L.S.lamBinEnt * (L.U : ℝ) ^ 3 ≤ 2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) * (L.U : ℝ) ^ 60 :=
            mul_le_mul e1 e2 submonoidAux_8.le (by positivity)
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
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := (L.U : ℝ)) (n := 14) (by linarith),
        pow_succ (L.U : ℝ) 14]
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

/-- 逐步推得指数函数的比较关系。 -/
theorem expBound_94 {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) {m : ℕ}
    (hm : m ≤ L.N + L.U ^ 15) :
    2 * (m : ℝ) * Real.exp (n * L.S.real18 - L.x) ≤ L.π ∧ 2 * (m : ℝ) * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨⟨hU, -, -⟩, -, -, -, -, ⟨-, -, hπ, hValueNonneg_30, hN, -⟩, -⟩ := hL
  have U1Impl : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have submoduleMatrix : (1 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ L.N + (L.U : ℝ) ^ 15 := by exact_mod_cast hm
  have szpiro_3 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have hMap_41 : (4 : ℝ) ≤ (L.U : ℝ) ^ 5 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have hPowEqBy_312 : 4 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 20 := by
    rw [show (L.U : ℝ) ^ 20 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 5 by ring]
    nlinarith
  have key : 2 * (m : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have E := Real.exp_pos (n * L.S.real18 - L.x)
  have first : 2 * (m : ℝ) * Real.exp (n * L.S.real18 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right key E.le).trans hπ
  have e0 : Real.exp (-L.x) ≤ Real.exp (n * L.S.real18 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hValueNonneg_30])
  exact ⟨first, (mul_le_mul_of_nonneg_left e0 (by positivity)).trans first⟩

/-- 构造满足指数函数条件的 g。 -/
theorem existsSubgroupEquivSubmod {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) (shift6 : SubmodFamCond)
    (unfoldLeTrans : Arithmetic.E.SubmodCond_30) {𝒜 σ' : Type} [Fintype 𝒜] [Fintype σ'] {N : ℕ}
    (z : 𝒜 → ℝ) (k : σ' → 𝒜 → ℤ) (Z : 𝒜 → sm16) (V : Fin N × σ' → sm16)
    (elimAux_171 : LocMes (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0) (hσ' : Fintype.card σ' ≤ L.U)
    (hk : ∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) (i : Fin N) :
    ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (shift k i) (Sum.elim Z V))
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
        have h2 : |(k β l : ℝ)| ≤ Real.exp (z l) / Real.exp (3 * L.x) :=
          (le_div_iff₀ (Real.exp_pos _)).2 (hk β l)
        have e3A : Real.exp (z l - 2 * L.x) =
            Real.exp L.x * (Real.exp (z l) / Real.exp (3 * L.x)) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          ring_nf
        rw [Int.cast_mul, abs_mul, e3A]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      calc |((Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0 (.inl l) : ℤ) : ℝ)|
          = |∑ β, ((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := by simp
        _ ≤ ∑ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β : σ', Real.exp (z l - 2 * L.x) := Finset.sum_le_sum fun β _ => hb β
        _ = Fintype.card σ' * Real.exp (z l - 2 * L.x) := by simp
        _ ≤ Real.exp L.x * Real.exp (z l - 2 * L.x) :=
          mul_le_mul_of_nonneg_right hCardEqBy_63 (Real.exp_pos _).le
        _ = Real.exp (Sum.elim z (fun _ => L.x) (.inl l) - L.x) := by
          rw [← Real.exp_add]
          simp only [Sum.elim_inl]
          ring_nf
    · simp

/-- 改写后证明关于矩阵的断言。 -/
theorem elimInlInr (typCond_2 : TypCond_2) (lamAux_85 : SubmodDecCond) {A : SmMask} {n : ℕ} {S : SubRead A n}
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

/-- 逐步推得矩阵的比较关系。 -/
theorem inlInrInl_2 (typCond_2 : TypCond_2) (arithmeticElimInr_2 : Arithmetic.E.NeZeroSubmodCond_2) {A : SmMask} {n : ℕ}
    {S : SubRead A n} {P : A.PrA} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {N : ℕ}
    (Z : 𝒜 ⊕ Fin N × σ' → sm16) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (k : σ' → 𝒜 → ℤ)
    (a : (σ ⊕ σ') × Fin n → ℝ≥0) (x : A.M.F) (e δ p p' : ℝ)
    (hrep : S.MatrixCondZModCond P Z (inlInr_103 w w' k) (∑ i : Fin N, inlInr_93 a i) x e p)
    (hgd : valLtOne S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ≤ δ)
    (hp : p' ≤ p) :
    S.MatrixCondZModCond P Z (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) x (e + δ) p' := by
  refine ⟨hrep.1.comp Sum.inl Sum.inl_injective, fun E hE => ?_⟩
  have hEImpl := arithmeticElimInr_2 _ _ _ _ _ hE hp
  have bGt := typCond_2 S P (inlInr_103 (ι := Fin N) w w' k) E hP hrep.1 hE.1
  have hs : S.mvPEqEval (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) P E =
      S.mvPEqEval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E :=
    (bGt.sub (τ := σ) Sum.inl (inlInr_108 (N : ℝ≥0) a)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2))
      Sum.inl_injective (fun β j => by simp [inlInr_108]) fun x hx => ?_).2.symm
  · rw [hs]
    calc dist (A.reduceFil P x) (S.mvPEqEval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E)
        ≤ dist (A.reduceFil P x) (S.mvPEqEval (inlInr_103 w w' k) (∑ i, inlInr_93 a i) P E) +
          dist (S.mvPEqEval (inlInr_103 w w' k) (∑ i, inlInr_93 a i) P E)
            (S.mvPEqEval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E) := dist_triangle _ _ _
      _ ≤ e + δ := add_le_add (hrep.2 E hEImpl) (by rw [(bGt.metric _ _).1]; exact hgd)
  · rcases x with ⟨α | m, j⟩
    · exact absurd ⟨α, rfl⟩ hx
    · rfl

end CardCond_9

open CardCond_9 in
/-- 逐点验证条件 TypCondCardCondCond_3。 -/
theorem cardCond_10 : TypCondCardCondCond_3 := by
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
    have h2 : 2 * ((L.U : ℝ) + 1) * L.h ≤ (L.U : ℝ) ^ 4 * L.h :=
      mul_le_mul_of_nonneg_right (by linarith) hh
    have := ep3.ht
    rw [htop] at this ⊢
    nlinarith
  have hTopEqPosOfNeZero : 0 ≤ L.top := by rw [htop]; positivity
  have hDEqRange : ∑ _i : Fin N, (D + c * L.h + L.S.lamBinEnt) ≤ L.S.TrdegOverCondition := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, real33]
    have hPowEqPowLePowRight_20 : (L.U : ℝ) ^ 14 ≤ (L.U : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (L.U : ℝ) ^ 14 * (D + c * L.h + L.S.lamBinEnt) ≤ (L.U : ℝ) ^ 14 * L.top :=
          mul_le_mul_of_nonneg_left hstepA (by positivity)
      _ ≤ (L.U : ℝ) ^ 16 * L.top := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_20 hTopEqPosOfNeZero
      _ ≤ L.S.TrdegOverCondition := hL.low.2.1
  obtain ⟨x, hElimInlInr, hElimInlInr_2⟩ := hclosedAux L.S (Sum.elim Z V) (inlInr_103 w w' k) (inlInr_93 a)
    (fun i => g i • y) L.ρ (fun _ => D + c * L.h) (fun _ => c * L.ε) _ _ hAddEq_114 hUnivEqHcard hDEqRange hgood
  have hgd : valLtOne L.S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ≤
      N * (L.ε / 5) := by
    have h := inlInr_95 L.S fderivAux_19 N a L.U (by exact_mod_cast ep3.sum)
    have h0 : 0 ≤ valLtOne L.S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) :=
      Real.sqrt_nonneg _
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
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast]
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

/- P.M20900 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

variable {A : SmMask} {n : ℕ} {L : LiftData A n}

private theorem completionEqPos (hU : L.FieldEqSubmatrixCond) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  linarith [hU.size.2.2.2]

private theorem oneLeLam_4 (hU : L.FieldEqSubmatrixCond) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.arithmeticAllDegreesFormLe.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := completionEqPos hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]

private theorem logNonneg_7 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.logA := by
  unfold LiftData.logA
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [oneLeLam_4 hU])) (Nat.cast_nonneg _)

/-- 逐步推得 L.SrLam z a (L.S.κ * D + k' * L.logA) k。 -/
private theorem logAux_31 (hU : L.FieldEqSubmatrixCond) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (hbig : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.SrLam z a (L.S.κ * D + k' * L.logA) k := by
  refine ⟨hcard, hbig, ha, ?_, hk⟩
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  have hJA := oneLeLam_4 hU
  have hValueNonneg_22 : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have hLeRflEq : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hValueNonneg_22 h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.logA ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold LiftData.logA
    have hInfinitePlaceEq_2 : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hLeRflEq hInfinitePlaceEq_2.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold LiftData.top
  nlinarith [mul_le_mul_of_nonneg_left hSigma hl]

private theorem cardLePow_24 (order : RankInjOnCond) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (cardIffValEq (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)

private theorem unfoldLinearIndependentUniqueIffGt (P : A.PrA) : MatrixCond_2 P (fun _ _ : Unit => (1 : A.psIdl)) := by
  unfold MatrixCond_2 IsFrame
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1

private theorem singleAux_25 (j : Fin n) :
    cardIffValEq (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [cardIffValEq]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [cardIffValEq, h', h]

private theorem mulGt_69 (basic : BaseLiftCond) (basicAux_2 : MatrixCondCond_2) (hU : L.FieldEqSubmatrixCond)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.CosDist (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.psIdl)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (basicAux_2 L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.psIdl)) (fun _ => 0) 0 0).1
        unfoldLinearIndependentUniqueIffGt
    exact ((basicAux_2 L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := completionEqPos hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← singleAux_25] at hl
    unfold LiftData.CosDist
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := logNonneg_7 hU
    push_cast
    linarith

private theorem mulGt_47 (basic : BaseLiftCond) (basicAux_2 : MatrixCondCond_2) (hU : L.FieldEqSubmatrixCond)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.psIdl) (hδ : δ ≠ 0)
    (diffExp : logNorm δ ≤ L.J) :
    L.CosDist (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := mulGt_69 basic basicAux_2 hU hB m hm
  have hx := completionEqPos hU
  have hdetAux : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((basicAux_2 L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [hdetAux]; exact hδ) (by rw [hdetAux]; exact diffExp)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.psIdl)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2

/-- 逐点验证条件 CardCondCond_13。 -/
theorem houseBasic : CardCondCond_13 := by
  intro house basic differentiableEq order atTopAlgebraMap mvP4 basicAux_2 A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh hHahnSeriesEq hOneEq_12 hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := completionEqPos hU
  have hJA := oneLeLam_4 hU
  have hY0Aux : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) hHahnSeriesEq
  have diffExp : logNorm δ ≤ L.J := (house δ δ).2.1.trans hlh
  have hcnt := hR.logLeRk
  have hW := mulGt_47 basic basicAux_2 hU hB (by omega) m hmn δ hδ diffExp
  have hbig : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.facBd l
    · change L.x ≤ 3 * L.x
      linarith
  have hCardEqFinrank : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hLeTransEq_29 : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have hInfinitePlaceEqFinrank : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have hok : L.SrLam (Sum.elim z fun _ : Unit => 3 * L.x) (cardIffValEq (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.logA) (c + 2) :=
    logAux_31 hU _ _ _ _ _ (by omega) hbig (cardLePow_24 order _ hLeTransEq_29 (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have hFinitePlaceEqLog := ((basicAux_2 L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 hok hW
  have algMap147 : L.MatAlg (Sum.elim z fun _ : Unit => 3 * L.x) (inlInr_4 w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine atTopAlgebraMap L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, hF1Aux, hMap_2⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact hF1Aux l
    · rw [hMap_2 β]
      simp
  have hAddLeFoldl : L.ParTest (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨hCardEqFinrank, hbig, hLeTransEq_29, hInfinitePlaceEqFinrank, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := mvP4 L hU (Sum.elim z fun _ : Unit => 3 * L.x) (inlInr_4 w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) hAddLeFoldl hm1 algMap147
    hHahnSeriesEq hOneEq_12 hFinitePlaceEqLog
  have hrows : (inlInr_4 w fun _ _ : Unit => δ) =
      Sum.elim (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold LiftData.CosDist at hg
  rw [hrows] at hg
  have hdetAux : (Matrix.of fun b b' : Unit => natDeg (fun b => inlInr_4 w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, natDeg, Fintype.sum_sum_type, inlInr_4]
  have hMulMemAdjoin :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have hLogEq_166 := logAux_31 hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (cardIffValEq (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) hbig
    (cardLePow_24 order _ (fun β => hLeTransEq_29 _) hMulMemAdjoin) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := differentiableEq L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inr b))
    (cardIffValEq (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ hLogEq_166 (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [natDeg, Fintype.sum_sum_type, inlInr_4])
    (by rw [hdetAux]; exact hδ)
    (by rw [hdetAux]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      cardIffValEq (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = cardIffValEq (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [cardIffValEq]
    · simp [cardIffValEq, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.CosDist (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold LiftData.CosDist
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := logNonneg_7 hU
    push_cast
    linarith
  have hupd : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have hUpdateEqBy : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((basicAux_2 L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [natDeg, Fintype.sum_sum_type, inlInr_4]) hbig (by omega) hupd
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)

private theorem arithmeticAllDegreesForm_14 {𝒜 : Type} (Z : 𝒜 → sm16) : saMvP Z Z 0 := by
  simp [saMvP, ResGeo.eventProb]

private theorem rowGt_2 {A : SmMask} {n : ℕ} (K : RealDep A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) :
    TopBotCond (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (IntMetricSpaceMulActionDepClass.int α))
      (fun _ : Unit => K.mvPIffEval σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [natDeg, RealDep.mvPIffEval, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp

/-- 构造满足矩阵条件的 y。 -/
private theorem pderivEqEval3 (typCond_2 : TypCond_2) (lamAux_85 : SubmodDecCond) (lamAux_84 : DepMatrixDepCond) {A : SmMask}
    {n : ℕ} {K : RealDep A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ]
    (Z : σ × K.C → sm16) (z : σ → ℝ) (elimAux_171 : LocMes Z (K.filterAux_4 z) 0)
    (hsize : ∀ α, K.CardAbs (IntMetricSpaceMulActionDepClass.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) :
    ∃ y, A.FamInter (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.erA 90 * K.lam * K.J)) y ∧
      K.S.EvalGtNcard (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.MatrixCondZModCond P Z (K.mvPIffEval σ) (Pi.single i t) y ((t : ℝ) * K.erA 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : LocMes (fun I => Z (α, I)) (fun I => z α + cardAux_18 K.x I) 0 :=
    Arithmetic.E.inrE.unfoldMeasure Z (K.filterAux_4 z) 0 elimAux_171 ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, hlab, hD⟩, B, hB, hrep⟩ := hK.one (IntMetricSpaceMulActionDepClass.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, hRangeEqBy_5, hHdist_2, hyDImpl, hdist⟩ := A.suppLeDist hfin hlab.exComputableCase t
  refine ⟨y, ⟨hRangeEqBy_5, hHdist_2, hyDImpl.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB,
    fun P hP logHt8 => ?_⟩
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

set_option maxRecDepth 4096 in
/-- 逐步推得 0 ≤ z 等条件。 -/
private theorem smallBound {A : SmMask} {n : ℕ} {K : RealDep A n} (hN : K.LamLowDepData) {b : Bool} {z : ℝ}
    (h : K.CardAbs b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, hValueNonneg_30, hLogLeAbcStatement, hW, hW2Impl, hx⟩ := hN.logDetEqMax
  have hJA := hN.valuePos_3
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.powBoundAux_20 hJA.le (by norm_num)
  have relIndexAux_2 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self hJA.le (hN.oneLeLam 60)
  have hr : (0 : ℝ) ≤ K.r := Nat.cast_nonneg _
  rw [pow_zero, div_one] at h12
  cases b with
  | true =>
    have hz : z = K.realAux_2 := by simpa [RealDep.CardAbs] using h
    subst hz
    constructor <;> linarith
  | false =>
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.realAux_5 + i * K.L := by
      simpa [RealDep.CardAbs] using h
    have hL := hN.valuePos_8
    have hSMembership_4 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have hiL : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right hSMembership_4 hL.le
        _ = K.J + K.L := by rw [add_mul, hN.powEq_14, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left hJA.le (hN.powBd2 12) (hN.relLe (by norm_num))
    have hxr : 0 ≤ 2 * K.x * K.r := by positivity
    have hPowEqDivNonneg : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJA.le (hN.powBd2 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith

private theorem affineHeightEqSum {A : SmMask} {n : ℕ} (K : RealDep A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.affHt z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [RealDep.affHt, Ultralimits.eNNRealLeMetric, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring

set_option maxRecDepth 4096 in
/-- 逐步推得条件 HeightTransferCond_7。 -/
theorem hsizeHcard_2 : HeightTransferCond_7 := by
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
  have hSLeMul_2 : ∑ i, ((a i : ℝ) * c i + K.S.lamBinEnt) =
      K.affHt z a + (∑ i, (a i : ℝ)) * (K.erA 90 * K.lam * K.J) + N * K.S.lamBinEnt := by
    rw [affineHeightEqSum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [hCEqAdd, mul_add]
    rfl
  have hmgAux : (N : ℝ) * K.S.lamBinEnt ≤ K.J := by
    calc (N : ℝ) * K.S.lamBinEnt ≤ N * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.lamBinEnt (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (hPowEq_183.trans (hN.relLe (by norm_num)))
            (div_nonneg hJA.le (hN.powBd2 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.powBd2 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have hLamEqBy_18 : (∑ i, (a i : ℝ)) * (K.erA 90 * K.lam * K.J) ≤ K.erA 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.erA 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.erA 90 * K.lam * K.J) :=
          mul_le_mul_of_nonneg_right hsum (by have := hN.valPos4 90; positivity)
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
  have htermA : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤
      K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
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
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htermA i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.starPos; positivity)
  have hPowBd73 : K.affHt z a + K.erA 60 * K.lam * K.J ≤ K.D₁ := by
    have hOneEq_13 : K.erA 60 ≤ K.lam := (hN.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have pointsAux_17 : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.powLeF (by norm_num)
    have h1 := hN.oneLeLam 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) =
        4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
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
  have isLtAux_6 : N * R ≤ K.S.ratFuncSubmodule :=
    (real33.trans hLeMulOfPosLeftEq_2).trans ((Nat.le_mul_of_pos_left _ (hN.oneLePow 200)).trans hN.low.1)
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
    have hsplit : ∑ i, ((a i : ℝ) * K.erA 90 + 2 + K.S.algIndepEqZero) =
        (∑ i, (a i : ℝ)) * K.erA 90 + N * (2 + K.S.algIndepEqZero) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← hXEq_2]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.erA 90 ≤ K.erA 62 :=
      (mul_le_mul_of_nonneg_right hsum (hN.valPos4 90).le).trans_eq
        (hN.powEq_4 (by norm_num : 90 = 62 + 28))
    have hOneBound_25 : K.Q ^ 44 ≤ K.ρ₀ :=
      ((Nat.pow_le_pow_right (by linarith [hN.hLe_4]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ hSizeLePow)).trans hN.cardGt2.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast hOneBound_25)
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
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right hPowEq_183 (div_nonneg hμ (hN.powBd2 20).le)).trans_eq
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
    ⟨⟨hSingle_5, hSingle_6.mono (by rw [one_mul]; exact real33.trans hLeMulOfPosLeftEq_2), ?_⟩, B, ?_, fun P hP logHt8 => ?_⟩,
    hxD.trans hDEqRange⟩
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
end

/- P.M82094 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH dep3 DepCond_2)
open Arithmetic.G (InrD mat2)

namespace ToBlocksCond

private theorem existsDepSubmatrixEq {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : InrD dep, G.InrD.submatId b₀ = l ∧ G.InrD.matDep b₀ = 0 ∧ ∀ β : InrD dep, G.InrD.submatId β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

private theorem depAux_47 {n o : ℕ} (ho : o < n) (i : ℕ) :
    (dep3 (n := n) o i : Fin n → ℝ≥0) = infA ⟨o, ho⟩ i := by
  funext j
  unfold dep3 infA
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

variable {A : SmMask} {n : ℕ}

private theorem addNeRat (K : RealDep A n) (c d : K.C → ℤ) : K.val (c + d) = K.val c + K.val d := by
  simp [RealDep.val, add_mul, Finset.sum_add_distrib]

private theorem valEqZero2 (K : RealDep A n) : K.val (0 : K.C → ℤ) = 0 := by
  simp [RealDep.val]

private theorem singleEq_48 (K : RealDep A n) (m : ℤ) : K.val (Pi.single (∅ : K.C) m) = (m : A.psIdl) := by
  simp [RealDep.val, Pi.single_apply, K.hMonEqOne]

private theorem matrixEqMatrixDep {ι : Type} [DecidableEq ι] (K : RealDep A n) {dep : ι → ℕ} {l : ι}
    {b₀ : InrD dep} (hb₀ : G.InrD.submatId b₀ = l) (huniq : ∀ β : InrD dep, G.InrD.submatId β = l → β = b₀)
    (z z' : ι → K.C → ℤ) (c : A.psIdl) (hoff : ∀ l', l' ≠ l → z' l' = z l')
    (hvalAux : K.val (z' l) = K.val (z l) + c) :
    matrixAux_31 (fun _ : Unit => ((b₀, false) : mat2 dep)) (fun _ => (b₀, true)) (fun _ => c)
      (matrixDep_4 K dep z) = matrixDep_4 K dep z' := by
  funext x x'
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [matrixAux_31, matrixDep_4, G.rkE]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp only [matrixAux_31, matrixDep_4, G.rkE, hb₀, hvalAux, Finset.univ_unique, Finset.sum_singleton,
        ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hl : G.InrD.submatId β ≠ l := fun h => hβ (huniq β h)
      have hNeA : ((b₀, false) : mat2 dep) ≠ (β, false) := fun h => hβ (Prod.mk.inj h).1.symm
      simp [matrixAux_31, matrixDep_4, G.rkE, hNeA, hoff _ hl]

private theorem relLeOne (X Y : A.M.Sub Unit) : RLat.rel X Y ≤ 1 := by
  have mass : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have h₁ := CRL.leTopNonnegLe X
  have h₂ := CRL.padicNonneg (X ⊓ Y)
  rw [RLat.rel]
  linarith

/-- 给出 varLocalHeight (K.val c) 的上界。 -/
private theorem addBound_359 (house : NumFieldExpCond_2) (K : RealDep A n) (hN : K.LamLowDepData) (c : K.C → ℤ) (X : ℝ)
    (hX : 0 ≤ X) (hc : ∀ I, |(c I : ℝ)| ≤ Real.exp X) :
    varLocalHeight (K.val c) ≤ X + 2 * (K.J / K.Q) + 1 := by
  have isCoprimeIdeal_4 : 0 ≤ K.J / K.Q := div_nonneg hN.valuePos_3.le hN.starPos.le
  have htermA : ∀ I, varLocalHeight ((c I : A.psIdl) * K.mon I) ≤ X + K.J / K.Q := fun I => by
    have h₁ := (house ((c I : ℤ) : A.psIdl) (K.mon I)).2.2.1
    have h₂ := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 (c I) X hX (hc I)
    have h₃ := hN.field.2.2 I
    linarith
  have hsum := ((house (0 : A.psIdl) 0).2.2.2.2.2.2.2.2 (fun I => (c I : A.psIdl) * K.mon I)
    (X + K.J / K.Q) (by positivity) htermA).1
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

set_option maxRecDepth 4096 in
private theorem lenLeMul {K : RealDep A n} (hN : K.LamLowDepData) {len G lieSubalgebraLieSpan r : ℝ}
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

/-- 用线性估计证明 mid ≤ 5 * K.erA 5 * K.J。 -/
private theorem midLeMul {K : RealDep A n} (hN : K.LamLowDepData) {mid Lw rangeNatDegree_2 logDet hg lamBinEnt : ℝ}
    (hk : (1 : ℝ) ≤ K.k) (h0 : 0 ≤ mid) (hL : K.k * K.erA 4 ≤ Lw)
    (hAlgebraMapLeT : Lw * mid ≤ K.k * rangeNatDegree_2 - logDet + lamBinEnt) (hHL : K.k * (hg - 3 * K.erA 9 * K.lam * K.J) ≤ logDet)
    (hDx : rangeNatDegree_2 ≤ hg + K.erA 60 * K.lam * K.J) (hmgAux : lamBinEnt ≤ K.J) : mid ≤ 5 * K.erA 5 * K.J := by
  have hValueEqZero_15 : (0 : ℝ) < K.k := one_pos.trans_le hk
  have hIdealEqBy := hN.valuePos_3
  have hprodA : K.erA 4 * K.erA 5 = K.erA 9 * K.lam := RealDep.LamLowDepData.mulEqLam 4 5
  have hKBound_5 : K.J ≤ K.k * K.erA 9 * K.lam * K.J := by
    have h₂ : (1 : ℝ) ≤ K.k * K.erA 9 * K.lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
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

/-- 清除分母后证明 hValEqEq_6 ≤ 3 * K.erA 2 * K.J。 -/
private theorem primrecSuccNonneg_7 {K : RealDep A n} (hN : K.LamLowDepData)
    {hValEqEq_6 shapeAux_4 shapeAux_3 shapeAux_2 shapeAux_5 G r₁ r₂ d₁ d₂ : ℝ} (t₁ : hValEqEq_6 ≤ shapeAux_4 + shapeAux_3) (t₂ : shapeAux_3 ≤ shapeAux_2 + shapeAux_5)
    (l₁ : shapeAux_4 ≤ G * r₁) (l₂ : shapeAux_5 ≤ G * r₂) (hmid : shapeAux_2 ≤ 5 * K.erA 5 * K.J)
    (hG : G ≤ K.Q * K.lam * (3 * K.J)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₁ : r₁ ≤ d₁)
    (hd₂ : r₂ ≤ d₂)
    (dA : d₁ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + (1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.erA 4) / K.lam) +
      1 / (K.Q : ℝ) ^ 60))
    (dBImpl : d₂ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + 2 * (5 * K.erA 4) / K.lam + 1 / (K.Q : ℝ) ^ 32 +
      1 / (K.Q : ℝ) ^ 60)) : hValEqEq_6 ≤ 3 * K.erA 2 * K.J := by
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

set_option maxRecDepth 4096 in
/-- 分情况证明条件 DepCondLiouvilleCond_6。 -/
theorem varArithDep_8 : DepCondLiouvilleCond_6 := by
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
  have hSubAux : ∀ X Y : A.M.Sub Unit,
      A.B.indepCondNorm a.q (u ^ G₀) X Y ≤ G₀ * logNorm u * RLat.rel X Y := by
    intro X Y
    rw [← depShape]
    exact (hBGtEq_8 X Y huG).2
  have hadm2 : ∀ z' : ι → K.C → ℤ, a.IntLog z' → ExpLogCond K a.q a.PrimrecConstCond 2 z' := by
    intro z' h l' I
    have h₁ := h l' I
    have h₂ : (0 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
      positivity
    simp only [Nat.cast_one, one_mul] at h₁
    push_cast
    linarith
  have hValueNonneg_92 : 0 ≤ logNorm u := (house u 0).1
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
    have hq1Aux : (1 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' :=
      one_le_pow₀ (by exact_mod_cast a.q.2.one_lt.le)
    have he1 : Real.exp K.realAux_2 ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 hRealEqBy_4
    have hB : (0 : ℝ) ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := (Real.exp_pos _).le
    have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
    have hsingle : |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| ≤
        ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
      by_cases hl' : l' = l
      · subst hl'
        by_cases hI : I = ∅
        · subst hI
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
      _ ≤ 2 * (((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l' * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by linarith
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
    have e₁ : (fun j : Fin n => G.wt dep s 0 (((b₀, false) : mat2 dep), j)) =
        dep3 (G.InrD.matDep b₀) (0 + 1) := by
      funext j
      simp [G.wt, dep3, hSigAux_4, hsbAux]
    have e₀ : (fun j : Fin n => G.wt dep s 0 (((b₀, true) : mat2 dep), j)) =
        dep3 (G.InrD.matDep b₀) 0 := by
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
    have hX : 0 ≤ a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 := by positivity
    have hb := ToBlocksCond.addBound_359 house K hN (z l) _ hX (fun I => by
      have h₁ := hz l I
      simp only [Nat.cast_one, one_mul] at h₁
      have hq : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
      rwa [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hq _)])
    have h₁ := (a.valuationBound l).2
    have h₂ : K.J / K.Q ≤ K.J / 100 := div_le_div_of_nonneg_left hIdealEqBy.le (by norm_num) hN.leTransOnePosLe
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J / K.Q :=
      div_le_div_of_nonneg_left hIdealEqBy.le hQPos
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
  have hcondImpl : ∀ β, s β ≤ (0 : InrD dep → ℝ≥0) β ∨
      Function.update z l 0 (G.InrD.submatId β) = (0 : ι → K.C → ℤ) (G.InrD.submatId β) := by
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
  have hAevalEq_42 : -(⌈K.erA 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.subMemL s 0 b ∧
      (c : ℝ) / K.k - V.subMemL s 0 b ≤ 0 := by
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
  have hSigEqBy : |(((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.subMemL s 0 (b - g)| ≤
      5 * K.erA 4 := by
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
  have hLamEq_34 : (G₀ : ℝ) * logNorm u ≤ K.Q * K.lam * (3 * K.J) :=
    mul_le_mul hGLeLam logNumField_4 hValueNonneg_92 (mul_nonneg hQPos.le hN.lamStrictBd.le)
  have hd₁ := RLat.relBd10 (V.val ⟨z, s, 0, b⟩) ((C.rHBd 0).step c)
  have hd₂ := RLat.relBd10 ((C.rHBd (-K.val (z l))).step ((c : ℝ) - G₀ * K.k))
    (V.val ⟨0, s, 0, b - g⟩)
  exact ToBlocksCond.primrecSuccNonneg_7 hN (bGt.len.triA _ _ _ _ _ huG) (bGt.len.triA _ _ _ _ _ huG)
    (hSubAux _ _) (hSubAux _ _) hmid hLamEq_34 (RLat.relNonneg _ _) (RLat.relNonneg _ _) hd₁ hd₂
    dA dBImpl

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M30693 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submodAux_21)
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
open Function

namespace MapFstMapSndTheory

section Extend
variable {A : SmMask} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem extendEqSum {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0) (F : σ' → ℝ) :
    ∑ x, ((Function.extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hx]
    simp
  · rw [hf.extend_apply]

theorem mapFstMapSndEq {f : σ → σ'} (hf : Injective f) (κ : ℝ) (p q : σ × Fin n) :
    cardEqT σ' n κ (Prod.map f id p) (Prod.map f id q) = cardEqT σ n κ p q := by
  simp only [cardEqT, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]

theorem extendEqSum_2 (S : SubRead A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0)
    (b : σ' × Fin n → ℝ) :
    singleLe S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, cardEqT σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold singleLe
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact extendEqSum hF w _

theorem extendEq_2 (S : SubRead A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    valLtOne S (Function.extend (Prod.map f id) w 0) 0 = valLtOne S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [valLtOne, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [extendEqSum_2 S hf]
  unfold singleLe
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := extendEqSum hF w fun y => cardEqT σ' n S.κ (Prod.map f id p) y
  simp_rw [mul_comm (cardEqT σ' n S.κ (Prod.map f id p) _)]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mapFstMapSndEq hf]
  ring

end Extend

section ComputableFactorialCond
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem affineHeightEqSum (K : RealDep A n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.affHt z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold RealDep.affHt Ultralimits.eNNRealLeMetric
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem mulLeLam_5 {K : RealDep A n} (hK : K.LamLowDepData) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q)
    (hz0Aux : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.hValueNonneg_3
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.zilberHeights.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.starPos.le
  exact mul_le_mul h1 hz hz0Aux (mul_nonneg hK.starPos.le (by positivity))

set_option maxRecDepth 5000 in
/-- 用反证法证明和式的比较关系。 -/
theorem depBd2 {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.LamLowDepData)
    (R : RangeInclusionDepDepData K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : InrD dep → ℝ≥0) (p : mat2 dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep (algMap K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.hValueNonneg_3
  have hJA := hK.valuePos_3.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJA (hK.powBd2 12).le
  have relIndexAux_2 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left hJA (hK.powBd2 12) (hK.relLe (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left hJA (hK.powBd2 13) (hK.relLe (by norm_num))
  have hValueNonneg_25 : 0 ≤ ℓ := by linarith
  have hDepEqBy : 0 ≤ ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y *
      (aevalEqCoeff K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (aevalEqCoeff K dep τ y).2
    unfold cardEqT
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨⟨β, b⟩, j⟩ := p
  -- 按条件 hW 是否成立分支。
  by_cases hW : (G.wt dep s t ((β, b), j) : ℝ) = 0
  · rw [hW]
    simp
  have hj : (j : ℕ) = G.InrD.matDep β := by
    by_contra hj
    apply hW
    simp [G.wt, hj]
  have hPolyGtMap : 0 ≤ (G.wt dep s t ((β, b), j) : ℝ) := (G.wt dep s t ((β, b), j)).2
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := by
    have : (j : ℕ) + 1 ≤ n := j.isLt
    exact le_trans (by exact_mod_cast this) hK.addBoundPowPosLe
  have hm0 : 0 ≤ ((j : ℕ) : ℝ) + 1 := by positivity
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep (algMap K dep τ (β, b)) ≤
      ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, b), j)) y *
          (aevalEqCoeff K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ
            (Prod.map (algMap K dep τ) id ((β, b), j)) y * (aevalEqCoeff K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) :=
              mul_le_mul_of_nonneg_left hc hPolyGtMap
      _ = _ := by ring
  cases b with
  | true =>
    have maxNonneg_9 : logLeRk2 K dep (algMap K dep τ (β, true)) = K.realAux_2 := rfl
    rw [maxNonneg_9]
    have hz : K.realAux_2 ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.logDetEqMax.2.2.1
      have := hK.logDetEqMax.2.1
      linarith
    have := mulLeLam_5 hK hm0 hm (zero_le_one.trans hK.logDetEqMax.1) hz
    have := mul_nonneg hValueNonneg_25 hDepEqBy
    linarith
  | false =>
    have hrrAux := R.ringHomMembership_2 (G.InrD.submatId β)
    have htLeRk : logLeRk2 K dep (algMap K dep τ (β, false)) = K.realAux_5 + (rangeInc K τ (G.InrD.submatId β) : ℝ) * K.L :=
      R.hDepEqAdd β _ hrrAux.2.1
    rw [htLeRk]
    set r : ℝ := (rangeInc K τ (G.InrD.submatId β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have htermA : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, false), j)) y *
            (aevalEqCoeff K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => cardEqT (toLexA K dep) n K.S.κ
        (Prod.map (algMap K dep τ) id ((β, false), j)) y * (aevalEqCoeff K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (aevalEqCoeff K dep τ y).2
          unfold cardEqT
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (algMap K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.hDepEqTop, cardEqT, Prod.map_fst, Prod.map_snd, id_eq, ite_true, min_self, dep3, hj, hr]
      push_cast
      ring
    have hMulEqMulLeMulOfNonnegLeft_2 : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, false), j)) y *
            (aevalEqCoeff K dep τ y : ℝ) :=
      mul_le_mul hℓ htermA (mul_nonneg (mul_nonneg hm0 hκ) hr0) hValueNonneg_25
    have hz0Aux : 0 ≤ K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.logDetEqMax.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.logDetEqMax.2.2.2.2.2)
          (Nat.cast_nonneg _)
      have := hK.logDetEqMax.1
      have := mul_nonneg hr0 (div_nonneg hJA (hK.powBd2 60).le)
      linarith
    have hz : K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.logDetEqMax.2.2.2.2.1
      have hr2Aux : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (rangeInc K τ (G.InrD.submatId β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hrrAux.2.1
        have := hK.oneLeLam 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) :=
              mul_le_mul_of_nonneg_right hr2Aux (div_nonneg hJA (hK.powBd2 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by
            rw [hK.powEq_15 K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 :=
          hK.powBoundAux_20 hJA (by norm_num)
      linarith
    have hc := mulLeLam_5 hK hm0 hm hz0Aux hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.realAux_5 + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith

end ComputableFactorialCond

end MapFstMapSndTheory

open MapFstMapSndTheory in
/-- 逐步推得条件 DepCondHeightTransferCond_4。 -/
theorem depInjective : DepCondHeightTransferCond_4 := by
  intro _ injectiveAlgebraMap_26 err15 A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := injectiveAlgebraMap_26 K dep τ hK hS
  have hG := (err15 K dep τ hK hS).depAux_13 N s t hst
  have hF : Injective (Prod.map (algMap K dep τ) (id : Fin n → Fin n)) :=
      R.injectiveAux_2.prodMap injective_id
  refine ⟨Function.extend (Prod.map (algMap K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_,
      fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [extendEq_2 K.S R.injectiveAux_2]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.starPos hK.lamStrictBd
    nlinarith
  · rw [extendEqSum_2 K.S R.injectiveAux_2]
    have hκ := K.S.hValueNonneg_3
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.starPos.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.valuePos_3.le (hK.powBd2 12).le))
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.affHt (logLeRk2 K dep ∘ algMap K dep τ) (G.wt dep s t) =
        ∑ p : mat2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
            ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep (algMap K dep τ p.1))) := by
      rw [affineHeightEqSum, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : mat2 dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ) =
        ∑ p : mat2 dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (depBd2 hK R hℓ s t p) inlInr
    simp_rw [mul_add] at h3
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ p : mat2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
          ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.erA 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            ∑ p : mat2 dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg inlInr hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.erA 10 * K.lam * K.J) := by
            rw [hK.powEq_15 K.J (a := 2) (i := 10) (j := 12) rfl, RealDep.LamLowDepData.lamEq_4]
            ring
    rw [mul_sub, h1, h2]
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)

private theorem negAddRevEq_2 {L : Type*} [CRL L] (u w : L2F L) : (APF.RMA.box u.negShift w.negShift) = (APF.RMA.box u w).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2,
    RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]

/-- 用多项式估计证明 √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12)。 -/
private theorem mulLePow_29 {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0Aux : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]

/-- 清除分母后证明条件 DepCondCond_5。 -/
theorem varArithDep_3 : DepCondCond_5 := by
  intro liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ hK hS R q m hg ω hω hclAux x hx
  have hR := liouvilleAux K dep τ hK hS
  have hG := liouvilleAux_4 K dep τ hK hS
  have L := liouvilleAux_2 K hK R.F (K.mvPIffEval (mat2 dep))
  have evalEqZero_3 : K.S.FamA R.F ((10 : ℕ) * K.π) :=
    ((liouvilleAux_5 K hK).2 R.F (logLeRk2 K dep ∘ algMap K dep τ) R.depFilter hR.card.2.2).1
      (fun α => (hR.size (algMap K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.ssrMvP R.F (K.mvPIffEval (mat2 dep)) (polyMvP K dep τ ω) (R.Θ ω) (K.erA 60) 100 1 := R.depMatrix ω
  have hxNAux := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have hLtOfLeOfLtEq_3 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.powBoundAux_13 (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.oneLePow 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have hMulEqZeroE : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.powBoundAux_13 (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  have hLiouvilleEq := liouvilleAux_3 K hK R.F _ _ _ _ _ _ _ 100 10 _ _ evalEqZero_3 hΘ hxNAux (by norm_num) (by norm_num) hLtOfLeOfLtEq_3
  have derivationRatFunc_2 := liouvilleAux_3 K hK R.F _ _ _ _ _ _ _ 10 10 _ _ evalEqZero_3 hx hx (by norm_num) (by norm_num) hMulEqZeroE
  have hTotalDegreeEqBy_2 := liouvilleAux_3 K hK R.F _ _ _ _ _ _ _ 100 100 _ _ evalEqZero_3 hΘ hΘ (by norm_num) (by norm_num) q0
  have hOneDistinct_2 : ∀ β : InrD dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.InrD.submatId β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.InrD.submatId β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have subA6 := (hG.depAux_13 1 0 (fun β => ω (G.InrD.submatId β)) hOneDistinct_2).1
  simp only [Nat.cast_one, one_smul, one_mul] at subA6
  have hRealEq_3 := hG.realAux_19 ω hω
  have hLam_6 := hG.hDepLeLam ω
  have hQ := hK.leTransOnePosLe
  have hlam := hK.lamBound_3
  have hJA := hK.valuePos_3
  have hL0Aux := hK.valuePos_8
  have hZeroLeEq := (hK.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hZeroLeEq_3 := (hK.powLeLeOneInvPosLe (Nat.zero_le 50)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hZeroLeEq_4 := (hK.powLeLeOneInvPosLe (Nat.zero_le 37)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hLamNonneg_2 : 0 ≤ K.lam := hK.lamStrictBd.le
  have hLamEqBy_10 : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.powLeF (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg_2
  have hLamEqBy_8 : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.powLeF (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg_2
  have ctbleAlgNums : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ hLamNonneg_2
  have mat52 : ((K.Q ^ 13 : ℕ) : ℝ) * K.erA 50 = K.erA 37 := by
    rw [Nat.cast_pow]; exact hK.powEq_4 rfl
  have hnx : radius x.negShift ≤ K.Q * K.lam := by
    have := (abs_le.1 derivationRatFunc_2.2.2.1).2
    linarith
  have hnt : radius (R.Θ ω).negShift ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 hTotalDegreeEqBy_2.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 hLiouvilleEq.1).2
    linarith
  have hdc : dist (R.Θ ω).negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (L2F.distBd2 (show APF.totalRank (A.M.Sub Unit) = 1 from A.eNNRealLeMetric) _ _).trans hD
  have isIntegralAux_183 : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift := L2F.eqNeSimpEq _ _
  rw [isIntegralAux_183] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have diffExp : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have hIntegrableEq : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.logDetEqMax.1))
  have hValueNonneg_33 := hg.lo
  have real67 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.erA 11 * K.J := by
    simp only [RealDep.L, RealDep.LamLowDepData.lamEq_4]; field_simp
  have hAddEqFromBlocks : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.powEq_14
  have hLam_3 : K.erA 11 ≤ K.erA 10 := hK.powLeLeOneInvPosLe (by norm_num)
  have hValuePosEq_2 := hK.valPos4 10
  have hValuePosEq := hK.valPos4 11
  have triA : radius (R.Θ ω).negShift ≤ (K.Q : ℝ) ^ 13 * radius x.negShift + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : radius (R.Θ ω).negShift ≤ dist (R.Θ ω).negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) +
        radius (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) := dist_triangle _ _ _
    rw [RMA.val3, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.sub19 q m ω) (R.mvPEqEval q m) ≤ m * radius (R.Θ ω).negShift := by
      unfold DepSmDep.sub19 DepSmDep.mvPEqEval
      rw [RMA.boxE]
      refine ((A.natNeEval2 q).intgIdL _ _).1.trans_eq ?_
      rw [← negAddRevEq_2, dist_comm, RMA.dist4, L2F.eqNeSimpEq, RMA.val3,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd diffExp.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * radius (R.Θ ω).negShift ≤ K.L * radius (R.Θ ω).negShift :=
      mul_le_mul_of_nonneg_right hIntegrableEq (valNN _)
    have h₃ := mul_le_mul_of_nonneg_left triA hL0Aux.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * radius x.negShift + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * radius x.negShift + 8 / 10 * (K.erA 11 * K.J) := by
      rw [← real67, ← hAddEqFromBlocks]; ring
    have h₅ : K.erA 11 * K.J ≤ K.erA 10 * K.J := mul_le_mul_of_nonneg_right hLam_3 hJA.le
    have h₆ : 0 ≤ K.erA 11 * K.J := by positivity
    linarith
  ·
    unfold DepSmDep.sub19 DepSmDep.mvPEqEval
    rw [RMA.boxE]
    have g1 := K.S.bGt.twist.mvPEqLam q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at g1
    have my : K.SubmodCond_8 1 R.y₀ := R.inlDep.1
    have mΘ : K.SubmodCond_8 1 (R.Θ ω) := (R.depMatrix ω).1
    have g2 := K.S.bGt.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.hLe_4]) _)
    rw [NNReal.coe_natCast] at g2
    have hLogEqBy_32 : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.scalarIm q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      hclAux.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.matrixSupportMonom q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * radius (R.Θ ω).negShift ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [hLogEqBy_32] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * radius (R.Θ ω).negShift ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * radius (R.Θ ω).negShift ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := mulLePow_29 hK.starPos hm1 (valNN _) hcd
    have powEqMul : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [RealDep.L]; field_simp
    have powEqMul2 : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.erA 11 * K.J) := by
      simp only [RealDep.L, RealDep.LamLowDepData.lamEq_4]; field_simp
    have hPowEqBy_48 : K.J / (K.Q : ℝ) ^ 43 ≤ K.erA 11 * K.J := by
      have h₁ : K.erA 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [RealDep.LamLowDepData.lamEq_4]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right hlam (by positivity)
      have h₃ : K.erA 43 * K.J ≤ K.erA 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.powLeLeOneInvPosLe (by norm_num)) hJA.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12 := by
      have := valNN (R.Θ ω).negShift
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.erA 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right hIntegrableEq hS1
      have h₂ : radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ hL0Aux.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have hValLeOne := valNN v.negShift
    set cd := A.B.matrixSupportMonom q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with hCEqAdd
    have hSquarefreeEq_2 : Real.log (q : ℕ) * (radius v.negShift * √(2 * cd)) ≤
        radius v.negShift * (28 / 10 * (K.erA 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg diffExp.le hValLeOne)
      have h₂ := mul_le_mul_of_nonneg_left hS2 hValLeOne
      calc Real.log (q : ℕ) * (radius v.negShift * √(2 * cd))
          = Real.log (q : ℕ) * radius v.negShift * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * radius v.negShift *
            (m * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12)) := h₁
        _ = radius v.negShift * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := RMA.matLeDist v.negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift (R.Θ ω).negShift
    rw [isIntegralAux_183, RMA.matE2, cN] at hip
    have hDistEqBy_5 : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) (R.Θ ω).negShift ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (radius v.negShift * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) (R.Θ ω).negShift) ≤
        radius v.negShift * (8 / 10 * (K.erA 11 * K.J)) := by
      have h₁ := mul_le_mul hIntegrableEq (mul_le_mul_of_nonneg_left hDistEqBy_5 hValLeOne) (mul_nonneg hValLeOne dist_nonneg)
        hL0Aux.le
      calc _ ≤ K.L * (radius v.negShift * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = radius v.negShift * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [real67]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← hAddEqFromBlocks]; exact mul_le_mul_of_nonneg_right hIntegrableEq (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right hValueNonneg_33 (pow_pos hK.starPos 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [RealDep.L]; field_simp
      linarith
    have hPowEqDivPos : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos hJA (pow_pos hK.starPos 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hMatrixEq_19 := RMA.matLeMul v.negShift x.negShift
    have powEq_9 : -(radius v.negShift * (K.erA 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift| ≤
          K.J / (K.Q : ℝ) ^ 47 * (radius v.negShift * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (hMatrixEq_19.trans (mul_le_mul_of_nonneg_left hnx hValLeOne)) (abs_nonneg _)
          hPowEqDivPos.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (radius v.negShift * (K.Q * K.lam)) =
          radius v.negShift * (K.erA 46 * K.J) := by
        rw [RealDep.LamLowDepData.lamEq_4]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift)
      linarith
    have hE : K.erA 46 * K.J + 36 / 10 * (K.erA 11 * K.J) ≤ K.erA 10 * K.J := by
      have h₁ : K.erA 46 * K.J ≤ K.erA 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.powLeLeOneInvPosLe (by norm_num)) hJA.le
      have h₂ : 100 * K.erA 11 * K.J ≤ K.erA 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.mulBoundAux_6 (by norm_num)) hJA.le
      have h₃ : 0 ≤ K.erA 11 * K.J := by positivity
      linarith
    have hEImpl := mul_le_mul_of_nonneg_left hE hValLeOne
    have subalgebraCoreCondition := mul_le_mul_of_nonneg_left g1 diffExp.le
    have hIsIntegralEqBy_4 := mul_le_mul_of_nonneg_left hip hu0
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M27666 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)

private theorem negAddRevEq_4 {L : Type*} [CRL L] (u v : L2F L) :
    (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]

private theorem addBound_382 {A : SmMask} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    radius (APF.RMA.box y ((k : ℝ≥0) • L2F.ofLatEl T)).negShift ≤ radius y.negShift + k := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have h₁ : radius (L2F.ofLatEl T) ≤ 1 := by
    have h₂ := (L2F.leTopNonnegLe T).trans_eq hm
    rw [← L2F.pow5] at h₂
    nlinarith [valNN (L2F.ofLatEl T)]
  have h₃ := (L2F.rBd2 hm (L2F.ofLatEl T)).trans h₁
  rw [← negAddRevEq_4, L2F.eqNeSimpEq]
  have h₄ : radius (APF.RMA.box y.negShift ((k : ℝ≥0) • (L2F.ofLatEl T).negShift)) ≤
      radius y.negShift + radius ((k : ℝ≥0) • (L2F.ofLatEl T).negShift) := by
    simpa [RMA.radius] using RMA.distBd y.negShift ((k : ℝ≥0) • (L2F.ofLatEl T).negShift) 0 0
  rw [val3, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith

/-- 以 k * K.erA 3 为上界。 -/
private theorem lamLeMul {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) (k casesZero ny : ℝ)
    (hk₁ : K.erA 4 ≤ k) (hk₂ : k ≤ 2 * K.erA 4) (hnx : casesZero ≤ K.Q * K.lam) (hny : ny ≤ casesZero + k) :
    K.erA 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.erA 60 + k / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero) + K.erA 40 +
      2 * K.erA 9 * K.lam + k ^ 2 / 2 + K.erA 10 * (2 * casesZero + k) + 1 / (K.Q : ℝ) ^ 60 ≤
        k * K.erA 3 := by
  have hlam := hK.lamStrictBd
  have hk0Aux : 0 ≤ k := (hK.valPos4 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.erA 60 = K.erA 49 := hK.powEq_4 rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.erA 19 = K.erA 8 := hK.powEq_4 rfl
  have e3A : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.erA 19 := by
    rw [div_le_iff₀ (hK.powBd2 15)]
    have : (K.Q : ℝ) ^ 15 * K.erA 19 = K.erA 4 := hK.powEq_4 rfl
    linarith
  have e4 : K.lam * K.S.algIndepEqZero ≤ K.erA 60 :=
    calc K.lam * K.S.algIndepEqZero ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 hlam.le
      _ = K.erA 60 := by rw [RealDep.LamLowDepData.lamEq_4]; ring
  have f1 := mul_le_mul_of_nonneg_left e3A (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left e4 (hK.powBd2 11).le
  have f3A : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.erA 19) = 2 * K.lam * K.erA 8 := by rw [← e2]; ring
  have f4 : (K.Q : ℝ) ^ 11 * K.lam * (K.erA 60 + k / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero) =
      K.lam * ((K.Q : ℝ) ^ 11 * K.erA 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.algIndepEqZero) := by ring
  have subNeZero := (hK.valPos4 10).le
  have a1 := mul_le_mul_of_nonneg_left hny subNeZero
  have a2 := mul_le_mul_of_nonneg_left hnx subNeZero
  have hMulEqZeroE : (K.Q : ℝ) * K.erA 10 = K.erA 9 := hK.addEq_58 9
  have a3 : K.erA 10 * (K.Q * K.lam) = K.erA 9 * K.lam := by rw [← hMulEqZeroE]; ring
  have a4A := mul_le_mul_of_nonneg_left hk₂ hk0Aux
  have b1A : 1 / (K.Q : ℝ) ^ 60 ≤ K.erA 60 := by
    rw [RealDep.LamLowDepData.lamEq_4]; gcongr; exact hK.lamBound_3
  have c1 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 3 < 4 by norm_num)) hk0Aux
  have c2 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 3 < 10 by norm_num)) hk0Aux
  have c3A := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 8 < 9 by norm_num)) hlam.le
  have ofNatH := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 7 < 8 by norm_num)) hlam.le
  have ofNat2 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 7 < 49 by norm_num)) hlam.le
  have dvdRflAlg := hK.mulBoundAux_6 (show 7 < 40 by norm_num)
  have dvdRflMk := hK.mulBoundAux_6 (show 7 < 49 by norm_num)
  have htRkBd := hK.mulBoundAux_6 (show 7 < 60 by norm_num)
  have mkHu : K.erA 7 ≤ K.lam * K.erA 7 := le_mul_of_one_le_left (hK.valPos4 7).le hK.lamBound_3
  have p1 : K.erA 4 * K.erA 3 = K.erA 7 * K.lam := RealDep.LamLowDepData.mulEqLam 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.valPos4 3).le
  have valuePosOneNeZero : 0 ≤ K.lam * K.erA 7 := mul_nonneg hlam.le (hK.valPos4 7).le
  rw [f4, e1]
  linarith

set_option maxRecDepth 5000 in
/-- 逐步推得条件 DepCondCond_23。 -/
theorem depMatrix_3 : DepCondCond_23 := by
  intro hCardEqCardLeUniv hMk aevalCoeff_5 hBallMembership_2 hPolyEq_2 A n ι _ _ K dep τ a hK hS V ω p x hω hp rulesAux_11 hx htLeRk
  have hM := hMk K hK
  have hR := aevalCoeff_5 K hK a.F (K.mvPIffEval (mat2 dep))
  have hSLImpl := hCardEqCardLeUniv K.S a.F
  obtain ⟨-, hrp, -, hnx, hDx⟩ := V.rep 0 (fun β => ω (G.InrD.submatId β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.InrD.submatId β))
  -- 用 y 代表上式，随后只需处理这个新变量。
  generalize V.x 0 (fun β => ω (G.InrD.submatId β)) = y at hrp hnx hDx hfin ⊢
  obtain ⟨hPtSmBd, hNatDegreeEq_2, hLam_21⟩ := hBallMembership_2 a hK hS V x hx htLeRk
  generalize x.eval V.val = T at hPtSmBd hNatDegreeEq_2 hLam_21 ⊢
  obtain ⟨hk₁, hk₂, hk₀, sqrt22⟩ := hK.mulBoundAux_13
  generalize ⌈K.erA 4⌉₊ = k at hk₁ hk₂ hk₀ sqrt22
  have hAevalNeZero_4 : 1 ≤ K.Q ^ 10 := hK.oneLePow 10
  have hSubmodCondEq : K.SubmodCond_8 1 y := hrp.1
  have hlowAux : K.S.SmH y := hM.submodCond_6 _ (hM.mid 1 y hSubmodCondEq hAevalNeZero_4)
  have hind := hM.ind k T y hPtSmBd hNatDegreeEq_2 sqrt22 hSubmodCondEq
  have hLevelEqLow : K.S.SmH ((k : ℝ≥0) • L2F.ofLatEl T) := hM.submodCond_6 _ hind.1
  have hrpImpl : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 fun β => ω (G.InrD.submatId β)) y (K.erA 50) 10
      (K.Q ^ 10) :=
    hR.mono _ y _ _ _ _ _ _ hrp (hK.powLeLeOneInvPosLe (by norm_num : 50 ≤ 60)) (by norm_num) hAevalNeZero_4
  obtain ⟨hdist, hb⟩ := rulesAux_11 y hrpImpl
  have hπ : 0 ≤ K.π := hK.arithmeticOrder.1.le
  have hμ := hK.valueNonneg_10
  have hLevelEq_2 := hSLImpl.mono y _ _ _ (K.erA 60) (10 * K.π) K.μ (hR.levelAux _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have hLevelEq_3 := hSLImpl.mono _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (hLam_21 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.lamBinEntropy_2 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.powLeF (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.oneLeLam 9) hμ
    have h₃ := mul_le_mul_of_nonneg_right (hK.oneLeLam 20) hK.lamBinEntropy_2.1
    linarith [hK.lamBinEntropy_2.2.1]
  have hsh := hSLImpl.mono _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (hSLImpl.box y _ _ _ _ _ _ hLevelEq_2 hLevelEq_3 hlowAux hLevelEqLow) le_rfl le_rfl hm
  have he0 : 0 ≤ K.erA 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero :=
    (add_nonneg) (add_nonneg (hK.valPos4 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 hsh
  have hValueEqZero_15 : k ≤ K.S.ratFuncSubmodule :=
    sqrt22.trans ((Nat.le_mul_of_pos_left _ (hK.oneLePow 200)).trans hK.low.1)
  have hubAux := hPolyEq_2 K.S.c₀ K.J (K.erA 10) _ _ a.q a.Λ p y T K.S.ratFuncSubmodule k K.S.bGt.twist K.S.one_le hValueEqZero_15 hfin
    hlowAux.2.1 hPtSmBd a.intE hp hK.valuePos_3.le (hK.valPos4 10).le hdist (hb y) htop hDx
  have hC : K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) * Real.log (2 * K.S.ratFuncSubmodule) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.ratFuncSubmodule := by exact_mod_cast K.S.one_le
    have diffExp : Real.log (2 * K.S.ratFuncSubmodule) ≤ 2 * K.S.ratFuncSubmodule :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) * Real.log (2 * K.S.ratFuncSubmodule) ≤ K.S.c₀ * K.S.ratFuncSubmodule * (2 * K.S.ratFuncSubmodule) :=
          mul_le_mul_of_nonneg_left diffExp (mul_nonneg K.S.bGt.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.lamBinEnt
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (lamLeMul hK k _ _ hk₁ hk₂ hnx
    (addBound_382 y T k)) hK.valuePos_3.le
  have hkAux : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ hkAux
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end
