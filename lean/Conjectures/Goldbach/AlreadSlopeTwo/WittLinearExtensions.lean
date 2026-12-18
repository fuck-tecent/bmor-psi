import Conjectures.Goldbach.AlreadSlopeTwo.FieldInequality5
import Conjectures.Goldbach.AlreadSlopeTwo.ImageEstimates
import Conjectures.Goldbach.AlreadSlopeTwo.WittVectorReduction2
import Conjectures.Goldbach.AlreadSlopeTwo.WittVectorReduction3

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

/-! 把直线上的剩余类模型延拓到维特向量上，检验矩阵作用和坐标的相容性。 逐层约化维特向量，比较模素数幂的线性作用与剩余域上的作用。 通过整基把数域上的线性作用写成有理矩阵，比较限制标量前后的秩与大小。 -/

section -- P.M14851
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace RuleZeroHomTheory
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {n : ℕ}
/-- 逐点验证模整数环的等式。 -/ theorem zModGt_12 {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) : LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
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
/-- 化简后得到关于维特向量的断言。 -/ theorem matrixAux_136 : IsFrame (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this
/-- 逐点验证 IsFrame (Matrix.of ![r, Pi.single b 1])。 -/
theorem matrixSingle_5 {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → WittVectorSubfieldCarrier p) (hr : r a = 1) :
    IsFrame (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (WittVectorSubfieldCarrier p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → WittVectorSubfieldCarrier p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold IsFrame
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by simpa [hr, Pi.single_apply, hab] using ha
  subst hs
  have hb := congrFun h b
  simpa using hb
section Rule
variable [NeZero p] {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}
/-- 改写后证明维特向量的等式。 -/ theorem matrixEqZMod (F : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : WittVectorSubfieldCarrier p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hZImpl (zModGt_12 hZImpl L ha) matrixAux_136
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (zModGt_12 hZImpl L ha)] at h
  rw [h]
  rfl
/-- 分情况证明矩阵的等式。 -/ theorem matrixEq_489 (F : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (r s : A → WittVectorSubfieldCarrier p) (hw : IsFrame (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) = ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i → (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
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
/-- 求出 ξ Z w (Pi.single ((), j) 1) 的等价表达式。 -/ theorem singleEq_161 (F : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} {t : PFC p} (w : Matrix Unit A (WittVectorSubfieldCarrier p))
    (ha : w () a = 1) (hb : w () b = (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) (j : Fin n) (hj : (j : ℕ) < c) : ξ Z w (Pi.single ((), j) 1) = ζ (fun _ : Unit => Z a) (Pi.single ((), j) 1) := by
  have fr := matrixSingle_5 hab (w ()) ha
  have fr' := matrixSingle_5 (p := p) hab (Pi.single a 1) (by simp)
  have hw : w = Matrix.of fun _ : Unit => w () := by
    ext u l
    rfl
  have hlev : ∀ k, subMemL (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + c) ≤
      subMemL (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold subMemL
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.mvPDvdEval Z (Matrix.of ![w (), Pi.single b 1]) _ 0 1 c (-WittVector.teichmuller p t) (by decide) hZImpl fr hlev
  have row : (Matrix.of ![w (), Pi.single b 1]).updateRow 0
      ((Matrix.of ![w (), Pi.single b 1]) 0 + ((p : WittVectorSubfieldCarrier p) ^ c * -WittVector.teichmuller p t) •
        (Matrix.of ![w (), Pi.single b 1]) 1) = Matrix.of ![Pi.single a 1, Pi.single b 1] := by
    ext α l
    fin_cases α
    · simp only [Matrix.updateRow_self, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases la : l = a
      · subst la
        simp [ha, hab]
      by_cases lb : l = b
      · subst lb
        simp [hb, la]
      · simp [h0 l la lb, la, lb]
    · simp
  rw [row] at sh
  rw [hw, ← matrixEq_489 F hZImpl _ _ fr, ← sh, matrixEq_489 F hZImpl _ _ fr']
  have e : (Matrix.of fun _ : Unit => (Pi.single a 1 : A → WittVectorSubfieldCarrier p)) =
      Matrix.of fun _ β => (((Pi.single a (1 : ℤ) : A → ℤ) β : ℤ) : WittVectorSubfieldCarrier p) := by
    ext u l
    by_cases la : l = a
    · subst la
      simp
    · simp [la]
  rw [e, matrixEqZMod F hZImpl _ (a := a) (by simp)]
  congr 2
  -- 固定输入 u，逐点比较两个函数。
  funext u ω
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp
/-- 分情况证明模整数环的等式。 -/ theorem torSingle (F : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} (u : (PFC p)ˣ) (w : Matrix Unit A (WittVectorSubfieldCarrier p))
    (ha : w () a = 1) (hb : w () b = (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (u : PFC p))
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) {N : MatMod W.M} (hN : MatrixSubfieldCond ζ ξ Z b N) (d : Unit × Fin n → ℝ≥0) :
    AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D u)) •
        ζ (fun _ : Unit => fun ω => ∑ β, ((Pi.single a 1 + p ^ c • Pi.single b 1 : A → ℤ) β : ZMod (p ^ n)) * Z β ω) d)
      (ξ Z w d) := by
  set L : A → ℤ := Pi.single a 1 + p ^ c • Pi.single b 1
  have hL : L a = 1 := by simp [L, hab]
  have fr : IsFrame (Matrix.of fun (_ : Unit) β => (L β : WittVectorSubfieldCarrier p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    have := congrFun h a
    simp [hL] at this
  have sc : matrixAux_90 b u (Matrix.of fun (_ : Unit) β => (L β : WittVectorSubfieldCarrier p)) = w := by
    ext v l
    rcases v with ⟨⟩
    by_cases lb : l = b
    · subst lb
      simp [matrixAux_90, L, hb, Pi.single_apply, hab.symm, mul_comm]
    by_cases la : l = a
    · subst la
      simp [matrixAux_90, L, ha, lb]
    · simp [matrixAux_90, L, h0 l la lb, la, lb]
  have h := hN.2 (Matrix.of fun (_ : Unit) β => (L β : WittVectorSubfieldCarrier p)) d u fr
  rw [sc] at h
  rw [← matrixEqZMod F hZImpl L hL d]
  exact h
end Rule
/-- 逐步推得 y = y'。 -/ theorem yEq_6 (lim : PrimeSubfieldCond_2) {M : FMS.{0} (PFC p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : AtTopCond_2 p x y) (hx' : AtTopCond_2 p x' y')
    (opTgt : ∃ C : ℝ, ∀ᶠ D in atTop, SuccH (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := opTgt
  obtain ⟨c', hc'⟩ := hx'
  have hy' : AtTopCond_2 p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'
/-- 改写后证明 LocU fun ω (_ : Unit) => Z a ω。 -/
theorem singleSumEqSingleGt {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)} (hZImpl : LocU fun ω α => Z α ω)
    (a : A) : LocU fun ω (_ : Unit) => Z a ω := by
  have h := zModGt_12 hZImpl (Pi.single a 1) (a := a) (by simp)
  convert h using 3 with ω u
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp
section Dense
variable [NeZero p] {D : DigMod W} (S : PrSys D) (U : Set ℝ) [W.IsDense]
/-- 借助整数运算证明和的等式。 -/ theorem gamEq_28 (hγ : WinWt p (gam U)) {m o : ℕ} (ho : o < m + 1) {L : MSS → ZMod (p ^ (m + 1))}
    (hL : LocU fun ω (_ : Unit) => L ω) : S.gramEqDet (gam U) (o + 1) (fun _ : Unit => fun ω => ResGeo.lowDigits p (o + 1) (L ω)) (Pi.single ((), Fin.last o) 1) =
      S.gramEqDet (gam U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : LocU fun ω (_ : Unit) => ResGeo.lowDigits p (o + 1) (L ω) := polyIdGt hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.finsupp3 hγ hL', S.finsupp3 hγ hL, Fin.val_last]
  rw [← S.addFilterEq (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl
end Dense
end RuleZeroHomTheory
end Arithmetic.AllDegreesForm
end
end

section -- P.M45556
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 记录与子域有关的约束。 -/ def LamCond_7 : Prop := (PrimeSubfieldCond_6 fun X => Nonempty (LineRealZMODCondIntRuleData X)) →
  PrimeNeZeroCond_3 fun S U lam m => Nonempty (LamSubfieldGamLamData S U lam m)
/-- 要求左端表达式等于 Z k。 -/ def PrimeNeZeroCond_11 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A] [DecidableEq A]
  (Z : A → MSS → ZMod (p ^ (m + 1))), LocU (fun ω α => Z α ω) → ∀ k, moveVar (act4 m Z) (isHomE (Function.Embedding.refl ℕ) (bVec (matA57 A k) : VecPow p m)) = Z k
/-- 规定 h' • isHomA R.hφ (R.Λ.line v j) 的等价表达式。 -/ def LamSubgroupEquivCond : Prop := PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : LamSubfieldGamLamData S U lam m) (h h' : sgEquiv) (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (j : ℕ), v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
    g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 → (∀ l, v l ≠ 0 → moveVar h' (isHomE (Function.Embedding.refl ℕ) (bVec l : VecPow p m)) =
      moveVar h (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec l)))) → h' • isHomA R.hφ (R.Λ.line v j) = h • isHomA R.hφ (R.Λ.line (sumMvPoly g v) j)
/-- 要求满足 LamSubgroupEquivCond。 -/ def ArithAllDegreesFormCond_34 : Prop := LamSubfieldCond → LamSubgroupEquivCond
/-- 要求存在 g 使 g.1 (bVec 0) = bVec 0。 -/ def PrimeSubmodCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] (Z : A' → MSS → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), LocU (fun ω α => Z α ω) → LocU (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : stabPow p m, g.1 (bVec 0) = bVec 0 ∧ valStrictBd g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (bVec (matA57 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (bVec (matA57 A' β) : VecPow p m)
/-- 要求左端表达式等于 S.gramEqDet (gam U) (m + 1) E a。 -/ def SubmodZModCond_16 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → LocU (fun ω α => E α ω) → (∀ k, subMemL (fun j => a (α, j)) (k + i) ≤ subMemL (fun j => a (γ, j)) k) →
    S.gramEqDet (gam U) (m + 1) (Function.update E α fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a = S.gramEqDet (gam U) (m + 1) E a
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M79097
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 规定 actSpan R E 1 a 的等价表达式。 -/
def LamSubmodCond_10 : Prop := PrimeNeZeroCond_11 → PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ (m + 1))) a, LocU (fun ω α => E α ω) → actSpan R E 1 a = S.gramEqDet (gam U) (m + 1) E a
/-- 要求 actSpan R Z w a = actSpan R Z w' a。 -/ def LamSubmodCond_7 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (WittVectorSubfieldCarrier p)) a, LocU (fun ω α => Z α ω) → IsFrame w →
    (∀ α l, (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ w α l - w' α l) → actSpan R Z w a = actSpan R Z w' a
/-- 规定 g • actSpan R Z w a 的等价表达式。 -/
def LamSubmodCond_3 : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ (m + 1))) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (g : sgEquiv), LocU (fun ω α => Z α ω) → IsFrame w → g • actSpan R Z w a = actSpan R (fun α => moveVar g (Z α)) w a
/-- 规定维特向量所需满足的全称条件。 -/ def LamSubmodCond_8 : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → PrimeSubmodCond_3 → PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m =>
  ∀ R : LamSubfieldGamLamData S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → MSS → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a, LocU (fun ω α => Z α ω) →
    LocU (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → IsFrame w → actSpan R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      actSpan R Z (w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M84858
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 用维特向量定义 existsPresheafStalk。 -/ private def existsPresheafStalk (v : IsUnitRealZMODCondCarrier p) : ℕ →₀ PFC p := v.mapRange WittVector.constantCoeff (map_zero _)
/-- 用模整数环定义 mvPolyVal。 -/ private def mvPolyVal (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PFC p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PFC p)
/-- 给出 subfieldAux_79 的逐点定义。 -/ private def subfieldAux_79 (g : stabPow p m) : (ℕ →₀ PFC p) →ₗ[PFC p] (ℕ →₀ PFC p) :=
  Finsupp.linearCombination (PFC p) fun l => (g.1 (bVec l)).mapRange (mvPolyVal p m) (map_zero _)
/-- 改写后证明 mvPolyVal p m x = (x.val : PFC p)。 -/ private theorem subfieldEq_9 (x : ZMod (p ^ (m + 1))) : mvPolyVal p m x = (x.val : PFC p) := by
  rw [mvPolyVal, ZMod.castHom_apply, ZMod.cast_eq_val]
/-- 用归纳法证明subfieldAux_79的等式。 -/ private theorem subfieldEqMapRange (g : stabPow p m) (a : VecPow p m) :
    subfieldAux_79 g (a.mapRange (mvPolyVal p m) (map_zero _)) = (g.1 a).mapRange (mvPolyVal p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add _)]
  | single l c =>
    rw [Finsupp.mapRange_single, subfieldAux_79, Finsupp.linearCombination_single]
    have : (Finsupp.single l c : VecPow p m) = c • bVec l := by simp
    rw [this, map_smul]
    ext k
    simp [map_mul]
/-- 求出 subfieldAux_79 g⁻¹ (subfieldAux_79 g x) 的等价表达式。 -/
private theorem subfieldEqX (g : stabPow p m) (x : ℕ →₀ PFC p) : subfieldAux_79 g⁻¹ (subfieldAux_79 g x) = x := by
  have : (subfieldAux_79 g⁻¹).comp (subfieldAux_79 g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l c => ?_
    have e : subfieldAux_79 g (Finsupp.single l c) = c • (g.1 (bVec l)).mapRange (mvPolyVal p m) (map_zero _) := Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, LinearMap.id_apply, e, map_smul, subfieldEqMapRange]
    have : (g⁻¹).1 (g.1 (bVec l)) = bVec l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [this]
    ext k
    simp [Finsupp.single_apply]
  exact congrArg (fun f : (ℕ →₀ PFC p) →ₗ[PFC p] (ℕ →₀ PFC p) => f x) this
/-- 求出 existsPresheafStalk (sumMvPoly g v) 的等价表达式。 -/
private theorem reduceEq_2 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) : existsPresheafStalk (sumMvPoly g v) = subfieldAux_79 g (existsPresheafStalk v) := by
  unfold existsPresheafStalk
  rw [subfieldAux_79, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intros; simp), sumMvPoly]
  ext k
  simp only [Finsupp.mapRange_apply, Finsupp.sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mvPolyAux_30, Finsupp.mapRange_apply, Finsupp.mapRange_apply, map_mul, map_natCast, subfieldEq_9]
/-- 化简后得到v.IsUnitRealZMODCondCond的等价条件。 -/
private theorem iffWittVectorConstantCoeff (v : IsUnitRealZMODCondCarrier p) : v.IsUnitRealZMODCondCond ↔ existsPresheafStalk v ≠ 0 := by
  constructor
  · rintro ⟨l, hl⟩ h
    have := (hl.map (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* PFC p)).ne_zero
    exact this (by simpa [existsPresheafStalk] using DFunLike.congr_fun h l)
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
    exact ⟨l, WittVector.isUnit_of_coeff_zero_ne_zero _ (by simpa [existsPresheafStalk] using hl)⟩
/-- 改写后证明 (sumMvPoly g v).IsUnitRealZMODCondCond。 -/
private theorem dFunLikeCongrFun (g : stabPow p m) {v : IsUnitRealZMODCondCarrier p} (hvAux : v.IsUnitRealZMODCondCond) : (sumMvPoly g v).IsUnitRealZMODCondCond := by
  rw [iffWittVectorConstantCoeff] at hvAux ⊢
  intro h
  rw [reduceEq_2] at h
  exact hvAux (by rw [← subfieldEqX g (existsPresheafStalk v), h, map_zero])
/-- 证明 matA57 A k 非零。 -/ private theorem matrixNeZero_5 {A : Type} [Fintype A] (k : A) : matA57 A k ≠ 0 := Nat.succ_ne_zero _
/-- 化简后得到 finsuppSingle_7 r (matA57 A k) = r k。 -/
private theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (k : A) : finsuppSingle_7 r (matA57 A k) = r k := by
  classical
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, Finsupp.single_apply, (matA57 A).injective.eq_iff]
/-- 化简后得到 finsuppSingle_7 r l = 0。 -/ private theorem valueEqZero_178 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) {l : ℕ} (hl : ∀ k, matA57 A k ≠ l) :
    finsuppSingle_7 r l = 0 := by
  classical
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, hl]
/-- 改写后证明关于finsuppSingle_7的断言。 -/ private theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODCondCond := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (hw.ne_zero α)
  exact ⟨matA57 A k, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hk⟩
/-- 改写后证明关于维特向量的断言。 -/ private theorem powDvdZMod_2 (n : ℤ) :
    (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ (((n : ZMod (p ^ (m + 1))).val : ℕ) : WittVectorSubfieldCarrier p) - (n : WittVectorSubfieldCarrier p) := by
  have e : (((n : ZMod (p ^ (m + 1))).val : ℕ) : WittVectorSubfieldCarrier p) = (((n : ZMod (p ^ (m + 1))).val : ℤ) : WittVectorSubfieldCarrier p) := by
    norm_cast
  refine ⟨-((n / ((p ^ (m + 1) : ℕ) : ℤ) : ℤ) : WittVectorSubfieldCarrier p), ?_⟩
  rw [e, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring
omit [Fact p.Prime] in
/-- 化简后得到左端表达式等于 c β。 -/ private theorem submodSubfieldEq_7 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (β : A) :
    (∑ γ, c γ • (bVec (matA57 A γ) : VecPow p m)) (matA57 A β) = c β := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (matA57 A).injective.eq_iff]
omit [Fact p.Prime] in
/-- 化简后得到和式的等式。 -/ private theorem submodSubfieldEqZero_3 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) {l : ℕ} (hl : ∀ β, matA57 A β ≠ l) :
    (∑ γ, c γ • (bVec (matA57 A γ) : VecPow p m)) l = 0 := by
  classical
  simp [Finsupp.finsetSum_apply, hl]
/-- 求出 sumMvPoly g (finsuppSingle_7 r) 的等价表达式。 -/ private theorem finsuppSingleEqMvPoly (g : stabPow p m) {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) :
    sumMvPoly g (finsuppSingle_7 r) = ∑ k, r k • mvPolyAux_30 (g.1 (bVec (matA57 A k))) := by
  rw [sumMvPoly, finsuppSingle_7, ← Finsupp.sum_finsetSum_index (h := fun l x => x • mvPolyAux_30 (g.1 (bVec l))) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (zero_smul _ _)
section PhaseMapZeroEvenPhaseData
variable {A A' σ : Type} [Fintype A] [Fintype A'] (g : stabPow p m) (L : Matrix A A' ℤ)
  (hg : ∀ k, g.1 (bVec (matA57 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (bVec (matA57 A' β) : VecPow p m))
include hg
/-- 改写后证明 sumMvPoly g (finsuppSingle_7 r) l = 0。 -/
private theorem finsuppSingleEqZero (r : A → WittVectorSubfieldCarrier p) {l : ℕ} (hl : ∀ β, matA57 A' β ≠ l) : sumMvPoly g (finsuppSingle_7 r) l = 0 := by
  rw [finsuppSingleEqMvPoly, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, mvPolyAux_30, Finsupp.mapRange_apply, hg, submodSubfieldEqZero_3 _ hl]
  simp
/-- 分情况证明关于维特向量的断言。 -/ private theorem finsuppSingleRealZMODCond (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) :
    (sumMvPoly g (finsuppSingle_7 (w α))).RealZMODCond (m + 1) (finsuppSingle_7 ((w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) α)) := by
  intro l
  by_cases hl : ∃ β, matA57 A' β = l
  · obtain ⟨β, rfl⟩ := hl
    rw [finsuppFinsetSumApplyEq, Matrix.mul_apply, finsuppSingleEqMvPoly, Finsupp.finsetSum_apply, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, mvPolyAux_30, Finsupp.mapRange_apply, hg, submodSubfieldEq_7, Matrix.map_apply, ← mul_sub]
    exact Dvd.dvd.mul_left (powDvdZMod_2 _) _
  · simp only [not_exists] at hl
    rw [finsuppSingleEqZero g L hg _ hl, valueEqZero_178 _ hl, sub_zero]
    exact dvd_zero _
end PhaseMapZeroEvenPhaseData
/-- 用反证法证明条件 LamSubmodCond_8。 -/ theorem specMove : LamSubmodCond_8 := by
  intro spec move names p _ _ W _ D S U lam m hU hI ok R A A' σ _ _ _ _ _ Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
  obtain ⟨g, g0A, smAux71, hg⟩ := names p m Z L hZImpl hLogDerivIdealSheafIterateLePow
  have image : ∀ k, moveVar (act4 m Z) (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec (matA57 A k)))) = fun ω => ∑ β, (L k β : ZMod (p ^ (m + 1))) * Z β ω := by
    intro k
    rw [hg k, isHomE, ResGeo.SuppIsDns.fromBlocks3]
    funext ω
    simp only [moveVar, Function.comp_apply, ResGeo.degNeEval]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← spec p m Z hZImpl β]
    rfl
  unfold actSpan
  rw [ResGeo.span2, ResGeo.span2]
  refine congrArg _ (funext fun α => ?_)
  rw [ResGeo.span2, ResGeo.span2]
  refine congrArg _ (funext fun j => ?_)
  rw [smul_comm _ (a (α, j)), smul_comm _ (a (α, j))]
  congr 1
  have hv0Aux : finsuppSingle_7 (w α) 0 = 0 := valueEqZero_178 _ matrixNeZero_5
  have hvU := coeffNeZero_3 hw α
  have hj : (j : ℕ) + 1 ≤ m + 1 := by omega
  have compat : ∀ l, finsuppSingle_7 (w α) l ≠ 0 → moveVar (act4 m fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω)
              (isHomE (Function.Embedding.refl ℕ) (bVec l : VecPow p m)) = moveVar (act4 m Z) (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec l))) := by
    intro l hl
    obtain ⟨k, rfl⟩ : ∃ k, matA57 A k = l := by
      by_contra hn
      exact hl (valueEqZero_178 _ fun k hk => hn ⟨k, hk⟩)
    rw [spec p m _ hLogDerivIdealSheafIterateLePow k, image k]
  rw [move p W D S U lam m hU hI ok R (act4 m Z) _ g (finsuppSingle_7 (w α)) _ hv0Aux hvU hj g0A smAux71 compat,
    R.Λ.congr _ _ _ (finsuppSingleEqZero g L hg _ matrixNeZero_5) (valueEqZero_178 _ matrixNeZero_5)
      (dFunLikeCongrFun g hvU) hj (finsuppSingleRealZMODCond g L hg w α)]
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M82007
open scoped BigOperators
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF.ResGeo (stabGL LocU MSS stabPow bVec VecPow)
namespace PrimeSubmodCond_3
variable {R : Type} [CommRing R] {A : Type} [Fintype A]
/-- 用线性映射定义 isoLin。 -/ def isoLin (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)
/-- 化简后得到 isoLin a f x = x + ∑ k, f k x • a k。 -/ theorem isoLinEqSum (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    isoLin a f x = x + ∑ k, f k x • a k := by
  simp [isoLin]
/-- 求出 isoLin a f (isoLin b f x) 的等价表达式。 -/ theorem isoLinEq {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)} (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : isoLin a f (isoLin b f x) = isoLin (a + b) f x := by
  simp only [isoLinEqSum, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero, add_zero, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  abel
/-- 化简后得到 isoLin 0 f x = x。 -/ theorem isoLinEqX (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : isoLin 0 f x = x := by
  simp [isoLinEqSum]
/-- 给出 mvPDvdEval 的逐点定义。 -/ def mvPDvdEval (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := LinearEquiv.ofLinearMap (isoLin a f) (isoLin (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, isoLinEq (fun j k => by simp [h]), add_neg_cancel, isoLinEqX]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, isoLinEq h, neg_add_cancel, isoLinEqX]; rfl)
/-- 给出 subgroupAux_66 的逐点定义。 -/ def subgroupAux_66 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : stabGL R := ⟨mvPDvdEval a f h, hf.mono fun n hn => by simp [mvPDvdEval, isoLinEqSum, hn]⟩
/-- 求出 (subgroupAux_66 a f h hf).1 x 的等价表达式。 -/ theorem subgroupEqSum (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) : (subgroupAux_66 a f h hf).1 x = x + ∑ k, f k x • a k := isoLinEqSum a f x
/-- 改写后证明 (subgroupAux_66 a f h hf).1 x 0 = x 0。 -/ theorem subgroupEq_4 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) : (subgroupAux_66 a f h hf).1 x 0 = x 0 := by
  rw [subgroupEqSum]
  simp [ha]
/-- 选取 g 使 (∀ x, g.1 x 0 = x 0)。 -/ theorem finsuppE [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (hv0Aux : ∀ k, v k 0 = 0)
    (finsuppSingle_54 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (finsuppSingle_55 : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) : ∃ g : stabGL R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 := eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [finsuppSingle_55]
  let E₁ := subgroupAux_66 v f h1 hf1
  let E₂ := subgroupAux_66 (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, subgroupEq_4 _ _ _ _ (fun k => by simp [hc0 k]), subgroupEq_4 _ _ _ _ hv0Aux]
  · rw [hmul, subgroupEqSum, subgroupEqSum]
    simp [f, finsuppSingle_54, hc0]
  · rw [hmul, subgroupEqSum, subgroupEqSum]
    simp [f, Finsupp.single_apply, hc.eq_iff, finsuppSingle_55, hd]
/-- 选取 ω 使 E ω = c。 -/ theorem cEq_10 {Γ : Type} [Fintype Γ] {E : MSS → Γ} (h : LocU E) (c : Γ) : ∃ ω, E ω = c := by
  by_contra hNeA
  push Not at hNeA
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => hNeA ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [APF.ResGeo.eventProb, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm
/-- 借助整数运算证明 0 < matA57 A k 等条件。 -/ theorem matrixPos_7 (A : Type) [Fintype A] (k : A) : 0 < matA57 A k ∧ matA57 A k ≤ Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega
/-- 用反证法证明x的等价条件。 -/ theorem subgroupZModIff_3 {p m : ℕ} (x : VecPow p m) : x ∈ APF.PPM.hyp (1 : stabPow p m) 0 ↔ x 0 = 0 := by
  have : APF.PPM.hyp (1 : stabPow p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl hAlgNeZero => hl (hAlgNeZero ▸ h0)⟩
end PrimeSubmodCond_3
/-- 分情况证明条件 PrimeSubmodCond_3。 -/ theorem zModCEq : PrimeSubmodCond_3 := by
  intro p _ m A A' _ _ _ _ Z L _ hLogDerivIdealSheafIterateLePow
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)), ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := PrimeSubmodCond_3.cEq_10 hLogDerivIdealSheafIterateLePow (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => matA57 A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (matA57 A).injective (by simpa [c] using h)
  have hA := PrimeSubmodCond_3.matrixPos_7 A
  have hA' := PrimeSubmodCond_3.matrixPos_7 A'
  have hCNotMemAdjoin : ∀ j k, matA57 A j ≠ c k := fun j k => by obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have hMatrixNeHA : ∀ β k, matA57 A' β ≠ c k := fun β k => by obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, hSe, hS⟩ := PrimeSubmodCond_3.finsuppE (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (matA57 A k) 1) (fun j => Finsupp.lapply (matA57 A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [hCNotMemAdjoin j k]) (fun j k => by simp [Ne.symm (hCNotMemAdjoin j k)])
    (fun j k => by simp [Finsupp.single_apply, (matA57 A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) := fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (matA57 A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) := fun j => ∑ β, y j β • Finsupp.lapply (matA57 A' β)
  have hvAux : ∀ k l, (∀ β, matA57 A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (matA57 A' β) := fun j x => by simp [ψ]
  have submodZMod_125 : ∀ k β, v k (matA57 A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (matA57 A').injective.eq_iff]
  have hMatrixNeHA_2 : ∀ β, matA57 A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, hT0Aux, hTe, hT⟩ := PrimeSubmodCond_3.finsuppE v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => hvAux k 0 hMatrixNeHA_2)
    (fun j => by simp [hψ, hMatrixNeHA_2])
    (fun j k => hvAux j _ fun β => hMatrixNeHA β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (hMatrixNeHA β k)])
    (fun j k => by
      rw [hψ]
      simp only [submodZMod_125, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ matA57 A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have isInt185 : ∀ k, S.1.symm (Finsupp.single (matA57 A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have hInvNonnegEq : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, hT0Aux, hInvNonnegEq]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 hSe.symm, hTe]
  · ext x
    simp only [APF.PPM.valStrictBd, Submodule.mem_map, PrimeSubmodCond_3.subgroupZModIff_3]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [isInt185, hT]
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M90174
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo
namespace SubmodZModCond_16
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {D : DigMod W} (S : PrSys D) {γ : ℝ → ℝ≥0} {n : ℕ}
/-- 证明APF.RMA.box的等式。 -/ theorem shiftElimEq {E E' : MSS → ZMod (p ^ n)} (hE : LocU (pairV E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.rangeEqTop n E) x) (hx' : Cone (S.rangeEqTop n E) x') (hy : Cone (S.rangeEqTop n E') y)
    (hy' : Cone (S.rangeEqTop n E') y') : (APF.RMA.box (APF.RMA.box x x') (APF.RMA.box y y')) = (APF.RMA.box (APF.RMA.box x y) (APF.RMA.box x' y')) := by
  obtain ⟨h₁, h₂, ind⟩ := indepIff.1 hE
  have sub := (S.coneMat h₁).2
  have sub' := (S.coneMat h₂).2
  exact (dist2 ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm
/-- 改写后证明关于和的断言。 -/ theorem addBd27 (hγ : WinWt p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : IsDnsHj.LeShift κ (S.evNIdl γ n a) (S.evNIdl γ n b)) (s' : IsDnsHj.LeShift κ (S.evNIdl γ n a') (S.evNIdl γ n b')) :
    IsDnsHj.LeShift κ (S.evNIdl γ n (a + a')) (S.evNIdl γ n (b + b')) := fun E E' hE => by
  have hEImpl := IsDnsHj.addGt4 hE κ
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  have h₃ := (indepIff.1 hEImpl).1
  have m := fun {E : MSS → ZMod (p ^ n)} (hE : LocU E) => S.cone12 hγ hE
  rw [S.add119 hγ h₃, S.add119 hγ h₁, S.add119 hγ h₂, shiftElimEq S hEImpl (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    shiftElimEq S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]
/-- 逐步推得关于模整数环的断言。 -/ theorem submodZMod_87 (hγ : WinWt p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, subMemL a (k + i) ≤ subMemL b k) : IsDnsHj.LeShift ((p : ZMod (p ^ n)) ^ i * χ) (S.evNIdl γ n a) (S.evNIdl γ n b) := by
  have single : ∀ (j : Fin n) t E, LocU E → S.evNIdl γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.add106 hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine IsDnsHj.szInd (ι := Unit) i
    (P := fun A B => IsDnsHj.LeShift ((p : ZMod (p ^ n)) ^ i * χ) (S.evNIdl γ n fun k => A ((), k))
      (S.evNIdl γ n fun k => B ((), k)))
    (fun A B A' B' s s' => addBd27 S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (APF.RMA.box · _) ((S.valEqZero95 γ _).trans (S.valEqZero95 γ _).symm)
  · have gen := (S.smZMod25 hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.valEqZero21 hγ hE]
    exact (S.valEqZero95 γ E).trans (RMA.valEqZero10 t).symm
  · exact ((S.smZMod25 hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)
/-- 求出 S.gramEqDet γ n E a 的等价表达式。 -/ theorem span52 (hγ : WinWt p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod (p ^ n)}
    (hE : LocU fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.gramEqDet γ n E a = (APF.RMA.box (APF.RMA.box (S.evNIdl γ n (fun j => a (α, j)) (E α)) (S.evNIdl γ n (fun j => a (β, j)) (E β)))
      (boxSum ((Finset.univ.erase α).erase β) fun δ => S.evNIdl γ n (fun j => a (δ, j)) (E δ))) := let ⟨_, flat, mem, _⟩ := S.matEqZero5 hE
  flat.span6 (u := fun δ => S.evNIdl γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.cone12 hγ ((iffIndep.1 hE).1 δ) _)
end SubmodZModCond_16
/-- 改写后证明条件 SubmodZModCond_16。 -/ theorem lamMeasurableSet : SubmodZModCond_16 := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := filterGam (p := p) hU.measurableSet hI
  have valuationEqOne_6 : LocU fun ω δ => Function.update E α (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using IsDnsHj.updateGt2 hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [SubmodZModCond_16.span52 S hγ valuationEqOne_6 e, SubmodZModCond_16.span52 S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, SubmodZModCond_16.submodZMod_87 S hγ i χ hl _ _ (IsDnsHj.coordGt2 hE e)]
  refine congrArg _ (spanE fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M01105
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamSubmodCond_3
variable {p : ℕ} [Fact p.Prime]
/-- 由定义直接得到 moveVar (a * b) Z = moveVar a (moveVar b Z)。 -/ theorem loc4 {Γ : Type} (a b : sgEquiv) (Z : MSS → Γ) : moveVar (a * b) Z = moveVar a (moveVar b Z) :=
  rfl
/-- 利用外延性证明 sumMvPoly (1 : stabPow p m) v = v。 -/ theorem vEq_24 {m : ℕ} (v : IsUnitRealZMODCondCarrier p) : sumMvPoly (1 : stabPow p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : WittVectorSubfieldCarrier p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold sumMvPoly
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [mvPolyAux_30, bVec, Finsupp.single_apply, -ZMod.natCast_val, one]
/-- 化简后得到 finsuppSingle_7 r 0 = 0。 -/ theorem valueEqZero_184 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) : finsuppSingle_7 r 0 = 0 := by
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, matA57]
/-- 改写后证明 finsuppSingle_7 r (matA57 A k) = r k。 -/
theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (k : A) : finsuppSingle_7 r (matA57 A k) = r k := by
  simp only [finsuppSingle_7, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((matA57 A).injective.ne hb)) (by simp), ite_eq_left rfl]
/-- 选取 k 使 matA57 A k = l。 -/ theorem lEq_9 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (l : ℕ) (h : finsuppSingle_7 r l ≠ 0) :
    ∃ k, matA57 A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, hl]
/-- 用反证法证明关于finsuppSingle_7的断言。 -/ theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODCondCond := by
  have hNeA : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeA (funext h)
  exact ⟨matA57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩
end LamSubmodCond_3
open LamSubmodCond_3 in
/-- 逐点验证条件 LamSubmodCond_3。 -/ theorem lamHZ_2 : LamSubmodCond_3 := by
  intro hC hM p _ _ W _ D S U lam m hU hUI hok R A σ _ _ _ Z w a g hZImpl hw
  have hZ' : LocU (fun ω α => moveVar g (fun ω α => Z α ω) ω α) := hZImpl.locA g
  have line : ∀ α (j : Fin (m + 1)), (g * act4 m Z) • isHomA R.hφ (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1)) =
      act4 m (fun α => moveVar g (Z α)) • isHomA R.hφ (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI hok R (act4 m fun α => moveVar g (Z α)) (g * act4 m Z) 1 (finsuppSingle_7 (w α))
      ((j : ℕ) + 1) (valueEqZero_184 _) (coeffNeZero_3 hw α) (by omega) rfl (nId2 _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := lEq_9 _ l hl
        rw [loc4, hC p m Z hZImpl k]
        exact (hC p m (fun α => moveVar g (Z α)) hZ' k).symm)
    rwa [vEq_24] at key
  unfold actSpan
  rw [smul_smul, ResGeo.span2, ResGeo.span2]
  congr 1
  funext α
  rw [ResGeo.span2, ResGeo.span2]
  congr 1
  funext j
  rw [smul_comm (g * act4 m Z), smul_comm (act4 m _), line α j]
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M10712
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
namespace LamSubmodCond_7
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明和式的等式。 -/ theorem sumEq_66 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (l : ℕ) :
    finsuppSingle_7 r l = ∑ k, if matA57 A k = l then r k else 0 := by
  unfold finsuppSingle_7
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]
/-- 改写后证明 finsuppSingle_7 r 0 = 0。 -/ theorem valueEqZero_184 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) : finsuppSingle_7 r 0 = 0 := by
  rw [sumEq_66]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : matA57 A k ≠ 0 := by simp [matA57]
  simp [this]
/-- 改写后证明 finsuppSingle_7 r (matA57 A k) = r k。 -/
theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (k : A) : finsuppSingle_7 r (matA57 A k) = r k := by
  rw [sumEq_66, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(matA57 A).injective.ne hb]
  · simp
/-- 分情况证明关于finsuppSingle_7的断言。 -/ theorem realZMODCond_7 {A : Type} [Fintype A] (n : ℕ) (r r' : A → WittVectorSubfieldCarrier p)
    (h : ∀ k, (p : WittVectorSubfieldCarrier p) ^ n ∣ r k - r' k) : (finsuppSingle_7 r).RealZMODCond n (finsuppSingle_7 r') := by
  intro l
  rw [sumEq_66, sumEq_66, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp
/-- 改写后证明关于finsuppSingle_7的断言。 -/ theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODCondCond := by
  have hNeA : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hNeA
  exact ⟨matA57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩
end LamSubmodCond_7
open LamSubmodCond_7 in
/-- 借助整数运算证明条件 LamSubmodCond_7。 -/ theorem lamLine : LamSubmodCond_7 := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have hLogBd36 : ∀ α (j : Fin (m + 1)), R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1) = R.Λ.line (finsuppSingle_7 (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (valueEqZero_184 _) (valueEqZero_184 _) (coeffNeZero_3 hw α) (by omega)
      (realZMODCond_7 _ _ _ (hc α))
  unfold actSpan
  simp only [hLogBd36]
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M78524
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 改写后证明维特向量的等式。 -/ private theorem finsuppSingleEqMvPoly_2 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (α : σ) :
    finsuppSingle_7 ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α) = mvPolyAux_30 (bVec (matA57 σ α) : VecPow p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold finsuppSingle_7 mvPolyAux_30
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, bVec, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]
/-- 化简后得到 (bVec (matA57 σ α) : VecPow p m) 0 = 0。 -/ private theorem submodSubfieldEqZero_4 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (bVec (matA57 σ α) : VecPow p m) 0 = 0 := by
  simp [matA57]
/-- 化简后得到 SgRk (bVec (matA57 σ α) : VecPow p m)。 -/ private theorem submodSubfieldMatrix {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    SgRk (bVec (matA57 σ α) : VecPow p m) := isUnitOneLike (l := matA57 σ α) (by simp)
/-- 改写后证明和的等式。 -/ private theorem gam5ForWittLifts1 {p : ℕ} [Fact p.Prime] {W : ResGG p} {D : DigMod W} [W.IsDense] (S : PrSys D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : SrLam p (gam U) lam) {m : ℕ} (g : sgEquiv) {a : VecPow p m} (ha : SgRk a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.wittLow (gam U) lam (Function.Embedding.refl ℕ) (isHomMap a i) =
      S.G (gam U) (m + 1) i (moveVar g (isHomE (Function.Embedding.refl ℕ) a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]
/-- 改写后证明条件 LamSubmodCond_10。 -/ theorem lamUnfold : LamSubmodCond_10 := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold actSpan PrSys.gramEqDet
  rw [ResGeo.span2]
  refine ResGeo.spanE fun α _ => ?_
  rw [ResGeo.span2]
  refine ResGeo.spanE fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, finsuppSingleEqMvPoly_2 m, R.Λ.int _ _ (submodSubfieldEqZero_4 m α) (submodSubfieldMatrix m α) hj,
    R.val _ (.inl (smSingleton _ _)), gam5ForWittLifts1 S ok _ (submodSubfieldMatrix m α) hj, hC p m E hE α]
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M35092
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (VecPow stabPow bVec)
/-- 逐点验证条件 PrimeNeZeroCond_11。 -/ theorem namesEmbedding : PrimeNeZeroCond_11 := by
  intro p _ _ m A _ _ Z hZImpl
  have names : ResGeo.LocU fun ω k =>
      isHomE (Function.Embedding.refl ℕ) (bVec (matA57 A k) : VecPow p m) ω := ResGeo.RenamingSubset.coordGtLocGt (Function.Embedding.refl ℕ) (1 : stabPow p m) (matA57 A)
  obtain ⟨g, hg⟩ := ResGeo.conj' names.1 hZImpl.1 (ResGeo.ExpDep.bothA names hZImpl)
  have ex : ∃ g : sgEquiv, ∀ k, moveVar g (isHomE (Function.Embedding.refl ℕ) (bVec (matA57 A k) : VecPow p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold act4
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M35426
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.PPM
/-- 借助整数运算证明条件 LamCond_7。 -/ theorem lamGamEq : LamCond_7 := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.gam4 hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.seven_le; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M26949
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
namespace PrimeMatrixCond_8
section WittVan
variable {A : Type} [Fintype A] [DecidableEq A] {R : Type*} [CommRing R]
/-- 要求 g i j = (1 : Matrix A A R) i j。 -/ def MatrixCond_33 (s : Finset A) (g : Matrix A A R) : Prop := ∀ i ∉ s, ∀ j, g i j = (1 : Matrix A A R) i j
/-- 改写后证明 Q g。 -/ private lemma matrixMulAssoc {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {a b : A} (hab : a ≠ b) (c : R) {g : Matrix A A R} (h : Q (Matrix.transvection a b c * g)) : Q g := by
  have := hmul _ _ (hT a b (-c) hab) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel, Matrix.transvection_zero, Matrix.one_mul] at this
/-- 改写后证明 Q g。 -/ private lemma matrixMulAssoc_3 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {a b : A} (hab : a ≠ b) (c : R) {g : Matrix A A R} (h : Q (g * Matrix.transvection a b c)) : Q g := by
  have := hmul _ _ h (hT a b (-c) hab)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel, Matrix.transvection_zero, Matrix.mul_one] at this
/-- 改写后证明关于矩阵的断言。 -/ private lemma matrixCondMatrix_3 {s : Finset A} {g : Matrix A A R} (hg : MatrixCond_33 s g) {a : A} (ha : a ∈ s)
    (b : A) (c : R) : MatrixCond_33 s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j
/-- 化简后得到 (Matrix.transvection a b c * g).det = g.det。 -/ private lemma matrixEqDet_2 {a b : A} (hab : a ≠ b) (c : R) (g : Matrix A A R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]
/-- 化简后得到 (g * Matrix.transvection a b c).det = g.det。 -/ private lemma matrixEqDet {a b : A} (hab : a ≠ b) (c : R) (g : Matrix A A R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]
/-- 分情况证明左端表达式等于 Matrix.transvection a b (d * y)。 -/ private lemma matrixEq_380 {a b : A} (hab : a ≠ b) {d e : R} (hde : d * e = 1) (y : R) :
    Matrix.diagonal (Function.update 1 a d) * Matrix.transvection a b y * Matrix.diagonal (Function.update 1 a e) = Matrix.transvection a b (d * y) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Function.update_apply, Pi.one_apply]
  split_ifs <;> grind
/-- 在给定条件下推出 Q g。 -/ private lemma matrixIsUnit_2 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} {u : R} (hu : IsUnit u)
    (H : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → g k k = u → (∀ i, i ≠ k → g i k = 0) → Q g)
    (t : Finset A) : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → g k k = u → (∀ i, i ≠ k → i ∉ t → g i k = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty => exact fun g hg hd hk h0 => H g hg hd hk fun i hi => h0 i hi (Finset.notMem_empty i)
  | insert i t hitAux ih =>
    intro g hg hd hk h0
    by_cases hz : i = k ∨ g i k = 0
    · refine ih g hg hd hk fun j hj hjtAux => ?_
      by_cases hji : j = i
      · subst hji; exact hz.resolve_left hj
      · exact h0 j hj (by simp [hji, hjtAux])
    push Not at hz
    have hmem : i ∈ insert k s := by
      by_contra hi
      exact hz.2 (by rw [hg i hi k, Matrix.one_apply_ne hz.1])
    apply matrixMulAssoc hT hmul hz.1 (-(g i k * Ring.inverse u))
    refine ih _ (matrixCondMatrix_3 hg hmem _ _) (by rw [matrixEqDet_2 hz.1, hd]) ?_ ?_
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (Ne.symm hz.1), hk]
    · intro j hj hjtAux
      by_cases hji : j = i
      · subst hji
        rw [Matrix.transvection_mul_apply_same, hk, neg_mul, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one, (add_neg_cancel)]
      · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hji]
        exact h0 j hj (by simp [hji, hjtAux])
/-- 在给定条件下推出 Q g。 -/ private lemma matrixMatrixCond {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} {u : R} (hu : IsUnit u)
    (H : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → g k k = u → (∀ i, i ≠ k → g i k = 0) → (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset A) : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → g k k = u → (∀ i, i ≠ k → g i k = 0) → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  -- 对 t 作归纳，分别处理初始情形与归纳步骤。
  induction t using Finset.induction_on with
  | empty => exact fun g hg hd hk hc h0 => H g hg hd hk hc fun j hj => h0 j hj (Finset.notMem_empty j)
  | insert j t hjtAux ih =>
    intro g hg hd hk hc h0
    by_cases hz : j = k
    · refine ih g hg hd hk hc fun l hl hlt => h0 l hl (by simp [hlt, hz ▸ hl])
    apply matrixMulAssoc_3 hT hmul (Ne.symm hz) (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j → (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b = g i b := fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    have mulLeAdd : ∀ i, i ≠ k → (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i j = g i j := by
      intro i hi
      rw [Matrix.mul_transvection_apply_same, hc i hi, mul_zero, add_zero]
    refine ih _ ?_ (by rw [matrixEqDet (Ne.symm hz), hd]) (by rw [hcol _ _ (Ne.symm hz), hk])
      (fun i hi => by rw [hcol _ _ (Ne.symm hz), hc i hi]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self k s)
      by_cases hb : b = j
      · subst hb; rw [mulLeAdd i hik]; exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, hk, neg_mul, mul_right_comm, Ring.inverse_mul_cancel _ hu, one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])
/-- 分情况证明 MatrixCond_33 s g。 -/ private lemma matrixCond_35 {k : A} {s : Finset A} {u : R} (hs : s.Nonempty → u = 1) (g : Matrix A A R)
    (hg : MatrixCond_33 (insert k s) g) (hd : g.det = 1) (hk : g k k = u) (hr : ∀ j, j ≠ k → g k j = 0) : MatrixCond_33 s g := by
  have hu : u = 1 := by
    rcases s.eq_empty_or_nonempty with rfl | hNeA
    · have hdiag : g = Matrix.diagonal (Function.update 1 k u) := by
        ext i j
        by_cases hi : i = k
        · subst hi
          by_cases hj : j = i
          · subst hj; simp [hk]
          · simp [hr j hj, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
        · rw [hg i (by simpa using hi) j]
          by_cases hj : i = j
          · subst hj; simp [hi]
          · simp [Matrix.one_apply_ne hj, Matrix.diagonal_apply_ne _ hj]
      rw [hdiag, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ k)] at hd
      simpa using hd
    · exact hs hNeA
  intro i hi j
  by_cases hik : i = k
  · subst hik
    by_cases hj : j = i
    · subst hj; rw [hk, hu, Matrix.one_apply_eq]
    · rw [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
  · exact hg i (by simp [hik, hi]) j
/-- 改写后证明 Q g。 -/ private lemma eqEmptyOrNonemptyAbsurd {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} (mul8 : k ∉ s)
    (H : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → IsUnit (g k k) → (s.Nonempty → g k k = 1) → Q g)
    (g : Matrix A A R) (hg : MatrixCond_33 (insert k s) g) (hd : g.det = 1) (hu : IsUnit (g k k)) : Q g := by
  rcases s.eq_empty_or_nonempty with hs | ⟨j, hj⟩
  · exact H g hg hd hu fun h => absurd hs h.ne_empty
  have hjk : j ≠ k := fun h => mul8 (h ▸ hj)
  have hjm : j ∈ insert k s := Finset.mem_insert_of_mem hj
  apply matrixMulAssoc hT hmul hjk ((1 - g j k) * Ring.inverse (g k k))
  set g₁ := Matrix.transvection j k ((1 - g j k) * Ring.inverse (g k k)) * g with hg₁
  have hMatrixEq_62 : g₁ k k = g k k := Matrix.transvection_mul_apply_of_ne _ _ _ _ (Ne.symm hjk) _ _
  have hTransvection : g₁ j k = 1 := by
    rw [hg₁, Matrix.transvection_mul_apply_same, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one, (add_sub_cancel)]
  apply matrixMulAssoc hT hmul (Ne.symm hjk) (1 - g₁ k k)
  have h₂ : (Matrix.transvection k j (1 - g₁ k k) * g₁) k k = 1 := by
    rw [Matrix.transvection_mul_apply_same, hTransvection, mul_one, add_sub_cancel]
  refine H _ (matrixCondMatrix_3 (matrixCondMatrix_3 hg hjm _ _) (Finset.mem_insert_self k s) _ _)
    (by rw [matrixEqDet_2 (Ne.symm hjk), matrixEqDet_2 hjk, hd]) (by rw [h₂]; exact isUnit_one)
    fun _ => h₂
variable {K : Type*} [Field K]
/-- 用反证法证明 Q g。 -/ private lemma pushNotAux_4 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : A} {s : Finset A}
    (H : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → IsUnit (g k k) → Q g)
    (g : Matrix A A R) (hg : MatrixCond_33 (insert k s) g) (hd : g.det = 1) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [hd, map_one, Matrix.det_eq_zero_of_column_eq_zero k (fun i => by simpa using h i)] at h1
    exact one_ne_zero h1
  by_cases hkkImpl : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ hkkImpl)
    have hmem : i ∈ insert k s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    apply matrixMulAssoc hT hmul (Ne.symm hik) 1
    refine H _ (matrixCondMatrix_3 hg (Finset.mem_insert_self k s) _ _)
      (by rw [matrixEqDet_2 (Ne.symm hik), hd]) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, hkkImpl, one_mul, zero_add]
    exact hi
  · exact H g hg hd (hφ _ hkkImpl)
/-- 用归纳法证明 Q g。 -/ theorem matrixMatrixCond_2 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (h1 : Q 1) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) (g : Matrix A A R) (hd : g.det = 1) : Q g := by
  suffices ∀ s : Finset A, ∀ g : Matrix A A R, MatrixCond_33 s g → g.det = 1 → Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg _
    have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
    exact this ▸ h1
  | insert k s mul8 ih =>
    refine pushNotAux_4 hT hmul φ hφ (eqEmptyOrNonemptyAbsurd hT hmul mul8 fun g hg hd hu hs => ?_)
    refine matrixIsUnit_2 hT hmul hu (fun g hg hd hk hc => ?_) Finset.univ g hg hd rfl (fun _ _ h => absurd
      (Finset.mem_univ _) h)
    refine matrixMatrixCond hT hmul hu (fun g hg hd hk hc hr => ?_) Finset.univ g hg hd hk hc (fun _ _ h => absurd
      (Finset.mem_univ _) h)
    exact ih g (matrixCond_35 (fun h => hk ▸ hs h) g hg hd hk hr) hd
end WittVan
section Witt
variable {p : ℕ} [Fact p.Prime]
/-- 构造满足维特向量条件的 z。 -/ private lemma xEqWittVector_2 (x : WittVectorSubfieldCarrier p) :
    ∃ z : WittVectorSubfieldCarrier p, x = WittVector.teichmuller p (x.coeff 0) + (p : WittVectorSubfieldCarrier p) * z := by
  by_cases h0 : x - WittVector.teichmuller p (x.coeff 0) = 0
  · exact ⟨0, by rw [mul_zero, add_zero]; exact sub_eq_zero.mp h0⟩
  obtain ⟨m, b, hb, hdb⟩ := WittVector.exists_eq_pow_p_mul _ h0
  have hc : (x - WittVector.teichmuller p (x.coeff 0)).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero (x - WittVector.teichmuller p (x.coeff 0)) (WittVector.teichmuller p (x.coeff 0))
    rw [sub_add_cancel, WittVector.teichmuller_coeff_zero] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  rcases m with _ | m
  · rw [hdb, pow_zero, one_mul] at hc
    exact absurd hc hb
  · refine ⟨(p : WittVectorSubfieldCarrier p) ^ m * b, ?_⟩
    rw [← mul_assoc, ← pow_succ', ← hdb, add_sub_cancel]
variable {n : ℕ} {A : Type} [Fintype A] [DecidableEq A] {Q : Matrix A A (WittVectorSubfieldCarrier p) → Prop}
/-- 用归纳法证明 Q (Matrix.transvection a b x)。 -/ theorem matrixTransvection_4 (hZImpl : ∀ a b (c : ℤ), a ≠ b → Q (Matrix.transvection a b (c : WittVectorSubfieldCarrier p)))
    (hD : ∀ a (t : (PFC p)ˣ), Q (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : PFC p)))))
    (h1 : Q 1) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (hcong : ∀ g h, (∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) → Q g → Q h) {a b : A} (hab : a ≠ b) (x : WittVectorSubfieldCarrier p) :
    Q (Matrix.transvection a b x) := by
  have hzeroA : Q (Matrix.transvection a b 0) := by rw [Matrix.transvection_zero]; exact h1
  have haddAux : ∀ x y, Q (Matrix.transvection a b x) → Q (Matrix.transvection a b y) → Q (Matrix.transvection a b (x + y)) := fun x y hx hy => by
    rw [← Matrix.transvection_mul_transvection_same _ _ hab]; exact hmul _ _ hx hy
  have hnatImpl : ∀ (k : ℕ) y, Q (Matrix.transvection a b y) → Q (Matrix.transvection a b (k * y)) := by
    intro k y hy
    induction k with
    | zero => rw [Nat.cast_zero, zero_mul]; exact hzeroA
    | succ k ih => rw [Nat.cast_succ, add_one_mul]; exact haddAux _ _ ih hy
  have hWittVectorEq_3 : ∀ (t : PFC p) y, Q (Matrix.transvection a b y) → Q (Matrix.transvection a b (WittVector.teichmuller p t * y)) := by
    intro t y hy
    by_cases ht : t = 0
    · rw [ht, WittVector.teichmuller_zero, zero_mul]; exact hzeroA
    have hinv : WittVector.teichmuller p ((Units.mk0 t ht : (PFC p)ˣ) : PFC p) * WittVector.teichmuller p (((Units.mk0 t ht)⁻¹ : (PFC p)ˣ) : PFC p) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have key := matrixEq_380 hab hinv y
    simp only [Units.val_mk0] at key
    rw [← key]
    exact hmul _ _ (hmul _ _ (hD a (Units.mk0 t ht)) hy) (hD a _)
  have honeA : Q (Matrix.transvection a b 1) := by simpa using hZImpl a b 1 hab
  have orderTopAux_2 : ∀ (k : ℕ) (x : WittVectorSubfieldCarrier p), ∃ y, Q (Matrix.transvection a b y) ∧ (p : WittVectorSubfieldCarrier p) ^ k ∣ x - y := by
    intro k
    induction k with
    | zero => exact fun x => ⟨0, hzeroA, by rw [pow_zero]; exact one_dvd _⟩
    | succ k ih =>
      intro x
      obtain ⟨z, hz⟩ := xEqWittVector_2 x
      obtain ⟨y, hy, hzy⟩ := ih z
      refine ⟨WittVector.teichmuller p (x.coeff 0) * 1 + (p : WittVectorSubfieldCarrier p) * y, haddAux _ _ (hWittVectorEq_3 _ _ honeA) (hnatImpl p y hy), ?_⟩
      have hxy : x - (WittVector.teichmuller p (x.coeff 0) * 1 + (p : WittVectorSubfieldCarrier p) * y) = (p : WittVectorSubfieldCarrier p) * (z - y) := by
        rw [mul_one]; nth_rewrite 1 [hz]; ring
      rw [hxy, pow_succ']
      exact mul_dvd_mul_left _ hzy
  obtain ⟨y, hy, hxy⟩ := orderTopAux_2 n x
  refine hcong _ _ (fun i j => ?_) hy
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  split_ifs
  · rw [add_sub_add_left_eq_sub]; exact dvd_sub_comm.mp hxy
  · rw [sub_self]; exact dvd_zero _
end Witt
end PrimeMatrixCond_8
open PrimeMatrixCond_8 in
/-- 由 p 推出 PrimeMatrixCond_8。 -/ theorem hcongMatrix : PrimeMatrixCond_8 := by
  intro p _ n A _ _ Q hZImpl hD h1 hmul hcong
  have hT : ∀ a b (x : WittVectorSubfieldCarrier p), a ≠ b → Q (Matrix.transvection a b x) := fun a b x hab => matrixTransvection_4 hZImpl hD h1 hmul hcong hab x
  exact ⟨hT, fun g hg => matrixMatrixCond_2 hT h1 hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) g hg⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M37458
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.ModuleRealization
open APF.ResGeo (PFC VecPow bVec)
namespace ArithAllDegreesFormCond_16
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 求出 wittVectorTeichmuller (u ++ v) 的等价表达式。 -/
theorem addEq_118 (u v : List (VecPow p m × PFC p)) : wittVectorTeichmuller (u ++ v) = wittVectorTeichmuller u + wittVectorTeichmuller v := by
  simp [wittVectorTeichmuller, List.map_append, List.sum_append]
/-- 求出 wittVectorTeichmuller (L.flatMap f) 的等价表达式。 -/ theorem flatMapEqSum {ι : Type} (L : List ι) (f : ι → List (VecPow p m × PFC p)) :
    wittVectorTeichmuller (L.flatMap f) = (L.map fun i => wittVectorTeichmuller (f i)).sum := by
  induction L with
  | nil => simp [wittVectorTeichmuller]
  | cons a L ih => simp [List.flatMap_cons, addEq_118, ih]
/-- 改写后证明维特向量的等式。 -/ theorem mvPolyEqFinsupp (l c : ℕ) (hc : c < m + 1) :
    mvPolyAux_30 (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : VecPow p m) = Finsupp.single l ((p : WittVectorSubfieldCarrier p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold mvPolyAux_30
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]
/-- 给出 submodSubfieldSubfield_3 的逐点定义。 -/ def submodSubfieldSubfield_3 (l : ℕ) (t : ℕ → PFC p) (n : ℕ) : List (VecPow p m × PFC p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)
/-- 用归纳法证明维特向量的归属条件。 -/ theorem finsuppSingle_11 (l : ℕ) (t : ℕ → PFC p) (n : ℕ) (hn : n ≤ m + 1) :
    wittVectorTeichmuller (submodSubfieldSubfield_3 (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [submodSubfieldSubfield_3, wittVectorTeichmuller]
  | succ n ih =>
    have hlast := mvPolyEqFinsupp (p := p) (m := m) l n (by omega)
    rw [submodSubfieldSubfield_3, List.range_succ, List.map_append, addEq_118, ← submodSubfieldSubfield_3, ih (by omega), Finset.sum_range_succ, Finsupp.single_add]
    simp only [wittVectorTeichmuller, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]
end ArithAllDegreesFormCond_16
open ArithAllDegreesFormCond_16 in
/-- 分情况证明条件 ArithAllDegreesFormCond_16。 -/ theorem supportToList_2 : ArithAllDegreesFormCond_16 := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => submodSubfieldSubfield_3 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, submodSubfieldSubfield_3, List.mem_map, List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have hAlgNeZero : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [hAlgNeZero]
  · intro l
    rw [flatMapEqSum, Finset.sum_map_toList w.support fun i => wittVectorTeichmuller (submodSubfieldSubfield_3 (m := m) i (t i) (m + 1))]
    simp only [finsuppSingle_11 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M09514
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 求出 (c • v).update a (s * (c • v) a) 的等价表达式。 -/ private theorem updateEq_15 (c s : WittVectorSubfieldCarrier p) (v : IsUnitRealZMODCondCarrier p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]
/-- 逐步推得 (X.nlA a).DifferentiableIcc (X.ζ N)。 -/ private theorem evalDistinctBotLe {a : ℕ} (ha : a ≠ 0) {N : sr5 p m} (hN : N.FG) (h : N ≤ eval2 (bVec 0)) :
    (X.nlA a).DifferentiableIcc (X.ζ N) := by
  have evalNe2 := SpanEqEqSelf.finsuppSingle8 (N := N) (N' := ⊥) (a := a)
    (h.trans (SpanEqEqSelf.evalIdBd 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at evalNe2
  exact X.powBd24 (.inl hN) evalNe2
/-- 改写后证明关于X.Over的断言。 -/ private theorem overTor {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (PFC p)ˣ) {y : Ω.F} (hy : X.Over {N | RkH 1 0 N} y) :
    X.Over {N | RkH 1 0 N} (sgSub ((X.nlA a).tor p D r) • y) := by
  refine SFModules.Over.mvPE ?_ hy
  rw [MatMod.torEqPow]
  refine SFModules.SFIsHom.instMulIdCard ?_ ?_ _
  · rw [X.aevalId2L]
    exact SFModules.Over.zeta (SpanEqEqSelf.evalSF ha).1
  · rw [X.smBdEq]
    exact SFModules.Over.zeta (SpanEqEqSelf.evalSF ha).2
/-- 逐步推得条件 PrimeSubfieldCond_13。 -/ theorem limCancel : PrimeSubfieldCond_13 := by
  intro lim cancel limCancel_2 p _ m Ω κ X O a t v j y ha hv0Aux hj ⟨hy, hmodAux⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have hMono7 : ∀ D, sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • X.ζ (isHomMap (bVec 0) (m + 1 - j)) = X.ζ (isHomMap (bVec 0) (m + 1 - j)) := fun D =>
    DisjointApply.torEqY (evalDistinctBotLe ha (smSingleton _ _) (SpanEqEqSelf.evalIdBd2 _ _)) D _
  have starStarMulEq : ∀ D, sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • X.ζ (eval2 (bVec 0)) = X.ζ (eval2 (bVec 0)) := fun D =>
    DisjointApply.torEqY (evalDistinctBotLe ha (Submodule.fg_span_singleton _) le_rfl) D _
  have exMatFull : ∀ D, (APF.RMA.box (APF.RMA.box (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) (X.ζ (isHomMap (bVec 0) (m + 1 - j)))) (X.ζ (eval2 (bVec 0)))) =
      (APF.RMA.box (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v)) (X.ζ (eval2 (bVec 0)))) := by
    intro D
    calc _ = sgSub ((X.nlA a).tor p D (adjoinRoot D t)) •
          (APF.RMA.box (APF.RMA.box y (X.ζ (isHomMap (bVec 0) (m + 1 - j)))) (X.ζ (eval2 (bVec 0)))) := by
          rw [sg17.boxE, sg17.boxE, hMono7, starStarMulEq]
      _ = _ := by rw [hmodAux, sg17.boxE, starStarMulEq]
  have h0 : ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) 0 = 0 := by simp [hv0Aux]
  obtain ⟨c, hc⟩ := O.smLeSum a t _ ha h0
  rw [updateEq_15] at hc
  have tendstoGtEval : ∀ᶠ D in atTop, SuccH (APF.RMA.box (APF.RMA.box (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) (X.ζ (isHomMap (bVec 0) (m + 1 - j))))
      (X.ζ (eval2 (bVec 0)))) (APF.RMA.box (O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v.update a (WittVector.teichmuller p (t : PFC p) * v a)))
      (X.ζ (eval2 (bVec 0)))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [exMatFull]
    refine (hD.box (SuccH.reflA _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, hFacE⟩ := eventually_atTop.1 tendstoGtEval
  have rangeBd2 : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, SuccH (sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y)
      (sgSub ((X.nlA a).tor p D' (adjoinRoot D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (overTor ha D _ hy) (overTor ha D' _ hy) ?_
    refine ((hFacE D hD).trans (hFacE D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D := div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 rangeBd2
  refine ⟨y', ⟨limCancel_2 p m Ω κ X _ _ y' (fun D => overTor ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, tendstoGtEval⟩
  simpa using (hD.box (SuccH.reflA (X.ζ (isHomMap (bVec 0) (m + 1 - j))) le_rfl)).box (SuccH.reflA (X.ζ (eval2 (bVec 0))) le_rfl)
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M99517
open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM
namespace PrimeSubfieldCond_2
variable {L : Type} [CRL L]
/-- 证明 dist x y ≤ δ * √(totalRank L)。 -/ theorem distBd35 {x y : L2F L} {δ : ℝ} (hδ : 0 ≤ δ) (h : SuccH x y δ) : dist x y ≤ δ * √(totalRank L) :=
  L2F.distLeMul4 hδ (fun a => h.1 a) fun a => h.2 a
/-- 利用外延性证明 {z : L2F L | SuccH x z δ} 的闭性。 -/ theorem isClosedAux_8 (x : L2F L) (δ : ℝ) : IsClosed {z : L2F L | SuccH x z δ} := by
  have eq : {z : L2F L | SuccH x z δ} = {z | x.shift (-δ) ≤ z} ∩ {z | z ≤ x.shift δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [L2F.natAbsEqStep, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [L2F.natAbsEqStep, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (L2F.clBd.preimage (continuous_const.prodMk continuous_id)).inter
    (L2F.clBd.preimage (continuous_id.prodMk continuous_const))
/-- 证明极限的等式。 -/ theorem tendstoPeriodic (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))
/-- 改写后证明 y = y'。 -/ theorem xEqY_2 (p : ℕ) [Fact p.Prime] {y y' : L2F L} {c : ℝ}
    (h : ∀ᶠ D in atTop, SuccH y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (tendstoPeriodic p |c|).mul_const √(totalRank L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact distBd35 (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))
end PrimeSubfieldCond_2
open PrimeSubfieldCond_2 in
/-- 逐步推得条件 PrimeSubfieldCond_2。 -/ theorem hyPos : PrimeSubfieldCond_2 := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have rangeBd2 : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((tendstoPeriodic p |c|).mul_const √(totalRank (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (distBd35 (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := L2F.completeSpace (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete rangeBd2
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (isClosedAux_8 (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine xEqY_2 p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := distBd35 hc h
    rwa [show totalRank (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound
end Arithmetic.AllDegreesForm
end
end

section -- P.M77006
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace ArithAllDegreesFormCond_34
/-- 由定义直接得到 moveVar (a * b) Z = moveVar a (moveVar b Z)。 -/ theorem loc4 {Γ : Type} (a b : sgEquiv) (Z : MSS → Γ) : moveVar (a * b) Z = moveVar a (moveVar b Z) := by
  rfl
/-- 改写后证明 moveVar a⁻¹ (moveVar a Z) = Z。 -/ theorem eIdL {Γ : Type} (a : sgEquiv) (Z : MSS → Γ) : moveVar a⁻¹ (moveVar a Z) = Z := by
  rw [← loc4, inv_mul_cancel]
  rfl
end ArithAllDegreesFormCond_34
open ArithAllDegreesFormCond_34 in
/-- 改写后证明条件 ArithAllDegreesFormCond_34。 -/ theorem lamKey : ArithAllDegreesFormCond_34 := by
  intro indepAux_39 p _ _ W _ D S U lam m hU hUI hok R h h' g v j hv0Aux hvu hj hg0 hgh hEval4
  have key := indepAux_39 hyPos p W D S U lam m hU hUI hok (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val hv0Aux hvu hj hg0 hgh (fun l hl => by rw [loc4, hEval4 l hl, eIdL])
  rw [← key, smul_smul, mul_inv_cancel_left]
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M93308
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC ResGG Core)
namespace PrimeNeZeroCond_63
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} (c : Core W) {n : ℕ}
/-- 证明 FMS.SubAppH c.φ。 -/ theorem torAux_7 : FMS.SubAppH c.φ := c.logAbs
/-- 求出 c.evalEqZero2 (sgSub (N.tor p D t) • x) 的等价表达式。 -/ theorem torEq_8 (N : MatMod c.W'.M) (D : ℕ) (t : (PFC p)ˣ) (x : c.W'.M.F) :
    c.evalEqZero2 (sgSub (N.tor p D t) • x) = sgSub ((N.map (torAux_7 c)).tor p D t) • c.evalEqZero2 x := by
  rw [← N.unitsEqTor (torAux_7 c)]
  exact isHomEqSgSub (torAux_7 c) _ x
/-- 给出 SuccH (c.evalEqZero2 x) (c.evalEqZero2 y) δ 的充要条件。 -/
theorem iffTor {x y : c.W'.M.F} {δ : ℝ} : SuccH (c.evalEqZero2 x) (c.evalEqZero2 y) δ ↔ SuccH x y δ := isHomIff (torAux_7 c)
/-- 证明关于N.map的断言。 -/ theorem coneAux_29 (N : MatMod c.W'.M) {x : c.W'.M.F} (h : N.DifferentiableIcc x) : (N.map (torAux_7 c)).DifferentiableIcc (c.evalEqZero2 x) :=
  (ResGeo.cone4 c.φ ((torAux_7 c) Unit)).2 h
/-- 改写后证明矩阵的等式。 -/ theorem coneMonoGt {ζ : BotCases c.W' n} {ξ : SubmodZModCarrier c.W' n} {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)} {l : A} {N : MatMod c.W'.M} (h : MatrixSubfieldCond ζ ξ Z l N) :
    MatrixSubfieldCond (backA c ζ) (fun Z w a => c.evalEqZero2 (ξ Z w a)) Z l (N.map (torAux_7 c)) := by
  refine ⟨fun a => coneAux_29 c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← torEq_8]
  exact (iffTor c).2 hD
variable [NeZero p]
/-- 逐步推得BaseSubmodZModRuleData的等式。 -/ theorem basePullGt {ζ : BotCases c.W' n} {ξ : SubmodZModCarrier c.W' n} (h : BaseSubmodZModRuleData ζ ξ) :
    BaseSubmodZModRuleData (backA c ζ) fun Z w a => c.evalEqZero2 (ξ Z w a) where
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
/-- 利用外延性证明左端表达式等于 c.evalEqZero2 (FMS.mapF φ (h Unit) x)。 -/ theorem cone21 {Ω : FMS.{0} (PFC p)} {φ : Ω.toSMS.Hom c.W'.M.toSMS} (h : FMS.SubAppH φ) (x : Ω.F) :
    FMS.mapF (c.φ.comp φ) (h.comp (torAux_7 c) Unit) x = c.evalEqZero2 (FMS.mapF φ (h Unit) x) := L2F.ext rfl
/-- 用Ω定义 suppHN。 -/ def suppHN {ζ : BotCases c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → MSS → ZMod (p ^ n)}
    (b : SmModules ζ κ j E) : SmModules (backA c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  logAbs β := (b.logAbs β).comp (torAux_7 c)
  suppE β β' N N' ne hN hN' := by
    rw [cone21 c (b.logAbs β), cone21 c (b.logAbs β'), (c.isoEqEq2 _ _).1, b.suppE β β' N N' ne hN hN']
  zMod_27 β y i hi := by rw [cone21 c (b.logAbs β), b.zMod_27 β y i hi]; rfl
  pairA β i hi := by rw [cone21 c (b.logAbs β), b.pairA β i hi]; rfl
/-- 改写后证明SubmodZModCond_8的等式。 -/ theorem monoKeyGt {ζ : BotCases c.W' n} {ξ : SubmodZModCarrier c.W' n} {κ : ℝ} (h : SubmodZModCond_8 ζ ξ κ) :
    SubmodZModCond_8 (backA c ζ) (fun Z w a => c.evalEqZero2 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨suppHN c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (isHomIff (torAux_7 c)).2 (hD x hx)
  rw [isHomEqSgSub (torAux_7 c), unitsE _ _ (torAux_7 c)] at key
  exact key
end PrimeNeZeroCond_63
/-- 由 c 推出 PrimeNeZeroCond_63。 -/ theorem torAux_2 : PrimeNeZeroCond_63 := fun _ _ _ _ c _ _ _ _ =>
  ⟨PrimeNeZeroCond_63.basePullGt c, PrimeNeZeroCond_63.monoKeyGt c⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M79407
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_11
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 改写后证明 sumMvPoly g (c • v) = c • sumMvPoly g v。 -/
theorem finsuppSumSmulIndexEq (g : stabPow p m) (c : WittVectorSubfieldCarrier p) (v : IsUnitRealZMODCondCarrier p) : sumMvPoly g (c • v) = c • sumMvPoly g v := by
  unfold sumMvPoly
  rw [Finsupp.sum_smul_index (h := fun l x => x • mvPolyAux_30 (g.1 (bVec l))) fun _ => zero_smul _ _, Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _
/-- 求出 valStrictBd g (isHomMap (bVec 0) k) 的等价表达式。 -/
theorem submodSubfieldEq_5 (g : stabPow p m) (hg : g.1 (bVec 0) = bVec 0) (k : ℕ) : valStrictBd g (isHomMap (bVec 0) k) = isHomMap (bVec 0) k := by
  rw [spanSingletonEq, hg]
/-- 求出 valStrictBd g (eval2 (bVec 0 : VecPow p m)) 的等价表达式。 -/
theorem aevalEqEq_50 (g : stabPow p m) (hg : g.1 (bVec 0) = bVec 0) : valStrictBd g (eval2 (bVec 0 : VecPow p m)) = eval2 (bVec 0) := by
  rw [eval2, span21, Set.image_singleton, hg]
/-- 改写后证明 RkH 1 0 (valStrictBd g N)。 -/ theorem hypEqMulEq {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (hh : valStrictBd g (hyp 1 0) = hyp 1 0) {N : sr5 p m}
    (h : RkH 1 0 N) : RkH 1 0 (valStrictBd g N) := by
  have exMatFull := h.valStrictBd g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← mul72, hh]
  unfold RkH at exMatFull ⊢
  rw [hyp_eq] at exMatFull
  simp only [ResGeo.column, mul_one, hg] at exMatFull
  exact exMatFull
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 求出 isHomA h (X.a g • x) 的等价表达式。 -/ theorem actEq_4 (g : stabPow p m) {M : FMS.{0} (PFC p)} {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ) (x : Ω.F) :
    isHomA h (X.a g • x) = isHomA ((X.act.coneStep g).comp h) x := L2F.ext (funext fun _ => rfl)
/-- 改写后证明 X.Over {N | RkH 1 0 N} (X.a g • y)。 -/ theorem overAux_13 {g : stabPow p m} (hg : g.1 (bVec 0) = bVec 0) (hh : valStrictBd g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | RkH 1 0 N} y) : X.Over {N | RkH 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [actEq_4]
  refine hy M _ _ n fun N hN => ?_
  rw [← actEq_4, X.zModSubfldEq g (RkH.inlInr11 hN)]
  exact hn _ (hypEqMulEq hg hh hN)
end PrimeSubfieldCond_11
open PrimeSubfieldCond_11 in
/-- 改写后证明条件 PrimeSubfieldCond_11。 -/ theorem overLineLaw : PrimeSubfieldCond_11 := by
  intro p _ m Ω κ X O g v j y hvAux hg hh hy
  obtain ⟨overLine, law⟩ := hy
  refine ⟨overAux_13 hg hh overLine, ?_⟩
  have off : ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) 0 = 0 := by rw [Finsupp.smul_apply, hvAux, smul_zero]
  have isHomogDvdCastRingHom := X.zModSubfldEq g (.inl (smSingleton (bVec 0) (m + 1 - j)))
  have logDetEqMax := X.zModSubfldEq g (.inl (Submodule.fg_span_singleton (bVec 0 : VecPow p m)))
  rw [submodSubfieldEq_5 g hg] at isHomogDvdCastRingHom
  rw [aevalEqEq_50 g hg] at logDetEqMax
  rw [← finsuppSumSmulIndexEq, ← O.move g _ off hg hh, ← isHomogDvdCastRingHom, ← logDetEqMax, ← sg17.boxE, ← sg17.boxE, ← sg17.boxE, law]
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M10452
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM
open APF.ResGeo (VecPow stabPow bVec)
variable {p m : ℕ}
/-- 证明左端元素属于 hyp (1 : stabPow p m) l。 -/ private lemma submodSubsetSpanMem_3 {k l : ℕ} (existsDenCast : k ≠ l) : (bVec k : VecPow p m) ∈ hyp (1 : stabPow p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 existsDenCast, rfl⟩
/-- 化简后得到 x l = 0。 -/ private lemma valueEqZero_405 {l : ℕ} {x : VecPow p m} (hx : x ∈ hyp (1 : stabPow p m) l) : x l = 0 := by
  have hle : hyp (1 : stabPow p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have existsDenCast : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [APF.ResGeo.column, bVec, existsDenCast]
  simpa using hle hx
/-- 求出 s.1 (Finsupp.single k c) 的等价表达式。 -/ private lemma finsuppEq_47 {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) (k : ℕ) (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : VecPow p m) = c • bVec k := by simp [bVec]
  rw [hk, map_smul, hs k]
  simp [bVec]
/-- 改写后证明 s.1 x = x。 -/ private lemma xEq_79 {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) {x : VecPow p m} (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0Aux : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [finsuppEq_47 hs, Equiv.swap_apply_of_ne_of_ne hk0Aux hki]
/-- 分情况证明 s.1 (g.1 (bVec k)) = g.1 (s.1 (bVec k))。 -/
private lemma equivSwapApplyLeftEq_2 {g s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) (hg0 : g.1 (bVec 0) = bVec 0)
    (hgi : g.1 (bVec i) = bVec i) (listHeightLog : valStrictBd g (hyp 1 0) = hyp 1 0) (hhi : valStrictBd g (hyp 1 i) = hyp 1 i) (k : ℕ) :
    s.1 (g.1 (bVec k)) = g.1 (s.1 (bVec k)) := by
  by_cases hk0Aux : k = 0
  · subst hk0Aux
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have hmem0 : g.1 (bVec k) ∈ hyp (1 : stabPow p m) 0 := by
    rw [← listHeightLog]; exact Submodule.mem_map_of_mem (submodSubsetSpanMem_3 hk0Aux)
  have hSubmodSubfieldEqBy : g.1 (bVec k) ∈ hyp (1 : stabPow p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (submodSubsetSpanMem_3 hki)
  rw [xEq_79 hs (valueEqZero_405 hmem0) (valueEqZero_405 hSubmodSubfieldEqBy), hs k, Equiv.swap_apply_of_ne_of_ne hk0Aux hki]
/-- 利用外延性证明条件 PrimeSubgroupZModCond。 -/ theorem subtypeLinearEquiv : PrimeSubgroupZModCond := by
  intro p _ m g s i hs hg0 hgi listHeightLog hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : VecPow p m) = c • bVec k := by simp [bVec]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [equivSwapApplyLeftEq_2 hs hg0 hgi listHeightLog hhi k]
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M07511
noncomputable section
namespace Arithmetic.AllDegreesForm
namespace PrimeMatrixCond_7
open APF.ResGeo (PFC)
variable {p : ℕ} [Fact p.Prime]
/-- 选取 i 使 LinearIndependent (PFC p) v。 -/ theorem linearIndependentEqCoeff {A σ : Type} [Fintype A] (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hw : IsFrame w) :
    ∃ (i : σ ↪ A) (v : A → A → PFC p), LinearIndependent (PFC p) v ∧ ∀ α l, v (i α) l = (w α l).coeff 0 := by
  let r : σ → A → PFC p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (PFC p) r := hw
  have hs : LinearIndepOn (PFC p) id (Set.range r) := (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (PFC p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) := ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h => hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → PFC p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl
/-- 利用外延性证明 h.det 的可逆性。 -/ theorem isUnitDet_11 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittVectorSubfieldCarrier p)) (v : A → A → PFC p)
    (hvAux : LinearIndependent (PFC p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hmapAux : (WittVector.constantCoeff : WittVectorSubfieldCarrier p →+* PFC p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have hdetAux : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← hmapAux, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [hdetAux]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hvAux)).ne_zero
/-- 利用外延性证明维特向量的等式。 -/ theorem matrixEqOne_50 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittVectorSubfieldCarrier p)) (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (WittVectorSubfieldCarrier p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0 (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittVectorSubfieldCarrier p))]
  exact hu.mul_val_inv
end PrimeMatrixCond_7
open PrimeMatrixCond_7 in
/-- 分情况证明条件 PrimeMatrixCond_7。 -/ theorem matrixWittVector_3 : PrimeMatrixCond_7 := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, hvAux, hvw⟩ := linearIndependentEqCoeff w hw
  let h : Matrix A A (WittVectorSubfieldCarrier p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have mulLeAdd : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [mulLeAdd, hvw]
    · simp [h, hx]
  have hu := isUnitDet_11 h v hvAux hres
  exact ⟨i, _, matrixEqOne_50 h hu, fun α => ⟨rfl, fun l => mulLeAdd α l⟩⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M43269
open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM Arithmetic.AllDegreesForm
variable {K : Type} [Field K] {M : FMS.{0} K}
/-- 逐步推得 n.MsSetCell (⨅ i, S i)。 -/ private theorem comapBoundCellIff (n : MatMod M) {ι : Type} (S : ι → M.Sub Unit) (h : ∀ i, n.MsSetCell (S i)) :
    n.MsSetCell (⨅ i, S i) := by
  obtain ⟨C, -, -, comapBdL⟩ := n.cellIff
  refine (comapBdL _).1 (msStab fun E _ => ?_)
  refine le_iInf fun i => (SMS.Sub.monotoneLLe _ (iInf_le S i)).trans ?_
  exact stab11 ((comapBdL (S i)).2 (h i)) _
/-- 由双向不等式得到 w.step a = ⨅ D, (z D).step (a - e D)。 -/ private theorem stepEq_57 {L : Type} [CRL L] (z : ℕ → L2F L) (w : L2F L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (opTgt : ∀ D, SuccH (z D) w (e D)) (a : ℝ) : w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (opTgt D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((opTgt D).1 (a - e D)).trans (w.anti ?_))
  linarith
/-- 改写后证明 n.DifferentiableIcc w。 -/ private theorem limEventuallyAtTop {p : ℕ} (hp : 1 < p) (n : MatMod M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.DifferentiableIcc (z D)) (lim : AtTopCond_2 p z w) : n.DifferentiableIcc w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, hFacE⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp (tendsto_add_atTop_nat D₀))
  have opTgt : ∀ D, SuccH (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (hFacE _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [stepEq_57 (fun D => z (D + D₀)) w _ he opTgt a]
  exact comapBoundCellIff n _ fun D => hz (D + D₀) _
/-- 由 p 推出 PrimeSubfieldCond_15。 -/ theorem limOut : PrimeSubfieldCond_15 := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact limEventuallyAtTop (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (isHomIff h).2 hD⟩
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M59866
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_14
variable {p m : ℕ}
/-- 改写后证明 g.1 a = a。 -/ theorem aEq_56 {g : stabPow p m} {i : ℕ} {a : VecPow p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : EquivSwapCond g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have hAlgNeZero : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • bVec (p := p) (j := m) l := by simp [bVec]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne hAlgNeZero hli]
/-- 改写后证明 valStrictBd g (isHomMap a j) = isHomMap a j。 -/
theorem spanSingletonEq {g : stabPow p m} {i : ℕ} {a : VecPow p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : EquivSwapCond g i) (j : ℕ) :
    valStrictBd g (isHomMap a j) = isHomMap a j := by
  rw [valStrictBd, isHomMap, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul, aEq_56 h0 hi hg]
end PrimeSubfieldCond_14
/-- 改写后证明条件 PrimeSubfieldCond_14。 -/ theorem inlAux_23 : PrimeSubfieldCond_14 := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.zModSubfldEq g (Or.inl (smSingleton a j)), PrimeSubfieldCond_14.spanSingletonEq h0 hi hg]
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M16598
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_12
/-- 改写后证明 u.RealZMODCond n w。 -/ theorem realZMODCondV {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : IsUnitRealZMODCondCarrier p} (huv : u.RealZMODCond n v)
    (hvw : v.RealZMODCond n w) : u.RealZMODCond n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h
end PrimeSubfieldCond_12
/-- 由 subfieldAux_129 推出 PrimeSubfieldCond_12。 -/ theorem wordAux_3 : PrimeSubfieldCond_12 := by
  intro subfieldAux_129 hcardAux_6 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := hcardAux_6 p m w hw
  exact (subfieldAux_129 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (PrimeSubfieldCond_12.realZMODCondV huw hc))
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M14099
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明左端表达式等于 |(discr F : ℚ)|⁻¹。 -/ theorem fractionalIdealEqDiscr :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) = |(discr F : ℚ)|⁻¹ := by
  have h := congrArg FractionalIdeal.absNorm (coeIdeal_differentIdeal ℤ ℚ F (𝓞 F))
  rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F), map_inv₀] at h
  rw [← inv_inv (FractionalIdeal.absNorm _), ← h]
  simp [Nat.cast_natAbs]
/-- 改写后证明绝对范数的等式。 -/ theorem discrEq_3 :
    6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹ * (6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹) = 36 := by
  have hD0 : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
  have hs : √|(discr F : ℝ)| * (√|(discr F : ℝ)| * |(discr F : ℝ)|⁻¹) = 1 := by
    rw [← mul_assoc, Real.mul_self_sqrt hD0.le, mul_inv_cancel₀ hD0.ne']
  rw [FractionalIdeal.absNorm_one, fractionalIdealEqDiscr]
  push_cast
  rw [mul_one, div_mul_div_comm, ← Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), hs, Real.one_rpow]
  norm_num
/-- 选取 e 使 ReprExpCond e。 -/ theorem existsBasisFinrank (wide : NumFieldFractionalIdealCond_4) (reduced : NormedAddCommGroupInnerProduct_5) (hd : 2 ≤ finrank ℚ F) :
    ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ReprExpCond e := by
  have hI' : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  obtain ⟨x, ε, hε, h1, h2⟩ := wide F 1 _ one_ne_zero hI'
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := Module.finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  let v : Basis (Fin (finrank ℚ F + finrank ℚ F)) ℤ (𝓞 F × 𝓞 F) := (ω.prod ω).reindex finSumFinEquiv
  let ψ : 𝓞 F × 𝓞 F →+ withLpEuclidean F := (mvPDvdEval F x ε).comp
    ((algebraMap (𝓞 F) F).toAddMonoidHom.prodMap (algebraMap (𝓞 F) F).toAddMonoidHom)
  have hψ (p : 𝓞 F × 𝓞 F) : ψ p = mvPDvdEval F x ε ((p.1 : F), (p.2 : F)) := rfl
  let b : Fin (finrank ℚ F + finrank ℚ F) → withLpEuclidean F := fun i => mvPDvdEval F x ε (((v i).1 : F), ((v i).2 : F))
  have hb : LinearIndependent ℝ b := linearIndependentEqBot x hε.ne' v
  have hspanA : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => mvPDvdEval F x ε ((p.1 : F), (p.2 : F))) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact (submodIff_33 x ε v _).2 ⟨p, rfl⟩
  set ρ := 6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹ with hρ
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
    obtain ⟨p, rfl⟩ := (submodIff_33 x ε v z).1 hz
    exact oneLeDiscr hε h1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.1, rfl⟩)
      (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.2, rfl⟩) (hNeA p hz0Aux)
  have hSpanGtWithLp : ∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖ := by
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
  -- 用 i 代表上式，随后只需处理这个新变量。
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
  have hj : ‖ψ (a • e' j')‖ ≤ house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ') := by
    rw [hmul]
    refine (normLeHouse_4 x ε _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
    rw [← hψ, heAux j']
    exact hlen j'
  have hK : 0 ≤ (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 1) *
      Real.exp (Real.log (finrank ℚ F + finrank ℚ F : ℕ) * (1 + Real.log (finrank ℚ F + finrank ℚ F : ℕ) / 2)) := by
    positivity
  change |c i'| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)
  calc |c i'| ≤ _ := hcoord c i'
    _ ≤ _ * ρ * (house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ')) := by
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

section -- P.M60278
namespace Arithmetic.Flat
open Arithmetic.AllDegreesForm
/-- 把整环求值、不同理想、局部大小和维特坐标的结论逐项填入加权消失引理的前提。 -/ theorem conductorElement : ConductorElementArchElementData where
  ring := aevalCEqIntCast
  hValueEqZero_4 := ringOfIntegersBasis_2
  conductor := eqZeroOrPosAbsurd
  mvPolyNorm := mvPolyMvPoly_3
  element := hcomapEqArith
  arch := finrankFinrankPos_29
  place := arithmeticAllDegreesForm_64
  inlDerivative := hfinCompHu
  elementAux := hpreimageSubSize
  values := logHLdef
  identity := lamUse
  grpOver := subfieldEq_21
  formula := cardHlocNoeth
end Arithmetic.Flat
end

section -- P.M05720
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.ModuleRealization
open APF.ResGeo (PFC VecPow bVec)
namespace ArithAllDegreesFormCond_44
/-- 求出 (Finsupp.single k a : VecPow p m) 的等价表达式。 -/ theorem finsuppEq_51 {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : VecPow p m) = a • bVec k := by
  simp [bVec, Finsupp.smul_single]
end ArithAllDegreesFormCond_44
open ArithAllDegreesFormCond_16 ArithAllDegreesFormCond_44 in
/-- 分情况证明条件 ArithAllDegreesFormCond_44。 -/ theorem supportToList : ArithAllDegreesFormCond_44 := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => submodSubfieldSubfield_3 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, submodSubfieldSubfield_3, List.mem_map, List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, finsuppEq_51 l _⟩
  · intro l
    rw [flatMapEqSum, Finset.sum_map_toList w.support fun i => wittVectorTeichmuller (submodSubfieldSubfield_3 (m := m) i (t i) (m + 1))]
    simp only [finsuppSingle_11 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M87437
namespace Arithmetic.AllDegreesForm
open Module
/-- 借助整数运算证明条件 NumFieldBasisCond_6。 -/ theorem wideReduced : NumFieldBasisCond_6 := by
  intro wide reduced F _ _
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · exact existsBasisFinrank_2 (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  · exact existsBasisFinrank wide reduced h
end Arithmetic.AllDegreesForm
end

section -- P.M49466
namespace Arithmetic.AllDegreesForm
open ModuleRealization ModuleRealization.IsAlgZero
/-- 由 limUniq 推出 ArithAllDegreesFormCond_17。 -/ theorem limOutWord : ArithAllDegreesFormCond_17 :=
  limUniq succWittVector subZeroLeAntisymm aevalEqTop limOut supportToList_2 wordAux_3 zModSubmodSubfield overLineLaw limCancel
    inlAux_23 subtypeLinearEquiv commSubgroupSub hclosureHcong
end Arithmetic.AllDegreesForm
end

section -- P.M34786
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 用多项式估计证明条件 PrimesIntegralEqCond_4。 -/
theorem logLogNatCastNonneg (box : LogLog) (evalEqEvalDistinct : ConvIndexTheory.PrimesIntegralEqCond_2) : PrimesIntegralEqCond_4 := by
  intro A q n y z R hn hR xEqZero sr8 hy hz
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hy' : StepLog y 1 R := suppMonomialIff.2 hy
  have hz' : StepLog z 1 R := suppMonomialIff.2 hz
  have col := mul_le_mul_of_nonneg_left (evalEqEvalDistinct A one_pos xEqZero sr8 hy' hz' q n hn) diffExp
  have part := (box A y z R hR xEqZero sr8 hy hz).1.2 {q}
  rw [Finset.sum_singleton] at part
  simp only [mul_add, mul_sub] at col
  simp only [SmMask.logAux_2]
  nlinarith [part, col]
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
