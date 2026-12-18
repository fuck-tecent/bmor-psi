import Conjectures.Goldbach.AlreadSlopeTwo.FibreDistances
import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates2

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

/-! 把直线上的剩余类模型延拓到维特向量上，检验矩阵作用和坐标的相容性。 逐层约化维特向量，比较模素数幂的线性作用与剩余域上的作用。 在各个素数处比较子模与其像的秩，用行列式和互素条件估计局部次数的损失。 -/

section -- P.M01319
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ}
/-- 以 Matrix.of fun _ => r 定义此量。 -/
def matrixAux_289 {A : Type} (r : A → WittVectorSubfieldCarrier p) : Matrix Unit A (WittVectorSubfieldCarrier p) := Matrix.of fun _ => r
/-- 用维特向量定义 singleWittVector。 -/
def singleWittVector {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → PFC p) : A → WittVectorSubfieldCarrier p :=
  ∑ l, Pi.single (k l) ((p : WittVectorSubfieldCarrier p) ^ c l * WittVector.teichmuller p (t l))
/-- 根据条件分段定义 elimMatrix_3。 -/ def elimMatrix_3 (ξ : SubmodZModCarrier W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A] [DecidableEq L]
    [DecidableEq N] (Z : A → MSS → ZMod (p ^ n)) (V : N × L → MSS → ZMod (p ^ n)) (k : L → A) (c : L → ℕ)
    (t : L → PFC p) (j : Fin n) (i : N) : W.M.F :=
  (APF.RMA.box (ξ (Sum.elim Z V) (matrixAux_289 (Sum.elim 0 fun q => if q.1 = i then 1 else 0)) (Pi.single ((), j) 1))
    (ResGeo.boxSum Finset.univ fun l => ξ (Sum.elim Z V)
      (matrixAux_289 (Sum.elim (Pi.single (k l) ((p : WittVectorSubfieldCarrier p) ^ c l * WittVector.teichmuller p (t l))) (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)))
/-- 要求以 L * ((j : ℝ) + 1) * κ / (N + 1) 为上界。 -/ def PrimeNeZeroCond_41 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ),
    BaseSubmodZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (N L : ℕ)
      (V : Fin (N + 1) × Fin L → MSS → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → PFC p) (j : Fin n),
      LocU (fun ω α => Sum.elim Z V α ω) → IsFrame (matrixAux_289 (singleWittVector k c t)) →
      dist (ξ Z (matrixAux_289 (singleWittVector k c t)) (Pi.single ((), j) 1))
          (ResGeo.boxSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimMatrix_3 ξ Z V k c t j i) ^ 2 ≤ L * ((j : ℝ) + 1) * κ / (N + 1)
/-- 记录与矩阵有关的约束。 -/ def LamCond_29 : Prop := PrimeSubfieldCond_4 → PrimeNeZeroCond_41 → LamSubmodCond_9 →
  PrimeNeZeroCond_3 fun S U lam m => LamSubmodCond_2 S U lam m DerivationMatrixPosValData → LamSubmodCond_2 S U lam m fun _ => True
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M99294
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_41
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ}
/-- 根据条件分段定义 lastAux_3。 -/ def lastAux_3 {ρ : Type} (j : Fin n) (c : ρ → ℝ≥0) : ρ × Fin n → ℝ≥0 := fun q => if q.2 = j then c q.1 else 0
/-- 分情况证明 lastAux_3 j (t • c) = t • lastAux_3 j c。 -/
theorem smulApplySmulEqMulEq_5 {ρ : Type} (j : Fin n) (t : ℝ≥0) (c : ρ → ℝ≥0) : lastAux_3 j (t • c) = t • lastAux_3 j c := by
  funext q
  simp only [lastAux_3, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp
/-- 改写后证明和式的等式。 -/ theorem sumEq_295 {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (j : Fin n) (c d : ρ → ℝ≥0) :
    ∑ x, ∑ y, (lastAux_3 j c x : ℝ) * Ultralimits.cardEqT ρ n κ x y * lastAux_3 j d y = ((j : ℕ) + 1) * κ * ∑ r, (c r : ℝ) * d r := by
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ h => by simp [lastAux_3, h]) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r' _ h => by simp [Ultralimits.cardEqT, Ne.symm h]) (by simp),
    Finset.sum_eq_single j (fun j' _ h => by simp [lastAux_3, h]) (by simp)]
  simp [lastAux_3, Ultralimits.cardEqT]
  ring
omit [Fact p.Prime] in
/-- 证明 LocU fun ω α => Z α ω。 -/
theorem zModToFunGt_6 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z : A → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n))
    (hU : LocU fun ω α => Sum.elim Z V α ω) : LocU fun ω α => Z α ω := by
  let f : (A ⊕ B → ZMod (p ^ n)) →+ (A → ZMod (p ^ n)) :=
    { toFun := fun g a => g (Sum.inl a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact hU.comp (ResGeo.cardEqSubtype f fun g => ⟨Sum.elim g 0, rfl⟩)
omit [NeZero p] in
/-- 分情况证明 IsFrame (w.updateRow α (w α + s • w γ))。 -/
theorem updateRowAux {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (WittVectorSubfieldCarrier p)} {α γ : σ}
    (hαγ : α ≠ γ) (s : WittVectorSubfieldCarrier p) (hw : IsFrame w) : IsFrame (w.updateRow α (w α + s • w γ)) := by
  rw [IsFrame, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, ((w.updateRow α (w α + s • w γ)) x l).coeff 0 = (w x l).coeff 0 + if x = α then s.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    by_cases hx : x = α
    · subst hx
      simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [hx]
  have key := hw (g + Pi.single γ (g α * s.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply, ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx
    simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x
variable {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}
/-- 化简后得到 ξ Z w 0 = 0。 -/ theorem matrixEqEqOne_2 (hξ : BaseSubmodZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hU : LocU fun ω α => Z α ω) (hw : IsFrame w) : ξ Z w 0 = 0 := by
  simpa using hξ.smul Z w 0 0 hU hw
/-- 求出 ResGeo.boxSum s (fun x => ξ Z w (g x)) 的等价表达式。 -/
theorem spanEqSum_7 (hξ : BaseSubmodZModBotData ζ ξ κ) {A σ ι : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (hU : LocU fun ω α => Z α ω) (hw : IsFrame w)
    (s : Finset ι) (g : ι → σ × Fin n → ℝ≥0) : ResGeo.boxSum s (fun x => ξ Z w (g x)) = ξ Z w (∑ x ∈ s, g x) := by
  have key : ∀ l : List ι, (l.map fun x => ξ Z w (g x)).foldr (APF.RMA.box · ·) 0 = ξ Z w (l.map g).sum := by
    intro l
    induction l with
    | nil => exact (matrixEqEqOne_2 hξ Z w hU hw).symm
    | cons x l ih => rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.sum_cons, hξ.add Z w _ _ hU hw]
  rw [ResGeo.boxSum, key, Finset.sum_map_toList]
/-- 求出 ξ Z M (lastAux_3 j (Pi.single r 1)) 的等价表达式。 -/
theorem singleEqMatrix_4 (hξ : BaseSubmodZModBotData ζ ξ κ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ] [DecidableEq ρ]
    (Z : A → MSS → ZMod (p ^ n)) (M : Matrix ρ A (WittVectorSubfieldCarrier p)) (hU : LocU fun ω α => Z α ω) (hM : IsFrame M) (j : Fin n)
    (r : ρ) {v : A → WittVectorSubfieldCarrier p} (hvAux : M r = v) : ξ Z M (lastAux_3 j (Pi.single r 1)) = ξ Z (matrixAux_289 v) (Pi.single ((), j) 1) := by
  rw [hξ.sub Z M ⟨fun _ : Unit => r, fun _ _ _ => rfl⟩ _ hU hM ?_]
  · subst hvAux
    congr 1
    funext q
    obtain ⟨⟨⟩, j'⟩ := q
    show lastAux_3 j (Pi.single r 1) (r, j') = (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) ((), j')
    simp [lastAux_3, Pi.single_apply]
  · rintro ⟨r', j'⟩ hr
    have : r' ≠ r := fun h => hr ⟨(), h.symm⟩
    simp [lastAux_3, this]
/-- 求出 ξ Z w a 的等价表达式。 -/ theorem elimEq_67 (hξ : BaseSubmodZModBotData ζ ξ κ) {A B σ : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype σ] (Z : A → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (a : σ × Fin n → ℝ≥0) (hU : LocU fun ω α => Sum.elim Z V α ω) (hw : IsFrame w) : ξ Z w a = ξ (Sum.elim Z V) (Matrix.of fun s => Sum.elim (w s) 0) a := by
  let P : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = Sum.inl α then 1 else 0
  have e : ∀ α ω, ∑ β, (P α β : ZMod (p ^ n)) * Sum.elim Z V β ω = Z α ω := fun α ω => by
    simp [P]
  have h := hξ.pull (Sum.elim Z V) P w a hU (by simp only [e]; exact zModToFunGt_6 Z V hU) hw
  simp only [e] at h
  rw [h]
  congr 1
  ext s β
  cases β <;> simp [P, Matrix.mul_apply]
/-- 用归纳法证明和式的归属条件。 -/ theorem updateRowEq_4 (hξ : BaseSubmodZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (a : σ × Fin n → ℝ≥0) (α : σ) (χ : σ → WittVectorSubfieldCarrier p)
    (hU : LocU fun ω α => Z α ω) (hw : IsFrame w)
    (hlev : ∀ γ m, subMemL (fun j => a (α, j)) m ≤ subMemL (fun j => a (γ, j)) m) (s : Finset σ) (hs : α ∉ s) :
    IsFrame (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) ∧ ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero, Matrix.updateRow_eq_self]
    exact ⟨hw, rfl⟩
  | @insert γ s hγ ih =>
    have hNeA : α ≠ γ := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨hf, he⟩ := ih fun h => hs (Finset.mem_insert_of_mem h)
    have eq : w.updateRow α (w α + ∑ x ∈ insert γ s, χ x • w x) = (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)).updateRow α
          ((w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) α + ((p : WittVectorSubfieldCarrier p) ^ 0 * χ γ) • (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) γ) := by
      ext r x
      by_cases hr : r = α
      · subst hr
        simp [Finset.sum_insert hγ, Matrix.updateRow_ne hNeA.symm, Finset.sum_apply]
        ring_nf
      · simp [Matrix.updateRow_ne hr]
    rw [eq]
    refine ⟨?_, (hξ.mvPDvdEval Z _ a α γ 0 (χ γ) hNeA hU hf fun m => by simpa using hlev γ m).trans he⟩
    simpa using updateRowAux hNeA (χ γ) hf
/-- 根据条件分段定义 elimAux_123。 -/ def elimAux_123 {A N L : Type} [DecidableEq N] (i : N) : A ⊕ N × L → WittVectorSubfieldCarrier p :=
  Sum.elim 0 fun q => if q.1 = i then 1 else 0
/-- 用维特向量定义 matEqCard。 -/ def matEqCard {A N L : Type} [DecidableEq A] [DecidableEq N] [DecidableEq L] (k : L → A) (c : L → ℕ) (t : L → PFC p)
    (i : N) (l : L) : A ⊕ N × L → WittVectorSubfieldCarrier p :=
  Sum.elim (Pi.single (k l) ((p : WittVectorSubfieldCarrier p) ^ c l * WittVector.teichmuller p (t l))) (Pi.single (i, l) 1)
section Frames
variable {A : Type} [DecidableEq A] {L : ℕ} (k : Fin (L + 1) → A) (c : Fin (L + 1) → ℕ) (t : Fin (L + 1) → PFC p)
/-- 根据条件分段定义 matrixAux_393。 -/
def matrixAux_393 (N : ℕ) : Matrix (Option (Fin (N + 1) × Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun r => r.elim (Sum.elim (singleWittVector k c t) 0) fun q =>
    if q.2 = Fin.last L then elimAux_123 q.1 else matEqCard k c t q.1 q.2
/-- 根据条件分段定义 comapEqVal。 -/ def comapEqVal {N : ℕ} (i : Fin (N + 1)) (r : Option (Fin (L + 1))) : Option (Fin (N + 1) × Fin (L + 1)) :=
  r.elim (some (i, Fin.last L)) fun l => if l = Fin.last L then none else some (i, l)
omit [Fact p.Prime] [NeZero p] in
/-- 分情况证明Function.Injective的等式。 -/ theorem injectiveAux_115 {N : ℕ} (i : Fin (N + 1)) : Function.Injective (comapEqVal (L := L) i) := by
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
/-- 根据条件分段定义 matrixAux_517。 -/
def matrixAux_517 {N : ℕ} (i : Fin (N + 1)) : Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun r => r.elim (elimAux_123 i) fun l => if l = Fin.last L then Sum.elim (singleWittVector k c t) 0 else matEqCard k c t i l
/-- 给出 matrixAux_546 的逐点定义。 -/
def matrixAux_546 {N : ℕ} (i : Fin (N + 1)) : Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun r => r.elim (elimAux_123 i) (matEqCard k c t i)
/-- 根据条件分段定义 castNonnegCoeffNorm。 -/
def castNonnegCoeffNorm (r : Option (Fin (L + 1))) : WittVectorSubfieldCarrier p := r.elim 1 fun l => if l = Fin.last L then 0 else -1
omit [NeZero p] in
/-- 求出 matrixAux_517 k c t i 的等价表达式。 -/
theorem matrixEq_593 {N : ℕ} (i : Fin (N + 1)) : matrixAux_517 k c t i = (matrixAux_393 k c t N).submatrix (comapEqVal i) id := by
  ext r x : 2
  rcases r with _ | l
  · simp [matrixAux_517, matrixAux_393, comapEqVal]
  · by_cases hl : l = Fin.last L <;> simp [matrixAux_517, matrixAux_393, comapEqVal, hl]
omit [NeZero p] in
/-- 求出 matrixAux_546 k c t i 的等价表达式。 -/
theorem matrixEq_843 {N : ℕ} (i : Fin (N + 1)) : matrixAux_546 k c t i = (matrixAux_517 k c t i).updateRow (some (Fin.last L))
    (matrixAux_517 k c t i (some (Fin.last L)) +
      ∑ γ ∈ Finset.univ.erase (some (Fin.last L)), (castNonnegCoeffNorm γ : WittVectorSubfieldCarrier p) • matrixAux_517 k c t i γ) := by
  rw [Finset.sum_erase _ (by simp [castNonnegCoeffNorm])]
  have hNeA : ∀ m : Fin L, Fin.last L ≠ m.castSucc := fun m => (Fin.castSucc_ne_last m).symm
  ext r x : 2
  rcases r with _ | l
  · simp [matrixAux_546, matrixAux_517, Matrix.updateRow_apply]
  · by_cases hl : l = Fin.last L
    · subst hl
      rcases x with a | ⟨i', l'⟩
      · simp [matrixAux_546, matrixAux_517, castNonnegCoeffNorm, matEqCard, elimAux_123, singleWittVector, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc]
      · simp [matrixAux_546, matrixAux_517, castNonnegCoeffNorm, matEqCard, elimAux_123, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc, Pi.single_apply]
        by_cases hi : i' = i
        · subst hi
          induction l' using Fin.lastCases with
          | last => simp [hNeA]
          | cast m => simp [Fin.castSucc_inj, Finset.filter_eq, Fin.castSucc_ne_last]
        · simp [hi]
    · simp [matrixAux_546, matrixAux_517, hl, Matrix.updateRow_apply]
omit [NeZero p] in
/-- 用归纳法证明 IsFrame (matrixAux_393 k c t N)。 -/
theorem matrixAux_352 (N : ℕ) (hw : IsFrame (matrixAux_289 (singleWittVector k c t))) : IsFrame (matrixAux_393 k c t N) := by
  have hw0 := LinearIndependent.ne_zero () hw
  unfold IsFrame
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
/-- 根据条件分段定义 elimAux_118。 -/ def elimAux_118 (N : ℕ) (i : Fin (N + 1)) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun q => if q.1 = i then 1 else 0
/-- 给出 elimAux_105 的逐点定义。 -/ def elimAux_105 (N : ℕ) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 := fun r => r.elim 1 fun _ => ((N + 1 : ℕ) : ℝ≥0)⁻¹
omit [Fact p.Prime] [NeZero p] in
/-- 分情况证明和式的比较关系。 -/ theorem sumGeElim (N : ℕ) (j : Fin n) :
    ∑ i, lastAux_3 j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimAux_118 (L := L) N i) = lastAux_3 j (elimAux_105 N) := by
  funext ⟨r, j'⟩
  simp only [lastAux_3, Finset.sum_apply]
  by_cases h : j' = j
  · rcases r with _ | ⟨i', l⟩
    · simp [h, elimAux_118, elimAux_105]
    · simp [h, elimAux_118, elimAux_105]
  · simp [h]
variable {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}
/-- 求出 elimMatrix_3 ξ Z V k c t j i 的等价表达式。 -/ theorem elimMatrixEqElim (hξ : BaseSubmodZModBotData ζ ξ κ) [Fintype A] (Z : A → MSS → ZMod (p ^ n)) {N : ℕ}
    (V : Fin (N + 1) × Fin (L + 1) → MSS → ZMod (p ^ n)) (j : Fin n) (hU : LocU fun ω α => Sum.elim Z V α ω)
    (hw : IsFrame (matrixAux_289 (singleWittVector k c t))) (i : Fin (N + 1)) :
    elimMatrix_3 ξ Z V k c t j i = ξ (Sum.elim Z V) (matrixAux_393 k c t N) (lastAux_3 j (elimAux_118 N i)) := by
  have hB := matrixAux_352 k c t N hw
  have hF : IsFrame (matrixAux_517 k c t i) := by
    rw [matrixEq_593]
    exact hB.comp _ (injectiveAux_115 i)
  obtain ⟨hG, logSc⟩ := updateRowEq_4 hξ (Sum.elim Z V) (matrixAux_517 k c t i) (lastAux_3 j 1) (some (Fin.last L)) castNonnegCoeffNorm
    hU hF (fun _ _ => by simp [lastAux_3]) (Finset.univ.erase (some (Fin.last L))) (Finset.notMem_erase _ _)
  rw [← matrixEq_843] at hG logSc
  have mulLeAdd : (fun l => ξ (Sum.elim Z V) (matrixAux_289 (matEqCard k c t i l)) (Pi.single ((), j) 1)) =
      fun l => ξ (Sum.elim Z V) (matrixAux_546 k c t i) (lastAux_3 j (Pi.single (some l) 1)) :=
    funext fun l => (singleEqMatrix_4 hξ _ _ hU hG j (some l) (v := matEqCard k c t i l) rfl).symm
  change (APF.RMA.box (ξ (Sum.elim Z V) (matrixAux_289 (elimAux_123 i)) (Pi.single ((), j) 1))
    (ResGeo.boxSum Finset.univ (fun l => ξ (Sum.elim Z V) (matrixAux_289 (matEqCard k c t i l)) (Pi.single ((), j) 1)))) = _
  rw [mulLeAdd, ← singleEqMatrix_4 hξ _ _ hU hG j none (v := elimAux_123 i) rfl, spanEqSum_7 hξ _ _ hU hG, ← hξ.add _ _ _ _ hU hG]
  have hsum : lastAux_3 j (Pi.single none 1) + ∑ l, lastAux_3 j (Pi.single (some l) 1) = lastAux_3 j (1 : Option (Fin (L + 1)) → ℝ≥0) := by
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
/-- 逐点验证条件 PrimeNeZeroCond_41。 -/ theorem absurdMatrix : PrimeNeZeroCond_41 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z N L V k c t j hU hw
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := by
    rcases L with _ | L
    · exact absurd (funext fun a => by simp [matrixAux_289, singleWittVector]) (LinearIndependent.ne_zero () hw)
    · exact ⟨L, rfl⟩
  have hB := matrixAux_352 k c t N hw
  have hfunAux : (fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimMatrix_3 ξ Z V k c t j i) =
      fun i => ξ (Sum.elim Z V) (matrixAux_393 k c t N) (lastAux_3 j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimAux_118 N i)) :=
    funext fun i => by rw [elimMatrixEqElim k c t hξ Z V j hU hw i, smulApplySmulEqMulEq_5, hξ.smul _ _ _ _ hU hB]
  rw [hfunAux, spanEqSum_7 hξ _ _ hU hB, sumGeElim,
    (elimEq_67 hξ Z V _ _ hU hw).trans (singleEqMatrix_4 hξ _ _ hU hB j none (v := Sum.elim (singleWittVector k c t) 0) rfl).symm,
    intIoi, ← matEqPow, ← matEqPow, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB, sumEq_295, sumEq_295, sumEq_295]
  apply le_of_eq
  simp [Fintype.sum_option, elimAux_105, Pi.single_apply]
  field_simp
  ring
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M21812
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF.Ultralimits Arithmetic.AllDegreesForm
/-- 要求满足 SubmodZModCond_20 ξ l。 -/ def ArithAllDegreesFormCond_55 : Prop := PrimeSubfieldCond_2 → PrimeSubfieldCond_4 → PrimeNeZeroCond_41 → SubmodZModCond_22 →
  PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmodZModBotData ζ ξ κ → ∀ κ₁ l, SmOnePt ζ κ κ₁ l → SubmodZModCond_20 ξ l
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M09823
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.ModuleRealization
open APF.ResGeo (PFC)
namespace ArithAllDegreesFormCond_55
section Witt
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明 x.coeff 0 = y.coeff 0。 -/
theorem coeffEq_199 {x y : WittVectorSubfieldCarrier p} {n : ℕ} (hn : 0 < n) (h : (p : WittVectorSubfieldCarrier p) ^ n ∣ x - y) : x.coeff 0 = y.coeff 0 := by
  obtain ⟨z, hz⟩ := h
  have e := congrArg WittVector.constantCoeff hz
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hn.ne', zero_mul, sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at e
  exact e
/-- 逐点验证 IsFrame w'。 -/ theorem coeffCoeffEq_2 {A σ : Type} {w w' : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) {n : ℕ} (hn : 0 < n)
    (h : ∀ α l, (p : WittVectorSubfieldCarrier p) ^ n ∣ w α l - w' α l) : IsFrame w' := by
  have e : (fun α l => (w α l).coeff 0) = fun α l => (w' α l).coeff 0 := by
    funext α l
    exact coeffEq_199 hn (h α l)
  unfold IsFrame
  rw [← e]
  exact hw
/-- 化简后得到 IsFrame (matrixAux_289 r)。 -/
theorem matrixAux_641 {A : Type} {r : A → WittVectorSubfieldCarrier p} (a : A) (ha : r a = 1) : IsFrame (matrixAux_289 r) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h a
  simp [matrixAux_289, ha] at this
/-- 构造满足维特向量条件的 L。 -/ theorem sumEq_433 (hcongAux_3 : PrimeSubfieldCond_4) {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (r : A → WittVectorSubfieldCarrier p) :
    ∃ (L : ℕ) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → PFC p),
      (∀ a, (p : WittVectorSubfieldCarrier p) ^ n ∣ r a - singleWittVector k c t a) ∧ ∀ f : A → ℝ, ∑ q, f (k q) = n * ∑ a, f a := by
  choose T hT using fun a => hcongAux_3 p n (r a)
  let e := Fintype.equivFin (A × Fin n)
  refine ⟨Fintype.card (A × Fin n), fun q => (e.symm q).1, fun q => (e.symm q).2, fun q => T (e.symm q).1 (e.symm q).2, fun a => ?_, fun f => ?_⟩
  · have hs : singleWittVector (fun q => (e.symm q).1) (fun q => ((e.symm q).2 : ℕ)) (fun q => T (e.symm q).1 (e.symm q).2) a =
        ∑ c ∈ Finset.range n, (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (T a c) := by
      simp only [singleWittVector, Finset.sum_apply]
      rw [Equiv.sum_comp e.symm (fun q : A × Fin n =>
        (Pi.single q.1 ((p : WittVectorSubfieldCarrier p) ^ (q.2 : ℕ) * WittVector.teichmuller p (T q.1 q.2)) : A → WittVectorSubfieldCarrier p) a),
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
/-- 给出 dist (ResGeo.boxSum s u) (ResGeo.boxSum s v) 的上界。 -/ theorem distBd28 {σ : Type} (s : Finset σ) (u v : σ → X) :
    dist (ResGeo.boxSum s u) (ResGeo.boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold ResGeo.boxSum
  rw [← Finset.sum_map_toList s fun i => dist (u i) (v i)]
  generalize s.toList = m
  induction m with
  | nil => simp
  | cons a m ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBd _ _ _ _).trans (add_le_add le_rfl ih)
/-- 以 D 为上界。 -/ theorem distLeD {N : ℕ} (x y : Fin (N + 1) → X) {D : ℝ} (h : ∀ i, dist (x i) (y i) ≤ D) :
    dist (ResGeo.boxSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • x i)
      (ResGeo.boxSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • y i) ≤ D := by
  refine (distBd28 _ _ _).trans ?_
  simp only [RMA.distE]
  calc ∑ i, (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * dist (x i) (y i)
      ≤ ∑ _i : Fin (N + 1), (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * D := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast
        field_simp
end Cone
/-- 用反证法证明 d ≤ D。 -/ theorem dBound_8 {d D B : ℝ}
    (h : ∀ N : ℕ, ∃ a b : ℝ, d ≤ a + D + b ∧ a ^ 2 * ((N : ℝ) + 1) ≤ B ∧ b ^ 2 * ((N : ℝ) + 1) ≤ B) : d ≤ D := by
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
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n}
/-- 利用外延性证明左端表达式等于 ξ V (matrixAux_289 g) a。 -/
theorem elimEqMatrix_4 (hT : BaseSubmodZModRuleData ζ ξ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z : A → MSS → ZMod (p ^ n)) (V : B → MSS → ZMod (p ^ n)) (hZV : LocU fun ω α => Sum.elim Z V α ω)
    (g : B → WittVectorSubfieldCarrier p) (hg : IsFrame (matrixAux_289 g)) (a : Unit × Fin n → ℝ≥0) :
    ξ (Sum.elim Z V) (matrixAux_289 (Sum.elim 0 g)) a = ξ V (matrixAux_289 g) a := by
  have hV : LocU fun ω b => V b ω := hZV.reindexA (i := Sum.inr) Sum.inr_injective
  let M : Matrix B (A ⊕ B) ℤ := Matrix.of fun b γ => if γ = Sum.inr b then 1 else 0
  have eVA : ∀ b ω, ∑ γ, (M b γ : ZMod (p ^ n)) * Sum.elim Z V γ ω = V b ω := by
    intro b ω
    simp [M]
  have vAddRingChar : matrixAux_289 g * M.map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixAux_289 (Sum.elim 0 g) := by
    refine Matrix.ext fun u γ => ?_
    rcases γ with γ | γ <;> simp [M, matrixAux_289, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  have h := hT.pull (Sum.elim Z V) M (matrixAux_289 g) a hZV (by simp only [eVA]; exact hV) hg
  simp only [eVA, vAddRingChar] at h
  exact h.symm
omit [NeZero p] in
/-- 利用外延性证明左端表达式等于 matrixAux_184 b k c t。 -/ theorem matrixEq_599 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) (t : PFC p) :
    matrixAux_289 (Sum.elim (Pi.single k ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) (Pi.single b 1)) = matrixAux_184 b k c t := by
  refine Matrix.ext fun u x => ?_
  rcases x with x | x <;> simp [matrixAux_289, matrixAux_184, Pi.single_apply]
/-- 以 ∑ q, D q 为上界。 -/ theorem distLeSum_12 (hT : BaseSubmodZModRuleData ζ ξ) {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → MSS → ZMod (p ^ n))
    {N L : ℕ} (V : Fin (N + 1) × Fin L → MSS → ZMod (p ^ n)) (hZV : LocU fun ω α => Sum.elim Z V α ω)
    (hElimGt_2 : LocU fun ω α => Sum.elim Z' V α ω) (hL : 0 < L) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → PFC p)
    (j : Fin n) (i : Fin (N + 1)) {D : Fin L → ℝ}
    (hD : ∀ q, dist (ξ (Sum.elim Z V) (matrixAux_184 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1))
      (ξ (Sum.elim Z' V) (matrixAux_184 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1)) ≤ D q) :
    dist (elimMatrix_3 ξ Z V k c t j i) (elimMatrix_3 ξ Z' V k c t j i) ≤ ∑ q, D q := by
  have hg := matrixAux_641
    (r := fun q : Fin (N + 1) × Fin L => if q.1 = i then (1 : WittVectorSubfieldCarrier p) else 0) (i, ⟨0, hL⟩) (by simp)
  unfold elimMatrix_3
  beta_reduce
  rw [elimEqMatrix_4 hT Z V hZV _ hg, elimEqMatrix_4 hT Z' V hElimGt_2 _ hg]
  refine (distBd _ _ _ _).trans ?_
  rw [dist_self, zero_add]
  refine (distBd28 _ _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [matrixEq_599]
  exact hD q
end Rule
end ArithAllDegreesFormCond_55
/-- 逐点验证条件 ArithAllDegreesFormCond_55。 -/ theorem hZBetaReduce : ArithAllDegreesFormCond_55 := by
  intro hlim hcongAux_3 spanUniv_33 coreAux_95 p _ _ W n ζ ξ κ hn hp hex hT hfr κ₁ l hz A _ _ Z Z' v j hZImpl hZ' hvAux
  beta_reduce at hfr hz ⊢
  obtain ⟨L, k, c, t, zeroLeCardDistinct, hsum⟩ := ArithAllDegreesFormCond_55.sumEq_433 hcongAux_3 n (v ())
  have hcong : ∀ α q, (p : WittVectorSubfieldCarrier p) ^ n ∣ v α q - matrixAux_289 (singleWittVector k c t) α q := fun _ q => zeroLeCardDistinct q
  have hv' : IsFrame (matrixAux_289 (singleWittVector k c t)) := ArithAllDegreesFormCond_55.coeffCoeffEq_2 hvAux hn hcong
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      exact absurd (funext fun q => by simp [matrixAux_289, singleWittVector]) (hv'.ne_zero ())
    · exact h
  rw [hT.congr Z v _ _ hZImpl hvAux hcong, hT.congr Z' v _ _ hZ' hvAux hcong]
  have e : 4 * ((l : ℝ) * n) * ∑ α, √(ResGeo.H fun ω => Z α ω - Z' α ω) = ∑ q, 4 * (l : ℝ) * √(ResGeo.H fun ω => Z (k q) ω - Z' (k q) ω) := by
    rw [hsum fun α => 4 * (l : ℝ) * √(ResGeo.H fun ω => Z α ω - Z' α ω), ← Finset.mul_sum]
    ring
  rw [e]
  refine ArithAllDegreesFormCond_55.dBound_8 (B := L * ((j : ℝ) + 1) * κ) fun N => ?_
  obtain ⟨V, hZV, hElimGt_2, hdescAux⟩ := hT.indepFunGt (B := Fin (N + 1) × Fin L) Z Z' hZImpl hZ'
  have h1 := spanUniv_33 p W n ζ ξ κ hfr Z N L V k c t j hZV hv'
  have h2 := spanUniv_33 p W n ζ ξ κ hfr Z' N L V k c t j hElimGt_2 hv'
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [le_div_iff₀ hN] at h1 h2
  have hmid := ArithAllDegreesFormCond_55.distLeD (elimMatrix_3 ξ Z V k c t j) (elimMatrix_3 ξ Z' V k c t j) fun i =>
    ArithAllDegreesFormCond_55.distLeSum_12 hT Z Z' V hZV hElimGt_2 hL k c t j i
      (D := fun q => 4 * (l : ℝ) * √(ResGeo.H fun ω => Z (k q) ω - Z' (k q) ω)) fun q =>
        coreAux_95 hlim p W n ζ ξ κ hn hp hex hT hfr κ₁ l hz Z Z' V hZV hElimGt_2 hdescAux (i, q) (k q) (c q) (t q) j
  refine ⟨_, _, ?_, h1, h2⟩
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add le_rfl hmid) (le_of_eq (dist_comm _ _)))
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M01190
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open Arithmetic.AllDegreesForm
/-- 由 lim 推出 LamCond_9。 -/ theorem limRule_5 (digits : PrimeSubfieldCond_4) (meanA : PrimeNeZeroCond_41) (leaf : SubmodZModCond_22)
    (matrixAux_460 : ArithAllDegreesFormCond_55) (reduce : ArithAllDegreesFormCond_60) : LamCond_9 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (matrixAux_460 lim digits meanA leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M50896
namespace Arithmetic.AllDegreesForm
open ModuleRealization ModuleRealization.Frames
/-- 由 limRule_5 推出 LamCond_9。 -/ theorem limRule_3 : LamCond_9 :=
  limRule_5 succWittVector absurdMatrix ruleHY hZBetaReduce ruleHZ
end Arithmetic.AllDegreesForm
end

section -- P.M97865
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 规定和所需满足的全称条件。 -/ def LamGamCond_3 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : MatMod W.M),
    N.up = S.wittLow (gam U) lam ι (eval2 (bVec 1 : VecPow p m)) → N.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) 1) →
    N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) → N'.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0) →
    L2F.TopConst (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.degEv else N'.degEv)
/-- 规定模整数环所需满足的全称条件。 -/ def LamSubmodCond_12 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (Za : MSS → ZMod (p ^ (m + 1))) (N N' : MatMod W.M), c ≤ o →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) → LocU (fun ω b => submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    N.up = S.wittLow (gam U) lam ι (eval2 (bVec 1 : VecPow p m)) → N.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) 1) →
    N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) → N'.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0) →
    L2F.stepCan (APF.RMA.box N'.up N.up) (APF.RMA.box N'.degEv N.degEv)
      (S.G (gam U) (o + 1) (o + 1) (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * isHomE ι (bVec 1 : VecPow p m) ω)))
/-- 要求存在满足模整数环条件的 c'。 -/ def LamSubmodCond_11 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (Za : MSS → ZMod (p ^ (m + 1))) (N' : MatMod W.M), c ≤ o →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) → LocU (fun ω b => submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) → N'.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.TorH p D c'
      (S.G (gam U) (o + 1) (o + 1) (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * isHomE ι (bVec 1 : VecPow p m) ω)))
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M15279
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
open ResGeo IioEqUniv SuppIsDns in
/-- 逐点验证条件 LamSubmodCond_12。 -/ theorem lamHunif_2 : LamSubmodCond_12 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c Za N N' _ hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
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
    rw [hMulEqDivMulLeSelf, S.lamEqVec (Submodule.fg_span_singleton _), ← addEqSpan, S.wittEqAdd hγ (show SgRk (bVec 0 : VecPow p o) from rk4 1 0) le_rfl]
  have depAux_51 : N.up = S.G (gam U) (m + 1) (m + 1) E := by
    rw [hNu, S.lamEqVec (Submodule.fg_span_singleton _), ← addEqSpan, S.wittEqAdd hγ (show SgRk (bVec 1 : VecPow p m) from rk4 1 1) le_rfl]
  have hGamEq_8 : N'.degEv = (APF.RMA.box (S.co (gam U) lam (o + 1) V) (lam • negFil W I₀)) :=
    lamHunif_5.trans (lamSubmodSubfield p W Dg S U lam o ι 0 hU hI ok).1
  have hGamEq_10 : N.degEv = (APF.RMA.box (S.co (gam U) lam (m + 1) E) (lam • negFil W I₁)) := hNdImpl.trans (lamSubmodSubfield p W Dg S U lam m ι 1 hU hI ok).1
  have cVImpl := coneLam S hγ hV lam
  have subalgebraMatrixOfReal := coneLam S hγ hE lam
  have gVA := cone11 S hγ hV
  have inlA2 := cone11 S hγ hE
  have degEv : (APF.RMA.box N'.degEv N.degEv) =
      (APF.RMA.box (APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E)) (lam • negFil W (I₀ ∪ I₁))) := by
    rw [hGamEq_8, hGamEq_10, UnionSdiff.lamSm2 hd (cVImpl.2.renamingZ mvPolyAux_44) (subalgebraMatrixOfReal.2.renamingZ contDiffAtA)]
  have top : (APF.RMA.box (APF.RMA.box (S.G (gam U) (o + 1) (o + 1) V) (S.G (gam U) (m + 1) (m + 1) E))
      (APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E))) = lam • entF W (smSz (I₀ ∪ I₁)) := by
    have hLamEq_35 := lam25 S hγ ok.le hV
    rw [(dist2 hIndepEqMvPoly_2 gVA.1 cVImpl.1 hLamEq_35.box gVA.2 cVImpl.2 inlA2.2 subalgebraMatrixOfReal.2).2.2, S.lam10 hγ ok.le hV,
      S.lam10 hγ ok.le hE, ← boxE, smEqSz, smEqSz, ← smSzId2 hd]
  have hZE : LocU (pairV Za E) := by
    have e : submodZMod_20 Za E 0 false = Za := funext fun ω => by simp [submodZMod_20]
    have := SuppIsDns.coordGt2 hunif (a := false) (b := true) (by decide)
    rwa [e] at this
  set κ : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ c
  set Y : MSS → ZMod (p ^ (m + 1)) := fun ω => Za ω + κ * E ω
  set submodZMod_147 : MSS → ZMod (p ^ (o + 1)) := fun ω => lowDigits p (o + 1) (Y ω)
  have hYE : LocU (pairV Y E) := IsDnsHj.addGt4 hZE κ
  have hY : LocU Y := (indepIff.1 hYE).1
  have hYAct : LocU submodZMod_147 := PrP3.poly4 hj hY
  have split : ∀ ω, submodZMod_147 ω = V ω + lowDigits p (o + 1) κ * lowDigits p (o + 1) (E ω) := fun ω => by
    simp only [submodZMod_147, Y]
    rw [polyId2L hj, polyIdL hj, ← congrFun hred ω]
  have hIndepEq_62 : Indep submodZMod_147 E := (indepIff.1 hYE).2.2.mono (fun ω ω' e => congrArg (lowDigits p (o + 1)) e) fun _ _ e => e
  have hGamEq_3 : S.G (gam U) (o + 1) (o + 1) submodZMod_147 = S.G (gam U) (m + 1) (o + 1) Y := by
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
  have hSubmodZMod_4 : ∀ n (Z : MSS → ZMod (p ^ n)),
      S.co (gam U) lam n Z = (APF.RMA.box (S.G (lam • indicatorPr p - gam U) n n Z) (lam • sumSm2 Dg n Z)) := fun n Z => by
    rw [S.addFilterEq2]
    rfl
  have hValBoundEq : IsPolar (lam • sumSm2 Dg (o + 1) V) ∧ StabFix V (lam • sumSm2 Dg (o + 1) V) :=
    ⟨((PrSys.spanRange18 (D := Dg) _).isCentered _ hV).smul lam, (smMatCl _).1.smul lam _ ((PrSys.spanRange18 (D := Dg) _).eqv.evalEqU hV)⟩
  have matrixZModEqEval : IsPolar (lam • sumSm2 Dg (m + 1) E) ∧ StabFix E (lam • sumSm2 Dg (m + 1) E) :=
    ⟨((PrSys.spanRange18 (D := Dg) _).isCentered _ hE).smul lam, (smMatCl _).1.smul lam _ ((PrSys.spanRange18 (D := Dg) _).eqv.evalEqU hE)⟩
  have hConeEq_6 := cone11 S hγ' hV
  have hConeEq_7 := cone11 S hγ' hE
  have zMod8 : (APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E)) =
      (APF.RMA.box (APF.RMA.box (S.G (lam • indicatorPr p - gam U) (o + 1) (o + 1) V) (S.G (lam • indicatorPr p - gam U) (m + 1) (m + 1) E))
        (APF.RMA.box (lam • sumSm2 Dg (o + 1) V) (lam • sumSm2 Dg (m + 1) E))) := by
    rw [hSubmodZMod_4, hSubmodZMod_4, (dist2 hIndepEqMvPoly_2 hConeEq_6.1 hValBoundEq.1 (hSubmodZMod_4 _ V ▸ cVImpl.1) hConeEq_6.2 hValBoundEq.2 hConeEq_7.2 matrixZModEqEval.2).2.2]
  have hUnionEqCoeSubset : (I₀ : Set MAI) ⊆ (I₀ ∪ I₁ : Finset MAI) := Finset.coe_subset.2 Finset.subset_union_left
  have hUnionEqCoeSubset_2 : (I₁ : Set MAI) ⊆ (I₀ ∪ I₁ : Finset MAI) := Finset.coe_subset.2 Finset.subset_union_right
  have hx : RenamingDisjoint (I₀ ∪ I₁) (APF.RMA.box (S.G (gam U) (o + 1) (o + 1) V) (S.G (gam U) (m + 1) (m + 1) E)) :=
    (clA _).1.box _ (gVA.2.renamingZ (mvPolyAux_44.mono hUnionEqCoeSubset)) _ (inlA2.2.renamingZ (contDiffAtA.mono hUnionEqCoeSubset_2))
  have hxc : IsPolar (APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E)) ∧
      RenamingDisjoint (I₀ ∪ I₁) (APF.RMA.box (S.co (gam U) lam (o + 1) V) (S.co (gam U) lam (m + 1) E)) :=
    ⟨AddEquivEquiv.topEqv (S.lam15 hγ lam (o + 1)) (S.lam15 hγ lam (m + 1)) (indepIff.2 ⟨hV, hE, hIndepEqMvPoly_2⟩),
      (clA _).1.box _ (cVImpl.2.renamingZ (mvPolyAux_44.mono hUnionEqCoeSubset)) _ (subalgebraMatrixOfReal.2.renamingZ (contDiffAtA.mono hUnionEqCoeSubset_2))⟩
  obtain ⟨-, -, -, comapBdL⟩ := ptMat (B := InrD.cardLeMul (I₀ ∪ I₁)) ⟨hxc.1, srIff3.2 hxc.2⟩ (srIff3.2 hx)
    (by rw [topEqSz2]; exact top)
  rw [zMod14, depAux_51, degEv, ← oneSrEq]
  have hConeEq_10 := (cone11 S hγ hYAct).2
  refine comapBdL _ (srIff3.2 (hConeEq_10.renamingZ fun ω ω' h => ?_)) ?_
  · rw [split, split, mvPolyAux_44 fun n hn => h n (hUnionEqCoeSubset hn), contDiffAtA fun n hn => h n (hUnionEqCoeSubset_2 hn)]
  have mass : RMA.cPair (S.G (gam U) (o + 1) (o + 1) submodZMod_147) (entF W (smSz (I₀ ∪ I₁))) = ((o + 1 : ℕ) : ℝ) * wtMass p (gam U) := by
    have eVA : entF W V = entF W (smSz I₀) := smEqSz 0
    have card2 : entF W E = entF W (smSz I₁) := smEqSz 1
    have e : entF W (smSz (I₀ ∪ I₁)) = entF W (pairV submodZMod_147 E) := by
      rw [smSzId2 hd, ← eVA, ← card2, ← (entropyindep hIndepEqMvPoly_2).1]
      refine leBdEq (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        have h₁ := split ω
        have h₂ := split ω'
        rw [show submodZMod_147 ω = submodZMod_147 ω' from e₁, show E ω = E ω' from e₂] at h₁
        exact add_right_cancel (h₁.symm.trans h₂)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        show submodZMod_147 ω = submodZMod_147 ω'
        rw [split, split, show V ω = V ω' from e₁, show E ω = E ω' from e₂]
    rw [e, (matE19 hIndepEq_62 hConeEq_10).1, matE, S.matEqMul2 hγ le_rfl hYAct]
  rw [topEqSz2, mass, hGamEq_3, mvPDvdEval _ hγ, zMod8, mvPDvdEval _ hγ']
  have pos : ∀ u, SmSz u → 0 ≤ RMA.cPair (S.G (gam U) (m + 1) (o + 1) Y) u := fun u hu =>
    matNonneg (S.eqvReflMat hγ hj) (S.diffHj hγ hγ le_rfl le_rfl hj) hY hu
  have n₁ := pos _ ⟨I₁, inlA2.2.mono (smSz2 contDiffAtA)⟩
  have n₂ := pos _ ⟨I₁, hConeEq_7.2.mono (smSz2 contDiffAtA)⟩
  have n₃ := pos _ ⟨I₀ ∪ I₁, (smMatCl _).1.box _ (hValBoundEq.2.mono (smSz2 (mvPolyAux_44.mono hUnionEqCoeSubset))) _
    (matrixZModEqEval.2.mono (smSz2 (contDiffAtA.mono hUnionEqCoeSubset_2)))⟩
  have b₁ := matBd (S.G (gam U) (m + 1) (o + 1) Y) (S.G (gam U) (m + 1) (o + 1) Y)
    (S.G (gam U) (m + 1) (m + 1) E)
  have b₂ := matBd (S.G (gam U) (m + 1) (o + 1) Y)
    (APF.RMA.box (S.G (lam • indicatorPr p - gam U) (m + 1) (o + 1) Y) (S.G (lam • indicatorPr p - gam U) (m + 1) (m + 1) E))
    (APF.RMA.box (lam • sumSm2 Dg (o + 1) V) (lam • sumSm2 Dg (m + 1) E))
  have b₃ := matBd (S.G (gam U) (m + 1) (o + 1) Y) (S.G (lam • indicatorPr p - gam U) (m + 1) (o + 1) Y)
    (S.G (lam • indicatorPr p - gam U) (m + 1) (m + 1) E)
  have g₁ := S.gram (gam U) (gam U) (m + 1) (o + 1) (o + 1) Y hγ hγ hj hj hY
  have g₂ := S.gram (gam U) (lam • indicatorPr p - gam U) (m + 1) (o + 1) (o + 1) Y hγ hγ' hj hj hY
  rw [min_self] at g₁ g₂
  have key : (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * wtMass p (gam U)) =
      ((o + 1 : ℕ) : ℝ) * wtInner p (gam U) (gam U) + ((o + 1 : ℕ) : ℝ) * wtInner p (gam U) (lam • indicatorPr p - gam U) := by
    rw [← mul_add, mesEqLam hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * wtMass p (gam U)) ≤ _
  linarith
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M42453
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamSubmodCond_11
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W} (S : PrSys D) {U : Set ℝ} {lam : ℝ≥0}
/-- 改写后证明和的等式。 -/ theorem gam5 (ok : SrLam p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResGeo.MixRen) {a : VecPow p m}
    (ha : SgRk a) {i : ℕ} (hi : i ≤ m + 1) : g • S.wittLow (gam U) lam ι (isHomMap a i) = S.G (gam U) (m + 1) i (ResGeo.moveVar g (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]
/-- 利用外延性证明与c有关的存在性结论。 -/ theorem existsAtTopGam (hU : IsOpen U) (hI : U ⊆ windowRange p) (ok : SrLam p (gam U) lam) {o : ℕ} (ι : ℕ ↪ ℕ) {a : VecPow p o}
    (ha : a 0 = 1) (N' : MatMod W.M) (hu : N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)))
    (hd : N'.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0)) : ∃ c : ℝ, ∀ᶠ D in atTop, N'.TorH p D c (S.wittLow (gam U) lam ι (eval2 a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.gam4 hU hI ok o ι
  have hN : N' = (X.nlA 0).map hφ := MatMod.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.aevalId2L]; rfl)
    (by rw [hd, ← e _ (.inr (filterNeTop _ _)), ← X.smBdEq]; rfl)
  obtain ⟨c, hc⟩ := X.srFinsupp ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (MatMod.TorH.isHomIff2 hφ).2 (hD ())
end LamSubmodCond_11
open LamSubmodCond_11 in
/-- 逐点验证条件 LamSubmodCond_11。 -/ theorem lamElimBind : LamSubmodCond_11 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c Za N' _ hred _ hMulEqDivMulLeSelf lamHunif_5
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({elimBind p o ι 1, elimBind p m ι 1} : Finset _)
  have hPolyEqEqBy_2 : ResGeo.LocU fun ω => ResGeo.lowDigits p (o + 1) (isHomE ι (bVec 1 : VecPow p m) ω) := by
    have := (smSF (ι := ι) (l := 1) (m := m)).comp
      (ResGeo.cardEqSubtype (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [ResGeo.polyEqMod hle]
    exact this
  obtain ⟨g, hg, hgvImpl⟩ := ResGeo.conj (Z := isHomE ι (bVec 1 : VecPow p o))
    (Z' := fun ω => ResGeo.lowDigits p (o + 1) (isHomE ι (bVec 1 : VecPow p m) ω)) (I := I)
    (dependsSF (by simp [I]))
    (fun _ _ h => congrArg (ResGeo.lowDigits p (o + 1)) (dependsSF (by simp [I]) h))
    (ResGeo.ExpDep.bothA smSF hPolyEqEqBy_2)
  have hd : Disjoint {elimBind p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)), fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have hLocEq_12 : ResGeo.moveVar g (isHomE ι (bVec 0 : VecPow p o)) = isHomE ι (bVec 0) :=
    IsAlgZero.PrimeNeZeroCond_16.locEqZ_3 hg hd (dependsSF (Finset.mem_singleton_self _))
  set a : VecPow p o := bVec 0 + (p : ZMod (p ^ (o + 1))) ^ c • bVec 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (gam U) (o + 1) (o + 1) (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
      isHomE ι (bVec 1 : VecPow p m) ω)) = g • S.wittLow (gam U) lam ι (eval2 a) := by
    rw [show eval2 a = isHomMap a (o + 1) from (addEqSpan a).symm, gam5 S ok ι g (isUnitOneLike ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun hLocEq_12 ω
    have e1 := congrFun hgvImpl ω
    have ez := congrFun hred ω
    simp only [ResGeo.moveVar, Function.comp_apply] at e0 e1 ez ⊢
    simp only [a, isHomE, ResGeo.fmEqSym, ResGeo.mulEqMvP] at e0 e1 ⊢
    have hp : ResGeo.lowDigits p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) = (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [ResGeo.polyEqMod hle, map_pow, map_natCast]
    rw [ResGeo.polyId2L hle, ResGeo.polyIdL hle, ez, e0, e1, hp]
  have up := (IsAlgZero.lamAevalEq p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have degEv := (lamSubmodSubfield p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.rank_act g) = N' := MatMod.ext (by show g • N'.up = N'.up; rw [hMulEqDivMulLeSelf]; exact up)
    (by show g • N'.degEv = N'.degEv; rw [lamHunif_5]; exact degEv)
  obtain ⟨c', hc'⟩ := existsAtTopGam S hU hI ok ι ha N' hMulEqDivMulLeSelf lamHunif_5
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (MatMod.TorH.isHomIff2 (W.rank_act g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M56467
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamGamCond_3
open ResGeo
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {D : DigMod W} (S : PrSys D) {U : Set ℝ} {lam : ℝ≥0}
omit [NeZero p] in
/-- 改写后证明关于IsPolar的断言。 -/ theorem matrixCondGam_2 (ok : SrLam p (gam U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    IsPolar (S.wittLow (gam U) lam ι (eval2 (bVec l : VecPow p m))) ∧
      RenamingDisjoint {elimBind p m ι l} (S.wittLow (gam U) lam ι (eval2 (bVec l : VecPow p m))) := by
  have e : eval2 (bVec l : VecPow p m) = PPM.isHomMap (bVec l) (m + 1) := by simp [eval2, PPM.isHomMap]
  have eqvRefl := S.eqvReflMat ok.pf (le_refl (m + 1))
  rw [e, S.lamEqVec (smSingleton _ _), S.wittEqAdd ok.pf smSF7 le_rfl]
  exact ⟨eqvRefl.isCentered _ smSF, (eqvRefl.eqv.evalEqU (smSF (ι := ι) (l := l))).renamingZ (dependsSF (Finset.mem_singleton_self _))⟩
/-- 证明关于IsPolar的断言。 -/ theorem matrixCondGam (hU : IsOpen U) (hI : U ⊆ windowRange p) (ok : SrLam p (gam U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : IsPolar (S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l)) ∧
      RenamingDisjoint {elimBind p m ι l} (S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l)) :=
  ⟨(S.lamIm ok (.inr (filterNeTop 1 l))).1, (lamSubmodSubfield p W D S U lam m ι l hU hI ok).2⟩
omit [NeZero p] in
/-- 改写后证明 L2F.stepCan N.up N.degEv z。 -/ theorem topHd {I I' : Finset MAI} (hd : Disjoint I I') (N : MatMod W.M) (hu : RenamingDisjoint I N.up)
    (hd' : RenamingDisjoint I N.degEv) {z : W.M.F} (hz : IsPolar z) (on : RenamingDisjoint I' z) : L2F.stepCan N.up N.degEv z := by
  rw [N.topA.sEqStep, matEqZero6 hd.symm hz on hu, matEqZero6 hd.symm hz on hd', add_zero]
end LamGamCond_3
open ResGeo LamGamCond_3 in
/-- 改写后证明条件 LamGamCond_3。 -/ theorem lamHu : LamGamCond_3 := by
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
    · exact ⟨topHd ne.symm N' hTransLeEq_3.2 sumGtNorm.2 bu.1 bu.2, topHd ne.symm N' hTransLeEq_3.2 sumGtNorm.2 valLePow.1 valLePow.2⟩
    · exact ⟨topHd ne N bu.2 valLePow.2 hTransLeEq_3.1 hTransLeEq_3.2, topHd ne N bu.2 valLePow.2 sumGtNorm.1 sumGtNorm.2⟩
    · exact ⟨N.topA.constSmul, N.topA.constConst⟩
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M31480
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamSubmodCond_9
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
/-- 改写后证明 x.coeff 0 = y.coeff 0。 -/
theorem coeffEqRange_2 {i : ℕ} (hi : i ≠ 0) {x y : WittVectorSubfieldCarrier p} (h : (p : WittVectorSubfieldCarrier p) ^ i ∣ x - y) : x.coeff 0 = y.coeff 0 := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg WittVector.constantCoeff hc
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hi, zero_mul, sub_eq_zero] at e
  exact e
/-- 改写后证明 (z : ZMod (p ^ (N + 1))) 的可逆性。 -/
theorem isUnitZMod_4 {z : ℤ} (hz : ((z : WittVectorSubfieldCarrier p)).coeff 0 ≠ 0) (N : ℕ) : IsUnit (z : ZMod (p ^ (N + 1))) := by
  have hz' : (z : PFC p) ≠ 0 := by
    have e : ((z : WittVectorSubfieldCarrier p)).coeff 0 = (z : PFC p) := map_intCast (WittVector.constantCoeff (p := p) (R := PFC p)) z
    rwa [e] at hz
  rw [ResGeo.isUnitIffMod, ResGeo.digitAt, pow_zero, Nat.div_one, ZMod.natCast_val, ZMod.cast_intCast (dvd_pow_self p N.succ_ne_zero)]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hz' ((CharP.intCast_eq_zero_iff (PFC p) p z).2 h0)
/-- 逐点验证模整数环的等式。 -/ theorem zModGt6 {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) : LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (↑ha.unit⁻¹ * y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, ← mul_assoc, ha.mul_val_inv, one_mul]⟩
  exact hZImpl.comp (ResGeo.cardEqSubtype f hf)
/-- 化简后得到关于维特向量的断言。 -/ theorem matrixAux_136 : IsFrame (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this
/-- 逐点验证 IsFrame (Matrix.of ![r, Pi.single b 1])。 -/
theorem matrixSingle_4 {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → WittVectorSubfieldCarrier p) (hr : (r a).coeff 0 ≠ 0) :
    IsFrame (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (WittVectorSubfieldCarrier p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → WittVectorSubfieldCarrier p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold IsFrame
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply, hab, ite_false, WittVector.zero_coeff, mul_zero, add_zero] at ha
    exact (mul_eq_zero.1 ha).resolve_right hr
  subst hs
  have hb := congrFun h b
  simpa using hb
section Rule
variable [NeZero p] {W : ResGG p} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}
/-- 改写后证明维特向量的等式。 -/ theorem matrixEqZMod (F : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : WittVectorSubfieldCarrier p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hZImpl (zModGt6 hZImpl L ha) matrixAux_136
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (zModGt6 hZImpl L ha)] at h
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
/-- 分情况证明维特向量的等式。 -/ theorem matrixEq_657 (F : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) {a b : A} (hab : a ≠ b) (r : A → WittVectorSubfieldCarrier p) (hr : (r a).coeff 0 ≠ 0) (x : WittVectorSubfieldCarrier p)
    {i : ℕ} (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => r + ((p : WittVectorSubfieldCarrier p) ^ i * x) • Pi.single b 1) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  have hr' : ((r + ((p : WittVectorSubfieldCarrier p) ^ i * x) • Pi.single b 1 : A → WittVectorSubfieldCarrier p) a).coeff 0 ≠ 0 := by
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
  have sh := F.mvPDvdEval Z (Matrix.of ![r, Pi.single b 1]) _ 0 1 i x (by decide) hZImpl (matrixSingle_4 hab r hr) hlev
  have row : (Matrix.of ![r, Pi.single b 1]).updateRow 0
      ((Matrix.of ![r, Pi.single b 1]) 0 + ((p : WittVectorSubfieldCarrier p) ^ i * x) • (Matrix.of ![r, Pi.single b 1]) 1) =
      Matrix.of ![r + ((p : WittVectorSubfieldCarrier p) ^ i * x) • Pi.single b 1, Pi.single b 1] := by
    ext α l
    fin_cases α <;> simp
  rw [row] at sh
  rw [← matrixEq_489 F hZImpl _ _ (matrixSingle_4 hab r hr), ← sh, matrixEq_489 F hZImpl _ _ (matrixSingle_4 hab _ hr')]
/-- 用归纳法证明维特向量的等式。 -/ theorem matrixEq_854 (F : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (w : A → WittVectorSubfieldCarrier p) (r : A → ℤ) {k₀ : A} (hk₀ : (w k₀).coeff 0 ≠ 0) {i : ℕ}
    (hi : i ≠ 0) (hwr : ∀ k, (p : WittVectorSubfieldCarrier p) ^ i ∣ w k - r k) (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) = ξ Z (Matrix.of fun _ β => (r β : WittVectorSubfieldCarrier p)) (Pi.single ((), j) 1) := by
  have hc : IsUnit (w k₀) := WittVector.isUnit_of_coeff_zero_ne_zero _ hk₀
  have hrc : ((r k₀ : WittVectorSubfieldCarrier p)).coeff 0 = (w k₀).coeff 0 := (coeffEqRange_2 hi (hwr k₀)).symm
  obtain ⟨v, hvAux⟩ : ∃ v : WittVectorSubfieldCarrier p, w k₀ * v = 1 := ⟨_, hc.mul_val_inv⟩
  obtain ⟨u, starProjectionAux⟩ : ∃ u : WittVectorSubfieldCarrier p, u = (r k₀ : WittVectorSubfieldCarrier p) * v := ⟨_, rfl⟩
  have huc : u * w k₀ = r k₀ := by rw [starProjectionAux, mul_assoc, mul_comm v, hvAux, mul_one]
  have hu : IsUnit u := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero u fun h0 => hk₀ ?_
    have e := congrArg WittVector.constantCoeff huc
    rw [map_mul] at e
    change u.coeff 0 * (w k₀).coeff 0 = ((r k₀ : WittVectorSubfieldCarrier p)).coeff 0 at e
    rw [h0, zero_mul, hrc] at e
    exact e.symm
  have hw : IsFrame (Matrix.of fun _ : Unit => w) := linearIndependent_unique_iff.2 fun h => hk₀ (by simpa using congrFun h k₀)
  have scale : ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) = ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) :=
    F.unit Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) (fun _ => u) hZImpl hw fun _ => hu
  rw [← scale]
  have hd : ∀ k, (p : WittVectorSubfieldCarrier p) ^ i ∣ (r k : WittVectorSubfieldCarrier p) - u * w k := by
    intro k
    have e : (r k : WittVectorSubfieldCarrier p) - u * w k = -(w k - r k) + (w k₀ - r k₀) * v * w k := by
      linear_combination (-(w k)) * starProjectionAux + (-(w k)) * hvAux
    rw [e]
    exact (hwr k).neg_right.add (((hwr k₀).mul_right _).mul_right _)
  choose y hy using hd
  obtain ⟨x, hx⟩ : ∃ x : A → WittVectorSubfieldCarrier p, x = fun k => if k = k₀ then 0 else y k := ⟨_, rfl⟩
  have hx₀ : x k₀ = 0 := by simp [hx]
  have hCoeffDistinct_7 : (u * w k₀).coeff 0 ≠ 0 := by
    rw [huc, hrc]
    exact hk₀
  have step : ∀ T : Finset A, ξ Z (Matrix.of fun _ : Unit =>
      (fun k => u * w k) + ∑ b ∈ T, ((p : WittVectorSubfieldCarrier p) ^ i * x b) • Pi.single b 1) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert b T hbT ih =>
      rw [Finset.sum_insert hbT, add_left_comm, add_comm (((p : WittVectorSubfieldCarrier p) ^ i * x b) • Pi.single b 1)]
      by_cases hb : b = k₀
      · subst hb
        rw [hx₀, mul_zero, zero_smul, add_zero, ih]
      · have zero : (∑ b' ∈ T, ((p : WittVectorSubfieldCarrier p) ^ i * x b') • (Pi.single b' 1 : A → WittVectorSubfieldCarrier p)) k₀ = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun b' _ => ?_
          by_cases e : b' = k₀
          · subst e
            simp [hx₀]
          · simp [Ne.symm e]
        rw [matrixEq_657 F hZImpl (Ne.symm hb) _ (by rw [Pi.add_apply, zero, add_zero]; exact hCoeffDistinct_7) _ j hj, ih]
  rw [← step Finset.univ]
  congr 2
  funext _ k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- 按条件 hk 是否成立分支。
  by_cases hk : k = k₀
  · subst hk
    rw [hx₀, mul_zero, add_zero]
    exact huc
  · rw [show x k = y k by simp [hx, hk], ← hy k]
    ring
end Rule
/-- 化简后得到模整数环的等式。 -/ theorem polynomialEqEqZMod_6 {A : Type} [Fintype A] {j N : ℕ} (h : j ≤ N) (L : A → ℤ) (Z : A → ZMod (p ^ N)) :
    ResGeo.lowDigits p j (∑ β, (L β : ZMod (p ^ N)) * Z β) = ∑ β, (L β : ZMod (p ^ j)) * ResGeo.lowDigits p j (Z β) := by
  simp only [ResGeo.polyEqMod h, map_sum, map_mul, map_intCast]
section Dense
variable [NeZero p] {W : ResGG p} {D : DigMod W} (S : PrSys D) (U : Set ℝ) [W.IsDense]
/-- 借助整数运算证明和的等式。 -/ theorem gamEq_28 (hγ : WinWt p (gam U)) {m o : ℕ} (ho : o < m + 1) {L : MSS → ZMod (p ^ (m + 1))}
    (hL : LocU fun ω (_ : Unit) => L ω) : S.gramEqDet (gam U) (o + 1) (fun _ : Unit => fun ω => ResGeo.lowDigits p (o + 1) (L ω)) (Pi.single ((), Fin.last o) 1) =
      S.gramEqDet (gam U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : LocU fun ω (_ : Unit) => ResGeo.lowDigits p (o + 1) (L ω) := polyIdGt hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.finsupp3 hγ hL', S.finsupp3 hγ hL, Fin.val_last]
  rw [← S.addFilterEq (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl
end Dense
end LamSubmodCond_9
open LamSubmodCond_9 in
/-- 用反证法证明条件 LamSubmodCond_9。 -/ theorem lamCoeff : LamSubmodCond_9 := by
  intro p _ _ W _ D S U lam m _ _ ok o ho ξ finIdx hξ hAevalIffEval A _ _ Z w hZImpl hw hr
  choose r hr using hr
  obtain ⟨k₀, hk₀⟩ : ∃ k, (w () k).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact (linearIndependent_unique_iff.1 hw) (funext fun k => h k)
  have hrk : ((r k₀ : WittVectorSubfieldCarrier p)).coeff 0 ≠ 0 := by
    rwa [← coeffEqRange_2 (Nat.succ_ne_zero o) (hr k₀)]
  have hZ' : LocU fun ω α => ResGeo.lowDigits p (o + 1) (Z α ω) := polyIdGt hZImpl (k := fun _ => o + 1) fun _ => by omega
  have low := hAevalIffEval.1.1.congr (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Matrix.of fun _ β => (r β : WittVectorSubfieldCarrier p))
    (Pi.single ((), Fin.last o) 1) hZ' hw fun _ l => hr l
  have h1 := low.trans (matrixEqZMod hAevalIffEval.2 hZ' r (isUnitZMod_4 hrk o) _)
  have h2 := (matrixEq_854 hξ.2 hZImpl (w ()) r hk₀ (Nat.succ_ne_zero o) hr ⟨o, ho⟩ (by simp)).trans
    (matrixEqZMod hξ.2 hZImpl r (isUnitZMod_4 hrk m) _)
  have e : (fun ω => ∑ β, (r β : ZMod (p ^ (o + 1))) * ResGeo.lowDigits p (o + 1) (Z β ω)) =
      fun ω => ResGeo.lowDigits p (o + 1) (∑ β, (r β : ZMod (p ^ (m + 1))) * Z β ω) := funext fun ω => (polynomialEqEqZMod_6 (by omega) r fun β => Z β ω).symm
  rw [e] at h1
  exact h1.trans ((gamEq_28 S U ok.pf ho (zModGt6 hZImpl r (isUnitZMod_4 hrk m))).trans h2.symm)
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M95370
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace ArithAllDegreesFormCond_56
variable {p : ℕ} [Fact p.Prime]
/-- 化简后得到 IsFrame (matrixFinrank y)。 -/ theorem matrixFinrank_2 [NeZero p] (y : WittVectorSubfieldCarrier p) : IsFrame (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixFinrank] at this
end ArithAllDegreesFormCond_56
open ArithAllDegreesFormCond_56 in
/-- 分情况证明条件 ArithAllDegreesFormCond_56。 -/ theorem limLevels_2 : ArithAllDegreesFormCond_56 := by
  intro lim mvPIffEval levels faceAux p _ _ W _ D S U lam m hU hI ok o ho ξ finIdx ι Za c t hξ hAevalIffEval hred hunif
  -- 按条件 hc 是否成立分支。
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
  set V := submodZMod_20 Za X 0 with hV
  set V' : Bool → MSS → ZMod (p ^ (o + 1)) := fun b ω => ResGeo.lowDigits p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with heAux
  set finsuppStrictBd : Matrix Unit Bool (WittVectorSubfieldCarrier p) := matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c) with hw0
  have hHunifEq : LocU fun ω b => V' b ω := polyIdGt hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, hNu, hNdImpl⟩, N', hN', hMulEqDivMulLeSelf, lamHunif_5⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ finIdx ι Za hξ hAevalIffEval hred hunif
  obtain ⟨C, hC⟩ := faceAux p W D S U lam m hU hI ok o ho ι c u Za N N' hcoAux hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  have hint : finIdx V' finsuppStrictBd e' = ξ V finsuppStrictBd e :=
    mvPIffEval p W D S U lam m hU hI ok o ho ξ finIdx hξ hAevalIffEval V finsuppStrictBd hunif (matrixFinrank_2 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, matrixFinrank]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, matrixFinrank]⟩
  have hy : finIdx V' finsuppStrictBd e' = S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have hL1Aux : L false = 1 := rfl
    have mulLeAdd : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : WittVectorSubfieldCarrier p)) = finsuppStrictBd := by
      ext _ b
      cases b <;> simp [hL, hw0, matrixFinrank]
    have hY := RuleZeroHomTheory.zModGt_12 hHunifEq L hL1Aux
    rw [← mulLeAdd, RuleZeroHomTheory.matrixEqZMod hAevalIffEval.2 hHunifEq L hL1Aux, heAux, S.finsupp3 ok.pf hY, Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, submodZMod_20, ite_true, Bool.false_eq_true, ite_false, zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [ResGeo.polyId2L hle, ResGeo.polyIdL hle, ResGeo.polyEqMod hle (_ ^ c), map_pow, map_natCast]
    ring
  have htu : ((u : (PFC p)ˣ) : PFC p) = t := rfl
  have hx : AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D u)) • S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D u)) • ξ V finsuppStrictBd e) (ξ V (matrixAux_90 true u finsuppStrictBd) e) :=
      hN.2 finsuppStrictBd e u (matrixFinrank_2 _)
    have hscAux : matrixAux_90 true u finsuppStrictBd = matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [matrixAux_90, hw0, matrixFinrank, htu, mul_comm]
    rw [hscAux, ← hint, hy] at h
    exact h
  have hx' : AtTopCond_2 p (fun D => sgSub (N'.tor p D (adjoinRoot D u⁻¹)) • S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (finIdx V' (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : AtTopCond_2 p (fun D => sgSub (N'.tor p D (adjoinRoot D u⁻¹)) • finIdx V' finsuppStrictBd e')
        (finIdx V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e') := hN'.2 finsuppStrictBd e' u⁻¹ (matrixFinrank_2 _)
    have hfr : IsFrame (matrixAux_90 false u⁻¹ finsuppStrictBd) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [matrixAux_90, hw0, matrixFinrank, htu, ht] at this
    have hunit : finIdx V' (Matrix.of fun α l => WittVector.teichmuller p t * matrixAux_90 false u⁻¹ finsuppStrictBd α l) e' =
        finIdx V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e' := hAevalIffEval.2.unit V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e' (fun _ => WittVector.teichmuller p t) hHunifEq hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have mulLeAdd : (Matrix.of fun α l => WittVector.teichmuller p t * matrixAux_90 false u⁻¹ finsuppStrictBd α l) =
        matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [matrixAux_90, hw0, matrixFinrank, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [matrixAux_90, hw0, matrixFinrank, mul_comm]
    rw [← hunit, mulLeAdd, hy] at h
    exact h
  exact RuleZeroHomTheory.yEq_6 lim hx' hx ⟨C, hC⟩
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M89923
open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
namespace ToLpAddSubAddEqSubSubTheory
variable {K : Type} [Field K] {M : FMS.{0} K}
/-- 逐点验证关于乘方的断言。 -/ theorem torAux_5 {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : MatMod M}
    (hC : L2F.TopConst (fun b : Bool => if b then N₂.up else N₁.up) (fun b => if b then N₂.degEv else N₁.degEv))
    {y : M.F} (hk : L2F.stepCan (APF.RMA.box N₁.up N₂.up) (APF.RMA.box N₁.degEv N₂.degEv) y) {c : ℝ} (hF : N₁.TorH p D c y) (t : Kˣ) :
    SuccH (sgSub (N₁.tor p D t⁻¹) • y) (sgSub (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.cellIff
  have H₁ : SubCell C fun q => q false := ⟨measurable_pi_apply _, MsCompl.memLp3 C (measurable_pi_apply _) fun a => (coord false a).1⟩
  have H₂ : SubCell C fun q => q true := ⟨measurable_pi_apply _, MsCompl.memLp3 C (measurable_pi_apply _) fun a => (coord true a).1⟩
  have e₁ : subMemMem H₁ = N₁ := nId8 H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : subMemMem H₂ = N₂ := nId8 H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ := H₁.mem.toLp_add H₂.mem
  have up : (subMemMem (H₁.add H₂)).up = (APF.RMA.box N₁.up N₂.up) := by
    rw [← e₁, ← e₂]
    show C.subMemL _ = (APF.RMA.box (C.subMemL _) (C.subMemL _))
    rw [← C.subMemE]
    exact congrArg C.subMemL eL
  have degEv : (subMemMem (H₁.add H₂)).degEv = (APF.RMA.box N₁.degEv N₂.degEv) := by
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
  have fix : sgSub ((subMemMem (H₁.add H₂)).tor p D t) • y = y := sgEqX fun a => by rw [MatMod.torEqPow]; exact MatMod.stabA (comapBdL a) _
  have opTgt := torA H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at opTgt
  have := opTgt.symm.smul (sgSub (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm
end ToLpAddSubAddEqSubSubTheory
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M59664
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
/-- 改写后证明条件 LamSubfieldCond_4。 -/ theorem lamHunif_3 (comm : LamGamCond_3) (comapBdL : LamSubmodCond_12) (valBd2 : LamSubmodCond_11) : LamSubfieldCond_4 := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t Za N N' hc hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  obtain ⟨c', hc'⟩ := valBd2 p W Dg S U lam m hU hI ok o ho ι c Za N' hc hred hunif hMulEqDivMulLeSelf lamHunif_5
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  have hk := comapBdL p W Dg S U lam m hU hI ok o ho ι c Za N N' hc hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : adjoinRoot D t⁻¹ = (adjoinRoot D t)⁻¹ := by simp [adjoinRoot]
  rw [e]
  exact ToLpAddSubAddEqSubSubTheory.torAux_5 (Fact.out : p.Prime).ne_zero hC hk hD (adjoinRoot D t)
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M46904
namespace Arithmetic.AllDegreesForm
open ModuleRealization ModuleRealization.IsAlgZero
/-- 由 limLam 推出 LamSubfieldCond。 -/ theorem fixLineLamHa : LamSubfieldCond :=
  limLam fixLine equivEq_8 submodSubfieldSubgroupZMod disjointElimBind_2 lamAevalEq lamHa (supportToList succWittVector)
    lamAct limLam_2 lamSubmodSubfield lamInlInr topAux_14 lamComapBound
end Arithmetic.AllDegreesForm
end

section -- P.M48106
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace PrimesToRealCond
/-- 证明 A.B.toGsGeo.StepGen (E.sections e)。 -/ theorem finAux_5 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 求出 matZ F (PadicPure.ev 0 e) 的等价表达式。 -/ theorem matrixEq_525 (F : Type) [Field F] (e : ℕ) : matZ F (PadicPure.ev 0 e) = monomialRow ((0 : F), 1) e := by
  ext k i
  simp [monomialRow]
/-- 求出 matZ F (PadicPure.renameLeAdd e) 的等价表达式。 -/ theorem mat388 (F : Type) [Field F] (e : ℕ) : matZ F (PadicPure.renameLeAdd e) = linMat (1 : F) 0 e := by
  ext i j
  simp [linMat]
/-- 改写后证明下确界的等式。 -/ theorem subEq_115 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (h₀ : E.saMvP (0, 1)) (e : ℕ) :
    E.sections (e + 1) ⊓ (⊥ : A.M.Sub Unit).comap (matZ A.F (PadicPure.ev 0 (e + 1))) = (E.sections e).map (matZ A.F (PadicPure.renameLeAdd e)) := by
  have off : E.saMvP (0, -1) := ⟨by simp, fun v => by simpa [Data.degNeEval] using h₀.2 v⟩
  rw [matrixEq_525, mat388, smsSub2 (by simp), neg_zero, ← E.comapSmId5 off e, SMS.Sub.comapEqSub, inf_comm]
/-- 借助整数运算证明左端表达式等于 (E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)。 -/ theorem addEqStepAux_2 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (h₀ : E.saMvP (0, 1)) (e : ℕ) :
    (E.sections (e + 1)).map (matZ A.F (PadicPure.ev 0 (e + 1))) = (E.rHBd (0, 1)).step ((E.sumR : ℝ) - e) := by
  have hidx : E.sectionAt ((E.sumR : ℝ) - e) = e + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.sumR : ℝ) - e⌉ = (E.sumR : ℤ) - e := by
      rw [show (E.sumR : ℝ) - e = (((E.sumR : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapNe h₀, hidx, matrixEq_525]
end PrimesToRealCond
open PrimesToRealCond in
/-- 在给定条件下推出 PrimesToRealCond。 -/ theorem partToReal : ∀ (_ : SubDegCond_4) (_ : SubDegCond_5), PrimesToRealCond := by
  intro hconstAux_2 hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
      A.B.rankLeMinpoly (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (PadicPure.ev 0 (e + 1)) _ (finAux_5 A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := hconstAux_2 A _ (finAux_5 A E (e + 1))
  have h₂ := hMul A _ (finAux_5 A E e)
  rw [subEq_115 A E h₀, addEqStepAux_2 A E h₀] at h₁
  have h₄ : lamBinEnt (e + 1 + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  have h₅ : lamBinEnt (2 * e + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  unfold SmMask.idlEqP
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M45313
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.BinFm RMA APF.SMS.Sub Arithmetic.AllDegreesForm
/-- 利用外延性证明条件 SupportMonomStepCond_2。 -/ theorem matrixDet_13 : SupportMonomStepCond_2 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : oneMat g = (s, 1) := by simp [hg, oneMat]
  have idx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    rw [Data.sectionAt, show ((E.sumR : ℝ) - j : ℝ) = ((E.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have suppIdeal := sm28.stepBd8 E.toData hk det (pt ▸ hs) ((E.sumR : ℝ) - j) (j + 1)
  rw [pt, E.stepVarEq hs, show E.saturatedFil.step ((E.sumR : ℝ) - j) = E.saturatedHull (j + 1) from congrArg E.saturatedHull idx] at suppIdeal
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sections (j + 1)).comap (symMat g (j + 1)) ≤ (E.saturatedHull (j + 1)).suppIdeal g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SMS.Sub.matEqS]; exact monotoneSetoid _ (E.leMonotoneLe le_rfl))
  have unit := (matNeZero2 det (j + 1)).isUnit
  have back : E.sections (j + 1) = ((E.sections (j + 1)).comap (symMat g (j + 1))).map (symMat g (j + 1)) := by
    rw [comapSmE (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comapEqV, Matrix.mul_nonsing_inv _ unit, comapIffVal4]
  refine back.le.trans (monoE _ ((low.trans suppIdeal).trans (subTopUniqueLe fun i => L2F.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M37697
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesLogCond_4
variable {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k)
/-- 证明 A.B.StepGen (E.sections e)。 -/ theorem finAux_5 (e : ℕ) : A.B.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 改写后证明 A.IsFinGenerated (E.rHBd (0, 1))。 -/ theorem imSubset (h₀ : E.saMvP (0, 1)) : A.IsFinGenerated (E.rHBd (0, 1)) := by
  rw [← E.stepVarEq h₀]
  refine ⟨(E.rangeGtIsSaturated.image (·.fiber (0, 1))).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [BinFm.Data.stepE4, E.isSaturatedE _ h₀.1]
  exact SMS.GeneratedBy.map _ (E.submSys2 (fun v => (E.fin v).2) _ _).1
/-- 证明 BinFm.IntStep (E.rHBd (0, 1)) E.sumR。 -/ theorem oneInfty (h₀ : E.saMvP (0, 1)) : BinFm.IntStep (E.rHBd (0, 1)) E.sumR :=
  E.stepVarEq h₀ ▸ E.oneInfty h₀.1
/-- 用反证法证明 1 ≤ E.H。 -/ theorem oneBd4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.exIsFac v = 0 := by
    ext i j
    have : (E.exIsFac v i j).natAbs ≤ maxAbs (E.exIsFac v) := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exIsFac v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v
/-- 给出 2 * R * (4 * lamBinEnt (4 * R)) 的上界。 -/ theorem logBd9 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * lamBinEnt (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hHAux : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) hHAux
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [lamBinEnt]
  push_cast at this ⊢
  linarith
/-- 借助整数运算证明和式的归属条件。 -/ theorem rangeEqIoc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.idlEqP (y.step ((R : ℝ) - e)) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.idlEqP (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl
end PrimesLogCond_4
open PrimesLogCond_4 in
/-- 用多项式估计证明条件 PrimesLogCond_4。 -/ theorem imageSubsetLhs (stepsA : PrimesToRealCond) (midAux_2 : LogDegCond_2) (hclosedAux : IocStepCond) : PrimesLogCond_4 := by
  intro A k E h₀ s
  have hD := hclosedAux A _ E.sumR (imSubset E h₀) (oneInfty E h₀)
  have lhs : ∑ ℓ ∈ s, rangeToReal A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.sumR),
      ∑ ℓ ∈ s, (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ := by
    simp only [rangeToReal, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.valNonneg4 (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hSLeUniv : A.D (E.rHBd (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hSLeUniv, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.sumR), ∑ ℓ ∈ s, (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1))) + A.idlEqP ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) +
            4 * lamBinEnt (4 * E.sumR) := fun e he => by
      have step := stepsA A E h₀ s e
      have powLeAdd : lamBinEnt (2 * e + 2) ≤ lamBinEnt (4 * E.sumR) := monotone4 (by have := Finset.mem_range.1 he; omega)
      linarith
    have addLeMultiplicative : ∑ e ∈ Finset.range (2 * E.sumR), (A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1))) =
        A.dg.deg (E.sections 0) - A.dg.deg (E.sections (2 * E.sumR)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.sumR), A.idlEqP ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) = -A.D (E.rHBd (0, 1)) := by
      rw [rangeEqIoc, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, addLeMultiplicative, steps, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
    push_cast at sum
    have gam := midAux_2 A E (2 * E.sumR) (by omega) hR
    rw [Finset.sum_neg_distrib] at gam
    have top := A.dg.nonpos _ (finAux_5 E 0)
    have hH := oneBd4 E hR
    have powLeAdd := logBd9 hR hH
    have diffExp : 0 ≤ Real.log (2 * E.H * E.sumR) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.sumR := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) := mul_nonneg (by positivity) diffExp
    nlinarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M07744
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace PrimesIsCoprimeCond_3
/-- 证明 A.B.toGsGeo.StepGen (E.sections e)。 -/ theorem finAux_5 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 求出 matZ F (monomialRow p e) 的等价表达式。 -/ theorem matrixEq_797 (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    matZ F (monomialRow p e) = monomialRow ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [monomialRow, matZ]
/-- 求出 matZ F (linMat α β e) 的等价表达式。 -/ theorem matrixEq_831 (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    matZ F (linMat α β e) = linMat (α : F) (β : F) e := by
  ext i j
  simp [linMat, matZ]
/-- 改写后证明下确界的等式。 -/ theorem submodSystemEq_35 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : ℤ × ℤ} (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : E.sections (j + 1) ⊓ SMS.Sub.comap (matZ A.F (monomialRow p (j + 1))) (⊥ : A.M.Sub Unit) = (E.sections j).map (matZ A.F (linMat p.2 (-p.1) j)) := by
  have off : E.saMvP (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have hvAux := hp.2 v
      simp only [Data.degNeEval] at h hvAux
      exact hvAux (by linear_combination -h)
  rw [matrixEq_797, smsSub2 hp.1, matrixEq_831, Int.cast_neg, ← E.comapSmId5 off j, SMS.Sub.comapEqSub, inf_comm]
/-- 借助整数运算证明和的等式。 -/ theorem addEqStepAux (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : ℤ × ℤ} (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.sections (j + 1)).map (matZ A.F (monomialRow p (j + 1))) = (E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j) := by
  have hidx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.sumR : ℝ) - j⌉ = (E.sumR : ℤ) - j := by
      rw [show (E.sumR : ℝ) - j = (((E.sumR : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapNe hp, hidx, matrixEq_797]
/-- 以 A.B.rankLeMinpoly t S 为上界。 -/ theorem logBound_338 (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toGsGeo.StepGen S) (s : Finset Nat.Primes) : ∑ ℓ ∈ s, Real.log ℓ * (A.B.localReal ℓ t S).toReal ≤ A.B.rankLeMinpoly t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
end PrimesIsCoprimeCond_3
open PrimesIsCoprimeCond_3 in
/-- 在给定条件下推出 PrimesIsCoprimeCond_3。 -/ theorem divFin : ∀ (_ : SubIsCoprimeCond) (_ : PrimesPadicValIntCond), PrimesIsCoprimeCond_3 := by
  intro hDiv htraceAux A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.sections j) hc (finAux_5 A E j)
  have tau := logBound_338 A (monomialRow p (j + 1)) (finAux_5 A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (htraceAux A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [addEqStepAux A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).mom1) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ) *
      FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).mom1) * padicValInt ℓ (toAffinePoint_18 E v p) *
        FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold addLeCard SmMask.idlEqP
  rw [submodSystemEq_35 A E hp, addEqStepAux A E hp]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M57345
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace SubDegCond_5
universe u
/-- 给出 mvPolyAux_275 的逐点定义。 -/ def mvPolyAux_275 (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp
/-- 分情况证明左端表达式等于 matZ F (PadicPure.renameLeAdd e)。 -/ theorem matrixEq_547 (F : Type) [Field F] (e : ℕ) :
    reindexMat F (mvPolyAux_275 e) * matZ F (inclRightMat (Fin 1) (Fin e)) = matZ F (PadicPure.renameLeAdd e) := by
  ext k j
  simp [Matrix.mul_apply, reindexMat, inclRightMat, BinFm.linMat, mvPolyAux_275]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]
/-- 利用外延性证明积的等式。 -/ theorem matrixEqOne_69 (F : Type) [Field F] (e : ℕ) :
    (matZ F (inclRightMat (Fin 1) (Fin e))).transpose * matZ F (inclRightMat (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclRightMat, Matrix.one_apply, eq_comm]
/-- 逐步推得 (A.map t).comap t = A。 -/ theorem comapSubmodEqA_4 {R : Type} [CommRing R] {M : SMS.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) : (A.map t).comap t = A := by
  rw [SMS.Sub.algEqI]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).comap t = (((⊥ : M.Sub κ).comap t).map t).map s := by
        rw [SMS.Sub.hIdL, h, SMS.Sub.matEqS]
    _ ≤ (⊥ : M.Sub κ).map s := SMS.Sub.monoE s ((SMS.Sub.galConnectionSub2 t).l_u_le ⊥)
    _ = ⊥ := SMS.Sub.subEqBot2 s
/-- 以 2 * lamBinEnt (2 * e + 1) 为上界。 -/ theorem cardLeAdd_14 (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤ 2 * lamBinEnt (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, lamBinEnt]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith
end SubDegCond_5
open SubDegCond_5 in
/-- 用线性估计证明条件 SubDegCond_5。 -/ theorem matrixSubmodSystem : SubDegCond_5 := by
  intro A e S hS
  have hY : A.B.toGsGeo.StepGen (S.map (matZ A.F (inclRightMat (Fin 1) (Fin e)))) := SMS.GeneratedBy.map _ hS
  have hX : S.map (matZ A.F (PadicPure.renameLeAdd e)) = (S.map (matZ A.F (inclRightMat (Fin 1) (Fin e)))).map (reindexMat A.F (mvPolyAux_275 e)) := by
    rw [SMS.Sub.hIdL, matrixEq_547]
  have cut := A.dg.cut _ hY
  rw [comapSubmodEqA_4 (matrixEqOne_69 A.F e)] at cut
  have left := A.dg.nonpos _ (SMS.GeneratedBy.map (matZ A.F (projLeftMat (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.rankLeMinpoly (projLeftMat (Fin 1) (Fin e)) (S.map (matZ A.F (inclRightMat (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have card := cardLeAdd_14 e
  rw [hX, A.dg.reindex _ _ hY]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M58151
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict Arithmetic.AllDegreesForm MvPolynomial
/-- 逐步推得条件 PrimeDepCond_27。 -/ theorem goal_of (h1 : PrimeDepCond_25) (h2 : PrimeDepCond_19) (h3 : PrimeDepCond_18) : PrimeDepCond_27 := by
  intro p _ ι _ _ dep c hc
  choose π₀ hmapAux htrAux using fun (N : ℝ) (hN : N ≤ p) =>
    h1 p dep (APF.ResGeo.PFC p) c hc N hN
  have hgeAux : ∀ N hN τ γ, (smDep9 p dep (APF.ResGeo.PFC p) τ γ).map (π₀ N hN) =
      natEqPoly p dep (APF.ResGeo.PFC p) N (smDep6 p dep (APF.ResGeo.PFC p) τ γ) := fun N hN τ γ => by
    simpa only [smDep9, smDep6, dep30, dep19, not_le] using hmapAux N hN fun w => γ ≤ dep15 p dep τ w
  have hle : ∀ N hN τ γ, (smDep10 p dep (APF.ResGeo.PFC p) τ γ).map (π₀ N hN) =
      natEqPoly p dep (APF.ResGeo.PFC p) N (smDep7 p dep (APF.ResGeo.PFC p) τ γ) := fun N hN τ γ => by
    simpa only [smDep10, smDep7, dep30, dep19, not_le] using hmapAux N hN fun w => dep15 p dep τ w ≤ γ
  have hlt : ∀ N hN, (smDep13 p dep (APF.ResGeo.PFC p) 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← depEqTop]
    simpa only [smDep13, smDep3, dep30, dep19, not_lt] using hmapAux N hN fun w => dep15 p dep 1 w < N
  have hENNRealEqBy : ∀ (y : Pt p ι (APF.ResGeo.PFC p)) N hN (T : Finset ι) (θ : ℝ), ((smDep10 p dep (APF.ResGeo.PFC p) (valLtOne2 T) θ).map
          (LinearMap.mulLeft (APF.ResGeo.PFC p) (depAux_26 dep c (APF.ResGeo.PFC p) y))).map (π₀ N hN) =
        natEqPoly p dep (APF.ResGeo.PFC p) N (smDep4 dep (APF.ResGeo.PFC p) y (valLtOne2 T) θ) := fun y N hN T θ => htrAux N hN y _ _ (hle N hN _ θ)
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, ⟨fun N hN => ?_, fun N hN => ?_, fun z => ?_,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩, fun y => ⟨h3 p dep c _ y hc.zero, fun N hN T θ => ?_⟩⟩
  · simp only [dite_eq_left hN]
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · simp only [dite_eq_left hN]
    exact linEqDep _ (hlt N hN) ((hgeAux N hN 1 N).trans depEqBot)
  · rw [← h2 p dep c _ z]
    exact h3 p dep c _ _ hc.zero
  · simp only [dite_eq_left hN]
    rw [← h2 p dep c _ z]
    exact hENNRealEqBy _ N hN T θ
  · simp only [dite_eq_left hN]
    exact hgeAux N hN τ γ
  · simp only [dite_eq_left hN]
    exact hENNRealEqBy y N hN T θ
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

section -- P.M28757
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open Arithmetic.AllDegreesForm
/-- 由 depSubfield_9 推出 PrimeDepCond_14。 -/ theorem depSubfieldGoalOf : PrimeDepCond_14 :=
  depSubfield_9 (goal_of (depOut_3 (depSubsingletonOrNontrivial depDepEq_4)) depUnfold_2 depMapProd)
    (depHcoeff (depHcoeff_2 depDepEq_4) depElimInr_3 depRange (depMapProd_2 depDepEq_4) (elimValueValue depDepEq_4))
end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end

section -- P.M85192
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open Arithmetic.AllDegreesForm.ColumnAxioms
/-- 由 hyLeMaxLeft 推出 PrimesIntegralEqCond_2。 -/ theorem goodKeyHSClosed : PrimesIntegralEqCond_2 :=
  hyLeMaxLeft (hyLeRfl valuationCondVal (goodKey valuationCondVal) hyLeRfl_2) SummableNeTopOfTsumNeTopTheory.hSClosed
/-- 由 logLogNatCastNonneg 推出 PrimesIntegralEqCond_4。 -/ theorem boxAux_18 (box : LogLog) : PrimesIntegralEqCond_4 := logLogNatCastNonneg box goodKeyHSClosed
/-- 由 submodHN_2 推出 PrimesSupportMonomCond_2。 -/ theorem submodHN : PrimesSupportMonomCond_2 := submodHN_2 goodKeyHSClosed
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
end

section -- P.M27759
namespace Arithmetic.AllDegreesForm
/-- 由 wideReduced 推出 NumFieldBasisCond_7。 -/ theorem wideReducedHIDiscr : NumFieldBasisCond_7 :=
  wideReduced hIDiscr
    (upperLower succNormBound isLtLeDef logGramSchmidt clogLePowClog)
/-- 由 frobBasis 推出 NumFieldCond_23。 -/ theorem basisFinrankCharPrime : NumFieldCond_23 :=
  frobBasis wideReducedHIDiscr closedClosed cardCardNeZero basisCond basisFinrank_3 normNormNeZeroIff arithmeticAllDegreesForm_13
    submodSystem_10 charPrime normNatAbs hprimePrime polynomialEqAct primeMatrix powerAct primesMatrix_5 degFinrank_2
end Arithmetic.AllDegreesForm
end

section -- P.M77967
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
open ArithAllDegreesFormCond_56 in
/-- 分情况证明条件 ArithAllDegreesFormCond_58。 -/ theorem limLevels : ArithAllDegreesFormCond_58 := by
  intro lim mvPIffEval levels faceAux p _ _ W _ D S U lam m hU hI ok o ho ξ finIdx ι Za c t hξ hAevalIffEval hred hoff hunif
  -- 按条件 hc 是否成立分支。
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
  set V := submodZMod_20 Za X 0 with hV
  set V' : Bool → MSS → ZMod (p ^ (o + 1)) := fun b ω => ResGeo.lowDigits p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with heAux
  set finsuppStrictBd : Matrix Unit Bool (WittVectorSubfieldCarrier p) := matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c) with hw0
  have hHunifEq : LocU fun ω b => V' b ω := polyIdGt hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, hNu, hNdImpl⟩, N', hN', hMulEqDivMulLeSelf, lamHunif_5⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ finIdx ι Za hξ hAevalIffEval hred hoff hunif
  obtain ⟨C, hC⟩ := faceAux p W D S U lam m hU hI ok o ho ι c u Za N N' hcoAux hred hunif hNu hNdImpl hMulEqDivMulLeSelf lamHunif_5
  have hint : finIdx V' finsuppStrictBd e' = ξ V finsuppStrictBd e :=
    mvPIffEval p W D S U lam m hU hI ok o ho ξ finIdx hξ hAevalIffEval V finsuppStrictBd hunif (matrixFinrank_2 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, matrixFinrank]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, matrixFinrank]⟩
  have hy : finIdx V' finsuppStrictBd e' = S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have hL1Aux : L false = 1 := rfl
    have mulLeAdd : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : WittVectorSubfieldCarrier p)) = finsuppStrictBd := by
      ext _ b
      cases b <;> simp [hL, hw0, matrixFinrank]
    have hY := RuleZeroHomTheory.zModGt_12 hHunifEq L hL1Aux
    rw [← mulLeAdd, RuleZeroHomTheory.matrixEqZMod hAevalIffEval.2 hHunifEq L hL1Aux, heAux, S.finsupp3 ok.pf hY, Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, submodZMod_20, ite_true, Bool.false_eq_true, ite_false, zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [ResGeo.polyId2L hle, ResGeo.polyIdL hle, ResGeo.polyEqMod hle (_ ^ c), map_pow, map_natCast]
    ring
  have htu : ((u : (PFC p)ˣ) : PFC p) = t := rfl
  have hx : AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D u)) • S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D u)) • ξ V finsuppStrictBd e) (ξ V (matrixAux_90 true u finsuppStrictBd) e) :=
      hN.2 finsuppStrictBd e u (matrixFinrank_2 _)
    have hscAux : matrixAux_90 true u finsuppStrictBd = matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [matrixAux_90, hw0, matrixFinrank, htu, mul_comm]
    rw [hscAux, ← hint, hy] at h
    exact h
  have hx' : AtTopCond_2 p (fun D => sgSub (N'.tor p D (adjoinRoot D u⁻¹)) • S.G (gam U) (o + 1) (o + 1)
      (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (finIdx V' (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : AtTopCond_2 p (fun D => sgSub (N'.tor p D (adjoinRoot D u⁻¹)) • finIdx V' finsuppStrictBd e')
        (finIdx V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e') := hN'.2 finsuppStrictBd e' u⁻¹ (matrixFinrank_2 _)
    have hfr : IsFrame (matrixAux_90 false u⁻¹ finsuppStrictBd) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [matrixAux_90, hw0, matrixFinrank, htu, ht] at this
    have hunit : finIdx V' (Matrix.of fun α l => WittVector.teichmuller p t * matrixAux_90 false u⁻¹ finsuppStrictBd α l) e' =
        finIdx V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e' := hAevalIffEval.2.unit V' (matrixAux_90 false u⁻¹ finsuppStrictBd) e' (fun _ => WittVector.teichmuller p t) hHunifEq hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have mulLeAdd : (Matrix.of fun α l => WittVector.teichmuller p t * matrixAux_90 false u⁻¹ finsuppStrictBd α l) =
        matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [matrixAux_90, hw0, matrixFinrank, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [matrixAux_90, hw0, matrixFinrank, mul_comm]
    rw [← hunit, mulLeAdd, hy] at h
    exact h
  exact RuleZeroHomTheory.yEq_6 lim hx' hx ⟨C, hC⟩
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M33157
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm
/-- 由 lim 推出 LamCond_8。 -/ theorem limStandard (mvPIffEval : LamSubmodCond_9) (levels : ArithAllDegreesFormCond_53) (comm : LamGamCond_3)
    (comapBdL : LamSubmodCond_12) (valBd2 : LamSubmodCond_11) (cardMembership : ArithAllDegreesFormCond_58) (standard : LamCond_12)
    (move : PrimeNeZeroCond_7) (lamSubmodSubfield : PrimeNeZeroCond_4) : LamCond_8 :=
  fun lim => standard (cardMembership lim mvPIffEval (levels move lamSubmodSubfield) (lamHunif_3 comm comapBdL valBd2))
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M12978
namespace Arithmetic.AllDegreesForm.CMProps
/-- 证明 PrimeDepCond_14 等条件。 -/ theorem depMax_2 :
    PrimeDepCond_14 ∧ PrimeSubfieldCond_20 ∧ PrimeNeZeroCond_58 ∧ PrimeNeZeroCond_57 ∧ ComparisonConstantDiagonalCond ∧ ComparisonConstantDiagonalCond_2 ∧
      ArithCond_53 :=
  ⟨DepWittVectorTheory_2.depSubfieldGoalOf, MatAlg.mulPosIffOfPosLeftPos, depHZDepTransport, DepFactTheory_2.arithmeticAllDegreesForm_49, arithmeticAllDegreesForm_61,
    depMax_3, DepFrobeniusTheory.hzeroDepDepHcont⟩
end Arithmetic.AllDegreesForm.CMProps
end

section -- P.M92249
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm
/-- 由 limStandard 推出 LamCond_8。 -/ theorem lamCond_4 : LamCond_8 :=
  limStandard lamCoeff lamHunif lamHu lamHunif_2 lamElimBind limLevels
    lamCond_3 comapBoundTor lamSubmodSubfield
end Arithmetic.AllDegreesForm.ModuleRealization
end

section -- P.M63515
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace DataResCond_2
/-- 求出 homCoords (onePointSubfield_2 (π.2 s)) 的等价表达式。 -/
theorem pairEq_8 {A : SmMask} (π : A.PrA) (s : A.psIdl) : homCoords (onePointSubfield_2 (π.2 s)) = (Pair.rkBd π s, 1) := by
  simp [onePointSubfield_2, homCoords, Pair.rkBd, WittVector.constantCoeff_apply]
end DataResCond_2
open DataResCond_2 in
/-- 改写后证明条件 DataResCond_2。 -/ theorem injInjective_2 : DataResCond_2 := by
  intro A k R H N z C π E' s hred hinj hoff
  have inj : Function.Injective (fun v => oneCl (N v : ZMod π.1)) := Ultralimits.PrimesMass.injGtMod.comp hinj
  unfold evalE7
  rw [ResGeo.singleLeZeroLeEq π.1 _ _ _ E' (fun v => oneCl (N v : ZMod π.1)) (fun v => by simp) (fun v => ?_)
    (fun v => ?_), pairEq_8, E'.stepVarEq hoff]
  · simp [BinFm.Data.degNeEval, hred.1 v, C.exIsFac v, matZ, oneCl, homCoords]
  · rw [inj.extend_apply, hred.2.1 v, C.lab v]
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M79797
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open Arithmetic.AllDegreesForm
namespace LogDegCond_2
/-- 用多项式估计证明 Real.log (2 * (H : ℝ) * R) 非负。 -/ theorem logNonneg_19 (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith
end LogDegCond_2
/-- 用多项式估计证明条件 LogDegCond_2。 -/ theorem gamSumEmpty (gam : SubBigOperatorsTheory.PrimesLogCond_2) : LogDegCond_2 := by
  intro A k E e he hR
  have h := gam A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := LogDegCond_2.logNonneg_19 E.H E.sumR hR
  have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M46522
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end
