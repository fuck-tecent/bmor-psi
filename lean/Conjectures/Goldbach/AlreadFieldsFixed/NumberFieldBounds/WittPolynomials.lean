import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.ModularDegreeReduction
import Conjectures.Goldbach.AlreadRationalRadical.EliminationParameterBounds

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

/-! 按权计数维特坐标的单项式，构造具有指定消失条件的辅助多项式。 在带滤过的环上按维特分量的权组织多项式。 把维特向量的各分量作为多项式变量，记录截断深度与权。 -/

/- P.M26866 -/
section
namespace APF
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem mulEqFactorial_2 [Fintype κ] {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    ∃ (s : Matrix ι κ ℤ) (q : ℤ), q ≠ 0 ∧ s * t = q • (1 : Matrix ι ι ℤ) := by
  refine ⟨(tᵀ * t).adjugate * tᵀ, (tᵀ * t).det, fun h => ?_, by rw [Matrix.mul_assoc, adjugate_mul]⟩
  obtain ⟨v, hvAux, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  refine hvAux (ht ?_)
  rw [mulVec_zero, ← dotProduct_self_eq_zero, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h0,
    zero_dotProduct]

/-- 用归纳法证明 P p。 -/
theorem hdiagDiagonal (P : Matrix ι ι ℤ → Prop) (one : P 1)
    (diag : ∀ i q, q ≠ 0 → P (diagonal (Function.update 1 i q)))
    (trans : ∀ i j c, i ≠ j → P (transvection i j c))
    (mul : ∀ a b, a.det ≠ 0 → b.det ≠ 0 → P a → P b → P (a * b))
    (cancel : ∀ (c : ℤ) a, c ≠ 0 → a.det ≠ 0 → P (c • 1) → P (c • a) → P a)
    {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : P p := by
  have hdiag : ∀ d : ι → ℤ, (∀ i, d i ≠ 0) → P (diagonal d) := fun d hd => by
    have : ∀ s : Finset ι, P (diagonal fun i => if i ∈ s then d i else 1) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using one
      | insert i s hi ih =>
        have := mul _ _ ?_ ?_ (diag i (d i) (hd i)) ih
        · rw [diagonal_mul_diagonal] at this
          convert this using 3 with k
          by_cases hk : k = i <;> simp [hk, hi]
        · simp [Finset.prod_update_of_mem, hd]
        · rw [det_diagonal]
          exact Finset.prod_ne_zero_iff.2 fun k _ => by split_ifs <;> simp [hd]
    simpa using this Finset.univ
  have hdetAux : ∀ (a : Matrix ι ι ℤ) (c : ℤ) (m : Matrix ι ι ℚ), c ≠ 0 → m.det ≠ 0 →
      a.map (Int.castRingHom ℚ) = (c : ℚ) • m → a.det ≠ 0 := fun a c m hc hm e h => by
    have := (Int.castRingHom ℚ).map_det a
    rw [h, map_zero, RingHom.mapMatrix_apply, e, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hc)) hm this.symm
  have main := diagonal_transvection_induction_of_det_ne_zero
    (fun m : Matrix ι ι ℚ => ∃ (c : ℤ) (a : Matrix ι ι ℤ), c ≠ 0 ∧ a.map (Int.castRingHom ℚ) = (c : ℚ) • m ∧ P a)
    (p.map (Int.castRingHom ℚ)) (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact Int.cast_ne_zero.2 hp) ?_ ?_ ?_
  · obtain ⟨c, a, hc, e, ha⟩ := main
    have : a = c • p := by
      ext i j
      have := congrFun (congrFun e i) j
      simp only [map_apply, Matrix.smul_apply, eq_intCast, smul_eq_mul] at this ⊢
      exact_mod_cast this
    exact cancel c p hc hp (by simpa [smul_one_eq_diagonal] using hdiag (fun _ => c) fun _ => hc) (this ▸ ha)
  · intro D hD
    obtain ⟨⟨c, hc⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) D
    choose d hd using hint
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    refine ⟨c, diagonal d, hc0, ?_, hdiag d fun i h => ?_⟩
    · rw [diagonal_map (map_zero _), ← diagonal_smul]
      congr 1
      funext i
      simpa using hd i
    · have := hd i
      rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
      simp [h, hc0, hD i] at this
  · rintro ⟨i, j, hij, x⟩
    have hb : (x.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 x.den_nz
    have h₁ : ∀ k, Function.update (fun _ => (x.den : ℤ)) i 1 k ≠ 0 := fun k => by
      by_cases hk : k = i <;> simp [hk]
    have h₂ : (diagonal (Function.update (1 : ι → ℤ) i x.den)).det ≠ 0 := by
      simp [Finset.prod_update_of_mem]
    have h₃ : (transvection i j x.num).det ≠ 0 := by simp [det_transvection_of_ne i j hij]
    refine ⟨x.den, _, hb, ?_, mul _ _ (by simpa [Finset.prod_ne_zero_iff] using h₁)
      (by rw [det_mul]; exact mul_ne_zero h₃ h₂)
      (hdiag _ h₁) (mul _ _ h₃ h₂ (trans i j x.num hij) (diag i x.den hb))⟩
    ext k l
    simp only [TransvectionStruct.toMatrix, transvection, map_apply, diagonal_mul, mul_diagonal, Matrix.add_apply,
      Matrix.one_apply, single_apply, Matrix.smul_apply, Function.update_apply, eq_intCast, smul_eq_mul, Pi.one_apply]
    by_cases hk : k = i <;> by_cases hl : l = i <;> by_cases hl' : l = j <;>
      simp [hk, hl, hl', hij, hij.symm, @eq_comm _ i, @eq_comm _ j, mul_comm, Rat.mul_den_eq_num]
  · rintro m m' hm hm' ⟨c, a, hc, e, ha⟩ ⟨c', a', hc', e', ha'⟩
    refine ⟨c * c', a * a', mul_ne_zero hc hc', ?_, mul _ _ (hdetAux a c m hc hm e) (hdetAux a' c' m' hc' hm' e') ha ha'⟩
    rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Int.cast_mul]

end APF
end

/- P.M58324 -/
section
open Finset

namespace APF.Ultralimits.PrimesCard2

theorem filterLeMul_3 (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime) (f : ℕ → ℝ) (h0 : ∀ P ∈ S, 0 ≤ f P) {T ε : ℝ}
    (hε : 0 < ε) (h : ∑ P ∈ S, f P * Real.log P ≤ T) : ((S.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  have hlowAux : ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤
      ∑ P ∈ S.filter fun P => ε < f P, f P * Real.log P := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun P hP => ?_
    obtain ⟨err14, hf⟩ := mem_filter.1 hP
    exact mul_le_mul hf.le (logBd26 (hS P err14)) (by norm_num) (h0 P err14)
  have hsub : ∑ P ∈ S.filter fun P => ε < f P, f P * Real.log P ≤ ∑ P ∈ S, f P * Real.log P :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun P hP _ =>
      mul_nonneg (h0 P hP) (Real.log_natCast_nonneg P)
  rw [le_div_iff₀ hε]
  linarith

theorem subLeRexp {α : Type*} [DecidableEq α] (f : α → ℝ) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (S : Finset α)
    (hf : ∀ a ∈ S, f a ≤ L) (hS : T ≤ ∑ a ∈ S, f a) : ∃ B ⊆ S, T - L ≤ ∑ a ∈ B, f a ∧ ∑ a ∈ B, f a ≤ T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp at hS ⊢; exact ⟨by linarith, hT⟩⟩
  | insert a S ha ih =>
    by_cases h : T ≤ ∑ b ∈ S, f b
    · obtain ⟨B, hB, hENNRealGt⟩ := ih (fun b hb => hf b (mem_insert_of_mem hb)) h
      exact ⟨B, hB.trans (subset_insert _ _), hENNRealGt⟩
    · rw [sum_insert ha] at hS
      exact ⟨S, subset_insert _ _, by linarith [hf a (mem_insert_self _ _)], (not_le.1 h).le⟩

theorem pairwiseEqK {α : Type*} [DecidableEq α] (S : Finset α) {m k : ℕ} (h : m * k ≤ S.card) :
    ∃ Q : Fin m → Finset α, (∀ b, Q b ⊆ S) ∧ (Pairwise fun b b' => Disjoint (Q b) (Q b')) ∧ ∀ b, (Q b).card = k := by
  obtain ⟨e⟩ : Nonempty (Fin m × Fin k ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  have hinj : Function.Injective fun p => (e p : α) := Subtype.val_injective.comp e.injective
  refine ⟨fun b => univ.image fun j => (e (b, j) : α), fun b a ha => ?_, fun b b' hNeA => ?_, fun b => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    exact (e (b, j)).2
  · refine disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j', -, hj⟩ := mem_image.1 ha'
    exact hNeA (congrArg Prod.fst (hinj hj)).symm
  · rw [card_image_of_injective _ fun j j' hj => (Prod.ext_iff.1 (hinj hj)).2]
    simp

/-- 逐步推得 Finset ℕ, (∀ b, B b ⊆ S) 等条件。 -/
theorem pairwiseLeLog (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (diffExp : ∀ P ∈ S, Real.log P ≤ L) (m : ℕ) (hcard : m * (2 * T + 1) ≤ S.card) :
    ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      ∀ b, T - L ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ T := by
  have hk : m * ⌈2 * T⌉₊ ≤ S.card := by
    have : ((m * ⌈2 * T⌉₊ : ℕ) : ℝ) ≤ m * (2 * T + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by linarith)).le (Nat.cast_nonneg _)
    exact_mod_cast this.trans hcard
  obtain ⟨Q, hAddLeS, hdisj, hQ⟩ := pairwiseEqK S hk
  have hENNRealGt : ∀ b, T ≤ ∑ P ∈ Q b, Real.log P := fun b => by
    have h1 := card_nsmul_le_sum (Q b) (fun P => Real.log P) (1 / 2) fun P hP => logBd26 (hS P (hAddLeS b hP))
    rw [hQ b, nsmul_eq_mul] at h1
    linarith [Nat.le_ceil (2 * T)]
  choose B hIsCoprimeEqOfMulLeftRight hB using fun b =>
    subLeRexp (fun P : ℕ => Real.log P) hT hL (Q b) (fun P hP => diffExp P (hAddLeS b hP)) (hENNRealGt b)
  refine ⟨B, fun b => (hIsCoprimeEqOfMulLeftRight b).trans (hAddLeS b), fun b b' hNeA => (hdisj hNeA).mono (hIsCoprimeEqOfMulLeftRight b) (hIsCoprimeEqOfMulLeftRight b'), fun b => ?_⟩
  rw [Nat.cast_prod, Real.log_prod fun P hP => by exact_mod_cast (hS P (hAddLeS b (hIsCoprimeEqOfMulLeftRight b hP))).ne_zero]
  exact hB b

end APF.Ultralimits.PrimesCard2
end

/- Q.M32042 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal

def wittVector_8 (p : ℕ) {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v.1 = i then p ^ v.2 else 0
def wyA (p : ℕ) {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v.1 = i ∧ v.2 ≠ 0 then p ^ v.2 else 0
def finsuppStrictBd {n : ℕ} (i : Fin n) (v : V n) : ℕ := if v = (i, 0) then 1 else 0
def wittVector_10 (p : ℕ) {n : ℕ} (v : V n) : ℕ := (v.2 + 1) * p ^ v.2
def wittVector_18 (p : ℕ) {n : ℕ} (v : V n) : ℕ := if v.2 = 0 then 1 else v.2 * p ^ v.2
section Witt
variable (p : ℕ) [Fact p.Prime] {n : ℕ}

def chartA {S : Type*} [CommRing S] (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector p S :=
  WittVector.teichmuller p (y (i, 0)) * wittVec7 p (fun j => y (i0, j)) ^ e i *
    (if i = i0 then 1 else wittVec7 p fun j => y (i, j))

structure elim2 {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {β : Type*}
    (B' : β → Matrix (Fin n) (Fin n) (WittVector p k)) (m μ₁ μ₂ T : ℕ)
    (P : MvPolynomial (V n) k) : Prop where
  ne : P ≠ 0
  supp : P ∈ supported k {v : V n | v.2 ≤ m}
  deg : PolyH (dep15 p) (n * μ₂) P
  up : ∀ b i, PolyH (wittVector_8 p i) μ₂ (ev k (arActA (B' b) (aevalId p k)) P)
  lo : ∀ b e i0 i, SuppFinsupp (finsuppStrictBd i) μ₁
    (ev k (arActA (B' b) (chartA p e i0 (X : V n → MvPolynomial (V n) k))) P)
  pole : ∀ b e i0, PolyH (wyA p i0) (μ₂ + 2 * T * ∑ i, e i)
    (ev k (arActA (B' b) (chartA p e i0 (X : V n → MvPolynomial (V n) k))) P)
end Witt

section Abstract
variable {σ α k : Type*} [CommRing k]

end Abstract

section Count
abbrev ProjH (n m : ℕ) := Fin n × Fin (m + 1) → ℕ

def ProjH.wt {n m : ℕ} (w : V n → ℕ) (a : ProjH n m) : ℕ := ∑ v, a v * w (v.1, v.2.val)

open Classical in
def eNNRealLeMetric {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) (A : ProjH n m → Prop) : ℝ≥0∞ :=
  ∑' a : ProjH n m, if A a then x ^ a.wt w else 0
end Count

end WVD
end
end

/- Q.M15210 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal

namespace MatZeroLocus

theorem prodEq_69 (n : ℕ) (r : Fin n → ℝ≥0∞) :
    ∑' a : Fin n → ℕ, ∏ v, r v ^ a v = ∏ v, (1 - r v)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ => ℕ)).tsum_eq, tsum_prod', Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih (fun j => r j.succ), ENNReal.tsum_mul_right,
      ENNReal.tsum_geometric]

theorem rangeBound_23 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (α : ℕ) :
    ∑ i ∈ Finset.range α, t ^ i ≤ α := by
  have : ∀ i ∈ Finset.range α, t ^ i ≤ 1 := fun i _ => pow_le_one₀ h0 h1
  have h := Finset.sum_le_card_nsmul _ _ _ this
  simpa [nsmul_eq_mul] using h

theorem powBoundAux_581 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (α β : ℕ) :
    (β : ℝ) * t ^ β * (1 - t ^ α) ≤ α * (1 - t ^ β) := by
  rw [← mul_neg_geom_sum, ← mul_neg_geom_sum]
  have ha := rangeBound_23 t h0 h1 α
  have hb := powLeRange3 t h0 h1 β
  have h2 : 0 ≤ 1 - t := by linarith
  have h3 : 0 ≤ (β : ℝ) * t ^ β := by positivity
  have h4 : 0 ≤ (α : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left ha (mul_nonneg h3 h2),
    mul_le_mul_of_nonneg_left hb (mul_nonneg h4 h2)]

theorem powEqReal {x : ℝ≥0∞} (hx : x < 1) (k : ℕ) : x ^ k = ENNReal.ofReal (x.toReal ^ k) := by
  have hxt : x ≠ ⊤ := (hx.trans ENNReal.one_lt_top).ne
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hxt]

end MatZeroLocus
open MatZeroLocus

theorem prodEq_9 {ι : Type*} [Fintype ι] (r : ι → ℝ≥0∞) :
    ∑' a : ι → ℕ, ∏ v, r v ^ a v = ∏ v, (1 - r v)⁻¹ := by
  classical
  set e := Fintype.equivFin ι
  have h := prodEq_69 (Fintype.card ι) (fun j => r (e.symm j))
  rw [← (Equiv.arrowCongr e (Equiv.refl ℕ)).symm.tsum_eq]
  have h2 : ∏ v, (1 - r v)⁻¹ = ∏ j, (1 - r (e.symm j))⁻¹ :=
    Fintype.prod_equiv e _ _ (fun v => by simp)
  rw [h2, ← h]
  congr 1; funext c
  exact Fintype.prod_equiv e _ _ (fun v => by simp [Equiv.arrowCongr])

theorem prodEqIfTrue {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) :
    eNNRealLeMetric (m := m) x w (fun _ => True) = ∏ v : Fin n × Fin (m + 1), (1 - x ^ w (v.1, v.2.val))⁻¹ := by
  rw [← prodEq_9]
  simp only [eNNRealLeMetric, ite_true, ProjH.wt]
  congr 1; funext a
  rw [← Finset.prod_pow_eq_pow_sum]
  congr 1; funext v
  rw [← pow_mul, mul_comm]

theorem powBoundAux_117 {x : ℝ≥0∞} (hx : x < 1) {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    (β : ℝ≥0∞) * x ^ β * (1 - x ^ β)⁻¹ ≤ α * (1 - x ^ α)⁻¹ := by
  have ht0Aux : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have ht1Aux := toRealLtOne hx
  rw [powEqReal2 hx hβ, powEqReal2 hx hα, powEqReal hx, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast (α : ℕ), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb : 0 < 1 - x.toReal ^ β := by have := pow_lt_one₀ ht0Aux ht1Aux hβ.ne'; linarith
  have ha : 0 < 1 - x.toReal ^ α := by have := pow_lt_one₀ ht0Aux ht1Aux hα.ne'; linarith
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hb ha]
  exact powBoundAux_581 _ ht0Aux ht1Aux.le α β

/-- 用归纳法证明乘方的比较关系。 -/
theorem addGeMul {n m p T l : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x ^ T = 2⁻¹)
    (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (i : Fin n) :
    ((m + 2 : ℕ) : ℝ≥0∞) * eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T) ≤
      2 * 2 ^ l * eNNRealLeMetric (n := n) (m := m) x (wittVector_10 p) (fun _ => True) := by
  classical
  have hT0Aux : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hx1 : x < 1 := by
    by_contra h
    push Not at h
    have h1 := one_le_pow₀ (n := T) h
    rw [hx] at h1
    exact absurd h1 (not_le.2 (ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2)))
  have step1A : eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T) ≤
      2 ^ l * eNNRealLeMetric (m := m) x (fun v => wittVector_10 p v + wittVector_8 p i v) (fun _ => True) := by
    simp only [eNNRealLeMetric, ite_true]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    split_ifs with h
    · have hwt : a.wt (fun v => wittVector_10 p v + wittVector_8 p i v) = a.wt (wittVector_10 p) + a.wt (wittVector_8 p i) := by
        simp only [ProjH.wt, mul_add, Finset.sum_add_distrib]
      have honeA : (1 : ℝ≥0∞) ≤ x ^ a.wt (wittVector_8 p i) * 2 ^ l := by
        calc (1 : ℝ≥0∞) = x ^ (l * T) * 2 ^ l := by
              rw [mul_comm l T, pow_mul, hx, ← ENNReal.inv_pow,
                ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero)
                  (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
          _ ≤ x ^ a.wt (wittVector_8 p i) * 2 ^ l :=
              mul_le_mul_left (pow_le_pow_of_le_one zero_le hx1.le h.le) _
      calc x ^ a.wt (wittVector_10 p) = x ^ a.wt (wittVector_10 p) * 1 := (mul_one _).symm
        _ ≤ x ^ a.wt (wittVector_10 p) * (x ^ a.wt (wittVector_8 p i) * 2 ^ l) := by gcongr
        _ = 2 ^ l * x ^ a.wt (fun v => wittVector_10 p v + wittVector_8 p i v) := by rw [hwt, pow_add]; ring
    · exact zero_le
  have hf : ∀ v : Fin n × Fin (m + 1),
      ((if v.1 = i then v.2.val + 2 else 1 : ℕ) : ℝ≥0∞) *
        x ^ (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) *
        (1 - x ^ (wittVector_10 p (v.1, v.2.val) + wittVector_8 p i (v.1, v.2.val)))⁻¹ ≤
      ((if v.1 = i then v.2.val + 1 else 1 : ℕ) : ℝ≥0∞) * (1 - x ^ wittVector_10 p (v.1, v.2.val))⁻¹ := by
    rintro ⟨i', j⟩
    by_cases hi : i' = i
    · subst hi
      simp only [wittVector_10, wittVector_8, ↓reduceIte]
      have hpj : 0 < p ^ (j : ℕ) := pow_pos hp _
      have hg := powBoundAux_117 hx1 (α := (j + 1) * p ^ (j : ℕ)) (β := (j + 2) * p ^ (j : ℕ))
        (by positivity) (by positivity)
      have heq : (j.val + 1) * p ^ j.val + p ^ j.val = (j.val + 2) * p ^ j.val := by ring
      rw [heq]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      have hptAux : (p : ℝ≥0∞) ^ (j : ℕ) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 hptAux]
      convert hg using 1 <;> ring
    · simp [hi, wittVector_8]
  have hprodA := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, ← Nat.cast_prod] at hprodA
  have hC : ∀ c : ℕ, ∏ v : Fin n × Fin (m + 1), (if v.1 = i then v.2.val + c else 1) =
      ∏ k ∈ Finset.range (m + 1), (k + c) := by
    intro c
    rw [Fintype.prod_prod_type]
    have : ∀ i' : Fin n, ∏ j : Fin (m + 1), (if i' = i then j.val + c else 1) =
        if i' = i then ∏ j : Fin (m + 1), (j.val + c) else 1 := by
      intro i'; split_ifs <;> simp
    rw [Finset.prod_congr rfl (fun i' _ => this i'), Finset.prod_ite_eq' Finset.univ i]
    simp [Fin.prod_univ_eq_prod_range (fun k => k + c)]
  have hRangeEqFactorial : ∀ N : ℕ, ∏ k ∈ Finset.range N, (k + 2) = (N + 1).factorial := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (N + 1)]; ring
  have hfac2 : ∏ k ∈ Finset.range (m + 1), (k + 2) = (m + 2).factorial := hRangeEqFactorial (m + 1)
  rw [hC 2, hC 1, hfac2, Finset.prod_range_add_one_eq_factorial] at hprodA
  have hE : ∑ v : Fin n × Fin (m + 1), (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) ≤ T := by
    rw [Fintype.sum_prod_type]
    have : ∀ i' : Fin n, ∑ j : Fin (m + 1), (if i' = i then (j.val + 2) * p ^ j.val else 0) =
        if i' = i then ∑ j : Fin (m + 1), (j.val + 2) * p ^ j.val else 0 := by
      intro i'; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun i' _ => this i'), Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ite_true]
    calc ∑ j : Fin (m + 1), (j.val + 2) * p ^ j.val ≤ ∑ _j : Fin (m + 1), (m + 2) * p ^ m :=
          Finset.sum_le_sum fun j _ => by
            have := j.isLt
            exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp (by omega))
      _ = (m + 1) * (m + 2) * p ^ m := by simp [Finset.sum_const]; ring
      _ ≤ T := hT
  have hxE : 2⁻¹ ≤ x ^ ∑ v : Fin n × Fin (m + 1),
      (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0) :=
    hx ▸ pow_le_pow_of_le_one zero_le hx1.le hE
  have hfac : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
  have hF0 : ((m + 1).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hFtImpl : ((m + 1).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set InrGtCond := ∏ v : Fin n × Fin (m + 1), (1 - x ^ (wittVector_10 p (v.1, v.2.val) + wittVector_8 p i (v.1, v.2.val)))⁻¹
  set PB := ∏ v : Fin n × Fin (m + 1), (1 - x ^ wittVector_10 p (v.1, v.2.val))⁻¹
  set oneLtTop := x ^ ∑ v : Fin n × Fin (m + 1), (if v.1 = i then (v.2.val + 2) * p ^ v.2.val else 0)
  have h3 : oneLtTop * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond) ≤ PB := by
    rw [← ENNReal.mul_le_mul_iff_right hF0 hFtImpl]
    calc ((m + 1).factorial : ℝ≥0∞) * (oneLtTop * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond)) =
        (((m + 2).factorial : ℕ) : ℝ≥0∞) * oneLtTop * InrGtCond := by rw [hfac]; push_cast; ring
      _ ≤ _ := hprodA
  have key : ((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond ≤ 2 * PB := by
    calc ((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond = 2 * (2⁻¹ * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * PB := by
          gcongr
          calc 2⁻¹ * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond) ≤ oneLtTop * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond) := by gcongr
            _ ≤ PB := h3
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ((m + 2 : ℕ) : ℝ≥0∞) * eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T)
      ≤ ((m + 2 : ℕ) : ℝ≥0∞) * (2 ^ l * eNNRealLeMetric (m := m) x (fun v => wittVector_10 p v + wittVector_8 p i v)
          (fun _ => True)) := by gcongr
    _ = 2 ^ l * (((m + 2 : ℕ) : ℝ≥0∞) * InrGtCond) := by rw [prodEqIfTrue]; ring
    _ ≤ 2 ^ l * (2 * PB) := by gcongr
    _ = 2 * 2 ^ l * eNNRealLeMetric (n := n) (m := m) x (wittVector_10 p) (fun _ => True) := by rw [prodEqIfTrue]; ring

end WVD
end
end

/- Q.M56457 -/
section
noncomputable section
namespace WVD
open MvPolynomial Finset
open scoped Polynomial ENNReal
namespace ProdUnivEqProdRangeAddOneNeZeroTheory

theorem rangeBound_24 (m : ℕ) :
    (∏ j ∈ range (m + 1), (2 * j + 2)) ^ 2 ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ (fun j => 2 * j + 1), mul_pow, mul_pow]
    have key : 4 * (m + 1) * (2 * (m + 1) + 2) ^ 2 ≤ 4 * (m + 1 + 1) * (2 * (m + 1) + 1) ^ 2 := by
      ring_nf; nlinarith
    calc (∏ j ∈ range (m + 1), (2 * j + 2)) ^ 2 * (2 * (m + 1) + 2) ^ 2
        ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 * (2 * (m + 1) + 2) ^ 2 :=
          Nat.mul_le_mul_right _ ih
      _ = (4 * (m + 1) * (2 * (m + 1) + 2) ^ 2) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by ring
      _ ≤ (4 * (m + 1 + 1) * (2 * (m + 1) + 1) ^ 2) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 :=
          Nat.mul_le_mul_right _ key
      _ = _ := by ring

theorem rangeBound_55 {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ range (m + 1), (2 * j + 2) ≤ 2 * 2 ^ h * ∏ j ∈ range (m + 1), (2 * j + 1) := by
  rw [← Nat.pow_le_pow_iff_left two_ne_zero]
  calc _ ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := rangeBound_24 m
    _ ≤ 4 * 4 ^ h * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm h 2, pow_mul]; norm_num

theorem rangeBound_43 {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ range m, (2 * j + 2) ≤ 2 * 2 ^ h * ∏ j ∈ range m, (2 * j + 1) := by
  rcases m with _ | m
  · have := Nat.one_le_two_pow (n := h); simp; omega
  · exact rangeBound_55 (by omega)

theorem shiftEqAlgebraMap_2 (m : ℕ) :
    ∏ j ∈ range m, (2 * j + 4) = (m + 1) * ∏ j ∈ range m, (2 * j + 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_range_succ, prod_range_succ, ih]; ring

theorem prodBound_12 {ι : Type*} (s : Finset ι) (A B : ι → ℕ) (c : ℕ) (hB : ∀ j ∈ s, 0 < B j)
    (F F' : ι → ℝ≥0∞) (h : ∀ j ∈ s, (B j : ℝ≥0∞) * F' j ≤ A j * F j)
    (hc : ∏ j ∈ s, A j ≤ c * ∏ j ∈ s, B j) : ∏ j ∈ s, F' j ≤ c * ∏ j ∈ s, F j := by
  have h1 : (∏ j ∈ s, (B j : ℝ≥0∞)) * ∏ j ∈ s, F' j ≤ (∏ j ∈ s, (B j : ℝ≥0∞)) * (c * ∏ j ∈ s, F j) := by
    rw [← prod_mul_distrib]
    calc _ ≤ ∏ j ∈ s, ((A j : ℝ≥0∞) * F j) := prod_le_prod h
      _ = (∏ j ∈ s, (A j : ℝ≥0∞)) * ∏ j ∈ s, F j := prod_mul_distrib
      _ ≤ (c * ∏ j ∈ s, (B j : ℝ≥0∞)) * ∏ j ∈ s, F j := by
          gcongr; exact_mod_cast hc
      _ = _ := by ring
  have hNeA : (∏ j ∈ s, (B j : ℝ≥0∞)) ≠ 0 := by
    rw [prod_ne_zero_iff]; intro j hj; exact_mod_cast (hB j hj).ne'
  have hnt : (∏ j ∈ s, (B j : ℝ≥0∞)) ≠ ⊤ := ENNReal.prod_ne_top (fun j _ => ENNReal.natCast_ne_top _)
  exact (ENNReal.mul_le_mul_iff_right hNeA hnt).1 h1

theorem zLtOne {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) : z < 1 := by
  by_contra hc; push Not at hc
  have : 1 ≤ z ^ (2 * T) := one_le_pow₀ hc
  rw [hz] at this
  exact absurd this (by norm_num)

theorem mat3 {x : ℝ≥0∞} (hx : x < 1) {c d e : ℕ} (he : 0 < e) (hc : 0 < c) (hcd : c ≤ d) :
    (c : ℝ≥0∞) * (1 - x ^ (c * e))⁻¹ ≤ d * (1 - x ^ (d * e))⁻¹ := by
  have := powBd158 hx (α := d * e) (β := c * e) (Nat.mul_pos hc he) (Nat.mul_le_mul_right _ hcd)
  push_cast at this
  have hNeA : (e : ℝ≥0∞) ≠ 0 := by exact_mod_cast he.ne'
  rw [mul_comm (c : ℝ≥0∞) e, mul_comm (d : ℝ≥0∞) e, mul_assoc, mul_assoc] at this
  exact (ENNReal.mul_le_mul_iff_right hNeA (ENNReal.natCast_ne_top _)).1 this

theorem depAux_22 {n m : ℕ} (w : V n → ℕ) (a b : ProjH n m) : ProjH.wt w (a + b) = ProjH.wt w a + ProjH.wt w b := by
  unfold ProjH.wt; simp [add_mul, sum_add_distrib]

/-- 给出 c * eNNRealLeMetric (x ^ 2) w A 的上界。 -/
theorem powLeProd_3 {n m : ℕ} {x c : ℝ≥0∞} (hx : x ≤ 1) (w D : V n → ℕ) (K : ℕ) (A : ProjH n m → Prop)
    (hD : ∀ v, D v ≤ 2 * w v) (hA : ∀ a, A a → K ≤ a.wt D) (hc : c * x ^ K ≤ 1) :
    c * eNNRealLeMetric (x ^ 2) w A ≤
      ∏ v : Fin n × Fin (m + 1), (1 - x ^ (2 * w (v.1, v.2.val) - D (v.1, v.2.val)))⁻¹ := by
  rw [← prodEqIfTrue x (fun v => 2 * w v - D v)]
  unfold eNNRealLeMetric
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  have hsum : a.wt (fun v => 2 * w v - D v) + a.wt D = 2 * a.wt w := by
    unfold ProjH.wt; rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_add, Nat.sub_add_cancel (hD _)]; ring
  by_cases h1 : A a
  · rw [ite_eq_left h1, ite_eq_left trivial]
    calc c * (x ^ 2) ^ a.wt w = x ^ a.wt (fun v => 2 * w v - D v) * (c * x ^ a.wt D) := by
          rw [← pow_mul, ← hsum, pow_add]; ring
      _ ≤ x ^ a.wt (fun v => 2 * w v - D v) * (c * x ^ K) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hx (hA a h1)))
      _ ≤ x ^ a.wt (fun v => 2 * w v - D v) * 1 := mul_le_mul' le_rfl hc
      _ = _ := mul_one _
  · rw [ite_eq_right h1]; simp

theorem powEqOne_26 {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) (u : ℕ) :
    (2 : ℝ≥0∞) ^ u * z ^ (2 * u * T) = 1 := by
  rw [show 2 * u * T = 2 * T * u by ring, pow_mul, hz, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

theorem powMul {n m : ℕ} (z : ℝ≥0∞) (w : V n → ℕ) :
    eNNRealLeMetric (n := n) (m := m) (z ^ 2) w (fun _ => True) =
      ∏ v : Fin n × Fin (m + 1), (1 - z ^ (2 * w (v.1, v.2.val)))⁻¹ := by
  rw [prodEqIfTrue]; simp only [← pow_mul]

end ProdUnivEqProdRangeAddOneNeZeroTheory

open ProdUnivEqProdRangeAddOneNeZeroTheory in
/-- 分情况证明乘方的比较关系。 -/
theorem mat88 {n m p T u h : ℕ} (hp : 0 < p) {z : ℝ≥0∞} (hz : z ^ (2 * T) = 2⁻¹)
    (hh : m + 1 ≤ 4 ^ h) (i : Fin n) :
    2 ^ u * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => 2 * u * T < a.wt (wittVector_8 p i)) ≤
      2 * 2 ^ h * eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) := by
  have hz1Aux := zLtOne hz
  have hD : ∀ v : V n, wittVector_8 p i v ≤ 2 * wittVector_10 p v := by
    intro v; unfold wittVector_8 wittVector_10; split_ifs
    · have : p ^ v.2 ≤ (v.2 + 1) * p ^ v.2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact Nat.zero_le _
  refine (powLeProd_3 hz1Aux.le (wittVector_10 p) (wittVector_8 p i) (2 * u * T) _ hD (fun a ha => ha.le)
    (powEqOne_26 hz u).le).trans ?_
  rw [powMul]
  have key := prodBound_12 (univ : Finset (Fin n × Fin (m + 1)))
    (fun v => if v.1 = i then 2 * v.2.val + 2 else 1) (fun v => if v.1 = i then 2 * v.2.val + 1 else 1)
    (2 * 2 ^ h) (fun v _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * wittVector_10 p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * wittVector_10 p (v.1, v.2.val) - wittVector_8 p i (v.1, v.2.val)))⁻¹) ?_ ?_
  · push_cast at key; exact key
  · intro v _
    by_cases hvAux : v.1 = i
    · simp only [hvAux, ite_true, wittVector_8, wittVector_10]
      have e1 : 2 * ((v.2.val + 1) * p ^ v.2.val) - p ^ v.2.val = (2 * v.2.val + 1) * p ^ v.2.val := by
        apply Nat.sub_eq_of_eq_add; ring
      have e2 : 2 * ((v.2.val + 1) * p ^ v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by ring
      rw [e1, e2]
      have := mat3 hz1Aux (c := 2 * v.2.val + 1) (d := 2 * v.2.val + 2) (e := p ^ v.2.val)
        (pow_pos hp _) (by omega) (by omega)
      push_cast at this ⊢; exact this
    · simp [hvAux, wittVector_8]
  · rw [Fintype.prod_prod_type, Fintype.prod_prod_type,
      Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp),
      Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    rw [Fin.prod_univ_eq_prod_range (fun j => 2 * j + 2), Fin.prod_univ_eq_prod_range (fun j => 2 * j + 1)]
    exact rangeBound_55 hh

open ProdUnivEqProdRangeAddOneNeZeroTheory in
/-- 用反证法证明乘方的比较关系。 -/
theorem wittVector_35 {n m p T u h l : ℕ} (hp : 0 < p) {z : ℝ≥0∞} (hz : z ^ (2 * T) = 2⁻¹)
    (hh : m + 1 ≤ 4 ^ h) (i0 : Fin n) :
    2 ^ u * 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
        (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (wyA p i0)) ≤
      2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) := by
  have hz1Aux := zLtOne hz
  set s : ProjH n m := fun v => if (v.2 : ℕ) = 0 then l * T else 0 with hs
  have hws : ProjH.wt (wittVector_18 p) s = n * (l * T) := by
    unfold ProjH.wt; rw [Fintype.sum_prod_type]; simp [hs, Fin.sum_univ_succ, wittVector_18]
  have hwy : ProjH.wt (wyA p i0) s = 0 := by
    unfold ProjH.wt; refine Finset.sum_eq_zero fun v _ => ?_
    simp only [hs, wyA]; split_ifs <;> simp_all
  have hreImpl : 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (wyA p i0)) ≤
      eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p) (fun a => 2 * u * T < a.wt (wyA p i0)) := by
    unfold eNNRealLeMetric
    rw [← ENNReal.tsum_mul_left, ← (add_left_injective s).tsum_eq]
    · refine tsum_le_tsum fun b => ?_
      by_cases hb : (∀ i, l * T ≤ (b + s) (i, 0)) ∧ 2 * u * T < (b + s).wt (wyA p i0)
      · rw [ite_eq_left hb]
        rw [depAux_22, hwy, add_zero] at hb
        rw [ite_eq_left hb.2, depAux_22, hws, pow_add]
        have e : (z ^ 2) ^ (n * (l * T)) = z ^ (2 * (l * n) * T) := by
          rw [← pow_mul]; congr 1; ring
        rw [e, mul_left_comm, powEqOne_26 hz, mul_one]
      · rw [ite_eq_right hb]; simp
    · intro a ha
      have hP : (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (wyA p i0) := by
        by_contra hc; exact ha (by simp only; rw [ite_eq_right hc, mul_zero])
      refine ⟨a - s, ?_⟩
      funext v
      simp only [Pi.add_apply, Pi.sub_apply, hs]
      split_ifs with hvAux
      · have : v = (v.1, 0) := Prod.ext rfl (Fin.ext hvAux)
        have h2 := hP.1 v.1
        rw [← this] at h2
        omega
      · simp
  rw [mul_assoc]
  refine (mul_le_mul' le_rfl hreImpl).trans ?_
  have hD : ∀ v : V n, wyA p i0 v ≤ 2 * wittVector_18 p v := by
    intro v; unfold wyA wittVector_18; split_ifs with h1 h2
    · exact absurd h2 h1.2
    · have : p ^ v.2 ≤ v.2 * p ^ v.2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  refine (powLeProd_3 hz1Aux.le (wittVector_18 p) (wyA p i0) (2 * u * T) _ hD (fun a ha => ha.le)
    (powEqOne_26 hz u).le).trans ?_
  rw [powMul]
  have hc : ∏ v : Fin n × Fin (m + 1), (if (v.2 : ℕ) = 0 then 1 else 2 * (v.2 : ℕ) + 2) ≤
      2 * 2 ^ h * (m + 1) ^ n * ∏ v : Fin n × Fin (m + 1),
        (if (v.2 : ℕ) = 0 then 1 else if v.1 = i0 then 2 * (v.2 : ℕ) - 1 else 2 * (v.2 : ℕ)) := by
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    have towerA : ∀ i : Fin n, ∏ j : Fin (m + 1), (if (j : ℕ) = 0 then 1 else 2 * (j : ℕ) + 2) ≤
        ((m + 1) * if i = i0 then 2 * 2 ^ h else 1) * ∏ j : Fin (m + 1),
          (if (j : ℕ) = 0 then 1 else if i = i0 then 2 * (j : ℕ) - 1 else 2 * (j : ℕ)) := by
      intro i
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.val_zero, ite_true, one_mul, Fin.val_succ, Nat.add_one_ne_zero, ite_false]
      have hA : ∏ k : Fin m, (2 * ((k : ℕ) + 1) + 2) = ∏ k ∈ range m, (2 * k + 4) := by
        rw [← Fin.prod_univ_eq_prod_range]; exact prod_congr rfl fun k _ => by ring
      rw [hA, shiftEqAlgebraMap_2]
      split_ifs with hi
      · have hB : ∏ k : Fin m, (2 * ((k : ℕ) + 1) - 1) = ∏ k ∈ range m, (2 * k + 1) := by
          rw [← Fin.prod_univ_eq_prod_range]; exact prod_congr rfl fun k _ => by omega
        rw [hB]
        calc (m + 1) * ∏ k ∈ range m, (2 * k + 2) ≤ (m + 1) * (2 * 2 ^ h * ∏ k ∈ range m, (2 * k + 1)) :=
              Nat.mul_le_mul_left _ (rangeBound_43 hh)
          _ = _ := by ring
      · have hB : ∏ k : Fin m, (2 * ((k : ℕ) + 1)) = ∏ k ∈ range m, (2 * k + 2) := by
          rw [← Fin.prod_univ_eq_prod_range]; exact prod_congr rfl fun k _ => by ring
        rw [hB, mul_one]
    calc _ ≤ ∏ i : Fin n, (((m + 1) * if i = i0 then 2 * 2 ^ h else 1) * ∏ j : Fin (m + 1),
          (if (j : ℕ) = 0 then 1 else if i = i0 then 2 * (j : ℕ) - 1 else 2 * (j : ℕ))) :=
          prod_le_prod fun i _ => towerA i
      _ = _ := by
          rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
            prod_ite_eq' univ i0]
          simp only [mem_univ, ite_true]; ring
  have key := prodBound_12 (univ : Finset (Fin n × Fin (m + 1)))
    (fun v => if (v.2 : ℕ) = 0 then 1 else 2 * (v.2 : ℕ) + 2)
    (fun v => if (v.2 : ℕ) = 0 then 1 else if v.1 = i0 then 2 * (v.2 : ℕ) - 1 else 2 * (v.2 : ℕ))
    (2 * 2 ^ h * (m + 1) ^ n) (fun v _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * wittVector_10 p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * wittVector_18 p (v.1, v.2.val) - wyA p i0 (v.1, v.2.val)))⁻¹) ?_ hc
  · push_cast at key ⊢; exact key
  · intro v _
    have hw2Aux : 2 * wittVector_10 p (v.1, v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by unfold wittVector_10; ring
    by_cases hj : (v.2 : ℕ) = 0
    · have hw1 : 2 * wittVector_18 p (v.1, v.2.val) - wyA p i0 (v.1, v.2.val) = 2 := by
        unfold wittVector_18 wyA; rw [ite_eq_left hj, ite_eq_right (fun h => h.2 hj)]
      rw [ite_eq_left hj, ite_eq_left hj, hw1, hw2Aux, hj]; simp
    · rw [ite_eq_right hj, ite_eq_right hj, hw2Aux]
      have hq : 0 < p ^ v.2.val := pow_pos hp _
      by_cases hvAux : v.1 = i0
      · have hw1 : 2 * wittVector_18 p (v.1, v.2.val) - wyA p i0 (v.1, v.2.val) =
            (2 * v.2.val - 1) * p ^ v.2.val := by
          unfold wittVector_18 wyA; rw [ite_eq_right hj, ite_eq_left ⟨hvAux, hj⟩, Nat.sub_mul, one_mul, mul_assoc]
        rw [ite_eq_left hvAux, hw1]
        have := mat3 hz1Aux (c := 2 * v.2.val - 1) (d := 2 * v.2.val + 2) (e := p ^ v.2.val)
          hq (by omega) (by omega)
        push_cast at this ⊢; exact this
      · have hw1 : 2 * wittVector_18 p (v.1, v.2.val) - wyA p i0 (v.1, v.2.val) =
            (2 * v.2.val) * p ^ v.2.val := by
          unfold wittVector_18 wyA; rw [ite_eq_right hj, ite_eq_right (fun h => hvAux h.1), Nat.sub_zero]; ring
        rw [ite_eq_right hvAux, hw1]
        have := mat3 hz1Aux (c := 2 * v.2.val) (d := 2 * v.2.val + 2) (e := p ^ v.2.val)
          hq (by omega) (by omega)
        push_cast at this ⊢; exact this

end WVD
end
end

/- Q.M18194 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

namespace WtEqZero
end WtEqZero

open WtEqZero

namespace WtEqZero
end WtEqZero

theorem mvPolyIffPolyCond {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvP14 R fun v => (w v : ℤ)).F N ↔ PolyH w N P := by
  rw [mvPIffSupp]
  refine forall₂_congr fun a _ => ?_
  rw [finsupp2, Nat.cast_le]
theorem mvPolyIff_3 {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (mvP14 R fun v => -(w v : ℤ)).F (-s) ↔ SuppFinsupp w s P := by
  rw [mvPIffSupp]
  refine forall₂_congr fun a _ => ?_
  have : Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
    rw [← finsupp2]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
  rw [this, neg_le_neg_iff, Nat.cast_le]

namespace WtEqZero
end WtEqZero

end WVD
end
end

/- Q.M97701 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

theorem chartEq (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (chartA p e i0 y i) = chartA p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [chartA, h, wittVec36]
theorem evalId5L {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (ev k z : MvPolynomial (V n) k →+* S))
    (f₂ := (ev k z' : MvPolynomial (V n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [ev]
  · intro v hvAux _
    simpa [ev] using wittIffCoeff.1 (h v.1) v.2 (hP hvAux)
end WVD
end
end

/- Q.M54411 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : MulSubgroups S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

namespace ToSum

end ToSum

theorem Coeff3.toI (hm : Monotone Φ.F) (ha : Coeff3 Φ γ m a) : AnalyticAtH Φ (γ + m) m a := fun j hj =>
  hm (mul_le_mul_of_nonneg_right (by
    have : (j : ℤ) ≤ m := by exact_mod_cast hj
    linarith) (by positivity)) (ha j hj)
end WVD
end
end

/- Q.M38002 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal

namespace MulDvdMulIffRightIrreducibleXSubCTheory

theorem evalEq_204 {σ k : Type*} [Field k] (u : σ → ℕ) (τ : k[X]) (G : MvPolynomial σ k[X])
    (L : k[X] →ₗ[k] k) (ξ : σ → k) :
    L (eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) =
      eval ξ (∑ I ∈ G.support, monomial I (L (G.coeff I * τ ^ Finsupp.weight u I))) := by
  rw [eval_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [eval_monomial]
  have h1 : (∏ v ∈ I.support, (τ ^ u v * Polynomial.C (ξ v)) ^ I v) =
      Polynomial.C (I.prod fun v e => ξ v ^ e) * τ ^ Finsupp.weight u I := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finsupp.prod, map_prod, Polynomial.C_pow,
      ← pow_mul, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    rw [mul_comm]
    congr 2
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  rw [h1, ← mul_assoc, mul_comm (G.coeff I), mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul,
    smul_eq_mul, mul_comm]

def addSubgroupRatFunc {k : Type*} [Field k] (a : k) (x : ℤ) : AddSubgroup (RatFunc k) :=
  { carrier := {c | ∃ f g : k[X], g.eval a ≠ 0 ∧
      c * algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ^ x *
        algebraMap k[X] (RatFunc k) g = algebraMap k[X] (RatFunc k) f}
    zero_mem' := ⟨0, 1, by simp, by simp⟩
  , add_mem' := by
      rintro c d ⟨f, g, hg, h1⟩ ⟨f', g', hg', h2⟩
      refine ⟨f * g' + f' * g, g * g', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hg', ?_⟩
      simp only [map_add, map_mul]
      linear_combination (algebraMap k[X] (RatFunc k) g') * h1 + (algebraMap k[X] (RatFunc k) g) * h2
    neg_mem' := by
      rintro c ⟨f, g, hg, h⟩
      refine ⟨-f, g, hg, ?_⟩
      simp only [map_neg]
      linear_combination -h }

theorem algebraMapNeZero_7 {k : Type*} [Field k] (a : k) :
    algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (Polynomial.X_sub_C_ne_zero a)

def ratFunc_61 {k : Type*} [Field k] (a : k) : MulSubgroups (RatFunc k) where
  F := addSubgroupRatFunc a
  one := ⟨1, 1, by simp, by simp⟩
  mul := by
    rintro x y c d ⟨f, g, hg, h1⟩ ⟨f', g', hg', h2⟩
    refine ⟨f * f', g * g', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hg', ?_⟩
    rw [zpow_add₀ (algebraMapNeZero_7 a)]
    simp only [map_mul]
    linear_combination (d * algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ^ y *
      algebraMap k[X] (RatFunc k) g') * h1 + algebraMap k[X] (RatFunc k) f * h2

end MulDvdMulIffRightIrreducibleXSubCTheory

def MulSubgroups.U {K : Type*} [Field K] (Φ : MulSubgroups K) (c : K) : Prop := c ≠ 0 ∧ c ∈ Φ.F 0 ∧ c⁻¹ ∈ Φ.F 0

structure Loc {K : Type*} [Field K] (Φ : MulSubgroups K) (τ : K) : Prop where
  mono : Monotone Φ.F
  ne : τ ≠ 0
  mem : τ ∈ Φ.F (-1)
  inv : τ⁻¹ ∈ Φ.F 1
  loc : ∀ c d, Φ.U c → d ∈ Φ.F (-1) → Φ.U (c + d)

/-- 构造满足结构映射条件的 Φ。 -/
theorem algebraMapMemPoly {k : Type*} [Field k] (a : k) : ∃ Φ : MulSubgroups (RatFunc k),
    Loc Φ (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a)) ∧
    (∀ f : k[X], algebraMap k[X] (RatFunc k) f ∈ Φ.F 0) ∧
    (∀ f : k[X], f.eval a ≠ 0 → Φ.U (algebraMap k[X] (RatFunc k) f)) ∧
    ∀ (f : k[X]) (M : ℕ), algebraMap k[X] (RatFunc k) f ∈ Φ.F (-(M : ℤ)) →
      (Polynomial.X - Polynomial.C a) ^ M ∣ f := by
  classical
  have hinj : Function.Injective (algebraMap k[X] (RatFunc k)) := RatFunc.algebraMap_injective k
  have hτ : (algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a) ≠ 0 := MulDvdMulIffRightIrreducibleXSubCTheory.algebraMapNeZero_7 a
  refine ⟨MulDvdMulIffRightIrreducibleXSubCTheory.ratFunc_61 a, ⟨?_, hτ, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y hxy c hc
    obtain ⟨f, g, hg, h⟩ := hc
    obtain ⟨m, rfl⟩ := Int.le.dest hxy
    refine ⟨f * (Polynomial.X - Polynomial.C a) ^ m, g, hg, ?_⟩
    rw [zpow_add₀ hτ, zpow_natCast, map_mul, map_pow]
    linear_combination ((algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a)) ^ m * h
  · refine ⟨1, 1, by simp, ?_⟩
    rw [zpow_neg_one, mul_inv_cancel₀ hτ]; simp
  · refine ⟨1, 1, by simp, ?_⟩
    rw [zpow_one, inv_mul_cancel₀ hτ]; simp
  · rintro c d ⟨hc0, ⟨f, g, hg, h1⟩, ⟨f', g', hg', h2⟩⟩ ⟨f'', g'', hAlgIndependentEqBy, h3⟩
    simp only [zpow_zero, mul_one] at h1 h2
    rw [zpow_neg_one] at h3
    have hff : f * f' = g * g' := by
      apply hinj
      rw [map_mul, map_mul, ← h1, ← h2]
      field_simp
    have hfaAux : f.eval a ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval a) hff
      rw [Polynomial.eval_mul, Polynomial.eval_mul, h0, zero_mul] at this
      exact mul_ne_zero hg hg' this.symm
    set N := f * g'' + (Polynomial.X - Polynomial.C a) * f'' * g with hN
    have hNa : N.eval a ≠ 0 := by
      simp only [hN, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
      exact mul_ne_zero hfaAux hAlgIndependentEqBy
    have hsum : (c + d) * (algebraMap k[X] (RatFunc k)) (g * g'') = (algebraMap k[X] (RatFunc k)) N := by
      have h3Aux : d * (algebraMap k[X] (RatFunc k)) g'' = (algebraMap k[X] (RatFunc k)) (Polynomial.X - Polynomial.C a) * (algebraMap k[X] (RatFunc k)) f'' := by
        rw [← h3]; field_simp
      simp only [hN, map_add, map_mul]
      linear_combination ((algebraMap k[X] (RatFunc k)) g'') * h1 + ((algebraMap k[X] (RatFunc k)) g) * h3Aux
    have hg0 : (algebraMap k[X] (RatFunc k)) (g * g'') ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => by
        have := congrArg (Polynomial.eval a) h0
        rw [Polynomial.eval_mul, Polynomial.eval_zero] at this
        exact mul_ne_zero hg hAlgIndependentEqBy this)
    have inlInr : (algebraMap k[X] (RatFunc k)) N ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => hNa (by rw [h0, Polynomial.eval_zero]))
    have hcd : c + d ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hsum; exact inlInr hsum.symm
    refine ⟨hcd, ⟨N, g * g'', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hAlgIndependentEqBy, ?_⟩,
      ⟨g * g'', N, hNa, ?_⟩⟩
    · rw [zpow_zero, mul_one, hsum]
    · rw [zpow_zero, mul_one, ← hsum]; field_simp
  · intro f; exact ⟨f, 1, by simp, by simp⟩
  · intro f hf
    have rEqZero : (algebraMap k[X] (RatFunc k)) f ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 (fun h0 => hf (by rw [h0, Polynomial.eval_zero]))
    exact ⟨rEqZero, ⟨f, 1, by simp, by simp⟩,
      ⟨1, f, hf, by rw [zpow_zero, mul_one, inv_mul_cancel₀ rEqZero, map_one]⟩⟩
  · rintro f M ⟨f1, g1, hg1, h⟩
    have hfg : f * g1 = (Polynomial.X - Polynomial.C a) ^ M * f1 := by
      apply hinj
      rw [map_mul, map_mul, map_pow, ← h, zpow_neg, zpow_natCast]
      field_simp
    have hcop : IsCoprime (Polynomial.X - Polynomial.C a) g1 :=
      (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.2
        (fun hd => hg1 (Polynomial.dvd_iff_isRoot.1 hd))
    exact (hcop.pow_left).dvd_of_dvd_mul_right ⟨f1, hfg⟩

/-- 逐点验证 τ ^ (M - Finsupp.weight u I) ∣ G.coeff I。 -/
theorem finsuppDvdCoeff {σ k : Type*} [Field k] [Infinite k] (u : σ → ℕ) {τ : k[X]} (hτ : τ ≠ 0)
    (G : MvPolynomial σ k[X]) (M : ℕ)
    (h : ∀ ξ : σ → k, τ ^ M ∣ eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) (I : σ →₀ ℕ) :
    τ ^ (M - Finsupp.weight u I) ∣ G.coeff I := by
  classical
  set J : Ideal k[X] := Ideal.span {τ ^ M}
  have key : τ ^ M ∣ G.coeff I * τ ^ Finsupp.weight u I := by
    have hmem : G.coeff I * τ ^ Finsupp.weight u I ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := (Module.forall_dual_apply_eq_zero_iff k
        (Ideal.Quotient.mkₐ k J (G.coeff I * τ ^ Finsupp.weight u I))).1
      apply this
      intro φ
      set L : k[X] →ₗ[k] k := φ ∘ₗ (Ideal.Quotient.mkₐ k J).toLinearMap
      have hP : (∑ I ∈ G.support, monomial I (L (G.coeff I * τ ^ Finsupp.weight u I))) = 0 := by
        apply MvPolynomial.funext
        intro ξ
        rw [← MulDvdMulIffRightIrreducibleXSubCTheory.evalEq_204, map_zero]
        have hz : Ideal.Quotient.mkₐ k J (eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) = 0 := by
          rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_span_singleton.2 (h ξ)
        simp only [L, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, hz,
          map_zero]
      have hc := coeff35 I hP
      simp only [coeff_sum, hahnEqPS] at hc
      rw [Finset.sum_eq_single I (fun b _ hb => by rw [coeff_monomial, ite_eq_right hb])
        (fun hI => by rw [coeff_monomial, ite_eq_left rfl, notMem_support_iff.1 hI, zero_mul,
          map_zero]), coeff_monomial, ite_eq_left rfl] at hc
      simpa [L] using hc
    exact Ideal.mem_span_singleton.1 hmem
  rcases le_total M (Finsupp.weight u I) with hle | hle
  · rw [Nat.sub_eq_zero_of_le hle, pow_zero]; exact one_dvd _
  · have : τ ^ M = τ ^ (M - Finsupp.weight u I) * τ ^ Finsupp.weight u I := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [this] at key
    exact (mul_dvd_mul_iff_right (pow_ne_zero _ hτ)).1 key

end WVD
end
end

/- Q.M28486 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p]

namespace XMemSupportedMemSupportedTheory
def mvPolyAux_653 (k : Type*) [Field k] (n m : ℕ) : MulSubgroups (MvPolynomial (V n) k) where
  F _ := (supported k {v : V n | v.2 ≤ m}).toSubring.toAddSubgroup
  one := Subalgebra.one_mem _
  mul := fun ha hb => Subalgebra.mul_mem _ ha hb

theorem mvPolyIffSupported {m : ℕ} {x : ℤ} {P : MvPolynomial (V n) k} :
    P ∈ (mvPolyAux_653 k n m).F x ↔ P ∈ supported k {v : V n | v.2 ≤ m} := Iff.rfl

theorem monotoneMvPoly_6 (m : ℕ) : Monotone (mvPolyAux_653 k n m).F := fun _ _ _ => le_rfl

theorem algebraMapMemMvPoly_2 (m : ℕ) (c : k) : algebraMap k (MvPolynomial (V n) k) c ∈ (mvPolyAux_653 k n m).F 0 :=
  (supported k _).algebraMap_mem c

theorem mvPolyMembership_41 {m : ℕ} {v : V n} (hvAux : v.2 ≤ m) (x : ℤ) :
    (X v : MvPolynomial (V n) k) ∈ (mvPolyAux_653 k n m).F x :=
  mvPolyIffSupported.2 (X_mem_supported.2 hvAux)

theorem mvPolyGt_19 (m : ℕ) (i : Fin n) :
    AnalyticAtH (mvPolyAux_653 k n m) 0 m (wittVec7 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j hj
  by_cases h : j = 0
  · simp only [wittVec7, WittVector.coeff_mk, h, ite_true]
    exact (mvPolyAux_653 k n m).one |> fun h1 => by simpa using h1
  · simp only [wittVec7, WittVector.coeff_mk, h, ite_false]
    exact mvPolyMembership_41 hj _

theorem mvPolyChart_3 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    AnalyticAtH (mvPolyAux_653 k n m) 0 m (chartA p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have h1 : AnalyticAtH (mvPolyAux_653 k n m) 0 m (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) :=
    AnalyticAtH.lamVec (mvPolyMembership_41 (Nat.zero_le m) 0)
  have h2 := AnalyticAtH.pow (mvPolyGt_19 (p := p) (k := k) m i0) (e i)
  have h3 : AnalyticAtH (mvPolyAux_653 k n m) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittVec7 p fun j => X (i, j)) := by
    split_ifs
    · exact AnalyticAtH.ackMem
    · exact mvPolyGt_19 m i
  have := AnalyticAtH.mul (AnalyticAtH.mul h1 h2) h3
  simpa [chartA] using this

end XMemSupportedMemSupportedTheory

open XMemSupportedMemSupportedTheory in
theorem arithmeticActionMemSupported {m : ℕ} {z : Fin n → WittVector p (MvPolynomial (V n) k)}
    (hz : ∀ i, ∀ j ≤ m, (z i).coeff j ∈ supported k {v : V n | v.2 ≤ m})
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m}) :
    ev k (arActA B z) P ∈ supported k {v : V n | v.2 ≤ m} := by
  have hz' : ∀ i, AnalyticAtH (mvPolyAux_653 k n m) 0 m (z i) := fun i j hj => mvPolyIffSupported.2 (hz i j hj)
  have hact := fun i => AnalyticAtH.arActA (algebraMapMemMvPoly_2 m) B hz' i
  have : ev k (arActA B z) P ∈ (mvPolyAux_653 k n m).F 0 := by
    refine MulSubgroups.mvPLeSupp (mvPolyAux_653 k n m) (monotoneMvPoly_6 m) (algebraMapMemMvPoly_2 m) (fun _ => 0) _ 0 P ?_ ?_
    · intro v hvAux
      have hv2Aux : v.2 ≤ m := (mem_supported.1 hP) hvAux
      exact mvPolyIffSupported.2 (mvPolyIffSupported.1 (hact v.1 v.2 hv2Aux))
    · intro a _; simp [Finsupp.weight_apply]
  exact mvPolyIffSupported.1 this

theorem aevalEqMemSupported (m : ℕ) (i : Fin n) :
    ∀ j ≤ m, (aevalId p k i).coeff j ∈ supported k {v : V n | v.2 ≤ m} := by
  intro j hj
  simp only [aevalId, WittVector.coeff_mk]
  exact X_mem_supported.2 hj

open XMemSupportedMemSupportedTheory in
theorem mvPolyMemSupported (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    ∀ j ≤ m, (chartA p e i0 (X : V n → MvPolynomial (V n) k) i).coeff j ∈
      supported k {v : V n | v.2 ≤ m} := fun j hj =>
  mvPolyIffSupported.1 (mvPolyChart_3 m e i0 i j hj)

namespace XMemSupportedMemSupportedTheory
variable {s : ℕ}

theorem arithmeticActionMembership_14 (Φ : MulSubgroups (MvPolynomial (V n) k)) (hm : Monotone Φ.F)
    (hk : ∀ c : k, algebraMap k (MvPolynomial (V n) k) c ∈ Φ.F 0)
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p (MvPolynomial (V n) k))
    (hz : ∀ i m, Coeff3 Φ 1 m (z i)) {P : MvPolynomial (V n) k} (hP : PolyH (wittVector_10 p) s P) :
    ev k (arActA B z) P ∈ Φ.F s := by
  refine MulSubgroups.mvPLeSupp Φ hm hk (fun v => (wittVector_10 p v : ℤ)) _ s P ?_ ?_
  · intro v _
    have := Coeff3.arActA hm hk B (fun i => hz i v.2) v.1 v.2 le_rfl
    convert this using 2
    simp only [wittVector_10]; push_cast; ring
  · intro a ha
    rw [finsupp2 (w := wittVector_10 p)]
    exact_mod_cast hP a ha

theorem algebraMapMemMvPoly (u : V n → ℤ) (c : k) :
    algebraMap k (MvPolynomial (V n) k) c ∈ (mvP14 k u).F 0 := by
  rw [algebraMap_eq]; exact mvPMem u c

theorem mvPolyGtWittVector_4 (m : ℕ) (i : Fin n) :
    Coeff3 (mvP14 k fun v : V n => (wittVector_18 p v : ℤ)) 0 m
      (wittVec7 p fun j => (X (i, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [wittVec7, WittVector.coeff_mk, ite_true]
    simpa using (mvP14 k fun v : V n => (wittVector_18 p v : ℤ)).one
  · simp only [wittVec7, WittVector.coeff_mk, h, ite_false]
    convert mvPMem2 (R := k) (fun v : V n => (wittVector_18 p v : ℤ)) (i, j) using 2
    simp [wittVector_18, h]

theorem mvPolyChart_4 (m : ℕ) (e : Fin n → ℕ) (i0 i : Fin n) :
    Coeff3 (mvP14 k fun v : V n => (wittVector_18 p v : ℤ)) 1 m
      (chartA p e i0 (X : V n → MvPolynomial (V n) k) i) := by
  have hm := monotoneMvP (R := k) fun v : V n => (wittVector_18 p v : ℤ)
  have h1 : Coeff3 (mvP14 k fun v : V n => (wittVector_18 p v : ℤ)) 1 m
      (WittVector.teichmuller p (X (i, 0) : MvPolynomial (V n) k)) := by
    refine AnalyticAtH.toR hm (AnalyticAtH.lamVec ?_)
    convert mvPMem2 (R := k) (fun v : V n => (wittVector_18 p v : ℤ)) (i, 0) using 2
    simp [wittVector_18]
  have h2 := Coeff3.pow hm (mvPolyGtWittVector_4 (p := p) (k := k) m i0) (e i)
  have h3 : Coeff3 (mvP14 k fun v : V n => (wittVector_18 p v : ℤ)) 0 m
      (if i = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittVec7 p fun j => X (i, j)) := by
    split_ifs
    · exact AnalyticAtH.toR hm AnalyticAtH.ackMem
    · exact mvPolyGtWittVector_4 m i
  have := Coeff3.mul hm (Coeff3.mul hm h1 h2) h3
  simpa [chartA] using this

theorem mvPolyGtWittVector (m : ℕ) (i i1A : Fin n) :
    AnalyticAtH (mvP14 k fun v : V n => -(finsuppStrictBd i v : ℤ)) 0 m
      (wittVec7 p fun j => (X (i1A, j) : MvPolynomial (V n) k)) := by
  intro j _
  by_cases h : j = 0
  · subst h
    simp only [wittVec7, WittVector.coeff_mk, ite_true]
    simpa using (mvP14 k fun v : V n => -(finsuppStrictBd i v : ℤ)).one
  · simp only [wittVec7, WittVector.coeff_mk, h, ite_false]
    convert mvPMem2 (R := k) (fun v : V n => -(finsuppStrictBd i v : ℤ)) (i1A, j) using 2
    simp [finsuppStrictBd, h]

theorem mvPolyChart_2 (m : ℕ) (e : Fin n → ℕ) (i0 i i' : Fin n) :
    AnalyticAtH (mvP14 k fun v : V n => -(finsuppStrictBd i v : ℤ)) (if i' = i then -1 else 0) m
      (chartA p e i0 (X : V n → MvPolynomial (V n) k) i') := by
  have h1 : AnalyticAtH (mvP14 k fun v : V n => -(finsuppStrictBd i v : ℤ)) (if i' = i then -1 else 0) m
      (WittVector.teichmuller p (X (i', 0) : MvPolynomial (V n) k)) := by
    refine AnalyticAtH.lamVec ?_
    convert mvPMem2 (R := k) (fun v : V n => -(finsuppStrictBd i v : ℤ)) (i', 0) using 2
    by_cases h : i' = i <;> simp [finsuppStrictBd, h]
  have h2 := AnalyticAtH.pow (mvPolyGtWittVector (p := p) (k := k) m i i0) (e i')
  have h3 : AnalyticAtH (mvP14 k fun v : V n => -(finsuppStrictBd i v : ℤ)) 0 m
      (if i' = i0 then (1 : WittVector p (MvPolynomial (V n) k)) else wittVec7 p fun j => X (i', j)) := by
    split_ifs
    · exact AnalyticAtH.ackMem
    · exact mvPolyGtWittVector m i i'
  have := AnalyticAtH.mul (AnalyticAtH.mul h1 h2) h3
  simpa [chartA] using this

end XMemSupportedMemSupportedTheory

open XMemSupportedMemSupportedTheory in
theorem polynomialCondArith_3 (B : Matrix (Fin n) (Fin n) (WittVector p k)) {P : MvPolynomial (V n) k} {s : ℕ}
    (hP : PolyH (wittVector_10 p) s P) : PolyH (wittVector_10 p) s (ev k (arActA B (aevalId p k)) P) := by
  have hz : ∀ i m, Coeff3 (mvP14 k fun v : V n => (wittVector_10 p v : ℤ)) 1 m (aevalId p k i) := by
    intro i m j _
    simp only [aevalId, WittVector.coeff_mk]
    convert mvPMem2 (R := k) (fun v : V n => (wittVector_10 p v : ℤ)) (i, j) using 2
    simp only [wittVector_10]; push_cast; ring
  exact mvPolyIffPolyCond.1 (arithmeticActionMembership_14 _ (monotoneMvP _) (algebraMapMemMvPoly _) B _ hz hP)

open XMemSupportedMemSupportedTheory in
theorem polynomialCondArith_4 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 : Fin n)
    {P : MvPolynomial (V n) k} {s : ℕ} (hP : PolyH (wittVector_10 p) s P) :
    PolyH (wittVector_18 p) s (ev k (arActA B (chartA p e i0 (X : V n → MvPolynomial (V n) k))) P) :=
  mvPolyIffPolyCond.1 (arithmeticActionMembership_14 _ (monotoneMvP _) (algebraMapMemMvPoly _) B _
    (fun i m => mvPolyChart_4 m e i0 i) hP)

open XMemSupportedMemSupportedTheory in
theorem arithmeticActionChart (B : Matrix (Fin n) (Fin n) (WittVector p k)) (e : Fin n → ℕ) (i0 i : Fin n)
    {P : MvPolynomial (V n) k} {μ : ℕ} (hP : SuppFinsupp (wittVector_8 p i) μ (ev k (arActA B (aevalId p k)) P)) :
    SuppFinsupp (finsuppStrictBd i) μ (ev k (arActA B (chartA p e i0 (X : V n → MvPolynomial (V n) k))) P) := by
  set z := chartA p e i0 (X : V n → MvPolynomial (V n) k) with ratFunc_83
  have heq : ev k (arActA B z) P = ev k z (ev k (arActA B (aevalId p k)) P) := by
    rw [sfE]; simp only [wittEqAct, wittEqEval2]
  rw [heq]
  refine mvPolyIff_3.1 ?_
  refine MulSubgroups.mvPLeSupp _ (monotoneMvP _) (algebraMapMemMvPoly _) (fun v => -(wittVector_8 p i v : ℤ)) _ (-μ) _ ?_
    (mvPIffSupp.1 (mvPolyIff_3.2 hP))
  intro v _
  have := mvPolyChart_2 (p := p) (k := k) v.2 e i0 i v.1 v.2 le_rfl
  convert this using 2
  by_cases h : v.1 = i <;> simp [wittVector_8, h]

end WVD
end
end

/- Q.M57844 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal

namespace Count

lemma sumLeSumOfSubsetOfNonnegLogNonnegLe {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) {A B : ProjH n m → Prop}
    (h : ∀ a, A a → B a) : eNNRealLeMetric x w A ≤ eNNRealLeMetric x w B := by
  classical
  unfold eNNRealLeMetric
  refine tsum_le_tsum fun a => ?_
  by_cases ha : A a
  · simp [ha, h a ha]
  · simp [ha]

lemma equivEqZero {a b : ℝ≥0∞} (k : ℕ) (h : 2 ^ k * a ≤ 2 ^ k * b) : a ≤ b :=
  (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 h

lemma valueNeZero_59 {n m p : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x < 1) :
    eNNRealLeMetric (n := n) (m := m) x (wittVector_10 p) (fun _ => True) ≠ 0 ∧
    eNNRealLeMetric (n := n) (m := m) x (wittVector_10 p) (fun _ => True) ≠ ⊤ := by
  rw [prodEqIfTrue]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : wittVector_10 p (v.1, v.2.val) ≠ 0 := by
    simp only [wittVector_10]; exact mul_ne_zero (by omega) (pow_ne_zero _ hp.ne')
  exact (tsub_pos_of_lt (pow_lt_one₀ (by positivity) hx hw)).ne'

lemma sumEqPow_3 (n : ℕ) : ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i) = 2 ^ n := by
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  have := prodEq_9 (ι := Fin n) (fun _ => (2⁻¹ : ℝ≥0∞))
  rw [this]
  simp [ENNReal.one_sub_inv_two]

end Count

open WVD.Count in
/-- 用反证法证明与和式有关的存在性结论。 -/
theorem countA (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ p : ℕ, 0 < p → ∀ T : ℕ,
    (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
      (q : ℝ≥0∞) * (∑ i : Fin n, eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T)
        + ∑ i : Fin n, eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => (l + c) * T < a.wt (wittVector_8 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) x (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)))
      < eNNRealLeMetric (n := n) (m := m) x (wittVector_10 p) (fun _ => True) := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 8 * q * n ≤ 2 ^ b :=
    ⟨8 * q * n, (Nat.lt_two_pow_self).le⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' :=
    ⟨_, (Nat.lt_two_pow_self).le⟩
  refine ⟨b + 1 + 2 * c', fun l => ?_⟩
  obtain ⟨h, h1, h2⟩ : ∃ h : ℕ, l + b ≤ 2 * h ∧ 2 * h ≤ l + b + 1 :=
    ⟨(l + b + 1) / 2, by omega, by omega⟩
  refine ⟨4 ^ h - 1, fun p hp T hT => ?_⟩
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h4Impl : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have hT0Aux : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with ratFunc_83
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have hz0Aux : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have hz1Aux : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 hz0Aux.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) hz1Aux two_ne_zero
  have hxTAux : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, hFtImpl⟩ := valueNeZero_59 (n := n) (m := m) hp hx1
  set F := eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) with hArgEq
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := addGeMul (l := l) hp hxTAux hT i
    apply equivEqZero l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h4Impl]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T))
        = 2 ^ (l + b) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) ≤ 2 * F := by
    intro i
    have hu := mat88 (u := h + c') hp hz h4.le i
    apply equivEqZero h
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_10 p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
      (B := fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)))
        = 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h4Impl, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have t3A : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := wittVector_35 (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_18 p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0)) with hS
    have hE2Aux : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply equivEqZero (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T)) ≤ F := by
    apply equivEqZero b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have s3A : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => t3A e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [sumEqPow_3]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) s3A
  have ltTransPolyEqLt : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 hFtImpl (by norm_num)
  -- 假设相反的条件 hNeA，以下推出矛盾。
  by_contra hNeA
  push Not at hNeA
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)
        + ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd ltTransPolyEqLt (not_lt.2 this)

end WVD
end
end

/- Q.M43683 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type*} [Field K] [CharP K p] {Φ : MulSubgroups K} {τ : K}

namespace ToIZero

omit [Fact p.Prime] in
theorem wittVectorEqA_2 {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    wittVec7 p (fun j => a.coeff j) = a := by
  ext j
  simp only [wittVec7, WittVector.coeff_mk]
  split_ifs with h
  · subst h; exact ha.symm
  · rfl

end ToIZero

open ToIZero in
/-- 分情况证明 K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) 等条件。 -/
theorem wittVectorEq_27 (hΦ : Loc Φ τ) {m E : ℕ} {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0)
    (hE : ∀ i, e i + m + 1 ≤ E) {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hZImpl : AnalyticAtH Φ 0 m Z) (hZ0 : Z.coeff 0 = τ) (hS : ∀ i, AnalyticAtH Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, AnalyticAtH Φ (-(E : ℤ)) m (η i)) :
    ∃ y : V n → K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) ∧
      (∀ i j, 1 ≤ j → j ≤ m → y (i, j) ∈ Φ.F (wyA p i0 (i, j))) ∧
      ∀ i, WittVector.truncate (m + 1) (Z ^ e i * S i + η i) =
        WittVector.truncate (m + 1) (chartA p e i0 y i) := by
  classical
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  let T : WittVector p K →+* TruncatedWittVector p (m + 1) K := WittVector.truncate (m + 1)
  let t : K → WittVector p K := WittVector.teichmuller p
  have httAux : t τ * t τ⁻¹ = 1 := by
    simp only [t]; rw [← map_mul, mul_inv_cancel₀ hΦ.ne, map_one]
  set u : WittVector p K := t τ⁻¹ * Z with hu
  have hZu : Z = t τ * u := by rw [hu, ← mul_assoc, httAux, one_mul]
  have hu0 : u.coeff 0 = 1 := by
    rw [hu, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, hZ0,
      inv_mul_cancel₀ hΦ.ne]
  have hIntegerEq_2 : AnalyticAtH Φ 1 m u := by
    have := (AnalyticAtH.lamVec (p := p) (m := m) hΦ.inv).mul hZImpl
    simpa using this
  have hSpecEqFromSpec : Coeff3 Φ 0 m u := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [hu0] using Φ.one
    · refine hm ?_ (hIntegerEq_2 j hj)
      have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  have hpmAux : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
  have cofNorm : ∀ r : ℕ, T (u ^ r * u ^ ((p ^ m - 1) * r)) = 1 := by
    intro r
    rw [← pow_add, show r + (p ^ m - 1) * r = p ^ m * r by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left r (by omega))],
      pow_mul, map_pow, wittEqOne hu0, one_pow]
  have hPowEqBy_776 : ∀ r : ℕ, AnalyticAtH Φ m m (u ^ ((p ^ m - 1) * r)) := by
    intro r
    simpa using (Coeff3.pow hm hSpecEqFromSpec ((p ^ m - 1) * r)).toI hm
  set ζ : Fin n → WittVector p K := fun i => t τ⁻¹ ^ e i * u ^ ((p ^ m - 1) * e i) * η i with hζ
  have hMinimalPeriod_4 : ∀ i, AnalyticAtH Φ (-1) m (ζ i) := by
    intro i
    have h := ((AnalyticAtH.pow (AnalyticAtH.lamVec (p := p) (m := m) hΦ.inv) (e i)).mul (hPowEqBy_776 (e i))).mul (hη i)
    refine AnalyticAtH.mono hm h ?_
    have := hE i
    push_cast
    omega
  have hDotProductCommEq : ∀ i, T (t τ ^ e i * u ^ e i * ζ i) = T (η i) := by
    intro i
    have : t τ ^ e i * u ^ e i * ζ i = (t τ * t τ⁻¹) ^ e i * (u ^ e i * u ^ ((p ^ m - 1) * e i)) * η i := by
      simp only [hζ]; rw [mul_pow]; ring
    rw [this, httAux, one_pow, one_mul, map_mul, cofNorm, one_mul]
  set S' : Fin n → WittVector p K := fun i => S i + ζ i with hS'
  have hMonoEq_67 : ∀ i, AnalyticAtH Φ 0 m (S' i) := fun i => (hS i).add ((hMinimalPeriod_4 i).mono hm (by norm_num))
  set σ : Fin n → K := fun i => (S' i).coeff 0 with hσ
  have hLocEqU : ∀ i, Φ.U (σ i) := by
    intro i
    simp only [hσ, hS', WittVector.add_coeff_zero]
    refine hΦ.loc _ _ (hS0 i) ?_
    simpa using hMinimalPeriod_4 i 0 (Nat.zero_le _)
  set v : Fin n → WittVector p K := fun i => t (σ i)⁻¹ * S' i with hvAux
  have hv0Aux : ∀ i, (v i).coeff 0 = 1 := by
    intro i
    simp only [hvAux, t, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact inv_mul_cancel₀ (hLocEqU i).1
  have hSupportEqBy_2 : ∀ i, AnalyticAtH Φ 0 m (v i) := by
    intro i
    simpa using (AnalyticAtH.lamVec (p := p) (m := m) (hLocEqU i).2.2).mul (hMonoEq_67 i)
  set lam : Fin n → K := fun i => τ ^ e i * σ i with hlam
  have hmainA : ∀ i, T (Z ^ e i * S i + η i) = T (t (lam i) * u ^ e i * v i) := by
    intro i
    have h1 : t (lam i) * u ^ e i * v i = t τ ^ e i * u ^ e i * S i + t τ ^ e i * u ^ e i * ζ i := by
      have hs : t (σ i) * t (σ i)⁻¹ = 1 := by
        simp only [t]; rw [← map_mul, mul_inv_cancel₀ (hLocEqU i).1, map_one]
      have : t (lam i) = t τ ^ e i * t (σ i) := by simp only [hlam, t]; rw [map_mul, map_pow]
      rw [this]; simp only [hvAux, hS']
      linear_combination (t τ ^ e i * u ^ e i * (S i + ζ i)) * hs
    rw [h1, map_add, map_add, hDotProductCommEq, hZu, mul_pow]
  have hcop : Nat.Coprime (e i0) (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm
  set e' := e i0 ^ (Nat.totient (p ^ m) - 1) with heAux
  have hee : e i0 * e' % p ^ m = 1 % p ^ m := by
    have coeff52 : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (by omega)
    have := Nat.ModEq.pow_totient hcop
    rw [heAux, ← pow_succ', Nat.sub_add_cancel coeff52]
    exact this
  set ρ := v i0 ^ e' with hρ
  have kAux : ρ.coeff 0 = 1 := by rw [hρ, coeff24, hv0Aux, one_pow]
  set u' := u * ρ with hu'
  have hCoeffEqHu : u'.coeff 0 = 1 := by rw [hu', WittVector.mul_coeff_zero, hu0, kAux, one_mul]
  have hByEq_523 : AnalyticAtH Φ 1 m u' := by
    simpa using hIntegerEq_2.mul (AnalyticAtH.pow (hSupportEqBy_2 i0) e' : AnalyticAtH Φ (e' * 0) m ρ)
  set v' : Fin n → WittVector p K := fun i => v i * ρ ^ ((p ^ m - 1) * e i) with hv'
  have hNeZeroDistinct_2 : ∀ i, (v' i).coeff 0 = 1 := by
    intro i; rw [hv', WittVector.mul_coeff_zero, hv0Aux, coeff24, kAux, one_pow, one_mul]
  have hByEq_673 : ∀ i, AnalyticAtH Φ 0 m (v' i) := by
    intro i
    simpa using (hSupportEqBy_2 i).mul (AnalyticAtH.pow (AnalyticAtH.pow (hSupportEqBy_2 i0) e') ((p ^ m - 1) * e i))
  clear_value u' v' ρ v lam σ S' ζ u
  let y : V n → K := fun w => if w.2 = 0 then lam w.1 else
    if w.1 = i0 then u'.coeff w.2 else (v' w.1).coeff w.2
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    simp only [y, ite_eq_left rfl, hlam]
    have := Φ.mul (Φ.pow hΦ.mem (e i)) (hLocEqU i).2.1
    simpa using this
  · intro i j hj1 hjm
    have hj0 : j ≠ 0 := by omega
    simp only [y, ite_eq_right hj0, wyA]
    by_cases hi : i = i0
    · subst hi
      simp only [ite_true, true_and, ite_eq_left hj0]
      simpa using hByEq_523 j hjm
    · rw [ite_eq_right (fun h => hi h.1), ite_eq_right hi]
      simpa using hByEq_673 i j hjm
  · intro i
    have honeA : wittVec7 p (fun j => y (i0, j)) = u' := by
      rw [← wittVectorEqA_2 u' hCoeffEqHu]; ext j
      rcases j with _ | j
      · simp [wittVec7, WittVector.coeff_mk]
      · simp [wittVec7, WittVector.coeff_mk, y]
    have hy0 : y (i, 0) = lam i := by simp [y]
    rw [hmainA i]
    simp only [chartA, honeA, hy0]
    by_cases hi : i = i0
    · subst hi
      rw [ite_eq_left rfl, mul_one, hu', mul_pow, hρ, ← pow_mul, map_mul, map_mul, map_mul, map_mul,
        wittVec9 (hv0Aux i) (e' * e i), mul_comm e' (e i), hee, ← wittVec9 (hv0Aux i), pow_one]
      simp only [T, t, mul_assoc]
    · have hone' : wittVec7 p (fun j => y (i, j)) = v' i := by
        rw [← wittVectorEqA_2 (v' i) (hNeZeroDistinct_2 i)]; ext j
        rcases j with _ | j
        · simp [wittVec7, WittVector.coeff_mk]
        · simp [wittVec7, WittVector.coeff_mk, y, hi]
      rw [ite_eq_right hi, hone', hu', hv']
      have : t (lam i) * (u * ρ) ^ e i * (v i * ρ ^ ((p ^ m - 1) * e i)) =
          t (lam i) * u ^ e i * v i * (ρ ^ e i * ρ ^ ((p ^ m - 1) * e i)) := by ring
      rw [this, map_mul (WittVector.truncate (m + 1)) _ (ρ ^ e i * _), ← pow_add,
        show e i + (p ^ m - 1) * e i = p ^ m * e i by
          rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (by omega))],
        pow_mul, map_pow, wittEqOne kAux, one_pow, mul_one]

end WVD
end
end

/- Q.M63779 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal

namespace MemSupportedPoleTheory
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

def torZMod (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (wyA p i0 v : ℤ) - ∑ i, (e i : ℤ) * (finsuppStrictBd i v : ℤ)

theorem finsuppEq_78 (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (torZMod p e i0) a =
      (Finsupp.weight (wyA p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (finsuppStrictBd i) a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, torZMod, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.cast_mul]; ring

theorem torZModEq_2 (e : Fin n → ℕ) (i0 i : Fin n) : torZMod p e i0 (i, 0) = -(e i : ℤ) := by
  simp [torZMod, wyA, finsuppStrictBd]

theorem torZModEq (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (hvAux : v.2 ≠ 0) :
    torZMod p e i0 v = (wyA p i0 v : ℤ) := by
  have : ∀ i : Fin n, finsuppStrictBd i v = 0 := fun i => by
    simp only [finsuppStrictBd]; rw [ite_eq_right]; rintro rfl; exact hvAux rfl
  simp [torZMod, this]

/-- 逐点验证和式的归属条件。 -/
theorem centerInv {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : MulSubgroups K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : elim2 B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hZImpl : AnalyticAtH Φ 0 m Z) (hZ0 : Z.coeff 0 = τ) (hS : ∀ i, AnalyticAtH Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, AnalyticAtH Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (arActA (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, hyjImpl, htrAux⟩ := wittVectorEq_27 hΦ he hE hZImpl hZ0 hS hS0 hη
  rw [evalId5L hP.supp (z' := arActA (B' b) (chartA p e i0 y))
    (fun i => wittVecE7 (B' b) (z := fun i => Z ^ e i * S i + η i) htrAux i)]
  set Q := ev k (arActA (B' b) (chartA p e i0 (X : V n → MvPolynomial (V n) k))) P with hQEqAdd
  have h1 : ev k (arActA (B' b) (chartA p e i0 y)) P = aeval y Q := by
    rw [hQEqAdd, sfE]
    congr 2
    funext i
    rw [wittEqAct]
    congr 2
    funext i'
    rw [chartEq]
    simp
  rw [h1]
  have hQs : Q ∈ supported k {v : V n | v.2 ≤ m} :=
    arithmeticActionMemSupported (fun i => mvPolyMemSupported m e i0 i) (B' b) hP.supp
  refine MulSubgroups.mvPLeSupp Φ hΦ.mono hk (torZMod p e i0) y _ Q ?_ ?_
  · intro v hvAux
    have hvm : v.2 ≤ m := (mem_supported.1 hQs) hvAux
    obtain ⟨i, j⟩ := v
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [torZModEq_2]; exact hy0 i
    · rw [torZModEq e i0 (i, j) (Nat.pos_iff_ne_zero.1 hj)]
      exact hyjImpl i j hj hvm
  · intro a ha
    rw [finsuppEq_78]
    have valuationWithZero_4 := hP.pole b e i0 a ha
    have hlo : μ₁ * ∑ i, e i ≤ ∑ i, e i * Finsupp.weight (finsuppStrictBd i) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hP.lo b e i0 i a ha)
    have hSc5 : ((μ₁ * ∑ i, e i : ℕ) : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (finsuppStrictBd i) a : ℤ) := by
      exact_mod_cast hlo
    have hFinsuppEqBy_2 : (Finsupp.weight (wyA p i0) a : ℤ) ≤ ((μ₂ + 2 * T * ∑ i, e i : ℕ) : ℤ) := by
      exact_mod_cast valuationWithZero_4
    rw [Nat.cast_sub hM]
    linarith

end MemSupportedPoleTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end WVD
end
end

/- Q.M85062 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal

namespace EmbDomainInjectiveTsumSumTheory

def maxE (n m : ℕ) : Fin n × Fin (m + 1) ↪ V n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩

def supId {n m : ℕ} (a : ProjH n m) : V n →₀ ℕ :=
  Finsupp.embDomain (maxE n m) (Finsupp.equivFunOnFinite.symm a)

variable {n m : ℕ}

theorem injSup : Function.Injective (supId (n := n) (m := m)) := fun _ _ h =>
  Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective _ h)

theorem supEqMap (a : ProjH n m) (v : Fin n × Fin (m + 1)) : supId a (v.1, v.2.val) = a v :=
  (Finsupp.embDomain_apply_self (maxE n m) _ v).trans (by simp)

theorem finsuppEq_24 (w : V n → ℕ) (a : ProjH n m) : Finsupp.weight w (supId a) = a.wt w := by
  rw [Finsupp.weight_apply, supId, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp [ProjH.wt, smul_eq_mul]
  rfl

theorem strictEqVal {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : ProjH n m, supId a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact supEqMap (fun v => d (v.1, v.2.val)) (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · rw [supId, Finsupp.embDomain_of_notMem_range]
    · by_contra h
      exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
    · rintro ⟨v, hvAux⟩
      apply hj
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd hvAux
      rw [← h2]; exact Nat.le_of_lt_succ v.2.2

theorem supEqEqD {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : ProjH n m, supId a = d :=
  strictEqVal fun v hvAux => by
    rw [mem_supported] at hQ
    exact hQ (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, hvAux⟩))

theorem sumEqSingleInjEqEq (a : ProjH n m) (i : Fin n) : a.wt (finsuppStrictBd i) = a (i, 0) := by
  rw [ProjH.wt, Fintype.sum_eq_single (i, 0)]
  · simp [finsuppStrictBd]
  · intro v hvAux
    have : ((v.1, v.2.val) : V n) ≠ (i, 0) := by
      intro h; apply hvAux; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)
    simp [finsuppStrictBd, this]

theorem depEqSum (p : ℕ) (a : ProjH n m) : a.wt (dep15 p) = ∑ i, a.wt (wittVector_8 p i) := by
  simp only [ProjH.wt, dep15, wittVector_8]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

theorem monomialAux_2 {k : Type*} [CommRing k] (w : V n → ℕ) (a : ProjH n m) :
    PolyH w (a.wt w) (monomial (supId a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), finsuppEq_24]

section Poly
variable {k : Type*} [CommRing k]

def starRingEndEqPadicAlgCl (u : ProjH n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (supId a) (u a)

theorem minpolyEqAeval_2 (u : ProjH n m →₀ k) (a : ProjH n m) : AddMonoidAlgebra.coeff (starRingEndEqPadicAlgCl u) (supId a) = u a := by
  classical
  rw [starRingEndEqPadicAlgCl, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_monomial, ite_eq_right]
    exact fun h => hb (injSup h)
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

theorem valueNeZero_61 {u : ProjH n m →₀ k} (hu : u ≠ 0) : starRingEndEqPadicAlgCl u ≠ 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hu
  intro h
  apply ha
  rw [← minpolyEqAeval_2 u a, h]
  simp

theorem supportedMembership_4 (u : ProjH n m →₀ k) : starRingEndEqPadicAlgCl u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v hvAux
  obtain ⟨d, hd, hvAux⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hvAux)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), supId, Finsupp.support_embDomain,
    Finset.mem_map] at hvAux
  obtain ⟨w, _, rfl⟩ := hvAux
  exact Nat.le_of_lt_succ w.2.2

theorem addMonoidAlgebraEqSum (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : ProjH n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (starRingEndEqPadicAlgCl u)) d = u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (supId a) 1)) d := by
  rw [starRingEndEqPadicAlgCl, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : monomial (supId a) (u a) = u a • monomial (supId a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, coeff_smul, smul_eq_mul]

end Poly

section IsCMCond_2
variable (p n m l c T : ℕ)

abbrev isCMCond := Σ i : Fin n, {a : ProjH n m // a.wt (wittVector_8 p i) < l * T}
abbrev isCMCondIsCMCond := Σ i : Fin n, {a : ProjH n m // (l + c) * T < a.wt (wittVector_8 p i)}
abbrev isCMCondIsCMCond_2 := Σ (e : Fin n → ℕ) (i0 : Fin n),
  {a : ProjH n m // (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)}
abbrev IsCMCond_2 := isCMCond p n m l T ⊕ isCMCondIsCMCond p n m l c T ⊕ isCMCondIsCMCond_2 p n m l c T

def subMemL : IsCMCond_2 p n m l c T → ℕ
  | .inl x => x.2.1.wt (wittVector_10 p)
  | .inr (.inl x) => x.2.1.wt (wittVector_10 p)
  | .inr (.inr x) => x.2.2.1.wt (wittVector_18 p)

def algebraMapLeMul [Fact p.Prime] {k : Type*} [CommRing k] (BbA : Matrix (Fin n) (Fin n) (WittVector p k)) :
    IsCMCond_2 p n m l c T → ProjH n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (arActA BbA (aevalId p k)) (monomial (supId a') 1)) (supId x.2.1)
  | .inr (.inl x), a' => AddMonoidAlgebra.coeff (ev k (arActA BbA (aevalId p k)) (monomial (supId a') 1)) (supId x.2.1)
  | .inr (.inr x), a' => AddMonoidAlgebra.coeff (ev k (arActA BbA (chartA p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (supId a') 1)) (supId x.2.2.1)

theorem sumEq_233 (x : ℝ≥0∞) (w : V n → ℕ) (P : ProjH n m → Prop) :
    ∑' a : {a : ProjH n m // P a}, x ^ a.1.wt w = eNNRealLeMetric x w P := by
  rw [eNNRealLeMetric]
  exact (tsum_subtype {a | P a} (fun a => x ^ a.wt w)).trans
    (tsum_congr fun _ => rfl)

/-- 改写后证明和式的比较关系。 -/
theorem isCMCondEqSum (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × IsCMCond_2 p n m l c T, x ^ subMemL p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T)
        + ∑ i : Fin n, eNNRealLeMetric (m := m) x (wittVector_10 p) (fun a => (l + c) * T < a.wt (wittVector_8 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) x (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))) := by
  rw [tsum_prod', tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [CompleteLattice.summable.tsum_sum CompleteLattice.summable, CompleteLattice.summable.tsum_sum CompleteLattice.summable,
    ← add_assoc]
  congr 1
  · congr 1
    · rw [tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => sumEq_233 n m x (wittVector_10 p) _
    · rw [tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => sumEq_233 n m x (wittVector_10 p) _
  · rw [tsum_sigma']
    refine tsum_congr fun e => ?_
    rw [tsum_sigma', tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => sumEq_233 n m x (wittVector_18 p) _

end IsCMCond_2

section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]

theorem subMembershipBound_2 (BbA : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : IsCMCond_2 p n m l c T)
    (a' : ProjH n m) (h : algebraMapLeMul p n m l c T BbA cc a' ≠ 0) : subMemL p n m l c T cc ≤ a'.wt (wittVector_10 p) := by
  rcases cc with x | x | x
  · have := polynomialCondArith_3 BbA (monomialAux_2 (k := k) (wittVector_10 p) a') _ (mem_support_iff.2 h)
    rwa [finsuppEq_24] at this
  · have := polynomialCondArith_3 BbA (monomialAux_2 (k := k) (wittVector_10 p) a') _ (mem_support_iff.2 h)
    rwa [finsuppEq_24] at this
  · have := polynomialCondArith_4 BbA x.1 x.2.1 (monomialAux_2 (k := k) (wittVector_10 p) a') _ (mem_support_iff.2 h)
    rwa [finsuppEq_24] at this

variable {BbA : Matrix (Fin n) (Fin n) (WittVector p k)} {u : ProjH n m →₀ k}

theorem polynomialCondArith (hu : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T BbA cc a) = 0) (i : Fin n) :
    PolyH (wittVector_8 p i) ((l + c) * T) (ev k (arActA BbA (aevalId p k)) (starRingEndEqPadicAlgCl u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := supEqEqD (arithmeticActionMemSupported (aevalEqMemSupported m) BbA (supportedMembership_4 u)) hd
  rw [finsuppEq_24]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [addMonoidAlgebraEqSum]
  exact hu (.inr (.inl ⟨i, a, h⟩))

theorem insertGtMul (hu : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T BbA cc a) = 0) (i : Fin n) :
    SuppFinsupp (wittVector_8 p i) (l * T) (ev k (arActA BbA (aevalId p k)) (starRingEndEqPadicAlgCl u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := supEqEqD (arithmeticActionMemSupported (aevalEqMemSupported m) BbA (supportedMembership_4 u)) hd
  rw [finsuppEq_24]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [addMonoidAlgebraEqSum]
  exact hu (.inl ⟨i, a, h⟩)

/-- 用反证法证明关于多元多项式的断言。 -/
theorem polynomialCondArith_2 (hu : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T BbA cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    PolyH (wyA p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (arActA BbA (chartA p e i0 (X : V n → MvPolynomial (V n) k))) (starRingEndEqPadicAlgCl u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    supEqEqD (arithmeticActionMemSupported (mvPolyMemSupported m e i0) BbA (supportedMembership_4 u)) hd
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := arithmeticActionChart BbA e i0 i (insertGtMul hu i) _ hd
    rwa [finsuppEq_24, sumEqSingleInjEqEq] at this
  rw [finsuppEq_24]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [addMonoidAlgebraEqSum]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, h⟩))

end Main

end EmbDomainInjectiveTsumSumTheory

open EmbDomainInjectiveTsumSumTheory in
/-- 选取 c 使 elim2 B' m (l * T) ((l + c) * T) T P。 -/
theorem existsPrimeCharP (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, elim2 B' m (l * T) ((l + c) * T) T P := by
  classical
  obtain ⟨c, hc⟩ := countA n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := actEqY (A := ProjH n m) (C := Option (Fin q) × IsCMCond_2 p n m l c T)
    (k := k) (fun a => a.wt (wittVector_10 p)) (fun cc => subMemL p n m l c T cc.2) hx0 hx1
    (by rw [isCMCondEqSum]; simpa [eNNRealLeMetric] using hx)
    (fun cc a' => algebraMapLeMul p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => subMembershipBound_2 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨starRingEndEqPadicAlgCl u, valueNeZero_61 hu0, supportedMembership_4 u, ?_, fun b i => polynomialCondArith (hsome b) i,
    fun b e i0 i => arithmeticActionChart (B' b) e i0 i (insertGtMul (hsome b) i),
    fun b e i0 => polynomialCondArith_2 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := supEqEqD (supportedMembership_4 u) hd
  have hupAux : ∀ i, a.wt (wittVector_8 p i) ≤ (l + c) * T := fun i => by
    have := polynomialCondArith hnone i (supId a) (by rwa [arEqEval, depEqQ])
    rwa [finsuppEq_24] at this
  rw [finsuppEq_24, depEqSum]
  calc ∑ i, a.wt (wittVector_8 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hupAux i
    _ = n * ((l + c) * T) := by simp

end WVD
end
end

/- Q.M77866 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal

/-- 用归纳法证明与多元多项式有关的存在性结论。 -/
theorem constantCoeffEqZero_3 (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, LocSm2 w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → PolyH w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ PolyH w D H ∧
        ∀ τ, ConstSaturation rk τ → TopConst T τ → SuppFinsupp w s (τ P) → constantCoeff (τ H) = 0 := by
  -- 对 l 作归纳，分别处理初始情形与归纳步骤。
  induction l generalizing M with
  | zero =>
    refine ⟨0, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · simpa using PolyH.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    obtain ⟨D, hD⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ?_⟩
    obtain ⟨H, U, P₁, r, hH, hAevalEqAlgebraMap_4, hPU, hSphereMembership_3, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hPU, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at hPU; exact hP hPU
    have hN₁ := hN.actA hP hd
    have hl₁ := qMemSupp hl hP hd
    obtain ⟨Q, hPQ, polyH12, hQl, hQ⟩ := evalEqZero13 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, lastAux_6, commuteAux_56, hs'', latticeCondM, castAux_96⟩ :=
      elim hT.hValuePos_10 hT.iEqJ hP₁ hPQ hl₁ hQl hN₁ polyH12 hs' hM'
    obtain ⟨H', hHAux, hMulVecMulVecEq, hHHHs⟩ := hD hT R N' s' hR lastAux_6 commuteAux_56 hs'' latticeCondM
    refine ⟨H * H', mul_ne_zero hH hHAux, hAevalEqAlgebraMap_4.mul hMulVecMulVecEq, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hSphereMembership_3
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hPU, map_mul] at h
      have h₁ := h.aAux hU
      rw [hHHHs τ ht hc (castAux_96 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end WVD
end
end

/- P.M36453 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

section dep152
variable (K : Type) [CommRing K] (dep)

end dep152

variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

end maps

def depAux_17 (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n

def elimInr_10 {n : ℕ} (v : Fin 6 × Fin n) : inrE (depAux_17 n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [depAux_17, this]⟩

def elimInr_5 (n : ℕ) : inrE (depAux_17 n) := ⟨(6, 0), by simp [depAux_17]⟩

end APF.PPM.WCP
end
end

/- P.M28137 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem castPosOutLt : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

omit [Fact p.Prime] in
private theorem supp6 (ω : ι → ℝ) (a : ProjH dep) :
    idlEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natBd p v) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
private theorem addEq_111 (ω₁ ω₂ : ι → ℝ) (a : ProjH dep) :
    idlEqP p (fun l => ω₁ l + ω₂ l) a = idlEqP p ω₁ a + idlEqP p ω₂ a := by
  simp only [supp6, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem natBd_le_one (v : inrE dep) : natBd p v ≤ 1 := by
  rw [natBd, div_le_one (pow_pos castPosOutLt _)]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) v.2
section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : psIdl K dep}

theorem smDep_mul_smDepLt (h : Q ∈ smDep p dep K ω γ) (h' : R ∈ smDep6 p dep K ω γ') : Q * R ∈ smDep6 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := suppEqAdd ha
  exact (mLeAdd ω b c).trans_lt (add_lt_add_of_le_of_lt (depIffSupp.1 h b hb) (depIffSupp4.1 h' c hc))
variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem depIff7 {y : Pt p ι K} : Q ∈ smDep4 dep K y ω γ ↔ algIndepEqZero dep K y Q ∈ smDep7 p dep K ω γ := Iff.rfl

theorem qMemDep_10 {y : Pt p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ smDep4 dep K y ω (γ + γ')) (h' : Q ∈ smDep6 p dep K ω₂ γ') : Q ∈ smDep4 dep K y ω₁ γ := by
  refine depIff7.2 (depIffSupp5.2 fun a ha => ?_)
  have h1 : γ + γ' < idlEqP p ω a := depIffSupp5.1 (depIff7.1 h) a ha
  have h2 : idlEqP p ω₂ a < γ' := depIffSupp4.1 (depMem16 h₂ y h') a ha
  have h3 : idlEqP p ω a ≤ idlEqP p ω₁ a + idlEqP p ω₂ a := (suppLeSumLe hω a).trans_eq (addEq_111 ω₁ ω₂ a)
  linarith

end ring

section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}

variable (p dep K) in
def mvPolyIffAeval (N : ℝ) (b : Submodule K (DualCarrier p dep K N)) : Submodule K (psIdl K dep) :=
  b.dualCoannihilator.map (smDep5 p dep K N).subtype

theorem depEq_12 (M : Submodule K (psIdl K dep)) : mvPolyIffAeval p dep K N (natEqPoly p dep K N M) = M ⊓ smDep5 p dep K N := by
  rw [mvPolyIffAeval, natEqPoly, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype, inf_comm]
theorem depEq_34 (a b : Submodule K (DualCarrier p dep K N)) : mvPolyIffAeval p dep K N (a ⊔ b) = mvPolyIffAeval p dep K N a ⊓ mvPolyIffAeval p dep K N b := by
  rw [mvPolyIffAeval, Submodule.dualCoannihilator_sup_eq, Submodule.map_inf _ (smDep5 p dep K N).injective_subtype]
  rfl

private theorem dualCoannihilatorEq {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_sup_eq]
  simp only [Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem depEq_53 (a b : Submodule K (DualCarrier p dep K N)) : mvPolyIffAeval p dep K N (a ⊓ b) = mvPolyIffAeval p dep K N a ⊔ mvPolyIffAeval p dep K N b := by
  rw [mvPolyIffAeval, dualCoannihilatorEq, Submodule.map_sup]
  rfl
theorem depIff {a b : Submodule K (DualCarrier p dep K N)} : a ≤ b ↔ mvPolyIffAeval p dep K N b ≤ mvPolyIffAeval p dep K N a := by
  rw [mvPolyIffAeval, mvPolyIffAeval, Submodule.map_le_map_iff_of_injective (smDep5 p dep K N).injective_subtype,
    ← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := a.dualCoannihilator), Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq]

private theorem depAux_87 (b : Submodule K (DualCarrier p dep K N)) : Module.Finite K (mvPolyIffAeval p dep K N b) :=
  Module.Finite.map _ _

private theorem finrankEq_60 (b : Submodule K (DualCarrier p dep K N)) :
    Module.finrank K b + Module.finrank K (mvPolyIffAeval p dep K N b) = Module.finrank K (smDep5 p dep K N) := by
  rw [mvPolyIffAeval, Submodule.finrank_map_subtype_eq, Subspace.finrank_add_finrank_dualCoannihilator_eq]

theorem finrankBound_25 {a b : Submodule K (DualCarrier p dep K N)} {M : Submodule K (psIdl K dep)} (hb : M ≤ mvPolyIffAeval p dep K N b)
    (ha : Disjoint M (mvPolyIffAeval p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := depAux_87 b
  have := depAux_87 (a ⊔ b)
  have : Module.Finite K M := Submodule.finiteDimensional_of_le hb
  have hle : M ⊔ mvPolyIffAeval p dep K N (a ⊔ b) ≤ mvPolyIffAeval p dep K N b := sup_le hb (depIff.1 le_sup_right)
  have hdis : M ⊓ mvPolyIffAeval p dep K N (a ⊔ b) = ⊥ := (ha.mono_right (depIff.1 le_sup_left)).eq_bot
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (mvPolyIffAeval p dep K N (a ⊔ b))
  rw [hdis, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := finrankEq_60 b
  have h4 := finrankEq_60 (a ⊔ b)
  omega

private theorem depIff_6 [DecidableEq ι] (γ : ℝ) : ∃ (w : inrE dep → ℕ) (s : ℕ),
    ∀ Q : psIdl K dep, Q ∈ smDep7 p dep K 1 γ ↔ WVD.SuppFinsupp w s Q := by
  have := Fintype.ofFinite ι
  let n := Finset.univ.sup dep
  have hn : ∀ l, dep l ≤ n := fun l => Finset.le_sup (Finset.mem_univ l)
  have honeA : valLtOne2 (Finset.univ : Finset ι) = 1 := funext fun l => ite_eq_left (Finset.mem_univ l)
  refine ⟨dep3 p n Finset.univ, (⌊γ * (p : ℝ) ^ n / p⌋ + 1).toNat, fun Q => ?_⟩
  refine forall₂_congr fun a _ => ?_
  have hw := finsuppEqPow (p := p) hn Finset.univ a
  rw [honeA] at hw
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ castPosOutLt, hw,
    mul_lt_mul_iff_left₀ (pow_pos castPosOutLt n)]
  rfl

theorem qMemDep_7 [DecidableEq ι] {y : Pt p ι K} {F Q : psIdl K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ smDep4 dep K y 1 γ) : Q ∈ smDep4 dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := depIff_6 (p := p) (dep := dep) (K := K) γ
  rw [depIff7, hw] at h ⊢
  rw [map_mul] at h
  refine h.aAux ?_
  have hc : constantCoeff (algIndepEqZero dep K y F) = ev K dep y F := by
    rw [constantCoeff_eq, dep14, depEqOne, one_apply_eq_self]
  rwa [hc]
end field

end APF.PPM.WCP
end
end

/- P.M90144 -/
section
noncomputable section
namespace APF.PPM.WCP.XNeZeroWt
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem mvPolyEq_32 {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : Pt p (Fin d) S)
    (Q : psIdl K (fun _ : Fin d => m + 1)) :
    WVD.ev K z (rename (fun v : inrE (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q := by
  rw [WVD.ev, aeval_rename]
  rfl

theorem elimInrIffLab {d : ℕ} {P : MvPolynomial (WVD.V d) K} (hP : P ∈ supported K {v : WVD.V d | v.2 ≤ m}) :
    ∃ Q : psIdl K (fun _ : Fin d => m + 1), rename (fun v : inrE (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v hvAux => ?_
  have hvm : v.2 ≤ m := mem_supported.1 hP hvAux
  exact ⟨⟨v, Nat.lt_succ_of_le hvm⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type} {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)}
  {μ₁ μ₂ T : ℕ}

/-- 分情况证明关于多项式的断言。 -/
theorem polynomialDvdArithAction_2 {P : MvPolynomial (WVD.V 2) K} (hP : WVD.elim2 B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣ WVD.ev K (WVD.arActA (B' b) ![u ^ e * u', l] + ε) P := by
  -- 按条件 hM 是否成立分支。
  by_cases hM : μ₂ + 2 * T * e ≤ μ₁ * e
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, aevalEqEvalEval, hunit, hdvd⟩ := WVD.algebraMapMemPoly (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact aevalEqEvalEval _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have hWcImpl : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have dependsOnAux_14 : ∀ a, WVD.AnalyticAtH Φ 0 m (W a) := fun a j _ => by rw [hWcImpl, zero_mul]; exact aevalEqEvalEval _
  have hsum : ∑ i, (![e, 0] : Fin 2 → ℕ) i = e := by simp
  have hptAux : (fun i => W ((WVD.arActA (B' b) ![u ^ e * u', l] + ε) i)) = WVD.arActA (B' b)
      (fun i => W u ^ (![e, 0] : Fin 2 → ℕ) i * ![W u', W l] i + WVD.arActA B (fun i => W (ε i)) i) := by
    rw [WVD.arAct5, WVD.arAct4, hB, WVD.arEqEval]
    funext i
    rw [Pi.add_apply, map_add, hW, WVD.wittEqAct]
    congr 2
    funext i
    fin_cases i <;> simp
  have key := WVD.MemSupportedPoleTheory.centerInv (Z := W u) (S := ![W u', W l]) (η := WVD.arActA B fun i => W (ε i)) hΦ hk hP b
    (e := ![e, 0]) (i0 := 0) he (E := e + m + 1) (fun i => by fin_cases i <;> simp) (dependsOnAux_14 u) (by rw [hWcImpl, hu])
    (fun i => by fin_cases i <;> exact dependsOnAux_14 _)
    (fun i => by
      fin_cases i
      · exact hunit _ hu'
      · exact hunit _ hl)
    (fun i => WVD.AnalyticAtH.arActA hk B (fun i j _ => ?_) i) (by rwa [hsum])
  · rw [hsum, ← hptAux] at key
    have := WVD.sfE φ (WVD.arActA (B' b) ![u ^ e * u', l] + ε) P
    rw [← this] at key
    exact key
  · obtain ⟨c, hc⟩ := hε i j
    rw [hWcImpl, hc, map_mul, map_pow]
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (aevalEqEvalEval c)
    convert h using 2
    push_cast; ring

/-- 分情况证明关于多项式的断言。 -/
theorem polynomialDvdArithAction [Infinite k] {Q : psIdl K (fun _ : Fin 2 => m + 1)}
    (hP : WVD.elim2 B' m μ₁ μ₂ T (rename (fun v : inrE (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : ProjH (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (WVD.arActA (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  set x : Pt p (Fin 2) k[X] := WVD.arActA (B' b) ![u ^ e * u', l] with hx
  set w : inrE (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2 with hw
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp [hw, wt, Finsupp.weight_apply, Finsupp.mul_sum, mul_left_comm]
  rw [← hwt]
  have hG : ev K _ x (D p K I Q) =
      (MvPolynomial.map (ev K (fun _ : Fin 2 => m + 1) x).toRingHom (isRelBind p _ K Q)).coeff I := by
    rw [coeff_map, pderiv2]; rfl
  rw [hG]
  refine WVD.finsuppDvdCoeff w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : Pt p (Fin 2) k[X] := fun i => WittVector.mk p fun j =>
    if h : j < m + 1 then Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have hValEqValUnit : ∀ v : inrE (fun _ : Fin 2 => m + 1),
      (ε v.1.1).coeff v.1.2 = Polynomial.X ^ w v * Polynomial.C (ξ v) := fun v => by
    rw [hε, WittVector.coeff_mk, dite_eq_left v.2]
    rfl
  have hdvd := polynomialDvdArithAction_2 hP b hB he hu hu' hl (ε := ε) fun i j => by
    rw [hε, WittVector.coeff_mk]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  rw [mvPolyEq_32, eval10 x ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  congr 1
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_congr rfl fun v _ => by rw [hValEqValUnit]

end APF.PPM.WCP.XNeZeroWt
end
end

/- P.M62172 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section comm
variable {A : Type} [CommRing A] {T : psIdl A dep}

end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : ProjH dep →₀ E}

theorem powMemSubmod_3 (I : ProjH dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : ProjH dep, domDeg p J = k • domDeg p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by funext l; simp [domDeg], by rw [pow_zero, depEqOne]⟩
  | succ k ih =>
    rw [pow_succ]
    refine EndFunc.monoSm (s' := {D p K I}) ?_ ih (Submodule.subset_span rfl)
    rintro _ ⟨J, hJA, rfl⟩ _ rfl
    rw [mulEqDep]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    rw [succ_nsmul, ← hJA]
    simpa using hL

end APF.PPM.WCP
end
end

/- P.M81211 -/
section
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {natural37 : κ → ℕ} {K : Type} [CommRing K]

variable {φ : κ → ι} (h : ∀ k, natural37 k = dep (φ k))

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}

theorem qMemSubmodDep_10 {v : inrE dep} {k : ℕ} (hQ : X v ^ k * Q ∈ smDep6 p dep K ω γ) :
    Q ∈ smDep6 p dep K ω (γ - k * (ω v.1.1 * natBd p v)) := by
  refine depIffSupp4.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := depIffSupp4.1 hQ _ hm
  rw [mLeAdd, finsuppEqMul] at this
  linarith

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

theorem monotoneDep_2 (y : Pt p ι K) : Monotone (dep10 dep K n T y).F :=
  fun _ _ hx _ hQ => WVD.monotoneMvP (R := K) (fun v : inrE dep => -(dep3 p n T v : ℤ)) hx hQ

theorem algebraMapMemDep_2 (y : Pt p ι K) (c : K) : algebraMap K (psIdl K dep) c ∈ (dep10 dep K n T y).F 0 := by
  show algIndepEqZero dep K y (algebraMap K (psIdl K dep) c) ∈ (WVD.mvP14 K fun v : inrE dep => -(dep3 p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact WVD.mvPMem _ c

theorem depDep7 (hn : ∀ l, dep l ≤ n) {y : Pt p ι K} {s : ℕ} (hQ : Q ∈ (dep10 dep K n T y).F (-s)) :
    algIndepEqZero dep K y Q ∈ smDep3 p dep K (valLtOne2 T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine depIffSupp3.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (dep3 p n T) a := WVD.mvPolyIff_3.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (dep3 p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← finsuppEqPow hn]
  gcongr

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

omit [Fintype ι] in
theorem depMemSubmodDep_5 (hn : ∀ l, dep l ≤ m + 1) {y : Pt p ι K} {η : Pt p κ (psIdl K dep)}
    (hη : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (η l)) (I : ProjH fun _ : κ => m + 1) :
    algIndepEqZero dep K y (ev K _ η (monomial I 1)) ∈ smDep3 p dep K (valLtOne2 T) (idlEqP p 1 I) := by
  classical
  rw [sum14]
  refine depDep7 hn (depMem7 _ (monotoneDep_2 y) (algebraMapMemDep_2 y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp

end APF.PPM.WCP.SigDep
end
end

/- P.M19792 -/
section
noncomputable section
namespace APF.PPM.WCP.ArFm
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

variable {K : Type} [Field K]

/-- 用反证法证明与积有关的存在性结论。 -/
theorem normLePow (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : psIdl K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ smDep p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ smDep4 _ K (wittVec2 p K ω) 1 θ) → Q = 0 := by
  obtain ⟨D, hD⟩ := WVD.constantCoeffEqZero_3 (n * d) M
  refine ⟨D, fun p _ hAdjoinMembership K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra hAevalGtElim
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hNsImpl : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hAevalEqAlgebraMap_4, hPeriodicEq_2⟩ := hD (WVD.dep37 (p := p) (n := d) (k := K)) (rename polyMvP3 Q) _ _
    (fun h => hAevalGtElim (rename_injective polyMvP3 injInr3 (by simpa using h))) (renameMemSupp Q) (renameA hQ)
    (Nat.succ_pos _) hNsImpl
  obtain ⟨H₀, rfl, hdegAux⟩ := WVD.LeNeZeroRenameEq.renameEqDeg hAdjoinMembership hAevalEqAlgebraMap_4
  refine hH ?_
  rw [gEqZero3 hAdjoinMembership hdegAux fun ω h => ?_, map_zero]
  have h2 := hPeriodicEq_2 (WVD.trans (wittVec2 p K ω)) (WVD.suppToSubr _) (WVD.shiftGt4 _) (by
    rw [rename4]
    exact rename2 hθ (hω ω h))
  rw [WVD.constCoeff3, WVD.ev, aeval_rename] at h2
  simpa [Function.comp_def, wittVecE8, aeval_eq_eval] using h2

end APF.PPM.WCP.ArFm
end
end

/- P.M66337 -/
section
noncomputable section
namespace APF.PPM.WCP.BinDeg3

variable {σ : Type} {w : σ → ℝ}

theorem logNonneg5 (hw : ∀ v, 0 < w v) (a : σ →₀ ℕ) : 0 ≤ Finsupp.weight w a := by
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _

variable [Finite σ]

/-- 以 (T + ∑ v ∈ s, w v) ^ s.card 为上界。 -/
theorem weightedPointsUpperBound (hw : ∀ v, 0 < w v) (s : Finset σ) : ∀ T : ℝ, 0 ≤ T →
    (s.card.factorial * ∏ v ∈ s, w v) * (pts w s (· ≤ T)).ncard ≤ (T + ∑ v ∈ s, w v) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [pts4 (w := w) (P := (· ≤ T)) hT]
  | insert v s hvAux ih =>
    have hv0Aux := hw v
    have hS : 0 ≤ ∑ u ∈ s, w u := Finset.sum_nonneg fun u _ => (hw u).le
    rw [Finset.card_insert_of_notMem hvAux, Finset.prod_insert hvAux, Finset.sum_insert hvAux, Nat.factorial_succ]
    refine submFgIffFinDim hv0Aux fun T hrec hT => ?_
    rw [pts5 hw hvAux (T := T) fun _ hx => hx]
    simp only [← le_sub_iff_add_le]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0 : ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂ : (((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ u ∈ s, w u)) *
        (pts w (insert v s) (· ≤ T - w v)).ncard ≤ (T + ∑ u ∈ s, w u) ^ (s.card + 1) := by
      rcases le_or_gt 0 (T - w v) with h | h
      · exact (hrec h h).trans_eq (by congr 1; ring)
      · have : pts w (insert v s) (· ≤ T - w v) = ∅ :=
          Set.eq_empty_of_forall_notMem fun a ha => absurd ((logNonneg5 hw a).trans ha.2) h.not_ge
        rw [this, Set.ncard_empty, Nat.cast_zero, mul_zero]
        positivity
    have h₃ := pow_add_mul_le_add_pow (add_nonneg hT hS) (b := w v) (by positivity) (s.card + 1)
    rw [Nat.add_sub_cancel, add_assoc, add_comm _ (w v)] at h₃
    push_cast at h₂ h₃ ⊢
    linarith

end APF.PPM.WCP.BinDeg3
end
end

/- P.M19582 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

theorem finsuppLeCard (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := BinDeg3.weightedPointsUpperBound hw Finset.univ T hT
  rw [BinDeg3.ptsEqFinsupp, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
private theorem depE72 (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : ProjH dep | P (idlEqP p ω a) (idlEqP p ω' a)}.ncard = {a : ProjH dep | P (finsuppWt p ω a) (finsuppWt p ω' a)}.ncard := by
  have hinv : ∀ a : ProjH dep, (a.mapDomain evalEqZero8).mapDomain evalEqZero8 = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (evalEqZero8 ∘ evalEqZero8 : inrE dep → inrE dep) = id from funext vE10, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain evalEqZero8) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, mapDom2] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain evalEqZero8, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← mapDom2, hinv] using hb

private theorem rkEqNcard2 {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

private theorem finsuppUnion {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) :=
  Submodule.ext fun _ => Set.subset_inter_iff.symm

omit [DecidableEq ι] in
private theorem depStrictBd (N : ℝ) : {a : ProjH dep | idlEqP p 1 a < N}.Finite :=
  (depBd4 (p := p) N).subset fun a (ha : idlEqP p 1 a < N) => ha.le

omit [DecidableEq ι] in
private theorem finrankEq_43 (N : ℝ) (M : Submodule K (psIdl K dep)) :
    Module.finrank K ↥(smDep5 p dep K N ⊓ M) + Module.finrank K (natEqPoly p dep K N M) = Module.finrank K (smDep5 p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

omit [DecidableEq ι] in
private theorem finrankEqDep_5 {N : ℝ} {M : Submodule K (psIdl K dep)} {s : Set (ProjH dep)}
    (h : Module.finrank K ↥(smDep5 p dep K N ⊓ M) = Module.finrank K ↥(smDep5 p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (natEqPoly p dep K N M) = ({a : ProjH dep | idlEqP p 1 a < N} \ s).ncard := by
  have h₁ := finrankEq_43 (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (depStrictBd (p := p) (dep := dep) N)
  have h₃ : smDep5 p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : ProjH dep | idlEqP p 1 a < N} ∩ s) :=
    finsuppUnion _ _
  have h₄ : Module.finrank K (smDep5 p dep K N) = {a : ProjH dep | idlEqP p 1 a < N}.ncard := rkEqNcard2 _
  rw [h, h₃, h₄, rkEqNcard2] at h₁
  omega

private theorem finrankEq_50 {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  have h : (U ⊓ M.comap f).map f = U ⊓ M := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hf x h₁, h₂⟩
    · rintro x ⟨h₁, h₂⟩
      exact ⟨g x, ⟨hg x h₁, show f (g x) ∈ M from (hfg x).symm ▸ h₂⟩, hfg x⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective f (Function.LeftInverse.injective hgf) _).finrank_eq

private theorem finrankEq_35 (N : ℝ) (y : Pt p ι K) (M : Submodule K (psIdl K dep)) :
    Module.finrank K ↥(smDep5 p dep K N ⊓ M.comap (algIndepEqZero dep K y).toLinearMap) = Module.finrank K ↥(smDep5 p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : Pt p ι K), z + z' = 0 → ∀ Q, algIndepEqZero dep K z (algIndepEqZero dep K z' Q) = Q := fun z z' h Q => by
    rw [← trdeg2, h, depEqHom, AlgHom.id_apply]
  exact finrankEq_50 (f := (algIndepEqZero dep K y).toLinearMap)
    (U := smDep5 p dep K N) (g := (algIndepEqZero dep K (-y)).toLinearMap) (hinv _ _ (add_neg_cancel y))
    (hinv _ _ (neg_add_cancel y)) (fun _ => depMem16 (ω := 1) (γ := N) (fun _ => zero_le_one) y)
    (fun _ => depMem16 (ω := 1) (γ := N) (fun _ => zero_le_one) (-y)) M

theorem finrankEqDep (N : ℝ) (y : Pt p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (natEqPoly p dep K N (smDep4 dep K y ω θ)) =
      {a : ProjH dep | finsuppWt p 1 a < N ∧ finsuppWt p ω a ≤ θ}.ncard := by
  refine (finrankEqDep_5 (s := {a | θ < idlEqP p ω a}) (finrankEq_35 N y _)).trans ?_
  rw [← depE72 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp

theorem finrankEqDep_3 (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (natEqPoly p dep K N (smDep6 p dep K τ γ)) =
      {a : ProjH dep | finsuppWt p 1 a < N ∧ γ ≤ finsuppWt p τ a}.ncard := by
  refine (finrankEqDep_5 (s := {a | idlEqP p τ a < γ}) rfl).trans ?_
  rw [← depE72 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp

/-- 以 Module.finrank K (smDep6 p dep K 1 (θ * N)) 为上界。 -/
theorem cardLeFinrank_2 {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (inrE dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (inrE dep) * Module.finrank K (DualCarrier p dep K N) ≤
      Module.finrank K (smDep6 p dep K 1 (θ * N)) := by
  let w : inrE dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * natBd p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (valPos16 v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (natBd_le_one v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : ProjH dep | idlEqP p 1 a < N}.ncard : ℝ) ≤
      (2 * N) ^ Fintype.card (inrE dep) / ((Fintype.card (inrE dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : ProjH dep | idlEqP p 1 a < N}.ncard ≤ {a : ProjH dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : idlEqP p 1 a < N) => ha.le) (finsuppBd2 hw N)
    refine (Nat.cast_le.mpr h₁).trans ((finsuppLeCard hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, rkEqDep4, rkEqDep4]
  refine le_trans ?_ (cardLeFinsupp hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

end APF.PPM.WCP
end
end
