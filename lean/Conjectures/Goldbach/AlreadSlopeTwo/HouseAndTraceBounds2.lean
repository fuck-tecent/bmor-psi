import Conjectures.Goldbach.AlreadSlopeTwo.FieldInequality
import Conjectures.Goldbach.AlreadSlopeTwo.WittExponentials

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

/-! 由各个共轭绝对值的上界估计代数整数的迹，并控制整系数关系中的变量。 -/

section -- P.M75604
noncomputable section
namespace Arithmetic.AllDegreesForm.TraceMulEqOneCommOfEquivTheory
open NumberField Module MvPolynomial
section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 给出 univImage_2 的逐点定义。 -/ def univImage_2 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  Finset.univ.image fun f : Fin r → Fin (k + 1) => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
/-- 利用外延性证明 μ ∈ univImage_2 r k。 -/ lemma univImageMembership {k : ℕ} {μ : Fin r →₀ ℕ} (h : ∀ i, μ i ≤ k) : μ ∈ univImage_2 r k := by
  refine Finset.mem_image.2 ⟨fun i => ⟨μ i, Nat.lt_succ_of_le (h i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp
/-- 逐步推得 (univImage_2 r k).card ≤ (k + 1) ^ r。 -/ lemma univImageLePow (k : ℕ) : (univImage_2 r k).card ≤ (k + 1) ^ r := by
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ]
/-- 改写后证明 μ.degree = ∑ i, μ i。 -/ lemma finsuppEqSum_3 (μ : Fin r →₀ ℕ) : μ.degree = ∑ i, μ i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)
/-- 化简后得到 house (0 : F) = 0。 -/ private lemma houseEqZero_5 : house (0 : F) = 0 := by simp [house]
/-- 化简后得到 house (1 : F) = 1。 -/ private lemma houseEqOne_4 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
/-- 求出 supportHouse_3 ℓ η 的等价表达式。 -/ private lemma houseEq_4 (ℓ : ℝ) {η : MvPolynomial (Fin r) F} {S : Finset (Fin r →₀ ℕ)}
    (h : η.support ⊆ S) : supportHouse_3 ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold supportHouse_3
  refine Finset.sum_subset h (fun μ _ hμ => ?_)
  rw [notMem_support_iff.mp hμ, houseEqZero_5, zero_mul]
/-- 证明 supportHouse_3 ℓ η 非负。 -/ lemma valueNonneg_41 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ supportHouse_3 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le
/-- 以 supportHouse_3 ℓ η 为上界。 -/ lemma houseBound_5 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (μ : Fin r →₀ ℕ) :
    house (η.coeff μ) * Real.exp (ℓ * μ.degree) ≤ supportHouse_3 ℓ η := by
  by_cases hμ : μ ∈ η.support
  · exact Finset.single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hμ
  · rw [notMem_support_iff.mp hμ, houseEqZero_5, zero_mul]
    exact valueNonneg_41 ℓ η
/-- 给出 supportHouse_3 ℓ (η + η') 的上界。 -/ lemma addBound_36 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η + η') ≤ supportHouse_3 ℓ η + supportHouse_3 ℓ η' := by
  classical
  rw [houseEq_4 ℓ (support_add (p := η) (q := η')), houseEq_4 ℓ (Finset.subset_union_left (s₁ := η.support) (s₂ := η'.support)),
    houseEq_4 ℓ (Finset.subset_union_right (s₁ := η.support) (s₂ := η'.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (η + η').coeff μ = η.coeff μ + η'.coeff μ from by simp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
/-- 求出 supportHouse_3 ℓ (-η) 的等价表达式。 -/ lemma unfoldSupportNegEq (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : supportHouse_3 ℓ (-η) = supportHouse_3 ℓ η := by
  unfold supportHouse_3
  rw [support_neg]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [coeff_neg]
  congr 1
  simp [house]
/-- 给出 supportHouse_3 ℓ (η - η') 的上界。 -/ lemma subLeAdd_2 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η - η') ≤ supportHouse_3 ℓ η + supportHouse_3 ℓ η' := by
  rw [sub_eq_add_neg, ← unfoldSupportNegEq ℓ η']
  exact addBound_36 ℓ η (-η')
/-- 化简后得到多元多项式的等式。 -/ private lemma supportHouseEqZero (ℓ : ℝ) : supportHouse_3 ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [supportHouse_3]
/-- 给出 supportHouse_3 ℓ (∑ i ∈ S, f i) 的上界。 -/ lemma sumBound_13 (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, supportHouse_3 ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [supportHouseEqZero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (addBound_36 ℓ _ _).trans (add_le_add le_rfl ih)
/-- 给出 supportHouse_3 ℓ (monomial μ x) 的上界。 -/ lemma monomialLeHouse (ℓ : ℝ) (μ : Fin r →₀ ℕ) (x : F) :
    supportHouse_3 ℓ (monomial μ x) ≤ house x * Real.exp (ℓ * μ.degree) := by
  classical
  rw [houseEq_4 ℓ (support_monomial_subset (s := μ) (a := x)), Finset.sum_singleton, coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
/-- 以 house x 为上界。 -/ lemma mvPolyLeHouse (ℓ : ℝ) (x : F) : supportHouse_3 ℓ (C x : MvPolynomial (Fin r) F) ≤ house x := by
  rw [C_apply]
  refine (monomialLeHouse ℓ 0 x).trans ?_
  simp
/-- 以 1 为上界。 -/ lemma mvPolyLeOne_3 (ℓ : ℝ) : supportHouse_3 ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  have := mvPolyLeHouse (r := r) ℓ (1 : F)
  rw [houseEqOne_4] at this
  simpa using this
/-- 以 Real.exp ℓ 为上界。 -/ lemma supportHouseLeExp_2 (ℓ : ℝ) (i : Fin r) : supportHouse_3 ℓ (X i : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
  have := monomialLeHouse (r := r) ℓ (Finsupp.single i 1) (1 : F)
  rw [houseEqOne_4, one_mul] at this
  simpa [X, Finsupp.degree_single] using this
/-- 给出 supportHouse_3 ℓ (η * η') 的上界。 -/ lemma mulBoundAux_10 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η * η') ≤ supportHouse_3 ℓ η * supportHouse_3 ℓ η' := by
  classical
  have h : η * η' = ∑ a ∈ η.support, ∑ b ∈ η'.support, monomial (a + b) (η.coeff a * η'.coeff b)
      := by
    conv_lhs => rw [as_sum η, as_sum η']
    rw [Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [h]
  refine (sumBound_13 ℓ _ _).trans ?_
  unfold supportHouse_3
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (monomialLeHouse ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  have h1 := house_mul_le (η.coeff a) (η'.coeff b)
  have h2 := Real.exp_pos (ℓ * a.degree)
  have h3 := Real.exp_pos (ℓ * b.degree)
  calc house (η.coeff a * η'.coeff b) * (Real.exp (ℓ * a.degree) * Real.exp (ℓ * b.degree))
      ≤ house (η.coeff a) * house (η'.coeff b) * (Real.exp (ℓ * a.degree) * Real.exp (ℓ * b.degree)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring
/-- 给出 supportHouse_3 ℓ (η ^ k) 的上界。 -/ lemma powBoundAux_62 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (k : ℕ) :
    supportHouse_3 ℓ (η ^ k) ≤ supportHouse_3 ℓ η ^ k := by
  induction k with
  | zero => simpa using mvPolyLeOne_3 (F := F) (r := r) ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundAux_10 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (valueNonneg_41 ℓ η))
/-- 给出 supportHouse_3 ℓ (C x * η) 的上界。 -/ lemma supportHouseLeHouse (ℓ : ℝ) (x : F) (η : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (C x * η) ≤ house x * supportHouse_3 ℓ η :=
  (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_right (mvPolyLeHouse ℓ x) (valueNonneg_41 ℓ η))
/-- 以 (k + 1) ^ r * B 为上界。 -/ lemma supportHouseLePow_2 (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) (hP : DegreeOfCoeffCond ℓ k P
    B) : supportHouse_3 ℓ (map (Int.castRingHom F) P) ≤ (k + 1) ^ r * B := by
  classical
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hP.2 0)
  have hsub : (map (Int.castRingHom F) P).support ⊆ univImage_2 r k := by
    intro μ hμ
    have hμ' : μ ∈ P.support := support_map_subset _ _ hμ
    exact univImageMembership fun i => (monomial_le_degreeOf i hμ').trans (hP.1 i)
  rw [houseEq_4 ℓ hsub]
  calc ∑ μ ∈ univImage_2 r k, house ((map (Int.castRingHom F) P).coeff μ) * Real.exp (ℓ * μ.degree)
      ≤ ∑ _μ ∈ univImage_2 r k, B := Finset.sum_le_sum fun μ _ => by
        rw [coeff_map, eq_intCast, house_intCast]
        simpa [Int.cast_abs] using hP.2 μ
    _ = (univImage_2 r k).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k + 1) ^ r * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast univImageLePow k
/-- 给出 supportHouse_3 ℓ (∏ i ∈ S, f i) 的上界。 -/ lemma prodBound_2 (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∏ i ∈ S, f i) ≤ ∏ i ∈ S, supportHouse_3 ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using mvPolyLeOne_3 (F := F) (r := r) ℓ
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mulBoundAux_10 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (valueNonneg_41 ℓ _))
/-- 给出 supportHouse_3 ℓ (aeval g R) 的上界。 -/ lemma aevalLeSupport_2 (ℓ : ℝ) (R : MvPolynomial (Fin r) F) (g : Fin r → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (aeval g R) ≤ ∑ ν ∈ R.support, house (R.coeff ν) * ∏ i, supportHouse_3 ℓ (g i) ^ ν i := by
  classical
  conv_lhs => rw [as_sum R]
  rw [map_sum]
  refine (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  refine (supportHouseLeHouse ℓ _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
  refine (prodBound_2 ℓ _ _).trans (Finset.prod_le_prod₀ (fun i _ => valueNonneg_41 ℓ _)
    (fun i _ => powBoundAux_62 ℓ _ _))
end Norm
section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}
/-- 用和式定义 icoAux_7。 -/ def icoAux_7 (m : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.Ico m (2 * m), x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : R)
/-- 化简后得到 (0 : MvPolynomial (Fin r) R).coeff μ = 0。 -/ private lemma mvPolyEqZero_18 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
    simp
/-- 化简后得到 (f + g).coeff μ = f.coeff μ + g.coeff μ。 -/ private lemma coeffEq_70 (μ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff μ = f.coeff μ + g.coeff μ := by simp
/-- 化简后得到 φ (icoAux_7 m x) = icoAux_7 m (φ x)。 -/ lemma icoEq {S : Type} [CommRing S] (φ : R →+* S) (m : ℕ) (x : R) :
    φ (icoAux_7 m x) = icoAux_7 m (φ x) := by
  simp [icoAux_7, map_sum, map_mul, map_pow, map_sub, map_one, map_natCast]
/-- 分情况证明 DegreeCoeffCond (a + b) (f * g) 0。 -/
lemma coeffMulSumEqZero {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond a f 0) (hg : DegreeCoeffCond b g
    0) : DegreeCoeffCond (a + b) (f * g) 0 := by
  classical
  intro μ hμ
  rw [coeff_mul, mvPolyEqZero_18]
  apply Finset.sum_eq_zero
  intro x hx
  have hx' : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hd : x.1.degree + x.2.degree = μ.degree := by rw [← hx', map_add]
  by_cases h1 : x.1.degree < a
  · rw [hf x.1 h1, mvPolyEqZero_18, zero_mul]
  · have h2 : x.2.degree < b := by omega
    rw [hg x.2 h2, mvPolyEqZero_18,         mul_zero]
/-- 化简后得到 DegreeCoeffCond a (f * g) 0。 -/ private lemma absurdNotLtZero_2 {a : ℕ} {f : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond a f 0)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCond a (f * g) 0 := by
  have h0 : DegreeCoeffCond 0 g 0 := fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  simpa using coeffMulSumEqZero hf h0
/-- 改写后证明 DegreeCoeffCond a (∑ i ∈ S, f i) 0。 -/ private lemma sumMembership_44 {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (hf : ∀ i ∈ S, DegreeCoeffCond a (f i) 0) : DegreeCoeffCond a (∑ i ∈ S, f i) 0 := by
  intro μ hμ
  rw [coeff_sum, mvPolyEqZero_18]
  exact Finset.sum_eq_zero fun i hi => by rw [hf i hi μ hμ, mvPolyEqZero_18]
/-- 用归纳法证明 DegreeCoeffCond k (f ^ k) 0。 -/ lemma degreeFinsupp_2 {f : MvPolynomial (Fin r) R} (hf : constantCoeff f = 0) (k : ℕ) : DegreeCoeffCond k (f
    ^ k) 0 := by
  have h1 : DegreeCoeffCond 1 f 0 := by
    intro μ hμ
    have : μ.degree = 0 := by omega
    rw [(Finsupp.degree_eq_zero_iff μ).mp this, ← constantCoeff_eq, hf, mvPolyEqZero_18]
  induction k with
  | zero => exact fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  | succ k ih => rw [pow_succ]; exact coeffMulSumEqZero ih h1
/-- 改写后证明 DegreeCoeffCond m (icoAux_7 m x * g) 0。 -/ lemma icoAux_5 (m : ℕ) {x : MvPolynomial (Fin r) R} (hx : constantCoeff x = 0)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCond m (icoAux_7 m x * g) 0 := by
  rw [icoAux_7, Finset.sum_mul]
  apply sumMembership_44
  intro k hk
  have hmkAux : m ≤ k := (Finset.mem_Ico.mp hk).1
  have hpowA : x ^ k = x ^ m * x ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hmkAux]
  rw [hpowA]
  have : x ^ m * x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial
      (Fin r) R) * g = x ^ m * (x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin
          r) R) * g) := by
    ring
  rw [this]
  exact absurdNotLtZero_2 (degreeFinsupp_2 hx m) _
/-- 借助整数运算证明 DegreeCoeffCond m (icoAux_7 m x * g) g。 -/ lemma icoAux_8 (m : ℕ) (hm : 1 ≤ m) {x : MvPolynomial (Fin r) R} (hx :
    constantCoeff x = 1)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCond m (icoAux_7 m x * g) g := by
  have hsplit : (1 : MvPolynomial (Fin r) R) = ∑ k ∈ Finset.range m, x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) +
      icoAux_7 m x := by
    have h := add_pow x (1 - x) (2 * m - 1)
    rw [add_sub_cancel, one_pow, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)] at h
    rw [icoAux_7, Finset.sum_range_add_sum_Ico
      (fun k => x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R))
      (by omega : m ≤ 2 * m)]
    exact h
  have hy : constantCoeff (1 - x) = 0 := by rw [map_sub, map_one, hx, sub_self]
  have hlowAux : DegreeCoeffCond m ((∑ k ∈ Finset.range m, x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g) 0
          := by
    rw [Finset.sum_mul]
    apply sumMembership_44
    intro k hk
    have hk' : k < m := Finset.mem_range.mp hk
    have hpowA : (1 - x) ^ (2 * m - 1 - k) = (1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpowA]
    have : x ^ k * ((1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m)) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g = (1 - x) ^ m * (x ^ k *
        (1 - x) ^ (2 * m - 1 - k - m) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g) := by
            ring
    rw [this]
    exact absurdNotLtZero_2 (degreeFinsupp_2 hy m) _
  intro μ hμ
  have h := hlowAux μ hμ
  have hg : g = (∑ k ∈ Finset.range m, x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g + icoAux_7 m x * g := by
    rw [← add_mul, ← hsplit, one_mul]
  conv_rhs => rw [hg]
  rw [coeffEq_70, h, mvPolyEqZero_18, zero_add]
/-- 用归纳法证明左端表达式等于 eval p f。 -/ lemma powerSeriesEqEval (p : Fin r → R) (f : MvPolynomial (Fin r) R) :
    constantCoeff (aeval (fun i => C (p i) + X i) f) = eval p f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X, map_add, constantCoeff_C, constantCoeff_X, (add_zero)]
/-- 逐步推得 (icoAux_7 m x).degreeOf i ≤ 2 * m - 1。 -/ lemma icoLeMul (m : ℕ) {x : MvPolynomial (Fin r) R} (i : Fin r) (hx : x.degreeOf
    i ≤ 1) : (icoAux_7 m x).degreeOf i ≤ 2 * m - 1 := by
  classical
  have hsub : (1 - x).degreeOf i ≤ 1 := by
    refine (degreeOf_sub_le i 1 x).trans ?_
    rw [← C_1, degreeOf_C]
    omega
  rw [icoAux_7, degreeOf_le_iff]
  intro μ hμ
  obtain ⟨k, hk, realAux_88⟩ := Finset.mem_biUnion.mp (support_sum hμ)
  have hk2Aux : k < 2 * m := (Finset.mem_Ico.mp hk).2
  have htermA : (x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r)
      R)).degreeOf i
      ≤ 2 * m - 1 := by
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [← map_natCast C, degreeOf_C, add_zero]
    refine (degreeOf_mul_le _ _ _).trans ?_
    have h1 := (degreeOf_pow_le i x k).trans (Nat.mul_le_mul_left k hx)
    have h2 := (degreeOf_pow_le i (1 - x) (2 * m - 1 - k)).trans (Nat.mul_le_mul_left _ hsub)
    omega
  exact (monomial_le_degreeOf i realAux_88).trans htermA
end ExpSr
section Trace
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明 ‖φ x‖ ≤ house x。 -/ private lemma normLeHouse_6 (φ : F →+* ℂ) (x : F) : ‖φ x‖ ≤ house x := by
  rw [house_eq_sup']
  have := Finset.le_sup' (f := fun φ : F →+* ℂ => ‖φ x‖₊) (Finset.mem_univ φ)
  exact_mod_cast this
/-- 给出 |((Algebra.trace ℚ F x : ℚ) : ℝ)| 的上界。 -/ lemma traceLeFinrank (x : F) : |((Algebra.trace ℚ F x : ℚ) : ℝ)| ≤ finrank ℚ F * house x := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := x)
  have h1 : |((Algebra.trace ℚ F x : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F x : ℚ) : ℂ)‖ := by
    rw [Complex.norm_ratCast]
  rw [h1, show ((Algebra.trace ℚ F x : ℚ) : ℂ) = algebraMap ℚ ℂ (Algebra.trace ℚ F x) from rfl, h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ x‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house x := by
        gcongr with σ
        exact normLeHouse_6 σ.toRingHom x
    _ = finrank ℚ F * house x := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ F ℂ, nsmul_eq_mul]
/-- 改写后证明 house (q : F) ≤ |(q : ℝ)|。 -/ lemma houseBound_6 (q : ℚ) : house (q : F) ≤ |(q : ℝ)| := by
  rw [house_eq_sup']
  have : (Finset.univ.sup' Finset.univ_nonempty fun φ : F →+* ℂ => ‖φ (q : F)‖₊) ≤ ‖(q : ℂ)‖₊ := by
    apply Finset.sup'_le
    intro φ _
    rw [map_ratCast]
  have h2 : ((‖(q : ℂ)‖₊ : NNReal) : ℝ) = |(q : ℝ)| := by
    rw [coe_nnnorm, Complex.norm_ratCast]
  rw [← h2]
  exact_mod_cast this
/-- 在给定条件下推出 ₐ[ℚ] ℂ, σ x。 -/ lemma linearMapEqFinBasis (x : F) : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ x := by
  rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ)]
  rfl
open Classical in
/-- 分情况证明和式的等式。 -/ lemma sumEq_113 (b b' : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (σ τ : F →ₐ[ℚ] ℂ) : ∑ i, τ (b' i) * σ (b i) = if τ = σ then 1 else 0 := by
  let M : Matrix (Fin (finrank ℚ F)) (F →ₐ[ℚ] ℂ) ℂ := Matrix.of fun i σ => σ (b' i)
  let N : Matrix (F →ₐ[ℚ] ℂ) (Fin (finrank ℚ F)) ℂ := Matrix.of fun σ j => σ (b j)
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, N, Matrix.of_apply]
    have := linearMapEqFinBasis (F := F) (b' i * b j)
    simp only [map_mul] at this
    rw [← this, h i j]
    split_ifs <;> simp
  have e : Fin (finrank ℚ F) ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card ℚ F ℂ])
  have hNM : N * M = 1 := (Matrix.mul_eq_one_comm_of_equiv e).1 hMN
  have := congrFun (congrFun hNM σ) τ
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [M, N, Matrix.of_apply] at this
  rw [show (∑ i, τ (b' i) * σ (b i)) = ∑ i, σ (b i) * τ (b' i) from
    Finset.sum_congr rfl fun i _ => mul_comm _ _, this]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · simp [hστ, Ne.symm hστ]
/-- 化简后得到 logRootDiscr F 非负。 -/ lemma valueNonneg_48 : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have : (1 : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast this
  simpa [Int.cast_abs] using this
/-- 用多项式估计证明 logAux_4 F 非负。 -/ lemma valueNonneg_71 : 0 ≤ logAux_4 F := by
  unfold logAux_4 finrankExp
  have h0 := valueNonneg_48 (F := F)
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp h0
  have : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) := by
    have : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    nlinarith
  have := Real.log_nonneg this
  linarith
/-- 改写后证明 Real.log (expLog F) 非负。 -/ lemma logNonneg_12 : 0 ≤ Real.log (expLog F) := by
  unfold expLog
  rw [Real.log_exp]
  positivity
/-- 借助整数运算证明 2 ≤ indicator2 F。 -/ lemma indicatorEqBound : 2 ≤ indicator2 F := by
  unfold indicator2; omega
/-- 给出 (finrank ℚ F : ℝ) 的上界。 -/ lemma finrankLeExp : (finrank ℚ F : ℝ) ≤ Real.exp (indicator2 F) := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.clog 2 (finrank ℚ F) ≤ 2 ^ indicator2 F := Nat.pow_le_pow_right (by norm_num) (by unfold indicator2; omega)
  have h3 : (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ indicator2 F := by exact_mod_cast h1.trans h2
  have h4 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ indicator2 F := h3
    _ ≤ Real.exp 1 ^ indicator2 F := pow_le_pow_left₀ (by norm_num) h4 _
    _ = Real.exp (indicator2 F) := by rw [← Real.exp_nat_mul, mul_one]
end Trace
end Arithmetic.AllDegreesForm.TraceMulEqOneCommOfEquivTheory
end
end

section -- P.M85751
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial TraceMulEqOneCommOfEquivTheory
section Main
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 求出 map φ (aeval (fun i => C (p i) + X i) f) 的等价表达式。 -/ private lemma shiftEqAlgebraMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p : Fin r → A)
    (f : MvPolynomial (Fin r) A) : map φ (aeval (fun i => C (p i) + X i) f) = aeval (fun i => C (φ (p i)) + X i) (map φ f) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · ext x : 1; simp [algebraMap_eq]
  · funext i; simp
omit [NumberField F] in
/-- 逐点验证结构映射的等式。 -/ private lemma algebraMapEqAeval_17 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    map (algebraMap (𝓞 F) F) (mvPolyAux_25 s P) = aeval (fun i => C ((s i : 𝓞 F) : F) + X i) (map (Int.castRingHom F) P) := by
  rw [mvPolyAux_25, aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp
/-- 改写后证明 house (n : F) ≤ n。 -/ private lemma houseLeN_2 (n : ℕ) : house (n : F) ≤ n := by
  have := house_intCast (K := F) (n : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this]; simp
end Main
section ProjectiveVarietiesMeasurableSet
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 在给定条件下推出 ₐ[ℚ] ℂ, map τ.toRingHom Ψ。 -/ private lemma toRingHomEq_6 (σ : F →ₐ[ℚ] ℂ) (Ψ : MvPolynomial (Fin r) F) (Q : MvPolynomial (Fin
    r) ℚ)
    (hQc : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν)) : map σ.toRingHom (map (algebraMap ℚ F) Q) = ∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ := by
  ext ν
  rw [coeff_map, coeff_map, coeff_sum, hQc]
  simp only [coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, eq_ratCast, linearMapEqFinBasis]
  rfl
/-- 改写后证明左端表达式等于 σ ((aeval s P : 𝓞 F) : F)。 -/ private lemma evalEqAeval_26 (σ τ : F →ₐ[ℚ] ℂ) (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r)
    ℤ) : eval₂ (τ.toRingHom.comp (Int.castRingHom F)) (fun j => σ ((s j : 𝓞 F) : F)) P = σ ((aeval s P : 𝓞 F) : F) := by
  have h := eval₂_comp_left (σ.toRingHom.comp (algebraMap (𝓞 F) F)) (algebraMap ℤ (𝓞 F)) s P
  rw [aeval_def]
  have h2 : (σ.toRingHom.comp (algebraMap (𝓞 F) F)).comp (algebraMap ℤ (𝓞 F)) = τ.toRingHom.comp (Int.castRingHom F) := RingHom.ext_int _ _
  rw [h2] at h
  exact h.symm
open Classical in
/-- 改写后证明代入值的等式。 -/ private lemma constantCoeffEq_17 (σ τ : F →ₐ[ℚ] ℂ) (s : Fin r → 𝓞 F)
    (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (b' : Fin (finrank ℚ F) → F)
    (hSpanGtWithLp : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux s (c j) : 𝓞 F) : F)) = if i = j then 1 else
        0)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (aevalAux_95 : ∀ i, aeval s (Pi i) = valueAux s (c
        i)) : constantCoeff (aeval (fun i => C (σ ((s i : 𝓞 F) : F)) + X i)
      (map τ.toRingHom (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) = if τ = σ then 1 else 0
          := by
  classical
  rw [powerSeriesEqEval, eval_map, ← sumEq_113 (fun i => ((valueAux s (c i) : 𝓞 F) : F)) b' hSpanGtWithLp σ τ]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalEqAeval_26, aevalAux_95]
  rfl
omit [NumberField F] in
/-- 改写后证明左端表达式等于 ∑ μ ∈ S, monomial μ (σ (a μ))。 -/ private lemma aevalEqMonom_3 (σ : F →+* ℂ) (p : Fin r → F) (a : (Fin r →₀ ℕ) → F) (S : Finset (Fin
    r →₀ ℕ)) : aeval (fun i => C (σ (p i)) + X i) (map σ (∑ μ ∈ S, C (a μ) * ∏ i, (X i - C (p i)) ^ μ i)) = ∑ μ ∈ S, monomial μ (σ (a μ)) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [map_mul, map_prod, map_pow, map_sub, map_X, map_C, aeval_X, aeval_C, algebraMap_eq, (add_sub_cancel_left)]
  rw [monomial_eq, Finsupp.prod_fintype]
  intro i; simp
/-- 用反证法证明左端表达式等于 ((η.coeff μ : 𝓞 F) : F)。 -/ private lemma aevalEqCoeff_8 (m : ℕ) (hm : 1 ≤ m) (s : Fin r → 𝓞 F)
    (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (b' : Fin (finrank ℚ F) → F)
    (hSpanGtWithLp : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux s (c j) : 𝓞 F) : F)) = if i = j then 1 else
        0)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (aevalAux_95 : ∀ i, aeval s (Pi i) = valueAux s (c i))
    (η : MvPolynomial (Fin r) (𝓞 F)) (Ψ : MvPolynomial (Fin r) F)
    (hΨ : Ψ = icoAux_7 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) * ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
        C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i)
    (Q : MvPolynomial (Fin r) ℚ) (hQc : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν))
    (μ : Fin r →₀ ℕ) (hμ : μ.degree < m) : (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) (map (algebraMap ℚ F) Q)).coeff μ = ((η.coeff μ : 𝓞 F) : F) := by
  classical
  let σ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply σ.toRingHom.injective
  obtain ⟨T, hT⟩ : ∃ T : MvPolynomial (Fin r) ℂ →+* MvPolynomial (Fin r) ℂ,
      T = (aeval (fun i => C (σ ((s i : 𝓞 F) : F)) + X i) : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ).toRingHom := ⟨_, rfl⟩
  have h1 : σ.toRingHom ((aeval (fun i => C ((s i : 𝓞 F) : F) + X i)
      (map (algebraMap ℚ F) Q)).coeff μ) = (T (∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ)).coeff μ := by
    rw [← coeff_map, shiftEqAlgebraMap, toRingHomEq_6 σ Ψ Q hQc, hT]
    rfl
  have h2 : T (∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ) = ∑ τ : F →ₐ[ℚ] ℂ, icoAux_7 m (T (map τ.toRingHom (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) *
        T (map τ.toRingHom (∑ μ ∈ η.support.filter (fun μ => μ.degree < m), C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hΨ, map_mul, map_mul, icoEq, icoEq]
  have hcc : ∀ τ : F →ₐ[ℚ] ℂ, constantCoeff (T (map τ.toRingHom
      (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) = if τ = σ then 1 else 0 := by
    intro τ
    rw [hT]
    exact constantCoeffEq_17 σ τ s c b' hSpanGtWithLp Pi aevalAux_95
  rw [h1, h2, coeff_sum, Finset.sum_eq_single σ]
  · rw [icoAux_8 m hm (by rw [hcc]; simp) _ μ hμ, hT]
    erw [aevalEqMonom_3 σ.toRingHom (fun i => ((s i : 𝓞 F) : F)) (fun μ => ((η.coeff μ : 𝓞 F) : F))]
    rw [coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have h0 : η.coeff μ = 0 := by
        by_contra h'
        exact h (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h', hμ⟩)
      simp [h0]
  · intro τ _ hτ
    rw [icoAux_5 m (by rw [hcc]; simp [hτ]) _ μ hμ]
    simp
  · intro h; exact absurd (Finset.mem_univ σ) h
end ProjectiveVarietiesMeasurableSet
section PairComm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 分情况证明 ν i ≤ 3 * m。 -/ private lemma mulBoundAux_198 (m : ℕ) (s : Fin r → 𝓞 F) (b' : Fin (finrank ℚ F) → F)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (hPi : ∀ i j, (Pi i).degreeOf j ≤ 1)
    (η : MvPolynomial (Fin r) (𝓞 F)) (Ψ : MvPolynomial (Fin r) F)
    (hΨ : Ψ = icoAux_7 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) * ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
        C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) : ∀ ν ∈ Ψ.support, ∀ i, ν i ≤ 3 * m := by
  have hCastRingHomEqBy : ∀ i, (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)).degreeOf i ≤ 1 := by
    intro i
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    rw [degreeOf_le_iff]
    intro ν hν
    exact (monomial_le_degreeOf i (support_map_subset _ _ hν)).trans (hPi j i)
  have hCardEqBy_39 : ∀ i, (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
      C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i).degreeOf i ≤ m - 1 := by
    intro i
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun μ hμ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
    have h1 : ∀ j, ((X j - C ((s j : 𝓞 F) : F)) ^ μ j : MvPolynomial (Fin r) F).degreeOf i ≤ μ j
        := by
      intro j
      refine (degreeOf_pow_le _ _ _).trans ?_
      have : (X j - C ((s j : 𝓞 F) : F) : MvPolynomial (Fin r) F).degreeOf i ≤ 1 := by
        refine (degreeOf_sub_le _ _ _).trans (max_le ?_ (by rw [degreeOf_C]; omega))
        rw [degreeOf_X]; split_ifs <;> omega
      calc μ j * _ ≤ μ j * 1 := Nat.mul_le_mul_left _ this
        _ = μ j := mul_one _
    calc ∑ j, _ ≤ ∑ j, μ j := Finset.sum_le_sum fun j _ => h1 j
      _ = μ.degree := (finsuppEqSum_3 μ).symm
      _ ≤ m - 1 := by have := (Finset.mem_filter.mp hμ).2; omega
  intro ν hν i
  rw [hΨ] at hν
  have h1 := (monomial_le_degreeOf i hν).trans (degreeOf_mul_le i _ _)
  have := icoLeMul m i (hCastRingHomEqBy i)
  have := hCardEqBy_39 i
  omega
/-- 以 8 * finrank ℚ F * 2 ^ r 为上界。 -/ private lemma supportHouseLeFinrank (ℓ G : ℝ) (hG : 0 < G) (b' : Fin (finrank ℚ F) → F)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ)
    (hPi : ∀ i, DegreeOfCoeffCond ℓ 1 (Pi i) (2 * G)) : supportHouse_3 ℓ (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) ≤ 8 * finrank ℚ F * 2 ^ r := by
  refine (sumBound_13 _ _ _).trans ?_
  calc ∑ i, supportHouse_3 ℓ (C (b' i) * map (Int.castRingHom F) (Pi i))
      ≤ ∑ _i : Fin (finrank ℚ F), (4 / G) * (2 ^ r * (2 * G)) := by
        refine Finset.sum_le_sum fun i _ => (supportHouseLeHouse _ _ _).trans ?_
        have h1 := supportHouseLePow_2 (F := F) ℓ 1 (Pi i) (2 * G) (hPi i)
        have h2 : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
        norm_num at h1
        exact mul_le_mul h2 h1 (valueNonneg_41 _ _) (div_nonneg (by norm_num) hG.le)
    _ = 8 * finrank ℚ F * 2 ^ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp; ring
/-- 给出 supportHouse_3 ℓ (icoAux_7 m L) 的上界。 -/ private lemma supportHouseBound_30 (ℓ : ℝ) (m : ℕ) (hm : 1 ≤ m) (L : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (icoAux_7 m L) ≤ (1 + 2 * supportHouse_3 ℓ L) ^ (2 * m - 1) := by
  have hIdealDistinct_7 := valueNonneg_41 ℓ L
  have hSupportHouseEq : supportHouse_3 ℓ (1 - L) ≤ 1 + supportHouse_3 ℓ L := (subLeAdd_2 _ _ _).trans (by linarith [mvPolyLeOne_3 (F := F) (r := r) ℓ])
  have hValueNonnegEq_12 := valueNonneg_41 ℓ (1 - L)
  have htermA : ∀ k, supportHouse_3 ℓ (L ^ k * (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) F)) ≤
      supportHouse_3 ℓ L ^ k * supportHouse_3 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) := by
    intro k
    rw [← map_natCast (C : F →+* MvPolynomial (Fin r) F), mul_comm]
    refine (supportHouseLeHouse _ _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul ?_ (houseLeN_2 _) (house_nonneg _) (by positivity)
    refine (mulBoundAux_10 _ _ _).trans ?_
    exact mul_le_mul (powBoundAux_62 _ _ _) (powBoundAux_62 _ _ _) (valueNonneg_41 _ _)
      (pow_nonneg (valueNonneg_41 _ _) _)
  rw [icoAux_7]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ ∑ k ∈ Finset.Ico m (2 * m), supportHouse_3 ℓ (L ^ k * (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) F)) := sumBound_13 _ _ _
    _ ≤ ∑ k ∈ Finset.Ico m (2 * m), supportHouse_3 ℓ L ^ k * supportHouse_3 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) :=
        Finset.sum_le_sum fun k _ => htermA k
    _ ≤ ∑ k ∈ Finset.range (2 * m - 1 + 1), supportHouse_3 ℓ L ^ k * supportHouse_3 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro k _ _; positivity
    _ = (supportHouse_3 ℓ L + supportHouse_3 ℓ (1 - L)) ^ (2 * m - 1) := (add_pow _ _ _).symm
    _ ≤ (1 + 2 * supportHouse_3 ℓ L) ^ (2 * m - 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
/-- 以 m ^ r * (2 ^ m * B) 为上界。 -/ private lemma supportHouseLePow (ℓ B : ℝ) (hB : 0 ≤ B) (m : ℕ) (hm : 1 ≤ m) (s : Fin r → 𝓞 F)
    (hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (η : MvPolynomial (Fin r) (𝓞 F))
    (hη : DegreeHouseCond ℓ m η B) : supportHouse_3 ℓ (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
      C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤ m ^ r * (2 ^ m * B)
          := by
  refine (sumBound_13 _ _ _).trans ?_
  have hXs : ∀ i, supportHouse_3 ℓ (X i - C ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) F) ≤ 2 * Real.exp ℓ := by
    intro i
    refine (subLeAdd_2 _ _ _).trans ?_
    linarith [supportHouseLeExp_2 (F := F) ℓ i, mvPolyLeHouse (F := F) (r := r) ℓ ((s i : 𝓞 F) : F), hsF i]
  have htermA : ∀ μ ∈ η.support.filter (fun μ => μ.degree < m), supportHouse_3 ℓ (C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤
        2 ^ m * B := by
    intro μ hμ
    have hμm := (Finset.mem_filter.mp hμ).2
    refine (supportHouseLeHouse _ _ _).trans ?_
    have hprodA : supportHouse_3 ℓ (∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤ (2 * Real.exp ℓ) ^ μ.degree := by
      rw [finsuppEqSum_3, ← Finset.prod_pow_eq_pow_sum]
      refine (prodBound_2 _ _ _).trans ?_
      exact Finset.prod_le_prod₀ (fun i _ => valueNonneg_41 _ _) fun i _ =>
        (powBoundAux_62 _ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 _ _) (hXs i) _)
    calc house ((η.coeff μ : 𝓞 F) : F) * supportHouse_3 ℓ _
        ≤ house ((η.coeff μ : 𝓞 F) : F) * (2 * Real.exp ℓ) ^ μ.degree := mul_le_mul_of_nonneg_left hprodA (house_nonneg _)
      _ = 2 ^ μ.degree * (house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)) := by
          rw [mul_pow, mul_comm ℓ, Real.exp_nat_mul]; ring
      _ ≤ 2 ^ m * B := mul_le_mul (pow_le_pow_right₀ (by norm_num) hμm.le) (hη μ hμm)
            (mul_nonneg (house_nonneg _) (Real.exp_pos _).le) (by positivity)
  have hsub : η.support.filter (fun μ => μ.degree < m) ⊆ univImage_2 r (m - 1) := by
    intro μ hμ
    have hμm := (Finset.mem_filter.mp hμ).2
    refine univImageMembership fun i => ?_
    have : μ i ≤ μ.degree := by
      rw [finsuppEqSum_3]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hcard := (Finset.card_le_card hsub).trans (univImageLePow (r := r) (m - 1))
  rw [Nat.sub_add_cancel hm] at hcard
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ ∑ _μ ∈ η.support.filter (fun μ => μ.degree < m), 2 ^ m * B := Finset.sum_le_sum htermA
    _ = (η.support.filter (fun μ => μ.degree < m)).card * (2 ^ m * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m ^ r * (2 ^ m * B) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hB)
        exact_mod_cast hcard
/-- 用线性估计证明 (2 : ℝ) ^ n ≤ Real.exp n。 -/ private lemma powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
/-- 以 Real.exp (10 * m * Λ) 为上界。 -/ private lemma supportHouseLeExp_10 (m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ)
    (hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (hℓ : 0 ≤ ℓ) (hMulBound_27 : ℓ * r ≤ Λ)
    (hr : (r : ℝ) ≤ Λ) (R : MvPolynomial (Fin r) F) (hR : R.support ⊆ univImage_2 r (3 * m))
    (hDegLeMul : ∀ ν ∈ R.support, ν.degree ≤ r * (3 * m)) (houseCoeff : ∀ ν, house (R.coeff ν) ≤ 1 / 2) :
    supportHouse_3 ℓ (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) R) ≤ Real.exp (10 * m * Λ) := by
  refine (aevalLeSupport_2 _ _ _).trans ?_
  have hg : ∀ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) F) ≤ 2 * Real.exp ℓ := fun i => (addBound_36 _ _ _).trans
    (by linarith [supportHouseLeExp_2 (F := F) ℓ i, mvPolyLeHouse (F := F) (r := r) ℓ ((s i : 𝓞 F) : F), hsF i])
  have lamAux_79 : 1 ≤ 2 * Real.exp ℓ := by linarith [Real.one_le_exp hℓ]
  have htermA : ∀ ν ∈ R.support, house (R.coeff ν) * ∏ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i ≤ 1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m))
          := by
    intro ν hν
    refine mul_le_mul (houseCoeff ν) ?_ (Finset.prod_nonneg fun i _ => pow_nonneg (valueNonneg_41 _ _) _)
      (by norm_num)
    calc ∏ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i ≤ ∏ i, (2 * Real.exp ℓ) ^ ν i :=
          Finset.prod_le_prod₀ (fun i _ => pow_nonneg (valueNonneg_41 _ _) _) fun i _ =>
            pow_le_pow_left₀ (valueNonneg_41 _ _) (hg i) _
      _ = (2 * Real.exp ℓ) ^ ν.degree := by rw [finsuppEqSum_3, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := pow_le_pow_right₀ lamAux_79 (hDegLeMul ν hν)
  have hcard : (R.support.card : ℝ) ≤ (3 * m + 1) ^ r := by
    exact_mod_cast (Finset.card_le_card hR).trans (univImageLePow _)
  have hA : ((3 * m + 1 : ℝ)) ^ r ≤ Real.exp (3 * m * r) := by
    rw [show (3 * m * r : ℝ) = r * (3 * m) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 * m : ℝ)]) r
  have hB2 : (2 * Real.exp ℓ) ^ (r * (3 * m)) ≤ Real.exp (3 * m * r + 3 * m * Λ) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have := powLeExp_4 (r * (3 * m))
    calc (2 : ℝ) ^ (r * (3 * m)) * Real.exp (((r * (3 * m) : ℕ) : ℝ) * ℓ)
        ≤ Real.exp ((r * (3 * m) : ℕ)) * Real.exp (((r * (3 * m) : ℕ) : ℝ) * ℓ) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = Real.exp (3 * m * r + 3 * m * (ℓ * r)) := by rw [← Real.exp_add]; push_cast; ring_nf
      _ ≤ Real.exp (3 * m * r + 3 * m * Λ) := by
          gcongr
  have hΛ : 0 ≤ Λ := le_trans (Nat.cast_nonneg r) hr
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ ν ∈ R.support, house (R.coeff ν) * ∏ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i
      ≤ ∑ realAux_124 ∈ R.support, 1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m)) := Finset.sum_le_sum htermA
    _ = R.support.card * (1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (3 * m * r) * (1 / 2 * Real.exp (3 * m * r + 3 * m * Λ)) := by
        gcongr
        exact hcard.trans hA
    _ ≤ Real.exp (3 * m * r) * Real.exp (3 * m * r + 3 * m * Λ) := by
        gcongr; linarith [(Real.exp_pos (3 * m * r + 3 * m * Λ)).le]
    _ = Real.exp (6 * m * r + 3 * m * Λ) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (10 * m * Λ) := by
        gcongr
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
/-- 以 Real.exp (30 * m ^ 3 * (r + indicator2 F)) 为上界。 -/ private lemma finrankLeExp_2 (m : ℕ) (hm : 1 ≤ m) :
    (finrank ℚ F : ℝ) * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m)) ≤ Real.exp (30 * m ^ 3 * (r + indicator2 F)) := by
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDBound := finrankLeExp (F := F)
  have hD2Aux : (2 : ℝ) ≤ indicator2 F := by exact_mod_cast indicatorEqBound (F := F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hAddNeZero := powLeExp_4 r
  have hMulLtN := powLeExp_4 m
  have h32 := powLeExp_4 5
  have ha : 1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r ≤ Real.exp (5 + r + indicator2 F) := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F * 2 ^ r := by
      have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
      nlinarith
    calc 1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r ≤ 2 ^ 5 * (2 ^ r * finrank ℚ F) := by nlinarith
      _ ≤ Real.exp 5 * (Real.exp r * Real.exp (indicator2 F)) := by
          gcongr
          · simpa using h32
      _ = Real.exp (5 + r + indicator2 F) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hPowEqSubfield : (1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r) ^ (2 * m - 1) ≤ Real.exp (2 * m * (5 + r + indicator2 F)) := by
    calc _ ≤ Real.exp (5 + r + indicator2 F) ^ (2 * m - 1) := pow_le_pow_left₀ (by positivity) ha _
      _ = Real.exp (((2 * m - 1 : ℕ) : ℝ) * (5 + r + indicator2 F)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (2 * m * (5 + r + indicator2 F)) := by
          gcongr
          rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hMLeR_2 : (m : ℝ) ^ r ≤ Real.exp (m * r) := by
    rw [show (m * r : ℝ) = r * m by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc (finrank ℚ F : ℝ) * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m))
      ≤ Real.exp (indicator2 F) * (Real.exp (2 * m * (5 + r + indicator2 F)) * (Real.exp (m * r) * Real.exp m)) := by
        gcongr
    _ = Real.exp (indicator2 F + 2 * m * (5 + r + indicator2 F) + m * r + m) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (30 * m ^ 3 * (r + indicator2 F)) := by
        gcongr
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hm2Aux : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ hm1
        have hmm : (m : ℝ) ≤ m ^ 3 := by nlinarith
        nlinarith
end PairComm
/-- 用反证法证明条件 ArithAllDegreesFormCond_30。 -/ theorem eqZeroOrPosAbsurd_3 : ArithAllDegreesFormCond_30 := by
  intro hNF F _ _ r m s ℓ Λ B hP hB η hη
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun μ h => absurd h (Nat.not_lt_zero _), fun i => by simp, fun μ => ?_⟩
    have h0 : (0 : MvPolynomial (Fin r) ℤ).coeff μ = 0 := rfl
    rw [h0, Int.cast_zero, abs_zero, zero_mul]
    positivity
  obtain ⟨c, G, hG, ⟨-, b', hSpanGtWithLp, hb'⟩, hw⟩ := hP.frame
  have hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ := hP.normLeHeight
  have hlift := (hNF F r 1 1 m s ℓ (2 * G) (2 * G) hsF).2.2
  choose Pi hliftAux aevalAux_95 using fun i => hlift (c i) (hw i)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : MvPolynomial (Fin r) F,
      Ψ = icoAux_7 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) * ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
          C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin r) ℚ,
    Q = ∑ ν ∈ Ψ.support, monomial ν (Algebra.trace ℚ F (Ψ.coeff ν)) := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : MvPolynomial (Fin r) ℤ,
    P = ∑ ν ∈ Ψ.support, monomial ν (round (Algebra.trace ℚ F (Ψ.coeff ν))) := ⟨_, rfl⟩
  have hQc : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν) := by
    intro ν
    rw [hQ, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h, map_zero]
  have hPc : ∀ ν, P.coeff ν = round (Algebra.trace ℚ F (Ψ.coeff ν)) := by
    intro ν
    rw [hPdef, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.mp h, map_zero, round_zero]
  have hMulBoundEq_13 := mulBoundAux_198 m s b' Pi (fun i => (hliftAux i).1) η Ψ hΨ
  have hDegreeEqBy : ∀ ν ∈ Ψ.support, ν.degree ≤ r * (3 * m) := by
    intro ν hν
    rw [finsuppEqSum_3]
    calc ∑ i, ν i ≤ ∑ _i : Fin r, 3 * m := Finset.sum_le_sum fun i _ => hMulBoundEq_13 ν hν i
      _ = r * (3 * m) := by simp
  have hValueNonneg_25 := hP.size.1
  have hMulBound_27 := hP.size.2.1
  have hr : (r : ℝ) ≤ Λ := by
    linarith [hP.size.2.2, valueNonneg_71 (F := F), logNonneg_12 (F := F)]
  have hSupportHouseBound : supportHouse_3 ℓ Ψ ≤ (1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * (2 ^ m * B)) := by
    rw [hΨ]
    refine (mulBoundAux_10 _ _ _).trans (mul_le_mul ?_ (supportHouseLePow ℓ B hB m hm s hsF η hη)
      (valueNonneg_41 _ _) (by positivity))
    refine (supportHouseBound_30 ℓ m hm _).trans (pow_le_pow_left₀ (by
      have := valueNonneg_41 ℓ (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)); positivity) ?_ _)
    linarith [supportHouseLeFinrank (F := F) (r := r) ℓ G hG b' hb' Pi hliftAux]
  obtain ⟨R, hR⟩ : ∃ R : MvPolynomial (Fin r) F,
    R = map (algebraMap ℚ F) Q - map (Int.castRingHom F) P := ⟨_, rfl⟩
  have houseCoeff : ∀ ν, R.coeff ν = ((Q.coeff ν - P.coeff ν : ℚ) : F) := by
    intro ν
    rw [hR, coeff_sub, coeff_map, coeff_map]
    push_cast
    rfl
  have hSupportEqBy_10 : R.support ⊆ Ψ.support := by
    intro ν hν
    by_contra h
    apply mem_support_iff.mp hν
    rw [houseCoeff, hQc, hPc, notMem_support_iff.mp h]
    simp
  have hHouseEqBy_7 : ∀ ν, house (R.coeff ν) ≤ 1 / 2 := by
    intro ν
    rw [houseCoeff]
    refine (houseBound_6 _).trans ?_
    rw [hPc, ← hQc]
    have := abs_sub_round (Q.coeff ν)
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h' ⊢
    exact h'
  have hTR := supportHouseLeExp_10 m s ℓ Λ hsF hValueNonneg_25 hMulBound_27 hr R
    (fun ν hν => univImageMembership (hMulBoundEq_13 ν (hSupportEqBy_10 hν))) (fun ν hν => hDegreeEqBy ν (hSupportEqBy_10 hν)) hHouseEqBy_7
  refine ⟨P, fun μ hμ => ?_, ⟨fun i => ?_, fun ν => ?_⟩⟩
  · have hcoe : (((η - mvPolyAux_25 s P).coeff μ : 𝓞 F) : F) = (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) R).coeff μ := by
      rw [coeff_sub, hR, map_sub, coeff_sub, aevalEqCoeff_8 m hm s c b' hSpanGtWithLp Pi aevalAux_95 η Ψ hΨ Q hQc μ hμ, ← algebraMapEqAeval_17, coeff_map]
      push_cast
      rfl
    rw [hcoe]
    exact (houseBound_5 _ _ _).trans hTR
  · rw [degreeOf_le_iff]
    intro ν hν
    refine (hMulBoundEq_13 ν ?_ i).trans (by omega)
    by_contra h
    apply mem_support_iff.mp hν
    rw [hPc, notMem_support_iff.mp h, map_zero, round_zero]
  · by_cases hν : ν ∈ Ψ.support
    · rw [hPc]
      have hq := traceLeFinrank (Ψ.coeff ν)
      have weierstrassCurve_31 : |((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| ≤
          |((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ)| + 1 / 2 := by
        have h1 := abs_sub_round (Algebra.trace ℚ F (Ψ.coeff ν))
        have h2 : |((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ) - ((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| ≤ 1 / 2 := by
          have h1Impl := (Rat.cast_le (K := ℝ)).mpr h1
          push_cast at h1Impl
          exact h1Impl
        have h3 := abs_sub_abs_le_abs_sub ((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)
          ((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ)
        rw [abs_sub_comm] at h3
        linarith
      have hN := (houseBound_5 ℓ Ψ ν).trans hSupportHouseBound
      have hexpAux : Real.exp (ℓ * ν.degree) ≤ Real.exp (3 * m * Λ) := by
        apply Real.exp_le_exp.mpr
        have h1 : (ν.degree : ℝ) ≤ r * (3 * m) := by exact_mod_cast hDegreeEqBy ν hν
        calc ℓ * ν.degree ≤ ℓ * (r * (3 * m)) := mul_le_mul_of_nonneg_left h1 hValueNonneg_25
          _ = 3 * m * (ℓ * r) := by ring
          _ ≤ 3 * m * Λ := by gcongr
      have hK := finrankLeExp_2 (F := F) (r := r) m hm
      have hE0 := Real.exp_pos (ℓ * ν.degree)
      have hH0 := house_nonneg (Ψ.coeff ν)
      calc |((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| * Real.exp (ℓ * ν.degree)
          ≤ (finrank ℚ F * house (Ψ.coeff ν) + 1 / 2) * Real.exp (ℓ * ν.degree) := mul_le_mul_of_nonneg_right (by linarith) hE0.le
        _ = finrank ℚ F * (house (Ψ.coeff ν) * Real.exp (ℓ * ν.degree)) + 1 / 2 * Real.exp (ℓ * ν.degree) := by ring
        _ ≤ finrank ℚ F * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * (2 ^ m * B))) + 1 / 2 * Real.exp (3 * m * Λ) := by gcongr
        _ = (finrank ℚ F * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m))) * B + 1 / 2 * Real.exp (3 * m * Λ) := by ring
        _ ≤ Real.exp (30 * m ^ 3 * (r + indicator2 F)) * B + Real.exp (3 * m * Λ) := by
            gcongr
            linarith [Real.exp_pos (3 * m * Λ)]
    · rw [hPc, notMem_support_iff.mp hν, map_zero, round_zero, Int.cast_zero, abs_zero, zero_mul]
      positivity
end Arithmetic.AllDegreesForm
end
end

section -- P.M55182
noncomputable section
namespace Arithmetic.AllDegreesForm.LeDualIffMonotoneOnPosLogTheory
open NumberField Module
variable {F : Type} [Field F] [NumberField F]
/-- 用和定义 idealAux_23。 -/ def idealAux_23 (x : F) : Ideal (𝓞 F) :=
  { carrier := {s | TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * x)}
  , add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      intro i
      obtain ⟨m, hm⟩ := ha i
      obtain ⟨n, hn⟩ := hb i
      refine ⟨m + n, ?_⟩
      simp only [id] at hm hn ⊢
      push_cast
      rw [add_mul, add_mul, map_add, hm, hn]
    zero_mem' := by
      simp only [Set.mem_ofPred_eq]
      intro i
      exact ⟨0, by simp⟩
    smul_mem' := by
      intro c s hs
      simp only [Set.mem_ofPred_eq] at hs ⊢
      intro i
      obtain ⟨m, hm⟩ := hs (c * i)
      refine ⟨m, ?_⟩
      simp only [id, smul_eq_mul] at hm ⊢
      push_cast at hm ⊢
      rw [← hm]
      congr 1
      ring }
/-- 证明积的等价条件。 -/ lemma iffIdeal {x : F} {s : 𝓞 F} :
    s ∈ idealAux_23 x ↔ TraceHouseCond (id : 𝓞 F → 𝓞 F) ((s : F) * x) := Iff.rfl
/-- 改写后证明 TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - y)。 -/ lemma subMulMapSubMap {x y : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hy : TraceHouseCond (id : 𝓞 F → 𝓞 F) y) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - y) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩
/-- 给出 idealAux_23 x * idealAux_23 (x + y) 的上界。 -/ lemma idealBound_20 (x y : F) : idealAux_23 x * idealAux_23 (x + y) ≤ idealAux_23 y := by
  rw [Ideal.mul_le]
  intro r hr s hs
  have h1 : r * s ∈ idealAux_23 x := Ideal.mul_mem_right s _ hr
  have h2 : r * s ∈ idealAux_23 (x + y) := Ideal.mul_mem_left _ r hs
  rw [iffIdeal] at h1 h2 ⊢
  have h3 := subMulMapSubMap h2 h1
  rwa [show ((r * s : 𝓞 F) : F) * (x + y) - ((r * s : 𝓞 F) : F) * x = ((r * s : 𝓞 F) : F) * y by ring] at h3
/-- 利用单调性证明绝对范数的比较关系。 -/ lemma oneLeNorm_5 {z : F} (hz : z ≠ 0) {J : Ideal (𝓞 F)} (hJA : J ≠ ⊥)
    (hle : J ≤ idealAux_23 z) : 1 ≤ |(Algebra.norm ℚ z : ℝ)| * (Ideal.absNorm J : ℝ) * |(discr F : ℝ)| := by
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) with hIdef
  have hI : I ≠ 0 := by
    rw [hIdef, ne_eq, FractionalIdeal.coeIdeal_eq_zero]
    exact hJA
  have ht : ∀ a ∈ I, Algebra.trace ℚ F (z * a) ∈ (algebraMap ℤ ℚ).range := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 ha
    obtain ⟨m, hm⟩ := (hle hs) 1
    refine ⟨m, ?_⟩
    rw [eq_intCast, ← hm]
    change Algebra.trace ℚ F ((s : F) * z * ((1 : 𝓞 F) : F)) = Algebra.trace ℚ F (z * (s : F))
    congr 1
    rw [show ((1 : 𝓞 F) : F) = 1 from rfl, mul_one, mul_comm]
  have hmem : z ∈ FractionalIdeal.dual ℤ ℚ I := (FractionalIdeal.mem_dual hI).2 (by simpa [Algebra.traceForm_apply] using ht)
  have h1 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I ≤ FractionalIdeal.dual ℤ ℚ 1 :=
    (FractionalIdeal.le_dual_iff ℤ ℚ hI).1 (FractionalIdeal.spanSingleton_le_iff_mem.2 hmem)
  have hd := coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
  have hNeA : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hX : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I * ↑(differentIdeal ℤ (𝓞 F)) ≤ 1 := by
    calc _ ≤ FractionalIdeal.dual ℤ ℚ 1 * ↑(differentIdeal ℤ (𝓞 F)) := by gcongr
      _ = 1 := by rw [hd, mul_inv_cancel₀ hNeA]
  obtain ⟨P, hP⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hX
  have hClBallMem : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z * I * ↑(differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hI) ?_
    · rwa [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    · rw [hd]
      exact inv_ne_zero hNeA
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    exact hClBallMem (by rw [← hP]; simp)
  have h4 : (1 : ℚ) ≤ Ideal.absNorm P := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hP0)
  rw [← FractionalIdeal.coeIdeal_absNorm (K := F), hP, map_mul, map_mul, FractionalIdeal.absNorm_span_singleton, hIdef, FractionalIdeal.coeIdeal_absNorm,
    FractionalIdeal.coeIdeal_absNorm, NumberField.absNorm_differentIdeal F (𝓞 F)] at h4
  have h5 : ((1 : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ z| * (Ideal.absNorm J : ℚ) * ((discr F).natAbs : ℚ) : ℚ) : ℝ) := by exact_mod_cast h4
  simpa [Nat.cast_natAbs] using h5
/-- 要求 idealAux_23 y ≠ ⊥ 等条件。 -/ def FlatH (R ε D : ℝ) (g y : F) : Prop := idealAux_23 y ≠ ⊥ ∧
  Real.log (Ideal.absNorm (idealAux_23 y)) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D
/-- 选取 y 使 FlatH R ε D g y。 -/ lemma existsIdealIdeal {g : F} {R ε D : ℝ} (h : IdealLogCond g R ε D) :
    ∃ y, FlatH R ε D g y := by
  obtain ⟨y, I, hI, hmem, hle⟩ := h
  have toExtAux_21 : I = idealAux_23 y := Ideal.ext fun s => (hmem s).trans iffIdeal.symm
  subst toExtAux_21
  exact ⟨y, hI, hle⟩
/-- 逐步推得 x ≤ Real.exp (Real.posLog x)。 -/ lemma xLeExp_8 (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (Real.posLog x) := by
        rw [Real.exp_le_exp, Real.posLog_def]
        exact le_max_right _ _
/-- 以 ε / R * Real.exp (Real.posLog (R * t / ε)) 为上界。 -/ lemma tLeExp {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    t ≤ ε / R * Real.exp (Real.posLog (R * t / ε)) := by
  have h := xLeExp_8 (R * t / ε)
  calc t = ε / R * (R * t / ε) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
/-- 改写后证明 TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - y)。 -/ lemma subMulMapSubMap_2 {x y : F} (hx : TraceHouseCond (id : 𝓞 F → 𝓞 F) x)
    (hy : TraceHouseCond (id : 𝓞 F → 𝓞 F) y) : TraceHouseCond (id : 𝓞 F → 𝓞 F) (x - y) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩
/-- 用多项式估计证明 0 ≤ logRootDiscr F 等条件。 -/ lemma finrankBound_10 {D : ℝ} (hD : 2 * logAux_4 F + 5 ≤ D) :
    0 ≤ logRootDiscr F ∧ 0 ≤ Real.log (3 * finrankExp F) ∧ 2 * logRootDiscr F + 5 ≤ D ∧ 2 * Real.log (3 * finrankExp F) + 5 ≤ D := by
  have h1 : 0 ≤ logRootDiscr F := by
    unfold logRootDiscr
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have h := NumberField.discr_ne_zero F
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h
  have h2 : 0 ≤ Real.log (3 * finrankExp F) := by
    apply Real.log_nonneg
    unfold finrankExp
    have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
    have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp h1
    have hd2Impl : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    nlinarith [mul_le_mul hd2Impl he zero_le_one (by positivity)]
  have hds : logAux_4 F = Real.log (3 * finrankExp F) + logRootDiscr F := rfl
  exact ⟨h1, h2, by linarith, by linarith⟩
/-- 用反证法证明 y₃ = y₁ + y₂。 -/ lemma addEq_197 {D ε : ℝ} (hD : 2 * logAux_4 F + 5 ≤ D) (hε : 0 < ε) (hSubMemPow : ε ≤ 1)
    {g₁ g₂ y₁ y₂ y₃ : F} (h₁ : FlatH (Real.exp (7 * D)) ε D g₁ y₁)
    (h₂ : FlatH (Real.exp (7 * D)) ε D g₂ y₂) (h₃ : FlatH (Real.exp (7 * D)) ε D (g₁ + g₂) y₃) : y₃ = y₁ + y₂ := by
  obtain ⟨hf₁, hf₂, hPowBd73, hPowBd75⟩ := finrankBound_10 hD
  obtain ⟨hI₁, hb₁⟩ := h₁
  obtain ⟨hI₂, hb₂⟩ := h₂
  obtain ⟨hI₃, hMul15⟩ := h₃
  set R := Real.exp (7 * D) with hSmEqMaxSm
  have hR : 0 < R := Real.exp_pos _
  -- 假设相反的条件 hNeA，以下推出矛盾。
  by_contra hNeA
  set z := y₃ - y₁ - y₂ with hz
  have hz0Aux : z ≠ 0 := fun h => hNeA (by rw [hz] at h; linear_combination h)
  have hJ0Aux : idealAux_23 y₁ * idealAux_23 y₂ * idealAux_23 y₃ ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, Ideal.mul_eq_bot]
    tauto
  have hle : idealAux_23 y₁ * idealAux_23 y₂ * idealAux_23 y₃ ≤ idealAux_23 z := by
    intro s hs
    have hUnionEq : s ∈ idealAux_23 y₁ * idealAux_23 y₂ := Ideal.mul_le_left (I := idealAux_23 y₁ * idealAux_23 y₂) (J := idealAux_23 y₃) hs
    have e1 : s ∈ idealAux_23 y₁ := Ideal.mul_le_left (I := idealAux_23 y₁) (J := idealAux_23 y₂) hUnionEq
    have e2 : s ∈ idealAux_23 y₂ := Ideal.mul_le_right (I := idealAux_23 y₁) (J := idealAux_23 y₂) hUnionEq
    have e3A : s ∈ idealAux_23 y₃ := Ideal.mul_le_right (I := idealAux_23 y₁ * idealAux_23 y₂) (J := idealAux_23 y₃) hs
    rw [iffIdeal] at e1 e2 e3A ⊢
    rw [hz, mul_sub, mul_sub]
    exact subMulMapSubMap_2 (subMulMapSubMap_2 e3A e1) e2
  have hlowAux := oneLeNorm_5 hz0Aux hJ0Aux hle
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hw : ∀ w : InfinitePlace F, Real.log (w z) ≤ Real.log 3 + Real.log ε - 7 * D + (Real.posLog (R * w (g₁ - y₁) / ε) + Real.posLog (R * w (g₂ - y₂) / ε) +
        Real.posLog (R * w (g₁ + g₂ - y₃) / ε)) := by
    intro w
    have hwz : 0 < w z := InfinitePlace.pos_iff.mpr hz0Aux
    have e : z = (g₁ - y₁) + (g₂ - y₂) - (g₁ + g₂ - y₃) := by rw [hz]; ring
    have htriAux : w z ≤ w (g₁ - y₁) + w (g₂ - y₂) + w (g₁ + g₂ - y₃) := by
      rw [← InfinitePlace.norm_embedding_eq w z, ← InfinitePlace.norm_embedding_eq w (g₁ - y₁), ← InfinitePlace.norm_embedding_eq w (g₂ - y₂),
        ← InfinitePlace.norm_embedding_eq w (g₁ + g₂ - y₃), e, map_sub w.embedding ((g₁ - y₁) + (g₂ - y₂)), map_add]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    set p₁ := Real.posLog (R * w (g₁ - y₁) / ε)
    set p₂ := Real.posLog (R * w (g₂ - y₂) / ε)
    set p₃ := Real.posLog (R * w (g₁ + g₂ - y₃) / ε)
    have q₁ : 0 ≤ p₁ := Real.posLog_nonneg
    have q₂ : 0 ≤ p₂ := Real.posLog_nonneg
    have q₃ : 0 ≤ p₃ := Real.posLog_nonneg
    have k₁ : Real.exp p₁ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have k₂ : Real.exp p₂ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have k₃ : Real.exp p₃ ≤ Real.exp (p₁ + p₂ + p₃) := Real.exp_le_exp.mpr (by linarith)
    have hNNRealEq_7 : 0 ≤ ε / R := by positivity
    have hupAux : w z ≤ 3 * (ε / R) * Real.exp (p₁ + p₂ + p₃) := by
      have a₁ := tLeExp (t := w (g₁ - y₁)) hR hε
      have a₂ := tLeExp (t := w (g₂ - y₂)) hR hε
      have a₃ := tLeExp (t := w (g₁ + g₂ - y₃)) hR hε
      have b₁ := mul_le_mul_of_nonneg_left k₁ hNNRealEq_7
      have b₂ := mul_le_mul_of_nonneg_left k₂ hNNRealEq_7
      have b₃ := mul_le_mul_of_nonneg_left k₃ hNNRealEq_7
      linarith
    calc Real.log (w z) ≤ Real.log (3 * (ε / R) * Real.exp (p₁ + p₂ + p₃)) := Real.log_le_log hwz hupAux
      _ = Real.log 3 + Real.log ε - 7 * D + (p₁ + p₂ + p₃) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.log_div hε.ne' hR.ne', hSmEqMaxSm,
            Real.log_exp]
          ring
  have hnorm : Real.log |(Algebra.norm ℚ z : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) := by
    have hp : ∏ w : InfinitePlace F, w z ^ w.mult = |(Algebra.norm ℚ z : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm]
      push_cast
      rfl
    rw [← hp, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hz0Aux).ne')]
    simp only [Real.log_pow]
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) ≤ (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D) +
        ((∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₁ - y₁) / ε)) + (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₂ - y₂) / ε)) +
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (R * w (g₁ + g₂ - y₃) / ε))) := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log 3 + Real.log ε - 7 * D +
          (Real.posLog (R * w (g₁ - y₁) / ε) + Real.posLog (R * w (g₂ - y₂) / ε) + Real.posLog (R * w (g₁ + g₂ - y₃) / ε))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmult]
  have inlInr : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → (0 : ℝ) < Ideal.absNorm I := fun I hI =>
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]))
  have hLog9 : Real.log (Ideal.absNorm (idealAux_23 y₁ * idealAux_23 y₂ * idealAux_23 y₃)) = Real.log (Ideal.absNorm (idealAux_23 y₁)) +
      Real.log (Ideal.absNorm (idealAux_23 y₂)) + Real.log (Ideal.absNorm (idealAux_23 y₃)) := by
    rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_pos (inlInr _ hI₁) (inlInr _ hI₂)).ne' (inlInr _ hI₃).ne',
      Real.log_mul (inlInr _ hI₁).ne' (inlInr _ hI₂).ne']
  have hDiscrDistinct : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
  have hLogEqLogNonneg_3 : Real.log |(discr F : ℝ)| = (finrank ℚ F : ℝ) * logRootDiscr F := by
    unfold logRootDiscr
    field_simp
  have hz' : (0 : ℝ) < |(Algebra.norm ℚ z : ℝ)| := by
    apply abs_pos.mpr
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hz0Aux)
  have hLogNonneg : 0 ≤ Real.log |(Algebra.norm ℚ z : ℝ)| + Real.log (Ideal.absNorm (idealAux_23 y₁ * idealAux_23 y₂ * idealAux_23 y₃)) +
      Real.log |(discr F : ℝ)| := by
    rw [← Real.log_mul hz'.ne' (inlInr _ hJ0Aux).ne', ← Real.log_mul (mul_pos hz' (inlInr _ hJ0Aux)).ne' hDiscrDistinct.ne']
    exact Real.log_nonneg hlowAux
  have realAux_36 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hLogBound_69 : Real.log ε ≤ 0 := Real.log_nonpos hε.le hSubMemPow
  have hK : Real.log 3 + Real.log ε - 7 * D + 3 * D + logRootDiscr F < 0 := by linarith
  have hFinrankLeFactorial := mul_neg_of_pos_of_neg hd hK
  have hexpAux : (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D + 3 * D + logRootDiscr F) =
      (finrank ℚ F : ℝ) * (Real.log 3 + Real.log ε - 7 * D) + 3 * ((finrank ℚ F : ℝ) * D) + (finrank ℚ F : ℝ) * logRootDiscr F := by ring
  linarith
/-- 分情况证明 P ^ n ⊓ Q ^ n ≤ (P ⊓ Q) ^ n。 -/ lemma powBoundAux_514 (P Q : Ideal (𝓞 F)) (n : ℕ) : P ^ n ⊓ Q ^ n ≤ (P ⊓ Q) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  -- 按条件 hG 是否成立分支。
  by_cases hG : P ⊔ Q = ⊥
  · have hP : P = ⊥ := le_bot_iff.mp (hG ▸ le_sup_left)
    exact (inf_le_left.trans ((Ideal.pow_le_self hn.ne').trans (le_of_eq hP))).trans bot_le
  have hG0Aux : P ⊔ Q ≠ 0 := by rwa [Ideal.zero_eq_bot]
  obtain ⟨P', hP'⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : P ≤ P ⊔ Q)
  obtain ⟨Q', hQ'⟩ := Ideal.dvd_iff_le.mpr (le_sup_right : Q ≤ P ⊔ Q)
  have hcop : P' ⊔ Q' = ⊤ := by
    have h1 : (P ⊔ Q) * (P' ⊔ Q') = (P ⊔ Q) * ⊤ := by
      rw [Ideal.mul_sup, ← hP', ← hQ', Ideal.mul_top]
    exact mul_left_cancel₀ hG0Aux h1
  have hX : P ^ n ⊓ Q ^ n ≤ (P ⊔ Q) ^ n := inf_le_left.trans (Ideal.pow_right_mono le_sup_left n)
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hX
  have hPolyDvdG : (P ⊔ Q) ^ n ≠ 0 := pow_ne_zero _ hG0Aux
  have scaleAux_5 : C ≤ P' ^ n := by
    have h2 : (P ⊔ Q) ^ n * P' ^ n ∣ (P ⊔ Q) ^ n * C := by
      rw [← hC, ← mul_pow, ← hP']
      exact Ideal.dvd_iff_le.mpr inf_le_left
    exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left hPolyDvdG).mp h2)
  have placeAux_29 : C ≤ Q' ^ n := by
    have h2 : (P ⊔ Q) ^ n * Q' ^ n ∣ (P ⊔ Q) ^ n * C := by
      rw [← hC, ← mul_pow, ← hQ']
      exact Ideal.dvd_iff_le.mpr inf_le_right
    exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left hPolyDvdG).mp h2)
  have hPowEqBy_201 : C ≤ P' ^ n * Q' ^ n := by
    rw [Ideal.mul_eq_inf_of_isCoprime
      (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_pow_eq_top hcop))]
    exact le_inf scaleAux_5 placeAux_29
  have hle : (P ⊔ Q) * P' * Q' ≤ P ⊓ Q := by
    refine le_inf ?_ ?_
    · rw [← hP']
      exact Ideal.mul_le_left
    · rw [mul_right_comm, ← hQ']
      exact Ideal.mul_le_left
  calc P ^ n ⊓ Q ^ n = (P ⊔ Q) ^ n * C := hC
    _ ≤ (P ⊔ Q) ^ n * (P' ^ n * Q' ^ n) := Ideal.mul_mono_right hPowEqBy_201
    _ = ((P ⊔ Q) * P' * Q') ^ n := by rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (P ⊓ Q) ^ n := Ideal.pow_right_mono hle n
/-- 用归纳法证明 ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i。 -/ lemma prodBound_15 {R ι : Type} [CommSemiring R] (s : Finset ι) (f g : ι → Ideal R)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Ideal.mul_mono (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 用归纳法证明基数的比较关系。 -/ lemma powersetLeInf (s : Finset F) (y : F → F) (b : F) :
    ∏ t ∈ s.powerset, idealAux_23 (b + ∑ g ∈ t, y g) ^ 2 ≤ (s.inf fun g => idealAux_23 (y g)) ^ (2 ^ s.card) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_powerset_insert ha, Finset.inf_insert, Finset.card_insert_of_notMem ha]
    have hinsImpl : ∀ t ∈ s.powerset, idealAux_23 (b + ∑ g ∈ insert a t, y g) ^ 2 = idealAux_23 ((b + y a) + ∑ g ∈ t, y g) ^ 2 := by
      intro t ht
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      rw [Finset.sum_insert hat, add_assoc]
    rw [Finset.prod_congr rfl hinsImpl]
    refine le_trans (le_inf ?_ ?_) (powBoundAux_514 _ _ _)
    · rw [← Finset.prod_mul_distrib]
      have pair27 : ∀ t ∈ s.powerset, idealAux_23 (b + ∑ g ∈ t, y g) ^ 2 * idealAux_23 ((b + y a) + ∑ g ∈ t, y g) ^ 2 ≤ idealAux_23 (y a) ^ 2 := by
        intro t _
        rw [← mul_pow]
        refine Ideal.pow_right_mono ?_ 2
        have h3 : (b + y a) + ∑ g ∈ t, y g = (b + ∑ g ∈ t, y g) + y a := by ring
        rw [h3]
        exact idealBound_20 _ _
      refine (prodBound_15 _ _ _ pair27).trans (le_of_eq ?_)
      rw [Finset.prod_const, Finset.card_powerset, ← pow_mul, pow_succ']
    · rw [pow_succ, mul_two, pow_add]
      exact Ideal.mul_mono (ih b) (ih (b + y a))
omit [NumberField F] in
/-- 给出 2 ^ s.card * Real.posLog (c * w (ζ g) / 2) 的上界。 -/ lemma cardLePowerset (s : Finset F) (ζ : F → F) (b : F) (w : InfinitePlace F)
    {c : ℝ} (hc : 0 ≤ c) {g : F} (hg : g ∈ s) : 2 ^ s.card * Real.posLog (c * w (ζ g) / 2) ≤ 2 * ∑ t ∈ s.powerset, Real.posLog (c * w (b + ∑ h ∈ t, ζ h)) := by
  classical
  have hg0 : g ∉ s.erase g := Finset.notMem_erase g s
  have hs : s = insert g (s.erase g) := (Finset.insert_erase hg).symm
  rw [hs, Finset.sum_powerset_insert hg0, Finset.card_insert_of_notMem hg0, ← Finset.sum_add_distrib]
  have key : ∀ t ∈ (s.erase g).powerset, Real.posLog (c * w (ζ g) / 2) ≤ Real.posLog (c * w (b + ∑ h ∈ t, ζ h)) +
        Real.posLog (c * w (b + ∑ h ∈ insert g t, ζ h)) := by
    intro t ht
    have hgt : g ∉ t := fun h => hg0 (Finset.mem_powerset.1 ht h)
    rw [Finset.sum_insert hgt]
    set x := b + ∑ h ∈ t, ζ h with hx
    set x' := b + (ζ g + ∑ h ∈ t, ζ h) with hx'
    have heq : ζ g = x' + -x := by rw [hx, hx']; ring
    have htriAux : w (ζ g) ≤ w x' + w x := by
      have h1 := w.1.add_le x' (-x)
      rw [AbsoluteValue.map_neg] at h1
      rw [heq]
      exact h1
    have hw0 : 0 ≤ w (ζ g) := by positivity
    have hl : -1 ≤ c * w (ζ g) / 2 := by
      have : 0 ≤ c * w (ζ g) / 2 := by positivity
      linarith
    have hp0 := Real.posLog_nonneg (x := c * w x)
    have hConstantCoeffEqZero_3 := Real.posLog_nonneg (x := c * w x')
    rcases le_total (w (ζ g) / 2) (w x) with h | h
    · have : c * w (ζ g) / 2 ≤ c * w x := by nlinarith
      have := Real.monotoneOn_posLog hl (by simp only [Set.mem_Ici]; linarith) this
      linarith
    · have h2 : w (ζ g) / 2 ≤ w x' := by linarith
      have : c * w (ζ g) / 2 ≤ c * w x' := by nlinarith
      have := Real.monotoneOn_posLog hl (by simp only [Set.mem_Ici]; linarith) this
      linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul] at hsum
  push_cast at hsum ⊢
  rw [pow_succ]
  nlinarith [Real.posLog_nonneg (x := c * w (ζ g) / 2)]
omit [NumberField F] in
/-- 用归纳法证明 t.inf I ≠ ⊥。 -/ lemma infNeBot (I : F → Ideal (𝓞 F)) (hI : ∀ g, I g ≠ ⊥) (t : Finset F) :
    t.inf I ≠ ⊥ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert g t _ ih =>
    rw [Finset.inf_insert]
    intro h
    have hle : I g * t.inf I ≤ I g ⊓ t.inf I := Ideal.mul_le_inf
    rw [h, le_bot_iff, Ideal.mul_eq_bot] at hle
    rcases hle with h' | h'
    · exact hI g h'
    · exact ih h'
/-- 借助整数运算证明 2 * Ideal.absNorm A ≤ Ideal.absNorm B。 -/ lemma idealBound_22 {A B : Ideal (𝓞 F)} (hB : B ≠ ⊥) (hle : B ≤ A) (hNeA : B ≠ A) :
    2 * Ideal.absNorm A ≤ Ideal.absNorm B := by
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.2 hle
  have hCtop : C ≠ ⊤ := by
    rintro rfl
    exact hNeA (by rw [hC, Ideal.mul_top])
  have hC0Aux : C ≠ ⊥ := by
    rintro rfl
    exact hB (by rw [hC, Ideal.mul_bot])
  have h1 : Ideal.absNorm C ≠ 1 := fun h => hCtop (Ideal.absNorm_eq_one_iff.1 h)
  have h0 : Ideal.absNorm C ≠ 0 := fun h => hC0Aux (Ideal.absNorm_eq_zero_iff.1 h)
  have h2 : 2 ≤ Ideal.absNorm C := by omega
  rw [hC, map_mul, mul_comm 2]
  exact Nat.mul_le_mul_left _ h2
/-- 选取 t 使 (t : Set F) ⊆ S。 -/ lemma cardLeInf (S : Set F) (I : F → Ideal (𝓞 F)) (hI : ∀ g, I g ≠ ⊥) (B : ℝ)
    (k : ℕ) (hk : B < 2 ^ k)
    (hbound : ∀ t : Finset F, (t : Set F) ⊆ S → t.card ≤ k → (Ideal.absNorm (t.inf I) : ℝ) ≤ B) :
    ∃ t : Finset F, (t : Set F) ⊆ S ∧ t.card ≤ k ∧ ∀ g ∈ S, t.inf I ≤ I g := by
  classical
  have step : ∀ j ≤ k, ∃ t : Finset F, (t : Set F) ⊆ S ∧ t.card ≤ j ∧ (2 ^ j ≤ Ideal.absNorm (t.inf I) ∨ ∀ g ∈ S, t.inf I ≤ I g) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨∅, by simp, by simp, Or.inl (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨t, htS, htc, ht⟩ := ih (by omega)
      by_cases hallAux : ∀ g ∈ S, t.inf I ≤ I g
      · exact ⟨t, htS, by omega, Or.inr hallAux⟩
      rcases ht with ht | ht
      · simp only [not_forall, exists_prop] at hallAux
        obtain ⟨g, hgSImpl, hg⟩ := hallAux
        refine ⟨insert g t, ?_, ?_, Or.inl ?_⟩
        · rw [Finset.coe_insert]
          exact Set.insert_subset hgSImpl htS
        · exact (Finset.card_insert_le g t).trans (by omega)
        · rw [Finset.inf_insert]
          have hB : I g ⊓ t.inf I ≠ ⊥ := by
            have := infNeBot I hI (insert g t)
            rwa [Finset.inf_insert] at this
          have hNeA : I g ⊓ t.inf I ≠ t.inf I := by
            intro h
            exact hg (h ▸ inf_le_left)
          have := idealBound_22 hB inf_le_right hNeA
          rw [pow_succ]
          omega
      · exact absurd ht hallAux
  obtain ⟨t, htS, htc, ht⟩ := step k le_rfl
  refine ⟨t, htS, htc, ?_⟩
  rcases ht with ht | ht
  · have h1 := hbound t htS htc
    have h2 : ((2 : ℕ) ^ k : ℝ) ≤ (Ideal.absNorm (t.inf I) : ℝ) := by exact_mod_cast ht
    push_cast at h2
    linarith
  · exact ht
end Arithmetic.AllDegreesForm.LeDualIffMonotoneOnPosLogTheory
end
end

section -- P.M41818
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module LeDualIffMonotoneOnPosLogTheory
section Lemmas
variable {F : Type} [Field F] [NumberField F]
/-- 逐步推得 house x ≤ B。 -/ private lemma houseLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have hB : 0 ≤ B := by
    have h0 := h (InfinitePlace.mk φ)
    rw [InfinitePlace.apply] at h0
    exact (norm_nonneg _).trans h0
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun ψ => ?_
  rw [canonicalEmbedding.apply_at]
  have h1 := h (InfinitePlace.mk ψ)
  rwa [InfinitePlace.apply] at h1
/-- 逐步推得 x ≤ Real.exp (Real.posLog x)。 -/ private lemma xLeExp_4 (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (Real.posLog x) := Real.exp_le_exp.mpr (le_max_right _ _)
/-- 选取 a 使 a ≠ 0。 -/ private lemma aNeInfinitePlace_2 {D ε : ℝ} (hD : 2 * logAux_4 F + 5 ≤ D) (hε : 0 < ε)
    (J : Ideal (𝓞 F)) (hJA : J ≠ ⊥) (Z : InfinitePlace F → ℝ) (hZImpl : ∀ w, 0 ≤ Z w)
    (hsum : Real.log (Ideal.absNorm J) + ∑ w : InfinitePlace F, w.mult * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) ≤ 2 * finrank ℚ F * D) :
    ∃ a ∈ J, a ≠ 0 ∧ ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D) ∧ w (a : F) * Z w ≤ ε := by
  obtain ⟨-, hLogEq_5, -, frameAux_9⟩ := finrankBound_10 hD
  have hμ : 0 < finrankExp F := by
    unfold finrankExp
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    positivity
  obtain ⟨p, hp⟩ : ∃ p : InfinitePlace F → ℝ,
      p = fun w => Real.posLog (Real.exp (4 * D) * Z w / ε) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : InfinitePlace F → ℝ,
      N = fun w => Real.exp (4 * D - p w - Real.log (3 * finrankExp F)) := ⟨_, rfl⟩
  have hNpos : ∀ w, 0 < N w := fun w => by rw [hN]; exact Real.exp_pos _
  have hPowEqExp : ∀ w, 3 * finrankExp F * N w = Real.exp (4 * D - p w) := by
    intro w
    rw [hN]
    dsimp only
    rw [Real.exp_sub (4 * D - p w), Real.exp_log (by positivity)]
    field_simp
  have hp0 : ∀ w, 0 ≤ p w := fun w => by rw [hp]; exact Real.posLog_nonneg
  have hJ0Aux : (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := by
    simpa [FractionalIdeal.coeIdeal_eq_zero] using hJA
  have hInfinitePlaceEqFinrank_3 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have frameAux_25 : 5 ≤ D := by linarith
  have h4 : 4 * Real.exp (4 * D) ≤ Real.exp (7 * D) := by
    have he : Real.exp (7 * D) = Real.exp (3 * D) * Real.exp (4 * D) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (4 : ℝ) ≤ Real.exp (3 * D) := by
      have := Real.add_one_le_exp (3 * D); linarith
    rw [he]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have hAevalEqPow : ∀ w, p w ≤ Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) := by
    intro w
    rw [hp]
    have hPointEq := hZImpl w
    apply Real.posLog_le_posLog
    · have : 0 ≤ Real.exp (4 * D) * Z w / ε := by positivity
      linarith
    · rw [div_le_div_iff₀ hε (by positivity)]
      have := mul_le_mul_of_nonneg_right h4 (mul_nonneg hPointEq hε.le)
      nlinarith
  have hnorm : ((FractionalIdeal.absNorm (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm]
    have hNLeJ : (0 : ℝ) < Ideal.absNorm J := by
      exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hJA)
    have hprodA : ∏ w, N w ^ w.mult = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (4 * D - p w - Real.log (3 * finrankExp F))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [hN]
      dsimp only
      rw [← Real.exp_nat_mul]
    rw [hprodA]
    push_cast
    have hexpAux : ∑ w : InfinitePlace F, (w.mult : ℝ) * (4 * D - p w - Real.log (3 * finrankExp F)) =
        finrank ℚ F * (4 * D - Real.log (3 * finrankExp F)) - ∑ w : InfinitePlace F, (w.mult : ℝ) * p w := by
      rw [← hInfinitePlaceEqFinrank_3, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * p w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hAevalEqPow w) (Nat.cast_nonneg _)
    have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have hkeyAux : 0 ≤ (finrank ℚ F : ℝ) * (2 * D - Real.log (3 * finrankExp F)) := mul_nonneg hd0Aux (by linarith)
    calc (Ideal.absNorm J : ℝ) = Real.exp (Real.log (Ideal.absNorm J)) := (Real.exp_log hNLeJ).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [hexpAux]; nlinarith)
  obtain ⟨u, hu, hbal_2⟩ :=
    hnormValuePos F (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) N hJ0Aux hNpos hnorm
  obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu
  have hwa : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D - p w) := fun w => by
    rw [← hPowEqExp]; exact (hbal_2 w).2
  refine ⟨a, ha, ?_, fun w => ⟨?_, ?_⟩⟩
  · intro h0
    have finsuppStrictBd : InfinitePlace F := Classical.arbitrary _
    have h1 := (hbal_2 finsuppStrictBd).1
    rw [h0] at h1
    simp only [map_zero] at h1
    have := mul_pos hμ (hNpos finsuppStrictBd)
    linarith
  · exact (hwa w).trans (Real.exp_le_exp.mpr (by linarith [hp0 w]))
  · have hx' : p w = Real.posLog (Real.exp (4 * D) * Z w / ε) := by rw [hp]
    have h1 : w (a : F) * Z w ≤ Real.exp (4 * D - p w) * Z w := mul_le_mul_of_nonneg_right (hwa w) (hZImpl w)
    have h2 : Real.exp (4 * D - p w) * Z w = (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) := by
      rw [sub_eq_add_neg, Real.exp_add]; field_simp
    have h3 : (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) ≤ Real.exp (p w) * ε * Real.exp (- p w) := by
      rw [hx']
      gcongr
      exact xLeExp_4 _
    have h5 : Real.exp (p w) * ε * Real.exp (- p w) = ε := by
      rw [mul_comm (Real.exp (p w)), mul_assoc, ← Real.exp_add]; simp
    linarith
/-- 改写后证明 idealAux_23 (0 : F) = ⊤。 -/ private lemma topEq_58 : idealAux_23 (0 : F) = ⊤ := by
  refine (Ideal.eq_top_iff_one _).2 ?_
  rw [iffIdeal]
  intro i
  exact ⟨0, by simp⟩
/-- 给出 w (g - y) 的上界。 -/ private lemma subLeExp_4 {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) {g y : F}
    (h : FlatH R ε D g y) (w : InfinitePlace F) : w (g - y) ≤ ε / R * Real.exp (finrank ℚ F * D) := by
  obtain ⟨-, hb⟩ := h
  have hN : 0 ≤ Real.log (Ideal.absNorm (idealAux_23 y)) := Real.log_natCast_nonneg _
  have htermA : (w.mult : ℝ) * Real.posLog (R * w (g - y) / ε) ≤ ∑ v : InfinitePlace F, v.mult * Real.posLog (R * v (g - y) / ε) := Finset.single_le_sum
      (f := fun v : InfinitePlace F => (v.mult : ℝ) * Real.posLog (R * v (g - y) / ε))
      (fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ w)
  have hplAux : Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
    have h1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h0 := Real.posLog_nonneg (x := R * w (g - y) / ε)
    nlinarith
  have hx0 : 0 ≤ w (g - y) := apply_nonneg w _
  rcases hx0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hq : 0 < R * w (g - y) / ε := by positivity
    have diffExp : Real.log (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
      rw [Real.posLog_apply] at hplAux
      exact le_trans (le_max_right _ _) hplAux
    have hexpAux : R * w (g - y) / ε ≤ Real.exp (finrank ℚ F * D) := by
      rw [← Real.exp_log hq]; exact Real.exp_le_exp.2 diffExp
    rw [div_le_iff₀ hε] at hexpAux
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    nlinarith
/-- 以 2 * finrank ℚ F * D 为上界。 -/ private lemma logLeFinrank_8 {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) (t : Finset F) (y : F → F)
    (ht : ∀ u ∈ t.powerset, FlatH R ε D (∑ g ∈ u, g) (∑ g ∈ u, y g))
    (V : InfinitePlace F → ℝ) (hV : ∀ w, V w = 0 ∨ ∃ g ∈ t, 0 ≤ V w ∧ V w ≤ w (g - y g)) : Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε)) ≤ 2 * finrank ℚ F * D := by
  have hN : (0 : ℝ) < 2 ^ t.card := by positivity
  have hideal_2 : (2 : ℝ) ^ t.card * Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g))) ≤
      2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g))) := by
    have hle := powersetLeInf t y 0
    simp only [zero_add] at hle
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
    simp only [map_pow, map_prod] at hdvd
    have hprodA : (∏ u ∈ t.powerset, Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g)) ^ 2) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro u hu
      exact pow_ne_zero _ fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h)
    have hpos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hprodA hdvd)
    have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hprodA) hdvd
    have hIdealBound_2 : ((Ideal.absNorm (t.inf fun g => idealAux_23 (y g)) ^ 2 ^ t.card : ℕ) : ℝ) ≤
        ((∏ u ∈ t.powerset, Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hle'
    have diffExp := Real.log_le_log (by exact_mod_cast hpos) hIdealBound_2
    push_cast at diffExp
    rw [Real.log_pow, Real.log_prod] at diffExp
    · simp only [Real.log_pow] at diffExp
      rw [Finset.mul_sum]
      push_cast at diffExp
      exact diffExp
    · intro u hu
      exact pow_ne_zero _ (by exact_mod_cast fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h))
  have hOverBd : ∀ w : InfinitePlace F, (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε)) ≤
      2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
    intro w
    rcases hV w with h0 | ⟨g, hg, hV0, hVg⟩
    · rw [h0]
      simp only [mul_zero, zero_div, Real.posLog_zero]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun u _ => Real.posLog_nonneg)
    · have hc : 0 ≤ R / ε := by positivity
      have key := cardLePowerset        t (fun h => h - y h) 0 w hc hg
      have h1 : Real.posLog (R * V w / (2 * ε)) ≤ Real.posLog (R / ε * w (g - y g) / 2) := by
        apply Real.posLog_le_posLog
        · have : 0 ≤ R * V w / (2 * ε) := by positivity
          linarith
        · rw [show R * V w / (2 * ε) = R / ε * V w / 2 by ring]
          gcongr
      have h2 : ∀ u ∈ t.powerset, Real.posLog (R / ε * w (0 + ∑ h ∈ u, (h - y h))) = Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
        intro u _
        rw [zero_add, Finset.sum_sub_distrib]
        ring_nf
      rw [Finset.sum_congr rfl h2] at key
      calc (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε))
          ≤ 2 ^ t.card * Real.posLog (R / ε * w (g - y g) / 2) := by gcongr
        _ ≤ _ := key
  have hSumMemPowerset : ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g))) + ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) ≤ 2 ^ t.card * (finrank ℚ F * D) := by
    calc _ ≤ ∑ u ∈ t.powerset, ((finrank ℚ F : ℝ) * D) := Finset.sum_le_sum fun u hu => (ht u hu).2
      _ = _ := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
  have hmainA : (2 : ℝ) ^ t.card * (Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε))) ≤ 2 ^ t.card * (2 * finrank ℚ F * D) := by
    rw [mul_add, Finset.mul_sum]
    calc _ ≤ 2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g))) + ∑ w : InfinitePlace F, (w.mult : ℝ) *
            (2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          refine add_le_add hideal_2 (Finset.sum_le_sum fun w _ => ?_)
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hOverBd w) (by positivity)
      _ = 2 * ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (idealAux_23 (∑ g ∈ u, y g))) + ∑ w : InfinitePlace F, (w.mult : ℝ) *
            Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          rw [Finset.sum_add_distrib, mul_add]
          congr 1
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (2 ^ t.card * (finrank ℚ F * D)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left hmainA hN
/-- 用归纳法证明指数函数的归属条件。 -/ private lemma expMemSum {S : Set F} {D ε : ℝ} (hD : 2 * logAux_4 F + 5 ≤ D) (hε : 0 < ε)
    (hSubMemPow : ε ≤ 1) (y : F → F) (hy : ∀ g ∈ S, FlatH (Real.exp (7 * D)) ε D g (y g))
    (hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 → ∃ z, FlatH (Real.exp (7 * D)) ε D (∑ g ∈ t, g) z)
    (t : Finset F) (ht : (t : Set F) ⊆ S) (hc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1) : FlatH (Real.exp (7 * D)) ε D (∑ g ∈ t, g) (∑ g ∈ t, y g) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h5 : (5 : ℝ) ≤ D := by obtain ⟨h1, -, h2, -⟩ := finrankBound_10 hD; linarith
    have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := by positivity
    obtain ⟨z, hz⟩ := hB ∅ (by simp) (by simp; nlinarith)
    have h0 : FlatH (Real.exp (7 * D)) ε D ((0 : F) + 0) z := by simpa using hz
    have := addEq_197 hD hε hSubMemPow hz hz h0
    have hz0Aux : z = 0 := by simpa using this
    simpa [hz0Aux] using hz
  | insert a t ha ih =>
    have htsAux : (t : Set F) ⊆ S := fun x hx => ht (by simp [hx])
    have hct : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
      refine le_trans ?_ hc
      exact_mod_cast Finset.card_le_card (Finset.subset_insert a t)
    obtain ⟨z, hz⟩ := hB (insert a t) ht hc
    rw [Finset.sum_insert ha] at hz ⊢
    have hz' := addEq_197 hD hε hSubMemPow (hy a (ht (by simp))) (ih htsAux hct) hz
    rw [Finset.sum_insert ha, ← hz']
    exact hz
end Lemmas
/-- 分情况证明条件 NumFieldLogCond_2。 -/ theorem mvPolyAux_128 : NumFieldLogCond_2 := by
  intro F _ _ S D ε hD hε hSubMemPow hS
  classical
  obtain ⟨hdisc, hcov, hD1, hD2Aux⟩ := finrankBound_10 hD
  set R := Real.exp (7 * D) with hSmEqMaxSm
  have hR : 0 < R := Real.exp_pos _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      ∃ z, FlatH R ε D (∑ g ∈ t, g) z := fun t ht hc => existsIdealIdeal (hS t ht hc)
  have hsingle : ∀ g ∈ S, ∃ z, FlatH R ε D g z := by
    intro g hg
    obtain ⟨z, hz⟩ := hB {g} (by simpa using hg) (by simp; nlinarith)
    exact ⟨z, by simpa using hz⟩
  set y : F → F := fun g => if h : g ∈ S then Classical.choose (hsingle g h) else 0 with hydef
  have hy : ∀ g ∈ S, FlatH R ε D g (y g) := by
    intro g hg
    simp only [hydef, hg, ↓reduceDIte]
    exact Classical.choose_spec (hsingle g hg)
  have hI : ∀ g, idealAux_23 (y g) ≠ ⊥ := by
    intro g
    by_cases hg : g ∈ S
    · exact (hy g hg).1
    · simp [hydef, hg, topEq_58]
  have hsum := expMemSum hD hε hSubMemPow y hy hB
  rcases S.eq_empty_or_nonempty with hSe | hNeA
  · refine ⟨1, one_ne_zero, houseLeR fun w => ?_, by simp [hSe]⟩
    simpa using Real.one_le_exp (by linarith)
  have hbdd : ∀ w : InfinitePlace F, BddAbove ((fun g => w (g - y g)) '' S) := by
    intro w
    refine ⟨ε / R * Real.exp (finrank ℚ F * D), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact subLeExp_4 hR hε (hy g hg) w
  set Z : InfinitePlace F → ℝ := fun w => sSup ((fun g => w (g - y g)) '' S) with space38
  have hSubEq_21 : ∀ w, ∀ g ∈ S, w (g - y g) ≤ Z w := fun w g hg => le_csSup (hbdd w) ⟨g, hg, rfl⟩
  have hZ0 : ∀ w, 0 ≤ Z w := by
    intro w
    obtain ⟨g, hg⟩ := hNeA
    exact le_trans (by positivity) (hSubEq_21 w g hg)
  have hEvalEqZero : ∀ w : InfinitePlace F, ∃ g ∈ S, Z w / 2 ≤ w (g - y g) := by
    intro w
    rcases (hZ0 w).eq_or_lt with h0 | hpos
    · obtain ⟨g, hg⟩ := hNeA
      exact ⟨g, hg, by rw [← h0]; simp⟩
    · obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (hNeA.image _) (show Z w / 2 < Z w by linarith)
      exact ⟨g, hg, hlt.le⟩
  choose subA6 posLogAux_4 hEvalEqZero using hEvalEqZero
  set k₀ : ℕ := ⌈3 * finrank ℚ F * D⌉₊ with hk₀
  have hFinrankEq_29 : (k₀ : ℝ) ≤ 3 * finrank ℚ F * D + 1 := (Nat.ceil_lt_add_one (by nlinarith)).le
  have hCardLeFinrank : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g))) ≤ 2 * finrank ℚ F * D := by
    intro t ht hc
    have := logLeFinrank_8 hR hε t y
      (fun u hu => hsum u (fun x hx => ht (Finset.mem_powerset.1 hu hx))
        (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) hc))
      (fun _ => 0) (fun _ => Or.inl rfl)
    simpa using this
  obtain ⟨t₀, hIdeal_7, hToNNRealEqCoeToNNReal_6, ht₀⟩ := cardLeInf S (fun g => idealAux_23 (y g)) hI
    (Real.exp (2 * finrank ℚ F * D)) k₀ (by
      have hDBound : 0 < (finrank ℚ F : ℝ) * D := by nlinarith
      have hl : (2 : ℝ) / 3 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hk : 3 * (finrank ℚ F : ℝ) * D ≤ k₀ := Nat.le_ceil _
      calc Real.exp (2 * finrank ℚ F * D) < Real.exp (Real.log 2 * k₀) := Real.exp_lt_exp.2 (by nlinarith)
        _ = 2 ^ k₀ := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]) (by
      intro t ht hc
      have hpos : 0 < (Ideal.absNorm (t.inf fun g => idealAux_23 (y g)) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h =>
          infNeBot _ hI _ (Ideal.absNorm_eq_zero_iff.1 h))
      have := hCardLeFinrank t ht (by
        have : (t.card : ℝ) ≤ k₀ := by exact_mod_cast hc
        nlinarith)
      calc (Ideal.absNorm (t.inf fun g => idealAux_23 (y g)) : ℝ)
          = Real.exp (Real.log (Ideal.absNorm (t.inf fun g => idealAux_23 (y g)))) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (2 * finrank ℚ F * D) := Real.exp_le_exp.2 this)
  set t := t₀ ∪ Finset.univ.image subA6 with htdef
  have htS : (t : Set F) ⊆ S := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hIdeal_7 h
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
      exact posLogAux_4 w
  have hCardEqBy_40 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  have htc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
    have h1 : t.card ≤ t₀.card + (Finset.univ.image subA6).card := Finset.card_union_le _ _
    have h2 : (Finset.univ.image subA6).card ≤ Fintype.card (InfinitePlace F) := Finset.card_image_le.trans (by simp)
    have : (t.card : ℝ) ≤ k₀ + finrank ℚ F := by
      exact_mod_cast h1.trans (add_le_add hToNNRealEqCoeToNNReal_6 (h2.trans hCardEqBy_40))
    nlinarith
  have spanUniv_33 := logLeFinrank_8 hR hε t y
    (fun u hu => hsum u (fun x hx => htS (Finset.mem_powerset.1 hu hx))
      (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) htc))
    (fun w => Z w / 2) (fun w => Or.inr ⟨subA6 w, by simp [htdef], by linarith [hZ0 w], hEvalEqZero w⟩)
  set J := t.inf fun g => idealAux_23 (y g) with hJdef
  have hJA : J ≠ ⊥ := infNeBot _ hI _
  have hIdealEqBy_2 : ∀ g ∈ S, J ≤ idealAux_23 (y g) := fun g hg =>
    le_trans (Finset.inf_mono Finset.subset_union_left) (ht₀ g hg)
  obtain ⟨a, haJ, ha0, ha⟩ := aNeInfinitePlace_2 hD hε J hJA Z hZ0 (by
    convert spanUniv_33 using 4 with w
    rw [hSmEqMaxSm]
    ring_nf)
  refine ⟨a, ha0, houseLeR fun w => (ha w).1, fun g hg => ?_⟩
  refine ⟨(a : F) * y g, (iffIdeal).1 (hIdealEqBy_2 g hg haJ), houseLeR fun w => ?_⟩
  have : (a : F) * g - (a : F) * y g = (a : F) * (g - y g) := by ring
  rw [this, map_mul]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc w (a : F) * w (g - y g) ≤ w (a : F) * Z w := mul_le_mul_of_nonneg_left (hSubEq_21 w g hg) (by positivity)
    _ ≤ ε := (ha w).2
/-- 由 mvPolyAux_128 推出 NumFieldLogCond_2。 -/ theorem mvPolyAux_241 : NumFieldLogCond_2 := mvPolyAux_128
end Arithmetic.AllDegreesForm
end
end

section -- P.M55328
noncomputable section
namespace Arithmetic.AllDegreesForm.ProdFinsetSumIndexSdiffEmptyTheory
open NumberField Module MvPolynomial Finset
variable {r k : ℕ}
/-- 以 (finProdFinEquiv.symm j).1 定义此量。 -/ abbrev blockSizeAddLeAdd (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1
/-- 用和式定义 finProdEquiv。 -/ def finProdEquiv (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (blockSizeAddLeAdd j) 1
/-- 给出 univFilter_14 的逐点定义。 -/ def univFilter_14 (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1
/-- 求出 finProdEquiv J i 的等价表达式。 -/ theorem filterEq_16 (J : Finset (Fin (r * k))) (i : Fin r) :
    finProdEquiv J i = (J.filter fun j => blockSizeAddLeAdd j = i).card := by
  simp [finProdEquiv, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]
/-- 化简后得到 (finProdEquiv J).degree = J.card。 -/ theorem degreeEqCard (J : Finset (Fin (r * k))) : (finProdEquiv J).degree = J.card := by
  simp [finProdEquiv, map_sum]
/-- 求出 (finProdEquiv J).prod (fun i n => f i ^ n) 的等价表达式。 -/ theorem prodEq_38 {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (finProdEquiv J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (blockSizeAddLeAdd j) := by
  rw [finProdEquiv, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]
/-- 利用外延性证明finProdEquiv的等式。 -/ theorem univFilter_13 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    finProdEquiv (univFilter_14 (k := k) μ) = μ := by
  ext i
  rw [filterEq_16]
  have : ((univFilter_14 (k := k) μ).filter fun j => blockSizeAddLeAdd j = i) = (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [univFilter_14, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) < μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega
section ExpSr
variable {F : Type} [Field F]
/-- 给出 mvPolyAux_106 的逐点定义。 -/ def mvPolyAux_106 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F := ∑ J, (c J : 𝓞 F) * phaseAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J
/-- 以 ∑ J, monomial (finProdEquiv J) (c J) 定义此量。 -/ def mvPolyAux_114 (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (finProdEquiv J) (c J)
/-- 求出 mvPolyAux_25 s (monomial (finProdEquiv J) a) 的等价表达式。 -/ theorem monomialEqPowerset (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    mvPolyAux_25 s (monomial (finProdEquiv J) a) = ∑ I ∈ J.powerset, monomial (finProdEquiv I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (blockSizeAddLeAdd j)) := by
  rw [mvPolyAux_25, aeval_monomial, prodEq_38]
  have haddAux : ∀ j : Fin (r * k), (C (s (blockSizeAddLeAdd j)) + X (blockSizeAddLeAdd j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (blockSizeAddLeAdd j) + C (s (blockSizeAddLeAdd j)) := fun _ => add_comm _ _
  simp only [haddAux]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX : ∏ j ∈ I, (X (blockSizeAddLeAdd j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (finProdEquiv I) 1 := by
    rw [finProdEquiv, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast, ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]
/-- 求出 mvPolyAux_25 s (mvPolyAux_114 c) 的等价表达式。 -/ theorem mvPolyEqMonom (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    mvPolyAux_25 s (mvPolyAux_114 c) = ∑ I, monomial (finProdEquiv I) (mvPolyAux_106 s c I) := by
  have h1 : mvPolyAux_25 s (mvPolyAux_114 c) = ∑ J, mvPolyAux_25 s (monomial (finProdEquiv J) (c J)) := map_sum (aeval _) _ _
  rw [h1]
  simp_rw [monomialEqPowerset, mvPolyAux_106, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have hpowA : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [hpowA, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold phaseAux
  split_ifs
  · rfl
  · simp
/-- 改写后证明左端表达式等于 aeval s (mvPolyAux_114 c)。 -/ theorem valueEqAeval_2 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    valueAux (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (mvPolyAux_114 c) := by
  rw [valueAux, mvPolyAux_114, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prodEq_38, phaseAux, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]
end ExpSr
end Arithmetic.AllDegreesForm.ProdFinsetSumIndexSdiffEmptyTheory
end
end

section -- P.M93230
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
/-- 求出 (p * q).coeff μ 的等价表达式。 -/ private theorem coeffEq_135 {σ R : Type*} [CommRing R] {μ : σ →₀ ℕ}
    (hμ : μ.degree = 1) (p q : MvPolynomial σ R) : (p * q).coeff μ = p.coeff 0 * q.coeff μ + p.coeff μ * q.coeff 0 := by
  classical
  have h0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hanti : Finset.HasAntidiagonal.antidiagonal μ = {(0, μ), (μ, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro rfl
      rw [map_add] at hμ
      rcases (by omega : a.degree = 0 ∨ b.degree = 0) with h | h
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [coeff_mul, hanti, Finset.sum_pair (by simp [Ne.symm h0])]
/-- 用归纳法证明左端表达式等于 aeval s P。 -/ private theorem constantCoeffEqAeval_2 {σ R : Type*} [CommRing R] (s : σ → R)
    (P : MvPolynomial σ ℤ) : constantCoeff (aeval (fun i => C (s i) + X i) P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
/-- 分情况证明条件 NumFieldMvPolyCond_78。 -/ theorem mvPolyMvPoly_4 : NumFieldMvPolyCond_78 := by
  intro F _ _ r n s i t ω L δ hω hL hδ μ hμ
  have hT0Aux : ∀ P : MvPolynomial (Fin r) ℤ, (mvPolyAux_25 s P).coeff 0 = aeval s P := fun P => by
    exact constantCoeffEqAeval_2 s P
  have hValueNonneg_22 : ∀ j, aeval s (X i * ω j - ∑ k, C (t j k) * ω k) = 0 := fun j => by
    simp [hω j]
  have hsum : mvPolyAux_25 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j) = ∑ j, mvPolyAux_25 s (X i * ω j - ∑ k, C (t j k) * ω k) * mvPolyAux_25 s (L j) := by
    simp only [mvPolyAux_25, map_sum, map_mul]
  rw [hsum]
  rcases (by omega : μ.degree = 0 ∨ μ.degree = 1) with h | h
  · rw [Finsupp.degree_eq_zero_iff] at h
    subst h
    simp only [← constantCoeff_eq, map_sum, map_mul, constantCoeff_X, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [constantCoeff_eq, hT0Aux, hValueNonneg_22, zero_mul]
  · simp only [coeff_sum, coeffEq_135 h, hT0Aux, hValueNonneg_22, zero_mul, zero_add]
    have hμ0 : (0 : Fin r →₀ ℕ) ≠ μ := by rintro rfl; simp at h
    have hlinAux : ∀ j, (mvPolyAux_25 s (X i * ω j - ∑ k, C (t j k) * ω k)).coeff μ = (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
          s i * (mvPolyAux_25 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ := by
      intro j
      have e : mvPolyAux_25 s (X i * ω j - ∑ k, C (t j k) * ω k) = (C (s i) + X i) * mvPolyAux_25 s (ω j) - ∑ k, C (t j k : 𝓞 F) * mvPolyAux_25 s (ω k) := by
        simp [mvPolyAux_25]
      rw [e, coeff_sub, coeffEq_135 h, coeff_sum]
      simp only [coeff_C_mul]
      simp [coeff_C, coeff_X, hμ0, hT0Aux]
      ring
    have hr : (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff 0 * (X i : MvPolynomial (Fin r) (𝓞 F)).coeff μ + (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff μ *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff 0 = if Finsupp.single i 1 = μ then δ else 0 := by
      simp [coeff_C, coeff_X, hμ0]
    have key : ∑ j, (s i * (mvPolyAux_25 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ) * aeval s (L j) = 0 := by
      have e : ∀ j, (s i * (mvPolyAux_25 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ) * aeval s (L j) =
          (∑ k, (t k j : 𝓞 F) * aeval s (L k)) * (mvPolyAux_25 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ * aeval s (L j) := by
        intro j
        rw [← hL j]
        simp only [sub_mul, Finset.sum_mul]
        ring
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, sub_eq_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hsplit : ∀ j, ((if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
        s i * (mvPolyAux_25 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ) *
          aeval s (L j) = (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) * aeval s (L j) + (s i * (mvPolyAux_25 s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ) * aeval s (L j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => by rw [hlinAux j, hsplit j], Finset.sum_add_distrib, key, (add_zero), hr]
    by_cases hi : Finsupp.single i 1 = μ <;> simp [hi, hδ]
/-- 由 mvPolyMvPoly_4 推出 NumFieldMvPolyCond_78。 -/ theorem arithmeticAllDegreesForm_21 : NumFieldMvPolyCond_78 := mvPolyMvPoly_4
end Arithmetic.AllDegreesForm
end
end

section -- P.M27820
noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial
/-- 化简后得到关于多元多项式的断言。 -/ private lemma mvPolyAux_334 {r : ℕ} (ℓ : ℝ) (k : ℕ) :
    DegreeOfCoeffCond ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 := by
  refine ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩
/-- 分情况证明关于指数函数的断言。 -/ private lemma mvPolyExp_3 {r : ℕ} (ℓ : ℝ) (i : Fin r) :
    DegreeOfCoeffCond ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ) := by
  classical
  refine ⟨fun j => ?_, fun μ => ?_⟩
  · rw [degreeOf_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs with h
    · subst h
      simp [Finsupp.degree_single]
    · simpa using (Real.exp_pos ℓ).le
/-- 逐步推得 DegreeOfCoeffCond ℓ k (P + Q) (B + B')。 -/ private lemma bAux {r : ℕ} {ℓ B B' : ℝ} {k : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
    (hP : DegreeOfCoeffCond ℓ k P B) (hQ : DegreeOfCoeffCond ℓ k Q B') : DegreeOfCoeffCond ℓ k (P + Q) (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P Q).trans (max_le (hP.1 i) (hQ.1 i)), fun μ => ?_⟩
  have hw : 0 ≤ Real.exp (ℓ * μ.degree) := (Real.exp_pos _).le
  calc |((P + Q).coeff μ : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|(P.coeff μ : ℝ)| + |(Q.coeff μ : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        rw [show ((P + Q).coeff μ : ℝ) = P.coeff μ + Q.coeff μ by simp]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
    _ = |(P.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) +
          |(Q.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (hP.2 μ) (hQ.2 μ)
/-- 逐步推得关于积的断言。 -/ private lemma degreeOfCMulLeCoeffCMul {r : ℕ} {ℓ B : ℝ} {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (n : ℤ)
    (hP : DegreeOfCoeffCond ℓ k P B) : DegreeOfCoeffCond ℓ k (C n * P) (|(n : ℝ)| * B) := by
  refine ⟨fun i => (degreeOf_C_mul_le P i n).trans (hP.1 i), fun μ => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.2 μ) (abs_nonneg _)
/-- 逐步推得 DegreeOfCoeffCond ℓ k' P B'。 -/ private lemma arithmeticAllDegreesForm_43 {r : ℕ} {ℓ B B' : ℝ} {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hk : k ≤ k') (hB : B ≤ B') (hP : DegreeOfCoeffCond ℓ k P B) : DegreeOfCoeffCond ℓ k' P B' := ⟨fun i => (hP.1 i).trans hk, fun μ => (hP.2 μ).trans hB⟩
/-- 由 mvPolyAux_334 推出 MvPolyExpCond_3。 -/ theorem mvPolyAux_652 : MvPolyExpCond_3 := fun _ _ _ ℓ _ _ =>
  ⟨mvPolyAux_334 ℓ _, mvPolyExp_3 ℓ, fun _ _ hP hQ => bAux hP hQ,
    fun _ n hP => degreeOfCMulLeCoeffCMul n hP, fun _ hk hB hP => arithmeticAllDegreesForm_43 hk hB hP⟩
/-- 由 mvPolyAux_652 推出 MvPolyExpCond_3。 -/ theorem mvPolyAux_293 : MvPolyExpCond_3 := mvPolyAux_652
end Arithmetic.AllDegreesForm
end
end
