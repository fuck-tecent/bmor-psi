import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators2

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

/- P.M96562 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.TraceMulEqOneCommOfEquiv
open NumberField Module MvPolynomial
section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 逐点定义univImage_2。 -/
def univImage_2 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  Finset.univ.image fun f : Fin r → Fin (k + 1) => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
/-- 用外延性验证属于univImage_2。 -/
lemma univImageMembership {k : ℕ} {μ : Fin r →₀ ℕ} (h : ∀ i, μ i ≤ k) : μ ∈ univImage_2 r k := by
  refine Finset.mem_image.2 ⟨fun i => ⟨μ i, Nat.lt_succ_of_le (h i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp
/-- 化简后证明基数的上界。 -/
lemma univImageLePow (k : ℕ) : (univImage_2 r k).card ≤ (k + 1) ^ r := by
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_univ]
/-- 改写后证明μ.degree恒等式。 -/
lemma finsuppEqSum_3 (μ : Fin r →₀ ℕ) : μ.degree = ∑ i, μ i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)
/-- 化简后证明共轭绝对值为零。 -/
private lemma houseEqZero_5 : house (0 : F) = 0 := by simp [house]
/-- 化简后证明共轭绝对值为一。 -/
private lemma houseEqOne_4 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
/-- 改写后证明supportHouse_3恒等式。 -/
private lemma houseEq_4 (ℓ : ℝ) {η : MvPolynomial (Fin r) F} {S : Finset (Fin r →₀ ℕ)}
    (h : η.support ⊆ S) :
    supportHouse_3 ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold supportHouse_3
  refine Finset.sum_subset h (fun μ _ hμ => ?_)
  rw [notMem_support_iff.mp hμ, houseEqZero_5, zero_mul]
/-- 由sum_nonneg推出supportHouse_3非负。 -/
lemma valueNonneg_41 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ supportHouse_3 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le
/-- 分情形证明指数的上界。 -/
lemma houseBound_5 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (μ : Fin r →₀ ℕ) :
    house (η.coeff μ) * Real.exp (ℓ * μ.degree) ≤ supportHouse_3 ℓ η := by
  by_cases hμ : μ ∈ η.support
  · exact Finset.single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hμ
  · rw [notMem_support_iff.mp hμ, houseEqZero_5, zero_mul]
    exact valueNonneg_41 ℓ η
/-- 改写后证明和式的上界。 -/
lemma addBound_36 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η + η') ≤ supportHouse_3 ℓ η + supportHouse_3 ℓ η' := by
  classical
  rw [houseEq_4 ℓ (support_add (p := η) (q := η')),
    houseEq_4 ℓ (Finset.subset_union_left (s₁ := η.support) (s₂ := η'.support)),
    houseEq_4 ℓ (Finset.subset_union_right (s₁ := η.support) (s₂ := η'.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (η + η').coeff μ = η.coeff μ + η'.coeff μ from by simp, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
/-- 改写后证明supportHouse_3恒等式。 -/
lemma unfoldSupportNegEq (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : supportHouse_3 ℓ (-η) = supportHouse_3 ℓ η := by
  unfold supportHouse_3
  rw [support_neg]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [coeff_neg]
  congr 1
  simp [house]
/-- 改写后证明差的上界。 -/
lemma subLeAdd_2 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η - η') ≤ supportHouse_3 ℓ η + supportHouse_3 ℓ η' := by
  rw [sub_eq_add_neg, ← unfoldSupportNegEq ℓ η']
  exact addBound_36 ℓ η (-η')
/-- 化简后证明supportHouse_3为零。 -/
private lemma supportHouseEqZero (ℓ : ℝ) : supportHouse_3 ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [supportHouse_3]
/-- 用归纳法证明和式的上界。 -/
lemma sumBound_13 (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, supportHouse_3 ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [supportHouseEqZero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (addBound_36 ℓ _ _).trans (add_le_add le_rfl ih)
/-- 改写后证明supportHouse_3的上界。 -/
lemma monomialLeHouse (ℓ : ℝ) (μ : Fin r →₀ ℕ) (x : F) :
    supportHouse_3 ℓ (monomial μ x) ≤ house x * Real.exp (ℓ * μ.degree) := by
  classical
  rw [houseEq_4 ℓ (support_monomial_subset (s := μ) (a := x)), Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
/-- 改写后证明supportHouse_3的上界。 -/
lemma mvPolyLeHouse (ℓ : ℝ) (x : F) : supportHouse_3 ℓ (C x : MvPolynomial (Fin r) F) ≤ house x := by
  rw [C_apply]
  refine (monomialLeHouse ℓ 0 x).trans ?_
  simp
/-- 改写后证明supportHouse_3至多为一。 -/
lemma mvPolyLeOne_3 (ℓ : ℝ) : supportHouse_3 ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  have := mvPolyLeHouse (r := r) ℓ (1 : F)
  rw [houseEqOne_4] at this
  simpa using this
/-- 改写后证明supportHouse_3的上界。 -/
lemma supportHouseLeExp_2 (ℓ : ℝ) (i : Fin r) : supportHouse_3 ℓ (X i : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
  have := monomialLeHouse (r := r) ℓ (Finsupp.single i 1) (1 : F)
  rw [houseEqOne_4, one_mul] at this
  simpa [X, Finsupp.degree_single] using this
/-- 整理多项式得乘积的上界。 -/
lemma mulBoundAux_10 (ℓ : ℝ) (η η' : MvPolynomial (Fin r) F) :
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
      ≤ house (η.coeff a) * house (η'.coeff b) * (Real.exp (ℓ * a.degree) * Real.exp (ℓ *
          b.degree)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring
/-- 用归纳法证明幂的上界。 -/
lemma powBoundAux_62 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (k : ℕ) :
    supportHouse_3 ℓ (η ^ k) ≤ supportHouse_3 ℓ η ^ k := by
  induction k with
  | zero => simpa using mvPolyLeOne_3 (F := F) (r := r) ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundAux_10 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (valueNonneg_41 ℓ η))
/-- 由mulBoundAux_10推出乘积的上界。 -/
lemma supportHouseLeHouse (ℓ : ℝ) (x : F) (η : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (C x * η) ≤ house x * supportHouse_3 ℓ η :=
  (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_right (mvPolyLeHouse ℓ x) (valueNonneg_41 ℓ η))
/-- 逐步推得supportHouse_3的上界。 -/
lemma supportHouseLePow_2 (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) (hP : DegreeOfCoeffCond ℓ k P
    B) :
    supportHouse_3 ℓ (map (Int.castRingHom F) P) ≤ (k + 1) ^ r * B := by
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
/-- 用归纳法证明乘积的上界。 -/
lemma prodBound_2 (ℓ : ℝ) {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∏ i ∈ S, f i) ≤ ∏ i ∈ S, supportHouse_3 ℓ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using mvPolyLeOne_3 (F := F) (r := r) ℓ
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mulBoundAux_10 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (valueNonneg_41 ℓ _))
/-- 改写后证明求值的上界。 -/
lemma aevalLeSupport_2 (ℓ : ℝ) (R : MvPolynomial (Fin r) F) (g : Fin r → MvPolynomial (Fin r) F) :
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
/-- 以求和定义icoAux_7。 -/
def icoAux_7 (m : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.Ico m (2 * m), x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : R)
/-- 化简后证明系数为零。 -/
private lemma mvPolyEqZero_18 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
    simp
/-- 化简后证明系数恒等式。 -/
private lemma coeffEq_70 (μ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff μ = f.coeff μ + g.coeff μ := by simp
/-- 化简后证明icoAux_7恒等式。 -/
lemma icoEq {S : Type} [CommRing S] (φ : R →+* S) (m : ℕ) (x : R) :
    φ (icoAux_7 m x) = icoAux_7 m (φ x) := by
  simp [icoAux_7, map_sum, map_mul, map_pow, map_sub, map_one, map_natCast]
/-- 分情形证明DegreeCoeffCond。 -/
lemma coeffMulSumEqZero {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond a f 0) (hg : DegreeCoeffCond b g
    0) :
    DegreeCoeffCond (a + b) (f * g) 0 := by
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
/-- 化简后证明DegreeCoeffCond。 -/
private lemma absurdNotLtZero_2 {a : ℕ} {f : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond a f 0)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCond a (f * g) 0 := by
  have h0 : DegreeCoeffCond 0 g 0 := fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  simpa using coeffMulSumEqZero hf h0
/-- 改写后证明DegreeCoeffCond。 -/
private lemma sumMembership_44 {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (hf : ∀ i ∈ S, DegreeCoeffCond a (f i) 0) : DegreeCoeffCond a (∑ i ∈ S, f i) 0 := by
  intro μ hμ
  rw [coeff_sum, mvPolyEqZero_18]
  exact Finset.sum_eq_zero fun i hi => by rw [hf i hi μ hμ, mvPolyEqZero_18]
/-- 用归纳法证明DegreeCoeffCond。 -/
lemma degreeFinsupp_2 {f : MvPolynomial (Fin r) R} (hf : constantCoeff f = 0) (k : ℕ) : DegreeCoeffCond k (f
    ^ k) 0 := by
  have h1 : DegreeCoeffCond 1 f 0 := by
    intro μ hμ
    have : μ.degree = 0 := by omega
    rw [(Finsupp.degree_eq_zero_iff μ).mp this, ← constantCoeff_eq, hf, mvPolyEqZero_18]
  induction k with
  | zero => exact fun μ hμ => absurd hμ (Nat.not_lt_zero _)
  | succ k ih => rw [pow_succ]; exact coeffMulSumEqZero ih h1
/-- 整理多项式得DegreeCoeffCond。 -/
lemma icoAux_5 (m : ℕ) {x : MvPolynomial (Fin r) R} (hx : constantCoeff x = 0)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCond m (icoAux_7 m x * g) 0 := by
  rw [icoAux_7, Finset.sum_mul]
  apply sumMembership_44
  intro k hk
  have hmkCore : m ≤ k := (Finset.mem_Ico.mp hk).1
  have hpowA : x ^ k = x ^ m * x ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hmkCore]
  rw [hpowA]
  have : x ^ m * x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial
      (Fin r) R) * g =
      x ^ m * (x ^ (k - m) * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin
          r) R) * g) := by
    ring
  rw [this]
  exact absurdNotLtZero_2 (degreeFinsupp_2 hx m) _
/-- 由整数约束推出DegreeCoeffCond。 -/
lemma icoAux_8 (m : ℕ) (hm : 1 ≤ m) {x : MvPolynomial (Fin r) R} (hx :
    constantCoeff x = 1)
    (g : MvPolynomial (Fin r) R) : DegreeCoeffCond m (icoAux_7 m x * g) g := by
  have hsplit : (1 : MvPolynomial (Fin r) R) = ∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) +
      icoAux_7 m x := by
    have h := add_pow x (1 - x) (2 * m - 1)
    rw [add_sub_cancel, one_pow, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)] at h
    rw [icoAux_7, Finset.sum_range_add_sum_Ico
      (fun k => x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R))
      (by omega : m ≤ 2 * m)]
    exact h
  have hy : constantCoeff (1 - x) = 0 := by rw [map_sub, map_one, hx, sub_self]
  have hlowAux : DegreeCoeffCond m ((∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g) 0
          := by
    rw [Finset.sum_mul]
    apply sumMembership_44
    intro k hk
    have hk' : k < m := Finset.mem_range.mp hk
    have hpowA : (1 - x) ^ (2 * m - 1 - k) = (1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpowA]
    have : x ^ k * ((1 - x) ^ m * (1 - x) ^ (2 * m - 1 - k - m)) *
        ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g = (1 - x) ^ m * (x ^ k *
        (1 - x) ^ (2 * m - 1 - k - m) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R) * g) := by
            ring
    rw [this]
    exact absurdNotLtZero_2 (degreeFinsupp_2 hy m) _
  intro μ hμ
  have h := hlowAux μ hμ
  have hg : g = (∑ k ∈ Finset.range m,
      x ^ k * (1 - x) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : MvPolynomial (Fin r) R)) * g +
      icoAux_7 m x * g := by
    rw [← add_mul, ← hsplit, one_mul]
  conv_rhs => rw [hg]
  rw [coeffEq_70, h, mvPolyEqZero_18, zero_add]
/-- 用归纳法证明求值恒等式。 -/
lemma powerSeriesEqEval (p : Fin r → R) (f : MvPolynomial (Fin r) R) :
    constantCoeff (aeval (fun i => C (p i) + X i) f) = eval p f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X, map_add, constantCoeff_C, constantCoeff_X,
        (add_zero)]
/-- 由整数约束推出icoAux_7的上界。 -/
lemma icoLeMul (m : ℕ) {x : MvPolynomial (Fin r) R} (i : Fin r) (hx : x.degreeOf
    i ≤ 1) :
    (icoAux_7 m x).degreeOf i ≤ 2 * m - 1 := by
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
/-- 改写后证明范数的上界。 -/
private lemma normLeHouse_6 (φ : F →+* ℂ) (x : F) : ‖φ x‖ ≤ house x := by
  rw [house_eq_sup']
  have := Finset.le_sup' (f := fun φ : F →+* ℂ => ‖φ x‖₊) (Finset.mem_univ φ)
  exact_mod_cast this
/-- 借助单调性证明Algebra.trace的上界。 -/
lemma traceLeFinrank (x : F) : |((Algebra.trace ℚ F x : ℚ) : ℝ)| ≤ finrank ℚ F * house x := by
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
/-- 改写后证明共轭绝对值的上界。 -/
lemma houseBound_6 (q : ℚ) : house (q : F) ≤ |(q : ℝ)| := by
  rw [house_eq_sup']
  have : (Finset.univ.sup' Finset.univ_nonempty fun φ : F →+* ℂ => ‖φ (q : F)‖₊) ≤ ‖(q : ℂ)‖₊ := by
    apply Finset.sup'_le
    intro φ _
    rw [map_ratCast]
  have h2 : ((‖(q : ℂ)‖₊ : NNReal) : ℝ) = |(q : ℝ)| := by
    rw [coe_nnnorm, Complex.norm_ratCast]
  rw [← h2]
  exact_mod_cast this
/-- 改写后证明该结论。 -/
lemma linearMapEqFinBasis (x : F) : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ x := by
  rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ)]
  rfl
open Classical in
/-- 分情形证明和式恒等式。 -/
lemma sumEq_113 (b b' : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (σ τ : F →ₐ[ℚ] ℂ) :
    ∑ i, τ (b' i) * σ (b i) = if τ = σ then 1 else 0 := by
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
  have e : Fin (finrank ℚ F) ≃ (F →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card ℚ F ℂ])
  have hNM : N * M = 1 := (Matrix.mul_eq_one_comm_of_equiv e).1 hMN
  have := congrFun (congrFun hNM σ) τ
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [M, N, Matrix.of_apply] at this
  rw [show (∑ i, τ (b' i) * σ (b i)) = ∑ i, σ (b i) * τ (b' i) from
    Finset.sum_congr rfl fun i _ => mul_comm _ _, this]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · simp [hστ, Ne.symm hστ]
/-- 化简后证明logRootDiscriminant非负。 -/
lemma valueNonneg_48 : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have : (1 : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast this
  simpa [Int.cast_abs] using this
/-- 由多项式不等式推出logAux_4非负。 -/
lemma valueNonneg_71 : 0 ≤ logAux_4 F := by
  unfold logAux_4 finrankExp
  have h0 := valueNonneg_48 (F := F)
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp h0
  have : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) := by
    have : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    nlinarith
  have := Real.log_nonneg this
  linarith
/-- 改写后证明对数非负。 -/
lemma logNonneg_12 : 0 ≤ Real.log (expLog F) := by
  unfold expLog
  rw [Real.log_exp]
  positivity
/-- 由整数约束推出indicator2的上界。 -/
lemma indicatorEqBound : 2 ≤ indicator2 F := by
  unfold indicator2; omega
/-- 由线性关系推出维数的上界。 -/
lemma finrankLeExp : (finrank ℚ F : ℝ) ≤ Real.exp (indicator2 F) := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.clog 2 (finrank ℚ F) ≤ 2 ^ indicator2 F :=
    Nat.pow_le_pow_right (by norm_num) (by unfold indicator2; omega)
  have h3 : (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ indicator2 F := by exact_mod_cast h1.trans h2
  have h4 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  calc (finrank ℚ F : ℝ) ≤ (2 : ℝ) ^ indicator2 F := h3
    _ ≤ Real.exp 1 ^ indicator2 F := pow_le_pow_left₀ (by norm_num) h4 _
    _ = Real.exp (indicator2 F) := by rw [← Real.exp_nat_mul, mul_one]
end Trace
end Arithmetic.AllDegreesForm.TraceMulEqOneCommOfEquiv
end
end

/- P.M70324 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial TraceMulEqOneCommOfEquiv
section Main
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 逐点验证求值恒等式。 -/
private lemma shiftEqAlgebraMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p : Fin r → A)
    (f : MvPolynomial (Fin r) A) :
    map φ (aeval (fun i => C (p i) + X i) f) = aeval (fun i => C (φ (p i)) + X i) (map φ f) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · ext x : 1; simp [algebraMap_eq]
  · funext i; simp
omit [NumberField F] in
/-- 逐点验证map恒等式。 -/
private lemma algebraMapEqAeval_17 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    map (algebraMap (𝓞 F) F) (mvPolyAux_25 s P) =
      aeval (fun i => C ((s i : 𝓞 F) : F) + X i) (map (Int.castRingHom F) P) := by
  rw [mvPolyAux_25, aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeN_2 (n : ℕ) : house (n : F) ≤ n := by
  have := house_intCast (K := F) (n : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this]; simp
end Main
section ProjectiveVarietiesMeasurableSet
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 用外延性验证map。 -/
private lemma toRingHomEq_6 (σ : F →ₐ[ℚ] ℂ) (Ψ : MvPolynomial (Fin r) F) (Q : MvPolynomial (Fin
    r) ℚ)
    (hQc : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν)) :
    map σ.toRingHom (map (algebraMap ℚ F) Q) = ∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ := by
  ext ν
  rw [coeff_map, coeff_map, coeff_sum, hQc]
  simp only [coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, eq_ratCast, linearMapEqFinBasis]
  rfl
/-- 改写后证明eval₂恒等式。 -/
private lemma evalEqAeval_26 (σ τ : F →ₐ[ℚ] ℂ) (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r)
    ℤ) :
    eval₂ (τ.toRingHom.comp (Int.castRingHom F)) (fun j => σ ((s j : 𝓞 F) : F)) P =
      σ ((aeval s P : 𝓞 F) : F) := by
  have h := eval₂_comp_left (σ.toRingHom.comp (algebraMap (𝓞 F) F)) (algebraMap ℤ (𝓞 F)) s P
  rw [aeval_def]
  have h2 : (σ.toRingHom.comp (algebraMap (𝓞 F) F)).comp (algebraMap ℤ (𝓞 F)) =
      τ.toRingHom.comp (Int.castRingHom F) := RingHom.ext_int _ _
  rw [h2] at h
  exact h.symm
open Classical in
/-- 改写后证明和式恒等式。 -/
private lemma constantCoeffEq_17 (σ τ : F →ₐ[ℚ] ℂ) (s : Fin r → 𝓞 F)
    (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (b' : Fin (finrank ℚ F) → F)
    (hSpanGtWithLp : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux s (c j) : 𝓞 F) : F)) = if i = j then 1 else
        0)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (aevalAux_95 : ∀ i, aeval s (Pi i) = valueAux s (c
        i)) :
    constantCoeff (aeval (fun i => C (σ ((s i : 𝓞 F) : F)) + X i)
      (map τ.toRingHom (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) = if τ = σ then 1 else 0
          := by
  classical
  rw [powerSeriesEqEval, eval_map,
    ← sumEq_113 (fun i => ((valueAux s (c i) : 𝓞 F) : F)) b' hSpanGtWithLp σ τ]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalEqAeval_26, aevalAux_95]
  rfl
omit [NumberField F] in
/-- 改写后证明和式恒等式。 -/
private lemma aevalEqMonomial_3 (σ : F →+* ℂ) (p : Fin r → F) (a : (Fin r →₀ ℕ) → F) (S : Finset (Fin
    r →₀ ℕ)) :
    aeval (fun i => C (σ (p i)) + X i) (map σ (∑ μ ∈ S, C (a μ) * ∏ i, (X i - C (p i)) ^ μ i)) =
      ∑ μ ∈ S, monomial μ (σ (a μ)) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [map_mul, map_prod, map_pow, map_sub, map_X, map_C, aeval_X, aeval_C, algebraMap_eq,
    (add_sub_cancel_left)]
  rw [monomial_eq, Finsupp.prod_fintype]
  intro i; simp
/-- 用反证法证明系数恒等式。 -/
private lemma aevalEqCoeff_8 (m : ℕ) (hm : 1 ≤ m) (s : Fin r → 𝓞 F)
    (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (b' : Fin (finrank ℚ F) → F)
    (hSpanGtWithLp : ∀ i j, Algebra.trace ℚ F (b' i * ((valueAux s (c j) : 𝓞 F) : F)) = if i = j then 1 else
        0)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (aevalAux_95 : ∀ i, aeval s (Pi i) = valueAux s (c i))
    (η : MvPolynomial (Fin r) (𝓞 F)) (Ψ : MvPolynomial (Fin r) F)
    (hΨ : Ψ = icoAux_7 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
      ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
        C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i)
    (Q : MvPolynomial (Fin r) ℚ) (hQc : ∀ ν, Q.coeff ν = Algebra.trace ℚ F (Ψ.coeff ν))
    (μ : Fin r →₀ ℕ) (hμ : μ.degree < m) :
    (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) (map (algebraMap ℚ F) Q)).coeff μ =
      ((η.coeff μ : 𝓞 F) : F) := by
  classical
  let σ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply σ.toRingHom.injective
  obtain ⟨T, hT⟩ : ∃ T : MvPolynomial (Fin r) ℂ →+* MvPolynomial (Fin r) ℂ,
      T = (aeval (fun i => C (σ ((s i : 𝓞 F) : F)) + X i) :
        MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ).toRingHom := ⟨_, rfl⟩
  have h1 : σ.toRingHom ((aeval (fun i => C ((s i : 𝓞 F) : F) + X i)
      (map (algebraMap ℚ F) Q)).coeff μ) = (T (∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ)).coeff μ := by
    rw [← coeff_map, shiftEqAlgebraMap, toRingHomEq_6 σ Ψ Q hQc, hT]
    rfl
  have h2 : T (∑ τ : F →ₐ[ℚ] ℂ, map τ.toRingHom Ψ) = ∑ τ : F →ₐ[ℚ] ℂ,
      icoAux_7 m (T (map τ.toRingHom (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)))) *
        T (map τ.toRingHom (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
          C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i)) := by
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
    erw [aevalEqMonomial_3 σ.toRingHom (fun i => ((s i : 𝓞 F) : F)) (fun μ => ((η.coeff μ : 𝓞 F) :
        F))]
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
/-- 由整数约束推出乘积的上界。 -/
private lemma mulBoundAux_198 (m : ℕ) (s : Fin r → 𝓞 F) (b' : Fin (finrank ℚ F) → F)
    (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ) (hPi : ∀ i j, (Pi i).degreeOf j ≤ 1)
    (η : MvPolynomial (Fin r) (𝓞 F)) (Ψ : MvPolynomial (Fin r) F)
    (hΨ : Ψ = icoAux_7 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
      ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
        C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) :
    ∀ ν ∈ Ψ.support, ∀ i, ν i ≤ 3 * m := by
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
/-- 清分母后证明和式的上界。 -/
private lemma supportHouseLeFinrank (ℓ G : ℝ) (hG : 0 < G) (b' : Fin (finrank ℚ F) → F)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (Pi : Fin (finrank ℚ F) → MvPolynomial (Fin r) ℤ)
    (hPi : ∀ i, DegreeOfCoeffCond ℓ 1 (Pi i) (2 * G)) :
    supportHouse_3 ℓ (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) ≤ 8 * finrank ℚ F * 2 ^ r := by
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
/-- 由线性关系推出supportHouse_3的上界。 -/
private lemma supportHouseBound_30 (ℓ : ℝ) (m : ℕ) (hm : 1 ≤ m) (L : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (icoAux_7 m L) ≤ (1 + 2 * supportHouse_3 ℓ L) ^ (2 * m - 1) := by
  have hIdealDistinct_7 := valueNonneg_41 ℓ L
  have hSupportHouseEq : supportHouse_3 ℓ (1 - L) ≤ 1 + supportHouse_3 ℓ L :=
    (subLeAdd_2 _ _ _).trans (by linarith [mvPolyLeOne_3 (F := F) (r := r) ℓ])
  have hValueNonnegEq_12 := valueNonneg_41 ℓ (1 - L)
  have htermA : ∀ k, supportHouse_3 ℓ (L ^ k * (1 - L) ^ (2 * m - 1 - k) *
      ((2 * m - 1).choose k : MvPolynomial (Fin r) F)) ≤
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
  calc _ ≤ ∑ k ∈ Finset.Ico m (2 * m), supportHouse_3 ℓ (L ^ k * (1 - L) ^ (2 * m - 1 - k) *
        ((2 * m - 1).choose k : MvPolynomial (Fin r) F)) := sumBound_13 _ _ _
    _ ≤ ∑ k ∈ Finset.Ico m (2 * m),
        supportHouse_3 ℓ L ^ k * supportHouse_3 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) :=
        Finset.sum_le_sum fun k _ => htermA k
    _ ≤ ∑ k ∈ Finset.range (2 * m - 1 + 1),
        supportHouse_3 ℓ L ^ k * supportHouse_3 ℓ (1 - L) ^ (2 * m - 1 - k) * ((2 * m - 1).choose k : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro k _ _; positivity
    _ = (supportHouse_3 ℓ L + supportHouse_3 ℓ (1 - L)) ^ (2 * m - 1) := (add_pow _ _ _).symm
    _ ≤ (1 + 2 * supportHouse_3 ℓ L) ^ (2 * m - 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
/-- 由线性关系推出和式的上界。 -/
private lemma supportHouseLePow (ℓ B : ℝ) (hB : 0 ≤ B) (m : ℕ) (hm : 1 ≤ m) (s : Fin r → 𝓞 F)
    (hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (η : MvPolynomial (Fin r) (𝓞 F))
    (hη : DegreeHouseCond ℓ m η B) :
    supportHouse_3 ℓ (∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
      C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤ m ^ r * (2 ^ m * B)
          := by
  refine (sumBound_13 _ _ _).trans ?_
  have hXs : ∀ i, supportHouse_3 ℓ (X i - C ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) F) ≤
      2 * Real.exp ℓ := by
    intro i
    refine (subLeAdd_2 _ _ _).trans ?_
    linarith [supportHouseLeExp_2 (F := F) ℓ i, mvPolyLeHouse (F := F) (r := r) ℓ ((s i : 𝓞 F) : F), hsF i]
  have htermA : ∀ μ ∈ η.support.filter (fun μ => μ.degree < m),
      supportHouse_3 ℓ (C ((η.coeff μ : 𝓞 F) : F) * ∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤
        2 ^ m * B := by
    intro μ hμ
    have hμm := (Finset.mem_filter.mp hμ).2
    refine (supportHouseLeHouse _ _ _).trans ?_
    have hprodA : supportHouse_3 ℓ (∏ i, (X i - C ((s i : 𝓞 F) : F)) ^ μ i) ≤
        (2 * Real.exp ℓ) ^ μ.degree := by
      rw [finsuppEqSum_3, ← Finset.prod_pow_eq_pow_sum]
      refine (prodBound_2 _ _ _).trans ?_
      exact Finset.prod_le_prod₀ (fun i _ => valueNonneg_41 _ _) fun i _ =>
        (powBoundAux_62 _ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 _ _) (hXs i) _)
    calc house ((η.coeff μ : 𝓞 F) : F) * supportHouse_3 ℓ _
        ≤ house ((η.coeff μ : 𝓞 F) : F) * (2 * Real.exp ℓ) ^ μ.degree :=
          mul_le_mul_of_nonneg_left hprodA (house_nonneg _)
      _ = 2 ^ μ.degree * (house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)) := by
          rw [mul_pow, mul_comm ℓ, Real.exp_nat_mul]; ring
      _ ≤ 2 ^ m * B :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hμm.le) (hη μ hμm)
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
  calc _ ≤ ∑ _μ ∈ η.support.filter (fun μ => μ.degree < m), 2 ^ m * B := Finset.sum_le_sum htermA
    _ = (η.support.filter (fun μ => μ.degree < m)).card * (2 ^ m * B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m ^ r * (2 ^ m * B) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hB)
        exact_mod_cast hcard
/-- 由线性关系推出幂的上界。 -/
private lemma powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
/-- 由多项式不等式推出求值的上界。 -/
private lemma supportHouseLeExp_10 (m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ)
    (hsF : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (hℓ : 0 ≤ ℓ) (hMulBound_27 : ℓ * r ≤ Λ)
    (hr : (r : ℝ) ≤ Λ) (R : MvPolynomial (Fin r) F) (hR : R.support ⊆ univImage_2 r (3 * m))
    (hDegreeLeMul : ∀ ν ∈ R.support, ν.degree ≤ r * (3 * m)) (houseCoeff : ∀ ν, house (R.coeff ν) ≤ 1 / 2) :
    supportHouse_3 ℓ (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) R) ≤ Real.exp (10 * m * Λ) := by
  refine (aevalLeSupport_2 _ _ _).trans ?_
  have hg : ∀ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) F) ≤
      2 * Real.exp ℓ := fun i => (addBound_36 _ _ _).trans
    (by linarith [supportHouseLeExp_2 (F := F) ℓ i, mvPolyLeHouse (F := F) (r := r) ℓ ((s i : 𝓞 F) : F),
        hsF i])
  have lamAux_79 : 1 ≤ 2 * Real.exp ℓ := by linarith [Real.one_le_exp hℓ]
  have htermA : ∀ ν ∈ R.support, house (R.coeff ν) *
      ∏ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i ≤ 1 / 2 * (2 * Real.exp ℓ) ^ (r * (3 * m))
          := by
    intro ν hν
    refine mul_le_mul (houseCoeff ν) ?_ (Finset.prod_nonneg fun i _ => pow_nonneg (valueNonneg_41 _ _) _)
      (by norm_num)
    calc ∏ i, supportHouse_3 ℓ (C ((s i : 𝓞 F) : F) + X i) ^ ν i ≤ ∏ i, (2 * Real.exp ℓ) ^ ν i :=
          Finset.prod_le_prod₀ (fun i _ => pow_nonneg (valueNonneg_41 _ _) _) fun i _ =>
            pow_le_pow_left₀ (valueNonneg_41 _ _) (hg i) _
      _ = (2 * Real.exp ℓ) ^ ν.degree := by rw [finsuppEqSum_3, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := pow_le_pow_right₀ lamAux_79 (hDegreeLeMul ν hν)
  have hcard : (R.support.card : ℝ) ≤ (3 * m + 1) ^ r := by
    exact_mod_cast (Finset.card_le_card hR).trans (univImageLePow _)
  have hA : ((3 * m + 1 : ℝ)) ^ r ≤ Real.exp (3 * m * r) := by
    rw [show (3 * m * r : ℝ) = r * (3 * m) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 * m : ℝ)]) r
  have hB2 : (2 * Real.exp ℓ) ^ (r * (3 * m)) ≤ Real.exp (3 * m * r + 3 * m * Λ) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have := powLeExp_4 (r * (3 * m))
    calc (2 : ℝ) ^ (r * (3 * m)) * Real.exp (((r * (3 * m) : ℕ) : ℝ) * ℓ)
        ≤ Real.exp ((r * (3 * m) : ℕ)) * Real.exp (((r * (3 * m) : ℕ) : ℝ) * ℓ) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = Real.exp (3 * m * r + 3 * m * (ℓ * r)) := by rw [← Real.exp_add]; push_cast; ring_nf
      _ ≤ Real.exp (3 * m * r + 3 * m * Λ) := by
          gcongr
  have hΛ : 0 ≤ Λ := le_trans (Nat.cast_nonneg r) hr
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
/-- 由多项式不等式推出维数的上界。 -/
private lemma finrankLeExp_2 (m : ℕ) (hm : 1 ≤ m) :
    (finrank ℚ F : ℝ) * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m)) ≤
      Real.exp (30 * m ^ 3 * (r + indicator2 F)) := by
  have hd1Core : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDBound := finrankLeExp (F := F)
  have hD2Core : (2 : ℝ) ≤ indicator2 F := by exact_mod_cast indicatorEqBound (F := F)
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
  have hPowEqSubfield : (1 + 16 * (finrank ℚ F : ℝ) * 2 ^ r) ^ (2 * m - 1) ≤
      Real.exp (2 * m * (5 + r + indicator2 F)) := by
    calc _ ≤ Real.exp (5 + r + indicator2 F) ^ (2 * m - 1) := pow_le_pow_left₀ (by positivity) ha _
      _ = Real.exp (((2 * m - 1 : ℕ) : ℝ) * (5 + r + indicator2 F)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (2 * m * (5 + r + indicator2 F)) := by
          gcongr
          rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hMLeR_2 : (m : ℝ) ^ r ≤ Real.exp (m * r) := by
    rw [show (m * r : ℝ) = r * m by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  calc (finrank ℚ F : ℝ) * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m))
      ≤ Real.exp (indicator2 F) * (Real.exp (2 * m * (5 + r + indicator2 F)) *
          (Real.exp (m * r) * Real.exp m)) := by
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
/-- 用反证法证明该结论。 -/
theorem eqZeroOrPosAbsurd_3 : ArithAllDegreesFormCond_30 := by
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
      Ψ = icoAux_7 m (∑ i, C (b' i) * map (Int.castRingHom F) (Pi i)) *
        ∑ μ ∈ η.support.filter (fun μ => μ.degree < m),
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
  have hSupportHouseBound : supportHouse_3 ℓ Ψ ≤
      (1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * (2 ^ m * B)) := by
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
  · have hcoe : (((η - mvPolyAux_25 s P).coeff μ : 𝓞 F) : F) =
        (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) R).coeff μ := by
      rw [coeff_sub, hR, map_sub, coeff_sub,
        aevalEqCoeff_8 m hm s c b' hSpanGtWithLp Pi aevalAux_95 η Ψ hΨ Q hQc μ hμ, ← algebraMapEqAeval_17, coeff_map]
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
        have h2 : |((Algebra.trace ℚ F (Ψ.coeff ν) : ℚ) : ℝ) -
            ((round (Algebra.trace ℚ F (Ψ.coeff ν)) : ℤ) : ℝ)| ≤ 1 / 2 := by
          have h1Core := (Rat.cast_le (K := ℝ)).mpr h1
          push_cast at h1Core
          exact h1Core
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
          ≤ (finrank ℚ F * house (Ψ.coeff ν) + 1 / 2) * Real.exp (ℓ * ν.degree) :=
            mul_le_mul_of_nonneg_right (by linarith) hE0.le
        _ = finrank ℚ F * (house (Ψ.coeff ν) * Real.exp (ℓ * ν.degree)) +
            1 / 2 * Real.exp (ℓ * ν.degree) := by ring
        _ ≤ finrank ℚ F * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * (2 ^ m * B))) +
            1 / 2 * Real.exp (3 * m * Λ) := by gcongr
        _ = (finrank ℚ F * ((1 + 16 * finrank ℚ F * 2 ^ r) ^ (2 * m - 1) * (m ^ r * 2 ^ m))) * B +
            1 / 2 * Real.exp (3 * m * Λ) := by ring
        _ ≤ Real.exp (30 * m ^ 3 * (r + indicator2 F)) * B + Real.exp (3 * m * Λ) := by
            gcongr
            linarith [Real.exp_pos (3 * m * Λ)]
    · rw [hPc, notMem_support_iff.mp hν, map_zero, round_zero, Int.cast_zero, abs_zero, zero_mul]
      positivity
end Arithmetic.AllDegreesForm
end
end

/- P.M46165 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DerivationCharZeroCond
open NumberField Module Arithmetic.AllDegreesForm
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
lemma houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _
/-- 改写后证明共轭绝对值的上界。 -/
lemma houseLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)
/-- 逐步推得Algebra.trace的上界。 -/
lemma traceFinrank (y : F) :
    |((Algebra.trace ℚ F y : ℚ) : ℝ)| ≤ finrank ℚ F * house y := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := y)
  have h1 : |((Algebra.trace ℚ F y : ℚ) : ℝ)| =
      ‖algebraMap ℚ ℂ (Algebra.trace ℚ F y)‖ := by
    rw [eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h1, h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ y‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house y :=
        Finset.sum_le_sum fun σ _ => norm_embedding_le_house y (σ : F →+* ℂ)
    _ = finrank ℚ F * house y := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
/-- 改写后证明共轭绝对值的上界。 -/
lemma houseBound_6 (q : ℚ) : house (q : F) ≤ |(q : ℝ)| := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
/-- 由多项式不等式推出所需的n存在。 -/
lemma finrankBound_63 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : HouseFinrankCond_2 b G)
    (ξ : F) : ∃ n : Fin (finrank ℚ F) → ℤ, (∀ i, |(n i : ℝ)| ≤ 4 * finrank ℚ F * house ξ + 1) ∧
      house (ξ - ∑ i, (n i : F) * (b i : F)) ≤ 2 * finrank ℚ F * G := by
  obtain ⟨tendstoAux_16, b', hSpanGtWithLp, hb'⟩ := hb
  have hli : LinearIndependent ℚ (fun i => (b i : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun z => Algebra.trace ℚ F (b' i * z)) hg
    simpa [Finset.mul_sum, map_sum, map_smul, hSpanGtWithLp] using this
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp)
  have hB : ∀ i, B i = (b i : F) := fun i => by simp [B]
  have hrepr : ∀ j, B.repr ξ j = Algebra.trace ℚ F (b' j * ξ) := by
    intro j
    conv_rhs => rw [← B.sum_repr ξ]
    simp [Finset.mul_sum, map_sum, hB, hSpanGtWithLp]
  refine ⟨fun i => ⌊B.repr ξ i⌋, fun i => ?_, ?_⟩
  · have hHouseEqBy_5 : house (b' i) ≤ 4 := by
      have := hb' i
      nlinarith [house_nonneg (b' i)]
    have hr : |((B.repr ξ i : ℚ) : ℝ)| ≤ 4 * finrank ℚ F * house ξ := by
      rw [hrepr]
      calc _ ≤ finrank ℚ F * house (b' i * ξ) := traceFinrank _
        _ ≤ finrank ℚ F * (house (b' i) * house ξ) := by gcongr; exact house_mul_le _ _
        _ ≤ finrank ℚ F * (4 * house ξ) := by gcongr; exact house_nonneg _
        _ = 4 * finrank ℚ F * house ξ := by ring
    have h1 : (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) ≤ ((B.repr ξ i : ℚ) : ℝ) := by
      exact_mod_cast Int.floor_le (B.repr ξ i)
    have h2 : ((B.repr ξ i : ℚ) : ℝ) - 1 < (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by
      exact_mod_cast Int.sub_one_lt_floor (B.repr ξ i)
    have h3 : ((⌊B.repr ξ i⌋ : ℤ) : ℝ) = (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by push_cast; rfl
    rw [h3, abs_le]
    constructor <;> linarith [le_abs_self ((B.repr ξ i : ℚ) : ℝ), neg_abs_le ((B.repr ξ i : ℚ) : ℝ)]
  · have hsum : ξ - ∑ i, ((⌊B.repr ξ i⌋ : ℤ) : F) * (b i : F) =
        ∑ i, ((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F) := by
      nth_rewrite 1 [← B.sum_repr ξ]
      simp only [hB, Rat.smul_def, ← Finset.sum_sub_distrib, ← sub_mul, Int.fract]
      push_cast
      rfl
    rw [hsum]
    calc _ ≤ ∑ i, house (((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F)) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := Finset.sum_le_sum fun i _ => ?_
      _ = 2 * finrank ℚ F * G := by simp; ring
    have hq : |((Int.fract (B.repr ξ i) : ℚ) : ℝ)| ≤ 1 := by
      rw [abs_le]
      have h0 : (0 : ℝ) ≤ ((Int.fract (B.repr ξ i) : ℚ) : ℝ) := by
        exact_mod_cast Int.fract_nonneg _
      have h1 : ((Int.fract (B.repr ξ i) : ℚ) : ℝ) < 1 := by exact_mod_cast Int.fract_lt_one _
      constructor <;> linarith
    calc _ ≤ house ((Int.fract (B.repr ξ i) : ℚ) : F) * house (b i : F) := house_mul_le _ _
      _ ≤ 1 * (2 * G) :=
          mul_le_mul ((houseBound_6 _).trans hq) (tendstoAux_16 i) (house_nonneg _) zero_le_one
      _ = 2 * G := one_mul _
/-- 清分母后证明所需的n存在。 -/
lemma finrankBound_57 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : HouseFinrankCond_2 b G)
    (ρ M : 𝓞 F) (hM : M ≠ 0) (R : ℝ) (hR : ∀ w : InfinitePlace F, w (ρ : F) ≤ R * w (M : F)) :
    ∃ n : Fin (finrank ℚ F) → ℤ, (∀ i, |(n i : ℝ)| ≤ 4 * finrank ℚ F * R + 1) ∧
      ∀ w : InfinitePlace F,
        w ((ρ - M * ∑ i, (n i : 𝓞 F) * b i : 𝓞 F) : F) ≤ 2 * finrank ℚ F * G * w (M : F) := by
  have hM' : (M : F) ≠ 0 := by exact_mod_cast hM
  have hWMemM : ∀ w : InfinitePlace F, 0 < w (M : F) := fun w => w.pos_iff.mpr hM'
  have hq : house ((ρ : F) / M) ≤ R := houseLeR fun w => by
    rw [map_div₀, div_le_iff₀ (hWMemM w)]
    exact hR w
  obtain ⟨n, hn, hε⟩ := finrankBound_63 hG hb ((ρ : F) / M)
  refine ⟨n, fun i => (hn i).trans (by gcongr), fun w => ?_⟩
  have heq : ((ρ - M * ∑ i, (n i : 𝓞 F) * b i : 𝓞 F) : F) =
      (M : F) * ((ρ : F) / M - ∑ i, (n i : F) * (b i : F)) := by
    have hc : ∀ m : ℤ, ((m : 𝓞 F) : F) = (m : F) := fun m => by simp
    push_cast
    simp only [hc]
    field_simp
  rw [heq, map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((houseBound w _).trans hε) (hWMemM w).le
/-- 用归纳法证明和式恒等式。 -/
lemma testBitEqK (D k : ℕ) (hk : k < 2 ^ D) :
    ∑ i : Fin D, (if k.testBit i then 2 ^ (i : ℕ) else 0) = k := by
  induction D generalizing k with
  | zero => simp at hk; simp [hk]
  | succ D ih =>
    rw [Fin.sum_univ_succ]
    have hk2Aux : k / 2 < 2 ^ D := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hk; exact hk
    have h := ih (k / 2) hk2Aux
    have hs : ∑ i : Fin D,
        (if k.testBit (i.succ : ℕ) then 2 ^ ((i.succ : Fin (D + 1)) : ℕ) else 0) =
        2 * ∑ i : Fin D, (if (k / 2).testBit i then 2 ^ (i : ℕ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.testBit_add_one, pow_succ]
      split_ifs <;> ring
    rw [hs, h]
    simp only [Fin.val_zero, Nat.testBit_zero, pow_zero]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega
omit [NumberField F] in
/-- 借助单调性证明指数的上界。 -/
lemma expBound_54 {n : ℕ} (f : Fin n → 𝓞 F) (w : InfinitePlace F) (E : ℝ)
    (x : Fin n → ℝ) (hE : 0 ≤ E)
    (h : ∀ j, E * Real.exp (-x j) ≤ w (f j : F) ∧ w (f j : F) ≤ 4 * E * Real.exp (-x j)) :
    E ^ n * Real.exp (-∑ j, x j) ≤ w ((∏ j, f j : 𝓞 F) : F) ∧
      w ((∏ j, f j : 𝓞 F) : F) ≤ (4 * E) ^ n * Real.exp (-∑ j, x j) := by
  have hw : w ((∏ j, f j : 𝓞 F) : F) = ∏ j, w (f j : F) := by
    rw [show ((∏ j, f j : 𝓞 F) : F) = ∏ j, (f j : F) by push_cast; rfl]
    exact map_prod w.1 _ _
  have hl : E ^ n * Real.exp (-∑ j, x j) = ∏ j, (E * Real.exp (-x j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.sum_neg_distrib]
  have hu : (4 * E) ^ n * Real.exp (-∑ j, x j) = ∏ j, (4 * E * Real.exp (-x j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.sum_neg_distrib]
  rw [hw, hl, hu]
  constructor
  · gcongr with j
    · exact (h j).1
  · gcongr with j
    · exact (h j).2
/-- 改写后证明Algebra.norm的上界。 -/
lemma normBoundAux_11 (a : 𝓞 F) (ha : a ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℚ (a : F) : ℚ) : ℝ)| := by
  rw [← Algebra.coe_norm_int]
  have h : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ a| := Int.one_le_abs h
  push_cast
  exact_mod_cast h1
/-- 由线性关系推出InfinitePlace等条件同时成立。 -/
lemma infinitePlaceLeFinrank_2 (a : 𝓞 F) (ha : a ≠ 0) (A : ℝ) (hA : house (a : F) ≤ Real.exp A) :
    (∀ w : InfinitePlace F, 0 < w (a : F) ∧ 0 ≤ A - Real.log (w (a : F))) ∧
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - Real.log (w (a : F))) ≤ finrank ℚ F * A := by
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  have hpos : ∀ w : InfinitePlace F, 0 < w (a : F) := fun w => InfinitePlace.pos_iff.mpr ha'
  refine ⟨fun w => ⟨hpos w, ?_⟩, ?_⟩
  · have h1 : w (a : F) ≤ Real.exp A := (houseBound w _).trans hA
    have h2 := Real.log_le_log (hpos w) h1
    rw [Real.log_exp] at h2
    linarith
  · have diffExp : Real.log (∏ w : InfinitePlace F, w (a : F) ^ w.mult) =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) := by
      rw [Real.log_prod (fun w _ => pow_ne_zero _ (hpos w).ne')]
      simp [Real.log_pow]
    have hgeAux : 0 ≤ Real.log (∏ w : InfinitePlace F, w (a : F) ^ w.mult) := by
      rw [InfinitePlace.prod_eq_abs_norm]
      exact Real.log_nonneg (by exact_mod_cast normBoundAux_11 a ha)
    have hd : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - Real.log (w (a : F))) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * A -
          ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hsplit, hd, ← diffExp]
    linarith
/-- 借助单调性证明所需的z存在。 -/
lemma coeffNe (a : 𝓞 F) (ha : a ≠ 0) (A : ℝ) (hA : house (a : F) ≤ Real.exp A) :
    ∃ z : 𝓞 F, ∀ w : InfinitePlace F, finrankExp F * Real.exp A ≤ w ((a * z : 𝓞 F) : F) ∧
      w ((a * z : 𝓞 F) : F) ≤ 3 * finrankExp F * Real.exp A := by
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F) with hIdef
  have hI : I ≠ 0 := by
    rw [hIdef, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact ha'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (fun _ => Real.exp A) w ^ w.mult := by
    rw [hIdef, FractionalIdeal.absNorm_span_singleton]
    have h := InfinitePlace.prod_eq_abs_norm (a : F)
    push_cast at h ⊢
    rw [← h]
    gcongr with w
    exact (houseBound w _).trans hA
  obtain ⟨u, hu, hb⟩ := hnormValuePos F I (fun _ => Real.exp A) hI (fun _ => Real.exp_pos A) hnorm
  obtain ⟨z, hz⟩ := (FractionalIdeal.mem_spanSingleton _).mp hu
  refine ⟨z, fun w => ?_⟩
  have hzu : ((a * z : 𝓞 F) : F) = u := by
    rw [← hz, Algebra.smul_def, mul_comm]
    push_cast
    rfl
  rw [hzu]
  exact hb w
/-- 由线性关系推出所需的u存在。 -/
lemma infinitePlaceLeExp (A : ℝ) (x : InfinitePlace F → ℝ)
    (hx : ∑ w : InfinitePlace F, (w.mult : ℝ) * x w ≤ finrank ℚ F * A) :
    ∃ u : 𝓞 F, ∀ w : InfinitePlace F, finrankExp F * Real.exp (A - x w) ≤ w (u : F) ∧
      w (u : F) ≤ 3 * finrankExp F * Real.exp (A - x w) := by
  have hd : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hnorm :
      ((FractionalIdeal.absNorm (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (fun w => Real.exp (A - x w)) w ^ w.mult := by
    rw [FractionalIdeal.absNorm_one]
    simp only [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    push_cast
    apply Real.one_le_exp
    have hsplit : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - x w) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * A - ∑ w : InfinitePlace F, (w.mult : ℝ) * x w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hsplit, hd]
    linarith
  obtain ⟨u, hu, hb⟩ := hnormValuePos F 1 (fun w => Real.exp (A - x w)) one_ne_zero
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  refine ⟨y, fun w => ?_⟩
  have hyuAux : ((y : 𝓞 F) : F) = u := hy
  rw [hyuAux]
  exact hb w
/-- 用归纳法证明所需的n存在。 -/
lemma rangeEq_32 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : HouseFinrankCond_2 b G)
    (M : ℕ → 𝓞 F) (hM : ∀ k, M k ≠ 0) (R H : ℝ)
    (infinitePlaceAux_41 : ∀ k (w : InfinitePlace F), w (M k : F) ≤ R * w (M (k + 1) : F))
    (y : 𝓞 F) (hy : ∀ w : InfinitePlace F, w (y : F) ≤ H * w (M 0 : F)) (K : ℕ) :
    ∃ (n : ℕ → Fin (finrank ℚ F) → ℤ) (ρ : 𝓞 F),
      y = ∑ k ∈ Finset.range (K + 1), M k * ∑ i, (n k i : 𝓞 F) * b i + ρ ∧
      (∀ w : InfinitePlace F, w (ρ : F) ≤ 2 * finrank ℚ F * G * w (M K : F)) ∧
      ∀ k i, |(n k i : ℝ)| ≤ 4 * finrank ℚ F * max H (2 * finrank ℚ F * G * R) + 1 := by
  have hd : (0 : ℝ) ≤ 4 * finrank ℚ F := by positivity
  induction K with
  | zero =>
    obtain ⟨n₀, hn₀, hρ⟩ := finrankBound_57 hG hb y (M 0) (hM 0) H hy
    refine ⟨fun _ => n₀, y - M 0 * ∑ i, (n₀ i : 𝓞 F) * b i, ?_, hρ, fun _ i => ?_⟩
    · simp
    · have := mul_le_mul_of_nonneg_left (le_max_left H (2 * finrank ℚ F * G * R)) hd
      linarith [hn₀ i]
  | succ K ih =>
    obtain ⟨n, ρ, hy', hρ, hn⟩ := ih
    have hR : ∀ w : InfinitePlace F, w (ρ : F) ≤ (2 * finrank ℚ F * G * R) * w (M (K + 1) : F) := by
      intro w
      have h2 : (0 : ℝ) ≤ 2 * finrank ℚ F * G := by positivity
      calc w (ρ : F) ≤ 2 * finrank ℚ F * G * w (M K : F) := hρ w
        _ ≤ 2 * finrank ℚ F * G * (R * w (M (K + 1) : F)) :=
          mul_le_mul_of_nonneg_left (infinitePlaceAux_41 K w) h2
        _ = _ := by ring
    obtain ⟨n', hn', hLamBd4⟩ := finrankBound_57 hG hb ρ (M (K + 1)) (hM (K + 1)) _ hR
    refine ⟨fun k => if k = K + 1 then n' else n k,
      ρ - M (K + 1) * ∑ i, (n' i : 𝓞 F) * b i, ?_, hLamBd4, fun k i => ?_⟩
    · beta_reduce
      rw [Finset.sum_range_succ]
      simp only [ite_true]
      have hs : ∑ k ∈ Finset.range (K + 1),
          M k * ∑ i, ((if k = K + 1 then n' else n k) i : 𝓞 F) * b i =
          ∑ k ∈ Finset.range (K + 1), M k * ∑ i, (n k i : 𝓞 F) * b i := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≠ K + 1 := by simp at hk; omega
        simp only [hk', ite_false]
      rw [hs]
      nth_rw 1 [hy']
      ring
    · by_cases hk : k = K + 1
      · simp only [hk, ite_true]
        have := mul_le_mul_of_nonneg_left (le_max_right H (2 * finrank ℚ F * G * R)) hd
        linarith [hn' i]
      · simp only [hk, ite_false]
        exact hn k i
end Arithmetic.AllDegreesForm.DerivationCharZeroCond
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseBound_34 {F : Type} [Field F] [NumberField F] (x y : F) :
    house (x - y) ≤ house x + house y := by
  unfold house
  rw [map_sub]
  exact norm_sub_le _ _
/-- 由多项式不等式推出该量至少为一。 -/
private theorem oneLeMax {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hs : EqnMonicCond s ℓ Λ) : 1 ≤ Λ ∧ (r : ℝ) ≤ Λ := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    refine div_nonneg (Real.log_nonneg ?_) (by positivity)
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    have h' : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast h
    simpa using h'
  have hdiff : 0 ≤ logAux_4 F := by
    unfold logAux_4 finrankExp
    have he := Real.one_le_exp hdisc
    have hd2Core : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h1 : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) := by
      nlinarith
    linarith [Real.log_nonneg h1]
  have hPowLeJ_5 : 4 ≤ Real.log (expLog F) := by
    unfold expLog
    rw [Real.log_exp]
    nlinarith [Real.log_nonneg hd]
  have h := hs.size.2.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  constructor <;> linarith
/-- 化简后证明差恒等式。 -/
private theorem subEq_161 {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : mvPolyAux_25 s (P - Q) = mvPolyAux_25 s P - mvPolyAux_25 s Q := by
  simp only [mvPolyAux_25, map_sub]
/-- 化简后证明和式恒等式。 -/
private theorem addEq_76 {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : mvPolyAux_25 s (P + Q) = mvPolyAux_25 s P + mvPolyAux_25 s Q := by
  simp only [mvPolyAux_25, map_add]
/-- 由hμ推出DegreeHouseCond。 -/
private theorem ltOfLtOfLe_3 {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {a m : ℕ}
    {η : MvPolynomial (Fin r) (𝓞 F)} (ha : a ≤ m) (hB : B ≤ B') (h : DegreeHouseCond ℓ m η B) :
    DegreeHouseCond ℓ a η B' :=
  fun μ hμ => (h μ (lt_of_lt_of_le hμ ha)).trans hB
/-- 借助单调性证明DegreeHouseCond。 -/
private theorem coeffSubCoeff {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {m : ℕ}
    {η η' : MvPolynomial (Fin r) (𝓞 F)} (h : DegreeHouseCond ℓ m η B) (h' : DegreeHouseCond ℓ m η' B') :
    DegreeHouseCond ℓ m (η - η') (B + B') := by
  intro μ hμ
  rw [coeff_sub]
  have hsub : (((η.coeff μ - η'.coeff μ : 𝓞 F)) : F) = (η.coeff μ : F) - (η'.coeff μ : F) := by
    push_cast; rfl
  rw [hsub]
  calc house ((η.coeff μ : F) - (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree)
      ≤ (house (η.coeff μ : F) + house (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact houseBound_34 _ _
    _ = house (η.coeff μ : F) * Real.exp (ℓ * μ.degree)
        + house (η'.coeff μ : F) * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h μ hμ) (h' μ hμ)
/-- 化简后证明DegreeOfCoeffCond。 -/
private theorem mvPolyAux_334 {r : ℕ} {ℓ B : ℝ} (k : ℕ) (hB : 0 ≤ B) :
    DegreeOfCoeffCond ℓ k (0 : MvPolynomial (Fin r) ℤ) B :=
  ⟨fun i => by simp [degreeOf_zero], fun μ => by simpa using hB⟩
/-- 借助单调性证明DegreeOfCoeffCond。 -/
private theorem bAux {r : ℕ} {ℓ B B' B'' : ℝ} {k k' n : ℕ}
    {P P' : MvPolynomial (Fin r) ℤ} (h : DegreeOfCoeffCond ℓ k P B) (h' : DegreeOfCoeffCond ℓ k' P' B') (hk : k ≤ n)
    (hk' : k' ≤ n) (hB : B + B' ≤ B'') : DegreeOfCoeffCond ℓ n (P + P') B'' := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans
    (max_le ((h.1 i).trans hk) ((h'.1 i).trans hk')), fun μ => ?_⟩
  have hc : (P + P').coeff μ = P.coeff μ + P'.coeff μ := by simp
  rw [hc, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact abs_add_le _ _
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
        + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)
    _ ≤ B'' := hB
/-- 由多项式不等式推出指数的上界。 -/
private theorem expBound_33 {m a r : ℕ} {Λ C : ℝ} (ham : a + 1 ≤ m) (hr : (r : ℝ) ≤ Λ)
    (hΛ : 1 ≤ Λ) (hC : 1 ≤ C) :
    C + Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) ≤
      Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by
  have hENNRealEq_10 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
  have hm1 : (1 : ℝ) ≤ m := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set X := 2 * ((4 * a + 1 : ℕ) : ℝ) * r + 70 * ((a : ℝ) + 1) ^ 2 * Λ with hX
  clear_value X
  have hClosedBallMembership : 0 ≤ X := by rw [hX]; push_cast; positivity
  have hmul : Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C)
      = Real.exp X * C := by rw [hX, Real.exp_add]; ring
  rw [hmul]
  have h2 : (2 : ℝ) ≤ Real.exp Λ := by linarith [Real.add_one_le_exp 1, Real.exp_le_exp.mpr hΛ]
  have hXLeMax : X + Λ ≤ 80 * (m : ℝ) ^ 2 * Λ := by
    rw [hX]; push_cast
    have h1 : 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * Λ := by
      have : 2 * (4 * (a : ℝ) + 1) ≤ 8 * m := by linarith
      calc 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * r := by gcongr
        _ ≤ 8 * m * Λ := by gcongr
    have h2' : 70 * ((a : ℝ) + 1) ^ 2 * Λ ≤ 70 * (m : ℝ) ^ 2 * Λ := by
      have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
      have hValueNonneg_23 : 0 ≤ Λ := by linarith
      nlinarith
    have h3 : 8 * (m : ℝ) * Λ + Λ ≤ 9 * (m : ℝ) ^ 2 * Λ := by
      have : 8 * (m : ℝ) + 1 ≤ 9 * (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hC0Aux : 0 ≤ C := by linarith
  have he1 : 1 ≤ Real.exp X := Real.one_le_exp hClosedBallMembership
  calc C + Real.exp X * C ≤ 2 * Real.exp X * C := by nlinarith
    _ ≤ Real.exp Λ * Real.exp X * C := by gcongr
    _ = Real.exp (X + Λ) * C := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by gcongr
/-- 用归纳法证明所需的R存在。 -/
private theorem mvPolyExp_2 (hN : NumberFieldHouseCond) (hS : NumberFieldMvPolyCond_30) {F : Type} [Field F]
    [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ} (hs : EqnMonicCond s ℓ Λ) :
    ∀ n a : ℕ, a + n = m → ∀ (Q : MvPolynomial (Fin r) ℤ) (C : ℝ), 1 ≤ C →
      DegreeCoeffCond a (mvPolyAux_25 s Q) 0 → DegreeHouseCond ℓ m (mvPolyAux_25 s Q) C →
      ∃ R, DegreeCoeffCond m (mvPolyAux_25 s R) (mvPolyAux_25 s Q) ∧
        DegreeOfCoeffCond ℓ (4 * m) R (n * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * C) := by
  obtain ⟨hΛ, hr⟩ := oneLeMax hs
  have hD : 1 ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := Real.one_le_exp (by positivity)
  intro n
  induction n with
  | zero =>
    intro a ha Q C hC hQ _
    simp only [add_zero] at ha
    subst ha
    refine ⟨0, fun μ hμ => ?_, mvPolyAux_334 _ (by simp)⟩
    rw [hQ μ hμ]
    simp [mvPolyAux_25]
  | succ n ih =>
    intro a ha Q C hC hQ hqcCore
    have ham : a + 1 ≤ m := by omega
    obtain ⟨P', hFoldrCoeffEq, hValuationEqBy_10⟩ := hS F r a s ℓ Λ C hs hC Q hQ (ltOfLtOfLe_3 ham le_rfl hqcCore)
    have matrixAux_954 := (hN F r (4 * a + 1) 0 m s ℓ (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) 0
      hs.normLeHeight).1 P' hValuationEqBy_10
    have hQ' : DegreeHouseCond ℓ m (mvPolyAux_25 s (Q - P')) (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C) := by
      rw [subEq_161]
      exact ltOfLtOfLe_3 le_rfl (expBound_33 ham hr hΛ hC) (coeffSubCoeff hqcCore matrixAux_954)
    have hMvPolyEqBy_13 : DegreeCoeffCond (a + 1) (mvPolyAux_25 s (Q - P')) 0 := by
      intro μ hμ
      rw [subEq_161, coeff_sub, hFoldrCoeffEq μ hμ, sub_self]
      simp
    obtain ⟨R, hREqLeAntisymm, factorialAux_189⟩ := ih (a + 1) (by omega) (Q - P') _
      (one_le_mul_of_one_le_of_one_le hD hC) hMvPolyEqBy_13 hQ'
    refine ⟨R + P', fun μ hμ => ?_, bAux factorialAux_189 hValuationEqBy_10 le_rfl (by omega) ?_⟩
    · have hc : (mvPolyAux_25 s R + mvPolyAux_25 s P').coeff μ
          = (mvPolyAux_25 s R).coeff μ + (mvPolyAux_25 s P').coeff μ := by simp
      rw [addEq_76, hc, hREqLeAntisymm μ hμ, subEq_161, coeff_sub, sub_add_cancel]
    · have hE : Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := by
        have hENNRealEq_10 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
        have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
        gcongr
        norm_num
      have hDn : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) :=
        le_self_pow₀ hD (by omega)
      have hC0Aux : 0 ≤ C := by linarith
      have hECImpl := mul_le_mul_of_nonneg_right (hE.trans hDn) hC0Aux
      calc (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
            + Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C
          ≤ (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C
            + Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            have hp : (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n
                * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
                = (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by ring
            linarith
        _ = ((n + 1 : ℕ) : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            push_cast; ring
/-- 由多项式不等式推出指数的上界。 -/
private theorem expBd8 {m : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤
      Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hValueNonneg_23 : 0 ≤ Λ := by linarith
  have hpowA : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m = Real.exp (80 * (m : ℝ) ^ 3 * Λ) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hAlgebraMapBound_7 : (m : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  set Y := 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ with hY
  clear_value Y
  have hA : Real.exp (3 * m * Λ) ≤ Real.exp Y := by
    rw [hY]; gcongr; nlinarith [pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 3]
  have hB : (m : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤ Real.exp Y := by
    rw [hpowA, hY, show 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ
      = m * Λ + 80 * (m : ℝ) ^ 3 * Λ + 10 * m * Λ by ring, Real.exp_add, Real.exp_add]
    gcongr
  have hC : Y + m * Λ ≤ 200 * (m : ℝ) ^ 3 * Λ := by
    rw [hY]
    have : 12 * (m : ℝ) ≤ 120 * (m : ℝ) ^ 3 := by nlinarith
    nlinarith
  calc Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ)
      ≤ 2 * Real.exp Y := by linarith
    _ ≤ Real.exp (m * Λ) * Real.exp Y := by gcongr
    _ = Real.exp (Y + m * Λ) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by gcongr
/-- 由线性关系推出该结论。 -/
theorem expSubEq : ArithAllDegreesFormCond_23 := by
  intro hN hS hNS F _ _ r m s ℓ Λ B hs hB P hP
  obtain ⟨hΛ, -⟩ := oneLeMax hs
  obtain ⟨P₀, hMvPoly_42, hMvPoly_35⟩ := hNS F r m s ℓ Λ B hs hB (mvPolyAux_25 s P) hP
  have hQ : DegreeHouseCond ℓ m (mvPolyAux_25 s (P - P₀)) (Real.exp (10 * m * Λ)) := by
    rw [subEq_161]; exact hMvPoly_42
  have h10Aux : 1 ≤ Real.exp (10 * m * Λ) := Real.one_le_exp (by positivity)
  obtain ⟨R, hREqLeAntisymm, factorialAux_189⟩ := mvPolyExp_2 hN hS hs m 0 (zero_add m) (P - P₀) _ h10Aux
    (fun μ hμ => absurd hμ (Nat.not_lt_zero _)) hQ
  refine ⟨P₀ + R, fun μ hμ => ?_, bAux hMvPoly_35 factorialAux_189 (by omega) le_rfl ?_⟩
  · have hc : (mvPolyAux_25 s P₀ + mvPolyAux_25 s R).coeff μ
        = (mvPolyAux_25 s P₀).coeff μ + (mvPolyAux_25 s R).coeff μ := by simp
    rw [addEq_76, hc, hREqLeAntisymm μ hμ, subEq_161, coeff_sub, add_sub_cancel]
  · linarith [expBd8 (m := m) hΛ]
/-- 由expSubEq推出该结论。 -/
theorem arithAllDegreesForm_23 : ArithAllDegreesFormCond_23 := expSubEq
end Arithmetic.AllDegreesForm
end
end

/- P.M39103 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module Arithmetic.AllDegreesForm.DerivationCharZeroCond
variable {F : Type} [Field F] [NumberField F]
/-- 由多项式不等式推出所需的c存在。 -/
private lemma mulEqValue {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G)
    (hb : HouseFinrankCond_2 b G) (a : 𝓞 F) (ha : a ≠ 0) (D g : ℕ) (hg : 1 ≤ g) (t : Fin (D + 1) → 𝓞 F)
    (selA : ℕ → Fin (D + 1) → Bool) (M : ℕ → 𝓞 F) (hM0Aux : ∀ k, M k ≠ 0) (hdvd : ∀ k, a ∣ M k)
    (hUnivEq_11 : ∀ k, k < 2 ^ D → M k = (∏ j ∈ Finset.univ.filter (fun j => selA k j = true), t j) *
      (g : 𝓞 F) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card)
    (R X : ℝ) (infinitePlaceAux_41 : ∀ k (w : InfinitePlace F), w (M k : F) ≤ R * w (M (k + 1) : F))
    (hOneBound_24 : ∀ w : InfinitePlace F, 1 ≤ w (M 0 : F))
    (hlast : ∀ w : InfinitePlace F,
      2 * finrank ℚ F * G * w (M (2 ^ D - 1) : F) ≤ X * w (a : F)) (x : 𝓞 F) :
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (D + 1)) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, valueAux t (c i) * b i + a * x₁ ∧ house (x₁ : F) ≤ X ∧
      ∀ i J, |(c i J : ℝ)| ≤ 2 ^ D * ((4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
        (2 * finrank ℚ F * G * R) + 1) * (g : ℝ) ^ (D + 1)) := by
  classical
  have hH0 : 0 ≤ house ((a * x : 𝓞 F) : F) := house_nonneg _
  have hy : ∀ w : InfinitePlace F,
      w ((a * x : 𝓞 F) : F) ≤ house ((a * x : 𝓞 F) : F) * w (M 0 : F) := by
    intro w
    have h1 := hOneBound_24 w
    have h3 := houseBound w ((a * x : 𝓞 F) : F)
    nlinarith
  obtain ⟨n, ρ, hSubmEqBy, hρ, hn⟩ :=
    rangeEq_32 hG hb M hM0Aux R _ infinitePlaceAux_41 (a * x) hy (2 ^ D - 1)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at hSubmEqBy
  have hByEq_249 : a ∣ ρ := by
    have : ρ = a * x - ∑ k ∈ Finset.range (2 ^ D), M k * ∑ i, (n k i : 𝓞 F) * b i := by
      rw [hSubmEqBy]; ring
    rw [this]
    exact dvd_sub (dvd_mul_right a x) (Finset.dvd_sum fun k _ => (hdvd k).mul_right _)
  obtain ⟨x₁, hx₁⟩ := hByEq_249
  refine ⟨fun i J => ∑ k ∈ Finset.range (2 ^ D),
    if J = Finset.univ.filter (fun j => selA k j = true) then
      n k i * (g : ℤ) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card else 0,
    x₁, ?_, ?_, fun i J => ?_⟩
  · have hvalAux : ∀ i, valueAux t (fun J => ∑ k ∈ Finset.range (2 ^ D),
        if J = Finset.univ.filter (fun j => selA k j = true) then
          n k i * (g : ℤ) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card else 0) =
        ∑ k ∈ Finset.range (2 ^ D), (n k i : 𝓞 F) * M k := by
      intro i
      simp only [valueAux, phaseAux, Finset.empty_subset, ite_true, Finset.sdiff_empty]
      push_cast
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hUnivEq_11 k (Finset.mem_range.mp hk)]
      ring
    simp_rw [hvalAux]
    rw [← hx₁]
    nth_rw 1 [hSubmEqBy]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  · apply houseLeR
    intro w
    have hwa : 0 < w (a : F) := by
      rw [InfinitePlace.pos_iff]; exact_mod_cast ha
    have h1 := hρ w
    have h2 := hlast w
    have aevalAux_83 : w (ρ : F) = w (a : F) * w (x₁ : F) := by
      rw [hx₁]; push_cast; exact map_mul w _ _
    rw [aevalAux_83] at h1
    exact le_of_mul_le_mul_left (by nlinarith) hwa
  · have hcard : ∀ k, (Finset.univ.filter (fun j : Fin (D + 1) => ¬ selA k j = true)).card ≤ D + 1 :=
      fun k => (Finset.card_filter_le _ _).trans (by simp)
    have hg0 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ Finset.range (2 ^ D), (4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
          (2 * finrank ℚ F * G * R) + 1) * (g : ℝ) ^ (D + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ g) _)]
            have h1 := pow_le_pow_right₀ hg0 (hcard k)
            have h3 := hn k i
            have : 0 ≤ (g : ℝ) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card := by
              positivity
            calc _ ≤ (4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
                  (2 * finrank ℚ F * G * R) + 1) *
                  (g : ℝ) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card := by gcongr
              _ ≤ _ := by gcongr
          · simp only [abs_zero]
            have : 0 ≤ 4 * (finrank ℚ F : ℝ) * max (house ((a * x : 𝓞 F) : F))
                (2 * finrank ℚ F * G * R) + 1 := by
              have := le_max_left (house ((a * x : 𝓞 F) : F)) (2 * finrank ℚ F * G * R)
              positivity
            positivity
      _ = _ := by simp
/-- 由多项式不等式推出指数的上界。 -/
private lemma finrankBound_10 (G A : ℝ) (hG : 1 ≤ G)
    (hsize : logAux_4 F + Real.log (2 * G) ≤ A) :
    (1 : ℝ) ≤ finrank ℚ F ∧ 2 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExp F ∧
      6 * finrankExp F * G ≤ Real.exp A ∧ 0 ≤ A := by
  have hd1Core : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hByEq_16 : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have := NumberField.discr_ne_zero F
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  have hFinrankEqRpowInvNatCastPow : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExp F := by
    rw [finrankExp]
    have := Real.one_le_exp_iff.mpr hByEq_16
    nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have coeffFinsupp_4 : 2 ≤ finrankExp F := by nlinarith
  have hValueNonneg_40 : 6 * finrankExp F * G ≤ Real.exp A := by
    have h1 : Real.log (3 * finrankExp F) + Real.log (2 * G) ≤ A := by
      have : Real.log (3 * finrankExp F) ≤ logAux_4 F := by
        rw [logAux_4]; linarith
      linarith
    rw [← Real.log_mul (by positivity) (by positivity)] at h1
    have := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by positivity)] at this
    linarith
  refine ⟨hd1Core, hFinrankEqRpowInvNatCastPow, hValueNonneg_40, Real.one_le_exp_iff.mp (by nlinarith)⟩
/-- 由多项式不等式推出幂的上界。 -/
private lemma powLeMax_2 (d G μ e H g : ℝ) (D : ℕ) (hd : 1 ≤ d) (hG : 1 ≤ G)
    (hμ : 2 * d ^ 2 ≤ μ) (he : 6 * μ * G ≤ e) (hD : 2 ≤ D) (hg : g ≤ μ * e + 1) (hg1 : 1 ≤ g)
    (hH : 0 ≤ H) :
    2 * d * G * (4 * (μ * e)) ^ (D + 1) ≤ e ^ (10 * D) ∧
      2 ^ D * ((4 * d * max H (2 * d * G * (4 ^ (D + 1) * e)) + 1) * g ^ (D + 1)) ≤
        e ^ (10 * D) * (1 + H) := by
  have coeffFinsupp_4 : 2 ≤ μ := by nlinarith
  have he1 : 1 ≤ e := by nlinarith
  have hExpEqBy_14 : 4 ≤ e := by nlinarith
  have h8Aux : 4 * (μ * e) ≤ e ^ 2 := by nlinarith
  have hDLeCard : 2 * d * G ≤ e := by nlinarith
  constructor
  · calc 2 * d * G * (4 * (μ * e)) ^ (D + 1) ≤ e * (e ^ 2) ^ (D + 1) := by gcongr
      _ = e ^ (2 * D + 3) := by ring
      _ ≤ e ^ (10 * D) := pow_le_pow_right₀ he1 (by omega)
  · set R := (4 : ℝ) ^ (D + 1) * e with maxAux_118
    have idealAux_67 : (1 : ℝ) ≤ 4 ^ (D + 1) := one_le_pow₀ (by norm_num)
    have hR1 : 1 ≤ R := by nlinarith
    have hc0 : 1 ≤ 2 * d * G * R := by
      have : 1 ≤ 2 * d * G := by nlinarith
      nlinarith
    have hmax : 4 * d * max H (2 * d * G * R) + 1 ≤ (4 * d * (2 * d * G * R) + 1) * (1 + H) := by
      rcases le_total H (2 * d * G * R) with h | h
      · have hp : 0 ≤ 4 * d * (2 * d * G * R) := by positivity
        rw [max_eq_right h]; nlinarith [mul_nonneg hp hH]
      · have hp : 0 ≤ 4 * d * H := by positivity
        rw [max_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left hc0 hp]
    have h4 : 4 * d * (2 * d * G * R) + 1 ≤ e ^ (D + 3) := by
      have hLogEq_13 : (4 : ℝ) ^ (D + 1) ≤ e ^ (D + 1) := pow_le_pow_left₀ (by norm_num) hExpEqBy_14 _
      have h10Aux : 10 * d ^ 2 * G ≤ e := by nlinarith
      have hd2Core : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ hd
      have h1 : 1 ≤ 2 * d ^ 2 * G * 4 ^ (D + 1) * e := by
        have : 1 ≤ 2 * d ^ 2 * G := by nlinarith
        have : 1 ≤ 2 * d ^ 2 * G * 4 ^ (D + 1) := by nlinarith
        nlinarith
      calc 4 * d * (2 * d * G * R) + 1 = 8 * d ^ 2 * G * 4 ^ (D + 1) * e + 1 := by
            rw [maxAux_118]; ring
        _ ≤ 10 * d ^ 2 * G * 4 ^ (D + 1) * e := by nlinarith
        _ ≤ e * e ^ (D + 1) * e := by gcongr
        _ = e ^ (D + 3) := by ring
    have h2Aux_5 : (2 : ℝ) ^ D ≤ e ^ D := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hgECore : g ≤ e ^ 2 := by nlinarith
    calc (2 : ℝ) ^ D * ((4 * d * max H (2 * d * G * R) + 1) * g ^ (D + 1))
        ≤ e ^ D * ((e ^ (D + 3) * (1 + H)) * (e ^ 2) ^ (D + 1)) := by
          gcongr
          exact hmax.trans (by gcongr)
      _ = e ^ (4 * D + 5) * (1 + H) := by ring
      _ ≤ e ^ (10 * D) * (1 + H) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ he1 (by omega)) (by linarith)
omit [NumberField F] in
/-- 清分母后证明InfinitePlace等条件同时成立。 -/
private lemma infinitePlaceLePow_2 (a : 𝓞 F) (M : ℕ → 𝓞 F) (D : ℕ) (E A : ℝ) (hE : 1 ≤ E)
    (lam : InfinitePlace F → ℝ) (hlam : ∀ w, lam w = A - Real.log (w (a : F)))
    (hpos : ∀ w : InfinitePlace F, 0 < w (a : F)) (hLamNonneg_2 : ∀ w, 0 ≤ lam w)
    (hLamLeA : ∀ w, lam w / 2 ^ D ≤ A) (cut : ℕ → ℕ) (hCutEqMin : ∀ k, cut k = min k (2 ^ D - 1))
    (hMb : ∀ k (w : InfinitePlace F),
      E ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D)) ≤ w (M k : F) ∧
        w (M k : F) ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D))) :
    (∀ k (w : InfinitePlace F), w (M k : F) ≤ 4 ^ (D + 1) * Real.exp A * w (M (k + 1) : F)) ∧
      (∀ w : InfinitePlace F, 1 ≤ w (M 0 : F)) ∧
      ∀ w : InfinitePlace F, w (M (2 ^ D - 1) : F) ≤ (4 * E) ^ (D + 1) * w (a : F) := by
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  refine ⟨fun k w => ?_, fun w => ?_, fun w => ?_⟩
  · have hc : (cut (k + 1) : ℝ) ≤ cut k + 1 := by
      exact_mod_cast (show cut (k + 1) ≤ cut k + 1 by rw [hCutEqMin, hCutEqMin]; omega)
    have hl := hLamNonneg_2 w
    have h1 := (hMb k w).2
    have h2 := (hMb (k + 1) w).1
    have h3 : E ^ (D + 1) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D)) ≤
        E ^ (D + 1) * Real.exp (-(lam w * cut (k + 1) / 2 ^ D)) := by
      gcongr
    have h4 : Real.exp (-(lam w * cut k / 2 ^ D)) =
        Real.exp (lam w / 2 ^ D) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : Real.exp (lam w / 2 ^ D) ≤ Real.exp A := Real.exp_le_exp.mpr (hLamLeA w)
    calc w (M k : F) ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D)) := h1
      _ = 4 ^ (D + 1) * Real.exp (lam w / 2 ^ D) *
          (E ^ (D + 1) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D))) := by rw [h4, mul_pow]; ring
      _ ≤ 4 ^ (D + 1) * Real.exp A * w (M (k + 1) : F) := by gcongr; linarith
  · have h1 := (hMb 0 w).1
    have hc0 : cut 0 = 0 := by rw [hCutEqMin]; simp
    rw [hc0] at h1
    simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h1
    have h2 : 1 ≤ E ^ (D + 1) := one_le_pow₀ hE
    linarith
  · have hwa := hpos w
    have h2 := (hMb (2 ^ D - 1) w).2
    have hc : (cut (2 ^ D - 1) : ℝ) = 2 ^ D - 1 := by
      have h1 : cut (2 ^ D - 1) = 2 ^ D - 1 := by rw [hCutEqMin]; simp
      rw [h1, Nat.cast_sub Nat.one_le_two_pow]
      push_cast; ring
    rw [hc] at h2
    have h3 : Real.exp (-(lam w * (2 ^ D - 1) / 2 ^ D)) ≤ w (a : F) := by
      have h4 : -(lam w * (2 ^ D - 1) / 2 ^ D) = (Real.log (w (a : F)) - A) + lam w / 2 ^ D := by
        rw [hlam]; field_simp; ring
      rw [h4, Real.exp_add, Real.exp_sub, Real.exp_log hwa]
      have h5 : Real.exp (lam w / 2 ^ D) ≤ Real.exp A := Real.exp_le_exp.mpr (hLamLeA w)
      rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos A)]
      gcongr
    calc w (M (2 ^ D - 1) : F)
        ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * (2 ^ D - 1) / 2 ^ D)) := h2
      _ ≤ (4 * E) ^ (D + 1) * w (a : F) := by gcongr
/-- 分情形证明该结论。 -/
theorem hsizeFinrankBound : NumberFieldFinrankCond_50 := by
  intro F _ _ b G a A hG hb ha hA hsize
  classical
  obtain ⟨hd1Core, hFinrankEqRpowInvNatCastPow, hValueNonneg_40, hA0Core⟩ := finrankBound_10 G A hG hsize
  have hD2Core : 2 ≤ indicator2 F := by unfold indicator2; omega
  have hDBound : (finrank ℚ F : ℝ) ≤ 2 ^ indicator2 F := by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (finrank ℚ F)
    have h2 : 2 ^ Nat.clog 2 (finrank ℚ F) ≤ 2 ^ indicator2 F :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 2)
    exact_mod_cast h1.trans h2
  obtain ⟨hpos, hsum⟩ := infinitePlaceLeFinrank_2 a ha A hA
  obtain ⟨lam, hlam⟩ : ∃ lam : InfinitePlace F → ℝ, lam = fun w => A - Real.log (w (a : F)) :=
    ⟨_, rfl⟩
  have hLamNonneg_2 : ∀ w, 0 ≤ lam w := fun w => by rw [hlam]; exact (hpos w).2
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * lam w ≤ finrank ℚ F * A := by
    rw [hlam]; exact hsum
  have h2D : (0 : ℝ) < 2 ^ indicator2 F := by positivity
  have hLamLeA : ∀ w, lam w / 2 ^ indicator2 F ≤ A := by
    intro w
    have hm : (1 : ℝ) ≤ w.mult := by exact_mod_cast w.one_le_mult
    have := Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * lam w)
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) (hLamNonneg_2 w)) (Finset.mem_univ w)
    rw [div_le_iff₀ h2D]
    nlinarith [hLamNonneg_2 w]
  obtain ⟨z, hz⟩ := coeffNe a ha A hA
  have hcongAux_3 : ∀ i : Fin (indicator2 F), ∃ u : 𝓞 F, ∀ w : InfinitePlace F,
      finrankExp F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) ≤ w (u : F) ∧
      w (u : F) ≤ 3 * finrankExp F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) := by
    intro i
    apply infinitePlaceLeExp
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) hsum'
    have hq : (2 : ℝ) ^ (i : ℕ) / 2 ^ indicator2 F ≤ 1 := by
      rw [div_le_one h2D]
      exact pow_le_pow_right₀ (by norm_num) i.2.le
    have := hLamNonneg_2 w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    calc (w.mult : ℝ) * (lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F)
        = (w.mult : ℝ) * lam w * (2 ^ (i : ℕ) / 2 ^ indicator2 F) := by ring
      _ ≤ (w.mult : ℝ) * lam w * 1 := by gcongr
      _ = _ := by ring
  choose u hu using hcongAux_3
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = finrankExp F * Real.exp A := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; nlinarith [Real.add_one_le_exp A]
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = ⌈E⌉₊ := ⟨_, rfl⟩
  have hg1 : E ≤ g := hg ▸ Nat.le_ceil E
  have hg2 : (g : ℝ) ≤ E + 1 := hg ▸ (Nat.ceil_lt_add_one (by linarith)).le
  obtain ⟨t, ht⟩ : ∃ t : Fin (indicator2 F + 1) → 𝓞 F, t = Fin.lastCases (a * z) u := ⟨_, rfl⟩
  obtain ⟨selA, hInrEq⟩ : ∃ selA : ℕ → Fin (indicator2 F + 1) → Bool,
      selA = fun k => Fin.lastCases true (fun i => k.testBit i) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Fin (indicator2 F + 1) → 𝓞 F,
      f = fun k j => if selA k j then t j else (g : 𝓞 F) := ⟨_, rfl⟩
  obtain ⟨cut, hCutEqMin⟩ : ∃ cut : ℕ → ℕ, cut = fun k => min k (2 ^ indicator2 F - 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → 𝓞 F, M = fun k => ∏ j, f (cut k) j := ⟨_, rfl⟩
  obtain ⟨cardSm, hxw⟩ : ∃ cardSm : InfinitePlace F → ℕ → Fin (indicator2 F + 1) → ℝ, cardSm = fun w k =>
      Fin.lastCases 0
        (fun i => if k.testBit i then lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F else 0) := ⟨_, rfl⟩
  have hfac : ∀ k w j, E * Real.exp (-cardSm w k j) ≤ w (f k j : F) ∧
      w (f k j : F) ≤ 4 * E * Real.exp (-cardSm w k j) := by
    intro k w j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [hf, hInrEq, hxw, ht, Fin.lastCases_last, ite_true, neg_zero, Real.exp_zero, mul_one]
      obtain ⟨h1, h2⟩ := hz w
      rw [hE]
      constructor <;> nlinarith [Real.exp_pos A]
    · by_cases hb' : k.testBit i
      · simp only [hf, hInrEq, hxw, ht, Fin.lastCases_castSucc, hb', ite_true]
        obtain ⟨h1, h2⟩ := hu i w
        have hx : Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) =
            Real.exp A * Real.exp (-(lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F)) := by
          rw [← Real.exp_add]; ring_nf
        rw [hx] at h1 h2
        have := Real.exp_pos (-(lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F))
        rw [hE]
        constructor <;> nlinarith [Real.exp_pos A]
      · simp only [hf, hInrEq, hxw, ht, Fin.lastCases_castSucc, hb', Bool.false_eq_true, ite_false,
          neg_zero, Real.exp_zero, mul_one]
        have hw : w (((g : 𝓞 F)) : F) = g := by
          rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]; simp
        rw [hw]
        constructor <;> linarith
  have hxsum : ∀ w k, k < 2 ^ indicator2 F → ∑ j, cardSm w k j = lam w * k / 2 ^ indicator2 F := by
    intro w k hk
    rw [Fin.sum_univ_castSucc]
    simp only [hxw, Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
    have h' := congrArg (Nat.cast (R := ℝ)) (testBitEqK (indicator2 F) k hk)
    push_cast at h'
    rw [← h', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hCutEqBy : ∀ k, cut k < 2 ^ indicator2 F := by
    intro k; rw [hCutEqMin]; have : 0 < 2 ^ indicator2 F := by positivity
    simp only; omega
  have hMb : ∀ k (w : InfinitePlace F),
      E ^ (indicator2 F + 1) * Real.exp (-(lam w * cut k / 2 ^ indicator2 F)) ≤ w (M k : F) ∧
      w (M k : F) ≤ (4 * E) ^ (indicator2 F + 1) * Real.exp (-(lam w * cut k / 2 ^ indicator2 F)) := by
    intro k w
    have := expBound_54 (f (cut k)) w E (cardSm w (cut k)) (by linarith) (hfac (cut k) w)
    rw [hxsum w _ (hCutEqBy k)] at this
    rw [hM]
    exact this
  have hM0Aux : ∀ k, M k ≠ 0 := by
    intro k hk
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have h1 := (hMb k w).1
    rw [hk] at h1
    have : 0 < E ^ (indicator2 F + 1) * Real.exp (-(lam w * cut k / 2 ^ indicator2 F)) := by positivity
    simp at h1
    linarith
  obtain ⟨infinitePlaceAux_41, hOneBound_24, hlast⟩ := infinitePlaceLePow_2 a M (indicator2 F) E A hE1 lam
    (fun w => by rw [hlam]) (fun w => (hpos w).1) hLamNonneg_2 hLamLeA cut (fun k => by rw [hCutEqMin]) hMb
  have hByEq_174 : ∀ k, a ∣ M k := by
    intro k
    have h : f (cut k) (Fin.last (indicator2 F)) = a * z := by simp [hf, hInrEq, ht]
    rw [hM]
    exact (dvd_mul_right a z).trans (h ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  have hUnivEq_11 : ∀ k, k < 2 ^ indicator2 F →
      M k = (∏ j ∈ Finset.univ.filter (fun j => selA k j = true), t j) *
        (g : 𝓞 F) ^ (Finset.univ.filter (fun j => ¬ selA k j = true)).card := by
    intro k hk
    have hTotalLePow : cut k = k := by rw [hCutEqMin]; simp only; omega
    rw [hM]
    simp only [hTotalLePow, hf]
    rw [Finset.prod_ite, Finset.prod_const]
  have hCardEqBy_11 : 1 ≤ g := by exact_mod_cast hE1.trans hg1
  have hlast' : ∀ w : InfinitePlace F, 2 * finrank ℚ F * G * w (M (2 ^ indicator2 F - 1) : F) ≤
      2 * finrank ℚ F * G * (4 * E) ^ (indicator2 F + 1) * w (a : F) := by
    intro w
    have : (0 : ℝ) ≤ 2 * finrank ℚ F * G := by positivity
    calc 2 * finrank ℚ F * G * w (M (2 ^ indicator2 F - 1) : F)
        ≤ 2 * finrank ℚ F * G * ((4 * E) ^ (indicator2 F + 1) * w (a : F)) := by
          gcongr; exact hlast w
      _ = _ := by ring
  have h9Aux : Real.exp (10 * indicator2 F * A) = Real.exp A ^ (10 * indicator2 F) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hLe_109 : 3 * finrankExp F ≤ Real.exp A := by nlinarith
  refine ⟨t, fun i => ?_, fun x => ?_⟩
  · apply houseLeR
    intro w
    have h3 : Real.exp (3 * A) = Real.exp A ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have he1 : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr hA0Core
    have hee : Real.exp A * Real.exp A ≤ Real.exp A ^ 3 := by nlinarith
    rw [h3]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ht, Fin.lastCases_last]
      have h1 := (hz w).2
      have : 3 * finrankExp F * Real.exp A ≤ Real.exp A * Real.exp A := by
        gcongr
      linarith
    · simp only [ht, Fin.lastCases_castSucc]
      have h1 := (hu i w).2
      have hx : Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) ≤ Real.exp A := by
        apply Real.exp_le_exp.mpr
        have := hLamNonneg_2 w
        have : 0 ≤ lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F := by positivity
        linarith
      have : 3 * finrankExp F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ indicator2 F) ≤
          Real.exp A * Real.exp A := by
        gcongr
      linarith
  obtain ⟨c, x₁, heq, hx₁, hc⟩ := mulEqValue hG hb a ha (indicator2 F) g hCardEqBy_11 t selA M hM0Aux hByEq_174
    hUnivEq_11 _ _ infinitePlaceAux_41 hOneBound_24 hlast' x
  obtain ⟨hFinrankEqSubm, hfin2⟩ := powLeMax_2 (finrank ℚ F) G (finrankExp F) (Real.exp A)
    (house ((a * x : 𝓞 F) : F)) g (indicator2 F) hd1Core hG hFinrankEqRpowInvNatCastPow hValueNonneg_40 hD2Core (by rw [← hE]; linarith)
    (by exact_mod_cast hCardEqBy_11) (house_nonneg _)
  refine ⟨c, x₁, heq, hx₁.trans ?_, fun i J => (hc i J).trans ?_⟩
  · rw [h9Aux, hE]; exact hFinrankEqSubm
  · rw [h9Aux]; exact hfin2
end Arithmetic.AllDegreesForm
end
end
