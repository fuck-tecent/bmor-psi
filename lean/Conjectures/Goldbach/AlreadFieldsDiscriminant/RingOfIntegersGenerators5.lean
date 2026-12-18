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

/- P.M95901 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CoeffAddConstantCoeffMap
open NumberField Module MvPolynomial Finset Arithmetic.AllDegreesForm
section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}
/-- 化简后证明系数为零。 -/
theorem mvPolyEqZero_19 (κ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff κ = 0 := by simp
/-- 化简后证明系数恒等式。 -/
theorem coeff_add' (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff κ = f.coeff κ + g.coeff κ := by simp
/-- 化简后证明系数恒等式。 -/
theorem coeffEq_166 (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f - g).coeff κ = f.coeff κ - g.coeff κ := by simp
/-- 由定义得DegreeCoeffCond。 -/
theorem arithAllDegreesForm_30 (m : ℕ) (f : MvPolynomial (Fin r) R) : DegreeCoeffCond m f f := fun _ _ => rfl
/-- 由hκ推出DegreeCoeffCond。 -/
theorem arithAllDegreesForm_40 {m : ℕ} {f g : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m f g) : DegreeCoeffCond m g f :=
  fun κ hκ => (h κ hκ).symm
/-- 由hκ推出DegreeCoeffCond。 -/
theorem arithAllDegreesForm_34 {m : ℕ} {f g k : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m f g)
    (h' : DegreeCoeffCond m g k) : DegreeCoeffCond m f k :=
  fun κ hκ => (h κ hκ).trans (h' κ hκ)
/-- 改写后证明DegreeCoeffCond。 -/
theorem coeffAdd {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond m f f')
    (hg : DegreeCoeffCond m g g') : DegreeCoeffCond m (f + g) (f' + g') := by
  intro κ hκ; rw [coeff_add', coeff_add', hf κ hκ, hg κ hκ]
/-- 改写后证明DegreeCoeffCond。 -/
theorem coeffMulSumCongr {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond m f f')
    (hg : DegreeCoeffCond m g g') : DegreeCoeffCond m (f * g) (f' * g') := by
  intro κ hκ
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : x.1.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_self_add
  have h2 : x.2.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_add_self
  rw [hf _ (lt_of_le_of_lt h1 hκ), hg _ (lt_of_le_of_lt h2 hκ)]
/-- 用归纳法证明DegreeCoeffCond。 -/
theorem succPowSucc_6 {m : ℕ} {f f' : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond m f f') (k : ℕ) :
    DegreeCoeffCond m (f ^ k) (f' ^ k) := by
  induction k with
  | zero => exact arithAllDegreesForm_30 m 1
  | succ k ih => rw [pow_succ, pow_succ]; exact coeffMulSumCongr ih hf
/-- 用归纳法证明DegreeCoeffCond。 -/
theorem prodMembership_4 {m : ℕ} {ι : Type} (s : Finset ι) {f f' : ι → MvPolynomial (Fin r) R}
    (hf : ∀ i ∈ s, DegreeCoeffCond m (f i) (f' i)) : DegreeCoeffCond m (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact arithAllDegreesForm_30 m 1
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact coeffMulSumCongr (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))
/-- 由整数约束推出DegreeCoeffCond。 -/
theorem coeffMulSumEqZero {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : DegreeCoeffCond a f 0)
    (hg : DegreeCoeffCond b g 0) : DegreeCoeffCond (a + b) (f * g) 0 := by
  intro κ hκ
  rw [coeff_mul, mvPolyEqZero_19]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have hdegAux : x.1.degree + x.2.degree = κ.degree := by rw [← hx, map_add]
  rcases lt_or_ge x.1.degree a with h1 | h1
  · rw [hf _ h1, mvPolyEqZero_19, zero_mul]
  · rw [hg _ (by omega), mvPolyEqZero_19, mul_zero]
/-- 改写后证明DegreeCoeffCond的等价刻画。 -/
theorem subIff_27 {m : ℕ} {f g : MvPolynomial (Fin r) R} :
    DegreeCoeffCond m f g ↔ DegreeCoeffCond m (f - g) 0 := by
  constructor
  · intro h κ hκ; rw [coeffEq_166, h κ hκ, sub_self, mvPolyEqZero_19]
  · intro h κ hκ; have := h κ hκ; rw [coeffEq_166, mvPolyEqZero_19, sub_eq_zero] at this; exact this
/-- 用归纳法证明DegreeCoeffCond。 -/
theorem aevalAux_30 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f : MvPolynomial (Fin r') R} (hf : DegreeCoeffCond m f 0) :
    DegreeCoeffCond m (aeval Φ f) 0 := by
  classical
  have h1 : ∀ i, DegreeCoeffCond 1 (Φ i) 0 := by
    intro i κ hκ
    have : κ = 0 := (Finsupp.degree_eq_zero_iff κ).1 (by omega)
    rw [this, ← constantCoeff_eq, hΦ i, mvPolyEqZero_19]
  have hpowA : ∀ i k, DegreeCoeffCond k (Φ i ^ k) 0 := by
    intro i k
    induction k with
    | zero => intro κ hκ; omega
    | succ k ih => rw [pow_succ]; exact coeffMulSumEqZero ih (h1 i)
  have hprodA : ∀ (κ : Fin r' →₀ ℕ) (s : Finset (Fin r')),
      DegreeCoeffCond (∑ i ∈ s, κ i) (∏ i ∈ s, Φ i ^ κ i) 0 := by
    intro κ s
    induction s using Finset.induction_on with
    | empty => intro κ' hκ'; simp at hκ'
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha]; exact coeffMulSumEqZero (hpowA a (κ a)) ih
  rw [as_sum f, map_sum]
  have hsum : ∀ (t : Finset (Fin r' →₀ ℕ)),
      (∀ κ ∈ t, DegreeCoeffCond m (aeval Φ (monomial κ (f.coeff κ))) 0) →
      DegreeCoeffCond m (∑ κ ∈ t, aeval Φ (monomial κ (f.coeff κ))) 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => intro κ _; rw [sum_empty]
    | insert a t ha ih =>
      rw [sum_insert ha]
      have := coeffAdd (ht a (mem_insert_self a t)) (ih fun κ hκ => ht κ (mem_insert_of_mem hκ))
      rwa [add_zero] at this
  refine hsum _ fun κ hκ => ?_
  have hdegAux : m ≤ κ.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hκ) (by rw [hf κ (by omega), mvPolyEqZero_19])
  rw [aeval_monomial, Finsupp.prod]
  intro ν hν
  rw [algebraMap_eq, coeff_C_mul, hprodA κ κ.support ν (by rw [← Finsupp.degree_apply]; omega)]
  simp
/-- 改写后证明DegreeCoeffCond。 -/
theorem aevalAux_6 {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f g : MvPolynomial (Fin r') R} (h : DegreeCoeffCond m f g) :
    DegreeCoeffCond m (aeval Φ f) (aeval Φ g) := by
  rw [subIff_27, ← map_sub]; exact aevalAux_30 hΦ (subIff_27.1 h)
/-- 改写后证明DegreeCoeffCond。 -/
theorem coeffMap {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {f g : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m f g) : DegreeCoeffCond m (map φ f) (map φ g) := by
  intro κ hκ; rw [coeff_map, coeff_map, h κ hκ]
/-- 改写后证明求值恒等式。 -/
theorem polynomialEq_10 {S : Type} [CommRing S] (φ : R →+* S) {r' : ℕ}
    (Φ : Fin r' → MvPolynomial (Fin r) R) (η : MvPolynomial (Fin r') R) :
    map φ (aeval Φ η) = aeval (fun i => map φ (Φ i)) (map φ η) := by
  rw [aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
/-- 用归纳法证明map。 -/
theorem constantCoeffMapMapZeroGt {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : ConstantCoeffMvPolyCond m Φ G) :
    ConstantCoeffMvPolyCond m (fun i => map φ (Φ i)) (fun i => map φ (G i)) := by
  refine ⟨fun i => ⟨by rw [constantCoeff_map, (h.1 i).1, map_zero],
    by rw [constantCoeff_map, (h.1 i).2, map_zero]⟩, fun η => ⟨?_, ?_⟩⟩
  · have hX : ∀ i, DegreeCoeffCond m (aeval (fun i => map φ (Φ i)) (map φ (G i))) (X i) := by
      intro i
      have := coeffMap φ (h.2 (X i)).1
      rwa [aeval_X, polynomialEq_10, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact arithAllDegreesForm_30 m _
    | add p q hp hq => rw [map_add, map_add]; exact coeffAdd hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact coeffMulSumCongr hp (hX n)
  · have hX : ∀ i, DegreeCoeffCond m (aeval (fun i => map φ (G i)) (map φ (Φ i))) (X i) := by
      intro i
      have := coeffMap φ (h.2 (X i)).2
      rwa [aeval_X, polynomialEq_10, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact arithAllDegreesForm_30 m _
    | add p q hp hq => rw [map_add, map_add]; exact coeffAdd hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact coeffMulSumCongr hp (hX n)
end ExpSr
section PairComm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeB_6 (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h φ
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeB_2 (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine houseLeB_6 x ((apply_nonneg w x).trans (h w)) fun φ => ?_
  rw [← InfinitePlace.apply]
  exact h _
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _
/-- 化简后证明共轭绝对值为零。 -/
theorem numberFieldEqZero : house (0 : F) = 0 := by simp [house]
/-- 化简后证明共轭绝对值恒等式。 -/
theorem houseEq (x : F) : house (-x) = house x := by simp [house]
/-- 化简后证明共轭绝对值至多为一。 -/
theorem houseLeOne : house (1 : F) ≤ 1 :=
  houseLeB_6 1 zero_le_one fun φ => by simp
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_7 (M : ℤ) : house (M : F) ≤ |(M : ℝ)| :=
  houseLeB_6 _ (abs_nonneg _) fun φ => by rw [map_intCast, Complex.norm_intCast]
/-- 改写后证明所需的z存在。 -/
theorem houseBound_16 (γ : 𝓞 F) (hγ : γ ≠ 0) (x : F) :
    ∃ z : 𝓞 F, house (x - (γ : F) * (z : F)) ≤ finrankExp F * house (γ : F) := by
  have hu' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, hvAux, aevalAux_80⟩ :=
    hnormUnits F I (fun w => w (γ : F)) hI0 hN hnorm (mixedEmbedding F x)
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hvAux
  have hμ : 0 ≤ finrankExp F := by unfold finrankExp; positivity
  refine ⟨c, houseLeB_2 _ fun w => ?_⟩
  have h := aevalAux_80 w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  have h3 : w (x - (γ : F) * (c : F)) ≤ finrankExp F * w (γ : F) := by
    simpa [Algebra.smul_def, mul_comm] using h
  exact h3.trans (mul_le_mul_of_nonneg_left (houseBound w _) hμ)
/-- 逐点定义piFinsetRange_2。 -/
def piFinsetRange_2 (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin r => range m).image Finsupp.equivFunOnFinite.symm
/-- 用外延性验证属于piFinsetRange_2。 -/
theorem memImageMemPiFinsetMem {m : ℕ} {κ : Fin r →₀ ℕ} (h : κ.degree < m) : κ ∈ piFinsetRange_2 r m := by
  refine mem_image.2 ⟨⇑κ, Fintype.mem_piFinset.2 fun i =>
    mem_range.2 (lt_of_le_of_lt (Finsupp.le_degree i κ) h), ?_⟩
  ext i; simp
/-- 改写后证明基数的上界。 -/
theorem cardLePow_48 (m : ℕ) : ((piFinsetRange_2 r m).card : ℝ) ≤ (m : ℝ) ^ r := by
  have h := card_image_le (s := Fintype.piFinset fun _ : Fin r => range m)
    (f := Finsupp.equivFunOnFinite.symm)
  rw [Fintype.card_piFinset] at h
  simp only [card_range, prod_const, card_univ, Fintype.card_fin] at h
  exact_mod_cast h
/-- 由card_le_card推出基数的上界。 -/
theorem cardLePow_55 {m : ℕ} (s : Finset (Fin r →₀ ℕ))
    (hs : ∀ κ ∈ s, κ.degree < m) : (s.card : ℝ) ≤ (m : ℝ) ^ r :=
  le_trans (by exact_mod_cast card_le_card fun κ hκ => memImageMemPiFinsetMem (hs κ hκ)) (cardLePow_48 m)
/-- 改写后证明supportHouse_3恒等式。 -/
theorem houseEq_4 (ℓ : ℝ) {η : MvPolynomial (Fin r) F}
    {S : Finset (Fin r →₀ ℕ)} (hS : η.support ⊆ S) :
    supportHouse_3 ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold supportHouse_3
  refine Finset.sum_subset hS fun μ _ hμ => ?_
  rw [notMem_support_iff.1 hμ, numberFieldEqZero, zero_mul]
/-- 由sum_nonneg推出supportHouse_3非负。 -/
theorem valueNonneg_41 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ supportHouse_3 ℓ η :=
  sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le
/-- 改写后证明指数的上界。 -/
theorem houseBound_5 (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (κ : Fin r →₀ ℕ) :
    house (η.coeff κ) * Real.exp (ℓ * κ.degree) ≤ supportHouse_3 ℓ η := by
  classical
  rw [houseEq_4 ℓ (subset_union_left : η.support ⊆ η.support ∪ {κ})]
  exact single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
    (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le)
    (mem_union_right _ (mem_singleton_self κ))
/-- 改写后证明和式的上界。 -/
theorem addBound_36 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (f + g) ≤ supportHouse_3 ℓ f + supportHouse_3 ℓ g := by
  classical
  rw [houseEq_4 ℓ (support_add : (f + g).support ⊆ f.support ∪ g.support),
    houseEq_4 ℓ (subset_union_left : f.support ⊆ f.support ∪ g.support),
    houseEq_4 ℓ (subset_union_right : g.support ⊆ f.support ∪ g.support),
    ← sum_add_distrib]
  refine sum_le_sum fun μ _ => ?_
  rw [coeff_add', ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
/-- 改写后证明supportHouse_3恒等式。 -/
theorem unfoldSupportNegEq (ℓ : ℝ) (f : MvPolynomial (Fin r) F) : supportHouse_3 ℓ (-f) = supportHouse_3 ℓ f := by
  unfold supportHouse_3
  rw [support_neg]
  refine sum_congr rfl fun μ _ => ?_
  rw [coeff_neg, houseEq]
/-- 改写后证明差的上界。 -/
theorem subLeAdd_2 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (f - g) ≤ supportHouse_3 ℓ f + supportHouse_3 ℓ g := by
  rw [sub_eq_add_neg, ← unfoldSupportNegEq ℓ g]; exact addBound_36 ℓ f (-g)
/-- 用归纳法证明和式的上界。 -/
theorem sumBound_13 (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse_3 ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportHouse_3]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (addBound_36 ℓ _ _).trans (add_le_add le_rfl ih)
/-- 改写后证明supportHouse_3的上界。 -/
theorem monomialLeHouse (ℓ : ℝ) (κ : Fin r →₀ ℕ) (c : F) :
    supportHouse_3 ℓ (monomial κ c) ≤ house c * Real.exp (ℓ * κ.degree) := by
  classical
  rw [houseEq_4 ℓ (support_monomial_subset : (monomial κ c).support ⊆ {κ}),
    sum_singleton]
  simp
/-- 由monomialLeHouse推出supportHouse_3的上界。 -/
theorem mvPolyLeHouse (ℓ : ℝ) (c : F) : supportHouse_3 ℓ (C c : MvPolynomial (Fin r) F) ≤ house c := by
  have h := monomialLeHouse (r := r) ℓ 0 c
  rwa [map_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h
/-- 整理多项式得乘积的上界。 -/
theorem mulBoundAux_10 (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (f * g) ≤ supportHouse_3 ℓ f * supportHouse_3 ℓ g := by
  classical
  have hfg : f * g = ∑ p ∈ f.support, ∑ q ∈ g.support,
      monomial (p + q) (f.coeff p * g.coeff q) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [sum_mul_sum]
    simp only [monomial_mul_monomial]
  have hpq : ∀ p q, supportHouse_3 ℓ (monomial (p + q) (f.coeff p * g.coeff q)) ≤
      house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) := by
    intro p q
    refine (monomialLeHouse _ _ _).trans ?_
    rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
    calc house (f.coeff p * g.coeff q) * (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree))
        ≤ house (f.coeff p) * house (g.coeff q) *
            (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree)) :=
          mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
      _ = _ := by ring
  rw [hfg]
  calc _ ≤ ∑ p ∈ f.support, ∑ q ∈ g.support, house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) :=
        (sumBound_13 _ _ _).trans (sum_le_sum fun p _ =>
          (sumBound_13 _ _ _).trans (sum_le_sum fun q _ => hpq p q))
    _ = supportHouse_3 ℓ f * supportHouse_3 ℓ g := by rw [supportHouse_3, supportHouse_3, sum_mul_sum]
/-- 改写后证明supportHouse_3至多为一。 -/
theorem mvPolyLeOne_3 (ℓ : ℝ) : supportHouse_3 ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  rw [← C_1]; exact (mvPolyLeHouse ℓ 1).trans houseLeOne
/-- 用归纳法证明幂的上界。 -/
theorem powBoundAux_62 (ℓ : ℝ) (f : MvPolynomial (Fin r) F) (k : ℕ) :
    supportHouse_3 ℓ (f ^ k) ≤ supportHouse_3 ℓ f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact mvPolyLeOne_3 ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (valueNonneg_41 _ _))
/-- 用归纳法证明乘积的上界。 -/
theorem prodBound_2 (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportHouse_3 ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; exact mvPolyLeOne_3 ℓ
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (valueNonneg_41 _ _))
/-- 整理多项式得求值的上界。 -/
theorem aevalLeSupport_2 (ℓ : ℝ) {r' m : ℕ} (y : Fin r' → MvPolynomial (Fin r) F)
    (p : MvPolynomial (Fin r') F) {c K : ℝ} (hdegAux : ∀ κ ∈ p.support, κ.degree < m)
    (hc : ∀ κ, house (p.coeff κ) ≤ c) (hy : ∀ i, supportHouse_3 ℓ (y i) ≤ K) (hK : 1 ≤ K) :
    supportHouse_3 ℓ (aeval y p) ≤ (m : ℝ) ^ r' * c * K ^ m := by
  classical
  have hc0 : 0 ≤ c := (house_nonneg _).trans (hc 0)
  have htermA : ∀ κ ∈ p.support, supportHouse_3 ℓ (aeval y (monomial κ (p.coeff κ))) ≤ c * K ^ m := by
    intro κ hκ
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    refine (mulBoundAux_10 _ _ _).trans ?_
    refine mul_le_mul ((mvPolyLeHouse _ _).trans (hc κ)) ?_ (valueNonneg_41 _ _) hc0
    refine (prodBound_2 _ _ _).trans ?_
    calc ∏ i ∈ κ.support, supportHouse_3 ℓ (y i ^ κ i) ≤ ∏ i ∈ κ.support, K ^ κ i :=
          prod_le_prod₀ (fun i _ => valueNonneg_41 _ _) fun i _ =>
            (powBoundAux_62 _ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 _ _) (hy i) _)
      _ = K ^ κ.degree := by rw [prod_pow_eq_pow_sum, Finsupp.degree_apply]
      _ ≤ K ^ m := pow_le_pow_right₀ hK (hdegAux κ hκ).le
  have hsum : aeval y p = ∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)) := by
    conv_lhs => rw [as_sum p]
    rw [map_sum]
  rw [hsum]
  calc supportHouse_3 ℓ (∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)))
      ≤ ∑ κ ∈ p.support, supportHouse_3 ℓ (aeval y (monomial κ (p.coeff κ))) := sumBound_13 _ _ _
    _ ≤ ∑ κ ∈ p.support, c * K ^ m := sum_le_sum htermA
    _ = p.support.card * (c * K ^ m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ r' * (c * K ^ m) :=
        mul_le_mul_of_nonneg_right (cardLePow_55 _ hdegAux) (by positivity)
    _ = _ := by ring
end PairComm
end Arithmetic.AllDegreesForm.CoeffAddConstantCoeffMap
end
end

/- P.M27772 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial Finset CoeffAddConstantCoeffMap
section ProjectiveVarietiesMeasurableSet
/-- 化简后证明mvPolyAux_120恒等式。 -/
private lemma mvPolyEq_262 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (ha : a i₁ = 0) (hh : h i₁ = 0) :
    mvPolyAux_120 i₁ a h i₁ = X i₁ := by
  simp [mvPolyAux_120, ha, hh]
/-- 用归纳法证明constantCoeff恒等式。 -/
private lemma constantCoeffEqAeval {F : Type} [Field F] {r : ℕ}
    (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : constantCoeff (mvPolyAux_25 s P) = aeval s P := by
  unfold mvPolyAux_25
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp
/-- 用归纳法证明属于MvPolynomial。 -/
private lemma mvPolyEqMonomial_2 {R : Type} [CommRing R] {r : ℕ} (s : Finset (Fin r)) (e : Fin r → ℕ) :
    ∏ i ∈ s, (X i : MvPolynomial (Fin r) R) ^ e i =
      monomial (∑ i ∈ s, Finsupp.single i (e i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
/-- 整理多项式得幂恒等式。 -/
private lemma mvPolyEqRange_4 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (c : R) (a : ℕ) :
    (C c + X i₁ : MvPolynomial (Fin r) R) ^ a =
      ∑ k ∈ range (a + 1), C (c ^ (a - k) * (a.choose k : R)) * X i₁ ^ k := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_natCast]; ring
/-- 分情形证明该结论。 -/
private lemma univErase_9 {r : ℕ} (i₁ : Fin r) (μ : Fin r →₀ ℕ) :
    let b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i)
    b i₁ = 0 ∧ (∀ j, j ≠ i₁ → b j = μ j) ∧ μ = Finsupp.single i₁ (μ i₁) + b := by
  classical
  intro b
  have hb : ∀ j, b j = if j = i₁ then 0 else μ j := by
    intro j
    simp only [b, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [sum_ite_eq']
    by_cases hj : j = i₁ <;> simp [hj]
  refine ⟨by rw [hb, ite_eq_left rfl], fun j hj => by rw [hb, ite_eq_right hj], ?_⟩
  ext j
  rw [Finsupp.add_apply, hb, Finsupp.single_apply]
  by_cases hj : j = i₁
  · subst hj; simp
  · simp [hj, Ne.symm hj]
/-- 由整数约束推出i₁等条件同时成立。 -/
private lemma univEq_31 {R : Type} [CommRing R] {r : ℕ} (i₁ i₂ : Fin r) (hNeA : i₁ ≠ i₂)
    (c : R) (μ ν : Fin r →₀ ℕ) :
    (ν = μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 1) ∧
    (ν ≠ μ → ¬ DegreeMvPolyCond i₁ i₂ ν μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 0) := by
  classical
  obtain ⟨hb1, hbj, hμ⟩ := univErase_9 i₁ μ
  set b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i) with hBEqMatrix
  set a := μ i₁ with hAEqAdd_2
  have hcoeff : ((C c + X i₁) ^ a * ∏ i ∈ univ.erase i₁, X i ^ μ i :
      MvPolynomial (Fin r) R).coeff ν = if b ≤ ν then ∑ k ∈ range (a + 1),
        c ^ (a - k) * (a.choose k : R) * (if Finsupp.single i₁ k = ν - b then 1 else 0) else 0 := by
    rw [mvPolyEqMonomial_2, ← hBEqMatrix, mvPolyEqRange_4, coeff_mul_monomial']
    split_ifs with h
    · rw [mul_one, coeff_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
    · rfl
  have hform : ∀ k, b + Finsupp.single i₁ k = Finsupp.single i₁ k + b := fun k => add_comm _ _
  refine ⟨fun hνμ => ?_, fun hνμ hE => ?_⟩
  · rw [hcoeff, hνμ, ite_eq_left (by rw [hμ]; exact le_add_self)]
    have hsub : μ - b = Finsupp.single i₁ a := by
      conv_lhs => rw [hμ]
      rw [add_tsub_cancel_right]
    rw [hsub, sum_eq_single a]
    · simp
    · intro k _ hk
      rw [ite_eq_right fun h => hk (Finsupp.single_injective i₁ h), mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self a)) h
  · rw [hcoeff]
    split_ifs with hAddEqEq
    · refine sum_eq_zero fun k hk => ?_
      rw [ite_eq_right, mul_zero]
      intro hk'
      have hν : ν = Finsupp.single i₁ k + b := by rw [hk', tsub_add_cancel_of_le hAddEqEq]
      have hka : k ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rcases lt_or_eq_of_le hka with hlt | heq
      · apply hE
        right
        have e1 : ν i₁ = k := by rw [hν]; simp [hb1]
        have e2 : ν i₂ = μ i₂ := by
          rw [hν, hμ]; simp [hNeA]
        have e3A : ν.degree = k + b.degree := by rw [hν, map_add, Finsupp.degree_single]
        have e4 : μ.degree = a + b.degree := by
          conv_lhs => rw [hμ]
          rw [map_add, Finsupp.degree_single]
        refine ⟨?_, e2, ?_⟩
        · rw [e1, e3A, e4]; omega
        · rw [e1]; omega
      · exact hνμ (by rw [hν, heq, ← hμ])
    · rfl
end ProjectiveVarietiesMeasurableSet
section Bounds
/-- 化简后证明属于addSubmonoidIffCoeff。 -/
private lemma degreeIff_3 {r m : ℕ} (μ : Fin r →₀ ℕ) :
    μ ∈ addSubmonoidIffCoeff r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [addSubmonoidIffCoeff, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro h; exact ⟨_, h, rfl⟩
/-- 由整数约束推出DegreeMvPolyCond。 -/
private lemma notUnfold_2 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ DegreeMvPolyCond i₁ i₂ μ μ := by
  unfold DegreeMvPolyCond DegreeMvPoCond; omega
/-- 化简后证明DegreeMvPoCond。 -/
private lemma notUnfold {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ DegreeMvPoCond i₁ i₂ 0 μ := by
  unfold DegreeMvPoCond; simp
/-- 由整数约束推出μ.degree恒等式。 -/
private lemma degreeEq_10 {r : ℕ} {i₁ i₂ : Fin r} {μ : Fin r →₀ ℕ}
    (h : DegreeMvPolyCond i₁ i₂ 0 μ) : μ.degree = μ i₁ := by
  have hle := Finsupp.le_degree i₁ μ
  unfold DegreeMvPolyCond DegreeMvPoCond at h; simp at h; omega
/-- 由多项式不等式推出指数的上界。 -/
private lemma logNonneg_34 {m r : ℕ} {ℓ β A : ℝ} (hm : 2 ≤ m) (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β)
    (hA : ℓ + 3 * β + 3 * m * (r + 3) ≤ A) :
    (m : ℝ) ^ r * Real.exp β * ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (6 * m ^ 2 * A) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hMLeR_2 : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ha : (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hMLeR_2 (Real.exp_pos _).le
  have ha1Core : 1 + (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β + 1) := by
    have h1 : 1 ≤ Real.exp (r * m + β) := Real.one_le_exp (by positivity)
    rw [Real.exp_add (r * m + β) 1]
    nlinarith [mul_le_mul_of_nonneg_left he1 (Real.exp_pos (r * m + β)).le]
  have hY : 4 * Real.exp (ℓ + A) ≤ Real.exp (ℓ + A + 2) := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [mul_le_mul he1 he1 (by norm_num) (Real.exp_pos 1).le]
    calc 4 * Real.exp (ℓ + A) ≤ Real.exp 2 * Real.exp (ℓ + A) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (ℓ + A + 2) := by rw [← Real.exp_add]; ring_nf
  have hSgEqSm : (4 * Real.exp (ℓ + A)) ^ m ≤ Real.exp (m * (ℓ + A + 2)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hY m
  have hK : (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m ≤
      Real.exp (r * m + β + 1 + m * (ℓ + A + 2)) := by
    calc _ ≤ Real.exp (r * m + β + 1) * Real.exp (m * (ℓ + A + 2)) :=
          mul_le_mul ha1Core hSgEqSm (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hExpBound_11 : ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hK m
  have hallAux : (m : ℝ) ^ r * Real.exp β *
      ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (r * m + β + m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    calc _ ≤ Real.exp (r * m + β) * Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) :=
          mul_le_mul ha hExpBound_11 (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  refine hallAux.trans (Real.exp_le_exp.2 ?_)
  have hm2Aux : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
  have isCoprimeAlgebraMap_2 := mul_le_mul_of_nonneg_left hA hm2Aux
  have e1 : (r : ℝ) * m ≤ m ^ 3 * r := by nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e2 : (m : ℝ) * (r * m) ≤ m ^ 3 * r := by
    nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e3A : β ≤ m ^ 2 * β := by nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - 1)]
  have e4 : (m : ℝ) * β ≤ m ^ 2 * β := by
    nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - m)]
  have e5 : (m : ℝ) ≤ m ^ 3 := by nlinarith
  have e6 : (m : ℝ) ^ 2 ≤ m ^ 3 := by nlinarith
  nlinarith
/-- 分情形证明乘积的上界。 -/
private lemma supportHouseLeDegree {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ A : ℝ)
    {i₁ i₂ : Fin r} (hNeA : i₁ ≠ i₂) (μ : Fin r →₀ ℕ) (Γ : Fin r → MvPolynomial (Fin r) F)
    (h1 : supportHouse_3 ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A)) (h2 : supportHouse_3 ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A))
    (h3 : ∀ i, i ≠ i₂ → supportHouse_3 ℓ (Γ i) ≤ 8 * Real.exp ℓ) :
    supportHouse_3 ℓ (∏ i, Γ i ^ μ i) ≤
      8 ^ μ.degree * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A) := by
  classical
  set w : Fin r → ℝ := fun i => if i = i₁ then -A else if i = i₂ then A else 0 with hw
  have hΓ : ∀ i, supportHouse_3 ℓ (Γ i) ≤ 8 * Real.exp (ℓ + w i) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simpa [hw, sub_eq_add_neg] using h1
    · by_cases hi2Core : i = i₂
      · subst hi2Core; simpa [hw, hi1] using h2
      · simpa [hw, hi1, hi2Core] using h3 i hi2Core
  have hptAux : ∀ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ i + ((if i = i₁ then -((μ i₁ : ℝ) * A) else 0) +
      (if i = i₂ then (μ i₂ : ℝ) * A else 0)) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simp [hw, hNeA]; ring
    · by_cases hi2Core : i = i₂
      · subst hi2Core; simp [hw, hi1]; ring
      · simp [hw, hi1, hi2Core]; ring
  have hsum : ∑ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A := by
    rw [sum_congr rfl fun i _ => hptAux i, sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_ite_eq', mem_univ, ite_true, Finsupp.degree_eq_sum, Nat.cast_sum]
    ring
  calc supportHouse_3 ℓ (∏ i, Γ i ^ μ i) ≤ ∏ i, supportHouse_3 ℓ (Γ i ^ μ i) := prodBound_2 _ _ _
    _ ≤ ∏ i, (8 * Real.exp (ℓ + w i)) ^ μ i :=
        prod_le_prod₀ (fun i _ => valueNonneg_41 _ _) fun i _ =>
          (powBoundAux_62 _ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 _ _) (hΓ i) _)
    _ = 8 ^ μ.degree * Real.exp (∑ i, (μ i : ℝ) * (ℓ + w i)) := by
      rw [Real.exp_sum, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [mul_pow, Real.exp_nat_mul]
    _ = _ := by rw [hsum]
/-- 分情形证明supportHouse_3的上界。 -/
private lemma supportHouseLePow {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {i₁ i₂ : Fin r} {β A : ℝ} (N : MvPHouse s m i₁ i₂ β A) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A)
    (hSubringMembership_2 : β ≤ A) (hm : 1 ≤ m) (i : Fin r) :
    supportHouse_3 ℓ (N.suppIdeal i) ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
  set ι := algebraMap (𝓞 F) F
  set y : Fin r → MvPolynomial (Fin r) F := fun j => map ι (X j - C (N.a j) * X i₁) with hy
  have matrixAux_954 : N.suppIdeal i = y i + aeval y (map ι (N.h i)) := by
    simp only [MvPHouse.suppIdeal, mvPolyAux_120, polynomialEq_10, map_add, aeval_X, y, ι]
  set Y := 4 * Real.exp (ℓ + A) with hAlgebraMapEqAeval
  have hHahnSeriesEq : 1 ≤ Y := by
    have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); rw [hAlgebraMapEqAeval]; linarith
  have hX : ∀ j, supportHouse_3 ℓ (X j : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
    intro j
    have h := monomialLeHouse (F := F) ℓ (Finsupp.single j 1) 1
    rw [← X, Finsupp.degree_single, Nat.cast_one, mul_one] at h
    exact h.trans (by have := houseLeOne (F := F); nlinarith [Real.exp_pos ℓ])
  have ha : ∀ j, house (ι (N.a j)) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · subst hj; exact houseLeB_2 _ fun w => (N.hExpBound_3 w).2
    · have := N.leSupMemUnivLe j hj
      have h2 : Real.exp β ≤ Real.exp A := Real.exp_le_exp.2 hSubringMembership_2
      have h3 := Real.exp_pos A
      exact this.trans (by linarith)
  have hyjCore : ∀ j, supportHouse_3 ℓ (y j) ≤ Y := by
    intro j
    have e : y j = X j - C (ι (N.a j)) * X i₁ := by simp [y]
    rw [e]
    refine (subLeAdd_2 _ _ _).trans ?_
    have h1 := (mulBoundAux_10 ℓ (C (ι (N.a j))) (X i₁)).trans
      (mul_le_mul ((mvPolyLeHouse _ _).trans (ha j)) (hX i₁) (valueNonneg_41 _ _) (by positivity))
    have h2 := hX j
    have hexpAux : Real.exp (ℓ + A) = Real.exp ℓ * Real.exp A := Real.exp_add ℓ A
    have hA1 : 1 ≤ Real.exp A := Real.one_le_exp hA
    rw [hAlgebraMapEqAeval, hexpAux]
    nlinarith [Real.exp_pos ℓ]
  have hh : supportHouse_3 ℓ (aeval y (map ι (N.h i))) ≤ (m : ℝ) ^ r * Real.exp β * Y ^ m := by
    refine aevalLeSupport_2 ℓ y _ (fun κ hκ => ?_) (fun κ => ?_) hyjCore hHahnSeriesEq
    · have hκ' := support_map_subset _ _ hκ
      have := le_totalDegree hκ'
      have h2 := (N.hTotalDegreeLtM i).2
      have h3 : κ.degree = κ.sum fun _ e => e := Finsupp.degree_apply κ
      omega
    · rw [coeff_map]; exact N.h_le i κ
  rw [matrixAux_954]
  refine (addBound_36 _ _ _).trans ?_
  have hSgEqSm : Y ≤ Y ^ m := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ m := pow_le_pow_right₀ hHahnSeriesEq hm
  have := hyjCore i
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Y) m]
end Bounds
/-- 用归纳法证明求值恒等式。 -/
private lemma constantCoeffEq_13 {R : Type} [CommRing R] {r r' : ℕ}
    {Φ : Fin r' → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (f : MvPolynomial (Fin r') R) : constantCoeff (aeval Φ f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, hΦ n]; simp
/-- 分情形证明该结论。 -/
theorem algebraMapMvPoly_5 : ArithAllDegreesFormCond_47 := by
  intro hSR hMC F _ _ r m s i₁ i₂ ℓ β A N Φ γ hNeA hℓ hβ hA hinv hValueNonneg_24 hγ hcov μ hμ M
  classical
  set ι : 𝓞 F →+* F := algebraMap (𝓞 F) F with hι
  set G := mvPolyAux_120 i₁ N.a N.h with hG
  set G' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (G i) with hG'
  set Φ' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (Φ i) with latticeAux_18
  have hDiscriminantEq : ConstantCoeffMvPolyCond m Φ' G' := constantCoeffMapMapZeroGt ι hinv
  have mvPowerSeriesConstantCoeff_4 : ∀ i, constantCoeff (Φ' i) = 0 := fun i => (hDiscriminantEq.1 i).1
  have hG0Aux : ∀ i, constantCoeff (G' i) = 0 := fun i => (hDiscriminantEq.1 i).2
  have hInjectiveEqIsFractionRing : Function.Injective ι := RingOfIntegers.coe_injective
  obtain ⟨hμ1, hμm⟩ := (degreeIff_3 μ).1 hμ
  have hm2Aux : 2 ≤ m := by omega
  have hA0Core : 0 ≤ A := by nlinarith
  have hSubringMembership_2 : β ≤ A := by nlinarith
  obtain ⟨Γ, hunitAux_4, hOneBound_42, hAddEqAddBound_2, hRealEq_2⟩ := hSR F r m s i₁ i₂ ℓ β A N hNeA hℓ hβ hA
  have hMon : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ DegreeMvPoCond i₁ i₂ ν μ →
      (aeval Φ' (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0 :=
    fun ν hν hD => hMC F r m i₁ i₂ Φ' G' Γ hNeA hDiscriminantEq hunitAux_4 μ ν hν hD
  have hrel : ∀ i, ∃ P : MvPolynomial (Fin r) ℤ, i ≠ i₁ → DegreeCoeffCond m (mvPolyAux_25 s P) (G i) := by
    intro i
    by_cases hi : i = i₁
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨P, hP⟩ := N.rel i hi; exact ⟨P, fun _ => hP⟩
  choose PrA primeAux_32 using hrel
  have hGX : G' i₁ = X i₁ := by
    simp only [G', G, mvPolyEq_262 i₁ N.a N.h N.first.1 N.first.2, map_X]
  have hSingleEqHahnSeries : ∀ i, DegreeCoeffCond m (aeval Φ' (G' i)) (X i) := by
    intro i; have := (hDiscriminantEq.2 (X i)).1; rwa [aeval_X] at this
  set pure : Prop := μ.degree = μ i₁ with hpure
  set Q : MvPolynomial (Fin r) ℤ :=
    if pure then 0 else X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, PrA i ^ μ i with hQ
  set ctbleAlgNums := aeval Φ' (map ι (mvPolyAux_25 s Q)) with hBddDeg3
  have hPure : pure → ctbleAlgNums = 0 := by
    intro h; simp [ctbleAlgNums, Q, h, mvPolyAux_25]
  have hDegreeStrictBound : ¬ pure → ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (ν = μ → ctbleAlgNums.coeff ν = 1) ∧ (ν ≠ μ → ¬ DegreeMvPolyCond i₁ i₂ ν μ → ctbleAlgNums.coeff ν = 0) := by
    intro hp ν hν
    set Ψ : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
      (aeval Φ').toRingHom.comp ((map ι).comp (aeval fun i => C (s i) + X i).toRingHom) with hΨ
    have hUnivEq_25 : ctbleAlgNums = Ψ (X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, Ψ (PrA i) ^ μ i := by
      rw [hBddDeg3, hQ, ite_eq_right hp]
      change Ψ (X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, PrA i ^ μ i) = _
      rw [map_mul, map_pow, map_prod]
      simp_rw [map_pow]
    have hAddEqBy_13 : DegreeCoeffCond m (Ψ (X i₁)) (C (ι (s i₁)) + X i₁) := by
      have e : Ψ (X i₁) = C (ι (s i₁)) + aeval Φ' (G' i₁) := by
        rw [hGX]; simp [Ψ]
      rw [e]; exact coeffAdd (arithAllDegreesForm_30 m _) (hSingleEqHahnSeries i₁)
    have hPowEqBy_98 : ∀ i ∈ univ.erase i₁, DegreeCoeffCond m (Ψ (PrA i) ^ μ i) (X i ^ μ i) := by
      intro i hi
      have hi' : i ≠ i₁ := ne_of_mem_erase hi
      refine succPowSucc_6 (arithAllDegreesForm_34 ?_ (hSingleEqHahnSeries i)) _
      exact aevalAux_6 mvPowerSeriesConstantCoeff_4 (coeffMap ι (primeAux_32 i hi'))
    have hJA : DegreeCoeffCond m ctbleAlgNums ((C (ι (s i₁)) + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i) := by
      rw [hUnivEq_25]; exact coeffMulSumCongr (succPowSucc_6 hAddEqBy_13 _) (prodMembership_4 _ hPowEqBy_98)
    obtain ⟨h1, h2⟩ := univEq_31 i₁ i₂ hNeA (ι (s i₁)) μ ν
    exact ⟨fun e => (hJA ν hν).trans (h1 e), fun e hE => (hJA ν hν).trans (h2 e hE)⟩
  set lead : 𝓞 F := if pure then γ else 1 with hlead
  set W : MvPolynomial (Fin r) F := C (ι ((M : 𝓞 F) * lead)) * ∏ i, Γ i ^ μ i with hW
  set cW := aeval Φ' W with hcWCore
  have hDegree_2 : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ DegreeMvPoCond i₁ i₂ ν μ →
      cW.coeff ν = if ν = μ then ι ((M : 𝓞 F) * lead) else 0 := by
    intro ν hν hD
    rw [hcWCore, hW, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, hMon ν hν hD]
    split_ifs <;> simp
  choose cardEq_2 hzr using fun ν : Fin r →₀ ℕ =>
    houseBound_16 γ hValueNonneg_24 (cW.coeff ν - (M : F) * ctbleAlgNums.coeff ν)
  set S := (addSubmonoidIffCoeff r m).filter fun ν => DegreeMvPolyCond i₁ i₂ ν μ with hS
  have algebraMapAux_178 : μ ∉ S := fun h => notUnfold_2 i₁ i₂ μ (mem_filter.1 h).2
  obtain ⟨z, hz⟩ : ∃ z : MvPolynomial (Fin r) (𝓞 F),
      z = ∑ ν ∈ S, monomial ν (cardEq_2 ν) + (if pure then monomial μ (M : 𝓞 F) else 0) := ⟨_, rfl⟩
  have hCoeffMemS : ∀ ν ∈ S, z.coeff ν = cardEq_2 ν := by
    intro ν hν
    have hne' : μ ≠ ν := fun h => algebraMapAux_178 (h ▸ hν)
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, hne']
  have hCoeffEqPure : z.coeff μ = if pure then (M : 𝓞 F) else 0 := by
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, algebraMapAux_178]
  have hzo : ∀ ν, ν ∉ S → ν ≠ μ → z.coeff ν = 0 := by
    intro ν hν hne'
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, Ne.symm hne']
  obtain ⟨P', hP'⟩ := hγ (aeval G z)
  set P : MvPolynomial (Fin r) ℤ := C M * Q + P' with hP
  set T := map ι (mvPolyAux_25 s P) with hT
  have hSpanEq_6 : T = C (M : F) * map ι (mvPolyAux_25 s Q) + map ι (mvPolyAux_25 s P') := by
    simp [T, P, mvPolyAux_25]
  have hcoord : ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (aeval Φ' T).coeff ν = (M : F) * ctbleAlgNums.coeff ν + ι γ * ι (z.coeff ν) := by
    have h1 : DegreeCoeffCond m (map ι (mvPolyAux_25 s P')) (C (ι γ) * aeval G' (map ι z)) := by
      have := coeffMap ι hP'
      rwa [map_mul, map_C, polynomialEq_10] at this
    have h2 : DegreeCoeffCond m (aeval Φ' (map ι (mvPolyAux_25 s P'))) (C (ι γ) * map ι z) := by
      refine arithAllDegreesForm_34 (aevalAux_6 mvPowerSeriesConstantCoeff_4 h1) ?_
      rw [map_mul, aeval_C, algebraMap_eq]
      exact coeffMulSumCongr (arithAllDegreesForm_30 m _) (hDiscriminantEq.2 _).1
    intro ν hν
    rw [hSpanEq_6, map_add, map_mul, aeval_C, algebraMap_eq, coeff_add', coeff_C_mul, h2 ν hν,
      coeff_C_mul, coeff_map]
  obtain ⟨e, he⟩ : ∃ e : (Fin r →₀ ℕ) → F,
      e = fun ν => ι γ * ι (cardEq_2 ν) + (M : F) * ctbleAlgNums.coeff ν - cW.coeff ν := ⟨_, rfl⟩
  have hHouseEqBy_3 : ∀ ν, house (e ν) ≤ Real.exp β := by
    intro ν
    have h : e ν = -((cW.coeff ν - (M : F) * ctbleAlgNums.coeff ν) - (γ : F) * (cardEq_2 ν : F)) := by
      rw [he]; ring
    rw [h, houseEq]; exact (hzr ν).trans hcov
  obtain ⟨E, hE⟩ : ∃ E : MvPolynomial (Fin r) F, E = ∑ ν ∈ S, monomial ν (e ν) := ⟨_, rfl⟩
  have hEcAux : ∀ κ, E.coeff κ = if κ ∈ S then e κ else 0 := by
    intro κ; rw [hE]; simp [coeff_monomial]
  have hByEq_227 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ DegreeMvPoCond i₁ i₂ κ μ := by
    intro κ hκ hS' hD
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hD; exact notUnfold i₁ i₂ μ hD
    · exact hS' (mem_filter.2 ⟨(degreeIff_3 κ).2 ⟨by omega, hκ⟩, Or.inl hD⟩)
  have hByEq_142 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ pure → ¬ DegreeMvPolyCond i₁ i₂ κ μ := by
    intro κ hκ hS' hp hEImpl
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hEImpl; exact hp (degreeEq_10 hEImpl)
    · exact hS' (mem_filter.2 ⟨(degreeIff_3 κ).2 ⟨by omega, hκ⟩, hEImpl⟩)
  have hCoeffEq_46 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → κ ≠ μ → ctbleAlgNums.coeff κ = 0 := by
    intro κ hκ hS' hne'
    by_cases hp : pure
    · rw [hPure hp, mvPolyEqZero_19]
    · exact (hDegreeStrictBound hp κ hκ).2 hne' (hByEq_142 κ hκ hS' hp)
  have hJ2 : DegreeCoeffCond m (aeval Φ' T) (cW + E) := by
    intro κ hκ
    rw [hcoord κ hκ, coeff_add', hEcAux]
    by_cases hIntermediateFieldEqTop_4 : κ ∈ S
    · rw [ite_eq_left hIntermediateFieldEqTop_4, hCoeffMemS κ hIntermediateFieldEqTop_4, he]; ring
    · rw [ite_eq_right hIntermediateFieldEqTop_4, add_zero, hDegree_2 κ hκ (hByEq_227 κ hκ hIntermediateFieldEqTop_4)]
      by_cases hCase : κ = μ
      · rw [ite_eq_left hCase, hCase, hCoeffEqPure]
        by_cases hp : pure
        · rw [hPure hp, mvPolyEqZero_19]; simp [lead, hp]; ring
        · rw [(hDegreeStrictBound hp μ hμm).1 rfl]; simp [lead, hp]
      · rw [ite_eq_right hCase, hCoeffEq_46 κ hκ hIntermediateFieldEqTop_4 hCase, hzo κ hIntermediateFieldEqTop_4 hCase]; simp
  have hTSubsetIcc : DegreeCoeffCond m T (W + aeval G' E) := by
    have h1 : DegreeCoeffCond m T (aeval G' (aeval Φ' T)) := arithAllDegreesForm_40 (hDiscriminantEq.2 T).2
    have h2 : DegreeCoeffCond m (aeval G' (aeval Φ' T)) (aeval G' (cW + E)) := aevalAux_6 hG0Aux hJ2
    have h3 : DegreeCoeffCond m (aeval G' (cW + E)) (W + aeval G' E) := by
      rw [map_add]; exact coeffAdd (hDiscriminantEq.2 W).2 (arithAllDegreesForm_30 m _)
    exact arithAllDegreesForm_34 h1 (arithAllDegreesForm_34 h2 h3)
  have hAevalEq_107 : ∀ ν, ι ((aeval Φ (mvPolyAux_25 s P)).coeff ν) = (aeval Φ' T).coeff ν := by
    intro ν; rw [← coeff_map, polynomialEq_10]
  have hDegreeEqMapZero : (0 : Fin r →₀ ℕ).degree < m := by rw [map_zero]; omega
  have h0S : (0 : Fin r →₀ ℕ) ∉ S := fun h => by
    have := (degreeIff_3 _).1 (mem_filter.1 h).1; rw [map_zero] at this; omega
  have hLe_118 : (0 : Fin r →₀ ℕ) ≠ μ := fun h => by rw [← h, map_zero] at hμ1; omega
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  ·
    rw [evalEqZero_4, RingHom.mem_ker]
    apply hInjectiveEqIsFractionRing
    rw [map_zero]
    have h : ι (aeval s P) = (aeval Φ' T).coeff 0 := by
      rw [← constantCoeffEqAeval, ← constantCoeff_map, ← hT, ← constantCoeffEq_13 mvPowerSeriesConstantCoeff_4,
        constantCoeff_eq]
    rw [h, hcoord 0 hDegreeEqMapZero, hCoeffEq_46 0 hDegreeEqMapZero h0S hLe_118, hzo 0 h0S hLe_118]
    simp
  ·
    apply hInjectiveEqIsFractionRing
    rw [hAevalEq_107, hcoord μ hμm, hCoeffEqPure]
    by_cases hp : pure
    · rw [hPure hp, mvPolyEqZero_19, ite_eq_left hp, hlead, ite_eq_left hp, map_mul, map_intCast]
      ring
    · rw [(hDegreeStrictBound hp μ hμm).1 rfl, ite_eq_right hp, hlead, ite_eq_right hp]
      simp
  ·
    intro ν hν hne' hEImpl
    have hPowBound_82 : ν ∉ S := fun h => hEImpl (mem_filter.1 h).2
    have hSubmChartEq_3 := ((degreeIff_3 ν).1 hν).2
    apply hInjectiveEqIsFractionRing
    rw [hAevalEq_107, hcoord ν hSubmChartEq_3, hCoeffEq_46 ν hSubmChartEq_3 hPowBound_82 hne', hzo ν hPowBound_82 hne']
    simp
  ·
    intro κ hκ
    have hc : (((mvPolyAux_25 s P).coeff κ : 𝓞 F) : F) = W.coeff κ + (aeval G' E).coeff κ := by
      rw [← coeff_add', ← hTSubsetIcc κ hκ, hT, coeff_map]
    have hK1 : 1 ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
      have h1 : 1 ≤ 1 + (m : ℝ) ^ r * Real.exp β := by
        have := Real.exp_pos β; have := pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) r; nlinarith
      have h2 : 1 ≤ (4 * Real.exp (ℓ + A)) ^ m := by
        apply one_le_pow₀
        have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); linarith
      nlinarith
    have realAux_64 : supportHouse_3 ℓ (aeval G' E) ≤ Real.exp (6 * m ^ 2 * A) := by
      refine (aevalLeSupport_2 ℓ G' E (fun ν hν => ?_) (fun ν => ?_)
        (fun i => supportHouseLePow N ℓ hℓ hA0Core hSubringMembership_2 (by omega) i) hK1).trans
        (logNonneg_34 hm2Aux hℓ hβ hA)
      · have hν' := mem_support_iff.1 hν
        rw [hEcAux] at hν'
        split_ifs at hν' with hPowBound_82
        · exact ((degreeIff_3 ν).1 (mem_filter.1 hPowBound_82).1).2
        · exact absurd rfl hν'
      · rw [hEcAux]; split_ifs
        · exact hHouseEqBy_3 ν
        · rw [numberFieldEqZero]; exact (Real.exp_pos β).le
    have hi'0Aux : house (ι ((M : 𝓞 F) * lead)) ≤
        |(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1) := by
      rw [map_mul, map_intCast]
      refine (house_mul_le _ _).trans (mul_le_mul (houseBound_7 M) ?_ (house_nonneg _)
        (abs_nonneg _))
      rw [hlead]
      split_ifs
      · exact le_rfl
      · rw [map_one]; exact houseLeOne
    have clsAux_10 := supportHouseLeDegree ℓ A hNeA μ Γ hOneBound_42 hAddEqAddBound_2 hRealEq_2
    have h8Aux : (8 : ℝ) ^ μ.degree ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hμm.le
    have hSupportHouseLeDegree : supportHouse_3 ℓ W ≤ |(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) *
        8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
      rw [hW]
      refine (mulBoundAux_10 _ _ _).trans ?_
      have hL0Aux : 0 ≤ (if μ.degree = μ i₁ then house (γ : F) else 1) := by
        split_ifs
        · exact house_nonneg _
        · exact zero_le_one
      calc supportHouse_3 ℓ (C (ι ((M : 𝓞 F) * lead))) * supportHouse_3 ℓ (∏ i, Γ i ^ μ i)
          ≤ (|(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1)) *
            (8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
            refine mul_le_mul ((mvPolyLeHouse _ _).trans hi'0Aux) (clsAux_10.trans ?_)
              (valueNonneg_41 _ _) (by positivity)
            exact mul_le_mul_of_nonneg_right h8Aux (Real.exp_pos _).le
        _ = _ := by ring
    rw [hc]
    calc house (W.coeff κ + (aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree)
        ≤ (house (W.coeff κ) + house ((aeval G' E).coeff κ)) * Real.exp (ℓ * κ.degree) :=
          mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
      _ = house (W.coeff κ) * Real.exp (ℓ * κ.degree) +
          house ((aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree) := by ring
      _ ≤ supportHouse_3 ℓ W + supportHouse_3 ℓ (aeval G' E) :=
          (add_le_add) (houseBound_5 _ _ _) (houseBound_5 _ _ _)
      _ ≤ _ := add_le_add hSupportHouseLeDegree realAux_64
/-- 验证该结论。 -/
theorem arithAllDegreesForm_31 : ArithAllDegreesFormCond_47 := algebraMapMvPoly_5
end Arithmetic.AllDegreesForm
end
end

/- P.M80147 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DegreeOfOneDegreeOfZero
open NumberField Module MvPolynomial
section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}
/-- 化简后证明DegreeCoeffCond的等价刻画。 -/
theorem subIff_27 {m : ℕ} {η η' : MvPolynomial (Fin r) R} : DegreeCoeffCond m η η' ↔ DegreeCoeffCond m (η - η') 0
    := by
  unfold DegreeCoeffCond
  simp [sub_eq_zero]
/-- 由hμ推出DegreeCoeffCond。 -/
theorem DegreeCoeffCond.trans' {m : ℕ} {η η' η'' : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m η η') (h' : DegreeCoeffCond m
    η' η'') :
    DegreeCoeffCond m η η'' := fun μ hμ => (h μ hμ).trans (h' μ hμ)
/-- 由hμ推出DegreeCoeffCond。 -/
theorem DegreeCoeffCond.symm' {m : ℕ} {η η' : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m η η') : DegreeCoeffCond m η' η :=
  fun μ hμ => (h μ hμ).symm
/-- 由hμ推出DegreeCoeffCond。 -/
theorem DegreeCoeffCond.mono {m k : ℕ} {η η' : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m η η') (hk : k ≤ m) :
    DegreeCoeffCond k η η' :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hk)
/-- 化简后证明DegreeCoeffCond。 -/
theorem DegreeCoeffCond.add {m : ℕ} {α β γ ε : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m α β) (h' : DegreeCoeffCond m γ ε) :
    DegreeCoeffCond m (α + γ) (β + ε) := by
  intro μ hμ
  simp [h μ hμ, h' μ hμ]
/-- 改写后证明DegreeCoeffCond。 -/
theorem DegreeCoeffCond.mprA {ι : Type} {m : ℕ} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R}
    (h : ∀ i ∈ t, DegreeCoeffCond m (α i) (β i)) : DegreeCoeffCond m (∑ i ∈ t, α i) (∑ i ∈ t, β i) := by
  intro μ hμ
  rw [coeff_sum, coeff_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi μ hμ
/-- 改写后证明DegreeCoeffCond。 -/
theorem DegreeCoeffCond.polyAbs {m : ℕ} {α β : MvPolynomial (Fin r) R} (c : R) (h : DegreeCoeffCond m α β) :
    DegreeCoeffCond m (C c * α) (C c * β) := by
  intro μ hμ
  rw [coeff_C_mul, coeff_C_mul, h μ hμ]
/-- 分情形证明DegreeCoeffCond。 -/
theorem coeffMulSumEqZero {m k : ℕ} {α β : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m α 0) (h' : DegreeCoeffCond k β
    0) :
    DegreeCoeffCond (m + k) (α * β) 0 := by
  intro μ hμ
  have e : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by simp
  rw [coeff_mul, e]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hd : x.1.degree + x.2.degree < m + k := by rw [← map_add, hx]; exact hμ
  by_cases h1 : x.1.degree < m
  · simp [h x.1 h1]
  · simp [h' x.2 (by omega)]
/-- 由整数约束推出DegreeCoeffCond。 -/
theorem DegreeCoeffCond.mul {m k : ℕ} {α β α' β' : MvPolynomial (Fin r) R} (h : DegreeCoeffCond (m + 1) α β) (h0 :
    DegreeCoeffCond m α 0)
    (h' : DegreeCoeffCond (k + 1) α' β') (h0Aux : DegreeCoeffCond k α' 0) : DegreeCoeffCond (m + k + 1) (α * α') (β * β') := by
  have hβ : DegreeCoeffCond m β 0 := DegreeCoeffCond.trans' (DegreeCoeffCond.symm' (DegreeCoeffCond.mono h (Nat.le_succ m))) h0
  rw [subIff_27] at h h' ⊢
  have e : α * α' - β * β' = (α - β) * α' + β * (α' - β') := by ring
  rw [e]
  have h1 := coeffMulSumEqZero h h0Aux
  have h2 := coeffMulSumEqZero hβ h'
  have h3 := DegreeCoeffCond.add (DegreeCoeffCond.mono h1 (show m + k + 1 ≤ m + 1 + k by omega))
    (DegreeCoeffCond.mono h2 (show m + k + 1 ≤ m + (k + 1) by omega))
  rwa [add_zero] at h3
/-- 用归纳法证明DegreeCoeffCond等条件同时成立。 -/
theorem DegreeCoeffCond.pow {k : ℕ} {α β : MvPolynomial (Fin r) R} (h : DegreeCoeffCond (k + 1) α β) (h0 : DegreeCoeffCond k α
    0) (n : ℕ) :
    DegreeCoeffCond (n * k + 1) (α ^ n) (β ^ n) ∧ DegreeCoeffCond (n * k) (α ^ n) 0 := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ⟨DegreeCoeffCond.mul ih.1 ih.2 h h0, coeffMulSumEqZero ih.2 h0⟩
/-- 用归纳法证明DegreeCoeffCond等条件同时成立。 -/
theorem DegreeCoeffCond.prodMemCard_2 {ι : Type} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R} (n : ι → ℕ)
    (h : ∀ i ∈ t, DegreeCoeffCond 2 (α i) (β i)) (h0 : ∀ i ∈ t, DegreeCoeffCond 1 (α i) 0) :
    DegreeCoeffCond (∑ i ∈ t, n i + 1) (∏ i ∈ t, α i ^ n i) (∏ i ∈ t, β i ^ n i) ∧
      DegreeCoeffCond (∑ i ∈ t, n i) (∏ i ∈ t, α i ^ n i) 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | insert i t hi ih =>
    have hp := DegreeCoeffCond.pow (h i (Finset.mem_insert_self i t)) (h0 i (Finset.mem_insert_self i t)) (n
        i)
    simp only [mul_one] at hp
    have ih' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨DegreeCoeffCond.mul hp.1 hp.2 ih'.1 ih'.2, coeffMulSumEqZero hp.2 ih'.2⟩
/-- 由整数约束推出DegreeCoeffCond。 -/
theorem sumMemFinsuppAntidiag {a : ℕ} {η : MvPolynomial (Fin r) R} (h : DegreeCoeffCond a η 0) :
    DegreeCoeffCond (a + 1) η (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (η.coeff μ)) := by
  intro ν hν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hν) with hlt | heq
  · rw [h ν hlt, show (0 : MvPolynomial (Fin r) R).coeff ν = 0 by simp]
    refine (Finset.sum_eq_zero fun μ hμ => ite_eq_right_iff.mpr fun hμν => ?_).symm
    subst hμν
    exfalso
    rw [Finset.mem_finsuppAntidiag] at hμ
    have : μ.degree = a := by rw [Finsupp.degree_eq_sum]; exact hμ.1
    omega
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hNeA
      exact ite_eq_right_iff.mpr fun h => absurd h hNeA
    · intro hν'
      exfalso
      apply hν'
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨by rw [← Finsupp.degree_eq_sum]; exact heq, Finset.subset_univ _⟩
end ExpSr
section Taylor
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
omit [NumberField F] in
/-- 用归纳法证明DegreeCoeffCond。 -/
theorem mvPolyAeval_19 (s : Fin r → 𝓞 F) (Q : MvPolynomial (Fin r) ℤ) :
    DegreeCoeffCond 1 (mvPolyAux_25 s Q) (C (aeval s Q)) := by
  intro μ hμ
  have hμ0 : μ = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    exact hμ
  subst hμ0
  rw [coeff_zero_C, ← constantCoeff_eq]
  unfold mvPolyAux_25
  induction Q using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
omit [NumberField F] in
/-- 由map_add推出和式恒等式。 -/
theorem addEq_76 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (P + Q) = mvPolyAux_25 s P + mvPolyAux_25 s Q := map_add _ P Q
omit [NumberField F] in
/-- 由map_mul推出乘积恒等式。 -/
theorem mulEq_143 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (P * Q) = mvPolyAux_25 s P * mvPolyAux_25 s Q := map_mul _ P Q
omit [NumberField F] in
/-- 由map_sum推出和式恒等式。 -/
theorem mvPolyEq_104 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (∑ i ∈ t, P i) = ∑ i ∈ t, mvPolyAux_25 s (P i) := map_sum _ P t
omit [NumberField F] in
/-- 化简后证明乘积恒等式。 -/
theorem mvPolyEq_92 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin
    r) ℤ)
    (n : ι → ℕ) : mvPolyAux_25 s (∏ i ∈ t, P i ^ n i) = ∏ i ∈ t, mvPolyAux_25 s (P i) ^ n i := by
  simp only [mvPolyAux_25, map_prod, map_pow]
omit [NumberField F] in
/-- 由map_prod推出乘积恒等式。 -/
theorem prodEq_11 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (∏ i ∈ t, P i) = ∏ i ∈ t, mvPolyAux_25 s (P i) := map_prod _ P t
omit [NumberField F] in
/-- 用归纳法证明所需的q存在。 -/
theorem existsMvPoly_3 {ι : Type} [Fintype ι] (s : Fin r → 𝓞 F)
    (κ : ι → MvPolynomial (Fin r) ℤ) (hκ : ∀ j, aeval s (κ j) = 0) (n : ℕ) (x : MvPolynomial (Fin
        r) ℤ)
    (hx : x ∈ Ideal.span (Set.range κ) ^ n) : ∃ q : (Fin n → ι) → 𝓞 F,
      DegreeCoeffCond (n + 1) (mvPolyAux_25 s x) (∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k))) := by
  classical
  have hOneStrictBound_3 : ∀ j, DegreeCoeffCond 1 (mvPolyAux_25 s (κ j)) 0 := fun j => by
    have h := mvPolyAeval_19 s (κ j)
    rwa [hκ j, map_zero] at h
  have hzeroA : ∀ α : MvPolynomial (Fin r) (𝓞 F), DegreeCoeffCond 0 α 0 := fun _ μ hμ => absurd hμ
      (Nat.not_lt_zero _)
  have hprodA : ∀ (i : ℕ) (f : Fin i → ι), DegreeCoeffCond i (mvPolyAux_25 s (∏ k, κ (f k))) 0 := by
    intro i
    induction i with
    | zero => exact fun _ => hzeroA _
    | succ i ih =>
      intro f
      have h := coeffMulSumEqZero (hOneStrictBound_3 (f 0)) (ih (fun k => f k.succ))
      rw [show 1 + i = i + 1 by omega] at h
      simpa only [Fin.prod_univ_succ, mvPolyAux_25, map_mul] using h
  have htermA : ∀ (i : ℕ) (q : (Fin i → ι) → 𝓞 F),
      DegreeCoeffCond i (∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k))) 0 := by
    intro i q
    have h := DegreeCoeffCond.mprA (m := i) (Finset.univ : Finset (Fin i → ι))
      (α := fun f => C (q f) * mvPolyAux_25 s (∏ k, κ (f k))) (β := fun _ => 0)
      (fun f _ => by simpa only [zero_add] using coeffMulSumEqZero (hzeroA (C (q f))) (hprodA i f))
    simpa only [Finset.sum_const_zero] using h
  refine Submodule.pow_induction_on_left' (M := Ideal.span (Set.range κ))
    (C := fun n x _ => ∃ q : (Fin n → ι) → 𝓞 F,
      DegreeCoeffCond (n + 1) (mvPolyAux_25 s x) (∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k)))) ?_ ?_ ?_ hx
  · intro Q
    refine ⟨fun _ => aeval s Q, ?_⟩
    simpa [mvPolyAux_25] using mvPolyAeval_19 s Q
  · rintro x y i - - ⟨q, hq⟩ ⟨q', hq'⟩
    refine ⟨q + q', ?_⟩
    have h := DegreeCoeffCond.add hq hq'
    rw [← Finset.sum_add_distrib] at h
    simpa only [mvPolyAux_25, map_add, Pi.add_apply, add_mul] using h
  · rintro m hm i x - ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
    set A : MvPolynomial (Fin r) (𝓞 F) := ∑ j, C (aeval s (c j)) * mvPolyAux_25 s (κ j) with hAEqAdd
    set sm39 : MvPolynomial (Fin r) (𝓞 F) := ∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k)) with hBdefCore
    have hA : DegreeCoeffCond 2 (mvPolyAux_25 s (∑ j, c j * κ j)) A := by
      have h := DegreeCoeffCond.mprA (m := 2) (Finset.univ : Finset ι)
        (α := fun j => mvPolyAux_25 s (c j) * mvPolyAux_25 s (κ j))
        (β := fun j => C (aeval s (c j)) * mvPolyAux_25 s (κ j))
        (fun j _ => DegreeCoeffCond.mul (m := 0) (k := 1) (mvPolyAeval_19 s (c j)) (hzeroA _)
          (fun μ _ => rfl) (hOneStrictBound_3 j))
      rw [hAEqAdd]
      simpa only [mvPolyAux_25, map_sum, map_mul] using h
    have hA0Core : DegreeCoeffCond 1 A 0 := by
      have h := DegreeCoeffCond.mprA (m := 1) (Finset.univ : Finset ι)
        (α := fun j => C (aeval s (c j)) * mvPolyAux_25 s (κ j)) (β := fun _ => 0)
        (fun j _ => by simpa only [zero_add] using coeffMulSumEqZero (hzeroA (C (aeval s (c j)))) (hOneStrictBound_3
            j))
      rw [hAEqAdd]
      simpa only [Finset.sum_const_zero] using h
    have hm0 : DegreeCoeffCond 1 (mvPolyAux_25 s (∑ j, c j * κ j)) 0 := DegreeCoeffCond.trans' (DegreeCoeffCond.mono hA (by
        norm_num)) hA0Core
    have hx0 : DegreeCoeffCond i (mvPolyAux_25 s x) 0 := DegreeCoeffCond.trans' (DegreeCoeffCond.mono hq (Nat.le_succ i)) (htermA i q)
    have h := DegreeCoeffCond.mul (m := 1) (k := i) hA hm0 hq hx0
    rw [show 1 + i + 1 = i.succ + 1 by omega] at h
    refine ⟨fun g => aeval s (c (g 0)) * q (fun k => g k.succ), ?_⟩
    have hsum : A * sm39 = ∑ g : Fin (i + 1) → ι,
        C (aeval s (c (g 0)) * q (fun k => g k.succ)) * mvPolyAux_25 s (∏ k, κ (g k)) := by
      rw [hAEqAdd, hBdefCore, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (i + 1) => ι) _ _ ?_
      rintro ⟨j, f⟩
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ,
        mvPolyAux_25, map_mul]
      ring
    rw [← hsum]
    simpa only [mvPolyAux_25, map_mul] using h
end Taylor
section Bounds
variable {r : ℕ} {ℓ : ℝ}
/-- 由h.1推出DegreeOfCoeffCond。 -/
theorem DegreeOfCoeffCond.mono {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : DegreeOfCoeffCond ℓ k P B) (hk :
    k ≤ k')
    (hB : B ≤ B') : DegreeOfCoeffCond ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩
/-- 逐步推得DegreeOfCoeffCond。 -/
theorem DegreeOfCoeffCond.add {k : ℕ} {P P' : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : DegreeOfCoeffCond ℓ k P B)
    (h' : DegreeOfCoeffCond ℓ k P' B') : DegreeOfCoeffCond ℓ k (P + P') (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans (max_le (h.1 i) (h'.1 i)), fun μ => ?_⟩
  rw [show (P + P').coeff μ = P.coeff μ + P'.coeff μ by simp, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ
        * μ.degree) :=
        (add_mul) _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)
/-- 用归纳法证明DegreeOfCoeffCond。 -/
theorem DegreeOfCoeffCond.mprA {ι : Type} {k : ℕ} (t : Finset ι) {P : ι → MvPolynomial (Fin r) ℤ} {B : ι → ℝ}
    (h : ∀ i ∈ t, DegreeOfCoeffCond ℓ k (P i) (B i)) : DegreeOfCoeffCond ℓ k (∑ i ∈ t, P i) (∑ i ∈ t, B i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact DegreeOfCoeffCond.add (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i
        (Finset.mem_insert_of_mem hi))
/-- 改写后证明DegreeOfCoeffCond。 -/
theorem degreeOfOneCoeffOne : DegreeOfCoeffCond (r := r) ℓ 0 1 1 := by
  classical
  refine ⟨fun i => by simp [degreeOf_one], fun μ => ?_⟩
  rw [coeff_one]
  split_ifs with hμ
  · subst hμ
    simp
  · simp
/-- 用归纳法证明DegreeOfCoeffCond。 -/
theorem DegreeOfCoeffCond.pow
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k'
        P' B' →
      DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {p : MvPolynomial (Fin r) ℤ} {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (h : DegreeOfCoeffCond ℓ k p b) (n : ℕ) :
    DegreeOfCoeffCond ℓ (n * k) (p ^ n) (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2)) := by
  induction n with
  | zero => simpa using (degreeOfOneCoeffOne (r := r) (ℓ := ℓ))
  | succ n ih =>
    have h1 := hmul (n * k) k (p ^ n) p _ _ ih h
    rw [← pow_succ] at h1
    refine DegreeOfCoeffCond.mono h1 (le_of_eq (by ring)) ?_
    have hMulNonneg : (0 : ℝ) ≤ k * r := by positivity
    calc Real.exp (((n * k : ℕ) : ℝ) * r) * (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2) * b)
        = b ^ (n + 1) * Real.exp (((n * k : ℕ) : ℝ) * r + k * r * (n : ℝ) ^ 2) := by
          rw [Real.exp_add, pow_succ]; ring
      _ ≤ b ^ (n + 1) * Real.exp (k * r * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
          push_cast
          nlinarith [mul_nonneg hMulNonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
/-- 用归纳法证明DegreeOfCoeffCond。 -/
theorem DegreeOfCoeffCond.prodMemCard_2
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k'
        P' B' →
      DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {ι : Type} (t : Finset ι) (p : ι → MvPolynomial (Fin r) ℤ) (n : ι → ℕ) {k : ℕ} {b : ℝ} (hb : 0
        ≤ b)
    (h : ∀ i ∈ t, DegreeOfCoeffCond ℓ k (p i) b) :
    DegreeOfCoeffCond ℓ ((∑ i ∈ t, n i) * k) (∏ i ∈ t, p i ^ n i)
      (b ^ (∑ i ∈ t, n i) * Real.exp (k * r * ((∑ i ∈ t, n i : ℕ) : ℝ) ^ 2)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (degreeOfOneCoeffOne (r := r) (ℓ := ℓ))
  | @insert j t hj ih =>
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    set N := ∑ i ∈ t, n i
    set m := n j
    have hp := DegreeOfCoeffCond.pow hmul hb (h j (Finset.mem_insert_self j t)) m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm, pow_zero, one_mul, zero_add]
      exact ih'
    · have h1 := hmul (N * k) (m * k) _ _ _ _ ih' hp
      rw [mul_comm (∏ i ∈ t, p i ^ n i)] at h1
      refine DegreeOfCoeffCond.mono h1 (le_of_eq (by ring)) ?_
      have hMulNonneg : (0 : ℝ) ≤ k * r := by positivity
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hN : (0 : ℝ) ≤ N := by positivity
      calc Real.exp (((N * k : ℕ) : ℝ) * r) * (b ^ N * Real.exp (k * r * (N : ℝ) ^ 2) *
            (b ^ m * Real.exp (k * r * (m : ℝ) ^ 2)))
          = b ^ (m + N) * Real.exp (((N * k : ℕ) : ℝ) * r + k * r * (N : ℝ) ^ 2 + k * r * (m : ℝ)
              ^ 2) := by
            rw [Real.exp_add, Real.exp_add, pow_add]; ring
        _ ≤ b ^ (m + N) * Real.exp (k * r * ((m + N : ℕ) : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
            push_cast
            nlinarith [mul_nonneg (mul_nonneg hMulNonneg hN) (by linarith : (0 : ℝ) ≤ 2 * m - 1)]
end Bounds
end Arithmetic.AllDegreesForm.DegreeOfOneDegreeOfZero
end
end

/- P.M80423 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial DegreeOfOneDegreeOfZero
section Field
variable (F : Type) [Field F] [NumberField F]
/-- 由h1推出logRootDiscriminant非负。 -/
private theorem valueNonneg_250 : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)
/-- 由多项式不等式推出维数的上界。 -/
private theorem unfoldFinrankLe : 2 ≤ finrankExp F := by
  unfold finrankExp
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (valueNonneg_250 F)
  have hd2Core : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith
/-- 由线性关系推出logAux_4至少为一。 -/
private theorem oneBound_57 : 1 ≤ logAux_4 F := by
  unfold logAux_4
  have h6Aux : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h3 : Real.log 6 ≤ Real.log (3 * finrankExp F) :=
    Real.log_le_log (by norm_num) (by linarith [unfoldFinrankLe F])
  linarith [valueNonneg_250 F]
/-- 由多项式不等式推出维数的上界。 -/
private theorem finrankLeExpLog : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ expLog F := by
  unfold expLog
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set L := Real.log (finrank ℚ F) with hL
  have hL0Aux : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
  have h8Aux : (8 : ℝ) ≤ Real.exp 4 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hsq : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hd]
  calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp 4 * Real.exp (2 * L) := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right h8Aux (Real.exp_pos _).le
    _ = Real.exp (4 + 2 * L) := by rw [Real.exp_add]
    _ ≤ Real.exp (4 * (1 + L) ^ 2) := Real.exp_le_exp.2 (by nlinarith)
variable {F}
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseBound_31 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding
/-- 改写后证明共轭绝对值的上界。 -/
private theorem numberFieldLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
variable (F)
/-- 由多项式不等式推出所需的δ存在。 -/
private theorem differentIdealNeHouse_2 : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ Real.exp (logAux_4 F) ∧ house ((δ : F)⁻¹) ≤ 1 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast this
    linarith
  have hNeA : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have hnorm : ((FractionalIdeal.absNorm
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :
          ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (logRootDiscriminant F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F),
        Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
    unfold logRootDiscriminant
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
    exact le_of_eq (by simp [Nat.cast_natAbs])
  obtain ⟨u, hu, hbal_2⟩ := hnormValuePos F _ (fun _ => Real.exp (logRootDiscriminant F)) hNeA
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ := unfoldFinrankLe F
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (valueNonneg_250 F)
  have hlowAux : ∀ w : InfinitePlace F, 1 ≤ w (δ : F) := fun w => by
    have := (hbal_2 w).1
    have h2 : 1 ≤ finrankExp F * Real.exp (logRootDiscriminant F) := by nlinarith
    exact h2.trans this
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · rintro rfl
    have := hlowAux (InfinitePlace.mk σ)
    simp only [map_zero] at this
    norm_num at this
  · refine numberFieldLeR fun w => (hbal_2 w).2.trans (le_of_eq ?_)
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by linarith)]
  · refine numberFieldLeR fun w => ?_
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (hlowAux w)
end Field
section ExpHalfOneLeFloorIff
/-- 用外延性验证基数的上界。 -/
private theorem finsuppAntidiagLeCard (r a : ℕ) :
    ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card : ℝ) ≤ ((a : ℝ) + 1) ^ r := by
  classical
  have hle : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a, ∀ i, μ i < a + 1 := by
    intro μ hμ i
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := Finset.single_le_sum (f := (μ : Fin r → ℕ)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hμ.1] at h
    omega
  have hcard : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card ≤ (a + 1) ^ r := by
    calc _ ≤ (Finset.univ : Finset (Fin r → Fin (a + 1))).card := by
          refine Finset.card_le_card_of_injOn
            (fun μ i => if h : μ i < a + 1 then (⟨μ i, h⟩ : Fin (a + 1)) else 0)
                (by intro _ _; simp) ?_
          intro μ hμ ν hν hμν
          ext i
          have h := congrFun hμν i
          simpa [hle μ hμ i, hle ν hν i] using h
      _ = (a + 1) ^ r := by simp
  exact_mod_cast hcard
/-- 由多项式不等式推出指数的上界。 -/
private theorem expBound_113 (a r : ℕ) (Λ B D N : ℝ) (hΛ : 1 ≤ Λ) (hr : (r : ℝ) ≤ Λ) (hB : 1 ≤ B)
    (hD0 : 0 ≤ D)
    (hD : D ≤ Real.exp Λ) (hN : N ≤ ((a : ℝ) + 1) ^ r) :
    (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) +
      N * (Real.exp r * ((D * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
            Real.exp (2 * Λ)) *
        (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) ≤
    Real.exp (70 * (a + 1) ^ 2 * Λ) * B := by
  have hL0Aux : 0 ≤ Λ := by linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hB0 : 0 ≤ B := by linarith
  have hPowEqPowLePowRight_3 : 2 ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
  have hExpEqBy_14 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h4 : (4 : ℝ) ^ (r * a) ≤ Real.exp (2 * a * Λ) := by
    calc (4 : ℝ) ^ (r * a) ≤ Real.exp 2 ^ (r * a) := pow_le_pow_left₀ (by norm_num) hExpEqBy_14 _
      _ = Real.exp (((r * a : ℕ) : ℝ) * 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * a * Λ) := Real.exp_le_exp.2
          (by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hN' : N ≤ Real.exp (a * Λ) := by
    calc N ≤ ((a : ℝ) + 1) ^ r := hN
      _ ≤ Real.exp a ^ r := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (a : ℝ)]) _
      _ = Real.exp (r * a) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (a * Λ) := Real.exp_le_exp.2
          (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hr' : Real.exp r ≤ Real.exp Λ := Real.exp_le_exp.2 hr
  have h8Aux : Real.exp (8 * Λ) ^ a = Real.exp (a * (8 * Λ)) := (Real.exp_nat_mul _ _).symm
  have hOrderBound : Real.exp (40 * Λ) ^ a = Real.exp (a * (40 * Λ)) := (Real.exp_nat_mul _ _).symm
  have hExpEq_58 : Real.exp (2 * r * a ^ 2) ≤ Real.exp (2 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have hExpEq_59 : Real.exp (2 * (a * 2) * r) ≤ Real.exp (4 * a * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hExpEq_77 : Real.exp (4 * r * a ^ 2) ≤ Real.exp (4 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have two : ∀ E x y : ℝ, x ≤ B * Real.exp E → y ≤ B * Real.exp E → x + y ≤
      B * Real.exp (E + Λ) := by
    intro E x y hx hy
    have := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_3 (mul_nonneg hB0 (Real.exp_pos E).le)
    rw [Real.exp_add]
    nlinarith only [this, hx, hy]
  have one_le : ∀ E : ℝ, 0 ≤ E → ∀ x : ℝ, x ≤ Real.exp E → x ≤ B * Real.exp E := by
    intro E _ x hx
    nlinarith only [Real.exp_pos E, hx, hB]
  rw [h8Aux, hOrderBound]
  have hinAux : D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ) ≤ Real.exp ((a + 3) * Λ) := by
    have e1 : Real.exp Λ * Real.exp ((a + 1) * Λ) = Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * Λ) ≤ Real.exp ((a + 2) * Λ) := Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux])
    have e3A : Real.exp ((a + 3) * Λ) = Real.exp Λ * Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e4 := mul_le_mul_of_nonneg_right hD (Real.exp_pos ((a + 1) * Λ)).le
    have e5 := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_3 (Real.exp_pos ((a + 2) * Λ)).le
    nlinarith only [e1, e2, e3A, e4, e5]
  have coefficientNormAux : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
      (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul hr'
          (mul_le_mul hinAux (mul_le_mul_of_nonneg_left hExpEq_58 (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
              Real.exp ((2 * a ^ 2 + 11 * a + 4) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    refine one_le _ (by positivity) _ (hle.trans (heq.le.trans (Real.exp_le_exp.2 ?_)))
    nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux]
  have hEb : B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (mul_le_mul hExpEq_59
        (mul_le_mul_of_nonneg_left hExpEq_58 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
        Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    have hE : 0 ≤ (2 * a ^ 2 + 15 * a + 1) * Λ := by positivity
    refine two _ _ _ ?_ (one_le _ hE _ (hle.trans heq.le))
    exact le_mul_of_one_le_right hB0 (Real.one_le_exp hE)
  set MatrixMulApplyCond := B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp
          (2 * r * a ^ 2)))) with expAux_165
  have hFinsuppAntidiag : 0 ≤ MatrixMulApplyCond := by positivity
  have dirAux_12 : D * MatrixMulApplyCond + Real.exp (2 * Λ) ≤ B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) := by
    have hMap_3 : Real.exp Λ * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) =
        Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← Real.exp_add]; ring_nf
    refine two _ _ _ ?_ (one_le _ (by positivity) _ (Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux])))
    calc D * MatrixMulApplyCond ≤ Real.exp Λ * (B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ)) :=
          mul_le_mul hD hEb hFinsuppAntidiag (Real.exp_pos _).le
      _ = B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← hMap_3]; ring
  have hT2Core : N * (Real.exp r * ((D * MatrixMulApplyCond + Real.exp (2 * Λ)) *
      (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
          B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : N * (Real.exp r * ((D * MatrixMulApplyCond + Real.exp (2 * Λ)) *
        (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
        Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
      refine mul_le_mul hN' (mul_le_mul hr'
          (mul_le_mul dirAux_12 (mul_le_mul_of_nonneg_left hExpEq_77 (Real.exp_pos _).le)
        (by positivity) (by positivity)) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) =
              B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
      have : Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) = Real.exp (a * Λ) * (Real.exp Λ *
          (Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) *
              (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
        simp only [← Real.exp_add]; ring_nf
      rw [this]; ring
    exact hle.trans heq.le
  have hsum := two _ _ _ coefficientNormAux hT2Core
  refine hsum.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB0
  nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux]
end ExpHalfOneLeFloorIff
/-- 由多项式不等式推出该结论。 -/
theorem sizeLog : ArithAllDegreesFormCond_31 := by
  intro hN hV hK hD hPow F _ _ r a s ℓ Λ B hP hB P matrixAux_954 hle
  classical
  obtain ⟨hValueNonneg_25, hMulBound_27, hΛ⟩ := hP.size
  have hs := hP.normLeHeight
  have diffExp : 0 ≤ Real.log (expLog F) := by unfold expLog; rw [Real.log_exp]; positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hLogEqBy_23 : logAux_4 F ≤ Λ := by linarith
  have realAux_47 : 1 ≤ Λ := (oneBound_57 F).trans hLogEqBy_23
  have hDegree : (r : ℝ) ≤ Λ := by linarith [oneBound_57 F]
  have hbl : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ := by
    refine (finrankLeExpLog F).trans ?_
    calc expLog F = Real.exp (Real.log (expLog F)) :=
          (Real.exp_log (by unfold expLog; positivity)).symm
      _ ≤ Real.exp Λ := Real.exp_le_exp.2 (by linarith [oneBound_57 F])
  obtain ⟨δ, hByEq_23, hMvPolyDistinct_6, hMinLeRightEq, hAlgOfSizeEq_3⟩ := differentIdealNeHouse_2 F
  have hHouseEqExpLeExp_2 : house (δ : F) ≤ Real.exp Λ := hMinLeRightEq.trans (Real.exp_le_exp.2 hLogEqBy_23)
  choose RangeIsAlgClosedCond finsuppAntidiagAux_2 finsuppAntidiagAux using hD F r s ℓ Λ δ hP hByEq_23 hHouseEqExpLeExp_2
  have hsurj : Function.Surjective (valueAux s) := fun x => (hP.matrixCard.lift x).imp fun c hc => hc.1
  have hmem := hPow F r a s δ hMvPolyDistinct_6 hsurj (fun i => ⟨RangeIsAlgClosedCond i, finsuppAntidiagAux_2 i⟩) P matrixAux_954
  obtain ⟨κ, hFinsuppAntidiag_2, hLogFactorial⟩ := hK F r s ℓ Λ hP
  have hValueNonneg_22 : ∀ j, aeval s (κ j) = 0 := fun j => by
    have h : κ j ∈ evalEqZero_4 s := hFinsuppAntidiag_2 ▸ Ideal.subset_span ⟨j, rfl⟩
    exact RingHom.mem_ker.1 h
  rw [← hFinsuppAntidiag_2] at hmem
  obtain ⟨q, hq⟩ := existsMvPoly_3 s κ hValueNonneg_22 a P hmem
  have hAddStrictBound_2 : δ ^ a ≠ 0 := pow_ne_zero _ hMvPolyDistinct_6
  choose c hc using fun f => huFractionalIdeal F (q f) (δ ^ a) hAddStrictBound_2
  obtain ⟨ofRealMulVec, hxr⟩ : ∃ ofRealMulVec : (Fin a → Fin (4 ^ r)) → 𝓞 F, ∀ f, ofRealMulVec f = q f - c f * δ ^ a :=
      ⟨_, fun _ => rfl⟩
  have hFinrankExpEqBy : finrankExp F ≤ Real.exp Λ := by
    refine le_trans ?_ (Real.exp_le_exp.2 hLogEqBy_23)
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by linarith [unfoldFinrankLe F])]
    have := Real.one_le_exp (valueNonneg_250 F)
    nlinarith [unfoldFinrankLe F]
  have hHouseEqBy_11 : ∀ f, house ((ofRealMulVec f : 𝓞 F) : F) ≤ Real.exp ((a + 1) * Λ) := by
    intro f
    have hHouseEqBy_10 : house (((δ ^ a : 𝓞 F)) : F) ≤ Real.exp (a * Λ) := by
      push_cast
      calc house ((δ : F) ^ a) ≤ house (δ : F) ^ a := (house_pow _ _).le
        _ ≤ Real.exp Λ ^ a := pow_le_pow_left₀ (house_nonneg _) hHouseEqExpLeExp_2 a
        _ = Real.exp (a * Λ) := (Real.exp_nat_mul Λ a).symm
    apply numberFieldLeR
    intro w
    rw [hxr f]
    calc w ((q f - c f * δ ^ a : 𝓞 F) : F) ≤ finrankExp F * w ((δ ^ a : 𝓞 F) : F) := hc f w
      _ ≤ Real.exp Λ * Real.exp (a * Λ) :=
          mul_le_mul hFinrankExpEqBy ((houseBound_31 w _).trans hHouseEqBy_10) (by positivity) (by positivity)
      _ = Real.exp ((a + 1) * Λ) := by rw [← Real.exp_add]; ring_nf
  have hMulLeOne_3 : ∀ j, DegreeCoeffCond 1 (mvPolyAux_25 s (κ j)) 0 := fun j => by
    simpa [hValueNonneg_22 j] using mvPolyAeval_19 s (κ j)
  have hOneLeMul_2 : ∀ f : Fin a → Fin (4 ^ r), DegreeCoeffCond a (mvPolyAux_25 s (∏ k, κ (f k))) 0 := fun f => by
    have h := (DegreeCoeffCond.prodMemCard_2 Finset.univ (α := fun k => mvPolyAux_25 s (κ (f k)))
      (β := fun k => mvPolyAux_25 s (κ (f k))) (fun _ => 1) (fun k _ => fun _ _ => rfl)
          (fun k _ => hMulLeOne_3 (f k))).2
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    rwa [prodEq_11]
  obtain ⟨specCommRingCat_9, hValueNonneg_4⟩ : ∃ η : MvPolynomial (Fin r) (𝓞 F), η = ∑ f,
      C (c f) * mvPolyAux_25 s (∏ k, κ (f k)) :=
    ⟨_, rfl⟩
  have hValueNonneg_21 : DegreeCoeffCond a specCommRingCat_9 0 := by
    have h := DegreeCoeffCond.mprA Finset.univ (fun f _ => DegreeCoeffCond.polyAbs (c f) (hOneLeMul_2 f))
    simpa [← hValueNonneg_4] using h
  have hsplit : (∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k))) =
      ∑ f, C (ofRealMulVec f) * mvPolyAux_25 s (∏ k, κ (f k)) + C (δ ^ a) * specCommRingCat_9 := by
    rw [hValueNonneg_4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hxr f]
    simp only [map_sub, map_mul]
    ring
  have hmainA : DegreeCoeffCond (a + 1) (mvPolyAux_25 s P)
      (∑ f, C (ofRealMulVec f) * mvPolyAux_25 s (∏ k, κ (f k)) + C (δ ^ a) * specCommRingCat_9) :=
    hsplit ▸ hq
  have hhom := sumMemFinsuppAntidiag hValueNonneg_21
  have hMvPolyEq_67 : ∀ i, DegreeCoeffCond 1 (mvPolyAux_25 s (RangeIsAlgClosedCond i)) 0 := fun i => by
    refine DegreeCoeffCond.trans' (DegreeCoeffCond.mono (finsuppAntidiagAux_2 i) (by norm_num)) ?_
    intro μ hμ
    have : μ = 0 := by rwa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    subst this
    simp [coeff_C_mul, coeff_X]
  have hPi : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
      DegreeCoeffCond (a + 1) (mvPolyAux_25 s (∏ i, RangeIsAlgClosedCond i ^ μ i)) (C (δ ^ a) * monomial μ 1) ∧
      DegreeCoeffCond a (mvPolyAux_25 s (∏ i, RangeIsAlgClosedCond i ^ μ i)) 0 := by
    intro μ hμ
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := DegreeCoeffCond.prodMemCard_2 Finset.univ (α := fun i => mvPolyAux_25 s (RangeIsAlgClosedCond i)) (β := fun i => C δ * X i)
      (fun i => μ i) (fun i _ => finsuppAntidiagAux_2 i) (fun i _ => hMvPolyEq_67 i)
    simp only [hμ.1] at h
    have e2 : (∏ i, (C δ * X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) = C (δ ^ a) * monomial μ 1 := by
      have hm : (monomial μ (1 : 𝓞 F)) = ∏ i, (X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
        intro i; simp
      rw [hm, ← hμ.1, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow]
    rw [mvPolyEq_92, ← e2]
    exact h
  have hlift : ∀ x : 𝓞 F, ∃ Q : MvPolynomial (Fin r) ℤ,
      DegreeOfCoeffCond ℓ 1 Q (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
          aeval s Q = x := by
    intro x
    obtain ⟨ofRealIdentity, hcx, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨Q, hQ, hQs⟩ := (hN F r 1 1 1 s ℓ _ 0 hs).2.2 ofRealIdentity hw
    exact ⟨Q, hQ, hQs.trans hcx⟩
  choose Lx hOneLeLog hliftAux_3 using fun f => hlift (ofRealMulVec f)
  choose Le hLe hliftCoeff using fun μ : Fin r →₀ ℕ => hlift (specCommRingCat_9.coeff μ)
  have hmulN : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), DegreeOfCoeffCond ℓ k P B →
      DegreeOfCoeffCond ℓ k' P' B' →
      DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) :=
    fun k k' P P' B B' => (hN F r k k' 0 s ℓ B B' hs).2.1 P P'
  have hKle : ∀ f : Fin a → Fin (4 ^ r), DegreeOfCoeffCond ℓ (a * 2) (∏ k, κ (f k))
      (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := fun f => by
    have h := DegreeOfCoeffCond.prodMemCard_2 hmulN Finset.univ (fun k => κ (f k)) (fun _ => 1) (k := 2)
      (Real.exp_pos _).le (fun k _ => hLogFactorial (f k))
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    convert h using 2
  refine ⟨∑ f, Lx f * ∏ k, κ (f k) +
    ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, RangeIsAlgClosedCond i ^ μ i, ?_, ?_⟩
  · have h1 : DegreeCoeffCond (a + 1) (mvPolyAux_25 s (∑ f, Lx f * ∏ k, κ (f k)))
        (∑ f, C (ofRealMulVec f) * mvPolyAux_25 s (∏ k, κ (f k))) := by
      rw [mvPolyEq_104]
      refine DegreeCoeffCond.mprA _ fun f _ => ?_
      rw [mulEq_143]
      have h := DegreeCoeffCond.mul (m := 0) (k := a) (α := mvPolyAux_25 s (Lx f)) (β := C (ofRealMulVec f))
        (by simpa [hliftAux_3 f] using mvPolyAeval_19 s (Lx f))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (fun _ _ => rfl) (hOneLeMul_2 f)
      rwa [zero_add] at h
    have h2 : DegreeCoeffCond (a + 1) (mvPolyAux_25 s (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i,
        RangeIsAlgClosedCond i ^ μ i))
        (C (δ ^ a) * ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (specCommRingCat_9.coeff μ)) := by
      rw [mvPolyEq_104, Finset.mul_sum]
      refine DegreeCoeffCond.mprA _ fun μ hμ => ?_
      rw [mulEq_143]
      have h := DegreeCoeffCond.mul (m := 0) (k := a) (α := mvPolyAux_25 s (Le μ)) (β := C (specCommRingCat_9.coeff μ))
        (by simpa [hliftCoeff μ] using mvPolyAeval_19 s (Le μ))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (hPi μ hμ).1 (hPi μ hμ).2
      rw [zero_add] at h
      convert h using 1
      rw [C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_comm]
    have h3 := DegreeCoeffCond.polyAbs (δ ^ a) (DegreeCoeffCond.symm' hhom)
    have h4 := DegreeCoeffCond.add h1 (DegreeCoeffCond.trans' h2 h3)
    rw [← addEq_76] at h4
    exact DegreeCoeffCond.trans' h4 (DegreeCoeffCond.symm' hmainA)
  · have coefficientNormAux : ∀ f : Fin a → Fin (4 ^ r), DegreeOfCoeffCond ℓ (4 * a + 1) (Lx f * ∏ k, κ (f k))
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
          (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := fun f => by
      have h := hmulN 1 (a * 2) _ _ _ _ (hOneLeLog f) (hKle f)
      refine DegreeOfCoeffCond.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hHouseEqBy_11 f
    have hS1 := DegreeOfCoeffCond.mprA Finset.univ (fun f _ => coefficientNormAux f)
    have hcoefCore : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        house ((specCommRingCat_9.coeff μ : 𝓞 F) : F) ≤ B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
      intro μ hμ
      have hdegAux : μ.degree = a := by
        rw [Finset.mem_finsuppAntidiag] at hμ; rw [Finsupp.degree_eq_sum]; exact hμ.1
      have hc := hmainA μ (by omega)
      have hc' : (mvPolyAux_25 s P).coeff μ =
          ∑ f, ofRealMulVec f * (mvPolyAux_25 s (∏ k, κ (f k))).coeff μ + δ ^ a * specCommRingCat_9.coeff μ := by
        rw [hc, show ∀ p q : MvPolynomial (Fin r) (𝓞 F), (p + q).coeff μ =
            p.coeff μ + q.coeff μ from
          fun p q => by simp, coeff_sum, coeff_C_mul]
        simp only [coeff_C_mul]
      have hMvPolyEq_17 : (δ : F) ≠ 0 := by exact_mod_cast hMvPolyDistinct_6
      have he : ((specCommRingCat_9.coeff μ : 𝓞 F) : F) = ((δ : F)⁻¹) ^ a *
          (((mvPolyAux_25 s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
            (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) := by
        have hinv : (δ : F) ^ a * ((δ : F)⁻¹) ^ a = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hMvPolyEq_17, one_pow]
        rw [hc']; push_cast; linear_combination (-((specCommRingCat_9.coeff μ : 𝓞 F) : F)) * hinv
      have hA : house (((mvPolyAux_25 s P).coeff μ : 𝓞 F) : F) ≤ B := by
        have h := hle μ (by omega)
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hKc : ∀ f : Fin a → Fin (4 ^ r),
          house ((((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F)) : F) ≤
          Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := by
        intro f
        have h := (hN F r (a * 2) 0 (a + 1) s ℓ _ 0 hs).1 _ (hKle f) μ (by omega)
        push_cast at h
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hS : house (∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
          (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) ≤
          (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
        refine (house_sum_le_sum_house _ _).trans ?_
        refine (Finset.sum_le_sum fun f _ => (house_mul_le _ _).trans
          (mul_le_mul (hHouseEqBy_11 f) (hKc f) (house_nonneg _) (by positivity))).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [← pow_mul]
      rw [he]
      calc house (((δ : F)⁻¹) ^ a * (((mvPolyAux_25 s P).coeff μ : F) + (-1 : ℤ) * ∑ f,
            ((ofRealMulVec f : 𝓞 F) : F) *
            (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)))
          ≤ house ((δ : F)⁻¹) ^ a * (house (((mvPolyAux_25 s P).coeff μ : 𝓞 F) : F) + house
              (((-1 : ℤ) : F)) *
            house (∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
                (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F))) := by
            refine (house_mul_le _ _).trans ?_
            rw [← house_pow]
            exact mul_le_mul_of_nonneg_left
                ((house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _)))
              (house_nonneg _)
        _ ≤ 1 ^ a * (B + 1 * ((4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) *
                (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))))) := by
            simp only [house_intCast, abs_neg, abs_one, Int.cast_one, one_mul]
            exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) hAlgOfSizeEq_3 a) (by linarith [hA, hS])
              (add_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
        _ = _ := by ring
    have hT2Core : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        DegreeOfCoeffCond ℓ (4 * a + 1) (Le μ * ∏ i, RangeIsAlgClosedCond i ^ μ i)
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 *
            (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
          Real.exp (2 * Λ)) * (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) := fun μ hμ => by
      have hsum : ∑ i, μ i = a := (Finset.mem_finsuppAntidiag.1 hμ).1
      have hHmulNEq := DegreeOfCoeffCond.prodMemCard_2 hmulN Finset.univ RangeIsAlgClosedCond (fun i => μ i) (k := 4) (Real.exp_pos _).le
        (fun i _ => finsuppAntidiagAux i)
      simp only [hsum, Nat.cast_ofNat] at hHmulNEq
      have h := hmulN 1 (a * 4) _ _ _ _ (hLe μ) hHmulNEq
      refine DegreeOfCoeffCond.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hcoefCore μ hμ
    have coeff52 := DegreeOfCoeffCond.add hS1 (DegreeOfCoeffCond.mprA _ hT2Core)
    refine DegreeOfCoeffCond.mono coeff52 le_rfl ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← pow_mul]
    exact expBound_113 a r Λ B _ _ realAux_47 hDegree hB (by positivity) hbl (finsuppAntidiagLeCard r a)
end Arithmetic.AllDegreesForm
end
end
