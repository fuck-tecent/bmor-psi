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

/- P.M83887 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)
/-- 化简后证明共轭绝对值为零。 -/
private theorem houseEqZero_3 : house (0 : F) = 0 := by simp [house]
/-- 化简后证明共轭绝对值为一。 -/
private theorem houseEqOne_2 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1
/-- 化简后证明共轭绝对值恒等式。 -/
private theorem houseEq_3 (x : F) : house (-x) = house x := by simp [house]
/-- 改写后证明supportHouse_3恒等式。 -/
private theorem supportHouseEqHouse_9 {η : MvPolynomial (Fin r) F} {s : Finset (Fin r →₀ ℕ)}
    (hs : η.support ⊆ s) :
    supportHouse_3 ℓ η = ∑ μ ∈ s, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold supportHouse_3
  refine Finset.sum_subset hs fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, houseEqZero_3, zero_mul]
/-- 由sum_nonneg推出supportHouse_3非负。 -/
private theorem valueNonneg_41 (η : MvPolynomial (Fin r) F) : 0 ≤ supportHouse_3 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le
/-- 化简后证明supportHouse_3为零。 -/
private theorem supportHouseEqZero : supportHouse_3 ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [supportHouse_3]
/-- 改写后证明和式的上界。 -/
private theorem addBound_36 (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η + η') ≤ supportHouse_3 ℓ η + supportHouse_3 ℓ η' := by
  classical
  rw [supportHouseEqHouse_9 ℓ (s := η.support ∪ η'.support) support_add,
    supportHouseEqHouse_9 ℓ (s := η.support ∪ η'.support) Finset.subset_union_left,
    supportHouseEqHouse_9 ℓ (s := η.support ∪ η'.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (η + η').coeff μ = η.coeff μ + η'.coeff μ from rfl, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
/-- 化简后证明supportHouse_3恒等式。 -/
private theorem unfoldSupportNegEq (η : MvPolynomial (Fin r) F) : supportHouse_3 ℓ (-η) = supportHouse_3 ℓ η := by
  simp [supportHouse_3, houseEq_3]
/-- 改写后证明和式的上界。 -/
private theorem sumBound_13 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∑ i ∈ t, f i) ≤ ∑ i ∈ t, supportHouse_3 ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [supportHouseEqZero]) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (addBound_36 ℓ _ _).trans (add_le_add le_rfl ih)
/-- 改写后证明supportHouse_3恒等式。 -/
private theorem supportHouseEqHouse_3 (μ : Fin r →₀ ℕ) (c : F) :
    supportHouse_3 ℓ (monomial μ c) = house c * Real.exp (ℓ * μ.degree) := by
  classical
  rw [supportHouseEqHouse_9 ℓ (s := {μ}) support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp
/-- 整理多项式得乘积的上界。 -/
private theorem mulBoundAux_10 (η η' : MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (η * η') ≤ supportHouse_3 ℓ η * supportHouse_3 ℓ η' := by
  have hprodA : η * η' = ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
      monomial (μ + ν) (η.coeff μ * η'.coeff ν) := by
    conv_lhs => rw [η.as_sum, η'.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  calc supportHouse_3 ℓ (η * η')
      ≤ ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
          supportHouse_3 ℓ (monomial (μ + ν) (η.coeff μ * η'.coeff ν)) := by
        rw [hprodA]
        exact (sumBound_13 ℓ _ _).trans (Finset.sum_le_sum fun μ _ => sumBound_13 ℓ _ _)
    _ ≤ ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
          house (η.coeff μ) * Real.exp (ℓ * μ.degree) *
            (house (η'.coeff ν) * Real.exp (ℓ * ν.degree)) := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
        rw [supportHouseEqHouse_3, map_add, Nat.cast_add, mul_add, Real.exp_add]
        calc house (η.coeff μ * η'.coeff ν) * (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree))
            ≤ house (η.coeff μ) * house (η'.coeff ν) *
                (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree)) :=
              mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
          _ = _ := by ring
    _ = supportHouse_3 ℓ η * supportHouse_3 ℓ η' := by rw [supportHouse_3, supportHouse_3, Finset.sum_mul_sum]
/-- 改写后证明supportHouse_3恒等式。 -/
private theorem supportHouseEqHouse (c : F) : supportHouse_3 ℓ (C c : MvPolynomial (Fin r) F) = house c := by
  rw [C_apply, supportHouseEqHouse_3]
  simp
/-- 改写后证明supportHouse_3恒等式。 -/
private theorem supportHouseEqExp (i : Fin r) : supportHouse_3 ℓ (X i : MvPolynomial (Fin r) F) = Real.exp ℓ := by
  change supportHouse_3 ℓ (monomial (Finsupp.single i 1) (1 : F)) = _
  rw [supportHouseEqHouse_3, Finsupp.degree_single, houseEqOne_2]
  simp
/-- 改写后证明supportHouse_3为一。 -/
private theorem supportHouseEqOne_2 : supportHouse_3 ℓ (1 : MvPolynomial (Fin r) F) = 1 := by
  rw [← C_1, supportHouseEqHouse, houseEqOne_2]
/-- 用归纳法证明幂的上界。 -/
private theorem powBoundAux_62 (η : MvPolynomial (Fin r) F) (n : ℕ) :
    supportHouse_3 ℓ (η ^ n) ≤ supportHouse_3 ℓ η ^ n := by
  induction n with
  | zero => simp [supportHouseEqOne_2]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (valueNonneg_41 ℓ _))
/-- 改写后证明乘积的上界。 -/
private theorem prodBound_2 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∏ i ∈ t, f i) ≤ ∏ i ∈ t, supportHouse_3 ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [supportHouseEqOne_2]) ?_
  intro a t ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (valueNonneg_41 ℓ _))
/-- 逐步推得求值的上界。 -/
private theorem aevalLeSupport_2 {p : MvPolynomial (Fin r) F} {z : Fin r → MvPolynomial (Fin r) F}
    {B ρ : ℝ} (hB : ∀ μ, house (p.coeff μ) ≤ B) (kAux : 0 ≤ ρ) (algMap148 : ρ ≤ 1)
    (hz : ∀ i, supportHouse_3 ℓ (z i) ≤ ρ) (hdegAux : ∀ μ ∈ p.support, 2 ≤ μ.degree) :
    supportHouse_3 ℓ (aeval z p) ≤ p.support.card * (B * ρ ^ 2) := by
  rw [aeval_def, eval₂_eq', algebraMap_eq]
  refine (sumBound_13 ℓ _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun μ hμ => ?_
  refine (mulBoundAux_10 ℓ _ _).trans ?_
  rw [supportHouseEqHouse]
  have hprodA : supportHouse_3 ℓ (∏ i, z i ^ μ i) ≤ ρ ^ 2 := by
    refine (prodBound_2 ℓ _ _).trans ?_
    calc ∏ i, supportHouse_3 ℓ (z i ^ μ i) ≤ ∏ i, ρ ^ μ i :=
          Finset.prod_le_prod₀ (fun i _ => valueNonneg_41 ℓ _) fun i _ =>
            (powBoundAux_62 ℓ _ _).trans (pow_le_pow_left₀ (valueNonneg_41 ℓ _) (hz i) _)
      _ = ρ ^ μ.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      _ ≤ ρ ^ 2 := pow_le_pow_of_le_one kAux algMap148 (hdegAux μ hμ)
  exact mul_le_mul (hB μ) hprodA (valueNonneg_41 ℓ _) ((house_nonneg _).trans (hB μ))
end Norm
/-- 化简后证明基数的上界。 -/
private theorem supportLeTotalDegree {R : Type} [CommRing R] {r m : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p.totalDegree < m) : (p.support.card : ℝ) ≤ (m : ℝ) ^ r := by
  have h : p.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range m).card := by
    refine Finset.card_le_card_of_injOn (fun μ => ⇑μ) (fun μ hμ => ?_)
      (fun μ _ ν _ hμν => DFunLike.coe_injective hμν)
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have h1 : μ.degree ≤ p.totalDegree := le_totalDegree hμ
    exact (Finsupp.le_degree i μ).trans_lt (h1.trans_lt hp)
  simp only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  exact_mod_cast h
section Ideals
variable {F : Type} [Field F] {r : ℕ}
/-- 化简后证明constantCoeff为零。 -/
private theorem constantCoeffEqZero_6 {p : MvPolynomial (Fin r) F}
    (hp : p ∈ Ideal.span (Set.range X)) : constantCoeff p = 0 := by
  have hle : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ≤
      RingHom.ker constantCoeff := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; simp)
  exact RingHom.mem_ker.1 (hle hp)
/-- 改写后证明属于Ideal.span。 -/
private theorem aevalMemIdeal_7 {S : Type} [CommRing S] [Algebra F S] (z : Fin r → S)
    {p : MvPolynomial (Fin r) F} (hp : p ∈ Ideal.span (Set.range X)) :
    aeval z p ∈ Ideal.span (Set.range z) := by
  have h := Ideal.mem_map_of_mem (aeval z) hp
  rw [Ideal.map_span, ← Set.range_comp] at h
  simpa [Function.comp_def] using h
/-- 逐点验证属于Ideal.span。 -/
private theorem evalIdeal3 {S : Type} [CommRing S] [Algebra F S] (u v : Fin r → S)
    (q : MvPolynomial (Fin r) F) : aeval u q - aeval v q ∈ Ideal.span (Set.range (u - v)) := by
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk F, comp_aeval_apply, comp_aeval_apply]
  refine congrArg (fun f => aeval f q) (funext fun i => ?_)
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, rfl⟩
/-- 整理多项式得属于Ideal.span。 -/
private theorem aevalMemIdeal_8 {S : Type} [CommRing S] [Algebra F S] {I : Ideal S}
    (u v : Fin r → S) (hu : ∀ i, u i ∈ I) (hvAux : ∀ i, v i ∈ I) {p : MvPolynomial (Fin r) F}
    (hp : p ∈ Ideal.span (Set.range X) ^ 2) :
    aeval u p - aeval v p ∈ I * Ideal.span (Set.range (u - v)) := by
  have hI : ∀ z : Fin r → S, (∀ i, z i ∈ I) → Ideal.span (Set.range z) ≤ I :=
    fun z hz => Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hz i)
  rw [sq] at hp
  refine Submodule.mul_induction_on
    (C := fun p => aeval u p - aeval v p ∈ I * Ideal.span (Set.range (u - v))) hp
    (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · have e : aeval u (a * b) - aeval v (a * b) =
        aeval u b * (aeval u a - aeval v a) + aeval v a * (aeval u b - aeval v b) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_mul (hI u hu (aevalMemIdeal_7 u hb)) (evalIdeal3 u v a))
      (Ideal.mul_mem_mul (hI v hvAux (aevalMemIdeal_7 v ha)) (evalIdeal3 u v b))
  · simpa only [map_add, add_sub_add_comm] using add_mem ha hb
/-- 用反证法证明属于Ideal.span。 -/
private theorem idealSpan_31 {p : MvPolynomial (Fin r) F} (hp : DegreeCoeffCond 2 p 0) :
    p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ^ 2 := by
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  have hdegAux : 2 ≤ μ.degree := by
    by_contra h
    exact (mem_support_iff.mp hμ) (by simpa using hp μ (by omega))
  rw [monomial_eq]
  refine Ideal.mul_mem_left _ _ ?_
  have hmem : μ.prod (fun n e => (X n : MvPolynomial (Fin r) F) ^ e) ∈
      Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ^ μ.degree := by
    rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ =>
      Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _
  exact Ideal.pow_le_pow_right hdegAux hmem
/-- 用归纳法证明大小关系。 -/
private theorem eLeK_2 {S : Type} [CommRing S] {K M E : Ideal S} {m : ℕ}
    (h : E ≤ K ⊔ M * E) (hm : M ^ m ≤ K) : E ≤ K := by
  have key : ∀ k : ℕ, E ≤ K ⊔ M ^ k * E := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]; exact le_sup_right
    | succ k ih =>
      have h1 : M * E ≤ M * (K ⊔ M ^ k * E) := Ideal.mul_mono_right ih
      have h2 : M * (K ⊔ M ^ k * E) ≤ K ⊔ M ^ (k + 1) * E := by
        rw [Ideal.mul_sup, pow_succ', mul_assoc]
        exact sup_le_sup_right Ideal.mul_le_right _
      exact h.trans (sup_le le_sup_left (h1.trans h2))
  have h3 : M ^ m * E ≤ K := le_trans Ideal.mul_le_left hm
  exact (key m).trans (sup_le le_rfl h3)
/-- 按条件分段定义mvPolyAux_574。 -/
private def mvPolyAux_574 (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F)
    (z : Fin r → MvPolynomial (Fin r) F) (i : Fin r) : MvPolynomial (Fin r) F :=
  if i = i₁ then C α⁻¹ * (X i₂ + aeval z (h i₂)) else -aeval z (h i)
/-- 定义mvPolyAux_546的取值规则。 -/
private def mvPolyAux_546 (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F) :
    ℕ → Fin r → MvPolynomial (Fin r) F
  | 0 => 0
  | k + 1 => mvPolyAux_574 i₁ i₂ α h (mvPolyAux_546 i₁ i₂ α h k)
variable {i₁ i₂ : Fin r} {α : F} {h : Fin r → MvPolynomial (Fin r) F}
/-- 由定义得属于Ideal.span。 -/
private theorem mvPolyMemIdeal_5 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {z : Fin r → MvPolynomial (Fin r) F} (hz : ∀ i, z i ∈ Ideal.span (Set.range X)) (i : Fin r) :
    mvPolyAux_574 i₁ i₂ α h z i ∈ Ideal.span (Set.range X) := by
  have hM : ∀ j, aeval z (h j) ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hz k)
      (aevalMemIdeal_7 z (Ideal.pow_le_self two_ne_zero (hh j)))
  unfold mvPolyAux_574
  split_ifs
  · exact Ideal.mul_mem_left _ _ (add_mem (Ideal.subset_span ⟨i₂, rfl⟩) (hM i₂))
  · exact neg_mem (hM i)
/-- 整理多项式得属于Ideal.span。 -/
private theorem mvPolyMemIdeal_12 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {u v : Fin r → MvPolynomial (Fin r) F} (hu : ∀ i, u i ∈ Ideal.span (Set.range X))
    (hvAux : ∀ i, v i ∈ Ideal.span (Set.range X)) (i : Fin r) :
    mvPolyAux_574 i₁ i₂ α h u i - mvPolyAux_574 i₁ i₂ α h v i ∈
      Ideal.span (Set.range X) * Ideal.span (Set.range (u - v)) := by
  unfold mvPolyAux_574
  split_ifs
  · rw [← mul_sub, add_sub_add_left_eq_sub]
    exact Ideal.mul_mem_left _ _ (aevalMemIdeal_8 u v hu hvAux (hh i₂))
  · rw [show -aeval u (h i) - -aeval v (h i) = -(aeval u (h i) - aeval v (h i)) by ring]
    exact neg_mem (aevalMemIdeal_8 u v hu hvAux (hh i))
/-- 用归纳法证明属于Ideal.span。 -/
private theorem mvPolyMemIdeal_13 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (k : ℕ) (i : Fin r) :
    mvPolyAux_546 i₁ i₂ α h k i ∈ Ideal.span (Set.range X) := by
  induction k generalizing i with
  | zero => simp [mvPolyAux_546]
  | succ k ih => exact mvPolyMemIdeal_5 hh ih i
/-- 用归纳法证明属于Ideal.span。 -/
private theorem mvPolyMemIdeal_10 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (k : ℕ) :
    ∀ i, mvPolyAux_546 i₁ i₂ α h k i - mvPolyAux_546 i₁ i₂ α h (k + 1) i ∈
      Ideal.span (Set.range X) ^ (k + 1) := by
  induction k with
  | zero =>
    intro i
    simp only [mvPolyAux_546, Pi.zero_apply, zero_sub, zero_add, pow_one]
    exact neg_mem (mvPolyMemIdeal_5 hh (fun _ => zero_mem _) i)
  | succ k ih =>
    intro i
    change mvPolyAux_574 i₁ i₂ α h (mvPolyAux_546 i₁ i₂ α h k) i -
      mvPolyAux_574 i₁ i₂ α h (mvPolyAux_546 i₁ i₂ α h (k + 1)) i ∈ _
    have hspanA : Ideal.span (Set.range (mvPolyAux_546 i₁ i₂ α h k - mvPolyAux_546 i₁ i₂ α h (k + 1)))
        ≤ Ideal.span (Set.range X) ^ (k + 1) :=
      Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ih j)
    rw [pow_succ']
    exact Ideal.mul_mono_right hspanA
      (mvPolyMemIdeal_12 hh (mvPolyMemIdeal_13 hh k) (mvPolyMemIdeal_13 hh (k + 1)) i)
/-- 整理多项式得乘积恒等式。 -/
private theorem mvPolyEq_195 (hNeA : i₁ ≠ i₂) (hα : α ≠ 0) (k : ℕ) :
    C α * mvPolyAux_546 i₁ i₂ α h (k + 1) i₁ + mvPolyAux_546 i₁ i₂ α h (k + 1) i₂ = X i₂ := by
  change C α * mvPolyAux_574 i₁ i₂ α h _ i₁ + mvPolyAux_574 i₁ i₂ α h _ i₂ = X i₂
  simp only [mvPolyAux_574, hNeA.symm, ↓reduceIte]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hα, C_1, one_mul]
  ring
/-- 由整数约束推出属于Ideal.span。 -/
private theorem mvPolyMemIdeal_14 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (m : ℕ)
    {i : Fin r} (hi : i ≠ i₁) :
    mvPolyAux_546 i₁ i₂ α h (m + 1) i + aeval (mvPolyAux_546 i₁ i₂ α h (m + 1)) (h i) ∈
      Ideal.span (Set.range X) ^ m := by
  have hsub := mvPolyMemIdeal_10 hh (i₁ := i₁) (i₂ := i₂) (α := α) (m + 1) i
  have e : mvPolyAux_546 i₁ i₂ α h (m + 1 + 1) i = -aeval (mvPolyAux_546 i₁ i₂ α h (m + 1)) (h i) := by
    change mvPolyAux_574 i₁ i₂ α h _ i = _
    simp only [mvPolyAux_574, hi, ↓reduceIte]
  rw [e, sub_neg_eq_add] at hsub
  exact Ideal.pow_le_pow_right (by omega) hsub
/-- 分情形证明属于Ideal.span。 -/
private theorem mvPolyMemIdeal_8 (hNeA : i₁ ≠ i₂) {a : Fin r → F} (hα : a i₂ ≠ 0)
    (ha1Core : a i₁ = 0) (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {G : Fin r → MvPolynomial (Fin r) F}
    (hG : ∀ i, G i = X i - C (a i) * X i₁ + aeval (fun j => X j - C (a j) * X i₁) (h i))
    (m : ℕ) (i : Fin r) :
    X i - C (a i) * X i₁ - mvPolyAux_546 i₁ i₂ (a i₂) h (m + 1) i ∈
      Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m := by
  set y : Fin r → MvPolynomial (Fin r) F := fun j => X j - C (a j) * X i₁ with hy
  set x := mvPolyAux_546 i₁ i₂ (a i₂) h (m + 1) with hx
  set K := Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m with hK
  have toExtAux_19 : ∀ j, y j ∈ Ideal.span (Set.range X) := fun j =>
    sub_mem (Ideal.subset_span ⟨j, rfl⟩) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₁, rfl⟩))
  have hIsIntegralEq : ∀ j, y j - mvPolyAux_574 i₁ i₂ (a i₂) h y j ∈ K := by
    intro j
    by_cases hj : j = i₁
    · rw [hj]
      have hC : C (a i₂)⁻¹ * C (a i₂) = (1 : MvPolynomial (Fin r) F) := by
        rw [← C_mul, inv_mul_cancel₀ hα, C_1]
      have e : y i₁ - mvPolyAux_574 i₁ i₂ (a i₂) h y i₁ = -(C (a i₂)⁻¹ * G i₂) := by
        rw [hG i₂]
        simp only [hy, mvPolyAux_574, ↓reduceIte, ha1Core, map_zero, zero_mul, sub_zero]
        linear_combination (-(X i₁ : MvPolynomial (Fin r) F)) * hC
      rw [e]
      exact neg_mem (Ideal.mul_mem_left _ _
        (Ideal.mem_sup_left (Ideal.subset_span ⟨i₂, hNeA.symm, rfl⟩)))
    · have e : y j - mvPolyAux_574 i₁ i₂ (a i₂) h y j = G j := by
        rw [hG j]
        simp only [hy, mvPolyAux_574, hj, ↓reduceIte, sub_neg_eq_add]
      rw [e]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, hj, rfl⟩)
  have hxK : ∀ j, x j - mvPolyAux_574 i₁ i₂ (a i₂) h x j ∈ K := fun j =>
    Ideal.mem_sup_right (Ideal.pow_le_pow_right (by omega) (mvPolyMemIdeal_10 hh (m + 1) j))
  have hE : Ideal.span (Set.range (y - x)) ≤ K ⊔ Ideal.span (Set.range X) *
      Ideal.span (Set.range (y - x)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    have e : (y - x) j = (y j - mvPolyAux_574 i₁ i₂ (a i₂) h y j) -
        (x j - mvPolyAux_574 i₁ i₂ (a i₂) h x j) +
        (mvPolyAux_574 i₁ i₂ (a i₂) h y j - mvPolyAux_574 i₁ i₂ (a i₂) h x j) := by
      simp only [Pi.sub_apply]; ring
    rw [SetLike.mem_coe, e]
    exact add_mem (Ideal.mem_sup_left (sub_mem (hIsIntegralEq j) (hxK j)))
      (Ideal.mem_sup_right (mvPolyMemIdeal_12 hh toExtAux_19 (mvPolyMemIdeal_13 hh (m + 1)) j))
  exact eLeK_2 hE (le_sup_right : Ideal.span (Set.range X) ^ m ≤ K)
    (Ideal.subset_span ⟨i, rfl⟩)
end Ideals
section Main
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)
/-- 用归纳法证明supportHouse_3的上界。 -/
private theorem supportHouseBound_35 {i₁ i₂ : Fin r} {α : F} {h : Fin r → MvPolynomial (Fin r) F}
    {A ρ : ℝ} (hα : house α⁻¹ ≤ Real.exp (-A)) (hA : 0 ≤ A) (hρ : ρ = 2 * Real.exp (ℓ - A))
    (hh : ∀ z : Fin r → MvPolynomial (Fin r) F, (∀ i, supportHouse_3 ℓ (z i) ≤ ρ) →
      ∀ i, supportHouse_3 ℓ (aeval z (h i)) ≤ ρ / 2) (k : ℕ) (i : Fin r) :
    supportHouse_3 ℓ (mvPolyAux_546 i₁ i₂ α h k i) ≤ ρ := by
  have kAux : 0 ≤ ρ := by rw [hρ]; positivity
  induction k generalizing i with
  | zero => simp [mvPolyAux_546, supportHouseEqZero, kAux]
  | succ k ih =>
    have hk := hh _ ih
    change supportHouse_3 ℓ (mvPolyAux_574 i₁ i₂ α h (mvPolyAux_546 i₁ i₂ α h k) i) ≤ ρ
    unfold mvPolyAux_574
    split_ifs
    · have hA1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : Real.exp (-A) * (ρ / 2) ≤ 1 * (ρ / 2) :=
        mul_le_mul_of_nonneg_right hA1 (by linarith)
      calc supportHouse_3 ℓ (C α⁻¹ * (X i₂ + aeval (mvPolyAux_546 i₁ i₂ α h k) (h i₂)))
          ≤ house α⁻¹ * (Real.exp ℓ + ρ / 2) := by
            refine (mulBoundAux_10 ℓ _ _).trans ?_
            rw [supportHouseEqHouse]
            refine mul_le_mul_of_nonneg_left ((addBound_36 ℓ _ _).trans ?_) (house_nonneg _)
            rw [supportHouseEqExp]
            linarith [hk i₂]
        _ ≤ Real.exp (-A) * (Real.exp ℓ + ρ / 2) :=
            mul_le_mul_of_nonneg_right hα (by linarith [Real.exp_pos ℓ])
        _ = Real.exp (ℓ - A) + Real.exp (-A) * (ρ / 2) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ ρ := by linarith
    · rw [unfoldSupportNegEq]
      linarith [hk i]
end Main
/-- 用归纳法证明该结论。 -/
theorem algebraMapCoeffMap : NumberFieldMvPolyCond_38 := by
  intro F _ _ r m s i₁ i₂ ℓ β A N hNeA hℓ hβ hA
  have hm : 1 ≤ m := by
    have := (N.hTotalDegreeLtM i₁).2
    omega
  have matrixAux_954 : ∀ i, DegreeCoeffCond 2 (map (algebraMap (𝓞 F) F) (N.h i)) 0 := by
    intro i μ hμ
    have := (N.hTotalDegreeLtM i).1 μ hμ
    rw [coeff_map, this]
    simp
  have hh2Core : ∀ i, map (algebraMap (𝓞 F) F) (N.h i) ∈ Ideal.span (Set.range X) ^ 2 :=
    fun i => idealSpan_31 (matrixAux_954 i)
  have hOverBd : ∀ φ : F →+* ℂ, Real.exp A ≤ ‖φ ((N.a i₂ : 𝓞 F) : F)‖ :=
    fun φ => (N.hExpBound_3 (InfinitePlace.mk φ)).1
  have hα0 : ((N.a i₂ : 𝓞 F) : F) ≠ 0 := by
    intro h0
    have := hOverBd (Classical.arbitrary _)
    rw [h0, map_zero, norm_zero] at this
    exact (Real.exp_pos A).not_ge this
  have hHouseEqBy_6 : house ((N.a i₂ : 𝓞 F) : F)⁻¹ ≤ Real.exp (-A) := by
    unfold house
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun φ => ?_
    rw [canonicalEmbedding.apply_at, map_inv₀, norm_inv, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos A) (hOverBd φ)
  have ha1Core : ((N.a i₁ : 𝓞 F) : F) = 0 := by simp [N.first.1]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hMulEq_118 : (0 : ℝ) ≤ m * r := by positivity
  have hexpAux : (r : ℝ) * m + β + (ℓ - A) ≤ -9 := by nlinarith
  have hA0Core : 0 ≤ A := by nlinarith
  have hExpEqBy_11 : Real.exp (-9) ≤ 1 / 10 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 9])
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  have kAux : 0 ≤ ρ := by rw [hρ]; positivity
  have algMap148 : ρ ≤ 1 := by
    have : Real.exp (ℓ - A) ≤ Real.exp (-9) := Real.exp_le_exp.2 (by linarith)
    linarith
  have hMLeR_2 : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have finsuppSingle_53 : (m : ℝ) ^ r * Real.exp β * ρ ≤ 1 / 2 := by
    calc (m : ℝ) ^ r * Real.exp β * ρ ≤ Real.exp (r * m) * Real.exp β * ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMLeR_2 (Real.exp_pos β).le) kAux
      _ = 2 * Real.exp (r * m + β + (ℓ - A)) := by rw [hρ, Real.exp_add, Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-9) := by gcongr
      _ ≤ 1 / 2 := by linarith
  have botAux_2 : ∀ z : Fin r → MvPolynomial (Fin r) F, (∀ i, supportHouse_3 ℓ (z i) ≤ ρ) →
      ∀ i, supportHouse_3 ℓ (aeval z (map (algebraMap (𝓞 F) F) (N.h i))) ≤ ρ / 2 := by
    intro z hz i
    have hB : ∀ μ, house ((map (algebraMap (𝓞 F) F) (N.h i)).coeff μ) ≤ Real.exp β :=
      fun μ => by rw [coeff_map]; exact N.h_le i μ
    have hdegAux : ∀ μ ∈ (map (algebraMap (𝓞 F) F) (N.h i)).support, 2 ≤ μ.degree :=
      fun μ hμ => by
        by_contra hlt
        exact mem_support_iff.mp hμ (by simpa using matrixAux_954 i μ (by omega))
    have hcard : ((map (algebraMap (𝓞 F) F) (N.h i)).support.card : ℝ) ≤ (m : ℝ) ^ r :=
      (Nat.cast_le.2 (Finset.card_le_card (support_map_subset _ _))).trans
        (supportLeTotalDegree (N.hTotalDegreeLtM i).2)
    calc supportHouse_3 ℓ (aeval z (map (algebraMap (𝓞 F) F) (N.h i)))
        ≤ (map (algebraMap (𝓞 F) F) (N.h i)).support.card * (Real.exp β * ρ ^ 2) :=
          aevalLeSupport_2 ℓ hB kAux algMap148 hz hdegAux
      _ ≤ (m : ℝ) ^ r * (Real.exp β * ρ ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((m : ℝ) ^ r * Real.exp β * ρ) * ρ := by ring
      _ ≤ 1 / 2 * ρ := mul_le_mul_of_nonneg_right finsuppSingle_53 kAux
      _ = ρ / 2 := by ring
  have hMvPoly_10 : ∀ q : MvPolynomial (Fin r) (𝓞 F),
      map (algebraMap (𝓞 F) F)
        (aeval (fun j => (X j - C (N.a j) * X i₁ : MvPolynomial (Fin r) (𝓞 F))) q) =
        aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, hp, aeval_X, map_X, map_sub, map_C]
  have hG : ∀ i, N.suppIdeal i = X i - C ((N.a i : 𝓞 F) : F) * X i₁ +
      aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) (N.h i)) := by
    intro i
    rw [MvPHouse.suppIdeal, mvPolyAux_120, hMvPoly_10, map_add, map_X, map_add, aeval_X]
  refine ⟨mvPolyAux_546 i₁ i₂ ((N.a i₂ : 𝓞 F) : F) (fun i => map (algebraMap (𝓞 F) F) (N.h i))
    (m + 1), fun i => ⟨?_, ?_, ?_⟩, ?_, fun i hi => ?_⟩
  · rw [← hρ]
    exact supportHouseBound_35 ℓ hHouseEqBy_6 hA0Core hρ botAux_2 (m + 1) i
  · exact constantCoeffEqZero_6 (mvPolyMemIdeal_13 hh2Core (m + 1) i)
  · exact mvPolyMemIdeal_8 (a := fun i => ((N.a i : 𝓞 F) : F)) hNeA hα0 ha1Core hh2Core hG m i
  · exact mvPolyEq_195 hNeA hα0 m
  · exact mvPolyMemIdeal_14 hh2Core m hi
/-- 验证该结论。 -/
theorem arithAllDegreesForm_36 : NumberFieldMvPolyCond_38 := algebraMapCoeffMap
end Arithmetic.AllDegreesForm
end
end

/- P.M14987 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}
/-- 化简后证明系数恒等式。 -/
private lemma coeffEq_70 (p q : MvPolynomial (Fin r) R) (μ : Fin r →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  simp
/-- 化简后证明系数为零。 -/
private lemma mvPolyEqZero_18 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
  simp
/-- 用反证法证明DegreeCoeffCond。 -/
private lemma aevalAux_18 {m : ℕ} (f : Fin r → MvPolynomial (Fin r) R)
    (hf : ∀ j, (f j).IsHomogeneous 1) {p : MvPolynomial (Fin r) R} (hp : DegreeCoeffCond m p 0) :
    DegreeCoeffCond m (aeval f p) 0 := by
  intro ν hν
  simp only [mvPolyEqZero_18]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hdegAux : m ≤ μ.degree := by
    by_contra h
    have := hp μ (not_le.mp h)
    simp only [mvPolyEqZero_18] at this
    exact (mem_support_iff.mp hμ) this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  have hhom : (∏ j, f j ^ μ j).IsHomogeneous μ.degree := by
    have := IsHomogeneous.prod Finset.univ (fun j => f j ^ μ j) (fun j => 1 * μ j)
      (fun j _ => (hf j).pow (μ j))
    simpa [Finsupp.degree_eq_sum] using this
  rw [algebraMap_eq, coeff_C_mul, hhom.coeff_eq_zero (by omega), mul_zero]
/-- 化简后证明i₁。 -/
private lemma mvPolyHomog_17 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j - C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).sub (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))
/-- 化简后证明i₁。 -/
private lemma mvPolyHomog_26 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j + C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).add (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))
/-- 逐点验证求值恒等式。 -/
private lemma aevalEqP (i₁ : Fin r) (a : Fin r → R) (ha : a i₁ = 0)
    (p : MvPolynomial (Fin r) R) :
    aeval (fun j => X j - C (a j) * X i₁) (aeval (fun j => X j + C (a j) * X i₁) p) = p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  conv_rhs => rw [← aeval_X_left_apply p]
  refine congrArg (fun f => aeval f p) (funext fun j => ?_)
  simp [ha]
/-- 以求和定义mvPolyAux_648。 -/
private def mvPolyAux_648 (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) : MvPolynomial (Fin r) R :=
  ∑ μ ∈ g.support.filter (fun μ => μ.degree < m), monomial μ (f (g.coeff μ))
/-- 改写后证明系数恒等式。 -/
private lemma mvPolyEqSupport_12 (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) (ν : Fin r →₀ ℕ) :
    (mvPolyAux_648 g m f).coeff ν = if ν ∈ g.support.filter (fun μ => μ.degree < m) then f (g.coeff ν)
      else 0 := by
  rw [mvPolyAux_648, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
/-- 由lt_of_le_of_lt推出mvPolyAux_648的上界。 -/
private lemma mvPolyLtM (g : MvPolynomial (Fin r) R) {m : ℕ} (hm : 0 < m)
    (f : R → R) : (mvPolyAux_648 g m f).totalDegree < m := by
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff hm).mpr fun μ hμ => ?_
  exact lt_of_le_of_lt (totalDegree_monomial_le _ _) (Finset.mem_filter.mp hμ).2
end ExpSr
section primeAlgebraicNumbers
variable {F : Type} [Field F] [NumberField F]
open mixedEmbedding
/-- 由finrankExp推出维数为正。 -/
private lemma valuePos_38 : 0 < finrankExp F := by
  unfold finrankExp
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x, house, ← canonicalEmbedding.apply_at]
  exact norm_le_pi_norm (canonicalEmbedding F x) w.embedding
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeR (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)
/-- 改写后证明所需的t存在。 -/
private lemma genEqEval (γ : 𝓞 F) (hγ : γ ≠ 0) (c : 𝓞 F) (x : mixedSpace F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F,
      normAtPlace w (x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F)) ≤ finrankExp F * w (γ : F) := by
  have hγ' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hγ'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hγ'
  have hnorm :
      ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, hvAux, aevalAux_80⟩ :=
    hnormUnits F I (fun w => w (γ : F)) hI0 hN hnorm (x - mixedEmbedding F (c : F))
  obtain ⟨t, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hvAux
  refine ⟨t, fun w => ?_⟩
  have he : x - mixedEmbedding F (c : F) - mixedEmbedding F (t • (γ : F)) =
      x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F) := by
    rw [sub_sub, ← map_add]
    congr 2
    simp [Algebra.smul_def, mul_comm]
  have h := aevalAux_80 w
  rwa [he] at h
/-- 由houseBound推出维数的上界。 -/
private lemma logBound_52 {γ : 𝓞 F} {β : ℝ} (hβ : finrankExp F * house (γ : F) ≤ Real.exp β)
    (w : InfinitePlace F) : finrankExp F * w (γ : F) ≤ Real.exp β :=
  (mul_le_mul_of_nonneg_left (houseBound w _) valuePos_38.le).trans hβ
/-- 改写后证明所需的t存在。 -/
private lemma qEqNatDegree (γ : 𝓞 F) (hγ : γ ≠ 0) {β : ℝ}
    (hβ : finrankExp F * house (γ : F) ≤ Real.exp β) (c : 𝓞 F) :
    ∃ t : 𝓞 F, house ((c + γ * t : 𝓞 F) : F) ≤ Real.exp β := by
  obtain ⟨t, ht⟩ := genEqEval γ hγ c 0
  refine ⟨t, houseLeR _ fun w => ?_⟩
  have h := ht w
  rw [zero_sub, normAtPlace_neg, normAtPlace_apply] at h
  exact h.trans (logBound_52 hβ w)
/-- 由线性关系推出所需的t存在。 -/
private lemma uNeIdeal (γ : 𝓞 F) (hγ : γ ≠ 0) {β A : ℝ}
    (hβ : finrankExp F * house (γ : F) ≤ Real.exp β) (hSubringMembership_2 : β ≤ A) (c : 𝓞 F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F, Real.exp A ≤ w ((c + γ * t : 𝓞 F) : F) ∧
      w ((c + γ * t : 𝓞 F) : F) ≤ 3 * Real.exp A := by
  set y := mixedSpaceOfRealSpace (fun _ : InfinitePlace F => 2 * Real.exp A) with hy
  obtain ⟨t, ht⟩ := genEqEval γ hγ c y
  refine ⟨t, fun w => ?_⟩
  set z := ((c + γ * t : 𝓞 F) : F) with hz
  have hyw : normAtPlace w y = 2 * Real.exp A :=
    normAtPlace_mixedSpaceOfRealSpace (by positivity)
  have hzw : normAtPlace w (mixedEmbedding F z) = w z := normAtPlace_apply w z
  have aevalAux_80 : normAtPlace w (y - mixedEmbedding F z) ≤ Real.exp A :=
    (ht w).trans ((logBound_52 hβ w).trans (Real.exp_le_exp.mpr hSubringMembership_2))
  have h1 := normAtPlace_add_le w (y - mixedEmbedding F z) (mixedEmbedding F z)
  have h2 := normAtPlace_add_le w y (-(y - mixedEmbedding F z))
  rw [sub_add_cancel, hyw, hzw] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hyw, normAtPlace_neg, hzw] at h2
  constructor <;> linarith
end primeAlgebraicNumbers
/-- 用反证法证明该结论。 -/
theorem arithAllDegreesForm_52 : NumberFieldMvPolyCond_44 := by
  intro F _ _ r m s i₁ i₂ γ β A hm hNeA hγ matrixAux_954 hlinAux hβ hSubringMembership_2
  choose a₀ P₀ hP₀ using hlinAux
  choose τ hτ using qEqNatDegree γ hγ hβ
  obtain ⟨t₂, ht₂⟩ := uNeIdeal γ hγ hβ hSubringMembership_2 (a₀ i₂)
  let t : Fin r → 𝓞 F := fun i => if i = i₂ then t₂ else τ (a₀ i)
  let a : Fin r → 𝓞 F := fun i => if i = i₁ then 0 else a₀ i + γ * t i
  have ha₁ : a i₁ = 0 := by simp [a]
  have hai : ∀ i, i ≠ i₁ → a i = a₀ i + γ * t i := fun i hi => by simp [a, hi]
  let L : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j - C (a j) * X i₁
  let L' : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j + C (a j) * X i₁
  let q : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    mvPolyAux_25 s (P₀ i) - (X i - C (a₀ i) * X i₁)
  let g : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => aeval L' (q i)
  let h : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    if i = i₁ then 0 else mvPolyAux_648 (g i) m (fun c => c + γ * τ c)
  let U : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => mvPolyAux_648 (g i) m (fun c => -τ c)
  have hq2Aux : ∀ i, DegreeCoeffCond 2 (q i) 0 := fun i μ hμ => by
    simp only [q, coeff_sub, hP₀ i μ hμ, sub_self, mvPolyEqZero_18]
  have hg2 : ∀ i, DegreeCoeffCond 2 (g i) 0 := fun i => aevalAux_18 L' (mvPolyHomog_26 i₁ a) (hq2Aux i)
  have hAddLeL : ∀ i, aeval L (g i) = q i := fun i => aevalEqP i₁ a ha₁ (q i)
  have hD : ∀ i, i ≠ i₁ → DegreeCoeffCond m (g i - h i - C γ * U i) 0 := by
    intro i hi ν hν
    simp only [h, hi, ite_false, U, coeff_sub, coeff_C_mul, mvPolyEqSupport_12,
      mvPolyEqZero_18]
    by_cases hν' : ν ∈ (g i).support.filter fun μ => μ.degree < m
    · simp only [hν', ite_true]; ring
    · simp only [hν', ite_false]
      have hc : (g i).coeff ν = 0 := by
        by_contra hc
        exact hν' (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, hν⟩)
      simp [hc]
  have hOneBound_24 : a i₁ = 0 ∧ h i₁ = 0 := ⟨ha₁, by simp [h]⟩
  refine ⟨{ a := a
            h := h
            first := hOneBound_24
            leSupMemUnivLe := ?_
            hExpBound_3 := ?_
            hTotalDegreeLtM := ?_
            h_le := ?_
            rel := ?_ }⟩
  · intro i hi2Core
    by_cases hi1 : i = i₁
    · subst hi1
      rw [ha₁]
      simp [house, (Real.exp_pos β).le]
    · rw [hai i hi1]
      simp only [t, hi2Core, ite_false]
      exact hτ (a₀ i)
  · intro w
    rw [hai i₂ hNeA.symm]
    simpa [t] using ht₂ w
  · intro i
    by_cases hi : i = i₁
    · simp only [h, hi, ite_true]
      refine ⟨fun ν _ => rfl, ?_⟩
      simp only [totalDegree_zero]
      omega
    · simp only [h, hi, ite_false]
      refine ⟨fun ν hν => ?_, mvPolyLtM _ (by omega) _⟩
      rw [mvPolyEqSupport_12]
      split_ifs with hmem
      · exact ((mem_support_iff.mp (Finset.mem_filter.mp hmem).1) (by simpa using hg2 i ν hν)).elim
      · rfl
  · intro i μ
    by_cases hi : i = i₁
    · simp [h, hi, house, (Real.exp_pos β).le]
    · simp only [h, hi, ite_false, mvPolyEqSupport_12]
      split_ifs
      · exact hτ _
      · simp [house, (Real.exp_pos β).le]
  · intro i hi
    obtain ⟨P', hP'⟩ := matrixAux_954 (-(C (t i) * X i₁) - aeval L (U i))
    refine ⟨P₀ i + P', ?_⟩
    have hDL := aevalAux_18 L (mvPolyHomog_17 i₁ a) (hD i hi)
    have hkeyAux : mvPolyAux_120 i₁ a h i = mvPolyAux_25 s (P₀ i) + C γ * (-(C (t i) * X i₁) - aeval L (U i)) -
        aeval L (g i - h i - C γ * U i) := by
      have e1 : mvPolyAux_120 i₁ a h i = L i + aeval L (h i) := by
        simp [mvPolyAux_120, L]
      rw [e1, map_sub, map_sub, hAddLeL, map_mul, aeval_C, algebraMap_eq]
      simp only [L, q, hai i hi, map_add, map_mul]
      ring
    have e2 : mvPolyAux_25 s (P₀ i + P') = mvPolyAux_25 s (P₀ i) + mvPolyAux_25 s P' := by
      simp [mvPolyAux_25, map_add]
    intro ν hν
    have h0 := hDL ν hν
    simp only [mvPolyEqZero_18] at h0
    rw [e2, hkeyAux, coeff_sub, coeffEq_70, coeffEq_70, hP' ν hν, h0, sub_zero]
/-- 验证该结论。 -/
theorem arithAllDegreesForm_33 : NumberFieldMvPolyCond_44 := arithAllDegreesForm_52
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial
variable {R : Type} [CommRing R] {r : ℕ}
/-- 逐点定义idealMvPoly_11。 -/
private def idealMvPoly_11 (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  { carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}, add_mem' := by
      intro p q hp hq μ hμ
      simp [hp μ hμ, hq μ hμ]
    zero_mem' := by intro μ _; simp
    smul_mem' := by
      intro c p hp μ hμ
      rw [smul_eq_mul, coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
      rw [hp x.2 (by omega), mul_zero] }
/-- 由定义得属于idealMvPoly_11。 -/
private lemma coeffEqZero_59 {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ idealMvPoly_11 R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl
/-- 化简后证明DegreeCoeffCond的等价刻画。 -/
private lemma subIff_26 {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    DegreeCoeffCond m p q ↔ p - q ∈ idealMvPoly_11 R r m := by
  simp only [DegreeCoeffCond, coeffEqZero_59, coeff_sub, sub_eq_zero]
/-- 由hp推出idealMvPoly_11的上界。 -/
private lemma ltOfLtOfLeLe_2 {k l : ℕ} (existsDenCast : k ≤ l) : idealMvPoly_11 R r l ≤ idealMvPoly_11 R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ existsDenCast)
/-- 由hμ推出属于idealMvPoly_11。 -/
private lemma pMembership_12 (p : MvPolynomial (Fin r) R) : p ∈ idealMvPoly_11 R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)
/-- 由整数约束推出属于idealMvPoly_11。 -/
private lemma mulMemAdd_18 {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ idealMvPoly_11 R r k) (hq : q ∈ idealMvPoly_11 R r l) : p * q ∈ idealMvPoly_11 R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]
/-- 由整数约束推出属于idealMvPoly_11。 -/
private lemma mvPolyMembership_42 (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ idealMvPoly_11 R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i
/-- 化简后证明constantCoeff为零。 -/
private lemma constantCoeffEqZero_4 {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPoly_11 R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)
/-- 用归纳法证明属于idealMvPoly_11。 -/
private lemma powMemMul_13 {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPoly_11 R r k)
    (n : ℕ) : p ^ n ∈ idealMvPoly_11 R r (n * k) := by
  induction n with
  | zero => simpa using pMembership_12 (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mulMemAdd_18 ih hp
/-- 用归纳法证明属于idealMvPoly_11。 -/
private lemma prodMemSum_14 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ idealMvPoly_11 R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pMembership_12 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := powMemMul_13 (hA j) (d j)
    rw [mul_one] at h
    exact mulMemAdd_18 h ih
/-- 用反证法证明属于idealMvPoly_11。 -/
private lemma bindMembership_4 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ idealMvPoly_11 R r k) : bind₁ A p ∈ idealMvPoly_11 R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (ltOfLtOfLeLe_2 ?_ (prodMemSum_14 hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))
/-- 用归纳法证明属于idealMvPoly_11。 -/
private lemma powMemAdd_4 {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ idealMvPoly_11 R r 1) (hx : x ∈ idealMvPoly_11 R r 1) (hax : a - x ∈ idealMvPoly_11 R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ idealMvPoly_11 R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 hax (powMemMul_13 ha n)))
      (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 hx ih)) <;> omega
/-- 用归纳法证明属于idealMvPoly_11。 -/
private lemma prodMemSum_12 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modAux : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ idealMvPoly_11 R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := powMemAdd_4 (hA j) (mvPolyMembership_42 j) (modAux j) (d j)
    have h2 := powMemMul_13 (mvPolyMembership_42 (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 h1 (prodMemSum_14 hA s d)))
      (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 h2 ih)) <;> omega
/-- 用反证法证明属于idealMvPoly_11。 -/
private lemma bindMemAdd {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modAux : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPoly_11 R r k) :
    bind₁ A p - p ∈ idealMvPoly_11 R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (ltOfLtOfLeLe_2 ?_ (prodMemSum_12 hA modAux _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))
/-- 用归纳法证明属于给定集合。 -/
private lemma bindMemI {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))
/-- 由bind₁构造polyMvP2。 -/
private def polyMvP2 (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap
/-- 由定义得polyMvP2恒等式。 -/
private lemma bindEq_4 (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    polyMvP2 A p = p - bind₁ A p := rfl
/-- 用归纳法证明属于idealMvPoly_11。 -/
private lemma powMemAdd_3 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modAux : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPoly_11 R r k) (n : ℕ) :
    (polyMvP2 A ^ n) p ∈ idealMvPoly_11 R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, bindEq_4, ← neg_sub, ← add_assoc]
    exact neg_mem (bindMemAdd hA modAux ih)
/-- 以求和定义mvPolyAux_174。 -/
private def mvPolyAux_174 (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, polyMvP2 A ^ n) (X i)
/-- 由整数约束推出属于idealMvPoly_11。 -/
private lemma mvPolyMembership_30 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modAux : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) (m : ℕ)
    (i : Fin r) : mvPolyAux_174 A m i ∈ idealMvPoly_11 R r 1 := by
  rw [mvPolyAux_174, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    ltOfLtOfLeLe_2 (by omega) (powMemAdd_3 hA modAux (mvPolyMembership_42 i) n)
/-- 改写后证明属于idealMvPoly_11。 -/
private lemma bindMembership_2 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modAux : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (mvPolyAux_174 A m i) - X i ∈ idealMvPoly_11 R r m := by
  have key := mul_neg_geom_sum (polyMvP2 A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - polyMvP2 A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [mvPolyAux_174, h, sub_sub_cancel_left]
  simpa using neg_mem (powMemAdd_3 hA modAux (pMembership_12 (X i)) m)
/-- 由bindMemI推出属于idealMvPoly_11。 -/
private lemma bindMembership_3 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modAux : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (mvPolyAux_174 A m) y) - y ∈ idealMvPoly_11 R r m := by
  have h := bindMemI (A := fun i => bind₁ A (mvPolyAux_174 A m i)) (B := X)
    (bindMembership_2 hA modAux m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h
/-- 用归纳法证明属于idealMvPoly_11。 -/
private lemma xMembership_30 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modAux : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ idealMvPoly_11 R r m) : x ∈ idealMvPoly_11 R r m := by
  suffices ∀ k ≤ m, x ∈ idealMvPoly_11 R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => pMembership_12 x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (ltOfLtOfLeLe_2 hk hx)
      (bindMemAdd hA modAux (ih (by omega)))
/-- 改写后证明属于idealMvPoly_11。 -/
private lemma bindMembership_5 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modAux : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (mvPolyAux_174 A m) (bind₁ A y) - y ∈ idealMvPoly_11 R r m := by
  refine xMembership_30 hA modAux ?_
  rw [map_sub]
  exact bindMembership_3 hA modAux m (bind₁ A y)
/-- 由i₁构造mvPDvdEval。 -/
private def mvPDvdEval (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁
/-- 逐点验证bind₁恒等式。 -/
private lemma bindEq_5 {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (mvPDvdEval i₁ a) (bind₁ (mvPDvdEval i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (mvPDvdEval i₁ a) (mvPDvdEval i₁ (-a) i)) = X := by
    funext i
    simp only [mvPDvdEval, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]
/-- 由Ideal.sub_mem推出属于idealMvPoly_11。 -/
private lemma idealSubMemMem (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    mvPDvdEval i₁ a j ∈ idealMvPoly_11 R r 1 :=
  Ideal.sub_mem _ (mvPolyMembership_42 j) (Ideal.mul_mem_left _ _ (mvPolyMembership_42 i₁))
/-- 改写后证明求值恒等式。 -/
private lemma aevalEqBind (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (mvPolyAux_120 i₁ a h) η = bind₁ (mvPDvdEval i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl
/-- 由整数约束推出MvPolyMvPolyCond_2。 -/
theorem mvPolySubIff : MvPolyMvPolyCond_2 := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ idealMvPoly_11 R r 2 := fun i => by simpa using subIff_26.1 (hh i)
  have hDerivEq : ∀ i, F i - X i ∈ idealMvPoly_11 R r 2 := fun i => by simpa [hF] using h2 i
  have hF1Core : ∀ i, F i ∈ idealMvPoly_11 R r 1 := fun i =>
    Ideal.add_mem _ (mvPolyMembership_42 i) (ltOfLtOfLeLe_2 (by omega) (h2 i))
  have hΨ := mvPolyMembership_30 hF1Core hDerivEq m
  refine ⟨fun i => bind₁ (mvPolyAux_174 F m) (mvPDvdEval i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact constantCoeffEqZero_4 (bindMembership_4 hΨ (idealSubMemMem i₁ (-a) i))
  · exact constantCoeffEqZero_4 (bindMembership_4 (idealSubMemMem i₁ a) (hF1Core i))
  · have e := bindEq_5 (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [subIff_26, aevalEqBind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact bindMembership_5 hF1Core hDerivEq m η
  · have key := bindMembership_4 (idealSubMemMem i₁ a)
      (bindMembership_3 hF1Core hDerivEq m (bind₁ (mvPDvdEval i₁ (-a)) η))
    rw [map_sub, bindEq_5 ha] at key
    rw [subIff_26, aevalEqBind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key
end Arithmetic.AllDegreesForm
end
end

/- P.M54816 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}
/-- 要求系数为零。 -/
private def DegreeCoeffCond_3 (n : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < n → p.coeff μ = 0
/-- 由absurd推出DegreeCoeffCond_3。 -/
private lemma absurdNotLtZero_3 (p : MvPolynomial (Fin r) R) : DegreeCoeffCond_3 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)
/-- 由hμ推出DegreeCoeffCond_3。 -/
private lemma DegreeCoeffCond_3.mono {a b : ℕ} {p : MvPolynomial (Fin r) R} (h : DegreeCoeffCond_3 a p)
    (hb : b ≤ a) : DegreeCoeffCond_3 b p :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hb)
/-- 分情形证明DegreeCoeffCond_3。 -/
private lemma DegreeCoeffCond_3.mul {a b : ℕ} {p q : MvPolynomial (Fin r) R} (hp : DegreeCoeffCond_3 a p)
    (hq : DegreeCoeffCond_3 b q) : DegreeCoeffCond_3 (a + b) (p * q) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdegAux : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]
/-- 由整数约束推出DegreeCoeffCond_3。 -/
private lemma finsuppDegreeEqZeroIff_2 {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    DegreeCoeffCond_3 1 p := by
  intro μ hμ
  have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst hμ0
  exact h
/-- 用归纳法证明DegreeCoeffCond_3。 -/
private lemma DegreeCoeffCond_3.pow {a : ℕ} {p : MvPolynomial (Fin r) R} (hp : DegreeCoeffCond_3 a p) (k : ℕ) :
    DegreeCoeffCond_3 (a * k) (p ^ k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact absurdNotLtZero_3 _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp
/-- 用归纳法证明DegreeCoeffCond_3。 -/
private lemma sumMemProd_6 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (a : ι → ℕ) (h : ∀ i ∈ s, DegreeCoeffCond_3 (a i) (f i)) :
    DegreeCoeffCond_3 (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using absurdNotLtZero_3 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 改写后证明DegreeCoeffCond_3。 -/
private lemma sumMembership_41 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R) {n : ℕ}
    (h : ∀ i ∈ s, DegreeCoeffCond_3 n (f i)) : DegreeCoeffCond_3 n (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi μ hμ
/-- 用反证法证明DegreeCoeffCond_3。 -/
private lemma aevalAux_27 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {n : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : DegreeCoeffCond_3 n p) : DegreeCoeffCond_3 n (aeval Φ p) := by
  rw [aeval_def, eval₂_eq']
  refine sumMembership_41 _ _ fun d hd => ?_
  have hn : n ≤ d.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hd) (hp d (by omega))
  have hprodA : DegreeCoeffCond_3 d.degree (∏ i, Φ i ^ d i) := by
    have := sumMemProd_6 Finset.univ (fun i => Φ i ^ d i) (fun i => 1 * d i)
      fun i _ => (finsuppDegreeEqZeroIff_2 (hΦ i)).pow (d i)
    simpa [Finsupp.degree_eq_sum] using this
  simpa using (absurdNotLtZero_3 (algebraMap R (MvPolynomial (Fin r) R) (p.coeff d))).mul
    (hprodA.mono hn)
/-- 改写后证明DegreeCoeffCond。 -/
private lemma aevalAux_6 {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {m : ℕ} {η η' : MvPolynomial (Fin r) R}
    (h : DegreeCoeffCond m η η') : DegreeCoeffCond m (aeval Φ η) (aeval Φ η') := by
  have hd : DegreeCoeffCond_3 m (η - η') := fun μ hμ => by rw [coeff_sub, h μ hμ, sub_self]
  intro μ hμ
  have := aevalAux_27 hΦ hd μ hμ
  rwa [map_sub, coeff_sub, sub_eq_zero] at this
end ExpSr
section PairComm
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
omit [NumberField F] in
/-- 用归纳法证明constantCoeff恒等式。 -/
private lemma constantCoeffEqAeval (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    constantCoeff (mvPolyAux_25 s P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyAux_25]
  | add p q hp hq => simp only [mvPolyAux_25, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [mvPolyAux_25, map_mul] at hp ⊢; rw [hp]; simp
/-- 由整数约束推出属于evalEqZero_4。 -/
private lemma constantCoeffRingHomMem {s : Fin r → 𝓞 F} {m : ℕ} (hm : 1 ≤ m)
    {P P' : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s)
    (h : DegreeCoeffCond m (mvPolyAux_25 s P') (mvPolyAux_25 s P)) : P' ∈ evalEqZero_4 s := by
  have h0 := h 0 (by simp; omega)
  change constantCoeff (mvPolyAux_25 s P') = constantCoeff (mvPolyAux_25 s P) at h0
  rw [constantCoeffEqAeval, constantCoeffEqAeval] at h0
  simp only [evalEqZero_4, RingHom.mem_ker] at hP ⊢
  rw [h0]
  exact hP
/-- 改写后证明μ.degree的上界。 -/
private lemma degreeLtM {m : ℕ} {μ : Fin r →₀ ℕ} (h : μ ∈ addSubmonoidIffCoeff r m) :
    μ.degree < m := by
  simp only [addSubmonoidIffCoeff, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_finsuppAntidiag] at h
  obtain ⟨k, ⟨_, hk⟩, hsum, _⟩ := h
  rw [Finsupp.degree_eq_sum, hsum]
  exact hk
/-- 改写后证明μ.degree的上界。 -/
private lemma degreeBoundAux (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)
variable (F) in
/-- 改写后证明logRootDiscriminant非负。 -/
private lemma valueNonneg_11 : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h
variable (F) in
/-- 由多项式不等式推出维数的上界。 -/
private lemma unfoldFinrankLe : 2 ≤ finrankExp F := by
  unfold finrankExp
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (valueNonneg_11 F)
  have hd2Core : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith
variable (F) in
/-- 由线性关系推出对数的上界。 -/
private lemma logBound_131 : Real.log (finrankExp F) ≤ logAux_4 F := by
  unfold logAux_4
  have hc := unfoldFinrankLe F
  have := Real.log_le_log (by linarith) (by linarith : finrankExp F ≤ 3 * finrankExp F)
  linarith [valueNonneg_11 F]
variable (F) in
/-- 由线性关系推出logAux_4非负。 -/
private lemma valueNonneg_71 : 0 ≤ logAux_4 F := by
  have := Real.log_nonneg (by linarith [unfoldFinrankLe F] : (1 : ℝ) ≤ finrankExp F)
  linarith [logBound_131 F]
variable (F) in
/-- 改写后证明对数非负。 -/
private lemma logNonneg_12 : 0 ≤ Real.log (expLog F) := by
  unfold expLog
  rw [Real.log_exp]
  positivity
variable (F) in
/-- 由线性关系推出indicator2的上界。 -/
private lemma indicatorEqBound : (2 : ℝ) ≤ indicator2 F := by
  unfold indicator2
  push_cast
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Nat.clog 2 (finrank ℚ F) : ℝ))]
/-- 由线性关系推出幂的上界。 -/
private lemma powLeExp_24 (m : ℕ) : (8 : ℝ) ^ m ≤ Real.exp (3 * m) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (8 : ℝ) ^ m = 2 ^ (3 * m) := by rw [pow_mul]; norm_num
    _ ≤ Real.exp 1 ^ (3 * m) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp (3 * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
/-- 由多项式不等式推出指数的上界。 -/
private lemma expBd15 {a b H : ℝ} (ha : a ≤ H - 1) (hb : b ≤ H - 1) :
    Real.exp a + Real.exp b ≤ Real.exp H := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hH : Real.exp H = Real.exp (H - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h1 := Real.exp_le_exp.2 ha
  have h3 := Real.exp_le_exp.2 hb
  have h4 := Real.exp_pos (H - 1)
  nlinarith
end PairComm
/-- 分情形证明该结论。 -/
theorem hcondHlift : ArithAllDegreesFormCond_39 := by
  intro hcondCore hlift hnormal hinv hshift horder F _ _ r m s i₁ i₂ ℓ Λ δ hs h12 hδ hTotalDegreeLeS hMvPoly_4 hcondHlift_2
  obtain ⟨hValueNonneg_25, hMulBound_27, hSize_7⟩ := hs.size
  have hValueNonnegEq_8 := valueNonneg_71 F
  have hbl := logNonneg_12 F
  have torsionPoints := indicatorEqBound F
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i₁.elim0
    exact_mod_cast this
  have hDegree : (r : ℝ) ≤ Λ := by linarith
  have hLogEq_181 : logAux_4 F ≤ Λ := by linarith
  have hByEq_30 : ℓ ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hr1 hValueNonneg_25
    linarith
  have hValueNonneg_23 : 0 ≤ Λ := by linarith
  have hL0Aux : 0 ≤ Λ + indicator2 F := by linarith
  have hH0 : 0 ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F) := mul_nonneg (by positivity) hL0Aux
  have hE0 : (0 : ℝ) ≤ m ^ 5 * logAux_4 F + 40 * m ^ 4 * (r + indicator2 F) * (r + 1) ^ m :=
    (add_nonneg) (mul_nonneg (by positivity) hValueNonnegEq_8) (by positivity)
  have honeA : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
  by_cases hm : m < 2
  · have hPowEqSubring : addSubmonoidIffCoeff r m = ∅ := by
      unfold addSubmonoidIffCoeff
      rw [Finset.Ico_eq_empty_of_le (by omega : m ≤ 1), Finset.biUnion_empty]
    refine ⟨⟨X, ⟨X, fun i => ⟨constantCoeff_X _ i, constantCoeff_X _ i⟩, fun η => ?_⟩,
      fun _ => 0, ?_, fun _ => 1, fun _ => ⟨one_ne_zero, ?_⟩, fun _ => 0, ?_, ?_, ?_⟩⟩
    · simp only [aeval_X_left_apply]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [hPowEqSubring]
      simp
    · rw [honeA]
      exact Real.one_le_exp hH0
    · simp [hPowEqSubring]
    · simp [hPowEqSubring]
    · rw [hPowEqSubring, Finset.sum_empty]
      exact hE0
  have hm2Aux : 2 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm2Aux
  have hM1 : (1 : ℝ) ≤ m := by linarith
  have hsurj : Function.Surjective (valueAux s) := fun x => by
    obtain ⟨c, hc, _⟩ := hs.matrixCard.lift x
    exact ⟨c, hc⟩
  have hValueNonneg_24 : δ ^ m ^ 3 ≠ 0 := pow_ne_zero _ hδ
  have hHcondEq := hcondCore F r m s δ hsurj hMvPoly_4
  have formHeightAux_12 : house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp (m ^ 3 * logAux_4 F) := by
    have hc : ((δ ^ m ^ 3 : 𝓞 F) : F) = (δ : F) ^ m ^ 3 := by push_cast; rfl
    rw [hc, house_pow]
    calc house (δ : F) ^ m ^ 3 ≤ Real.exp (logAux_4 F) ^ m ^ 3 :=
          pow_le_pow_left₀ (house_nonneg _) hTotalDegreeLeS _
      _ = Real.exp (m ^ 3 * logAux_4 F) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have hMatrixEqLeTrans_4 := unfoldFinrankLe F
  have hLeadingCoeffEq_3 := logBound_131 F
  have hLogEqLogNonneg_99 : 0 ≤ Real.log (finrankExp F) := Real.log_nonneg (by linarith)
  obtain ⟨β, hAddEq_9⟩ : ∃ β : ℝ, β = Real.log (finrankExp F) + m ^ 3 * logAux_4 F := ⟨_, rfl⟩
  obtain ⟨A, hAEqAdd⟩ : ∃ A : ℝ, A = ℓ + 3 * β + 3 * m * (r + 3) := ⟨_, rfl⟩
  have hPowEqMulNonneg_14 : 0 ≤ (m : ℝ) ^ 3 * logAux_4 F := mul_nonneg (by positivity) hValueNonnegEq_8
  have filter54 : 0 ≤ β := by rw [hAddEq_9]; linarith
  have hSubringMembership_2 : β ≤ A := by
    rw [hAEqAdd]
    have : (0 : ℝ) ≤ 3 * m * (r + 3) := by positivity
    linarith
  have hA0Core : 0 ≤ A := by linarith
  have hMulMembership_2 : finrankExp F * house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp β := by
    rw [hAddEq_9, Real.exp_add, Real.exp_log (by linarith)]
    exact mul_le_mul_of_nonneg_left formHeightAux_12 (by linarith)
  obtain ⟨NF⟩ := hnormal F r m s i₁ i₂ (δ ^ m ^ 3) β A hm2Aux h12 hValueNonneg_24 hHcondEq hcondHlift_2 hMulMembership_2 hSubringMembership_2
  obtain ⟨Φ, hΦ⟩ := hinv (𝓞 F) r m i₁ NF.a NF.h NF.first.1 fun i => (NF.hTotalDegreeLtM i).1
  have hsh := hshift F r m s i₁ i₂ ℓ β A NF Φ (δ ^ m ^ 3) h12 hValueNonneg_25 filter54 hAEqAdd.ge hΦ hValueNonneg_24 hHcondEq hMulMembership_2
  obtain ⟨⟨rank, hInjectiveEq_26, hrank⟩, hsum, hcard, hpure⟩ := horder r m i₁ i₂
  have mvPowerSeriesConstantCoeff_4 : ∀ i, constantCoeff (Φ i) = 0 := fun i => (hΦ.1 i).1
  have hM3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ 3)
  have hmono : ∀ k ≤ 5, (m : ℝ) ^ k * (Λ + indicator2 F) ≤ (m : ℝ) ^ 5 * (Λ + indicator2 F) :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hk) hL0Aux
  have hA : A ≤ 15 * (m : ℝ) ^ 3 * (Λ + indicator2 F) := by
    have p1 : (m : ℝ) ^ 3 * logAux_4 F ≤ (m : ℝ) ^ 3 * Λ :=
      mul_le_mul_of_nonneg_left hLogEq_181 (by positivity)
    have p2 : (m : ℝ) * r ≤ m * Λ := mul_le_mul_of_nonneg_left hDegree (by positivity)
    have primrecGtPair : (m : ℝ) * Λ ≤ m ^ 3 * Λ := mul_le_mul_of_nonneg_right hM3 hValueNonneg_23
    have primrecGt : Λ ≤ (m : ℝ) ^ 3 * Λ := le_mul_of_one_le_left hValueNonneg_23 (one_le_pow₀ hM1)
    have seven_le : (m : ℝ) ^ 3 * 2 ≤ m ^ 3 * (Λ + indicator2 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have powBoundAux_23 : 0 ≤ (m : ℝ) ^ 3 * indicator2 F := by positivity
    rw [hAEqAdd, hAddEq_9]
    linarith
  have hPowEqPowLePowRight_18 : 500 * (m : ℝ) ^ 5 * (Λ + indicator2 F) ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 5) (by norm_num)) hL0Aux
  have hIndicatorEqEqBy_3 : (2 : ℝ) ≤ (m : ℝ) ^ 5 * (Λ + indicator2 F) := by
    have := hmono 0 (by norm_num)
    simp only [pow_zero, one_mul] at this
    linarith
  have hAevalDistinct : (m : ℝ) ^ 3 * (r + indicator2 F) ≤ (m : ℝ) ^ 3 * (Λ + indicator2 F) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin r →₀ ℕ) → ℝ, ∀ μ, wt μ = 30 * (m : ℝ) ^ 3 * (r + indicator2 F) +
      (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) + 3 * m + ℓ * μ.degree -
        ((μ i₁ : ℝ) - μ i₂) * A := ⟨_, fun _ => rfl⟩
  refine ⟨⟨Φ, ⟨_, hΦ⟩, rank, hInjectiveEq_26, fun μ => if μ.degree = μ i₁ then δ ^ m ^ 3 else 1, ?_, wt,
    ?_, ?_, ?_⟩⟩
  · intro μ
    split_ifs
    · refine ⟨hValueNonneg_24, formHeightAux_12.trans (Real.exp_le_exp.2 ?_)⟩
      have := hmono 3 (by norm_num)
      have : (m : ℝ) ^ 3 * logAux_4 F ≤ (m : ℝ) ^ 3 * (Λ + indicator2 F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · exact ⟨one_ne_zero, by rw [honeA]; exact Real.one_le_exp hH0⟩
  · intro μ hμ
    have hD : (μ.degree : ℝ) ≤ m := by exact_mod_cast (degreeLtM hμ).le
    have ha1Core : (μ i₁ : ℝ) ≤ μ.degree := by exact_mod_cast degreeBoundAux μ i₁
    have ha2Aux : (μ i₂ : ℝ) ≤ μ.degree := by exact_mod_cast degreeBoundAux μ i₂
    have hp : 0 ≤ (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) ∧
        (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) ≤
          (m : ℝ) ^ 3 * logAux_4 F := by
      split_ifs
      · exact ⟨hPowEqMulNonneg_14, le_rfl⟩
      · exact ⟨le_rfl, hPowEqMulNonneg_14⟩
    have e1 : ℓ * μ.degree ≤ Λ * m := mul_le_mul hByEq_30 hD (Nat.cast_nonneg _) hValueNonneg_23
    have e2 : 0 ≤ ℓ * μ.degree := mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)
    have e3A : (μ i₂ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (ha2Aux.trans hD) hA0Core
    have e4 : 0 ≤ (μ i₂ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA0Core
    have e5 : (μ i₁ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (ha1Core.trans hD) hA0Core
    have e6 : 0 ≤ (μ i₁ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA0Core
    have e7Core : (m : ℝ) * A ≤ m * (15 * (m : ℝ) ^ 3 * (Λ + indicator2 F)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have e8 : (m : ℝ) ^ 3 * logAux_4 F ≤ (m : ℝ) ^ 3 * (Λ + indicator2 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have intermediateFieldIndepCondMap : (m : ℝ) * 2 ≤ m * (Λ + indicator2 F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have subNeZero : Λ * m ≤ m * (Λ + indicator2 F) := by
      have : 0 ≤ (m : ℝ) * indicator2 F := by positivity
      linarith
    have e11 : 0 ≤ 30 * (m : ℝ) ^ 3 * (r + indicator2 F) := by positivity
    have h1 := hmono 1 (by norm_num)
    have h3 := hmono 3 (by norm_num)
    have h4 := hmono 4 (by norm_num)
    rw [hwt μ, abs_le]
    constructor <;> linarith
  · intro μ hμ n
    have hdegAux := degreeLtM hμ
    obtain ⟨P, hMvPolyEq_21, hCoeffEq_15, hAevalAevalEq_3, hPle⟩ := hsh μ hμ n
    have hc0 : 0 ≤ (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) := by
      split_ifs
      · exact house_nonneg _
      · exact zero_le_one
    have hc : (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) ≤
        Real.exp (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) := by
      split_ifs
      · exact formHeightAux_12
      · simp
    obtain ⟨P', hFoldrCoeffEq, hValuationEqBy_10⟩ := hlift F r m s ℓ Λ _ hs
      (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hc0 (by positivity))
        (Real.exp_pos _).le)) (Real.exp_pos _).le) P hPle
    refine ⟨P', constantCoeffRingHomMem (by omega) hMvPolyEq_21 hFoldrCoeffEq, ?_, ?_, ?_⟩
    · rw [aevalAux_6 mvPowerSeriesConstantCoeff_4 hFoldrCoeffEq μ hdegAux]
      exact hCoeffEq_15
    · intro ν hν hlt
      rw [aevalAux_6 mvPowerSeriesConstantCoeff_4 hFoldrCoeffEq ν (degreeLtM hν)]
      refine hAevalAevalEq_3 ν hν ?_ ?_
      · rintro rfl
        exact lt_irrefl _ hlt
      · intro hE
        exact absurd hlt (not_lt.2 (hrank μ hμ ν hν hE).le)
    · refine ⟨hValuationEqBy_10.1, fun ν => (hValuationEqBy_10.2 ν).trans ?_⟩
      have key : Real.exp (30 * m ^ 3 * (r + indicator2 F)) *
          ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
            Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) ≤ Real.exp (wt μ) := by
        have e : wt μ = 30 * (m : ℝ) ^ 3 * (r + indicator2 F) +
            ((if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) +
              (3 * m + (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) := by rw [hwt μ]; ring
        rw [e, Real.exp_add, Real.exp_add, Real.exp_add, mul_assoc _ (8 ^ m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hc (mul_le_mul_of_nonneg_right
          (powLeExp_24 m) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have hOneBound_24 : 30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 6 * m ^ 2 * A ≤
          500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F) - 1 := by
        have f1 : 6 * (m : ℝ) ^ 2 * A ≤ 6 * m ^ 2 * (15 * (m : ℝ) ^ 3 * (Λ + indicator2 F)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have h3 := hmono 3 (by norm_num)
        linarith
      have hOneBound_31 : 200 * (m : ℝ) ^ 3 * Λ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F) - 1 := by
        have h3 := hmono 3 (by norm_num)
        have : (m : ℝ) ^ 3 * Λ ≤ (m : ℝ) ^ 3 * (Λ + indicator2 F) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      calc Real.exp (30 * m ^ 3 * (r + indicator2 F)) * (|(n : ℝ)| *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A)) +
            Real.exp (200 * m ^ 3 * Λ)
          = |(n : ℝ)| * (Real.exp (30 * m ^ 3 * (r + indicator2 F)) *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) +
            (Real.exp (30 * m ^ 3 * (r + indicator2 F) + 6 * m ^ 2 * A) +
              Real.exp (200 * m ^ 3 * Λ)) := by rw [Real.exp_add]; ring
        _ ≤ |(n : ℝ)| * Real.exp (wt μ) + Real.exp (500 * ((m : ℝ) + 1) ^ 5 * (Λ + indicator2 F)) :=
          (add_le_add) (mul_le_mul_of_nonneg_left key (abs_nonneg _))
            (expBd15 hOneBound_24 hOneBound_31)
  · have htermA : ∀ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) =
        ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m) +
          ((m : ℝ) - μ.degree) * (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) -
          A * (((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂)) := fun μ _ => by rw [hwt μ]; ring
    rw [Finset.sum_congr rfl htermA, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    have h1 : ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m) ≤
        ∑ μ ∈ addSubmonoidIffCoeff r m, (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m) :=
      Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ μ ∈ addSubmonoidIffCoeff r m, ((m : ℝ) - μ.degree) *
          (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logAux_4 F else 0) ≤
        ∑ μ ∈ (addSubmonoidIffCoeff r m).filter (fun μ => μ.degree = μ i₁),
          (m : ℝ) * ((m : ℝ) ^ 3 * logAux_4 F) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun μ _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right
          (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) hPowEqMulNonneg_14
      · simp
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hUnivEqHcard : ((addSubmonoidIffCoeff r m).card : ℝ) ≤ ((r : ℝ) + 1) ^ m := by exact_mod_cast hcard
    have hFilterEqBy_6 : (((addSubmonoidIffCoeff r m).filter fun μ => μ.degree = μ i₁).card : ℝ) ≤ m := by
      exact_mod_cast hpure
    have hT : (2 : ℝ) ≤ r + indicator2 F := by linarith
    have k1A := mul_le_mul_of_nonneg_right hUnivEqHcard
      (by positivity : (0 : ℝ) ≤ (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m))
    have k2A : (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + indicator2 F) + 3 * m) ≤
        40 * m ^ 4 * (r + indicator2 F) := by
      have f1 : (m : ℝ) ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
      have f2 : (m : ℝ) ^ 4 * 2 ≤ m ^ 4 * (r + indicator2 F) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      have f3A : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
      linarith
    have k3 := mul_le_mul_of_nonneg_left k2A (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ m)
    have k4 := mul_le_mul_of_nonneg_right hFilterEqBy_6
      (mul_nonneg (by positivity) hPowEqMulNonneg_14 : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) ^ 3 * logAux_4 F))
    linarith
end Arithmetic.AllDegreesForm
end
end

/- P.M22257 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial
/-- 用归纳法证明DegreeOfCoeffCond。 -/
private theorem sumMemCard_4 (hA : MvPolyExpCond_3) {r k : ℕ} {ℓ B : ℝ} {ι : Type}
    (u : Finset ι) (f : ι → MvPolynomial (Fin r) ℤ) (hf : ∀ j ∈ u, DegreeOfCoeffCond ℓ k (f j) B) :
    DegreeOfCoeffCond ℓ k (∑ j ∈ u, f j) (u.card * B) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (hA r k k ℓ 0 0).1
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul,
      (add_comm) ((u.card : ℝ) * B) B]
    exact (hA r k k ℓ B (u.card * B)).2.2.1 _ _ (hf a (Finset.mem_insert_self a u))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
/-- 由多项式不等式推出维数的上界。 -/
private theorem finrankLeExp_5 {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hP : EqnMonicCond s ℓ Λ) (hr : 0 < r) :
    8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ ∧ expLog F ≤ Real.exp Λ ∧
      expLog F * Real.exp (logRootDiscriminant F) ≤ Real.exp Λ ∧ Real.exp ℓ ≤ Real.exp Λ ∧
      Real.exp r ≤ Real.exp Λ := by
  obtain ⟨hValueNonneg_25, hMulBound_27, hsize⟩ := hP.size
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd1Core : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ logRootDiscriminant F := div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _)
  have hELeL : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hL
  have hS : 1 ≤ expLog F := Real.one_le_exp (by positivity)
  have torsionPoints_2 : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have hd2Core : 1 ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd1Core
  have hc : 0 < 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) := by positivity
  have hmainA : 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) *
      Real.exp (logRootDiscriminant F) * expLog F * Real.exp r ≤ Real.exp Λ := by
    have h := Real.exp_le_exp.2 hsize
    rwa [Real.exp_add, Real.exp_add, logAux_4, Real.exp_add, finrankExp, Real.exp_log hc,
      Real.exp_log (by linarith)] at h
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) :=
    one_le_mul_of_one_le_of_one_le hd2Core hELeL
  have hBallMembership : 1 ≤ Real.exp (logRootDiscriminant F) * expLog F := one_le_mul_of_one_le_of_one_le hELeL hS
  have hSLCore : expLog F * Real.exp (logRootDiscriminant F) ≤ Real.exp Λ := by
    calc expLog F * Real.exp (logRootDiscriminant F)
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) * Real.exp r) *
          (expLog F * Real.exp (logRootDiscriminant F)) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := hmainA
  refine ⟨?_, ?_, hSLCore, Real.exp_le_exp.2 (by nlinarith), ?_⟩
  · calc 8 * (finrank ℚ F : ℝ) ^ 2
        ≤ (6 * (Real.exp (logRootDiscriminant F) * (Real.exp (logRootDiscriminant F) * expLog F)) *
          Real.exp r) * (finrank ℚ F : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : 1 ≤ Real.exp (logRootDiscriminant F) * (Real.exp (logRootDiscriminant F) * expLog F) :=
            one_le_mul_of_one_le_of_one_le hELeL hBallMembership
          nlinarith
      _ = _ := by ring
      _ ≤ _ := hmainA
  · nlinarith
  · calc Real.exp r
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) *
          (Real.exp (logRootDiscriminant F) * expLog F)) * Real.exp r :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := hmainA
/-- 用外延性验证该结论。 -/
theorem hdiffPos : ArithAllDegreesFormCond_62 := by
  intro hT hJA hA hN hV F _ _ r s ℓ Λ δ hP hδ hPowEqLeSelfPow_2 i
  obtain ⟨ω, hω⟩ := finrankFinrankPos_4 F
  obtain ⟨ω', -, hsum, hmul, hHdiff_2, hdiff⟩ := hT F ω hω
  choose z hz using hdiff δ hδ
  obtain ⟨hPowEq_128, hESCore, hSLCore, hPosAux, hMulEqJ⟩ := finrankLeExp_5 hP i.pos
  have hd1Core : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have lift : ∀ x : 𝓞 F, ∃ P : MvPolynomial (Fin r) ℤ,
      DegreeOfCoeffCond ℓ 1 P (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
        aeval s P = x := by
    intro x
    obtain ⟨c, hc, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨P, hP1, hP2⟩ := (hN F r 1 1 1 s ℓ _ 0 hP.normLeHeight).2.2 c hw
    exact ⟨P, hP1, hP2.trans hc⟩
  choose Ω mvPowerSeriesPderiv hKAux_4 using fun j => lift (ω j)
  choose laurentSeries hLz laurentSeriesLift using fun j => lift (z j)
  have h1 : ∀ j, s i * aeval s (Ω j) =
      ∑ k, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (Ω k) := by
    intro j
    simp only [hKAux_4]
    conv_lhs => rw [← ω.sum_repr (s i * ω j)]
    simp only [zsmul_eq_mul]
  have h2 : ∀ k, s i * aeval s (laurentSeries k) =
      ∑ j, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (laurentSeries j) := by
    intro k
    simp only [laurentSeriesLift]
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_sum, map_intCast] at hz hmul ⊢
    rw [hz k, mul_left_comm, hmul (s i) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz j]
    ring
  have h3 : ∑ j, aeval s (Ω j) * aeval s (laurentSeries j) = δ := by
    simp only [hKAux_4, laurentSeriesLift]
    apply RingOfIntegers.ext
    push_cast
    simp_rw [hz]
    calc ∑ j, ((ω j : 𝓞 F) : F) * ((δ : F) * ω' j)
        = (δ : F) * ∑ j, ((ω j : 𝓞 F) : F) * ω' j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = δ := by rw [hsum, mul_one]
  refine ⟨_, hJA F r _ s i (fun j k => ω.repr (s i * ω j) k) Ω laurentSeries δ h1 h2 h3, ?_⟩
  set E := Real.exp Λ with hE
  have hPowEq_16 : 8 ≤ E := by nlinarith
  have hE1 : 1 ≤ E := by linarith
  have hSubmEq_3 : (finrank ℚ F : ℝ) ≤ E := by nlinarith
  have hE2Core : Real.exp (2 * Λ) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]
    norm_num
  have naturalAux_42 : ∀ k : ℕ, Real.exp (k * r) ≤ E ^ k := fun k => by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hMulEqJ k
  have hstepA : ∀ (c : ℝ) (n : ℕ), c ≤ E → c * E ^ n ≤ E ^ (n + 1) := fun c n h => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have mono : ∀ (k k' : ℕ) (B B' : ℝ) (P : MvPolynomial (Fin r) ℤ), k ≤ k' → B ≤ B' →
      DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k' P B' :=
    fun k k' B B' P hk hB h => (hA r k k' ℓ B B').2.2.2.2 P hk hB h
  have hLogHeightEqBy_3 : ∀ j, house ((ω j : 𝓞 F) : F) ≤ E := fun j => (hω.normLeHeight j).trans hSLCore
  have houseAux_9 : ∀ j, house ((z j : 𝓞 F) : F) ≤ 2 * E ^ 2 := by
    intro j
    rw [hz j]
    calc house ((δ : F) * ω' j) ≤ house (δ : F) * house (ω' j) := house_mul_le _ _
      _ ≤ E * (2 * E) :=
          mul_le_mul hPowEqLeSelfPow_2 (by linarith [hHdiff_2 j]) (house_nonneg _) (Real.exp_pos _).le
      _ = 2 * E ^ 2 := by ring
  have ht : ∀ j k, |((ω.repr (s i * ω j) k : ℤ) : ℝ)| ≤ E ^ 3 := by
    intro j k
    have hh : house (((s i * ω j : 𝓞 F)) : F) ≤ E * E := by
      calc house (((s i * ω j : 𝓞 F)) : F)
          = house (((s i : 𝓞 F) : F) * ((ω j : 𝓞 F) : F)) := by norm_cast
        _ ≤ house ((s i : 𝓞 F) : F) * house ((ω j : 𝓞 F) : F) := house_mul_le _ _
        _ ≤ E * E := mul_le_mul ((hP.normLeHeight i).trans hPosAux) (hLogHeightEqBy_3 j) (house_nonneg _)
            (Real.exp_pos _).le
    calc _ ≤ expLog F * house (((s i * ω j : 𝓞 F)) : F) := hω.hReprLeExpLog _ k
      _ ≤ E * (E * E) := mul_le_mul hESCore hh (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 3 := by ring
  have hPowEqMono_13 : ∀ j, DegreeOfCoeffCond ℓ 1 (Ω j) (E ^ 3) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [hE2Core]
      have := mul_le_mul hPowEq_128 (hLogHeightEqBy_3 j) (house_nonneg _) (by positivity)
      have : 2 * E ^ 2 ≤ E ^ 3 := hstepA 2 2 (by linarith)
      linarith) (mvPowerSeriesPderiv j)
  have frameAux_5 : ∀ j, DegreeOfCoeffCond ℓ 1 (laurentSeries j) (E ^ 4) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [hE2Core]
      have := mul_le_mul hPowEq_128 (houseAux_9 j) (house_nonneg _) (by positivity)
      have : 3 * E ^ 3 ≤ E ^ 4 := hstepA 3 3 (by linarith)
      have : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE1 (by norm_num)
      linarith) (hLz j)
  have hX : DegreeOfCoeffCond ℓ 1 (X i : MvPolynomial (Fin r) ℤ) E :=
    mono 1 1 _ _ _ le_rfl hPosAux ((hA r 1 1 ℓ 0 0).2.1 i)
  have hPowEq_308 : ∀ j, DegreeOfCoeffCond ℓ 2 (X i * Ω j) (E ^ 5) := fun j =>
    mono _ 2 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (naturalAux_42 1) (by positivity : (0 : ℝ) ≤ E * E ^ 3)
      linarith) ((hN F r 1 1 1 s ℓ E (E ^ 3) hP.normLeHeight).2.1 _ _ hX (hPowEqMono_13 j))
  have hRangeEq_11 : ∀ j, DegreeOfCoeffCond ℓ 2 (∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 7) := fun j =>
    mono 2 2 _ _ _ le_rfl (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hstepA _ 6 hSubmEq_3) (sumMemCard_4 hA Finset.univ _ fun k _ =>
        mono 1 2 _ _ _ (by norm_num) (by
          have := mul_le_mul_of_nonneg_right (ht j k) (by positivity : (0 : ℝ) ≤ E ^ 3)
          linarith) ((hA r 1 1 ℓ (E ^ 3) 0).2.2.2.1 (Ω k) _ (hPowEqMono_13 k)))
  have hκ : ∀ j, DegreeOfCoeffCond ℓ 2 (X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 8) := by
    intro j
    have hneg := (hA r 2 2 ℓ (E ^ 7) 0).2.2.2.1 _ (-1) (hRangeEq_11 j)
    have haddAux := (hA r 2 2 ℓ (E ^ 5) _).2.2.1 _ _ (hPowEq_308 j) hneg
    rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at haddAux
    refine mono 2 2 _ _ _ le_rfl ?_ haddAux
    have : 2 * E ^ 7 ≤ E ^ 8 := hstepA 2 7 (by linarith)
    have : E ^ 5 ≤ E ^ 7 := pow_le_pow_right₀ hE1 (by norm_num)
    norm_num
    linarith
  have lAlgebraMap : ∀ j, DegreeOfCoeffCond ℓ 3 ((X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) * laurentSeries j)
      (E ^ 14) := fun j =>
    mono _ 3 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (naturalAux_42 2) (by positivity : (0 : ℝ) ≤ E ^ 8 * E ^ 4)
      linarith) ((hN F r 2 1 1 s ℓ (E ^ 8) (E ^ 4) hP.normLeHeight).2.1 _ _ (hκ j) (frameAux_5 j))
  refine mono 3 4 _ _ _ (by norm_num) ?_ (sumMemCard_4 hA Finset.univ _ fun j _ => lAlgebraMap j)
  rw [Finset.card_univ, Fintype.card_fin,
    show (40 : ℝ) * Λ = ((40 : ℕ) : ℝ) * Λ by norm_num, Real.exp_nat_mul]
  exact (hstepA _ 14 hSubmEq_3).trans (pow_le_pow_right₀ hE1 (by norm_num))
end Arithmetic.AllDegreesForm
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
/-- 用外延性验证系数恒等式。 -/
private theorem coeffEq_135 {σ R : Type*} [CommRing R] {μ : σ →₀ ℕ}
    (hμ : μ.degree = 1) (p q : MvPolynomial σ R) :
    (p * q).coeff μ = p.coeff 0 * q.coeff μ + p.coeff μ * q.coeff 0 := by
  classical
  have h0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hanti : Finset.HasAntidiagonal.antidiagonal μ = {(0, μ), (μ, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro rfl
      rw [map_add] at hμ
      rcases (by omega : a.degree = 0 ∨ b.degree = 0) with h | h
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [coeff_mul, hanti, Finset.sum_pair (by simp [Ne.symm h0])]
/-- 用归纳法证明求值恒等式。 -/
private theorem constantCoeffEqAeval_2 {σ R : Type*} [CommRing R] (s : σ → R)
    (P : MvPolynomial σ ℤ) : constantCoeff (aeval (fun i => C (s i) + X i) P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
/-- 分情形证明该结论。 -/
theorem mvPolyMvPoly_4 : NumberFieldMvPolyCond_78 := by
  intro F _ _ r n s i t ω L δ hω hL hδ μ hμ
  have hT0Aux : ∀ P : MvPolynomial (Fin r) ℤ, (mvPolyAux_25 s P).coeff 0 = aeval s P := fun P => by
    exact constantCoeffEqAeval_2 s P
  have hValueNonneg_22 : ∀ j, aeval s (X i * ω j - ∑ k, C (t j k) * ω k) = 0 := fun j => by
    simp [hω j]
  have hsum : mvPolyAux_25 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j) =
      ∑ j, mvPolyAux_25 s (X i * ω j - ∑ k, C (t j k) * ω k) * mvPolyAux_25 s (L j) := by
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
    have hlinAux : ∀ j, (mvPolyAux_25 s (X i * ω j - ∑ k, C (t j k) * ω k)).coeff μ =
        (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
          s i * (mvPolyAux_25 s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ := by
      intro j
      have e : mvPolyAux_25 s (X i * ω j - ∑ k, C (t j k) * ω k) =
          (C (s i) + X i) * mvPolyAux_25 s (ω j) - ∑ k, C (t j k : 𝓞 F) * mvPolyAux_25 s (ω k) := by
        simp [mvPolyAux_25]
      rw [e, coeff_sub, coeffEq_135 h, coeff_sum]
      simp only [coeff_C_mul]
      simp [coeff_C, coeff_X, hμ0, hT0Aux]
      ring
    have hr : (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff 0 *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff μ +
        (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff μ *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff 0 =
        if Finsupp.single i 1 = μ then δ else 0 := by
      simp [coeff_C, coeff_X, hμ0]
    have key : ∑ j, (s i * (mvPolyAux_25 s (ω j)).coeff μ -
        ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ) * aeval s (L j) = 0 := by
      have e : ∀ j, (s i * (mvPolyAux_25 s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ) * aeval s (L j) =
          (∑ k, (t k j : 𝓞 F) * aeval s (L k)) * (mvPolyAux_25 s (ω j)).coeff μ -
            ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ * aeval s (L j) := by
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
          aeval s (L j) = (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) * aeval s (L j) +
        (s i * (mvPolyAux_25 s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (mvPolyAux_25 s (ω k)).coeff μ) * aeval s (L j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => by rw [hlinAux j, hsplit j], Finset.sum_add_distrib, key,
      (add_zero), hr]
    by_cases hi : Finsupp.single i 1 = μ <;> simp [hi, hδ]
/-- 由mvPolyMvPoly_4推出该结论。 -/
theorem arithAllDegreesForm_21 : NumberFieldMvPolyCond_78 := mvPolyMvPoly_4
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial
/-- 化简后证明DegreeOfCoeffCond。 -/
private lemma mvPolyAux_334 {r : ℕ} (ℓ : ℝ) (k : ℕ) :
    DegreeOfCoeffCond ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 := by
  refine ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩
/-- 改写后证明DegreeOfCoeffCond。 -/
private lemma mvPolyExp_3 {r : ℕ} (ℓ : ℝ) (i : Fin r) :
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
/-- 逐步推得DegreeOfCoeffCond。 -/
private lemma bAux {r : ℕ} {ℓ B B' : ℝ} {k : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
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
/-- 改写后证明DegreeOfCoeffCond。 -/
private lemma degreeOfCMulLeCoeffCMul {r : ℕ} {ℓ B : ℝ} {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (n : ℤ)
    (hP : DegreeOfCoeffCond ℓ k P B) : DegreeOfCoeffCond ℓ k (C n * P) (|(n : ℝ)| * B) := by
  refine ⟨fun i => (degreeOf_C_mul_le P i n).trans (hP.1 i), fun μ => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.2 μ) (abs_nonneg _)
/-- 由hP.1推出DegreeOfCoeffCond。 -/
private lemma arithAllDegreesForm_43 {r : ℕ} {ℓ B B' : ℝ} {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hk : k ≤ k') (hB : B ≤ B') (hP : DegreeOfCoeffCond ℓ k P B) : DegreeOfCoeffCond ℓ k' P B' :=
  ⟨fun i => (hP.1 i).trans hk, fun μ => (hP.2 μ).trans hB⟩
/-- 由mvPolyAux_334推出MvPolyExpCond_3。 -/
theorem mvPolyAux_652 : MvPolyExpCond_3 := fun _ _ _ ℓ _ _ =>
  ⟨mvPolyAux_334 ℓ _, mvPolyExp_3 ℓ, fun _ _ hP hQ => bAux hP hQ,
    fun _ n hP => degreeOfCMulLeCoeffCMul n hP, fun _ hk hB hP => arithAllDegreesForm_43 hk hB hP⟩
/-- 由mvPolyAux_652推出MvPolyExpCond_3。 -/
theorem mvPolyAux_293 : MvPolyExpCond_3 := mvPolyAux_652
end Arithmetic.AllDegreesForm
end
namespace Arithmetic.AllDegreesForm
open Polynomial
/-- 整理多项式得所需的g存在。 -/
private theorem idealEqN {A : Type} [CommRing A] [IsJacobsonRing A] {n : ℕ}
    (h : ∀ M : Ideal A, M.IsMaximal → ∃ g : Fin (n + 1) → A, Ideal.span (Set.range g) = M)
    (N : Ideal A[X]) (hN : N.IsMaximal) :
    ∃ g : Fin (n + 2) → A[X], Ideal.span (Set.range g) = N := by
  have hM : (N.comap (C : A →+* A[X])).IsMaximal :=
    Polynomial.isMaximal_comap_C_of_isJacobsonRing N
  obtain ⟨g, hg⟩ := h _ hM
  let _ : Field (A ⧸ N.comap (C : A →+* A[X])) := Ideal.Quotient.field _
  let φ : A[X] →+* (A ⧸ N.comap (C : A →+* A[X]))[X] := mapRingHom (Ideal.Quotient.mk _)
  have hφ : Function.Surjective φ := map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal (N.map φ)).principal
  obtain ⟨f, rfl⟩ := hφ q
  have hkerAux : RingHom.ker φ ≤ Ideal.span (Set.range (C ∘ g)) := by
    intro x hx
    rw [Set.range_comp, ← Ideal.map_span, hg]
    refine Ideal.mem_map_C_iff.2 fun k => ?_
    rw [RingHom.mem_ker] at hx
    have hk := congrArg (fun y => AddMonoidAlgebra.coeff y k) hx
    simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using hk
  have hCNImpl : Ideal.span (Set.range (C ∘ g)) ≤ N := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : g i ∈ N.comap (C : A →+* A[X]) := hg ▸ Ideal.subset_span ⟨i, rfl⟩
    exact hi
  have hfN : f ∈ N := by
    have hf : φ f ∈ N.map φ := by rw [hq]; exact Submodule.mem_span_singleton_self _
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hφ] at hf
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
    exact N.add_mem hy (hCNImpl (hkerAux hz))
  refine ⟨Fin.cons f (C ∘ g), ?_⟩
  rw [Fin.range_cons, Ideal.span_insert]
  apply le_antisymm
  · refine sup_le ?_ hCNImpl
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hfN
  · intro x hx
    have sumSubtypeAddSumSubtype_2 : φ x ∈ N.map φ := Ideal.mem_map_of_mem φ hx
    rw [hq] at sumSubtypeAddSumSubtype_2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 sumSubtypeAddSumSubtype_2
    obtain ⟨c', rfl⟩ := hφ c
    have hdiff : x - c' * f ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_mul, ← smul_eq_mul, hc, sub_self]
    rw [show x = c' * f + (x - c' * f) by ring]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f))
      (hkerAux hdiff)
/-- 分情形证明IsJacobsonRing。 -/
private theorem isJacobsonRingAux : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.2 fun P hP => ?_
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) bot_le
    have hu := Ideal.mem_jacobson_bot.1 hx x
    rw [Ideal.mem_bot]
    rcases Int.isUnit_iff.1 hu with h1 | h1 <;> nlinarith
  · have : P.IsMaximal := IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal
/-- 用归纳法证明所需的g存在。 -/
private theorem mvPolyEqM (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ))
    (hM : M.IsMaximal) :
    ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M := by
  induction r with
  | zero =>
    have : IsPrincipalIdealRing (MvPolynomial (Fin 0) ℤ) :=
      IsPrincipalIdealRing.of_surjective (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 0) ℤ)
        (MvPolynomial.C_surjective (Fin 0))
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal M).principal
    exact ⟨fun _ => a, by rw [Set.range_const, ha]⟩
  | succ n ih =>
    have := isJacobsonRingAux
    let e := (MvPolynomial.finSuccEquiv ℤ n).toRingEquiv
    have hN : (M.comap e.symm).IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
    obtain ⟨g, hg⟩ := idealEqN ih _ hN
    refine ⟨fun i => e.symm (g i), ?_⟩
    rw [show Set.range (fun i => e.symm (g i)) = e.symm '' Set.range g from Set.range_comp _ _,
      ← Ideal.map_span, hg, Ideal.map_comap_of_surjective _ e.symm.surjective]
/-- 由hM推出IdealMvPolyCond_19。 -/
theorem arithAllDegreesForm_26 : IdealMvPolyCond_19 :=
  fun r M _ hM _ _ => mvPolyEqM r M hM
end Arithmetic.AllDegreesForm
end
