import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegralGenerators
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.MinkowskiBounds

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

/-! 用迹、整方程和共轭绝对值估计整环生成元及其表示中的系数。 -/

/- P.M83887 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial

section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)

private theorem houseEqZero_3 : house (0 : F) = 0 := by simp [house]

private theorem houseEqOne_2 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private theorem houseEq_3 (x : F) : house (-x) = house x := by simp [house]

private theorem supportHouseEqHouse_9 {η : MvPolynomial (Fin r) F} {s : Finset (Fin r →₀ ℕ)}
    (hs : η.support ⊆ s) :
    supportHouse_3 ℓ η = ∑ μ ∈ s, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold supportHouse_3
  refine Finset.sum_subset hs fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, houseEqZero_3, zero_mul]

private theorem valueNonneg_41 (η : MvPolynomial (Fin r) F) : 0 ≤ supportHouse_3 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private theorem supportHouseEqZero : supportHouse_3 ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [supportHouse_3]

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

private theorem unfoldSupportNegEq (η : MvPolynomial (Fin r) F) : supportHouse_3 ℓ (-η) = supportHouse_3 ℓ η := by
  simp [supportHouse_3, houseEq_3]

private theorem sumBound_13 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∑ i ∈ t, f i) ≤ ∑ i ∈ t, supportHouse_3 ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [supportHouseEqZero]) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (addBound_36 ℓ _ _).trans (add_le_add le_rfl ih)

private theorem supportHouseEqHouse_3 (μ : Fin r →₀ ℕ) (c : F) :
    supportHouse_3 ℓ (monomial μ c) = house c * Real.exp (ℓ * μ.degree) := by
  classical
  rw [supportHouseEqHouse_9 ℓ (s := {μ}) support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

/-- 给出 supportHouse_3 ℓ (η * η') 的上界。 -/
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

private theorem supportHouseEqHouse (c : F) : supportHouse_3 ℓ (C c : MvPolynomial (Fin r) F) = house c := by
  rw [C_apply, supportHouseEqHouse_3]
  simp

private theorem supportHouseEqExp (i : Fin r) : supportHouse_3 ℓ (X i : MvPolynomial (Fin r) F) = Real.exp ℓ := by
  change supportHouse_3 ℓ (monomial (Finsupp.single i 1) (1 : F)) = _
  rw [supportHouseEqHouse_3, Finsupp.degree_single, houseEqOne_2]
  simp

private theorem supportHouseEqOne_2 : supportHouse_3 ℓ (1 : MvPolynomial (Fin r) F) = 1 := by
  rw [← C_1, supportHouseEqHouse, houseEqOne_2]

private theorem powBoundAux_62 (η : MvPolynomial (Fin r) F) (n : ℕ) :
    supportHouse_3 ℓ (η ^ n) ≤ supportHouse_3 ℓ η ^ n := by
  induction n with
  | zero => simp [supportHouseEqOne_2]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (valueNonneg_41 ℓ _))

private theorem prodBound_2 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    supportHouse_3 ℓ (∏ i ∈ t, f i) ≤ ∏ i ∈ t, supportHouse_3 ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [supportHouseEqOne_2]) ?_
  intro a t ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (mulBoundAux_10 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (valueNonneg_41 ℓ _))

/-- 给出 supportHouse_3 ℓ (aeval z p) 的上界。 -/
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

private theorem constantCoeffEqZero_6 {p : MvPolynomial (Fin r) F}
    (hp : p ∈ Ideal.span (Set.range X)) : constantCoeff p = 0 := by
  have hle : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ≤
      RingHom.ker constantCoeff := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; simp)
  exact RingHom.mem_ker.1 (hle hp)

private theorem aevalMemIdeal_7 {S : Type} [CommRing S] [Algebra F S] (z : Fin r → S)
    {p : MvPolynomial (Fin r) F} (hp : p ∈ Ideal.span (Set.range X)) :
    aeval z p ∈ Ideal.span (Set.range z) := by
  have h := Ideal.mem_map_of_mem (aeval z) hp
  rw [Ideal.map_span, ← Set.range_comp] at h
  simpa [Function.comp_def] using h

private theorem evalIdeal3 {S : Type} [CommRing S] [Algebra F S] (u v : Fin r → S)
    (q : MvPolynomial (Fin r) F) : aeval u q - aeval v q ∈ Ideal.span (Set.range (u - v)) := by
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk F, comp_aeval_apply, comp_aeval_apply]
  refine congrArg (fun f => aeval f q) (funext fun i => ?_)
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, rfl⟩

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

private def mvPolyAux_574 (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F)
    (z : Fin r → MvPolynomial (Fin r) F) (i : Fin r) : MvPolynomial (Fin r) F :=
  if i = i₁ then C α⁻¹ * (X i₂ + aeval z (h i₂)) else -aeval z (h i)

private def mvPolyAux_546 (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F) :
    ℕ → Fin r → MvPolynomial (Fin r) F
  | 0 => 0
  | k + 1 => mvPolyAux_574 i₁ i₂ α h (mvPolyAux_546 i₁ i₂ α h k)

variable {i₁ i₂ : Fin r} {α : F} {h : Fin r → MvPolynomial (Fin r) F}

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

private theorem mvPolyMemIdeal_13 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (k : ℕ) (i : Fin r) :
    mvPolyAux_546 i₁ i₂ α h k i ∈ Ideal.span (Set.range X) := by
  induction k generalizing i with
  | zero => simp [mvPolyAux_546]
  | succ k ih => exact mvPolyMemIdeal_5 hh ih i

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

private theorem mvPolyEq_195 (hNeA : i₁ ≠ i₂) (hα : α ≠ 0) (k : ℕ) :
    C α * mvPolyAux_546 i₁ i₂ α h (k + 1) i₁ + mvPolyAux_546 i₁ i₂ α h (k + 1) i₂ = X i₂ := by
  change C α * mvPolyAux_574 i₁ i₂ α h _ i₁ + mvPolyAux_574 i₁ i₂ α h _ i₂ = X i₂
  simp only [mvPolyAux_574, hNeA.symm, ↓reduceIte]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hα, C_1, one_mul]
  ring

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

/-- 分情况证明理想的归属条件。 -/
private theorem mvPolyMemIdeal_8 (hNeA : i₁ ≠ i₂) {a : Fin r → F} (hα : a i₂ ≠ 0)
    (ha1Aux : a i₁ = 0) (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {G : Fin r → MvPolynomial (Fin r) F}
    (hG : ∀ i, G i = X i - C (a i) * X i₁ + aeval (fun j => X j - C (a j) * X i₁) (h i))
    (m : ℕ) (i : Fin r) :
    X i - C (a i) * X i₁ - mvPolyAux_546 i₁ i₂ (a i₂) h (m + 1) i ∈
      Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m := by
  set y : Fin r → MvPolynomial (Fin r) F := fun j => X j - C (a j) * X i₁ with hy
  set x := mvPolyAux_546 i₁ i₂ (a i₂) h (m + 1) with hx
  set K := Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m with hK
  have toExt19 : ∀ j, y j ∈ Ideal.span (Set.range X) := fun j =>
    sub_mem (Ideal.subset_span ⟨j, rfl⟩) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₁, rfl⟩))
  have hIsIntegralEq : ∀ j, y j - mvPolyAux_574 i₁ i₂ (a i₂) h y j ∈ K := by
    intro j
    by_cases hj : j = i₁
    · rw [hj]
      have hC : C (a i₂)⁻¹ * C (a i₂) = (1 : MvPolynomial (Fin r) F) := by
        rw [← C_mul, inv_mul_cancel₀ hα, C_1]
      have e : y i₁ - mvPolyAux_574 i₁ i₂ (a i₂) h y i₁ = -(C (a i₂)⁻¹ * G i₂) := by
        rw [hG i₂]
        simp only [hy, mvPolyAux_574, ↓reduceIte, ha1Aux, map_zero, zero_mul, sub_zero]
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
      (Ideal.mem_sup_right (mvPolyMemIdeal_12 hh toExt19 (mvPolyMemIdeal_13 hh (m + 1)) j))
  exact eLeK_2 hE (le_sup_right : Ideal.span (Set.range X) ^ m ≤ K)
    (Ideal.subset_span ⟨i, rfl⟩)

end Ideals

section Main
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)

/-- 以 ρ 为上界。 -/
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

/-- 用归纳法证明条件 NumFieldMvPolyCond_38。 -/
theorem algebraMapCoeffMap : NumFieldMvPolyCond_38 := by
  intro F _ _ r m s i₁ i₂ ℓ β A N hNeA hℓ hβ hA
  have hm : 1 ≤ m := by
    have := (N.hTotalDegreeLtM i₁).2
    omega
  have mat954 : ∀ i, DegreeCoeffCond 2 (map (algebraMap (𝓞 F) F) (N.h i)) 0 := by
    intro i μ hμ
    have := (N.hTotalDegreeLtM i).1 μ hμ
    rw [coeff_map, this]
    simp
  have hh2Impl : ∀ i, map (algebraMap (𝓞 F) F) (N.h i) ∈ Ideal.span (Set.range X) ^ 2 :=
    fun i => idealSpan_31 (mat954 i)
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
  have ha1Aux : ((N.a i₁ : 𝓞 F) : F) = 0 := by simp [N.first.1]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hMulEq_118 : (0 : ℝ) ≤ m * r := by positivity
  have hexpAux : (r : ℝ) * m + β + (ℓ - A) ≤ -9 := by nlinarith
  have hA0Aux : 0 ≤ A := by nlinarith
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
        exact mem_support_iff.mp hμ (by simpa using mat954 i μ (by omega))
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
    exact supportHouseBound_35 ℓ hHouseEqBy_6 hA0Aux hρ botAux_2 (m + 1) i
  · exact constantCoeffEqZero_6 (mvPolyMemIdeal_13 hh2Impl (m + 1) i)
  · exact mvPolyMemIdeal_8 (a := fun i => ((N.a i : 𝓞 F) : F)) hNeA hα0 ha1Aux hh2Impl hG m i
  · exact mvPolyEq_195 hNeA hα0 m
  · exact mvPolyMemIdeal_14 hh2Impl m hi

theorem arithmeticAllDegreesForm_36 : NumFieldMvPolyCond_38 := algebraMapCoeffMap

end Arithmetic.AllDegreesForm
end
end

/- P.M14987 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}

private lemma coeffEq_70 (p q : MvPolynomial (Fin r) R) (μ : Fin r →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  simp

private lemma mvPolyEqZero_18 (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
  simp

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

private lemma mvPolyIsHomog_17 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j - C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).sub (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma mvPolyIsHomog_26 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j + C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).add (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma aevalEqP (i₁ : Fin r) (a : Fin r → R) (ha : a i₁ = 0)
    (p : MvPolynomial (Fin r) R) :
    aeval (fun j => X j - C (a j) * X i₁) (aeval (fun j => X j + C (a j) * X i₁) p) = p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  conv_rhs => rw [← aeval_X_left_apply p]
  refine congrArg (fun f => aeval f p) (funext fun j => ?_)
  simp [ha]

private def mvPolyAux_648 (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) : MvPolynomial (Fin r) R :=
  ∑ μ ∈ g.support.filter (fun μ => μ.degree < m), monomial μ (f (g.coeff μ))

private lemma mvPolyEqSupport_12 (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) (ν : Fin r →₀ ℕ) :
    (mvPolyAux_648 g m f).coeff ν = if ν ∈ g.support.filter (fun μ => μ.degree < m) then f (g.coeff ν)
      else 0 := by
  rw [mvPolyAux_648, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']

private lemma mvPolyLtM (g : MvPolynomial (Fin r) R) {m : ℕ} (hm : 0 < m)
    (f : R → R) : (mvPolyAux_648 g m f).totalDegree < m := by
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff hm).mpr fun μ hμ => ?_
  exact lt_of_le_of_lt (totalDegree_monomial_le _ _) (Finset.mem_filter.mp hμ).2

end ExpSr

section primeAlgNumbers
variable {F : Type} [Field F] [NumberField F]
open mixedEmbedding

private lemma valuePos_38 : 0 < finrankExp F := by
  unfold finrankExp
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

private lemma houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x, house, ← canonicalEmbedding.apply_at]
  exact norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private lemma houseLeR (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

/-- 构造满足维数条件的 t。 -/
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

private lemma logBound_52 {γ : 𝓞 F} {β : ℝ} (hβ : finrankExp F * house (γ : F) ≤ Real.exp β)
    (w : InfinitePlace F) : finrankExp F * w (γ : F) ≤ Real.exp β :=
  (mul_le_mul_of_nonneg_left (houseBound w _) valuePos_38.le).trans hβ

private lemma qEqNatDegree (γ : 𝓞 F) (hγ : γ ≠ 0) {β : ℝ}
    (hβ : finrankExp F * house (γ : F) ≤ Real.exp β) (c : 𝓞 F) :
    ∃ t : 𝓞 F, house ((c + γ * t : 𝓞 F) : F) ≤ Real.exp β := by
  obtain ⟨t, ht⟩ := genEqEval γ hγ c 0
  refine ⟨t, houseLeR _ fun w => ?_⟩
  have h := ht w
  rw [zero_sub, normAtPlace_neg, normAtPlace_apply] at h
  exact h.trans (logBound_52 hβ w)

/-- 选取 t 使 Real.exp A ≤ w ((c + γ * t : 𝓞 F) : F)。 -/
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

end primeAlgNumbers

/-- 用反证法证明条件 NumFieldMvPolyCond_44。 -/
theorem arithmeticAllDegreesForm_52 : NumFieldMvPolyCond_44 := by
  intro F _ _ r m s i₁ i₂ γ β A hm hNeA hγ mat954 hlinAux hβ hSubringMembership_2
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
  have hg2 : ∀ i, DegreeCoeffCond 2 (g i) 0 := fun i => aevalAux_18 L' (mvPolyIsHomog_26 i₁ a) (hq2Aux i)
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
  have hOneBd24 : a i₁ = 0 ∧ h i₁ = 0 := ⟨ha₁, by simp [h]⟩
  refine ⟨{ a := a
            h := h
            first := hOneBd24
            leSupMemUnivLe := ?_
            hExpBound_3 := ?_
            hTotalDegreeLtM := ?_
            h_le := ?_
            rel := ?_ }⟩
  · intro i hi2Aux
    by_cases hi1 : i = i₁
    · subst hi1
      rw [ha₁]
      simp [house, (Real.exp_pos β).le]
    · rw [hai i hi1]
      simp only [t, hi2Aux, ite_false]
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
    obtain ⟨P', hP'⟩ := mat954 (-(C (t i) * X i₁) - aeval L (U i))
    refine ⟨P₀ i + P', ?_⟩
    have hDL := aevalAux_18 L (mvPolyIsHomog_17 i₁ a) (hD i hi)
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

theorem arithmeticAllDegreesForm_33 : NumFieldMvPolyCond_44 := arithmeticAllDegreesForm_52

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def idealMvPoly_11 (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  { carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  , add_mem' := by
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

private lemma coeffEqZero_59 {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ idealMvPoly_11 R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma subIff_26 {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    DegreeCoeffCond m p q ↔ p - q ∈ idealMvPoly_11 R r m := by
  simp only [DegreeCoeffCond, coeffEqZero_59, coeff_sub, sub_eq_zero]

private lemma ltOfLtOfLeLe_2 {k l : ℕ} (existsDenCast : k ≤ l) : idealMvPoly_11 R r l ≤ idealMvPoly_11 R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ existsDenCast)

private lemma pMembership_12 (p : MvPolynomial (Fin r) R) : p ∈ idealMvPoly_11 R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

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

private lemma mvPolyMembership_42 (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ idealMvPoly_11 R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma constantCoeffEqZero_4 {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPoly_11 R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma powMemMul_13 {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPoly_11 R r k)
    (n : ℕ) : p ^ n ∈ idealMvPoly_11 R r (n * k) := by
  induction n with
  | zero => simpa using pMembership_12 (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mulMemAdd_18 ih hp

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

private lemma bindMembership_4 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ idealMvPoly_11 R r k) : bind₁ A p ∈ idealMvPoly_11 R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (ltOfLtOfLeLe_2 ?_ (prodMemSum_14 hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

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

private lemma prodMemSum_12 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modA : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2)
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
    have h1 := powMemAdd_4 (hA j) (mvPolyMembership_42 j) (modA j) (d j)
    have h2 := powMemMul_13 (mvPolyMembership_42 (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 h1 (prodMemSum_14 hA s d)))
      (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 h2 ih)) <;> omega

private lemma bindMemAdd {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modA : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPoly_11 R r k) :
    bind₁ A p - p ∈ idealMvPoly_11 R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (ltOfLtOfLeLe_2 ?_ (prodMemSum_12 hA modA _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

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

private def polyMvP2 (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma bindEq_4 (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    polyMvP2 A p = p - bind₁ A p := rfl

private lemma powMemAdd_3 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modA : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPoly_11 R r k) (n : ℕ) :
    (polyMvP2 A ^ n) p ∈ idealMvPoly_11 R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, bindEq_4, ← neg_sub, ← add_assoc]
    exact neg_mem (bindMemAdd hA modA ih)

private def mvPolyAux_174 (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, polyMvP2 A ^ n) (X i)

private lemma mvPolyMembership_30 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modA : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) (m : ℕ)
    (i : Fin r) : mvPolyAux_174 A m i ∈ idealMvPoly_11 R r 1 := by
  rw [mvPolyAux_174, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    ltOfLtOfLeLe_2 (by omega) (powMemAdd_3 hA modA (mvPolyMembership_42 i) n)

private lemma bindMembership_2 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modA : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (mvPolyAux_174 A m i) - X i ∈ idealMvPoly_11 R r m := by
  have key := mul_neg_geom_sum (polyMvP2 A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - polyMvP2 A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [mvPolyAux_174, h, sub_sub_cancel_left]
  simpa using neg_mem (powMemAdd_3 hA modA (pMembership_12 (X i)) m)

private lemma bindMembership_3 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modA : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (mvPolyAux_174 A m) y) - y ∈ idealMvPoly_11 R r m := by
  have h := bindMemI (A := fun i => bind₁ A (mvPolyAux_174 A m i)) (B := X)
    (bindMembership_2 hA modA m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma xMembership_30 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modA : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) {m : ℕ}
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
      (bindMemAdd hA modA (ih (by omega)))

private lemma bindMembership_5 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPoly_11 R r 1) (modA : ∀ j, A j - X j ∈ idealMvPoly_11 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (mvPolyAux_174 A m) (bind₁ A y) - y ∈ idealMvPoly_11 R r m := by
  refine xMembership_30 hA modA ?_
  rw [map_sub]
  exact bindMembership_3 hA modA m (bind₁ A y)

private def mvPDvdEval (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma bindEq_5 {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (mvPDvdEval i₁ a) (bind₁ (mvPDvdEval i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (mvPDvdEval i₁ a) (mvPDvdEval i₁ (-a) i)) = X := by
    funext i
    simp only [mvPDvdEval, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma idealSubMemMem (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    mvPDvdEval i₁ a j ∈ idealMvPoly_11 R r 1 :=
  Ideal.sub_mem _ (mvPolyMembership_42 j) (Ideal.mul_mem_left _ _ (mvPolyMembership_42 i₁))

private lemma aevalEqBind (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (mvPolyAux_120 i₁ a h) η = bind₁ (mvPDvdEval i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

/-- 借助整数运算证明条件 MvPolyMvPolyCond_2。 -/
theorem mvPolySubIff : MvPolyMvPolyCond_2 := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ idealMvPoly_11 R r 2 := fun i => by simpa using subIff_26.1 (hh i)
  have hDerivEq : ∀ i, F i - X i ∈ idealMvPoly_11 R r 2 := fun i => by simpa [hF] using h2 i
  have hF1Aux : ∀ i, F i ∈ idealMvPoly_11 R r 1 := fun i =>
    Ideal.add_mem _ (mvPolyMembership_42 i) (ltOfLtOfLeLe_2 (by omega) (h2 i))
  have hΨ := mvPolyMembership_30 hF1Aux hDerivEq m
  refine ⟨fun i => bind₁ (mvPolyAux_174 F m) (mvPDvdEval i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact constantCoeffEqZero_4 (bindMembership_4 hΨ (idealSubMemMem i₁ (-a) i))
  · exact constantCoeffEqZero_4 (bindMembership_4 (idealSubMemMem i₁ a) (hF1Aux i))
  · have e := bindEq_5 (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [subIff_26, aevalEqBind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact bindMembership_5 hF1Aux hDerivEq m η
  · have key := bindMembership_4 (idealSubMemMem i₁ a)
      (bindMembership_3 hF1Aux hDerivEq m (bind₁ (mvPDvdEval i₁ (-a)) η))
    rw [map_sub, bindEq_5 ha] at key
    rw [subIff_26, aevalEqBind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end Arithmetic.AllDegreesForm

end
end

/- P.M22257 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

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

/-- 逐步推得维数的比较关系。 -/
private theorem finrankLeExp_5 {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hP : IsPresentation s ℓ Λ) (hr : 0 < r) :
    8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ ∧ expLog F ≤ Real.exp Λ ∧
      expLog F * Real.exp (logRootDiscr F) ≤ Real.exp Λ ∧ Real.exp ℓ ≤ Real.exp Λ ∧
      Real.exp r ≤ Real.exp Λ := by
  obtain ⟨hValueNonneg_25, hMulBound_27, hsize⟩ := hP.size
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ logRootDiscr F := div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _)
  have hELeL : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp hL
  have hS : 1 ≤ expLog F := Real.one_le_exp (by positivity)
  have torsionPoints_2 : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have hd2Impl : 1 ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd1Aux
  have hc : 0 < 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) := by positivity
  have hmainA : 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) *
      Real.exp (logRootDiscr F) * expLog F * Real.exp r ≤ Real.exp Λ := by
    have h := Real.exp_le_exp.2 hsize
    rwa [Real.exp_add, Real.exp_add, logAux_4, Real.exp_add, finrankExp, Real.exp_log hc,
      Real.exp_log (by linarith)] at h
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F) :=
    one_le_mul_of_one_le_of_one_le hd2Impl hELeL
  have hBallMembership : 1 ≤ Real.exp (logRootDiscr F) * expLog F := one_le_mul_of_one_le_of_one_le hELeL hS
  have hSLImpl : expLog F * Real.exp (logRootDiscr F) ≤ Real.exp Λ := by
    calc expLog F * Real.exp (logRootDiscr F)
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) * Real.exp r) *
          (expLog F * Real.exp (logRootDiscr F)) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := hmainA
  refine ⟨?_, ?_, hSLImpl, Real.exp_le_exp.2 (by nlinarith), ?_⟩
  · calc 8 * (finrank ℚ F : ℝ) ^ 2
        ≤ (6 * (Real.exp (logRootDiscr F) * (Real.exp (logRootDiscr F) * expLog F)) *
          Real.exp r) * (finrank ℚ F : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : 1 ≤ Real.exp (logRootDiscr F) * (Real.exp (logRootDiscr F) * expLog F) :=
            one_le_mul_of_one_le_of_one_le hELeL hBallMembership
          nlinarith
      _ = _ := by ring
      _ ≤ _ := hmainA
  · nlinarith
  · calc Real.exp r
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) *
          (Real.exp (logRootDiscr F) * expLog F)) * Real.exp r :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := hmainA

/-- 利用外延性证明条件 ArithAllDegreesFormCond_62。 -/
theorem hdiffPos : ArithAllDegreesFormCond_62 := by
  intro hT hJA hA hN hV F _ _ r s ℓ Λ δ hP hδ hPowEqLeSelfPow_2 i
  obtain ⟨ω, hω⟩ := finrankFinrankPos_4 F
  obtain ⟨ω', -, hsum, hmul, hHdiff_2, hdiff⟩ := hT F ω hω
  choose z hz using hdiff δ hδ
  obtain ⟨hPowEq_128, hESImpl, hSLImpl, hPosAux, hMulEqJ⟩ := finrankLeExp_5 hP i.pos
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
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
  have hSubmodEq_3 : (finrank ℚ F : ℝ) ≤ E := by nlinarith
  have hE2Aux : Real.exp (2 * Λ) = E ^ 2 := by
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
  have hLogHeightEqBy_3 : ∀ j, house ((ω j : 𝓞 F) : F) ≤ E := fun j => (hω.normLeHeight j).trans hSLImpl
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
      _ ≤ E * (E * E) := mul_le_mul hESImpl hh (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 3 := by ring
  have hPowEqMono_13 : ∀ j, DegreeOfCoeffCond ℓ 1 (Ω j) (E ^ 3) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [hE2Aux]
      have := mul_le_mul hPowEq_128 (hLogHeightEqBy_3 j) (house_nonneg _) (by positivity)
      have : 2 * E ^ 2 ≤ E ^ 3 := hstepA 2 2 (by linarith)
      linarith) (mvPowerSeriesPderiv j)
  have frameAux_5 : ∀ j, DegreeOfCoeffCond ℓ 1 (laurentSeries j) (E ^ 4) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [hE2Aux]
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
      exact hstepA _ 6 hSubmodEq_3) (sumMemCard_4 hA Finset.univ _ fun k _ =>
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
  exact (hstepA _ 14 hSubmodEq_3).trans (pow_le_pow_right₀ hE1 (by norm_num))

end Arithmetic.AllDegreesForm

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial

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

private theorem constantCoeffEqAeval_2 {σ R : Type*} [CommRing R] (s : σ → R)
    (P : MvPolynomial σ ℤ) : constantCoeff (aeval (fun i => C (s i) + X i) P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- 分情况证明条件 NumFieldMvPolyCond_78。 -/
theorem mvPolyMvPoly_4 : NumFieldMvPolyCond_78 := by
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

theorem arithmeticAllDegreesForm_21 : NumFieldMvPolyCond_78 := mvPolyMvPoly_4

end Arithmetic.AllDegreesForm

end

noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial

private lemma mvPolyAux_334 {r : ℕ} (ℓ : ℝ) (k : ℕ) :
    DegreeOfCoeffCond ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 := by
  refine ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩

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

private lemma degreeOfCMulLeCoeffCMul {r : ℕ} {ℓ B : ℝ} {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (n : ℤ)
    (hP : DegreeOfCoeffCond ℓ k P B) : DegreeOfCoeffCond ℓ k (C n * P) (|(n : ℝ)| * B) := by
  refine ⟨fun i => (degreeOf_C_mul_le P i n).trans (hP.1 i), fun μ => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.2 μ) (abs_nonneg _)

private lemma arithmeticAllDegreesForm_43 {r : ℕ} {ℓ B B' : ℝ} {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hk : k ≤ k') (hB : B ≤ B') (hP : DegreeOfCoeffCond ℓ k P B) : DegreeOfCoeffCond ℓ k' P B' :=
  ⟨fun i => (hP.1 i).trans hk, fun μ => (hP.2 μ).trans hB⟩

theorem mvPolyAux_652 : MvPolyExpCond_3 := fun _ _ _ ℓ _ _ =>
  ⟨mvPolyAux_334 ℓ _, mvPolyExp_3 ℓ, fun _ _ hP hQ => bAux hP hQ,
    fun _ n hP => degreeOfCMulLeCoeffCMul n hP, fun _ hk hB hP => arithmeticAllDegreesForm_43 hk hB hP⟩

theorem mvPolyAux_293 : MvPolyExpCond_3 := mvPolyAux_652

end Arithmetic.AllDegreesForm

end

namespace Arithmetic.AllDegreesForm
open Polynomial

/-- 由双向不等式得到 A[X], Ideal.span (Set.range g) = N。 -/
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

theorem arithmeticAllDegreesForm_26 : IdealMvPolyCond_19 :=
  fun r M _ hM _ _ => mvPolyEqM r M hM

end Arithmetic.AllDegreesForm
end

/- P.M02773 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial

private def SuccH {R : Type} [CommRing R] (m : Ideal R) (d : ℕ) (x y : R) : Prop :=
  y ∈ m ^ d ∧ x - y ∈ m ^ (d + 1)

private theorem SuccH.mul {R : Type} [CommRing R] {m : Ideal R} {d e : ℕ} {x y x' y' : R}
    (h : SuccH m d x y) (h' : SuccH m e x' y') : SuccH m (d + e) (x * x') (y * y') := by
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul h.1 h'.1, ?_⟩
  have hx : x ∈ m ^ d := by
    have := Ideal.add_mem _ h.1 (Ideal.pow_le_pow_right (Nat.le_succ d) h.2)
    rwa [add_sub_cancel] at this
  have e1 : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have := Ideal.mul_mem_mul hx h'.2
    rwa [← pow_add, show d + (e + 1) = d + e + 1 by omega] at this
  · have := Ideal.mul_mem_mul h.2 h'.1
    rwa [← pow_add, show d + 1 + e = d + e + 1 by omega] at this

private theorem SuccH.ackMem {R : Type} [CommRing R] (m : Ideal R) : SuccH m 0 (1 : R) 1 :=
  ⟨by simp, by simp⟩

private theorem SuccH.pow {R : Type} [CommRing R] {m : Ideal R} {d : ℕ} {x y : R}
    (h : SuccH m d x y) (k : ℕ) : SuccH m (d * k) (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using SuccH.ackMem m
  | succ k ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h

private theorem SuccH.inlMemInr {R ι : Type} [CommRing R] {m : Ideal R} (u : Finset ι) (d : ι → ℕ)
    (x y : ι → R) (h : ∀ i ∈ u, SuccH m (d i) (x i) (y i)) :
    SuccH m (∑ i ∈ u, d i) (∏ i ∈ u, x i) (∏ i ∈ u, y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using SuccH.ackMem m
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- 用反证法证明 x = 0 ∨ ∃ k, x = Finsupp.single k 1。 -/
private theorem xEqFinsupp {r : ℕ} (x : Fin r →₀ ℕ) (hx : x.degree < 2) :
    x = 0 ∨ ∃ k, x = Finsupp.single k 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
  refine ⟨k, ?_⟩
  have hkx : x k ≤ x.degree := Finsupp.le_degree k x
  have hk1Aux : x k = 1 := by simp at hk; omega
  ext j
  by_cases hj : j = k
  · subst hj; simp [hk1Aux]
  · rw [Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h.symm hj)]
    by_contra hNeA
    have : x j + x k ≤ x.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.add_le_sum (f := fun i => x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j) (Finset.mem_univ k) hj
      exact this
    omega

private theorem coeffEq_117 {r : ℕ} {R : Type} [CommRing R] (k : Fin r)
    (p q : MvPolynomial (Fin r) R) :
    (p * q).coeff (Finsupp.single k 1) =
      p.coeff 0 * q.coeff (Finsupp.single k 1) + p.coeff (Finsupp.single k 1) * q.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

private theorem mvP7 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (k : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) : k (aeval v P) = aeval (k ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section Expansion
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F)

private def mvPolyAux_461 : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
  (aeval fun i => C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) ℤ →ₐ[ℤ] _).toRingHom

private def mvPolyAux_480 : MvPolynomial (Fin r) ℤ →+* F :=
  (aeval fun i => ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] F).toRingHom

private def mvPolyAux_485 (g : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) F :=
  ∑ k, C ((mvPolyAux_461 s g).coeff (Finsupp.single k 1)) * X k

omit [NumberField F] in
private theorem mvPolyEqAlgebraMap_14 (P : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_461 s P = map (algebraMap (𝓞 F) F) (mvPolyAux_25 s P) := by
  rw [mvPolyAux_25, mvP7 (map (algebraMap (𝓞 F) F)) (fun i => C (s i) + X i) P]
  simp [mvPolyAux_461, Function.comp_def]

omit [NumberField F] in
private theorem mvPolyEq_237 (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_461 s P).coeff 0 = mvPolyAux_480 s P := by
  rw [← constantCoeff_eq]
  simp only [mvPolyAux_461, mvPolyAux_480, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (constantCoeff : MvPolynomial (Fin r) F →+* F)
      (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) P)
    = _ from mvP7 _ _ P]
  simp [Function.comp_def]

private theorem mvPolyIff_15 (P : MvPolynomial (Fin r) ℤ) :
    P ∈ evalEqZero_4 s ↔ mvPolyAux_480 s P = 0 := by
  rw [evalEqZero_4, RingHom.mem_ker]
  simp only [mvPolyAux_480, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (aeval fun i => ((s i : 𝓞 F) : F)) P = algebraMap (𝓞 F) F (aeval s P) from
    (mvP7 (algebraMap (𝓞 F) F) s P).symm]
  exact ⟨fun h => by rw [h, map_zero], fun h => IsFractionRing.injective (𝓞 F) F (by simpa using h)⟩

omit [NumberField F] in
private theorem mvPolyMemIdealOfVars {a : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hP : DegreeCoeffCond a (mvPolyAux_25 s P) 0) : mvPolyAux_461 s P ∈ idealOfVars (Fin r) F ^ a := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [mvPolyEqAlgebraMap_14, coeff_map, hP x hx]
  simp

private theorem mvPolyMemIdealOfVars_2 {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s ^ k) :
    mvPolyAux_461 s P ∈ idealOfVars (Fin r) F ^ k := by
  have hle : Ideal.map (mvPolyAux_461 s) (evalEqZero_4 s) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin r) F), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
    rw [hx0, mvPolyEq_237, ← mvPolyIff_15]
    exact hQ
  have := Ideal.mem_map_of_mem (mvPolyAux_461 s) hP
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle k this

private theorem idealOfVarsMvPoly {g : MvPolynomial (Fin r) ℤ} (hg : g ∈ evalEqZero_4 s) :
    SuccH (idealOfVars (Fin r) F) 1 (mvPolyAux_461 s g) (mvPolyAux_485 s g) := by
  classical
  constructor
  · rw [pow_one]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [mem_pow_idealOfVars_iff']
    intro x hx
    rcases xEqFinsupp x hx with rfl | ⟨k, rfl⟩
    · rw [coeff_sub, mvPolyEq_237, (mvPolyIff_15 s g).1 hg]
      simp [mvPolyAux_485, coeff_C_mul, coeff_X]
    · simp [mvPolyAux_485, coeff_C_mul, coeff_X, Finsupp.single_left_inj]

omit [NumberField F] in
private theorem idealOfVarsMvPoly_2 (c : MvPolynomial (Fin r) ℤ) :
    SuccH (idealOfVars (Fin r) F) 0 (mvPolyAux_461 s c) (C (mvPolyAux_480 s c)) := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, mem_pow_idealOfVars_iff']
  intro x hx
  have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
  rw [hx0, coeff_sub, mvPolyEq_237, coeff_zero_C, sub_self]

/-- 分情况证明与多元多项式有关的存在性结论。 -/
private theorem idealOfVarsEq {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) :
    ∃ σ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r) F,
      (∀ i, σ (X i) ∈ idealOfVars (Fin r) F) ∧ ∀ j, σ (mvPolyAux_485 s (f j)) = X j := by
  classical
  set c : F := mvPolyAux_480 s t * ((δ : 𝓞 F) : F) with submodAux_696
  have hc : c ≠ 0 := mul_ne_zero (fun h => ht ((mvPolyIff_15 s t).2 h)) (by simpa using hδ)
  have mulLeAdd : ∀ i, ∃ g : Fin r → MvPolynomial (Fin r) ℤ, ∀ k,
      ∑ j, mvPolyAux_480 s (g j) * (mvPolyAux_461 s (f j)).coeff (Finsupp.single k 1) =
        if i = k then c else 0 := by
    intro i
    obtain ⟨P, hP⟩ := hdiff i
    have hcoeff : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 →
        (mvPolyAux_461 s P).coeff μ = (C ((δ : 𝓞 F) : F) * X i : MvPolynomial (Fin r) F).coeff μ := by
      intro μ hμ
      rw [mvPolyEqAlgebraMap_14, coeff_map, hP μ hμ, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      split_ifs <;> simp
    have qParam5 : P ∈ evalEqZero_4 s := by
      rw [mvPolyIff_15, ← mvPolyEq_237, hcoeff 0 (by simp)]
      simp [coeff_C_mul, coeff_X]
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htf P qParam5)
    refine ⟨g, fun k => ?_⟩
    have h1 := congrArg (fun Q => (mvPolyAux_461 s Q).coeff (Finsupp.single k 1)) hg
    simp only [map_sum, map_mul, coeff_sum, coeffEq_117, mvPolyEq_237,
      (mvPolyIff_15 s _).1 (hf _), (mvPolyIff_15 s P).1 qParam5, mul_zero, add_zero] at h1
    rw [h1, hcoeff _ (by simp), coeff_C_mul, coeff_X]
    by_cases hik : i = k
    · subst hik; simp [submodAux_696, mul_comm]
    · have hNeA : Finsupp.single i 1 ≠ Finsupp.single k 1 :=
        fun h => hik (Finsupp.single_left_inj one_ne_zero |>.1 h)
      simp [hik, hNeA]
  choose g hg using mulLeAdd
  let B : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun j k => (mvPolyAux_461 s (f j)).coeff (Finsupp.single k 1)
  let H : Matrix (Fin r) (Fin r) F := Matrix.of fun i j => c⁻¹ * mvPolyAux_480 s (g i j)
  have independentAux_2 : H * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, H, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hg,
      Matrix.one_apply]
    split_ifs <;> simp [hc]
  have hCoeffBound : B * H = 1 := mul_eq_one_comm.1 independentAux_2
  refine ⟨aeval fun i => ∑ k, C (H i k) * X k, fun i => ?_, fun j => ?_⟩
  · rw [aeval_X]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · have hSumEq_32 : ∀ k, ∑ i, B j i * H i k = if j = k then 1 else 0 := fun k => by
      have := congrFun (congrFun hCoeffBound j) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [mvPolyAux_485, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc ∑ i, C (B j i) * ∑ k, C (H i k) * X k = ∑ k, C (∑ i, B j i * H i k) * X k := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = X j := by simp [hSumEq_32]

/-- 分情况证明 aeval f W ∈ evalEqZero_4 s ^ (n + 1)。 -/
private theorem aevalMemPow_2 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    (W : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ)) (hW : ∀ d, W.coeff d ≠ 0 → d.degree = n)
    (hWt : mvPolyAux_461 s (aeval f W) ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    aeval f W ∈ evalEqZero_4 s ^ (n + 1) := by
  classical
  obtain ⟨σ, locAux_67, hMatrixZModEqAdd⟩ := idealOfVarsEq s hδ hdiff hf ht htf
  set V : MvPolynomial (Fin r) F := map (mvPolyAux_480 s) W with aevalAppend
  have valuationAlgebraMap_5 : mvPolyAux_461 s (aeval f W) - aeval (mvPolyAux_485 s ∘ f) V ∈
      idealOfVars (Fin r) F ^ (n + 1) := by
    have e1 : mvPolyAux_461 s (aeval f W) =
        ∑ d ∈ W.support, mvPolyAux_461 s (W.coeff d) * ∏ i, mvPolyAux_461 s (f i) ^ d i := by
      rw [aeval_def, eval₂_comp_left, eval₂_eq']
      simp
    have e2 : aeval (mvPolyAux_485 s ∘ f) V =
        ∑ d ∈ W.support, C (mvPolyAux_480 s (W.coeff d)) * ∏ i, mvPolyAux_485 s (f i) ^ d i := by
      rw [aevalAppend, aeval_def, eval₂_map, eval₂_eq']
      simp
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hdegAux := hW d (mem_support_iff.1 hd)
    have h := (idealOfVarsMvPoly_2 s (W.coeff d)).mul (SuccH.inlMemInr Finset.univ d
      (fun i => mvPolyAux_461 s (f i) ^ d i) (fun i => mvPolyAux_485 s (f i) ^ d i)
      fun i _ => by simpa using (idealOfVarsMvPoly s (hf i)).pow (d i))
    rw [zero_add, ← Finsupp.degree_eq_sum, hdegAux] at h
    exact h.2
  have hV : aeval (mvPolyAux_485 s ∘ f) V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.sub_mem _ hWt valuationAlgebraMap_5
    rwa [sub_sub_cancel] at this
  have hTEq : σ (aeval (mvPolyAux_485 s ∘ f) V) = V := by
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [Function.comp_apply, hMatrixZModEqAdd]
    exact aeval_X_left_apply V
  have hPowEqOne_2 : Ideal.map σ (idealOfVars (Fin r) F) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact locAux_67 i
  have hMonotoneEqMono : V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.mem_map_of_mem σ hV
    rw [Ideal.map_pow, hTEq] at this
    exact Ideal.pow_right_mono hPowEqOne_2 _ this
  have hcoeff : ∀ d, W.coeff d ∈ evalEqZero_4 s := by
    intro d
    by_cases h0 : W.coeff d = 0
    · rw [h0]; exact Ideal.zero_mem _
    rw [mvPolyIff_15]
    have := (mem_pow_idealOfVars_iff' _ _).1 hMonotoneEqMono d (by rw [hW d h0]; omega)
    rwa [aevalAppend, coeff_map] at this
  rw [aeval_def, eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [pow_succ', Algebra.algebraMap_self, RingHom.id_apply]
  refine Ideal.mul_mem_mul (hcoeff d) ?_
  rw [← hW d (mem_support_iff.1 hd), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hf i) _

/-- 用反证法证明 t ^ n * P ∈ evalEqZero_4 s ^ (n + 1)。 -/
private theorem powMembership_29 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s ^ n)
    (hEvalGtElim : mvPolyAux_461 s P ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    t ^ n * P ∈ evalEqZero_4 s ^ (n + 1) := by
  classical
  let ψ : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ) →ₐ[MvPolynomial (Fin r) ℤ]
    MvPolynomial (Fin r) ℤ := aeval f
  have hK : Ideal.map ψ (idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ)) =
      Ideal.span (Set.range f) := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [ψ]
  have hKI : Ideal.span (Set.range f) ≤ evalEqZero_4 s := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf i
  have subIff_4 : t ^ n * P ∈ Ideal.span (Set.range f) ^ n := by
    have h1 : Ideal.span {t} * evalEqZero_4 s ≤ Ideal.span (Set.range f) :=
      Ideal.span_singleton_mul_le_iff.2 htf
    have h2 : t ^ n * P ∈ Ideal.span {t} ^ n * evalEqZero_4 s ^ n :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) hP
    rw [← mul_pow] at h2
    exact Ideal.pow_right_mono h1 n h2
  rw [← hK, ← Ideal.map_pow] at subIff_4
  have hsurj : Function.Surjective ψ := fun a => ⟨C a, by simp [ψ]⟩
  obtain ⟨W, hW, hWP⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 subIff_4
  set W' := homogeneousComponent n W with homogeneousComponentAux
  have hrestA : W - W' ∈ idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ) ^ (n + 1) := by
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_sub, homogeneousComponentAux, coeff_homogeneousComponent]
    split_ifs with h
    · exact sub_self _
    · rw [(mem_pow_idealOfVars_iff' _ _).1 hW x (by omega), sub_zero]
  have hPowEqBy_315 : ψ (W - W') ∈ evalEqZero_4 s ^ (n + 1) := by
    have := Ideal.mem_map_of_mem ψ hrestA
    rw [Ideal.map_pow, hK] at this
    exact Ideal.pow_right_mono hKI _ this
  have hNatDegreeEqPoly_2 : ∀ d, W'.coeff d ≠ 0 → d.degree = n := by
    intro d hd
    rw [homogeneousComponentAux, coeff_homogeneousComponent] at hd
    by_contra h
    exact hd (by simp [h])
  have hsplit : ψ W = ψ W' + ψ (W - W') := by rw [← map_add, add_sub_cancel]
  have hDifferentiableAtEq_6 : mvPolyAux_461 s (ψ W') ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have e : ψ W' = t ^ n * P - ψ (W - W') := by rw [← hWP, hsplit, add_sub_cancel_right]
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hEvalGtElim) (mvPolyMemIdealOfVars_2 s hPowEqBy_315)
  rw [← hWP, hsplit]
  exact Ideal.add_mem _ (aevalMemPow_2 s hδ hdiff hf ht htf n W' hNatDegreeEqPoly_2 hDifferentiableAtEq_6) hPowEqBy_315

end Expansion

/-- 用归纳法证明条件 ArithAllDegreesFormCond_27。 -/
theorem hsurjHdiff : ArithAllDegreesFormCond_27 := by
  intro monicAux_37 F _ _ r a s δ hδ hsurj hdiff P hP
  induction a generalizing P with
  | zero => simp
  | succ n ih =>
    have hSumMemRange : P ∈ evalEqZero_4 s ^ n := ih P fun μ hμ => hP μ (by omega)
    have hEvalGtElim := mvPolyMemIdealOfVars s hP
    by_contra hnot
    have hJA : (evalEqZero_4 s ^ (n + 1)).colon {P} ≠ ⊤ := by
      intro h
      have h1 : (1 : MvPolynomial (Fin r) ℤ) ∈ (evalEqZero_4 s ^ (n + 1)).colon {P} :=
        h ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hnot h1
    obtain ⟨M, hM, argumentAux_8⟩ := Ideal.exists_le_maximal _ hJA
    by_cases hIM : evalEqZero_4 s ≤ M
    · obtain ⟨f, hf, t, htMImpl, htf⟩ := monicAux_37 F r s M hsurj hM hIM
      have hmem := powMembership_29 s hδ hdiff hf (fun h => htMImpl (hIM h)) htf n hSumMemRange hEvalGtElim
      have : t ^ n ∈ M := argumentAux_8 (Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul]))
      exact htMImpl (hM.isPrime.mem_of_pow_mem n this)
    · obtain ⟨u, hu, huM⟩ := Set.not_subset.1 hIM
      have : u ^ (n + 1) ∈ (evalEqZero_4 s ^ (n + 1)).colon {P} :=
        Submodule.mem_colon_singleton.2
          (by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu _))
      exact huM (hM.isPrime.mem_of_pow_mem _ (argumentAux_8 this))

end Arithmetic.AllDegreesForm
end
end

/- P.M09889 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

private lemma phaseEqProd_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    phaseAux s ∅ J = ∏ i ∈ J, s i := by
  simp [phaseAux]

private def preimageInjective_2 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) : ℤ :=
  if (J.preimage f f.injective.injOn).map f = J then c (J.preimage f f.injective.injOn) else 0

private lemma preimageInjectiveEq {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin a)) : preimageInjective_2 f c (J.map f) = c J := by
  simp [preimageInjective_2, Finset.preimage_map]

private lemma preimageInjectiveEqZero {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) (hJA : ¬ ∃ J₀ : Finset (Fin a), J₀.map f = J) : preimageInjective_2 f c J = 0 := by
  unfold preimageInjective_2
  split_ifs with h
  · exact absurd ⟨_, h⟩ hJA
  · rfl

private lemma valueEq_29 {R : Type} [CommRing R] {a b : ℕ} (f : Fin a ↪ Fin b)
    (s : Fin b → R) (c : Finset (Fin a) → ℤ) : valueAux s (preimageInjective_2 f c) = valueAux (s ∘ f) c := by
  unfold valueAux
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map (Finset.mapEmbedding f).toEmbedding))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, preimageInjectiveEq,
      phaseEqProd_2, Finset.prod_map, Function.comp_apply]
  · intro J _ hJA
    rw [preimageInjectiveEqZero f c J, Int.cast_zero, zero_mul]
    rintro ⟨J₀, rfl⟩
    exact hJA (Finset.mem_map_of_mem _ (Finset.mem_univ J₀))

private lemma preimageInjective {a b : ℕ} (f : Fin a ↪ Fin b) {c : Finset (Fin a) → ℤ}
    {ℓ B : ℝ} (hB : 0 ≤ B) (h : ExpCard ℓ c B) : ExpCard ℓ (preimageInjective_2 f c) B := by
  intro J
  by_cases hJA : ∃ J₀ : Finset (Fin a), J₀.map f = J
  · obtain ⟨J₀, rfl⟩ := hJA
    rw [preimageInjectiveEq, Finset.card_map]
    exact h J₀
  · rw [preimageInjectiveEqZero f c J hJA]
    simpa using hB

private lemma expExpLeExp_2 {F : Type} [Field F] [NumberField F] {r : ℕ}
    {s : Fin r → 𝓞 F} {Λ Λ' : ℝ} (h : NumFieldLiftValueHouseData s Λ) (hΛ : Λ ≤ Λ') :
    NumFieldLiftValueHouseData s Λ' := by
  have he : Real.exp Λ ≤ Real.exp Λ' := Real.exp_le_exp.mpr hΛ
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc, hle⟩ := h.lift x
    refine ⟨c, hc, fun J => (hle J).trans ?_⟩
    have : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    gcongr
  · obtain ⟨c, hc, hle⟩ := h.opTgt x hx
    exact ⟨c, hc, fun J => (hle J).trans he⟩

private lemma ringOfIntegersCoeEqAlgebraMapEq {F : Type} [Field F] (u : ℤ) :
    ((u : 𝓞 F) : F) = (u : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast]

private lemma addEq_577 {F : Type} [Field F] (x : 𝓞 F) (u : ℤ) :
    ((x + u : 𝓞 F) : F) = (x : F) + u := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_intCast]

private def houseAux_2 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) : ℤ :=
  K + 1 + ⌈house (x : F)⌉

/-- 用线性估计证明 x + (houseAux_2 K x : 𝓞 F) ≠ u。 -/
private lemma houseNeU {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) (u : ℤ)
    (hu : |u| ≤ K) : x + (houseAux_2 K x : 𝓞 F) ≠ u := by
  intro h
  have hF : (x : F) = ((u - houseAux_2 K x : ℤ) : F) := by
    have := congrArg (fun y : 𝓞 F => (y : F)) h
    rw [addEq_577, ringOfIntegersCoeEqAlgebraMapEq] at this
    push_cast
    linear_combination this
  have hh := congrArg house hF
  rw [house_intCast] at hh
  have hc : house (x : F) ≤ (⌈house (x : F)⌉ : ℝ) := Int.le_ceil _
  have hu' : (u : ℝ) ≤ K := by
    have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
    linarith [le_abs_self (u : ℝ)]
  have habs : ((houseAux_2 K x : ℤ) : ℝ) - u ≤ |(u : ℝ) - houseAux_2 K x| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  push_cast at hh
  simp only [houseAux_2] at habs hh
  push_cast at habs hh
  linarith

private lemma houseHouseNonneg {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    |(houseAux_2 K x : ℝ)| ≤ house (x : F) + K + 2 := by
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hc0 : (0 : ℝ) ≤ ⌈house (x : F)⌉ := by exact_mod_cast Int.ceil_nonneg h0
  have hc1 : (⌈house (x : F)⌉ : ℝ) < house (x : F) + 1 := Int.ceil_lt_add_one _
  unfold houseAux_2
  push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith

private lemma houseBound_22 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    house (((x + (houseAux_2 K x : 𝓞 F) : 𝓞 F)) : F) ≤ 2 * house (x : F) + K + 2 := by
  have h := house_add_le (x : F) ((houseAux_2 K x : ℤ) : F)
  rw [house_intCast] at h
  have := houseHouseNonneg K x
  rw [addEq_577]
  push_cast at h
  linarith

private lemma addLeMul_30 {H X Y g : ℝ} (hH : H ≤ X) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hg : Real.exp 1 * X * Y ≤ g) : 2 * H + Y + 1 ≤ 2 * g := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY),
    mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ X * Y)]

private lemma valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma finrankBound_31 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)

private lemma oneBound_57 (F : Type) [Field F] [NumberField F] :
    1 ≤ logAux_4 F := by
  have hl := valueNonneg_11 F
  have hn := finrankBound_31 F
  have h6Aux : (6 : ℝ) ≤ 3 * finrankExp F := by
    unfold finrankExp
    nlinarith [Real.one_le_exp hl, mul_le_mul hn hn zero_le_one (by linarith)]
  have h1 : (1 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold logAux_4
  linarith [Real.log_le_log (by norm_num) h6Aux]

private lemma finrankLeExp_6 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ Real.exp (logAux_4 F) ∧
      finrankExp F ≤ Real.exp (logAux_4 F) := by
  have hl := valueNonneg_11 F
  have hn := finrankBound_31 F
  have hc : 0 < finrankExp F := by unfold finrankExp; positivity
  have he : Real.exp (logAux_4 F) = 3 * finrankExp F * Real.exp (logRootDiscr F) := by
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h1 := Real.one_le_exp hl
  have hcnAux : (finrank ℚ F : ℝ) ≤ finrankExp F := by
    unfold finrankExp
    nlinarith [mul_le_mul hn hn zero_le_one (by linarith)]
  constructor <;> nlinarith

private lemma logLeIndicatorEq (F : Type) [Field F] [NumberField F] :
    1 + Real.log (finrank ℚ F) ≤ indicator2 F := by
  have hn := finrankBound_31 F
  have hp : (finrank ℚ F : ℝ) ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (finrank ℚ F)
  have hl : Real.log (finrank ℚ F) ≤ Nat.clog 2 (finrank ℚ F) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hp
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h0 : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F) := Nat.cast_nonneg _
  unfold indicator2
  push_cast
  nlinarith

/-- 以 Real.exp (10 * indicator2 F * logAux_4 F) 为上界。 -/
private lemma indicatorEqLeExp (F : Type) [Field F] [NumberField F] :
    8 * indicator2 F * finrank ℚ F * finrankExp F ≤
      Real.exp (10 * indicator2 F * logAux_4 F) := by
  obtain ⟨hn, hc⟩ := finrankLeExp_6 F
  have hD := oneBound_57 F
  have hd : (2 : ℝ) ≤ indicator2 F := by
    have : 2 ≤ indicator2 F := Nat.le_add_left 2 _
    exact_mod_cast this
  have h8Aux : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have hdd : (indicator2 F : ℝ) ≤ Real.exp (indicator2 F * logAux_4 F) := by
    have := Real.add_one_le_exp ((indicator2 F : ℝ) * logAux_4 F)
    nlinarith
  calc 8 * (indicator2 F : ℝ) * finrank ℚ F * finrankExp F
      ≤ Real.exp 7 * Real.exp (indicator2 F * logAux_4 F) * Real.exp (logAux_4 F) *
          Real.exp (logAux_4 F) := by
        gcongr
        unfold finrankExp
        have := valueNonneg_11 F
        positivity
    _ = Real.exp (7 + indicator2 F * logAux_4 F + logAux_4 F + logAux_4 F) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (10 * indicator2 F * logAux_4 F) := by
        apply Real.exp_le_exp.mpr
        nlinarith

/-- 用多项式估计证明 1 + 200 * d * D + (L - D) ≤ 300 * d * L 等条件。 -/
private lemma addLeLam_2 {d D L : ℝ} (hd : 2 ≤ d) (hD : 1 ≤ D) (hDL : D ≤ L) :
    1 + 200 * d * D + (L - D) ≤ 300 * d * L ∧ 10 * d * D ≤ 300 * d * L ∧
      3 * D ≤ 200 * d * D ∧ 1 ≤ 300 * d * L ∧
      (300 * d * L + 2) * (9 * d) ≤ 10 ^ 5 * d ^ 2 * L ∧ 10 ^ 5 * d ^ 2 * D ≤ 10 ^ 5 * d ^ 2 * L ∧
      10 * (10 ^ 5 * d ^ 2 * L) + 5 ≤ 2 * 10 ^ 6 * d ^ 2 * L ∧
      D + 4 * d ^ 2 + 9 * d ≤ 2 * 10 ^ 6 * d ^ 2 * L := by
  have h1 : 2 ≤ d * D := by nlinarith
  have h3 : d * D ≤ d * L := mul_le_mul_of_nonneg_left hDL (by linarith)
  have h4 : 4 ≤ d ^ 2 := by nlinarith
  have h5 : d ≤ d ^ 2 := by nlinarith
  have h6Aux : d ^ 2 ≤ d ^ 2 * L := le_mul_of_one_le_right (by positivity) (by linarith)
  have h7 : d ^ 2 * D ≤ d ^ 2 * L := mul_le_mul_of_nonneg_left hDL (by positivity)
  have h8Aux : d ≤ d * L := le_mul_of_one_le_right (by linarith) (by linarith)
  have h9Aux : d ^ 2 * L = d * (d * L) := by ring
  have h10Aux : d * L ≤ d * (d * L) := le_mul_of_one_le_left (by linarith) (by linarith)
  have h11Aux : L ≤ d * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have h12 : D ≤ d * D := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith, by linarith,
    by linarith⟩
  nlinarith

/-- 逐点验证条件 ArithAllDegreesFormCond_24。 -/
theorem indicatorEqLeAddLeft : ArithAllDegreesFormCond_24 := by
  intro hNS hCF hSE F _ _ K θ hθ
  obtain ⟨r₀, s₀, hr₀, hs₀, hHouse_21⟩ := hNS F
  have hd2Impl : 2 ≤ indicator2 F := Nat.le_add_left 2 _
  have hd : (2 : ℝ) ≤ indicator2 F := by exact_mod_cast hd2Impl
  have hD := oneBound_57 F
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hK : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  set L : ℝ := logAux_4 F + Real.log ((K : ℝ) + 1) with hL
  have hL1Aux : 1 ≤ L := by linarith
  obtain ⟨oneLeNorm, hTuple, hHouse_14, hHouse_19, hHouse_20, hHouse_22, hHouse_24, hHouse_18⟩ :=
    addLeLam_2 (d := (indicator2 F : ℝ)) (D := logAux_4 F) (L := L) hd hD (by linarith)
  set A : ℝ := 300 * indicator2 F * L with hA
  set g : ℕ := ⌈Real.exp A⌉₊ with hg
  have hgA : Real.exp A ≤ g := Nat.le_ceil _
  have hExpEqCeilLtAddOne_3 : (g : ℝ) < Real.exp A + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hbig : Real.exp 1 * Real.exp (200 * indicator2 F * logAux_4 F) * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hgA
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (K : ℝ) + 1), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hX1 : 1 ≤ Real.exp (200 * indicator2 F * logAux_4 F) := Real.one_le_exp (by positivity)
  have he2Impl : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXY : 1 ≤ Real.exp (200 * indicator2 F * logAux_4 F) * ((K : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le hX1 hK1
  have he1 : Real.exp 1 ≤ g := by
    refine le_trans ?_ hbig
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos 1).le hXY
  have h2K : 2 * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hbig
    have hZModEqLinearCombination : 2 ≤ Real.exp 1 * Real.exp (200 * indicator2 F * logAux_4 F) := by
      have := mul_le_mul he2Impl hX1 zero_le_one (Real.exp_pos 1).le
      linarith
    exact mul_le_mul_of_nonneg_right hZModEqLinearCombination (by linarith)
  have hToNatEq : 2 * (K : ℝ) < g := by linarith
  have hg1 : (1 : ℝ) ≤ g := by linarith
  have hFieldTermLeMul : 8 * indicator2 F * finrank ℚ F * finrankExp F ≤ (g : ℝ) := by
    refine (indicatorEqLeExp F).trans (le_trans ?_ hgA)
    apply Real.exp_le_exp.mpr
    linarith
  obtain ⟨t, c, ht, hframe, finrankAux_23⟩ := hCF F g hFieldTermLeMul
  set ℓ : ℝ := Real.log (2 * (g : ℝ)) with hℓ
  have hExpEqExpLog_3 : Real.exp ℓ = 2 * g := Real.exp_log (by positivity)
  have hLogEqLeTrans : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hExpEqExpLeExp_3 : ℓ ≤ A + 2 := by
    rw [hℓ, Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hA2 : (2 : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le
    linarith
  let v₀ : Fin r₀ → ℤ := fun i => houseAux_2 K (s₀ i)
  let s' : Fin (r₀ + (indicator2 F + 1) + 1) → 𝓞 F :=
    Fin.append (Fin.append (fun i => s₀ i + (v₀ i : 𝓞 F)) t)
      (fun _ : Fin 1 => θ + (houseAux_2 K θ : 𝓞 F))
  let e₀ : Fin r₀ ↪ Fin (r₀ + (indicator2 F + 1) + 1) :=
    ⟨fun i => Fin.castAdd 1 (Fin.castAdd (indicator2 F + 1) i), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  let e₁ : Fin (indicator2 F + 1) ↪ Fin (r₀ + (indicator2 F + 1) + 1) :=
    ⟨fun j => Fin.castAdd 1 (Fin.natAdd r₀ j), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  have hs'₀ : ∀ i, s' (Fin.castAdd 1 (Fin.castAdd (indicator2 F + 1) i)) = s₀ i + (v₀ i : 𝓞 F) :=
    fun i => by simp only [s', Fin.append_left]
  have hCastAddEq : ∀ j, s' (Fin.castAdd 1 (Fin.natAdd r₀ j)) = t j := fun j => by
    simp only [s', Fin.append_left, Fin.append_right]
  have hNatAddEqHouse : s' (Fin.natAdd (r₀ + (indicator2 F + 1)) 0) = θ + (houseAux_2 K θ : 𝓞 F) := by
    simp [s', Fin.append_right]
  have hIcoMem : house ((θ : 𝓞 F) : F) ≤ Real.exp (200 * indicator2 F * logAux_4 F) :=
    hθ.trans (Real.exp_le_exp.mpr (by linarith))
  have hAddLeFoldl : ∀ x : 𝓞 F, house (x : F) ≤ Real.exp (200 * indicator2 F * logAux_4 F) →
      2 * house (x : F) + K + 2 ≤ 2 * g := fun x hx => by
    have := addLeMul_30 hx hX1 hK1 hbig
    linarith
  have logMax_18 : ∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ := by
    intro i
    rw [hExpEqExpLog_3]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact (houseBound_22 K (s₀ i)).trans (hAddLeFoldl _ (hs₀ i))
      · rw [hCastAddEq j]
        exact (ht j).1
    · rw [Subsingleton.elim j 0, hNatAddEqHouse]
      exact (houseBound_22 K θ).trans (hAddLeFoldl _ hIcoMem)
  set Λ₁ : ℝ := 10 ^ 5 * (indicator2 F : ℝ) ^ 2 * L with cardAux_133
  have hr' : ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) ≤ 9 * indicator2 F := by
    have : r₀ + (indicator2 F + 1) + 1 ≤ 9 * indicator2 F := by omega
    exact_mod_cast this
  have hMulBound_27 : ℓ * ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) ≤ Λ₁ := by
    have h0 : (0 : ℝ) ≤ ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ℓ * ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) ≤ (A + 2) * (9 * indicator2 F) := by
          gcongr
      _ ≤ Λ₁ := by rw [hA, cardAux_133]; exact hHouse_20
  have hHouse_9 : NumFieldLiftValueHouseData s₀ Λ₁ := expExpLeExp_2 hHouse_21 (by rw [cardAux_133]; exact hHouse_22)
  have hSysEq : NumFieldLiftValueHouseData s' (10 * Λ₁ + 5) :=
    hSE F r₀ _ s₀ s' e₀ v₀ Λ₁ ℓ hHouse_9 (fun i => hs'₀ i) hLogEqLeTrans hMulBound_27
      (fun i => by
        rw [hExpEqExpLog_3]
        have := houseHouseNonneg K (s₀ i)
        have := hAddLeFoldl _ (hs₀ i)
        have := house_nonneg ((s₀ i : 𝓞 F) : F)
        simp only [v₀]
        linarith)
      logMax_18
  have hΛ : 10 * Λ₁ + 5 ≤ 2 * 10 ^ 6 * (indicator2 F : ℝ) ^ 2 * L := by rw [cardAux_133]; exact hHouse_24
  have hG : (0 : ℝ) < (2 * g) ^ indicator2 F * g := by positivity
  refine ⟨r₀ + (indicator2 F + 1) + 1, s', Fin.natAdd (r₀ + (indicator2 F + 1)) 0,
    Fin.castAdd 1 (Fin.natAdd r₀ 0), houseAux_2 K θ, ℓ, ?_, ?_, hNatAddEqHouse, ?_, ?_⟩
  · omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at h'
    omega
  · intro i u hu
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact houseNeU K (s₀ i) u hu
      · rw [hCastAddEq j]
        intro h
        obtain w : InfinitePlace F := Classical.arbitrary _
        have hw := (ht j).2 w
        have hu' : w ((t j : 𝓞 F) : F) = |(u : ℝ)| := by
          rw [h, ← InfinitePlace.norm_embedding_eq]
          simp
        have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
        rw [hu'] at hw
        linarith
    · rw [Subsingleton.elim j 0, hNatAddEqHouse]
      exact houseNeU K θ u hu
  · refine ⟨expExpLeExp_2 hSysEq hΛ, logMax_18, ⟨by linarith, ?_, ?_⟩, ?_⟩
    · linarith
    · have hb := logLeIndicatorEq F
      have hb0Aux : 0 ≤ 1 + Real.log (finrank ℚ F) := by
        linarith [Real.log_natCast_nonneg (finrank ℚ F)]
      have hsq : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (indicator2 F : ℝ) ^ 2 := by gcongr
      unfold expLog
      rw [Real.log_exp]
      linarith
    · refine ⟨fun i => preimageInjective_2 e₁ (c i), (2 * g) ^ indicator2 F * g, hG, ?_, fun i => ?_⟩
      · have : (fun i => valueAux s' (preimageInjective_2 e₁ (c i))) = fun i => valueAux t (c i) :=
          funext fun i => by rw [valueEq_29, show s' ∘ e₁ = t from funext hCastAddEq]
        rw [this]
        exact hframe
      · exact preimageInjective e₁ (by positivity) (finrankAux_23 i)

theorem arithmeticAllDegreesForm_22 : ArithAllDegreesFormCond_24 := indicatorEqLeAddLeft

end Arithmetic.AllDegreesForm
end
end

/- P.M66383 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial

variable {F : Type} [Field F] {r : ℕ}

private def finsuppSingle_29 (J : Finset (Fin r)) : Fin r →₀ ℕ := ∑ i ∈ J, Finsupp.single i 1

private def mvPolyAux_646 (J : Finset (Fin r)) : MvPolynomial (Fin r) ℤ := monomial (finsuppSingle_29 J) 1

private def mvPolyAux_618 : (Finset (Fin r) → ℤ) →ₗ[ℤ] MvPolynomial (Fin r) ℤ :=
  Fintype.linearCombination ℤ mvPolyAux_646

private theorem finsuppSingleEq_4 (J : Finset (Fin r)) (i : Fin r) :
    finsuppSingle_29 J i = if i ∈ J then 1 else 0 := by
  simp [finsuppSingle_29, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem injectiveFinsuppSingle : Function.Injective (finsuppSingle_29 (r := r)) := by
  intro J J' h
  ext i
  have := congrArg (· i) h
  simp only [finsuppSingleEq_4] at this
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp_all

private theorem finsuppSingleEqCard (J : Finset (Fin r)) : (finsuppSingle_29 J).degree = J.card := by
  simp [finsuppSingle_29, map_sum, Finsupp.degree_single]

private theorem mvPolyEq_308 (i : Fin r) : mvPolyAux_646 {i} = X i := by
  simp [mvPolyAux_646, finsuppSingle_29, X]

private theorem aevalEqProd_4 (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    aeval s (mvPolyAux_646 J) = ∏ i ∈ J, s i := by
  rw [mvPolyAux_646, finsuppSingle_29, monomial_sum_one, map_prod]
  simp [aeval_monomial]

private theorem aevalEqSum_9 (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    aeval s (mvPolyAux_618 c) = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [mvPolyAux_618, Fintype.linearCombination_apply, map_sum, aevalEqProd_4]

private theorem intgEqExp (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    valueAux s c = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [valueAux, phaseAux, zsmul_eq_mul]

private theorem monomialEqZero (c : Finset (Fin r) → ℤ) (J : Finset (Fin r)) :
    (mvPolyAux_618 c).coeff (finsuppSingle_29 J) = c J := by
  rw [mvPolyAux_618, Fintype.linearCombination_apply, coeff_sum]
  simp only [mvPolyAux_646, coeff_smul, coeff_monomial, smul_eq_mul, injectiveFinsuppSingle.eq_iff,
    mul_ite, mul_one, mul_zero]
  simp

private theorem mvPolyEqZero_40 (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ)
    (hμ : ∀ J, finsuppSingle_29 J ≠ μ) : (mvPolyAux_618 c).coeff μ = 0 := by
  rw [mvPolyAux_618, Fintype.linearCombination_apply, coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  simp only [mvPolyAux_646, coeff_smul, coeff_monomial, smul_eq_mul, hμ J, ↓reduceIte, mul_zero]

private theorem mvPolyCoeff_10 {ℓ B : ℝ} {c : Finset (Fin r) → ℤ} (hc : ExpCard ℓ c B)
    (hB : 0 ≤ B) (μ : Fin r →₀ ℕ) :
    |(((mvPolyAux_618 c).coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B := by
  by_cases h : ∃ J, finsuppSingle_29 J = μ
  · obtain ⟨J, rfl⟩ := h
    rw [monomialEqZero, finsuppSingleEqCard]
    exact hc J
  · push Not at h
    simp [mvPolyEqZero_40 c μ h, hB]

private def fieldEqRange (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (p : Finset (Fin r) × Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
  mvPolyAux_646 p.1 * mvPolyAux_646 p.2 - mvPolyAux_618 (σ ((∏ i ∈ p.1, s i) * ∏ i ∈ p.2, s i))

private theorem idealMembership_13 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (n : ℤ) (p : Finset (Fin r) × Finset (Fin r)) :
    n • fieldEqRange s σ p ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self p))

private theorem ringHomMemKerMem [NumberField F] (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvPolyAux_618 (σ x)) = x) (p : Finset (Fin r) × Finset (Fin r)) :
    fieldEqRange s σ p ∈ evalEqZero_4 s := by
  rw [evalEqZero_4, RingHom.mem_ker]
  simp [fieldEqRange, hσ, aevalEqProd_4]

/-- 构造满足理想条件的 c。 -/
private theorem mvPolyMemIdeal_9 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (P : MvPolynomial (Fin r) ℤ) :
    ∃ c, P - mvPolyAux_618 c ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  -- 对 P 作归纳，分别处理初始情形与归纳步骤。
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single ∅ a, ?_⟩
    have : mvPolyAux_618 (r := r) (Pi.single ∅ a) = C a := by
      simp [mvPolyAux_618, Fintype.linearCombination_apply_single, mvPolyAux_646, finsuppSingle_29,
        smul_eq_C_mul]
    rw [this, sub_self]
    exact zero_mem _
  | add P Q hP hQ =>
    obtain ⟨c, hc⟩ := hP
    obtain ⟨c', hc'⟩ := hQ
    refine ⟨c + c', ?_⟩
    rw [map_add]
    convert add_mem hc hc' using 1
    ring
  | mul_X P i hP =>
    obtain ⟨c, hc⟩ := hP
    refine ⟨σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k)), ?_⟩
    have key : mvPolyAux_618 c * X i -
        mvPolyAux_618 (σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        ∑ J, c J • fieldEqRange s σ (J, {i}) := by
      simp only [fieldEqRange, smul_sub, Finset.sum_sub_distrib, map_sum, map_zsmul,
        ← mvPolyEq_308, mvPolyAux_618, Fintype.linearCombination_apply, Finset.sum_mul,
        smul_mul_assoc]
    have : P * X i - mvPolyAux_618 (σ (∑ J, c J • ((∏ k ∈ J, s k) *
        ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        (P - mvPolyAux_618 c) * X i + ∑ J, c J • fieldEqRange s σ (J, {i}) := by
      rw [← key]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc)
      (Ideal.sum_mem _ fun J _ => idealMembership_13 s σ _ _)

private theorem mvPolyMemIdeal_3 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (c : Finset (Fin r) → ℤ) (hc : aeval s (mvPolyAux_618 c) = 0) :
    mvPolyAux_618 c ∈ Ideal.span (Set.range (fieldEqRange s σ)) := by
  have key : mvPolyAux_618 c = ∑ J, c J • fieldEqRange s σ (∅, J) := by
    have h0 : σ (∑ J, c J • ∏ i ∈ J, s i) = 0 := by
      rw [← aevalEqSum_9, hc, map_zero]
    have h1 : ∑ J, c J • mvPolyAux_618 (σ (∏ i ∈ J, s i)) =
        mvPolyAux_618 (σ (∑ J, c J • ∏ i ∈ J, s i)) := by
      simp only [map_sum, map_zsmul]
    have h2 : mvPolyAux_646 (r := r) ∅ = 1 := by simp [mvPolyAux_646, finsuppSingle_29]
    simp only [fieldEqRange, smul_sub, Finset.sum_sub_distrib, Finset.prod_empty, one_mul]
    rw [h1, h0, map_zero, sub_zero]
    simp only [h2, one_mul, mvPolyAux_618, Fintype.linearCombination_apply]
  rw [key]
  exact Ideal.sum_mem _ fun J _ => idealMembership_13 s σ _ _

private theorem idealEq_39 [NumberField F] (s : Fin r → 𝓞 F)
    (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvPolyAux_618 (σ x)) = x) :
    Ideal.span (Set.range (fieldEqRange s σ)) = evalEqZero_4 s := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun P hP => ?_
  · rintro _ ⟨p, rfl⟩
    exact ringHomMemKerMem s σ hσ p
  · obtain ⟨c, hc⟩ := mvPolyMemIdeal_9 s σ P
    have hrel : ∀ Q ∈ Ideal.span (Set.range (fieldEqRange s σ)), aeval s Q = 0 := fun Q hQ => by
      have := Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact ringHomMemKerMem s σ hσ p) hQ
      rwa [evalEqZero_4, RingHom.mem_ker] at this
    have hP' : aeval s P = 0 := by rwa [evalEqZero_4, RingHom.mem_ker] at hP
    have hmcImpl : aeval s (mvPolyAux_618 c) = 0 := by
      have := hrel _ hc
      rw [map_sub, hP', zero_sub, neg_eq_zero] at this
      exact this
    have := add_mem hc (mvPolyMemIdeal_3 s σ c hmcImpl)
    rwa [sub_add_cancel] at this

/-- 分情况证明关于指数函数的断言。 -/
private theorem mvPolyExp {ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (J J' : Finset (Fin r))
    {c : Finset (Fin r) → ℤ} (hc : ExpCard ℓ c B) :
    DegreeOfCoeffCond ℓ 2 (mvPolyAux_646 J * mvPolyAux_646 J' - mvPolyAux_618 c) (Real.exp (2 * ℓ * r) + B) := by
  have hprodA : mvPolyAux_646 J * mvPolyAux_646 J' = monomial (finsuppSingle_29 J + finsuppSingle_29 J') 1 := by
    simp [mvPolyAux_646]
  refine ⟨fun i => ?_, fun μ => ?_⟩
  · rw [degreeOf_le_iff]
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, coeff_sub, hprodA, coeff_monomial] at hμ
    by_cases h : finsuppSingle_29 J + finsuppSingle_29 J' = μ
    · subst h
      simp only [Finsupp.add_apply, finsuppSingleEq_4]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, zero_sub, neg_ne_zero] at hμ
      by_cases h' : ∃ K, finsuppSingle_29 K = μ
      · obtain ⟨K, rfl⟩ := h'
        rw [finsuppSingleEq_4]
        split_ifs <;> omega
      · push Not at h'
        exact absurd (mvPolyEqZero_40 c μ h') hμ
  · have hcard : ∀ K : Finset (Fin r), (K.card : ℝ) ≤ r := fun K => by
      exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
    have h1 : |(((monomial (finsuppSingle_29 J + finsuppSingle_29 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| *
        Real.exp (ℓ * μ.degree) ≤ Real.exp (2 * ℓ * r) := by
      rw [coeff_monomial]
      split_ifs with h
      · subst h
        rw [map_add, finsuppSingleEqCard, finsuppSingleEqCard]
        simp only [Int.cast_one, abs_one, one_mul, Real.exp_le_exp]
        push_cast
        nlinarith [hcard J, hcard J']
      · simp [Real.exp_pos, le_of_lt]
    rw [coeff_sub, hprodA, Int.cast_sub]
    calc _ ≤ (|(((monomial (finsuppSingle_29 J + finsuppSingle_29 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| +
          |(((mvPolyAux_618 c).coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
          gcongr
          exact abs_sub _ _
      _ = _ := add_mul _ _ _
      _ ≤ _ := add_le_add h1 (mvPolyCoeff_10 hc hB μ)

private theorem sumApply {ℓ A B : ℝ} {d : ℕ} (a : Fin d → ℤ) (L : Fin d → Finset (Fin r) → ℤ)
    (ha : ∀ i, |(a i : ℝ)| ≤ A) (hL : ∀ i, ExpCard ℓ (L i) B) (hA : 0 ≤ A) :
    ExpCard ℓ (∑ i, a i • L i) (d * (A * B)) := by
  intro J
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  calc _ ≤ (∑ i, |(a i : ℝ)| * |(L i J : ℝ)|) * Real.exp (ℓ * J.card) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ = ∑ i, |(a i : ℝ)| * (|(L i J : ℝ)| * Real.exp (ℓ * J.card)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _i : Fin d, A * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hL i J) (by positivity) hA
    _ = _ := by simp

private theorem houseLeExp_5 [NumberField F] {ℓ : ℝ} (s : Fin r → 𝓞 F)
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ)
    (J : Finset (Fin r)) : house (((∏ i ∈ J, s i : 𝓞 F)) : F) ≤ Real.exp (ℓ * J.card) := by
  induction J using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    calc _ ≤ house ((s a : 𝓞 F) : F) * house (((∏ i ∈ J, s i : 𝓞 F)) : F) := by
          push_cast
          exact house_mul_le _ _
      _ ≤ Real.exp ℓ * Real.exp (ℓ * J.card) :=
          mul_le_mul (hs a) ih (house_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem valueNonneg_48 [NumberField F] : 0 ≤ logRootDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

/-- 以 E ^ 8 为上界。 -/
private theorem sqrtBound_3 {d S R E H X : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hE : 6 * d ^ 2 * R ^ 2 * S ≤ E) (hH : H ≤ E ^ 2) (hClBallMem : 0 ≤ X) (hX : X ≤ E ^ 2) :
    H + d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E ^ 8 := by
  have hd2Impl : d ≤ d ^ 2 := by nlinarith
  have hR2Impl : R ≤ R ^ 2 := by nlinarith
  have hdSImpl : 0 ≤ d * S := by positivity
  have hM : 1 ≤ d ^ 2 * R ^ 2 * S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)) hS
  have hModularFormEqBy : 6 ≤ E := by nlinarith
  have h1 : d * S ≤ E / 6 := by
    have : d * S ≤ d ^ 2 * R ^ 2 * S := by
      have : d ≤ d ^ 2 * R ^ 2 := by nlinarith
      nlinarith
    linarith
  have h2 : 8 * d ^ 2 * (S * R) ≤ 2 * E := by
    have : d ^ 2 * S * R ≤ d ^ 2 * R ^ 2 * S := by
      have : 0 ≤ d ^ 2 * S := by positivity
      nlinarith
    nlinarith
  have h3 : d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E / 6 * E ^ 2 * (2 * E + E ^ 2) := by
    rw [← mul_assoc]
    gcongr
  have hE1 : 1 ≤ E := by linarith
  have memComplSingletonIff_5 : E ^ 2 ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have hPowEqPowLePowRight_2 : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have hPowEqPowLePowRight_12 : 2 * E ^ 5 ≤ E ^ 8 := by
    have : (2 : ℝ) ≤ E ^ 3 := by nlinarith
    calc 2 * E ^ 5 ≤ E ^ 3 * E ^ 5 := by gcongr
      _ = E ^ 8 := by ring
  nlinarith

/-- 逐点验证条件 ArithAllDegreesFormCond_25。 -/
theorem liftFinsuppAux_2 : ArithAllDegreesFormCond_25 := by
  intro _ lift F _ _ r s ℓ Λ hP
  obtain ⟨ω, hω⟩ := finrankFinrankPos_4 F
  choose L basisAux_18 primeFactorsAux_7 using fun i => lift F r s ℓ Λ hP (ω i)
  let σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ) := Finsupp.linearCombination ℤ L ∘ₗ ω.repr.toLinearMap
  have hσ : ∀ x, aeval s (mvPolyAux_618 (σ x)) = x := by
    intro x
    have h1 : ∀ i, aeval s (mvPolyAux_618 (L i)) = ω i := fun i => by
      rw [aevalEqSum_9, ← intgEqExp, basisAux_18]
    calc aeval s (mvPolyAux_618 (σ x)) = ((aeval s).toLinearMap ∘ₗ mvPolyAux_618)
          (Finsupp.linearCombination ℤ L (ω.repr x)) := rfl
      _ = Finsupp.linearCombination ℤ (((aeval s).toLinearMap ∘ₗ mvPolyAux_618) ∘ L) (ω.repr x) :=
          Finsupp.apply_linearCombination _ _ _ _
      _ = Finsupp.linearCombination ℤ ω (ω.repr x) := by
          congr 2
          funext i
          exact h1 i
      _ = x := ω.linearCombination_repr x
  have hcard : Fintype.card (Finset (Fin r) × Finset (Fin r)) = 4 ^ r := by
    simp [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fieldEqRange s σ ∘ e.symm, ?_, fun j => ?_⟩
  · rw [e.symm.surjective.range_comp]
    exact idealEq_39 s σ hσ
  obtain ⟨hℓ, hMulBound_27, hsize⟩ := hP.size
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := expLog F
  set R := Real.exp (logRootDiscr F)
  set E := Real.exp Λ
  have hd : 1 ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_exp valueNonneg_48
  have hE2Aux : Real.exp (2 * Λ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hPowEq_16 : Real.exp (8 * Λ) = E ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE : 6 * d ^ 2 * R ^ 2 * S ≤ E := by
    have h3 : Real.exp (logAux_4 F) = 6 * d ^ 2 * R ^ 2 := by
      rw [logAux_4, Real.exp_add, Real.exp_log (by unfold finrankExp; positivity),
        finrankExp]
      ring
    have := Real.exp_le_exp.2 hsize
    rw [Real.exp_add, Real.exp_add, h3, Real.exp_log (by positivity)] at this
    have hr : 1 ≤ Real.exp (r : ℝ) := Real.one_le_exp (by positivity)
    have : 0 ≤ 6 * d ^ 2 * R ^ 2 * S := by positivity
    nlinarith
  change DegreeOfCoeffCond ℓ 2 (fieldEqRange s σ (e.symm j)) _
  -- 用 p 代表上式，随后只需处理这个新变量。
  generalize e.symm j = p
  obtain ⟨J, J'⟩ := p
  set x : 𝓞 F := (∏ i ∈ J, s i) * ∏ i ∈ J', s i
  have hx : house ((x : 𝓞 F) : F) ≤ E ^ 2 := by
    have hcardA : ∀ K : Finset (Fin r), ℓ * K.card ≤ Λ := fun K => by
      have : (K.card : ℝ) ≤ r := by exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
      nlinarith
    calc house ((x : 𝓞 F) : F) ≤ house (((∏ i ∈ J, s i : 𝓞 F)) : F) *
          house (((∏ i ∈ J', s i : 𝓞 F)) : F) := by
          simp only [x]
          push_cast
          exact house_mul_le _ _
      _ ≤ E * E := mul_le_mul ((houseLeExp_5 s hP.normLeHeight J).trans (Real.exp_le_exp.2 (hcardA J)))
          ((houseLeExp_5 s hP.normLeHeight J').trans (Real.exp_le_exp.2 (hcardA J')))
          (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 2 := by ring
  have hOneLeAlgebraMap : σ x = ∑ i, ω.repr x i • L i := by
    simp [σ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hw : ExpCard ℓ (σ x) (d *
      ((S * house ((x : 𝓞 F) : F)) * (8 * d ^ 2 * (S * R) + E ^ 2))) := by
    rw [hOneLeAlgebraMap]
    refine sumApply _ _ (fun i => hω.hReprLeExpLog x i) (fun i K => (primeFactorsAux_7 i K).trans ?_)
      (mul_nonneg (by linarith) (house_nonneg _))
    rw [hE2Aux]
    gcongr
    exact hω.normLeHeight i
  have hB0 : 0 ≤ 8 * d ^ 2 * (S * R) + E ^ 2 :=
    (add_nonneg) (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  have aevalEqEvalEval := mvPolyExp hℓ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by linarith) (house_nonneg _)) hB0)) J J' hw
  change DegreeOfCoeffCond ℓ 2 (mvPolyAux_646 J * mvPolyAux_646 J' - mvPolyAux_618 (σ x)) _
  refine ⟨aevalEqEvalEval.1, fun μ => (aevalEqEvalEval.2 μ).trans ?_⟩
  rw [hPowEq_16]
  have hH : Real.exp (2 * ℓ * r) ≤ E ^ 2 := by
    rw [← hE2Aux, Real.exp_le_exp]
    linarith
  have := sqrtBound_3 hd hS hR hE hH (house_nonneg _) hx
  simpa [mul_assoc] using this

theorem liftFinsuppAux : ArithAllDegreesFormCond_25 := liftFinsuppAux_2

end Arithmetic.AllDegreesForm
end
end
