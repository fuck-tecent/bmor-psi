import Conjectures.Goldbach.Anon16Fermat7p11.Part2Curves

noncomputable section
namespace F711.Descent
open Polynomial

/-- The valuation at 2 of the absolute norm. -/
def v (a : K) : ℤ := padicValRat 2 (Algebra.norm ℚ a)

theorem v_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    v (a*b) = v a + v b := by
  unfold v
  rw [map_mul, padicValRat.mul (Algebra.norm_ne_zero_iff.mpr ha)
    (Algebra.norm_ne_zero_iff.mpr hb)]

theorem v_pow (a : K) (n : ℕ) : v (a^n) = n * v a := by
  unfold v
  rw [map_pow, padicValRat.pow]

theorem v_nat (n : ℕ) : v (n : K) = 3 * padicValRat 2 (n : ℚ) := by
  unfold v
  rw [Algebra.norm_natCast, F711.degree, padicValRat.pow]
  norm_num

theorem v_int {a : K} (ha : IsIntegral ℤ a) : 0 ≤ v a := by
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ ha)
  unfold v
  rw [← hz, algebraMap_int_eq, Int.coe_castRingHom, padicValRat.of_int]
  exact Int.natCast_nonneg _

theorem v_unit {a b : K} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b)
    (h : a*b = 1) : v a = 0 := by
  have h' : a*b ≠ 0 := h ▸ one_ne_zero
  have he := v_mul (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')
  rw [h, show v 1 = 0 by simp [v]] at he
  linarith [v_int ha, v_int hb]

/-- Applies to all three binomials, without assuming integral coefficients. -/
theorem binomial {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : ¬ (11 : ℤ) ∣ v b - v a) :
    Irreducible (C a * X^11 - C b) := by
  have hu : IsUnit (C a) := (isUnit_iff_ne_zero.mpr ha).map C
  rw [show C a * X^11 - C b = C a * (X^11 - C (b/a)) by
    rw [mul_sub, ← map_mul, mul_div_cancel₀ b ha], irreducible_isUnit_mul hu]
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro x hx
  have he : a*x^11 = b := by rw [hx, mul_div_cancel₀ b ha]
  have hn : a*x^11 ≠ 0 := he ▸ hb
  have h := v_mul ha (right_ne_zero_of_mul hn)
  rw [he, v_pow] at h
  apply hv
  exact ⟨v x, by norm_num at h; linarith⟩

def uC : K := t^2 + 3*t + 2
def uD : K := 20*t^2 + 11*t - 45

theorem invC : uC * (-2*t^2+t+2) = 1 := by
  unfold uC
  linear_combination (-2*t-3)*cubic

theorem invD : uD * (t^2-4*t-2) = 1 := by
  unfold uD
  linear_combination (20*t-89)*cubic

private theorem v4 : v 4 = 6 := by
  have hv := v_nat 4
  norm_num at hv
  have h : padicValRat 2 2 = 1 := padicValRat.self (by decide : 1 < 2)
  rw [hv, show (4:ℚ) = 2^2 by norm_num, padicValRat.pow, h]
  norm_num

private theorem v_neg_one : v (-1) = 0 := by
  exact v_unit isIntegral_one.neg isIntegral_one.neg (by norm_num)

theorem c3_irreducible : Irreducible c3 := by
  have hu : uC ≠ 0 := left_ne_zero_of_mul (invC ▸ one_ne_zero :
      uC * (-2*t^2+t+2) ≠ 0)
  have hv : v uC = 0 := by
    apply v_unit _ _ invC
    · exact ((t_int.pow 2).add ((isIntegral_natCast 3).mul t_int)).add (isIntegral_natCast 2)
    · exact ((((isIntegral_natCast 2).neg.mul (t_int.pow 2))).add t_int).add (isIntegral_natCast 2)
  rw [show c3 = C (4*uC)*X^11 - C (-1) by simp [c3,uC,add_comm]]
  apply binomial (mul_ne_zero (by norm_num) hu) (by norm_num)
  rw [v_mul (by norm_num) hu, hv, v4, v_neg_one]
  decide

theorem d4_irreducible : Irreducible d4 := by
  have hu : uD ≠ 0 := left_ne_zero_of_mul (invD ▸ one_ne_zero :
      uD * (t^2-4*t-2) ≠ 0)
  have hv : v uD = 0 := by
    apply v_unit _ _ invD
    · exact (((isIntegral_natCast 20).mul (t_int.pow 2)).add
        ((isIntegral_natCast 11).mul t_int)).sub (isIntegral_natCast 45)
    · exact ((t_int.pow 2).sub ((isIntegral_natCast 4).mul t_int)).sub (isIntegral_natCast 2)
  rw [show d4 = -(C (4*uD)*X^11 - C 1) by simp [d4,uD], ← neg_one_mul, irreducible_isUnit_mul isUnit_one.neg]
  apply binomial (mul_ne_zero (by norm_num) hu) one_ne_zero
  rw [v_mul (by norm_num) hu, hv, v4, show v 1 = 0 by simp [v]]
  decide

theorem d0_irreducible : Irreducible d0 := by
  have he : (2*t+3)*(-4*t^2+2*t+5) = 7 := by linear_combination -8*cubic
  have hn : (2*t+3)*(-4*t^2+2*t+5) ≠ 0 := by rw [he]; norm_num
  have ha := left_ne_zero_of_mul hn
  have hv := v_mul ha (right_ne_zero_of_mul hn)
  have h7 : v 7 = 0 := by
    have h := v_nat 7
    norm_num at h
    have hh := padicValRat.of_nat (p := 2) (n := 7)
    rw [multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2:ℕ) ∣ 7)] at hh
    norm_num at hh
    rw [h, hh, mul_zero]
  rw [he, h7] at hv
  have hz : v (2*t+3) = 0 := by
    have h1 : IsIntegral ℤ (2*t+3) :=
      ((isIntegral_natCast 2).mul t_int).add (isIntegral_natCast 3)
    have h2 : IsIntegral ℤ (-4*t^2+2*t+5) :=
      (((isIntegral_natCast 4).neg.mul (t_int.pow 2)).add
        ((isIntegral_natCast 2).mul t_int)).add (isIntegral_natCast 5)
    linarith [v_int h1, v_int h2]
  have hc : v 196 = 6 := by
    rw [show (196:K) = 4*7^2 by norm_num, v_mul (by norm_num) (by norm_num),
      v4, v_pow, h7, mul_zero, add_zero]
  have hb := div_ne_zero (pow_ne_zero 2 ha) (by norm_num : (7:K) ≠ 0)
  have hm := v_mul hb (by norm_num : (7:K) ≠ 0)
  rw [div_mul_cancel₀ _ (by norm_num), v_pow, hz, h7] at hm
  unfold d0
  rw [show 4*t^2+12*t+9 = (2*t+3)^2 by ring]
  apply binomial (by norm_num) hb
  rw [hc]
  omega

theorem c3_degree : c3.natDegree = 11 := by
  have hu : uC ≠ 0 := left_ne_zero_of_mul (invC ▸ one_ne_zero :
      uC * (-2*t^2+t+2) ≠ 0)
  have h : (C (4*uC)*X^11).natDegree = 11 := by
    rw [natDegree_C_mul (mul_ne_zero (by norm_num) hu), natDegree_X_pow]
  exact (natDegree_add_eq_right_of_natDegree_lt
    (show (1 : K[X]).natDegree < (C (4*uC)*X^11).natDegree by rw [h]; simp)).trans h

abbrev L := AdjoinRoot c3

instance : Fact (Irreducible c3) := ⟨c3_irreducible⟩
instance : Module.Finite K L := (AdjoinRoot.powerBasis c3_irreducible.ne_zero).finite
instance : NumberField L := NumberField.of_module_finite K L

theorem relative_degree : Module.finrank K L = 11 :=
  (AdjoinRoot.powerBasis c3_irreducible.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim c3_irreducible.ne_zero).trans c3_degree)

theorem absolute_degree : Module.finrank ℚ L = 33 := by
  rw [← Module.finrank_mul_finrank ℚ K L, F711.degree, relative_degree]

open NumberField NumberField.InfinitePlace

theorem root_eq (φ : L →+* ℝ) :
    1 + (φ.comp (AdjoinRoot.of c3)) (4*uC) * φ (AdjoinRoot.root c3)^11 = 0 := by
  have h : AdjoinRoot.mk c3 (1 + C (4*uC) * X^11) = 0 := AdjoinRoot.mk_self
  rw [map_add, map_one, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X] at h
  have he := congrArg φ h
  rw [map_add, map_one, map_mul, map_pow, map_zero] at he
  exact he

theorem real_ext (φ ψ : L →+* ℝ)
    (h : φ.comp (AdjoinRoot.of c3) = ψ.comp (AdjoinRoot.of c3)) : φ = ψ := by
  apply AdjoinRoot.ringHom_ext h
  have hφ := root_eq φ
  rw [h] at hφ
  have hn : (ψ.comp (AdjoinRoot.of c3)) (4*uC) ≠ 0 := by
    intro e
    rw [e] at hφ
    norm_num at hφ
  apply (show Odd 11 by decide).pow_injective
  apply mul_left_cancel₀ hn
  linarith [root_eq ψ]

theorem real_places_bound : nrRealPlaces L ≤ 3 := by
  classical
  let r (w : {w : InfinitePlace L // IsReal w}) : K →+* ℂ :=
    (embedding w.val).comp (AdjoinRoot.of c3)
  have hi : Function.Injective r := by
    intro w z hw
    have he : embedding_of_isReal w.prop = embedding_of_isReal z.prop := by
      apply real_ext
      refine DFunLike.ext _ _ fun x => ?_
      apply Complex.ofReal_injective
      simp only [RingHom.comp_apply, embedding_of_isReal_apply]
      exact DFunLike.congr_fun hw x
    apply Subtype.ext
    apply embedding_injective
    refine DFunLike.ext _ _ fun x => ?_
    rw [← embedding_of_isReal_apply w.prop, ← embedding_of_isReal_apply z.prop, he]
  have h := Fintype.card_le_of_injective r hi
  rw [NumberField.Embeddings.card, F711.degree] at h
  exact h

theorem units_rank_bound : NumberField.Units.rank L ≤ 17 := by
  have h := card_add_two_mul_card_eq_rank L
  rw [absolute_degree] at h
  rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  have := real_places_bound
  omega

end F711.Descent
end
