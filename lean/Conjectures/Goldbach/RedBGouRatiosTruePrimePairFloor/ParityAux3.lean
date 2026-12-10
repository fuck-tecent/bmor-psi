import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ParityAux2

/-!
Helpers for the PARITY family: bounds for `zetaQ`, its reciprocal and `Aq` to the right of 1,
uniform in `q`.
-/

namespace GouB2

/-- A Dirichlet series with coefficients bounded by 1 is bounded by `Σ n^(-σ₀)` on `Re s ≥ σ₀`. -/
lemma norm_LSeries_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (σ₀ : ℝ) (hσ : 1 < σ₀) (s : ℂ)
    (hs : σ₀ ≤ s.re) : ‖LSeries f s‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ₀) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ₀)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hle : ∀ n, ‖LSeries.term f s n‖ ≤ (n : ℝ) ^ (-σ₀) := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with h
    · positivity
    · have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      calc ‖f n‖ / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ s.re := by
            gcongr
            exact hf n
        _ = (n : ℝ) ^ (-s.re) := by rw [Real.rpow_neg (by linarith), one_div]
        _ ≤ (n : ℝ) ^ (-σ₀) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hs' : Summable (fun n => ‖LSeries.term f s n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hs'
    _ ≤ _ := hs'.tsum_le_tsum hle hsum

lemma norm_zeta_and_inv_le (σ₀ : ℝ) (hσ : 1 < σ₀) (s : ℂ) (hs : σ₀ ≤ s.re) :
    ‖riemannZeta s‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ₀) ∧
      ‖(riemannZeta s)⁻¹‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ₀) := by
  have hs1 : 1 < s.re := by linarith
  constructor
  · rw [← LSeries_one_eq_riemannZeta hs1]
    exact norm_LSeries_le 1 (fun n => by simp) σ₀ hσ s hs
  · have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs1
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1] at h
    rw [inv_eq_of_mul_eq_one_right h]
    refine norm_LSeries_le _ (fun n => ?_) σ₀ hσ s hs
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one

lemma local_factor_bounds (σ₀ : ℝ) (hσ : 1 < σ₀) (p : ℕ) (hp : p.Prime) (s : ℂ)
    (hs : σ₀ ≤ s.re) :
    ‖1 - (p : ℂ) ^ (-s)‖ ≤ Real.exp (2 * (p : ℝ) ^ (-σ₀)) ∧
      ‖(1 - (p : ℂ) ^ (-s))⁻¹‖ ≤ Real.exp (2 * (p : ℝ) ^ (-σ₀)) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hδ : ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-σ₀) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hhalf : (p : ℝ) ^ (-σ₀) ≤ 1 / 2 := by
    calc (p : ℝ) ^ (-σ₀) ≤ (p : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
      _ = 1 / 2 := by norm_num
  have hd0 : 0 ≤ (p : ℝ) ^ (-σ₀) := by positivity
  constructor
  · calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 2 * (p : ℝ) ^ (-σ₀) + 1 := by rw [norm_one]; linarith
      _ ≤ Real.exp (2 * (p : ℝ) ^ (-σ₀)) := Real.add_one_le_exp _
  · rw [norm_inv]
    have hlow : 1 - (p : ℝ) ^ (-σ₀) ≤ ‖1 - (p : ℂ) ^ (-s)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
      rw [norm_one] at this
      linarith
    calc ‖1 - (p : ℂ) ^ (-s)‖⁻¹ ≤ (1 - (p : ℝ) ^ (-σ₀))⁻¹ := inv_anti₀ (by linarith) hlow
      _ ≤ 2 * (p : ℝ) ^ (-σ₀) + 1 := by
          rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
          nlinarith [mul_nonneg hd0 (by linarith : (0 : ℝ) ≤ 1 - 2 * (p : ℝ) ^ (-σ₀))]
      _ ≤ Real.exp (2 * (p : ℝ) ^ (-σ₀)) := Real.add_one_le_exp _

lemma norm_prod_local_le (σ₀ : ℝ) (hσ : 1 < σ₀) (q : ℕ) (s : ℂ) (hs : σ₀ ≤ s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ Real.exp (2 * ∑' n : ℕ, (n : ℝ) ^ (-σ₀)) ∧
      ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))⁻¹‖ ≤
        Real.exp (2 * ∑' n : ℕ, (n : ℝ) ^ (-σ₀)) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ₀)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hfin : Real.exp (∑ p ∈ q.primeFactors, 2 * (p : ℝ) ^ (-σ₀)) ≤
      Real.exp (2 * ∑' n : ℕ, (n : ℝ) ^ (-σ₀)) := by
    apply Real.exp_le_exp.mpr
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun _ _ => by positivity)) (by norm_num)
  constructor
  · rw [norm_prod]
    calc ∏ p ∈ q.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖
        ≤ ∏ p ∈ q.primeFactors, Real.exp (2 * (p : ℝ) ^ (-σ₀)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp =>
            (local_factor_bounds σ₀ hσ p (Nat.prime_of_mem_primeFactors hp) s hs).1)
      _ = Real.exp (∑ p ∈ q.primeFactors, 2 * (p : ℝ) ^ (-σ₀)) := (Real.exp_sum _ _).symm
      _ ≤ _ := hfin
  · rw [norm_prod]
    calc ∏ p ∈ q.primeFactors, ‖(1 - (p : ℂ) ^ (-s))⁻¹‖
        ≤ ∏ p ∈ q.primeFactors, Real.exp (2 * (p : ℝ) ^ (-σ₀)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp =>
            (local_factor_bounds σ₀ hσ p (Nat.prime_of_mem_primeFactors hp) s hs).2)
      _ = Real.exp (∑ p ∈ q.primeFactors, 2 * (p : ℝ) ^ (-σ₀)) := (Real.exp_sum _ _).symm
      _ ≤ _ := hfin

/-- `zetaQ` and its reciprocal are bounded on `Re s ≥ σ₀ > 1`, uniformly in `q`. -/
lemma norm_zetaQ_le (σ₀ : ℝ) (hσ : 1 < σ₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q : ℕ) (s : ℂ), σ₀ ≤ s.re →
      ‖zetaQ q s‖ ≤ M ∧ ‖(zetaQ q s)⁻¹‖ ≤ M := by
  have hZ0 : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ₀) := tsum_nonneg (fun n => by positivity)
  refine ⟨(∑' n : ℕ, (n : ℝ) ^ (-σ₀) + 1) * Real.exp (2 * ∑' n : ℕ, (n : ℝ) ^ (-σ₀)),
    by positivity, ?_⟩
  intro q s hs
  obtain ⟨hz1, hz2⟩ := norm_zeta_and_inv_le σ₀ hσ s hs
  obtain ⟨hp1, hp2⟩ := norm_prod_local_le σ₀ hσ q s hs
  unfold zetaQ
  constructor
  · rw [norm_mul]
    exact mul_le_mul (by linarith) hp1 (norm_nonneg _) (by linarith)
  · rw [mul_inv, ← Finset.prod_inv_distrib, norm_mul]
    exact mul_le_mul (by linarith) hp2 (norm_nonneg _) (by linarith)

/-- The local factor of `Aq` is `1 + O(δ^2)`. -/
lemma aq_local (X A B : ℂ) (δ : ℝ) (hδ : δ ≤ 3 / 5) (hX : ‖X‖ ≤ δ) (hA : ‖A‖ ≤ δ)
    (hB : ‖B‖ ≤ δ) :
    ‖(1 - X) * (1 - A - B + X) / ((1 - A) * (1 - B)) - 1‖ ≤ 25 * δ ^ 2 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg X).trans hX
  have hA1 : 2 / 5 ≤ ‖1 - A‖ := by
    have := norm_sub_norm_le (1 : ℂ) A
    rw [norm_one] at this
    linarith
  have hB1 : 2 / 5 ≤ ‖1 - B‖ := by
    have := norm_sub_norm_le (1 : ℂ) B
    rw [norm_one] at this
    linarith
  have hA0 : 1 - A ≠ 0 := norm_pos_iff.mp (by linarith)
  have hB0 : 1 - B ≠ 0 := norm_pos_iff.mp (by linarith)
  have e : (1 - X) * (1 - A - B + X) / ((1 - A) * (1 - B)) - 1 =
      -((X - A) * (X - B)) / ((1 - A) * (1 - B)) := by
    field_simp
    ring
  rw [e, norm_div, norm_neg, norm_mul, norm_mul]
  have hXA : ‖X - A‖ ≤ 2 * δ := (norm_sub_le _ _).trans (by linarith)
  have hXB : ‖X - B‖ ≤ 2 * δ := (norm_sub_le _ _).trans (by linarith)
  rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have h1 : ‖X - A‖ * ‖X - B‖ ≤ (2 * δ) * (2 * δ) :=
    mul_le_mul hXA hXB (norm_nonneg _) (by positivity)
  have h2 : (2 / 5 : ℝ) * (2 / 5) ≤ ‖1 - A‖ * ‖1 - B‖ :=
    mul_le_mul hA1 hB1 (by norm_num) (norm_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 25 * δ ^ 2)
  nlinarith

lemma prime_rpow_neg_le (p : ℕ) (hp : p.Prime) : (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 5 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have h4 : ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 = ((p : ℝ) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0,
      show (-(3 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hp0, Real.rpow_natCast]
  have h8 : ((p : ℝ) ^ 3)⁻¹ ≤ 8⁻¹ := by
    apply inv_anti₀ (by norm_num)
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
  by_contra h
  rw [not_le] at h
  have h' := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
  rw [h4] at h'
  norm_num at h' h8
  linarith

/-- The local coefficient of `Aq` as a sequence indexed by all naturals. -/
noncomputable def aqTerm (q : ℕ) (a b c d : ℂ) (n : ℕ) : ℂ :=
  if Nat.Prime n ∧ ¬ n ∣ q then
    ((1 - (n : ℂ) ^ (-c - d)) * (1 - (n : ℂ) ^ (-a - d) - (n : ℂ) ^ (-b - c) + (n : ℂ) ^ (-c - d))) /
      ((1 - (n : ℂ) ^ (-a - d)) * (1 - (n : ℂ) ^ (-b - c))) - 1
  else 0

lemma Aq_eq_tprod (q : ℕ) (a b c d : ℂ) : Aq q a b c d = ∏' n : ℕ, (1 + aqTerm q a b c d n) := by
  unfold Aq aqTerm
  refine tprod_congr (fun n => ?_)
  split_ifs <;> ring

lemma norm_aqTerm_le (q : ℕ) (a b c d : ℂ) (h1 : 3 / 4 ≤ (c + d).re) (h2 : 3 / 4 ≤ (a + d).re)
    (h3 : 3 / 4 ≤ (b + c).re) (n : ℕ) :
    ‖aqTerm q a b c d n‖ ≤ 25 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  unfold aqTerm
  split_ifs with h
  · have hp := h.1
    have key : ∀ w : ℂ, 3 / 4 ≤ w.re → ‖(n : ℂ) ^ (-w)‖ ≤ (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
      intro w hw
      rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)
    have e1 : -c - d = -(c + d) := by ring
    have e2 : -a - d = -(a + d) := by ring
    have e3 : -b - c = -(b + c) := by ring
    have hloc := aq_local ((n : ℂ) ^ (-(c + d))) ((n : ℂ) ^ (-(a + d))) ((n : ℂ) ^ (-(b + c)))
      ((n : ℝ) ^ (-(3 / 4 : ℝ))) (prime_rpow_neg_le n hp) (key _ h1) (key _ h2) (key _ h3)
    have e : ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1
      norm_num
    rw [e] at hloc
    rw [e1, e2, e3]
    exact hloc
  · rw [norm_zero]
    positivity

lemma summable_aq_majorant : Summable (fun n : ℕ => 25 * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
  (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 25

/-- `Aq` is bounded when the three relevant sums have real part at least `3/4`. -/
lemma norm_Aq_le (q : ℕ) (a b c d : ℂ) (h1 : 3 / 4 ≤ (c + d).re) (h2 : 3 / 4 ≤ (a + d).re)
    (h3 : 3 / 4 ≤ (b + c).re) :
    ‖Aq q a b c d‖ ≤ Real.exp (∑' n : ℕ, 25 * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hle := norm_aqTerm_le q a b c d h1 h2 h3
  have hs : Summable (fun n => ‖aqTerm q a b c d n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle summable_aq_majorant
  rw [Aq_eq_tprod]
  exact (norm_tprod_one_add_le _ hs).trans
    (Real.exp_le_exp.mpr (hs.tsum_le_tsum hle summable_aq_majorant))

end GouB2
