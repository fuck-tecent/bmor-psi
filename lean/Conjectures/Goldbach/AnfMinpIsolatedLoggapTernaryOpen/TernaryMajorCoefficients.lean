import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.Projection
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryMajorArithmetic

open scoped BigOperators ArithmeticFunction.Moebius
open IsolatedGoldbachFourier

namespace IsolatedGoldbach.TernaryMajor



def numeratorLifts (q W : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range q).filter (fun a => q.Coprime a)) ×ˢ Finset.range W

@[simp] theorem numeratorLifts_card (q W : ℕ) : (numeratorLifts q W).card = q.totient * W := by
  rw [numeratorLifts, Finset.card_product, Finset.card_range, Nat.totient_eq_card_coprime]

def arcIndices (Q W : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Finset.Icc 1 Q).sigma (fun q => numeratorLifts q W)

def arcNumerator (i : Σ _ : ℕ, ℕ × ℕ) : ℕ := i.2.1 + i.1 * i.2.2

noncomputable def arcCenter (W : ℕ) (i : Σ _ : ℕ, ℕ × ℕ) : ℝ :=
  (arcNumerator i : ℝ) / (i.1 * W : ℕ)

theorem arcIndices_card_le (Q W : ℕ) : (arcIndices Q W).card ≤ W * Q ^ 2 := by
  rw [arcIndices, Finset.card_sigma]
  simp only [numeratorLifts_card]
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 Q, Q * W := by
      apply Finset.sum_le_sum
      intro q hq
      exact Nat.mul_le_mul_right W ((Nat.totient_le q).trans (Finset.mem_Icc.mp hq).2)
    _ = _ := by simp [pow_two, mul_comm, mul_left_comm]

theorem arcNumerator_coprime {Q W : ℕ} {i : Σ _ : ℕ, ℕ × ℕ} (hi : i ∈ arcIndices Q W) :
    (arcNumerator i).Coprime i.1 := by
  rw [arcNumerator, Nat.coprime_add_mul_left_left]
  exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hi).2).1).2.symm

theorem sum_arcIndices_eq_lifts {A : Type*} [AddCommMonoid A] (Q W : ℕ) (f : ℕ → ℕ → A) :
    (∑ i ∈ arcIndices Q W, f i.1 (arcNumerator i)) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => q.Coprime a),
        ∑ j ∈ Finset.range W, f q (a + q * j) := by
  rw [arcIndices, Finset.sum_sigma]
  simp only [numeratorLifts, arcNumerator, Finset.sum_product]

noncomputable def arcCoefficient (q W N a : ℕ) [NeZero W] (b₁ b₂ b₃ : (ZMod W)ˣ) : ℂ :=
  projectedCoeff q W a b₁ * projectedCoeff q W a b₂ * projectedCoeff q W a b₃ *
    phase (-(N : ℝ) * ((a : ℝ) / (q * W : ℕ)))

noncomputable def denominatorCoefficient (q W N : ℕ) [NeZero W] (b₁ b₂ b₃ : (ZMod W)ˣ) : ℂ :=
  ∑ ij ∈ numeratorLifts q W, arcCoefficient q W N (ij.1 + q * ij.2) b₁ b₂ b₃

private lemma projectedCoeff_zero_of_not_coprime (q W a : ℕ) [NeZero W] (b : ZMod W)
    (ha : a.Coprime q) (h : ¬q.Coprime W) : projectedCoeff q W a b = 0 := by
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (n := q.gcd W) h
  exact projectedCoeff_zero_of_common_prime q W a p b ha hp
    (hpg.trans (Nat.gcd_dvd_left q W)) (hpg.trans (Nat.gcd_dvd_right q W))

private lemma projectedCoeff_norm_of_coprime (q W a : ℕ) [NeZero W] (b : (ZMod W)ˣ)
    (ha : a.Coprime q) (hqW : q.Coprime W) (hsq : Squarefree q) :
    ‖projectedCoeff q W a b‖ = (1 : ℝ) / q.totient / W.totient := by
  rw [projectedCoeff_of_coprime q W a b ha hqW, norm_div, norm_mul, norm_div,
    Complex.norm_natCast, Complex.norm_natCast]
  have hchar (x : ZMod W) : ‖ZMod.stdAddChar x‖ = 1 := by
    rw [← ZMod.natCast_zmod_val x, ← phase_zmod_nat, norm_phase]
  rw [hchar, mul_one]
  obtain hμ | hμ := (ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
    (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq))
  all_goals simp only [hμ, Int.cast_one, Int.cast_neg, norm_one, norm_neg]

theorem projectedCoeff_norm_le (q W a : ℕ) [NeZero W] (b : (ZMod W)ˣ)
    (ha : a.Coprime q) : ‖projectedCoeff q W a b‖ ≤ (1 : ℝ) / W.totient := by
  by_cases hqW : q.Coprime W
  · by_cases hs : Squarefree q
    · rw [projectedCoeff_norm_of_coprime q W a b ha hqW hs]
      have hφ : (1 : ℝ) ≤ q.totient := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero))
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith : (0 : ℝ) < q.totient)).mpr
        (by simpa using hφ)) (by positivity)
    · rw [projectedCoeff_of_coprime q W a b ha hqW,
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
      simp
  · rw [projectedCoeff_zero_of_not_coprime q W a b ha hqW, norm_zero]
    positivity

private lemma denominatorCoefficient_zero {q W N : ℕ} [NeZero W] (b₁ b₂ b₃ : (ZMod W)ˣ)
    (h : ¬q.Coprime W ∨ ¬Squarefree q) : denominatorCoefficient q W N b₁ b₂ b₃ = 0 := by
  apply Finset.sum_eq_zero
  intro ij hij
  have ha : (ij.1 + q * ij.2).Coprime q := by
    rw [Nat.coprime_add_mul_left_left]
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hij).1).2.symm
  unfold arcCoefficient
  by_cases hqW : q.Coprime W
  · rw [projectedCoeff_of_coprime q W _ b₁ ha hqW,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree (h.resolve_left (not_not.mpr hqW))]
    simp
  · rw [projectedCoeff_zero_of_not_coprime q W _ b₁ ha hqW]
    simp

private lemma denominatorCoefficient_norm_le {q W N : ℕ} [NeZero W] (b₁ b₂ b₃ : (ZMod W)ˣ)
    (hqW : q.Coprime W) (hsq : Squarefree q) :
    ‖denominatorCoefficient q W N b₁ b₂ b₃‖ ≤
      ((W : ℝ) / (W.totient : ℝ) ^ 3) * (1 / (q.totient : ℝ) ^ 2) := by
  unfold denominatorCoefficient
  calc
    _ ≤ ∑ _ ∈ numeratorLifts q W, ((1 : ℝ) / q.totient / W.totient) ^ 3 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro ij hij
      have ha : (ij.1 + q * ij.2).Coprime q := by
        rw [Nat.coprime_add_mul_left_left]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hij).1).2.symm
      simp only [arcCoefficient, norm_mul, projectedCoeff_norm_of_coprime q W _ _ ha hqW hsq,
        norm_phase, mul_one, pow_succ, pow_zero, one_mul, le_refl]
    _ = _ := by
      rw [Finset.sum_const, numeratorLifts_card, nsmul_eq_mul, Nat.cast_mul]
      have hqφ : (q.totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero)).ne'
      have hWφ : (W.totient : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne W.totient
      field_simp

private lemma arcCoefficient_one {W N a : ℕ} [NeZero W] (b₁ b₂ b₃ : (ZMod W)ˣ)
    (hN : (b₁ : ZMod W) + b₂ + b₃ = (N : ZMod W)) :
    arcCoefficient 1 W N a b₁ b₂ b₃ = ((1 : ℝ) / (W.totient : ℝ) ^ 3 : ℂ) := by
  have hcoeff (b : (ZMod W)ˣ) : projectedCoeff 1 W a b =
      ZMod.stdAddChar ((a : ZMod W) * (b : ZMod W)) / (W.totient : ℂ) := by
    have hq : ZMod.unitOfCoprime 1 (Nat.coprime_one_left W) = 1 := by
      apply Units.val_injective
      simp [ZMod.coe_unitOfCoprime]
    rw [projectedCoeff_of_coprime 1 W a b (Nat.coprime_one_right a) (Nat.coprime_one_left W), hq]
    simp
  unfold arcCoefficient
  simp_rw [hcoeff, Nat.one_mul]
  have hphase : phase (-(N : ℝ) * ((a : ℝ) / W)) =
      ZMod.stdAddChar (-((a : ZMod W) * (N : ZMod W))) := by
    have h : -(N : ℝ) * ((a : ℝ) / W) = (-((a : ℤ) * N) : ℤ) / (W : ℝ) := by
      push_cast
      ring
    rw [h, phase_zmod]
    push_cast
    rfl
  rw [hphase]
  have heq : (ZMod.stdAddChar ((a : ZMod W) * (b₁ : ZMod W)) / (W.totient : ℂ)) *
      (ZMod.stdAddChar ((a : ZMod W) * (b₂ : ZMod W)) / (W.totient : ℂ)) *
      (ZMod.stdAddChar ((a : ZMod W) * (b₃ : ZMod W)) / (W.totient : ℂ)) *
      ZMod.stdAddChar (-((a : ZMod W) * (N : ZMod W))) =
      (ZMod.stdAddChar ((a : ZMod W) * (b₁ : ZMod W)) *
        ZMod.stdAddChar ((a : ZMod W) * (b₂ : ZMod W)) *
        ZMod.stdAddChar ((a : ZMod W) * (b₃ : ZMod W)) *
        ZMod.stdAddChar (-((a : ZMod W) * (N : ZMod W)))) / (W.totient : ℂ) ^ 3 := by ring
  rw [heq, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  have hsum : (a : ZMod W) * (b₁ : ZMod W) + (a : ZMod W) * (b₂ : ZMod W) +
      (a : ZMod W) * (b₃ : ZMod W) + -((a : ZMod W) * (N : ZMod W)) = 0 := by
    rw [← mul_add, ← mul_add, hN, add_neg_cancel]
  rw [hsum, AddChar.map_zero_eq_one]
  push_cast
  ring



theorem denominatorCoefficient_one {W N : ℕ} [NeZero W] (b₁ b₂ b₃ : (ZMod W)ˣ)
    (hN : (b₁ : ZMod W) + b₂ + b₃ = (N : ZMod W)) :
    denominatorCoefficient 1 W N b₁ b₂ b₃ = ((W : ℝ) / (W.totient : ℝ) ^ 3 : ℂ) := by
  simp only [denominatorCoefficient, arcCoefficient_one b₁ b₂ b₃ hN, Finset.sum_const,
    numeratorLifts_card, Nat.totient_one, one_mul, nsmul_eq_mul]
  push_cast
  ring



theorem noncentral_coefficient_norm_le {W N : ℕ} [NeZero W] (b₁ b₂ b₃ : (ZMod W)ˣ)
    (hW : 2 ∣ W) (S : Finset ℕ) (hS : ∀ q ∈ S, 1 < q) :
    ‖∑ q ∈ S, denominatorCoefficient q W N b₁ b₂ b₃‖ ≤
      3 / 4 * ((W : ℝ) / (W.totient : ℝ) ^ 3) := by
  classical
  let T := S.filter (fun q => q.Coprime W ∧ Squarefree q)
  have hT (q : ℕ) (hq : q ∈ T) : 1 < q ∧ Odd q ∧ Squarefree q := by
    obtain ⟨hqS, hcop, hsq⟩ := Finset.mem_filter.mp hq
    refine ⟨hS q hqS, ?_, hsq⟩
    by_contra h
    have hdvd : 2 ∣ q := by
      rw [← even_iff_two_dvd, ← Nat.not_odd_iff_even]
      exact h
    have hg := Nat.dvd_gcd hdvd hW
    rw [hcop.gcd_eq_one] at hg
    norm_num at hg
  have hsub : (∑ q ∈ T, denominatorCoefficient q W N b₁ b₂ b₃) =
      ∑ q ∈ S, denominatorCoefficient q W N b₁ b₂ b₃ := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnq
    refine denominatorCoefficient_zero b₁ b₂ b₃ (not_and_or.mp ?_)
    exact fun h => hnq (Finset.mem_filter.mpr ⟨hq, h⟩)
  rw [← hsub]
  calc
    _ ≤ ∑ q ∈ T, ((W : ℝ) / (W.totient : ℝ) ^ 3) * (1 / (q.totient : ℝ) ^ 2) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro q hq
      have h := (Finset.mem_filter.mp hq).2
      exact denominatorCoefficient_norm_le b₁ b₂ b₃ h.1 h.2
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm (3 / 4)]
      exact mul_le_mul_of_nonneg_left (sum_inverse_totient_sq_le T hT) (by positivity)

theorem arc_coefficient_sum_error {Q W N : ℕ} [NeZero W] (b₁ b₂ b₃ : (ZMod W)ˣ)
    (hQ : 1 ≤ Q) (hW : 2 ∣ W) (hN : (b₁ : ZMod W) + b₂ + b₃ = (N : ZMod W)) :
    ‖(∑ i ∈ arcIndices Q W, arcCoefficient i.1 W N (arcNumerator i) b₁ b₂ b₃) -
      ((W : ℝ) / (W.totient : ℝ) ^ 3 : ℂ)‖ ≤
      (3 / 4 : ℝ) * ((W : ℝ) / (W.totient : ℝ) ^ 3) := by
  classical
  have h₁ : 1 ∈ Finset.Icc 1 Q := Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩
  rw [arcIndices, Finset.sum_sigma]
  change ‖(∑ q ∈ Finset.Icc 1 Q, denominatorCoefficient q W N b₁ b₂ b₃) - _‖ ≤ _
  rw [← denominatorCoefficient_one b₁ b₂ b₃ hN, ← Finset.sum_erase_eq_sub h₁]
  refine noncentral_coefficient_norm_le b₁ b₂ b₃ hW _ ?_
  intro q hq
  have := Finset.mem_erase.mp hq
  have := Finset.mem_Icc.mp (Finset.mem_erase.mp hq).2
  omega

end IsolatedGoldbach.TernaryMajor
