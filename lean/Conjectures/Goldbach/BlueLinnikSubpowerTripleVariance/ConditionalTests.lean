import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.IterateKernel

/- CovMetric -/
section

/-! Quadratic and fourth moments of translates and averages on a finite group. -/
namespace GBLin.CP
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
variable {G ι A B : Type}


variable [Fintype G]

def sqMean (W : G → ℝ) : ℝ := 𝔼 t, (W t)^2

def fourth (f : G → ℂ) : ℝ := 𝔼 t, ‖f t‖^4

theorem sqMean_nonneg (W : G → ℝ) : 0 ≤ sqMean W :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem fourth_nonneg (f : G → ℂ) : 0 ≤ fourth f :=
  expect_nonneg fun _ _ => by positivity

theorem sq_expect (f : G → ℝ) : (𝔼 t, f t)^2 ≤ 𝔼 t, f t^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ f (fun _ => 1)
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, card_univ] at h
  rcases (Fintype.card G).eq_zero_or_pos with he | he
  · simp [Fintype.expect_eq_sum_div_card, he]
  simp only [Fintype.expect_eq_sum_div_card]
  field_simp
  simpa [mul_comm] using h

theorem square_expect (f : G → ℂ) : ‖𝔼 t, f t‖^2 ≤ 𝔼 t, ‖f t‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans
    (sq_expect _)

theorem fourth_expect (f : G → ℂ) : ‖𝔼 t, f t‖^4 ≤ 𝔼 t, ‖f t‖^4 := by
  simp only [show (4:ℕ) = 2 * 2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (square_expect f) 2).trans (sq_expect _)

theorem expect_cs (f g : G → ℝ) :
    (𝔼 t, f t * g t)^2 ≤ (𝔼 t, f t^2) * (𝔼 t, g t^2) := by
  simp only [Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

theorem fourth_add (f g : G → ℂ) :
    fourth (fun t => f t + g t) ≤ 8 * (fourth f + fourth g) := by
  unfold fourth
  rw [← expect_add_distrib, mul_expect]
  refine expect_le_expect fun t _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans ?_
  have h : (‖f t‖ + ‖g t‖)^2 ≤ 2*(‖f t‖^2 + ‖g t‖^2) := by
    nlinarith [sq_nonneg (‖f t‖ - ‖g t‖)]
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) h 2, sq_nonneg (‖f t‖^2 - ‖g t‖^2)]

theorem fourth_const_mul (c : ℂ) (f : G → ℂ) :
    fourth (fun t => c * f t) = ‖c‖^4 * fourth f := by
  simp only [fourth, norm_mul, mul_pow, mul_expect]

variable [Fintype A] [Nonempty A]

theorem fourth_of_avg (f : A → G → ℂ) (C : ℝ) (hf : ∀ a, fourth (f a) ≤ C) :
    fourth (fun t => 𝔼 a, f a t) ≤ C := by
  refine (expect_le_expect (fun t _ => fourth_expect (fun a => f a t))).trans ?_
  rw [expect_comm]
  exact expect_le univ_nonempty fun a _ => hf a

variable [AddCommGroup G]

omit [Fintype A] [Nonempty A] in
theorem translate_fourth (f : G → ℂ) (a : G) :
    fourth (fun t => f (t + a)) = fourth f :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem avg_shift_fourth (f : G → ℂ) (h : A → G) :
    fourth (fun t => 𝔼 a, f (t + h a)) ≤ fourth f :=
  fourth_of_avg (fun a t => f (t + h a)) _ fun a => (translate_fourth f (h a)).le

variable [Fintype B] [Nonempty B]

omit [Fintype A] [Nonempty A] in
theorem back_sq (h : A → B → G) (a : A) (W : G → ℝ) :
    sqMean (back h a W) ≤ sqMean W := by
  refine (expect_le_expect (fun t _ => sq_expect (fun b => W (t - h a b)))).trans ?_
  rw [expect_comm]
  refine expect_le univ_nonempty fun b _ => le_of_eq ?_
  exact Fintype.expect_equiv (Equiv.subRight (h a b)) _ _ (fun _ => rfl)

end
end GBLin.CP

end

/- CovContraction -/
section

/-! Translations preserve an averaged fourth-moment bound. A fixed polynomial
in the averaged multiplier costs a constant independent of the group. -/
namespace GBLin.CP
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
variable {G ι A B : Type}


variable [AddCommGroup G] [Fintype G] [Fintype ι] [Fintype A] [Fintype B]
variable [Nonempty A] [Nonempty B]
variable (F : G → ι → ℂ) (h : A → B → G)

omit [Fintype A] [Nonempty A] in
theorem next_contraction (hw : Waves F) (a : A) (r : ι → ℂ) :
    fourth (synth F (nextCoeff F h a r)) ≤ fourth (synth F r) := by
  have e : synth F (nextCoeff F h a r) = fun t => 𝔼 b, synth F r (t + -h a b) := by
    funext t
    simp only [next_synth F h hw, sub_eq_add_neg]
  rw [e]
  exact avg_shift_fourth _ _

theorem step_contraction (hw : Waves F) (r : ι → ℂ) :
    fourth (synth F (diagStep F h r)) ≤ fourth (synth F r) := by
  rw [show synth F (diagStep F h r) =
      fun t => 𝔼 u : A × B, synth F (fun i => r i * sample F h i u) t from
      funext (step_avg F h r)]
  refine fourth_of_avg (fun u t => synth F (fun i => r i * sample F h i u) t) _ ?_
  rintro ⟨a,b⟩
  have he : (fun t => synth F (fun i => r i * sample F h i (a,b)) t) =
      fun t => synth F (nextCoeff F h a r) (t + h a b) := by
    simp only [synth, sample_shift F h hw]
  rw [he, translate_fourth]
  exact next_contraction F h hw a r

theorem power_contraction (hw : Waves F) (r : ι → ℂ) (n : ℕ) :
    fourth (synth F (fun i => r i * (density F h i : ℂ)^n)) ≤ fourth (synth F r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, ← mul_assoc]
    exact (step_contraction F h hw (fun i => r i * (density F h i : ℂ)^n)).trans ih

def modulate (g : Polynomial ℝ) (r : ι → ℂ) (i : ι) : ℂ :=
  r i * Complex.ofReal (g.eval (density F h i))

end
noncomputable section

theorem polynomial_contraction (g : Polynomial ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G ι A B : Type} [AddCommGroup G] [Fintype G] [Fintype ι]
      [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
      (F : G → ι → ℂ) (h : A → B → G), Waves F → ∀ r : ι → ℂ,
      fourth (synth F (modulate F h g r)) ≤ C * fourth (synth F r) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Cp, hCp, hp⟩ := hp
    obtain ⟨Cq, hCq, hq⟩ := hq
    refine ⟨8 * (Cp+Cq), by positivity, ?_⟩
    intro G ι A B _ _ _ _ _ _ _ F h hw r
    have he : synth F (modulate F h (p+q) r) = fun t =>
        synth F (modulate F h p r) t + synth F (modulate F h q r) t := by
      funext t
      simp only [synth, modulate, Polynomial.eval_add, Complex.ofReal_add, mul_add, add_mul,
        sum_add_distrib]
    rw [he, mul_assoc, add_mul]
    exact (fourth_add _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (hp F h hw r)
      (hq F h hw r)) (by norm_num))
  | monomial n c =>
    refine ⟨‖(c : ℂ)‖^4 + 1, by positivity, ?_⟩
    intro G ι A B _ _ _ _ _ _ _ F h hw r
    have he : synth F (modulate F h (Polynomial.monomial n c) r) = fun t =>
        (c:ℂ) * synth F (fun i => r i * (density F h i : ℂ)^n) t := by
      funext t
      simp only [synth, modulate, Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow,
        mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [he, fourth_const_mul]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (power_contraction F h hw r n) (fourth_nonneg _) (by positivity)

end
end GBLin.CP

end

/- CovMoment -/
section

/-! Physical quadratic tests after two conditional averages. The same
normalization is used for both the quadratic and the linear term. -/
namespace GBLin.CP
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
variable {G ι A B : Type}


variable [Fintype G] [Fintype ι] [Fintype A] [Fintype B]

def scaleMean (G : Type) [Fintype G] : ℝ := 1 / (Fintype.card G : ℝ)

theorem scale_nonneg (G : Type) [Fintype G] : 0 ≤ scaleMean G := by
  unfold scaleMean
  positivity

theorem norm_avg_sum (f : G → ℂ) : scaleMean G * ‖∑ t, f t‖ = ‖𝔼 t, f t‖ := by
  rw [scaleMean, Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast, one_div,
    div_eq_mul_inv, mul_comm]

theorem avg_pair (W : G → ℝ) (f : G → ℂ) (u v : ℝ)
    (hu : sqMean W ≤ u^2) (hv : (𝔼 t, ‖f t‖^2) ≤ v^2)
    (hu' : 0 ≤ u) (hv' : 0 ≤ v) :
    scaleMean G * ‖∑ t, (W t : ℂ) * f t‖ ≤ u*v := by
  rw [norm_avg_sum]
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (mul_nonneg hu' hv')
  rw [mul_pow]
  refine (expect_cs (fun t => |W t|) (fun t => ‖f t‖)).trans ?_
  simp only [sq_abs]
  exact mul_le_mul hu hv (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem square_le_fourth (f : G → ℂ) : (𝔼 t, ‖f t‖^2)^2 ≤ fourth f := by
  unfold fourth
  simp only [show (4:ℕ) = 2 * 2 by decide, pow_mul]
  exact sq_expect _

theorem square_moment {f : G → ℂ} {C : ℝ} (hC : 1 ≤ C) (h : fourth f ≤ C) :
    (𝔼 t, ‖f t‖^2) ≤ C := by
  have : 0 ≤ C := by linarith
  exact le_of_sq_le_sq ((square_le_fourth f).trans (h.trans (by nlinarith))) this

theorem linear_pair {f : G → ℂ} {C u : ℝ} (hC : 1 ≤ C) (hu : 0 ≤ u)
    {W : G → ℝ} (hw : sqMean W ≤ u^2) (hf : fourth f ≤ C) :
    scaleMean G * ‖linearTest W f‖ ≤ u*C := by
  refine avg_pair W (fun t => conj (f t)) _ _ hw ?_ hu (by linarith)
  simp only [RCLike.norm_conj]
  exact (square_moment hC hf).trans (by nlinarith)

variable [AddCommGroup G] [Nonempty A] [Nonempty B]
variable (F : G → ι → ℂ) (h : A → B → G)

theorem avg_scale (f : A → ℂ) (c M : ℝ) (hc : 0 ≤ c)
    (hf : ∀ a, c * ‖f a‖ ≤ M) : c * ‖𝔼 a, f a‖ ≤ M := by
  refine (mul_le_mul_of_nonneg_left (RCLike.norm_expect_le (K := ℂ)) hc).trans ?_
  rw [mul_expect]
  exact expect_le univ_nonempty fun a _ => hf a

theorem form_bound (hw : Waves F) (u C : ℝ) (hu : 0 ≤ u) (hC : 1 ≤ C) (l : ℕ)
    (r : ι → ℂ) (W : G → ℝ) (hs : sqMean W ≤ u^2) (hf : fourth (synth F r) ≤ C) :
    scaleMean G * ‖iterateForm F h r W l‖ ≤ u*C := by
  induction l generalizing r W with
  | zero =>
    rw [iterate_zero]
    refine avg_pair W (fun t => ↑(‖synth F r t‖^2)) _ _ hs ?_ hu (by linarith)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul]
    exact le_trans hf (show C ≤ C^2 by nlinarith)
  | succ l ih =>
    rw [iterate_succ _ _ hw]
    exact avg_scale _ _ _ (scale_nonneg _) fun a =>
      ih _ _ ((back_sq h a W).trans hs) ((next_contraction F h hw a r).trans hf)

def TwoWeight (W : G → ℝ) (u : ℝ) : Prop :=
  ∀ a b, sqMean (back h b (back h a W)) ≤ u^2

def TwoSignal (r : ι → ℂ) (C : ℝ) : Prop :=
  ∀ a b, fourth (synth F (nextCoeff F h b (nextCoeff F h a r))) ≤ C

theorem form_two (hw : Waves F) (u C : ℝ) (hu : 0 ≤ u) (hC : 1 ≤ C) (l : ℕ)
    (hl : 2 ≤ l) (r : ι → ℂ) (W : G → ℝ) (hs : TwoWeight h W u)
    (hf : TwoSignal F h r C) :
    scaleMean G * ‖iterateForm F h r W l‖ ≤ u*C := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm 2 w, iterate_succ _ _ hw]
  refine avg_scale _ _ _ (scale_nonneg _) fun a => ?_
  rw [iterate_succ _ _ hw]
  exact avg_scale _ _ _ (scale_nonneg _) fun b =>
    form_bound F h hw u C hu hC w _ _ (hs a b) (hf a b)

omit [Nonempty B] in
theorem lin_two (hw : Waves F) (u C : ℝ) (hu : 0 ≤ u) (hC : 1 ≤ C)
    (r : ι → ℂ) (W : G → ℝ) (hs : TwoWeight h W u) (hf : TwoSignal F h r C) :
    scaleMean G * ‖linearTest W (synth F (diagStep F h (diagStep F h r)))‖ ≤ u*C := by
  rw [lin_step _ _ hw]
  refine avg_scale _ _ _ (scale_nonneg _) fun a => ?_
  rw [next_step, lin_step _ _ hw]
  exact avg_scale _ _ _ (scale_nonneg _) fun b => linear_pair hC hu (hs a b) (hf a b)

theorem twoSignal_power (hw : Waves F) {r : ι → ℂ} {C : ℝ} (hf : TwoSignal F h r C)
    (n : ℕ) : TwoSignal F h (fun i => r i * (density F h i : ℂ)^n) C := by
  intro a b
  have he : nextCoeff F h b (nextCoeff F h a (fun i => r i * (density F h i : ℂ)^n)) =
      fun i => nextCoeff F h b (nextCoeff F h a r) i * (density F h i : ℂ)^n := by
    funext i
    simp only [nextCoeff]
    ring
  rw [he]
  exact (power_contraction F h hw _ n).trans (hf a b)

end
end GBLin.CP

end

/- CovUnfold -/
section

/-! Each surviving tensor degree is at least two. We can therefore estimate
all summands by applying the translation estimate twice before Cauchy. -/
namespace GBLin.CP
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
variable {G ι A B : Type}


open Polynomial
variable [Fintype G] [Fintype ι] [Fintype A] [Fintype B]

def binomial (k l : ℕ) : ℂ := (k.choose l : ℂ) * (-1:ℂ) ^ (k-l)

def testing (g p : Polynomial ℝ) (l : ℕ) : Polynomial ℝ := g * p * X^(10-l)

variable (F : G → ι → ℂ) (h : A → B → G)

theorem interchange {δ : Type} (s : Finset δ) (w : ι → ℂ) (W : G → ℝ)
    (K : δ → ι → ι → ℂ) :
    evalSum F w (fun i j => ∑ t ∈ s, K t i j) W =
      ∑ t ∈ s, evalSum F w (K t) W := by
  simp only [evalSum_rewrite, mul_sum, sum_mul]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun j _ => sum_comm

theorem unfold_gram {n : ℕ} (g : Polynomial ℝ) (v : ℕ → Fin n → Polynomial ℝ)
    (r : ι → ℂ) (W : G → ℝ) :
    evalSum F (modulate F h g r)
      (compKernel (density F h) (sample F h) (polyeval v (density F h))) W =
      ∑ k ∈ range 11, ∑ l ∈ (range (k+1)).filter (fun l => 2 ≤ l),
        ∑ b : Fin n, binomial k l *
          iterateForm F h (modulate F h (testing g (v k b) l) r) W l := by
  unfold compKernel
  rw [interchange]
  refine sum_congr rfl fun k _ => ?_
  rw [interchange]
  refine sum_congr rfl fun l _ => ?_
  simp only [innerGram, sum_mul]
  rw [interchange]
  refine sum_congr rfl fun b _ => ?_
  rw [iterateForm, evalSum_rewrite, evalSum_rewrite, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [binomial, modulate, testing, polyeval, eval_mul, eval_pow, eval_X,
    Complex.ofReal_mul, Complex.ofReal_pow, map_mul, map_pow, Complex.conj_ofReal, mul_pow]
  ring

end
end GBLin.CP

end

/- CovTests -/
section

/-! Two shifted fourth moments bound all the polynomial tests at once. -/
namespace GBLin.CP
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
variable {G ι A B : Type}


theorem two_polynomial (C : ℝ) (hC : 1 ≤ C) (p : Polynomial ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {G ι A B : Type} [AddCommGroup G] [Fintype G] [Fintype ι]
      [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
      (F : G → ι → ℂ) (h : A → B → G), Waves F → ∀ r : ι → ℂ,
      TwoSignal F h r C → TwoSignal F h (modulate F h p r) D := by
  obtain ⟨K, hK, hk⟩ := polynomial_contraction p
  refine ⟨1 + K*C, by nlinarith, ?_⟩
  intro G ι A B _ _ _ _ _ _ _ F h hw r hr a b
  have he : nextCoeff F h b (nextCoeff F h a (modulate F h p r)) =
      modulate F h p (nextCoeff F h b (nextCoeff F h a r)) := by
    funext i
    simp only [nextCoeff, modulate]
    ring
  rw [he]
  exact (hk F h hw _).trans ((mul_le_mul_of_nonneg_left (hr a b) hK.le).trans
    (le_add_of_nonneg_left zero_le_one))

variable [AddCommGroup G] [Fintype G] [Fintype ι] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B]
variable (F : G → ι → ℂ) (h : A → B → G)

theorem sys_test_bound (hw : Waves F) (u C : ℝ) (hu : 0 ≤ u) (hC : 1 ≤ C)
    (r : ι → ℂ) (W : G → ℝ) (hs : TwoWeight h W u) (hf : TwoSignal F h r C) :
    scaleMean G * ‖linearTest W (sysTest F r (density F h))‖ ≤ u*C := by
  have he : sysTest F r (density F h) =
      synth F (diagStep F h (diagStep F h (fun i => r i * (density F h i : ℂ)^8))) := by
    funext t
    refine sum_congr rfl fun i _ => ?_
    simp only [diagStep]
    ring
  rw [he]
  exact lin_two F h hw u C hu hC _ W hs (twoSignal_power F h hw hf 8)

theorem norm_family {δ : Type} (t : Finset δ) (f : δ → ℂ) (B : δ → ℝ) (c u : ℝ)
    (hc : 0 ≤ c) (hf : ∀ j ∈ t, c * ‖f j‖ ≤ u * B j) :
    c * ‖∑ j ∈ t, f j‖ ≤ u * ∑ j ∈ t, B j := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc).trans ?_
  rw [mul_sum, mul_sum]
  exact sum_le_sum hf

def test_cost {n : ℕ} (g : Polynomial ℝ) (v : ℕ → Fin n → Polynomial ℝ)
    (D : Polynomial ℝ → ℝ) : ℝ :=
  ∑ k ∈ range 11, ∑ l ∈ (range (k+1)).filter (fun l => 2 ≤ l),
    ∑ b, ‖binomial k l‖ * D (testing g (v k b) l)

theorem gram_test_bound {n : ℕ} (g : Polynomial ℝ) (v : ℕ → Fin n → Polynomial ℝ)
    (D : Polynomial ℝ → ℝ) (hw : Waves F) (u : ℝ) (hu : 0 ≤ u)
    (r : ι → ℂ) (W : G → ℝ) (hs : TwoWeight h W u)
    (hf : ∀ p, 1 ≤ D p ∧ TwoSignal F h (modulate F h p r) (D p)) :
    scaleMean G * ‖evalSum F (modulate F h g r)
      (compKernel (density F h) (sample F h) (polyeval v (density F h))) W‖ ≤
      u * test_cost g v D := by
  rw [unfold_gram, test_cost]
  refine norm_family _ _ _ _ _ (scale_nonneg _) fun k _ =>
    norm_family _ _ _ _ _ (scale_nonneg _) fun l hl =>
      norm_family _ _ _ _ _ (scale_nonneg _) fun b _ => ?_
  rw [norm_mul, mul_left_comm, mul_left_comm u]
  exact mul_le_mul_of_nonneg_left
    (form_two F h hw u _ hu (hf _).1 l (mem_filter.mp hl).2 _ W hs (hf _).2) (norm_nonneg _)


end
end GBLin.CP

end

/- CovSquare -/
section

/-! Averaging two independent spectral squares. -/
namespace GBLin.CP
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
variable {G ι A B : Type}


theorem orth_energy [Fintype G] [Fintype ι] (F : G → ι → ℂ) {T : ℝ}
    (ho : OrthSys F T) (r : ι → ℂ) :
    ∑ t, ‖synth F r t‖^2 = ∑ i, ‖r i‖^2 * T := by
  apply Complex.ofReal_injective
  have e := orth_pairing F T r r ho
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at e
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  exact e

theorem scale_sum [Fintype G] (f : G → ℝ) : scaleMean G * ∑ t, f t = 𝔼 t, f t := by
  rw [scaleMean, Fintype.expect_eq_sum_div_card, one_div, div_eq_mul_inv, mul_comm]

variable [AddCommGroup G] [Fintype G] [Fintype ι] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B]
variable (F : G → ι → ℂ) (h : A → B → G)

omit [AddCommGroup G] [Nonempty B] in
theorem double_spectral {T C : ℝ} (ho : OrthSys F T) (r : ι → ℂ)
    (hC : 1 ≤ C) (hf : TwoSignal F h r C) :
    scaleMean G * (∑ i, ‖r i‖^2 * density F h i ^ 2 * T) ≤ C := by
  let f := fun a b => synth F (nextCoeff F h b (nextCoeff F h a r))
  have he : (𝔼 a, 𝔼 b, 𝔼 t, ‖f a b t‖^2) =
      scaleMean G * ∑ i, ‖r i‖^2 * density F h i ^ 2 * T := by
    have eq (a b : A) : (𝔼 t, ‖f a b t‖^2) = scaleMean G * ∑ i,
        (‖r i‖^2 * ‖sym F h i a‖^2 * ‖sym F h i b‖^2 * T) := by
      rw [← scale_sum]
      simp only [f, orth_energy F ho, nextCoeff, norm_mul, RCLike.norm_conj, mul_pow]
    simp only [eq, mul_sum, expect_sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [density, sq (𝔼 a, ‖sym F h i a‖^2)]
    simp only [← expect_mul, ← mul_expect]
    ring
  rw [← he]
  exact expect_le univ_nonempty fun a _ =>
    expect_le univ_nonempty fun b _ => square_moment hC (hf a b)


end
end GBLin.CP

end

/- CovSmall -/
section

/-! A uniform tolerance for the two-shift comparison in the short range. -/
namespace GBLin.CP
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
variable {G ι A B : Type}


private theorem tolerance {K ε : ℝ} (hK : 1 ≤ K) (he : 0 < ε) (B : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧
      let A := (2.501:ℝ)*(1+u)
      let E := u*B
      A*(368/1000) + E + Real.sqrt (A*(368/1000+1)*E) + ε/(2*K)*K ≤
        2.501*(368/1000) + ε := by
  let f : ℝ → ℝ := fun u => 2.501*(1+u)*(368/1000) + u*B +
    Real.sqrt (2.501*(1+u)*(368/1000+1)*(u*B)) + ε/(2*K)*K
  have ht : Continuous f := by unfold f; fun_prop
  have hk : 0 < K := by linarith
  have h0 : f 0 < 2.501*(368/1000) + ε := by
    have hh : ε/(2*K)*K = ε/2 := by field_simp
    simp only [f, hh, zero_mul, mul_zero, add_zero, Real.sqrt_zero, mul_one]
    linarith
  have hv : ∀ᶠ u in nhds (0:ℝ), f u < 2.501*(368/1000) + ε :=
    ht.continuousAt.eventually (gt_mem_nhds h0)
  obtain ⟨u,hu,hub,h⟩ := (Filter.Eventually.and
    (show ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < u from self_mem_nhdsWithin)
    (((gt_mem_nhds (zero_lt_one (α := ℝ)) : Set.Iio 1 ∈ nhds (0:ℝ)) |>.filter_mono
      nhdsWithin_le_nhds).and (hv.filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨u,hu,le_of_lt hub,le_of_lt h⟩

theorem positive_cost {n : ℕ} (g : Polynomial ℝ) (v : ℕ → Fin n → Polynomial ℝ)
    {D : Polynomial ℝ → ℝ} (hD : ∀ p, 1 ≤ D p) : 0 ≤ test_cost g v D :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (zero_le_one.trans (hD _))

theorem total_budget [Fintype G] {s X : G → ℝ} {u : ℝ}
    (hs : (𝔼 t, s t) ≤ 1+u) (hx : (𝔼 t, X t) ≤ 1+u) :
    scaleMean G * (∑ t, ((3.501 - 2) * s t + X t)) ≤ 2.501 * (1+u) := by
  rw [scale_sum, expect_add_distrib, ← mul_expect]
  linarith


/-- The tolerance is independent of every ambient finite set and of the step map. -/
theorem density_bound (K ε : ℝ) (hK : 1 ≤ K) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧
      ∀ {G ι A B : Type} [AddCommGroup G] [Fintype G] [Fintype ι]
        [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
        (F : G → ι → ℂ) (h : A → B → G) (T : ℝ) (r : ι → ℂ) (s X : G → ℝ),
        0 ≤ T → Waves F → OrthSys F T →
        (∀ t, ((s - 1) t : ℂ) = synth F r t) →
        (∀ t, 0 ≤ s t) → (∀ t, 0 ≤ X t) → (∀ t, s t ≤ 3.501 * X t) →
        (𝔼 t, s t) ≤ 1+u → (𝔼 t, X t) ≤ 1+u →
        TwoWeight h (X - 1) u → TwoSignal F h r K →
        scaleMean G * (∑ i with 5221/10000 < density F h i, ‖r i‖^2 * T) ≤ u →
        scaleMean G * (∑ i, ‖r i‖^2 * density F h i ^ 3 * T) ≤ 2.501*(368/1000) + ε := by
  have hk : 0 < K := by linarith
  obtain ⟨n,v,g,C,hC,hc⟩ := cubic_bound (ε/(2*K)) (by positivity)
  choose D hD hd using two_polynomial K hK
  have hp := positive_cost g v hD
  have hdg := hD g
  let B := D g + (C + test_cost g v D)
  obtain ⟨u,hu,hu1,hsmall⟩ := tolerance hK he B
  refine ⟨u,hu,hu1,?_⟩
  intro G ι A I _ _ _ _ _ _ _ F h T r s X ht hw ho hr hs hx hdom hm hm' hW hf htail
  have hB : 0 ≤ B := by unfold B; linarith
  have h₁ : scaleMean G * ‖linearTest (X - 1)
      (sysTest F (modulate F h g r) (density F h))‖ ≤ u*B :=
    (sys_test_bound F h hw u _ hu.le hdg _ _ hW (hd g F h hw r hf)).trans
      (mul_le_mul_of_nonneg_left (by unfold B; linarith) hu.le)
  have h₂ := gram_test_bound F h g v D hw u hu.le r _ hW
    (fun p => ⟨hD p, hd p F h hw r hf⟩)
  have h₃ := double_spectral F h ho r hK hf
  have h₄ := hc F T r (density F h) (sample F h) s X 1 3.501 (scaleMean G)
    (2.501*(1+u)) (u*B) ht (scale_nonneg _) (by positivity) (by positivity)
    (density_range F h hw) (sample_mean F h) (sample_second F h hw) ho hr hs hx hdom
    (total_budget hm hm') h₁
  refine le_trans (h₄ ?_) (le_trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ ε/(2*K)))) hsmall)
  rw [mul_add, mul_left_comm _ C, show u*B = u * D g + (C*u + u * test_cost g v D) by
    unfold B; ring]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ u*D g))
  exact add_le_add (mul_le_mul_of_nonneg_left htail hC.le)
    ((mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (scale_nonneg _)).trans h₂)


end
end GBLin.CP

end
