import Mathlib

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.Gallagher

open MeasureTheory Set Real
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section

lemma sobolev {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) {h B : ℝ} (hh : 0 < h) (hB : 0 < B) (a : ℝ) :
    ‖f a‖ ^ 2 ≤ ∫ x in Ioc (a - h) a, (h⁻¹ + B) * ‖f x‖ ^ 2 + B⁻¹ * ‖g x‖ ^ 2 := by
  let slope (x : ℝ) := ‖f x‖ ^ 2 + (x - (a - h)) * (2 * ⟪f x, g x⟫)
  have hc : Continuous slope := by unfold slope; fun_prop
  have hdiff (x : ℝ) : HasDerivAt (fun t => (t - (a - h)) * ‖f t‖ ^ 2) (slope x) x := by
    simpa only [slope, id_eq, one_mul] using!
      (((hasDerivAt_id x).sub_const (a - h)).mul (hd x).norm_sq)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a - h) (b := a)
    (fun x _ => hdiff x) (hc.intervalIntegrable _ _)
  rw [sub_sub_cancel, sub_self, zero_mul, sub_zero] at hint
  have ha : a - h ≤ a := sub_le_self _ hh.le
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [← hint, ← intervalIntegral.integral_of_le ha, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ha (hc.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
  have hinner : 2 * ⟪f x, g x⟫ ≤ B * ‖f x‖ ^ 2 + B⁻¹ * ‖g x‖ ^ 2 := by
    have hi := (le_abs_self _).trans (abs_real_inner_le_norm (f x) (g x))
    rw [← div_eq_inv_mul, ← sub_le_iff_le_add', le_div_iff₀ hB]
    linarith only [mul_le_mul_of_nonneg_left hi hB.le, sq_nonneg (B * ‖f x‖ - ‖g x‖)]
  calc
    _ ≤ ‖f x‖ ^ 2 + h * (B * ‖f x‖ ^ 2 + B⁻¹ * ‖g x‖ ^ 2) := by
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hinner (sub_nonneg.mpr hx.1)).trans
        (mul_le_mul_of_nonneg_right (by linarith [hx.2]) (by positivity)))
    _ = _ := by field_simp; ring

theorem sampling {ι : Type*} (S : Finset ι) (t : ι → ℝ) {h B : ℝ} (hh : 0 < h)
    (hb : ∀ i ∈ S, h ≤ t i ∧ t i ≤ 1)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → h ≤ |t i - t j|) (hB : 0 < B)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x) :
    ∑ i ∈ S, ‖f (t i)‖ ^ 2 ≤ (h⁻¹ + B) * (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) +
      B⁻¹ * (∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2) := by
  let arc (i : ι) := Ioc (t i - h) (t i)
  let cost (x : ℝ) := (h⁻¹ + B) * ‖f x‖ ^ 2 + B⁻¹ * ‖g x‖ ^ 2
  have hc : Continuous cost := by unfold cost; fun_prop
  have hu : (⋃ i ∈ S, arc i) ⊆ Ioc (0 : ℝ) 1 :=
    iUnion₂_subset fun i hi => Ioc_subset_Ioc (sub_nonneg.mpr (hb i hi).1) (hb i hi).2
  have hdis : Set.PairwiseDisjoint (↑S) arc := by
    intro i hi j hj hij
    rcases le_abs.mp (hs i hi j hj hij) with hl | hr
    · exact (Ioc_disjoint_Ioc_of_le (show t j ≤ t i - h by linarith)).symm
    · exact Ioc_disjoint_Ioc_of_le (show t i ≤ t j - h by linarith)
  calc
    _ ≤ ∑ i ∈ S, ∫ x in arc i, cost x :=
      Finset.sum_le_sum fun i _ => sobolev hf hg hd hh hB (t i)
    _ = ∫ x in ⋃ i ∈ S, arc i, cost x := (integral_biUnion_finset S
      (fun _ _ => measurableSet_Ioc) hdis (fun _ _ => hc.integrableOn_Ioc)).symm
    _ ≤ ∫ x in (0 : ℝ)..1, cost x := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set hc.integrableOn_Ioc
        (Filter.Eventually.of_forall fun x => by unfold cost; positivity) hu.eventuallySubset
    _ = _ := by
      unfold cost
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]

def phase (n : ℕ) (x : ℝ) : ℂ := Complex.exp ((n : ℂ) * (2 * π * Complex.I) * x)

def poly (S : Finset ℕ) (b : ℕ → ℂ) (x : ℝ) : ℂ := ∑ n ∈ S, b n * phase n x

lemma norm_phase (n : ℕ) (x : ℝ) : ‖phase n x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma continuous_poly (S : Finset ℕ) (b : ℕ → ℂ) : Continuous (poly S b) := by
  unfold poly phase; fun_prop

lemma off_diagonal {n m : ℕ} (hne : n ≠ m) :
    (∫ x in (0 : ℝ)..1, phase n x * conj (phase m x)) = 0 := by
  let freq := ((n : ℂ) - m) * (2 * π * Complex.I)
  have hz : freq ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne))
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero)
  have he : Complex.exp freq = 1 := by
    simpa only [freq, Int.cast_sub, Int.cast_natCast] using
      Complex.exp_int_mul_two_pi_mul_I ((n : ℤ) - m)
  have hphase (x : ℝ) : phase n x * conj (phase m x) = Complex.exp (freq * x) := by
    rw [phase, phase, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat, freq]
    congr 1; ring
  simp_rw [hphase]
  rw [integral_exp_mul_complex hz]
  simp [he]

lemma coefficient (S : Finset ℕ) (b : ℕ → ℂ) {m : ℕ} (hm : m ∈ S) :
    (∫ x in (0 : ℝ)..1, poly S b x * conj (phase m x)) = b m := by
  simp only [poly, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum (fun _ _ => Continuous.intervalIntegrable
    (by unfold phase; fun_prop) _ _), Finset.sum_eq_single_of_mem m hm]
  · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase]
  · intro n _ hn
    rw [intervalIntegral.integral_const_mul, off_diagonal hn, mul_zero]

theorem parseval (S : Finset ℕ) (b : ℕ → ℂ) :
    (∫ x in (0 : ℝ)..1, ‖poly S b x‖ ^ 2) = ∑ n ∈ S, ‖b n‖ ^ 2 := by
  have hexp (x : ℝ) : (↑(‖poly S b x‖ ^ 2) : ℂ) =
      ∑ m ∈ S, poly S b x * conj (phase m x) * conj (b m) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    conv_lhs => rhs; rw [poly, map_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, mul_comm (conj _), mul_assoc]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun _ _ => Continuous.intervalIntegrable
    (by unfold poly phase; fun_prop) _ _)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [intervalIntegral.integral_mul_const, coefficient S b hm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

def differentiated (b : ℕ → ℂ) (n : ℕ) : ℂ := b n * (n * (2 * (π : ℂ) * Complex.I))

lemma poly_deriv (S : Finset ℕ) (b : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (poly S b) (poly S (differentiated b) x) x := by
  apply HasDerivAt.fun_sum (A := fun n t => b n * phase n t)
  intro n _
  let freq := (n : ℂ) * (2 * π * Complex.I)
  have hd : HasDerivAt (fun t : ℝ => freq * (t : ℂ)) freq x := by
    simpa only [mul_one, id_eq] using! ((hasDerivAt_id (x : ℂ)).const_mul freq).comp_ofReal
  change HasDerivAt (fun t : ℝ => b n * Complex.exp (freq * t))
    (b n * freq * Complex.exp (freq * x)) x
  rw [mul_assoc, mul_comm freq]
  exact ((Complex.hasDerivAt_exp _).comp x hd).const_mul (b n)

theorem additive {ι : Type*} (S : Finset ι) (t : ι → ℝ) {h : ℝ} (hh : 0 < h)
    (hb : ∀ i ∈ S, h ≤ t i ∧ t i ≤ 1)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → h ≤ |t i - t j|)
    (F : Finset ℕ) (b : ℕ → ℂ) {M : ℕ} (hM : 0 < M) (hm : ∀ n ∈ F, n ≤ M) :
    (∑ i ∈ S, ‖poly F b (t i)‖ ^ 2) ≤ (h⁻¹ + 4 * π * M) * ∑ n ∈ F, ‖b n‖ ^ 2 := by
  let B := 2 * π * (M : ℝ)
  have hB : 0 < B := by unfold B; positivity
  refine (sampling S t hh hb hs hB (continuous_poly F b) (continuous_poly F (differentiated b))
    (poly_deriv F b)).trans ?_
  rw [parseval, parseval, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  have hnorm : ‖differentiated b n‖ ≤ ‖b n‖ * B := by
    simp only [differentiated, norm_mul, Complex.norm_natCast, Complex.norm_ofNat,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos, mul_one]
    unfold B; rw [mul_comm (n : ℝ)]; gcongr; exact hm n hn
  calc
    _ ≤ (h⁻¹ + B) * ‖b n‖ ^ 2 + B⁻¹ * (‖b n‖ * B) ^ 2 := by gcongr
    _ = (h⁻¹ + 2 * B) * ‖b n‖ ^ 2 := by field_simp; ring
    _ = _ := by unfold B; ring

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.Gallagher
