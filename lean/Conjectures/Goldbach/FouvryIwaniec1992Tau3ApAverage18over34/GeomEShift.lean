import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomEWeights

/-!
A short sum at the origin controlled by the shifted quadratic integral.
For 1/3 ≤ t ≤ 2/5 all three samples 3t, 4t, 5t lie between one and two.
The multiplier 1 − 10z³ + 15z⁴ − 6z⁵ has a triple zero at one.
This gives a sixth-order remainder after squaring.
-/

noncomputable section
open Finset MeasureTheory

namespace Dwork.Tau.Mean.Geom

private def errScale (a : ℤ) : ℝ := 10 * (4 * Real.pi * |(a : ℝ)|) ^ 3

private lemma errScale_nonneg (a : ℤ) : 0 ≤ errScale a := by unfold errScale; positivity

private lemma expo_unit (x : ℝ) : ‖expo x‖ = 1 := by
  have he : expo x = Complex.exp (Complex.I * (↑(2 * Real.pi * x) : ℂ)) := by
    unfold expo
    push_cast
    ring_nf
  rw [he, Complex.norm_exp_I_mul_ofReal]

private lemma expo_distance (x : ℝ) : ‖1 - expo x‖ ≤ 2 * Real.pi * |x| := by
  have he : expo x = Complex.exp (Complex.I * (↑(2 * Real.pi * x) : ℂ)) := by
    unfold expo
    push_cast
    ring_nf
  rw [norm_sub_rev, he]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)])

private lemma shift_pow (a : ℤ) (h x m : ℕ) (t : ℝ) :
    expo (-(a : ℝ) * h * ((m : ℝ) * t) / x) = expo (-(a : ℝ) * h * t / x) ^ m := by
  unfold expo
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private lemma wave_le (a : ℤ) (c d h x : ℕ) : ‖wave a c d h x‖ ≤ 1 := by
  unfold wave
  split <;> simp

private lemma triple_zero {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - 10 * z ^ 3 + 15 * z ^ 4 - 6 * z ^ 5‖ ≤ 10 * ‖1 - z‖ ^ 3 := by
  have h : ‖1 + 3 * z + 6 * z ^ 2‖ ≤ 10 := calc
    _ ≤ ‖1 + 3 * z‖ + ‖6 * z ^ 2‖ := norm_add_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖3 * z‖) + ‖6 * z ^ 2‖ := by gcongr; exact norm_add_le _ _
    _ = _ := by norm_num [norm_mul, norm_pow, hz]
  rw [show (1 - 10 * z ^ 3 + 15 * z ^ 4 - 6 * z ^ 5) =
    (1 + 3 * z + 6 * z ^ 2) * (1 - z) ^ 3 by ring, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private lemma point_error (a : ℤ) {h x H U : ℕ} (hh : h ≤ H) (hx : U / 2 < x) (hU : 1 ≤ U)
    {t : ℝ} (ht : t ∈ Set.Icc (1 / 3 : ℝ) (2 / 5)) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    ‖b - 10 * (b * expo (-(a : ℝ) * h * (3 * t) / x)) +
      15 * (b * expo (-(a : ℝ) * h * (4 * t) / x)) -
      6 * (b * expo (-(a : ℝ) * h * (5 * t) / x))‖ ≤ errScale a * ((H : ℝ) / U) ^ 3 := by
  let z := expo (-(a : ℝ) * h * t / x)
  have ht' : |t| ≤ 1 := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  have hx' : (0 : ℝ) < x := by exact_mod_cast Nat.zero_lt_of_lt hx
  have hd : ‖1 - z‖ ≤ 4 * Real.pi * |(a : ℝ)| * ((H : ℝ) / U) := by
    refine (expo_distance _).trans ?_
    rw [abs_div, abs_mul, abs_mul, abs_neg, Nat.abs_cast, Nat.abs_cast]
    have hp : ((h : ℝ) * |t|) / x ≤ 2 * ((H : ℝ) / U) := calc
      _ ≤ ((H : ℝ) * 1) / x := by gcongr
      _ ≤ _ := by
        have hu : (U : ℝ) ≤ 2 * x := by exact_mod_cast (by omega : U ≤ 2 * x)
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) H)]
    calc
      _ = 2 * Real.pi * |(a : ℝ)| * (((h : ℝ) * |t|) / x) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)
  have hp (m : ℕ) : expo (-(a : ℝ) * h * ((m : ℝ) * t) / x) = z ^ m :=
    shift_pow a h x m t
  have h₃ := hp 3
  have h₄ := hp 4
  have h₅ := hp 5
  push_cast at h₃ h₄ h₅
  rw [h₃, h₄, h₅]
  calc
    _ = ‖b * (1 - 10 * z ^ 3 + 15 * z ^ 4 - 6 * z ^ 5)‖ := by congr 1; ring
    _ ≤ 10 * ‖1 - z‖ ^ 3 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (triple_zero (expo_unit _))
    _ ≤ _ := by
      unfold errScale
      rw [mul_assoc 10]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hd 3).trans_eq
        (mul_pow _ _ 3)) (by norm_num)

private lemma sum_error (a : ℤ) (c d U H : ℕ) (hU : 1 ≤ U)
    (α : ℕ → ℕ → ℂ) (hα : ∀ h x, ‖α h x‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (1 / 3 : ℝ) (2 / 5)) :
    ‖(∑ h ∈ Icc 1 H, ∑ x ∈ Recip.units c (U / 2) U, α h x * wave a c d h x) -
      10 * shifted a c d U H α (3 * t) + 15 * shifted a c d U H α (4 * t) -
      6 * shifted a c d U H α (5 * t)‖ ≤
        (H : ℝ) * U * (errScale a * ((H : ℝ) / U) ^ 3) := by
  have hs := errScale_nonneg a
  simp only [shifted, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans ?_
  let E := errScale a * ((H : ℝ) / U) ^ 3
  have he : 0 ≤ E := by unfold E; positivity
  calc
    _ ≤ ∑ _ ∈ Icc 1 H, ∑ _ ∈ Recip.units c (U / 2) U, E := by
      refine sum_le_sum fun h hh => (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
      apply point_error a (mem_Icc.mp hh).2 (Recip.mem_units.mp hx).1.1 hU ht
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (wave_le _ _ _ _ _)).trans (hα _ _)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Recip.units_card_le c (U / 2) U) (by positivity)) he

private lemma four_sq (u v w y : ℝ) :
    (u + v + w + y) ^ 2 ≤ 4 * (u ^ 2 + v ^ 2 + w ^ 2 + y ^ 2) := by
  linarith only [sq_nonneg (u - v), sq_nonneg (u - w), sq_nonneg (u - y),
    sq_nonneg (v - w), sq_nonneg (v - y), sq_nonneg (w - y)]

private lemma from_error {S x y z : ℂ} {E : ℝ}
    (h : ‖S - 10 * x + 15 * y - 6 * z‖ ≤ E) :
    ‖S‖ ^ 2 ≤ 900 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + E ^ 2) := by
  let b := S - 10 * x + 15 * y - 6 * z
  have hb : ‖b‖ ≤ E := h
  have hs : ‖S‖ ≤ E + 10 * ‖x‖ + 15 * ‖y‖ + 6 * ‖z‖ := calc
    _ = ‖b + 10 * x - 15 * y + 6 * z‖ := by congr 1; unfold b; ring
    _ ≤ ‖b + 10 * x - 15 * y‖ + ‖6 * z‖ := norm_add_le _ _
    _ ≤ ‖b + 10 * x‖ + ‖15 * y‖ + ‖6 * z‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖b‖ + ‖10 * x‖ + ‖15 * y‖ + ‖6 * z‖ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by norm_num [norm_mul]; linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans ((four_sq _ _ _ _).trans ?_)
  linarith only [sq_nonneg ‖x‖, sq_nonneg ‖z‖, sq_nonneg E]

private lemma sample_le {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ t, 0 ≤ f t)
    {k : ℝ} (hk : 3 ≤ k) (hk' : k ≤ 5) :
    (∫ t in (1/3:ℝ)..(2/5:ℝ), f (k * t)) ≤ ∫ t in (1:ℝ)..2, f t := by
  have hk₀ : 0 < k := by linarith
  rw [intervalIntegral.integral_comp_mul_left f hk₀.ne', smul_eq_mul]
  apply le_trans _ (intervalIntegral.integral_mono_interval
    (show (1:ℝ) ≤ k * (1 / 3) by linarith) (show k * (1 / 3) ≤ k * (2 / 5) by linarith)
    (show k * (2 / 5) ≤ 2 by linarith) (Filter.Eventually.of_forall hp)
    (hf.intervalIntegrable _ _))
  exact mul_le_of_le_one_left (intervalIntegral.integral_nonneg (by linarith)
    (fun t _ => hp t)) (inv_le_one_of_one_le₀ (by linarith))

private lemma samples {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ t, 0 ≤ f t)
    {S E : ℝ} (h : ∀ t ∈ Set.Icc (1 / 3 : ℝ) (2 / 5),
      S ≤ 900 * (f (3 * t) + f (4 * t) + f (5 * t) + E)) :
    S ≤ 40500 * (∫ t in Set.Icc (1 : ℝ) 2, f t) + 900 * E := by
  have hi (k : ℝ) :
      IntervalIntegrable (fun t => f (k * t)) volume (1/3:ℝ) (2/5:ℝ) :=
    (hf.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on (by norm_num : (1/3:ℝ) ≤ 2/5)
    (μ := volume) (f := fun _ => S) (g := fun t => 900 * (f (3*t) + f (4*t) + f (5*t) + E))
    intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _) h
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((hi 3).add (hi 4)).add (hi 5)) intervalIntegrable_const,
    intervalIntegral.integral_add ((hi 3).add (hi 4)) (hi 5),
    intervalIntegral.integral_add (hi 3) (hi 4),
    intervalIntegral.integral_const, smul_eq_mul] at hm
  have h₃ := sample_le hf hp (by norm_num : (3:ℝ) ≤ 3) (by norm_num)
  have h₄ := sample_le hf hp (by norm_num : (3:ℝ) ≤ 4) (by norm_num)
  have h₅ := sample_le hf hp (by norm_num : (3:ℝ) ≤ 5) (by norm_num)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (1:ℝ) ≤ 2)]
  linarith only [hm,h₃,h₄,h₅]

theorem shifted_bound (a : ℤ) :
    ∃ K : ℝ, 0 < K ∧ ∀ c d U H : ℕ, 1 ≤ U → 1 ≤ H →
      ∀ α : ℕ → ℕ → ℂ, (∀ h x, ‖α h x‖ ≤ 1) →
      ‖∑ h ∈ Icc 1 H, ∑ x ∈ Recip.units c (U/2) U, α h x * wave a c d h x‖ ^ 2 ≤
        K * ((∫ t in Set.Icc (1 : ℝ) 2, ‖shifted a c d U H α t‖ ^ 2) +
          (H : ℝ) ^ 2 * (U : ℝ) ^ 2 * ((H : ℝ) / U) ^ 6) := by
  let K := 40500 + 900 * errScale a ^ 2
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro c d U H hU _ α hα
  let f := fun t => ‖shifted a c d U H α t‖ ^ 2
  have hf : Continuous f := by
    unfold f shifted expo
    fun_prop
  have hp : ∀ t, 0 ≤ f t := fun _ => sq_nonneg _
  have hi : 0 ≤ ∫ t in Set.Icc (1 : ℝ) 2, f t := integral_nonneg hp
  have h₁ : 40500 ≤ K := le_add_of_nonneg_right (by positivity)
  have h₂ : 900 * errScale a ^ 2 ≤ K := le_add_of_nonneg_left (by norm_num)
  refine (samples hf hp (fun _ ht => from_error (sum_error a c d U H hU α hα ht))).trans ?_
  rw [mul_add K]
  refine add_le_add (mul_le_mul_of_nonneg_right h₁ hi) ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h₂ (by positivity))

end Dwork.Tau.Mean.Geom
