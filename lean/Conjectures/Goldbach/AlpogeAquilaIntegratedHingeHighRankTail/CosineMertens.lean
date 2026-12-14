import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank.Primes
import Conjectures.Goldbach.AlpogeAquilaIntegratedHingeHighRankTail.Defs

namespace Conjectures.Goldbach.AlpogeAquilaHighRank

open MeasureTheory Set

private noncomputable def wt (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

private noncomputable def theta (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, wt n

private lemma theta_eq_prime_sum (t : ℝ) :
    theta t = ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
  have hsets :
      (Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime = (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hk⟩, hp⟩
      exact ⟨⟨hp.one_lt.le, hk⟩, hp⟩
    · rintro ⟨⟨_, hk⟩, hp⟩
      exact ⟨⟨Nat.zero_le _, hk⟩, hp⟩
  rw [← hsets, Finset.sum_filter]
  rfl

private lemma rh_theta_raw (x : ℝ) (hx : (73.2 : ℝ) ≤ x) :
    |theta x - x| ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
  have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
  have hψ := Conjectures.Goldbach.RhSchoenfeldPsi hRH x hx
  have hθ := Conjectures.Goldbach.ExplicitPsiSubTheta x (by linarith)
  have hdiff :
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) -
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n)| ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    rw [abs_of_nonpos]
    · linarith [hθ.2]
    · linarith [hθ.1]
  have htri := abs_sub_le
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ))
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) x
  rw [theta_eq_prime_sum]
  linarith

private lemma log_le_eight_rpow_eighth {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
  have hpos : 0 < t ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ht (1 / 8 : ℝ)
  have h1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_rpow ht] at h1
  linarith

private lemma rh_theta_err {t : ℝ} (ht : 100 ≤ t) :
    |theta t - t| ≤ 100 * t ^ (3 / 4 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hraw := rh_theta_raw t (by linarith)
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hlog_le : Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := log_le_eight_rpow_eighth ht0
  have hlog_sq : (Real.log t) ^ 2 ≤ 64 * t ^ (1 / 4 : ℝ) := by
    have h1 := pow_le_pow_left₀ hlog_nn hlog_le 2
    have h2 : (8 * t ^ (1 / 8 : ℝ)) ^ 2 = 64 * t ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast ht0.le]
      norm_num
    linarith
  have hsqrt : Real.sqrt t = t ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow t
  have hterm1 : Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) ≤ 64 * t ^ (3 / 4 : ℝ) := by
    have hnum : Real.sqrt t * (Real.log t) ^ 2 ≤ 64 * t ^ (3 / 4 : ℝ) := by
      calc Real.sqrt t * (Real.log t) ^ 2
          ≤ Real.sqrt t * (64 * t ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg t)
        _ = 64 * (t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ)) := by rw [hsqrt]; ring
        _ = 64 * t ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add ht0]
            norm_num
    have hden : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    calc Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi)
        ≤ Real.sqrt t * (Real.log t) ^ 2 / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ = Real.sqrt t * (Real.log t) ^ 2 := div_one _
      _ ≤ 64 * t ^ (3 / 4 : ℝ) := hnum
  have hterm2 : Real.log 4 * Real.sqrt t ≤ 3 * t ^ (3 / 4 : ℝ) := by
    have hlog4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    have hle : Real.sqrt t ≤ t ^ (3 / 4 : ℝ) := by
      rw [hsqrt]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    calc Real.log 4 * Real.sqrt t
        ≤ 3 * Real.sqrt t := mul_le_mul_of_nonneg_right hlog4 (Real.sqrt_nonneg t)
      _ ≤ 3 * t ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left hle (by norm_num)
  have hterm3 : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ 16 * t ^ (3 / 4 : ℝ) := by
    have hpow_pos : 0 ≤ t ^ (1 / 3 : ℝ) := Real.rpow_nonneg ht0.le _
    calc 2 * t ^ (1 / 3 : ℝ) * Real.log t
        ≤ 2 * t ^ (1 / 3 : ℝ) * (8 * t ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 16 * (t ^ (1 / 3 : ℝ) * t ^ (1 / 8 : ℝ)) := by ring
      _ = 16 * t ^ (1 / 3 + 1 / 8 : ℝ) := by rw [← Real.rpow_add ht0]
      _ ≤ 16 * t ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)) (by norm_num)
  have hrpow_nn : 0 ≤ t ^ (3 / 4 : ℝ) := Real.rpow_nonneg ht0.le _
  linarith

private lemma one_le_log_of_ge_hundred {t : ℝ} (ht : 100 ≤ t) : 1 ≤ Real.log t := by
  have hexp : Real.exp 1 ≤ t := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) hexp

private lemma integral_rpow_neg_five_fourths {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∫ t in A..B, t ^ (-(5 / 4 : ℝ)) = 4 * (A ^ (-(1 / 4 : ℝ)) - B ^ (-(1 / 4 : ℝ))) := by
  have hderiv : ∀ t ∈ Set.uIcc A B,
      HasDerivAt (fun x : ℝ => -4 * x ^ (-(1 / 4 : ℝ))) (t ^ (-(5 / 4 : ℝ))) t := by
    intro t ht
    rw [Set.uIcc_of_le hAB] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 := (Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl ht0)).const_mul (-4 : ℝ)
    convert h1 using 1
    have hexp : (-(1 / 4 : ℝ) - 1 : ℝ) = -(5 / 4 : ℝ) := by norm_num
    rw [hexp]
    ring
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-(5 / 4 : ℝ))) (Set.uIcc A B) := by
    rw [Set.uIcc_of_le hAB]
    exact continuousOn_id.rpow_const fun t ht => Or.inl (by change t ≠ 0; linarith [ht.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

private lemma abel_prime_sum_upper
    {A B M0 M1 : ℝ} (hA : 100 ≤ A) (hAB : A ≤ B) (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc A B, HasDerivAt f (f' t) t)
    (hcont' : ContinuousOn f' (Set.Icc A B))
    (hf_bd : ∀ t ∈ Set.Icc A B, |f t| ≤ M0 / t)
    (hf'_bd : ∀ t ∈ Set.Icc A B, |f' t| ≤ M1 / t ^ 2) :
    ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f (k : ℝ) * wt k ≤
      (∫ t in A..B, f t) + 200 * M0 + 400 * M1 * A ^ (-(1 / 4 : ℝ)) := by
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hB100 : 100 ≤ B := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hderiv_eq : ∀ t ∈ Set.Icc A B, deriv f t = f' t :=
    fun t ht => (hderiv t ht).deriv
  have hcont_f : ContinuousOn f (Set.Icc A B) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hint_df : IntegrableOn (deriv f) (Set.Icc A B) :=
    hcont'.integrableOn_Icc.congr_fun (fun t ht => (hderiv_eq t ht).symm) measurableSet_Icc
  have he := sum_mul_eq_sub_sub_integral_mul wt hApos.le hAB
    (f := f) (fun t ht => (hderiv t ht).differentiableAt) hint_df
  change (∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f (k : ℝ) * wt k) =
    f B * theta B - f A * theta A - ∫ t in Set.Ioc A B, deriv f t * theta t at he
  have h_int_theta : IntegrableOn (fun t => deriv f t * theta t) (Set.Ioc A B) :=
    (integrableOn_mul_sum_Icc wt hApos.le (m := 0) hint_df).mono_set Set.Ioc_subset_Icc_self
  have h_cont_f't : ContinuousOn (fun t => f' t * t) (Set.Icc A B) :=
    hcont'.mul continuousOn_id
  have h_int_t : IntegrableOn (fun t => deriv f t * t) (Set.Ioc A B) := by
    refine (h_cont_f't.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hderiv_eq t (Set.Ioc_subset_Icc_self ht)]
  have h_int_err : IntegrableOn (fun t => deriv f t * (theta t - t)) (Set.Ioc A B) := by
    have hsub := h_int_theta.sub h_int_t
    refine hsub.congr_fun ?_ measurableSet_Ioc
    intro t _
    change deriv f t * theta t - deriv f t * t = deriv f t * (theta t - t)
    ring
  have h_split_int :
      ∫ t in Set.Ioc A B, deriv f t * theta t =
        (∫ t in Set.Ioc A B, deriv f t * t) +
        (∫ t in Set.Ioc A B, deriv f t * (theta t - t)) := by
    rw [← integral_add h_int_t h_int_err]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    ring
  have h_main_int :
      f B * B - f A * A - ∫ t in Set.Ioc A B, deriv f t * t = ∫ t in A..B, f t := by
    have h1 : ∫ t in Set.Ioc A B, deriv f t * t = ∫ t in A..B, f' t * t := by
      rw [← intervalIntegral.integral_of_le hAB]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hAB] at ht
      rw [hderiv_eq t ht]
    rw [h1]
    have hftc :
        ∫ t in A..B, (f' t * t + f t) = f B * B - f A * A := by
      have hd : ∀ t ∈ Set.uIcc A B,
          HasDerivAt (fun x => f x * x) (f' t * t + f t) t := by
        intro t ht
        rw [Set.uIcc_of_le hAB] at ht
        have h1 : HasDerivAt (fun x => f x * x) (f' t * t + f t * 1) t :=
          (hderiv t ht).mul (hasDerivAt_id t)
        exact h1.congr_deriv (by ring)
      have hi : IntervalIntegrable (fun t => f' t * t + f t) volume A B :=
        (h_cont_f't.add hcont_f).intervalIntegrable_of_Icc hAB
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    have hadd :
        ∫ t in A..B, (f' t * t + f t) =
          (∫ t in A..B, f' t * t) + (∫ t in A..B, f t) :=
      intervalIntegral.integral_add (h_cont_f't.intervalIntegrable_of_Icc hAB)
        (hcont_f.intervalIntegrable_of_Icc hAB)
    linarith
  have h_bd_B : f B * (theta B - B) ≤ 100 * M0 := by
    have h1 : |f B * (theta B - B)| ≤ 100 * M0 := by
      rw [abs_mul]
      have hfB := hf_bd B ⟨hAB, le_rfl⟩
      have heB := rh_theta_err hB100
      have hpow : B ^ (3 / 4 : ℝ) ≤ B := by
        calc B ^ (3 / 4 : ℝ) ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
          _ = B := Real.rpow_one B
      calc |f B| * |theta B - B|
          ≤ (M0 / B) * (100 * B ^ (3 / 4 : ℝ)) :=
            mul_le_mul hfB heB (abs_nonneg _) (by positivity)
        _ ≤ (M0 / B) * (100 * B) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 100 * M0 := by field_simp
    exact (le_abs_self _).trans h1
  have h_bd_A : -(f A * (theta A - A)) ≤ 100 * M0 := by
    have h1 : |f A * (theta A - A)| ≤ 100 * M0 := by
      rw [abs_mul]
      have hfA := hf_bd A ⟨le_rfl, hAB⟩
      have heA := rh_theta_err hA
      have hpow : A ^ (3 / 4 : ℝ) ≤ A := by
        calc A ^ (3 / 4 : ℝ) ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
          _ = A := Real.rpow_one A
      calc |f A| * |theta A - A|
          ≤ (M0 / A) * (100 * A ^ (3 / 4 : ℝ)) :=
            mul_le_mul hfA heA (abs_nonneg _) (by positivity)
        _ ≤ (M0 / A) * (100 * A) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 100 * M0 := by field_simp
    exact (neg_le_abs _).trans h1
  have h_int_dom : IntegrableOn (fun t : ℝ => 100 * M1 * t ^ (-(5 / 4 : ℝ))) (Set.Ioc A B) := by
    apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
    refine (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht =>
      Or.inl (by change t ≠ 0; linarith [ht.1]))).integrableOn_Icc
  have h_err_int_le :
      -(∫ t in Set.Ioc A B, deriv f t * (theta t - t)) ≤
        400 * M1 * A ^ (-(1 / 4 : ℝ)) := by
    rw [← integral_neg]
    have hmono :
        ∫ t in Set.Ioc A B, -(deriv f t * (theta t - t)) ≤
          ∫ t in Set.Ioc A B, 100 * M1 * t ^ (-(5 / 4 : ℝ)) := by
      refine setIntegral_mono_on h_int_err.neg h_int_dom measurableSet_Ioc fun t ht => ?_
      have htIcc : t ∈ Set.Icc A B := Set.Ioc_subset_Icc_self ht
      have ht100 : 100 ≤ t := hA.trans htIcc.1
      have ht0 : 0 < t := by linarith
      have h1 : -(deriv f t * (theta t - t)) ≤ |f' t| * |theta t - t| := by
        rw [hderiv_eq t htIcc, ← abs_mul]
        exact neg_le_abs _
      have h2 : |f' t| * |theta t - t| ≤ (M1 / t ^ 2) * (100 * t ^ (3 / 4 : ℝ)) :=
        mul_le_mul (hf'_bd t htIcc) (rh_theta_err ht100) (abs_nonneg _) (by positivity)
      have h3 : (M1 / t ^ 2) * (100 * t ^ (3 / 4 : ℝ)) = 100 * M1 * t ^ (-(5 / 4 : ℝ)) := by
        have hr : t ^ (3 / 4 : ℝ) / t ^ 2 = t ^ (-(5 / 4 : ℝ)) := by
          rw [← Real.rpow_two, ← Real.rpow_sub ht0]
          norm_num
        calc (M1 / t ^ 2) * (100 * t ^ (3 / 4 : ℝ))
            = 100 * M1 * (t ^ (3 / 4 : ℝ) / t ^ 2) := by ring
          _ = 100 * M1 * t ^ (-(5 / 4 : ℝ)) := by rw [hr]
      linarith
    have heval :
        ∫ t in Set.Ioc A B, 100 * M1 * t ^ (-(5 / 4 : ℝ)) =
          400 * M1 * (A ^ (-(1 / 4 : ℝ)) - B ^ (-(1 / 4 : ℝ))) := by
      rw [← intervalIntegral.integral_of_le hAB, intervalIntegral.integral_const_mul,
        integral_rpow_neg_five_fourths hApos hAB]
      ring
    have hBnn : 0 ≤ B ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hBpos.le _
    calc ∫ t in Set.Ioc A B, -(deriv f t * (theta t - t))
        ≤ 400 * M1 * (A ^ (-(1 / 4 : ℝ)) - B ^ (-(1 / 4 : ℝ))) := by linarith
      _ ≤ 400 * M1 * A ^ (-(1 / 4 : ℝ)) := by nlinarith
  have h_decomp :
      f B * theta B - f A * theta A - ∫ t in Set.Ioc A B, deriv f t * theta t =
        (f B * B - f A * A - ∫ t in Set.Ioc A B, deriv f t * t) +
        f B * (theta B - B) - f A * (theta A - A) -
        ∫ t in Set.Ioc A B, deriv f t * (theta t - t) := by
    rw [h_split_int]
    ring
  rw [he, h_decomp, h_main_int]
  linarith

private lemma sum_filter_Ioc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ p ∈ (Finset.Ioc a c).filter Nat.Prime, f p =
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, f p) +
      (∑ p ∈ (Finset.Ioc b c).filter Nat.Prime, f p) := by
  have hunion :
      (Finset.Ioc a c).filter Nat.Prime =
        (Finset.Ioc a b).filter Nat.Prime ∪ (Finset.Ioc b c).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
    constructor
    · rintro ⟨⟨hap, hpc⟩, hp⟩
      by_cases hpb : p ≤ b
      · exact Or.inl ⟨⟨hap, hpb⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hpc⟩, hp⟩
    · rintro (⟨⟨hap, hpb⟩, hp⟩ | ⟨⟨hbp, hpc⟩, hp⟩)
      · exact ⟨⟨hap, by omega⟩, hp⟩
      · exact ⟨⟨by omega, hpc⟩, hp⟩
  have hdisj :
      Disjoint ((Finset.Ioc a b).filter Nat.Prime) ((Finset.Ioc b c).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    omega
  rw [hunion, Finset.sum_union hdisj]

private lemma sum_inv_prime_Ioc_large {A B : ℝ} (hA : 100 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log B / Real.log A) + 1000 := by
  let f : ℝ → ℝ := fun t => 1 / (t * Real.log t)
  let f' : ℝ → ℝ := fun t => -(Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
  have hApos : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hlogA : 1 ≤ Real.log A := one_le_log_of_ge_hundred hA
  have hlogB : 1 ≤ Real.log B := one_le_log_of_ge_hundred (hA.trans hAB)
  have hderiv : ∀ t ∈ Set.Icc A B, HasDerivAt f (f' t) t := by
    intro t ht
    have ht100 : 100 ≤ t := hA.trans ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred ht100
    have hlt0 : Real.log t ≠ 0 := by linarith
    have hden0 : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlt0
    have hprod : HasDerivAt (fun x => x * Real.log x) (Real.log t + 1) t := by
      have h1 : HasDerivAt (fun x => x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
      exact h1.congr_deriv (by field_simp)
    have hinv : HasDerivAt f ((0 * (t * Real.log t) - 1 * (Real.log t + 1)) / (t * Real.log t) ^ 2) t :=
      (hasDerivAt_const t (1 : ℝ)).div hprod hden0
    exact hinv.congr_deriv (by dsimp [f']; field_simp; ring)
  have hcont' : ContinuousOn f' (Set.Icc A B) := by
    have hnum : ContinuousOn (fun t : ℝ => -(Real.log t + 1)) (Set.Icc A B) :=
      ((Real.continuousOn_log.mono fun t ht => by
        change t ≠ 0; linarith [ht.1]).add continuousOn_const).neg
    have hden : ContinuousOn (fun t : ℝ => t ^ 2 * (Real.log t) ^ 2) (Set.Icc A B) :=
      (continuousOn_id.pow 2).mul
        ((Real.continuousOn_log.mono fun t ht => by
          change t ≠ 0; linarith [ht.1]).pow 2)
    refine hnum.div hden fun t ht => ?_
    have ht100 : 100 ≤ t := hA.trans ht.1
    have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred ht100
    positivity
  have hf_bd : ∀ t ∈ Set.Icc A B, |f t| ≤ 1 / t := by
    intro t ht
    have ht100 : 100 ≤ t := hA.trans ht.1
    have ht0 : 0 < t := by linarith
    have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred ht100
    dsimp [f]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one ht0 (by nlinarith)
  have hf'_bd : ∀ t ∈ Set.Icc A B, |f' t| ≤ 2 / t ^ 2 := by
    intro t ht
    have ht100 : 100 ≤ t := hA.trans ht.1
    have ht0 : 0 < t := by linarith
    have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred ht100
    dsimp [f']
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (Real.log t - 1)]
  have hsum_eq :
      ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f (k : ℝ) * wt k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases hp : k.Prime
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp.two_le
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      simp only [hp, ite_true, wt, f]
      field_simp
    · simp [hp, wt]
  have hint_f : ∫ t in A..B, f t = Real.log (Real.log B / Real.log A) := by
    have hd : ∀ t ∈ Set.uIcc A B,
        HasDerivAt (fun x => Real.log (Real.log x)) (f t) t := by
      intro t ht
      rw [Set.uIcc_of_le hAB] at ht
      have ht100 : 100 ≤ t := hA.trans ht.1
      have ht0 : t ≠ 0 := by linarith
      have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred ht100
      have h1 : HasDerivAt (fun x => Real.log (Real.log x)) ((Real.log t)⁻¹ * t⁻¹) t :=
        (Real.hasDerivAt_log (by linarith : Real.log t ≠ 0)).comp t (Real.hasDerivAt_log ht0)
      exact h1.congr_deriv (by dsimp [f]; field_simp)
    have hcf : ContinuousOn f (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hAB]
      exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcf.intervalIntegrable,
      Real.log_div (by linarith) (by linarith)]
  have habel := abel_prime_sum_upper hA hAB zero_le_one (by norm_num) hderiv hcont' hf_bd hf'_bd
  have hApow : A ^ (-(1 / 4 : ℝ)) ≤ 1 := by
    calc A ^ (-(1 / 4 : ℝ)) ≤ A ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
      _ = 1 := Real.rpow_zero A
  rw [hsum_eq]
  rw [hint_f] at habel
  linarith

private lemma sum_inv_prime_Ioc_le_cap {a b : ℕ} :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ (b : ℝ) := by
  calc ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        rw [div_le_one (by linarith)]
        linarith
    _ = (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) := by simp
    _ ≤ ((Finset.Ioc a b).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
    _ = ((b - a : ℕ) : ℝ) := by rw [Nat.card_Ioc]
    _ ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b a

theorem sum_inv_prime_Ioc_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B : ℝ), 2 ≤ A → A ≤ B →
      ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log B / Real.log A) + C := by
  refine ⟨1100, by norm_num, fun A B hA hAB => ?_⟩
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  have hlog_nn : 0 ≤ Real.log (Real.log B / Real.log A) := by
    apply Real.log_nonneg
    rw [one_le_div hlogA]
    exact Real.log_le_log (by linarith) hAB
  by_cases hB100 : B ≤ 100
  · have hfl : ⌊B⌋₊ ≤ 100 := by
      have h1 : ⌊B⌋₊ ≤ ⌊(100 : ℝ)⌋₊ := Nat.floor_mono hB100
      simpa using h1
    have hle : (⌊B⌋₊ : ℝ) ≤ 100 := by exact_mod_cast hfl
    have hcap := sum_inv_prime_Ioc_le_cap (a := ⌊A⌋₊) (b := ⌊B⌋₊)
    linarith
  · by_cases hA100 : 100 ≤ A
    · have hmain := sum_inv_prime_Ioc_large hA100 hAB
      linarith
    · have hA_lt : A ≤ 100 := le_of_not_ge hA100
      have h100_lt : 100 ≤ B := le_of_not_ge hB100
      have hflA : ⌊A⌋₊ ≤ ⌊(100 : ℝ)⌋₊ := Nat.floor_mono hA_lt
      have hflB : ⌊(100 : ℝ)⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono h100_lt
      rw [sum_filter_Ioc_split hflA hflB]
      have hpart1 :
          ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊(100 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 100 := by
        have h1 := sum_inv_prime_Ioc_le_cap (a := ⌊A⌋₊) (b := ⌊(100 : ℝ)⌋₊)
        have hfl100 : (⌊(100 : ℝ)⌋₊ : ℝ) = 100 := by norm_num
        linarith
      have hpart2 := sum_inv_prime_Ioc_large (A := 100) (B := B) le_rfl h100_lt
      have hlog_mono :
          Real.log (Real.log B / Real.log 100) ≤ Real.log (Real.log B / Real.log A) := by
        have hlog100 : 0 < Real.log 100 := Real.log_pos (by norm_num)
        refine Real.log_le_log (div_pos hlogB hlog100) ?_
        exact div_le_div_of_nonneg_left hlogB.le hlogA (Real.log_le_log (by linarith) hA_lt)
      linarith

private lemma sum_inv_prime_le_of_two_le (a : ℕ) {B : ℝ} (hB : 2 ≤ B) :
    ∑ p ∈ (Finset.Ioc a ⌊B⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log B / Real.log 2) + 1101 := by
  have hsub :
      (Finset.Ioc a ⌊B⌋₊).filter Nat.Prime ⊆ (Finset.Ioc 0 ⌊B⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have h1 :
      ∑ p ∈ (Finset.Ioc a ⌊B⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Ioc 0 ⌊B⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
  have h2le : 2 ≤ ⌊B⌋₊ := by
    have hfl : ⌊(2 : ℝ)⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hB
    simpa using hfl
  rw [sum_filter_Ioc_split (a := 0) (b := 2) (c := ⌊B⌋₊) (by omega) h2le] at h1
  have hsmall : ∑ p ∈ (Finset.Ioc 0 2).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 1 := by
    have hs : (Finset.Ioc 0 2).filter Nat.Prime ⊆ ({2} : Finset ℕ) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton] at hp ⊢
      have := hp.2.two_le
      omega
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hs (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      fun p _ _ => by positivity
    simp only [Finset.sum_singleton] at hsum
    push_cast at hsum
    linarith
  have hbig :
      ∑ p ∈ (Finset.Ioc 2 ⌊B⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log B / Real.log 2) + 1100 := by
    have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [← hfl2]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
    have hlog_nn : 0 ≤ Real.log (Real.log B / Real.log 2) := by
      apply Real.log_nonneg
      rw [one_le_div hlog2]
      exact Real.log_le_log (by norm_num) hB
    by_cases hB100 : B ≤ 100
    · have hfl : ⌊B⌋₊ ≤ 100 := by
        have := Nat.floor_mono hB100
        simpa using this
      have hle : (⌊B⌋₊ : ℝ) ≤ 100 := by exact_mod_cast hfl
      have hcap := sum_inv_prime_Ioc_le_cap (a := ⌊(2 : ℝ)⌋₊) (b := ⌊B⌋₊)
      linarith
    · have h100_le : 100 ≤ B := le_of_not_ge hB100
      have hflA : ⌊(2 : ℝ)⌋₊ ≤ ⌊(100 : ℝ)⌋₊ := Nat.floor_mono (by norm_num)
      have hflB : ⌊(100 : ℝ)⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono h100_le
      rw [sum_filter_Ioc_split hflA hflB]
      have hpart1 :
          ∑ p ∈ (Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊(100 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 100 := by
        have hcap := sum_inv_prime_Ioc_le_cap (a := ⌊(2 : ℝ)⌋₊) (b := ⌊(100 : ℝ)⌋₊)
        have hfl100 : (⌊(100 : ℝ)⌋₊ : ℝ) = 100 := by norm_num
        linarith
      have hpart2 := sum_inv_prime_Ioc_large (A := 100) (B := B) le_rfl h100_le
      have hlog_mono :
          Real.log (Real.log B / Real.log 100) ≤ Real.log (Real.log B / Real.log 2) := by
        have hlog100 : 0 < Real.log 100 := Real.log_pos (by norm_num)
        refine Real.log_le_log (div_pos hlogB hlog100) ?_
        exact div_le_div_of_nonneg_left hlogB.le hlog2 (Real.log_le_log (by norm_num) (by norm_num))
      linarith
  linarith

theorem sum_inv_prime_tail_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (N T : ℕ), 2 ≤ N → 1 ≤ T →
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (T : ℝ))⌋₊ N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (T : ℝ) + C := by
  obtain ⟨C1, hC1pos, hC1⟩ := sum_inv_prime_Ioc_upper
  refine ⟨max C1 1101, lt_of_lt_of_le hC1pos (le_max_left _ _), fun N T hN hT => ?_⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : 0 < (T : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let X : ℝ := (N : ℝ) ^ (1 / (T : ℝ))
  have hXpos : 0 < X := Real.rpow_pos_of_pos hNpos _
  have hXN : X ≤ (N : ℝ) := by
    calc X = (N : ℝ) ^ (1 / (T : ℝ)) := rfl
      _ ≤ (N : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          exact div_le_one_of_le₀ hT1 hTpos.le
      _ = (N : ℝ) := Real.rpow_one _
  have hlogX : Real.log X = Real.log (N : ℝ) / (T : ℝ) := by
    dsimp [X]
    rw [Real.log_rpow hNpos]
    ring
  have hflN : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
  by_cases hX2 : 2 ≤ X
  · have hmain := hC1 X (N : ℝ) hX2 hXN
    rw [hflN] at hmain
    have hrat : Real.log (N : ℝ) / Real.log X = (T : ℝ) := by
      rw [hlogX]
      field_simp
    rw [hrat] at hmain
    linarith [le_max_left C1 1101]
  · have hXlt : X < 2 := lt_of_not_ge hX2
    have hmain := sum_inv_prime_le_of_two_le ⌊X⌋₊ hN2
    rw [hflN] at hmain
    have hlog_lt : Real.log (N : ℝ) / (T : ℝ) < Real.log 2 := by
      rw [← hlogX]
      exact Real.log_lt_log hXpos hXlt
    have hrat_lt : Real.log (N : ℝ) / Real.log 2 ≤ (T : ℝ) := by
      rw [div_le_iff₀ hlog2]
      have h1 : Real.log (N : ℝ) < Real.log 2 * (T : ℝ) := (div_lt_iff₀ hTpos).mp hlog_lt
      linarith
    have hlog_le : Real.log (Real.log (N : ℝ) / Real.log 2) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (div_pos hlogN hlog2) hrat_lt
    linarith [le_max_right C1 1101]

private lemma cosine_integral_bound {A B ω : ℝ}
    (hA : 100 ≤ A) (hAB : A ≤ B) (hω : 0 < ω)
    (hωA : 2 * Real.pi ≤ ω * Real.log A) :
    ∫ t in A..B, (-2 * Real.cos (ω * Real.log t) / (t * Real.log t)) ≤ 3 := by
  let g : ℝ → ℝ := fun t => -2 * Real.cos (ω * Real.log t) / (t * Real.log t)
  let r : ℝ → ℝ := fun t => 2 * Real.sin (ω * Real.log t) / (ω * t * (Real.log t) ^ 2)
  let H : ℝ → ℝ := fun t => -2 * Real.sin (ω * Real.log t) / (ω * Real.log t)
  have hlogA : 1 ≤ Real.log A := one_le_log_of_ge_hundred hA
  have hlogB : 1 ≤ Real.log B := one_le_log_of_ge_hundred (hA.trans hAB)
  have hωB : 2 * Real.pi ≤ ω * Real.log B := by
    calc 2 * Real.pi ≤ ω * Real.log A := hωA
      _ ≤ ω * Real.log B := mul_le_mul_of_nonneg_left
          (Real.log_le_log (by linarith) hAB) hω.le
  have hdH : ∀ t ∈ Set.uIcc A B, HasDerivAt H (g t + r t) t := by
    intro t ht
    rw [Set.uIcc_of_le hAB] at ht
    have ht100 : 100 ≤ t := hA.trans ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred ht100
    have hlt0 : Real.log t ≠ 0 := by linarith
    have hωlt0 : ω * Real.log t ≠ 0 := mul_ne_zero hω.ne' hlt0
    have hd_arg : HasDerivAt (fun x => ω * Real.log x) (ω / t) t := by
      have h1 : HasDerivAt (fun x => ω * Real.log x) (ω * t⁻¹) t :=
        (Real.hasDerivAt_log ht0).const_mul ω
      exact h1.congr_deriv (by ring)
    have hd_num : HasDerivAt (fun x => -2 * Real.sin (ω * Real.log x))
        (-2 * Real.cos (ω * Real.log t) * (ω / t)) t := by
      have h1 : HasDerivAt (fun x => -2 * Real.sin (ω * Real.log x))
          (-2 * (Real.cos (ω * Real.log t) * (ω / t))) t :=
        ((Real.hasDerivAt_sin (ω * Real.log t)).comp t hd_arg).const_mul (-2 : ℝ)
      exact h1.congr_deriv (by ring)
    have hd_div := hd_num.div hd_arg hωlt0
    exact hd_div.congr_deriv (by dsimp [g, r]; field_simp; ring)
  have hcont_log : ContinuousOn Real.log (Set.Icc A B) :=
    Real.continuousOn_log.mono fun t ht => by change t ≠ 0; linarith [ht.1]
  have hcont_g : ContinuousOn g (Set.Icc A B) := by
    have hnum : ContinuousOn (fun t : ℝ => -2 * Real.cos (ω * Real.log t)) (Set.Icc A B) :=
      continuousOn_const.mul (Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hcont_log))
    have hden : ContinuousOn (fun t : ℝ => t * Real.log t) (Set.Icc A B) :=
      continuousOn_id.mul hcont_log
    refine hnum.div hden fun t ht => ?_
    have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred (hA.trans ht.1)
    have ht0 : 0 < t := by linarith [ht.1]
    positivity
  have hcont_r : ContinuousOn r (Set.Icc A B) := by
    have hnum : ContinuousOn (fun t : ℝ => 2 * Real.sin (ω * Real.log t)) (Set.Icc A B) :=
      continuousOn_const.mul (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hcont_log))
    have hden : ContinuousOn (fun t : ℝ => ω * t * (Real.log t) ^ 2) (Set.Icc A B) :=
      (continuousOn_const.mul continuousOn_id).mul (hcont_log.pow 2)
    refine hnum.div hden fun t ht => ?_
    have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred (hA.trans ht.1)
    have ht0 : 0 < t := by linarith [ht.1]
    positivity
  have hftc : ∫ t in A..B, (g t + r t) = H B - H A :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdH
      ((hcont_g.add hcont_r).intervalIntegrable_of_Icc hAB)
  have hsplit : ∫ t in A..B, (g t + r t) = (∫ t in A..B, g t) + (∫ t in A..B, r t) :=
    intervalIntegral.integral_add (hcont_g.intervalIntegrable_of_Icc hAB)
      (hcont_r.intervalIntegrable_of_Icc hAB)
  have hHB : |H B| ≤ 1 := by
    dsimp [H]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos (by positivity : 0 < ω * Real.log B)]
    have hsin : |Real.sin (ω * Real.log B)| ≤ 1 := Real.abs_sin_le_one _
    have hden : (2 : ℝ) ≤ ω * Real.log B := by linarith [Real.pi_gt_three]
    rw [div_le_one (by positivity)]
    linarith
  have hHA : |H A| ≤ 1 := by
    dsimp [H]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos (by positivity : 0 < ω * Real.log A)]
    have hsin : |Real.sin (ω * Real.log A)| ≤ 1 := Real.abs_sin_le_one _
    have hden : (2 : ℝ) ≤ ω * Real.log A := by linarith [Real.pi_gt_three]
    rw [div_le_one (by positivity)]
    linarith
  let dom : ℝ → ℝ := fun t => 2 / (ω * t * (Real.log t) ^ 2)
  have hcont_dom : ContinuousOn dom (Set.Icc A B) := by
    have hnum : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Set.Icc A B) := continuousOn_const
    have hden : ContinuousOn (fun t : ℝ => ω * t * (Real.log t) ^ 2) (Set.Icc A B) :=
      (continuousOn_const.mul continuousOn_id).mul (hcont_log.pow 2)
    refine hnum.div hden fun t ht => ?_
    have hlt0 : 0 < Real.log t := by linarith [one_le_log_of_ge_hundred (hA.trans ht.1)]
    have ht0 : 0 < t := by linarith [ht.1]
    exact ne_of_gt (by positivity)
  have hneg_r : -(∫ t in A..B, r t) ≤ ∫ t in A..B, dom t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hAB
      (hcont_r.neg.intervalIntegrable_of_Icc hAB)
      (hcont_dom.intervalIntegrable_of_Icc hAB) fun t ht => ?_
    have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred (hA.trans ht.1)
    have ht0 : 0 < t := by linarith [ht.1]
    have hden_pos : 0 < ω * t * (Real.log t) ^ 2 := by positivity
    dsimp [r, dom]
    rw [← neg_div]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hsin : -1 ≤ Real.sin (ω * Real.log t) := Real.neg_one_le_sin _
    linarith
  have hint_dom : ∫ t in A..B, dom t = 2 / (ω * Real.log A) - 2 / (ω * Real.log B) := by
    have hdK : ∀ t ∈ Set.uIcc A B,
        HasDerivAt (fun x => -2 / (ω * Real.log x)) (dom t) t := by
      intro t ht
      rw [Set.uIcc_of_le hAB] at ht
      have ht100 : 100 ≤ t := hA.trans ht.1
      have ht0 : t ≠ 0 := by linarith
      have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred ht100
      have hωlt0 : ω * Real.log t ≠ 0 := mul_ne_zero hω.ne' (by linarith)
      have hd_arg : HasDerivAt (fun x => ω * Real.log x) (ω / t) t := by
        have h1 : HasDerivAt (fun x => ω * Real.log x) (ω * t⁻¹) t :=
          (Real.hasDerivAt_log ht0).const_mul ω
        exact h1.congr_deriv (by ring)
      have hd_div : HasDerivAt (fun x => -2 / (ω * Real.log x))
          ((0 * (ω * Real.log t) - (-2) * (ω / t)) / (ω * Real.log t) ^ 2) t :=
        (hasDerivAt_const t (-2 : ℝ)).div hd_arg hωlt0
      exact hd_div.congr_deriv (by dsimp [dom]; field_simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdK (hcont_dom.intervalIntegrable_of_Icc hAB)]
    ring
  have hdom_le : ∫ t in A..B, dom t ≤ 1 := by
    rw [hint_dom]
    have h1 : 2 / (ω * Real.log A) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    have h2 : 0 ≤ 2 / (ω * Real.log B) := by positivity
    linarith
  have hHB_le : H B ≤ 1 := (le_abs_self _).trans hHB
  have hHA_le : -H A ≤ 1 := (neg_le_abs _).trans hHA
  change ∫ t in A..B, g t ≤ 3
  linarith

private lemma cosine_prime_sum_upper {A B ω : ℝ}
    (hA : 100 ≤ A) (hAB : A ≤ B) (hω : 0 < ω)
    (hωA : 2 * Real.pi ≤ ω * Real.log A) :
    ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime,
      (-2 * Real.cos (ω * Real.log (p : ℝ)) / (p : ℝ)) ≤
      403 + 400 * (2 * ω + 4) * A ^ (-(1 / 4 : ℝ)) := by
  let g : ℝ → ℝ := fun t => -2 * Real.cos (ω * Real.log t) / (t * Real.log t)
  let g' : ℝ → ℝ := fun t =>
    2 * ω * Real.sin (ω * Real.log t) / (t ^ 2 * Real.log t) +
      2 * Real.cos (ω * Real.log t) * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
  have hderiv : ∀ t ∈ Set.Icc A B, HasDerivAt g (g' t) t := by
    intro t ht
    have ht100 : 100 ≤ t := hA.trans ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred ht100
    have hlt0 : Real.log t ≠ 0 := by linarith
    have hden0 : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlt0
    have hd_arg : HasDerivAt (fun x => ω * Real.log x) (ω / t) t := by
      have h1 : HasDerivAt (fun x => ω * Real.log x) (ω * t⁻¹) t :=
        (Real.hasDerivAt_log ht0).const_mul ω
      exact h1.congr_deriv (by ring)
    have hd_num : HasDerivAt (fun x => -2 * Real.cos (ω * Real.log x))
        (2 * ω * Real.sin (ω * Real.log t) / t) t := by
      have h1 : HasDerivAt (fun x => -2 * Real.cos (ω * Real.log x))
          (-2 * (-Real.sin (ω * Real.log t) * (ω / t))) t :=
        ((Real.hasDerivAt_cos (ω * Real.log t)).comp t hd_arg).const_mul (-2 : ℝ)
      exact h1.congr_deriv (by ring)
    have hd_den : HasDerivAt (fun x => x * Real.log x) (Real.log t + 1) t := by
      have h1 : HasDerivAt (fun x => x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
      exact h1.congr_deriv (by field_simp)
    have hd_div := hd_num.div hd_den hden0
    exact hd_div.congr_deriv (by dsimp [g']; field_simp; ring)
  have hcont_log : ContinuousOn Real.log (Set.Icc A B) :=
    Real.continuousOn_log.mono fun t ht => by change t ≠ 0; linarith [ht.1]
  have hcont' : ContinuousOn g' (Set.Icc A B) := by
    have hc1 : ContinuousOn
        (fun t : ℝ => 2 * ω * Real.sin (ω * Real.log t) / (t ^ 2 * Real.log t)) (Set.Icc A B) := by
      refine (continuousOn_const.mul
        (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hcont_log))).div
        ((continuousOn_id.pow 2).mul hcont_log) fun t ht => ?_
      have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred (hA.trans ht.1)
      have ht0 : 0 < t := by linarith [ht.1]
      positivity
    have hc2 : ContinuousOn
        (fun t : ℝ => 2 * Real.cos (ω * Real.log t) * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
        (Set.Icc A B) := by
      refine ((continuousOn_const.mul
        (Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hcont_log))).mul
        (hcont_log.add continuousOn_const)).div
        ((continuousOn_id.pow 2).mul (hcont_log.pow 2)) fun t ht => ?_
      have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred (hA.trans ht.1)
      have ht0 : 0 < t := by linarith [ht.1]
      positivity
    exact hc1.add hc2
  have hf_bd : ∀ t ∈ Set.Icc A B, |g t| ≤ 2 / t := by
    intro t ht
    have ht100 : 100 ≤ t := hA.trans ht.1
    have ht0 : 0 < t := by linarith
    have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred ht100
    dsimp [g]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos (by positivity : 0 < t * Real.log t)]
    have hcos : |Real.cos (ω * Real.log t)| ≤ 1 := Real.abs_cos_le_one _
    calc 2 * |Real.cos (ω * Real.log t)| / (t * Real.log t)
        ≤ 2 * 1 / (t * Real.log t) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 / (t * Real.log t) := by ring
      _ ≤ 2 / t := div_le_div_of_nonneg_left (by norm_num) ht0 (by nlinarith)
  have hf'_bd : ∀ t ∈ Set.Icc A B, |g' t| ≤ (2 * ω + 4) / t ^ 2 := by
    intro t ht
    have ht100 : 100 ≤ t := hA.trans ht.1
    have ht0 : 0 < t := by linarith
    have hlt1 : 1 ≤ Real.log t := one_le_log_of_ge_hundred ht100
    dsimp [g']
    have htri := abs_add_le
      (2 * ω * Real.sin (ω * Real.log t) / (t ^ 2 * Real.log t))
      (2 * Real.cos (ω * Real.log t) * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
    have ht1 : |2 * ω * Real.sin (ω * Real.log t) / (t ^ 2 * Real.log t)| ≤ 2 * ω / t ^ 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ω),
        abs_of_pos (by positivity : 0 < t ^ 2 * Real.log t)]
      have hsin : |Real.sin (ω * Real.log t)| ≤ 1 := Real.abs_sin_le_one _
      calc 2 * ω * |Real.sin (ω * Real.log t)| / (t ^ 2 * Real.log t)
          ≤ 2 * ω * 1 / (t ^ 2 * Real.log t) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsin (by positivity))
              (by positivity)
        _ = 2 * ω / (t ^ 2 * Real.log t) := by ring
        _ ≤ 2 * ω / t ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have ht2 :
        |2 * Real.cos (ω * Real.log t) * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)| ≤
          4 / t ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.log t + 1),
        abs_of_pos (by positivity : 0 < t ^ 2 * (Real.log t) ^ 2)]
      have hcos : |Real.cos (ω * Real.log t)| ≤ 1 := Real.abs_cos_le_one _
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 2 * |Real.cos (ω * Real.log t)| * (Real.log t + 1) ≤ 4 * (Real.log t) ^ 2 := by
        have h2 : 2 * |Real.cos (ω * Real.log t)| * (Real.log t + 1) ≤ 2 * 1 * (Real.log t + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith [sq_nonneg (Real.log t - 1)]
      nlinarith
    have hsum : (2 * ω + 4) / t ^ 2 = 2 * ω / t ^ 2 + 4 / t ^ 2 := by ring
    linarith
  have hsum_eq :
      ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime,
        (-2 * Real.cos (ω * Real.log (p : ℝ)) / (p : ℝ)) =
        ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, g (k : ℝ) * wt k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases hp : k.Prime
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp.two_le
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hlogk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      simp only [hp, ite_true, wt, g]
      field_simp
    · simp [hp, wt]
  have habel := abel_prime_sum_upper hA hAB (by norm_num) (by positivity) hderiv hcont' hf_bd hf'_bd
  have hint := cosine_integral_bound hA hAB hω hωA
  rw [hsum_eq]
  linarith

private lemma eight_mul_le_exp_of_large {u : ℝ} (hu : 2000000 ≤ u) :
    8 * u ≤ Real.exp u := by
  have h1 : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp (u / 2)
  have h2 : (u / 2 + 1) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have h3 : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h3] at h2
  nlinarith

private lemma log_eight_mul_le_div_201 {u : ℝ} (hu : 2000000 ≤ u) :
    201 * Real.log (8 * u) ≤ u := by
  have h1 : u / 402 + 1 ≤ Real.exp (u / 402) := Real.add_one_le_exp (u / 402)
  have h2 : (u / 402 + 1) ^ 2 ≤ (Real.exp (u / 402)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have h3 : (Real.exp (u / 402)) ^ 2 = Real.exp (u / 201) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h3] at h2
  have h4 : 8 * u ≤ Real.exp (u / 201) := by nlinarith
  have h5 := Real.log_le_log (by linarith : 0 < 8 * u) h4
  rw [Real.log_exp] at h5
  linarith

theorem sum_sinSq_div_prime_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ), 2 ≤ N → 1 ≤ m →
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ N).filter Nat.Prime,
        4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / (p : ℝ) ≤
        (2 + 1 / 50 : ℝ) * Real.log (m : ℝ) + C := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hneg_loglog2 : 0 < -Real.log (Real.log 2) := by
    have := Real.log_neg hlog2_pos hlog2_lt1
    linarith
  let C : ℝ := 4 * (2000000 - Real.log (Real.log 2) + 1101) + 2200 + 8403
  refine ⟨C, by dsimp [C]; linarith, fun N m hN hm => ?_⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hflN : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
  let L : ℝ := Real.log (N : ℝ)
  have hLpos : 0 < L := Real.log_pos (by linarith)
  let X : ℝ := (N : ℝ) ^ (1 / (m : ℝ))
  have hXpos : 0 < X := Real.rpow_pos_of_pos hNpos _
  have hXN : X ≤ (N : ℝ) := by
    calc X = (N : ℝ) ^ (1 / (m : ℝ)) := rfl
      _ ≤ (N : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          exact div_le_one_of_le₀ hm1 hmpos.le
      _ = (N : ℝ) := Real.rpow_one _
  have hlogX : Real.log X = L / (m : ℝ) := by
    dsimp [X, L]
    rw [Real.log_rpow hNpos]
    ring
  have hfour_bound : ∀ (a b : ℕ),
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / L)) ^ 2 / (p : ℝ) ≤
        4 * ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    intro a b
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have := (Finset.mem_filter.mp hp).2.two_le
      exact_mod_cast (by omega : 0 < p)
    have hsin : (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / L)) ^ 2 ≤ 1 :=
      Real.sin_sq_le_one _
    calc 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / L)) ^ 2 / (p : ℝ)
        ≤ 4 * 1 / (p : ℝ) := div_le_div_of_nonneg_right (by linarith) hp_pos.le
      _ = 4 * ((1 : ℝ) / (p : ℝ)) := by ring
  by_cases hLsmall : L < Real.exp 2000000
  · have h1 := hfour_bound ⌊X⌋₊ N
    have h2 := sum_inv_prime_le_of_two_le ⌊X⌋₊ hN2
    rw [hflN] at h2
    have hlogL : Real.log (L / Real.log 2) ≤ 2000000 - Real.log (Real.log 2) := by
      rw [Real.log_div hLpos.ne' hlog2_pos.ne']
      have h3 : Real.log L ≤ 2000000 := by
        calc Real.log L ≤ Real.log (Real.exp 2000000) := Real.log_le_log hLpos hLsmall.le
          _ = 2000000 := Real.log_exp 2000000
      linarith
    have hfin :
        ∑ p ∈ (Finset.Ioc ⌊X⌋₊ N).filter Nat.Prime,
          4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / L)) ^ 2 / (p : ℝ) ≤
          4 * (2000000 - Real.log (Real.log 2) + 1101) := by
      linarith
    dsimp [C, X, L] at hfin ⊢
    linarith
  · have hLge : Real.exp 2000000 ≤ L := le_of_not_gt hLsmall
    let u : ℝ := Real.log L
    have hu : 2000000 ≤ u := by
      calc (2000000 : ℝ) = Real.log (Real.exp 2000000) := (Real.log_exp 2000000).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 2000000) hLge
    have hL100 : 100 ≤ L := by
      have := Real.add_one_le_exp (2000000 : ℝ)
      linarith
    by_cases hm_big : L ^ 2 ≤ (m : ℝ)
    · have h1 := hfour_bound ⌊X⌋₊ N
      have h2 := sum_inv_prime_le_of_two_le ⌊X⌋₊ hN2
      rw [hflN] at h2
      have hlog_div : Real.log (L / Real.log 2) = u - Real.log (Real.log 2) :=
        Real.log_div hLpos.ne' hlog2_pos.ne'
      have h2u : 2 * u ≤ Real.log (m : ℝ) := by
        calc 2 * u = Real.log (L ^ 2) := by
              rw [Real.log_pow]
              ring
          _ ≤ Real.log (m : ℝ) := Real.log_le_log (by positivity) hm_big
      have hfin :
          ∑ p ∈ (Finset.Ioc ⌊X⌋₊ N).filter Nat.Prime,
            4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / L)) ^ 2 / (p : ℝ) ≤
            2 * Real.log (m : ℝ) + 4 * (-Real.log (Real.log 2) + 1101) := by
        linarith
      dsimp [C, X, L] at hfin ⊢
      linarith
    · have hm_lt : (m : ℝ) < L ^ 2 := lt_of_not_ge hm_big
      let A1 : ℝ := max X (L ^ 8)
      have hL8_100 : 100 ≤ L ^ 8 := by
        have h1 : (100 : ℝ) ^ 1 ≤ L ^ 8 := by
          calc (100 : ℝ) ^ 1 = 100 := pow_one 100
            _ ≤ L := hL100
            _ = L ^ 1 := (pow_one L).symm
            _ ≤ L ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
        linarith
      have hL8_N : L ^ 8 ≤ (N : ℝ) := by
        have h1 : 8 * u ≤ L := by
          calc 8 * u ≤ Real.exp u := eight_mul_le_exp_of_large hu
            _ = L := Real.exp_log hLpos
        have h2 : Real.log (L ^ 8) ≤ Real.log (N : ℝ) := by
          rw [Real.log_pow]
          simpa [u, L] using h1
        have h3 := Real.exp_le_exp.mpr h2
        rw [Real.exp_log (by positivity), Real.exp_log hNpos] at h3
        exact h3
      have hA1_100 : 100 ≤ A1 := hL8_100.trans (le_max_right _ _)
      have hA1_N : A1 ≤ (N : ℝ) := max_le hXN hL8_N
      have hX_A1 : X ≤ A1 := le_max_left _ _
      have hfl1 : ⌊X⌋₊ ≤ ⌊A1⌋₊ := Nat.floor_mono hX_A1
      have hfl2 : ⌊A1⌋₊ ≤ N := by
        rw [← hflN]
        exact Nat.floor_mono hA1_N
      have hsplit := sum_filter_Ioc_split hfl1 hfl2
        (fun p : ℕ => 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / L)) ^ 2 / (p : ℝ))
      have hsub2a :
          ∑ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊A1⌋₊).filter Nat.Prime,
            4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / L)) ^ 2 / (p : ℝ) ≤
            (1 / 50 : ℝ) * Real.log (m : ℝ) + 4 * (-Real.log (Real.log 2) + 1101) := by
        by_cases hXL8 : L ^ 8 ≤ X
        · have hA1eq : A1 = X := max_eq_left hXL8
          rw [hA1eq, Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty]
          linarith
        · have hXlt : X < L ^ 8 := lt_of_not_ge hXL8
          have hA1eq : A1 = L ^ 8 := max_eq_right hXlt.le
          rw [hA1eq]
          have h1 := hfour_bound ⌊X⌋₊ ⌊L ^ 8⌋₊
          have h2 := sum_inv_prime_le_of_two_le ⌊X⌋₊ (by linarith : 2 ≤ L ^ 8)
          have hlogL8 : Real.log (L ^ 8) = 8 * u := by
            rw [Real.log_pow]
            ring
          have hlog_div : Real.log (Real.log (L ^ 8) / Real.log 2) =
              Real.log (8 * u) - Real.log (Real.log 2) := by
            rw [hlogL8, Real.log_div (by positivity) hlog2_pos.ne']
          have hlog_lt : L / (m : ℝ) < 8 * u := by
            rw [← hlogX, ← hlogL8]
            exact Real.log_lt_log hXpos hXlt
          have hmlo : L / (8 * u) < (m : ℝ) := by
            rw [div_lt_iff₀ (by positivity : 0 < 8 * u)]
            have h3 := (div_lt_iff₀ hmpos).mp hlog_lt
            linarith
          have hlogm_ge : u - Real.log (8 * u) ≤ Real.log (m : ℝ) := by
            have h3 := Real.log_le_log (div_pos hLpos (by positivity)) hmlo.le
            rw [Real.log_div hLpos.ne' (by positivity)] at h3
            exact h3
          have h201 := log_eight_mul_le_div_201 hu
          have h4log : 4 * Real.log (8 * u) ≤ (1 / 50 : ℝ) * Real.log (m : ℝ) := by
            linarith
          linarith
      let ω : ℝ := 2 * Real.pi * (m : ℝ) / L
      have hωpos : 0 < ω := by
        dsimp [ω]
        have := Real.pi_pos
        positivity
      have hlogA1_ge : L / (m : ℝ) ≤ Real.log A1 := by
        rw [← hlogX]
        exact Real.log_le_log hXpos hX_A1
      have hωA1 : 2 * Real.pi ≤ ω * Real.log A1 := by
        dsimp [ω]
        have h1 : L ≤ (m : ℝ) * Real.log A1 := by linarith [(div_le_iff₀ hmpos).mp hlogA1_ge]
        have h2 : 1 ≤ (m : ℝ) * Real.log A1 / L := (one_le_div hLpos).mpr h1
        have hpi := Real.pi_pos
        calc 2 * Real.pi = 2 * Real.pi * 1 := by ring
          _ ≤ 2 * Real.pi * ((m : ℝ) * Real.log A1 / L) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * Real.pi * (m : ℝ) / L * Real.log A1 := by ring
      have hsub2b_decomp :
          ∑ p ∈ (Finset.Ioc ⌊A1⌋₊ N).filter Nat.Prime,
            4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / L)) ^ 2 / (p : ℝ) =
            2 * (∑ p ∈ (Finset.Ioc ⌊A1⌋₊ N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
            ∑ p ∈ (Finset.Ioc ⌊A1⌋₊ N).filter Nat.Prime,
              (-2 * Real.cos (ω * Real.log (p : ℝ)) / (p : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        have htrig :
            4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / L)) ^ 2 =
              2 - 2 * Real.cos (ω * Real.log (p : ℝ)) := by
          have harg :
              2 * (Real.pi * (m : ℝ) * Real.log (p : ℝ) / L) = ω * Real.log (p : ℝ) := by
            dsimp [ω]
            ring
          rw [← harg]
          linarith [Real.cos_two_mul (Real.pi * (m : ℝ) * Real.log (p : ℝ) / L),
            Real.sin_sq_add_cos_sq (Real.pi * (m : ℝ) * Real.log (p : ℝ) / L)]
        rw [htrig]
        ring
      have hsub2b_main :
          2 * (∑ p ∈ (Finset.Ioc ⌊A1⌋₊ N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
            2 * Real.log (m : ℝ) + 2000 := by
        have h1 := sum_inv_prime_Ioc_large hA1_100 hA1_N
        rw [hflN] at h1
        have hlogA1_pos : 0 < Real.log A1 := by
          have := one_le_log_of_ge_hundred hA1_100
          linarith
        have hrat : Real.log (N : ℝ) / Real.log A1 ≤ (m : ℝ) := by
          rw [div_le_iff₀ hlogA1_pos]
          have := (div_le_iff₀ hmpos).mp hlogA1_ge
          linarith
        have hlog_rat : Real.log (Real.log (N : ℝ) / Real.log A1) ≤ Real.log (m : ℝ) :=
          Real.log_le_log (div_pos hLpos hlogA1_pos) hrat
        linarith
      have hsub2b_cos :
          ∑ p ∈ (Finset.Ioc ⌊A1⌋₊ N).filter Nat.Prime,
            (-2 * Real.cos (ω * Real.log (p : ℝ)) / (p : ℝ)) ≤ 8403 := by
        have h1 := cosine_prime_sum_upper hA1_100 hA1_N hωpos hωA1
        rw [hflN] at h1
        have hω_le : ω ≤ 8 * L := by
          dsimp [ω]
          have hpi4 : Real.pi < 4 := Real.pi_lt_four
          have h2 : 2 * Real.pi * (m : ℝ) ≤ 8 * L ^ 2 := by nlinarith
          rw [div_le_iff₀ hLpos]
          nlinarith
        have hM1 : 2 * ω + 4 ≤ 20 * L := by linarith
        have hA1pow : A1 ^ (-(1 / 4 : ℝ)) ≤ (L ^ 2)⁻¹ := by
          have hle1 : A1 ^ (-(1 / 4 : ℝ)) ≤ (L ^ 8) ^ (-(1 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _) (by norm_num)
          have heq : (L ^ 8) ^ (-(1 / 4 : ℝ)) = (L ^ 2)⁻¹ := by
            rw [← Real.rpow_natCast L 8, ← Real.rpow_mul hLpos.le]
            norm_num
          linarith
        have herr : 400 * (2 * ω + 4) * A1 ^ (-(1 / 4 : ℝ)) ≤ 8000 := by
          have hstep1 : 400 * (2 * ω + 4) * A1 ^ (-(1 / 4 : ℝ)) ≤ 400 * (20 * L) * (L ^ 2)⁻¹ :=
            mul_le_mul (by linarith) hA1pow (Real.rpow_nonneg (by linarith) _) (by positivity)
          have hstep2 : 400 * (20 * L) * (L ^ 2)⁻¹ = 8000 / L := by
            field_simp
            ring
          have hstep3 : 8000 / L ≤ 8000 := by
            rw [div_le_iff₀ hLpos]
            linarith
          linarith
        linarith
      change ∑ p ∈ (Finset.Ioc ⌊X⌋₊ N).filter Nat.Prime,
        4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / L)) ^ 2 / (p : ℝ) ≤
        (2 + 1 / 50 : ℝ) * Real.log (m : ℝ) + C
      rw [hsplit, hsub2b_decomp]
      dsimp [C]
      linarith

end Conjectures.Goldbach.AlpogeAquilaHighRank
