import Conjectures.Goldbach.Anon03Single.AsIAP
import Conjectures.Goldbach.Anon03Single.AsIMob

/- Exact centering of the weighted Ramanujan covariance. The progression
error is estimated for each pair of divisors before Möbius inversion. -/
namespace ASingle.TI
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

private def hitsSum (p q h T d e : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 T, if d ∣ p*t+h ∧ e ∣ q*t+h then (t:ℝ) else 0

private lemma cov_expand (r s p q h T : ℕ) :
    (∑ t ∈ Icc 1 T, (t:ℝ) * rc r (p*t+h) * rc s (q*t+h)) =
      ∑ d ∈ r.divisors, ∑ e ∈ s.divisors,
        (moebius (r/d):ℝ) * (moebius (s/e):ℝ) * ((d:ℝ)*e) * hitsSum p q h T d e := by
  unfold rc
  simp only [sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [hitsSum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases hd : d ∣ p*t+h
  · by_cases he : e ∣ q*t+h
    · simp only [hd, he, and_self, ite_true]
      ring
    · simp [he]
  · simp [hd]

private lemma cov_one_error {d e r s T : ℕ} (hd : d ∈ r.divisors) (he : e ∈ s.divisors)
    {A V Y : ℝ} (h : |Y - A * V / ((d:ℝ)*e)| ≤ 2*(T:ℝ)) :
    |(moebius (r/d):ℝ) * (moebius (s/e):ℝ) * ((d:ℝ)*e) * Y -
      A * ((moebius (r/d):ℝ) * (moebius (s/e):ℝ) * V)| ≤ 2*(T:ℝ)*r*s := by
  let M := (moebius (r/d):ℝ) * (moebius (s/e):ℝ)
  have hM : |M| ≤ 1 := by
    unfold M
    rw [abs_mul]
    have hm (n : ℕ) : |(moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast (abs_moebius_le_one (n:=n))
    exact (mul_le_mul (hm _) (hm _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have he₀ : 0 < (e:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors he
  have heq : M * ((d:ℝ)*e) * Y - A * (M * V) =
      M * ((d:ℝ)*e) * (Y - A * V / ((d:ℝ)*e)) := by
    field_simp
  change |M * ((d:ℝ)*e) * Y - A * (M * V)| ≤ _
  rw [heq, abs_mul, abs_mul, abs_of_pos (mul_pos hd₀ he₀)]
  have hd' : (d:ℝ) ≤ r := by exact_mod_cast Nat.divisor_le hd
  have he' : (e:ℝ) ≤ s := by exact_mod_cast Nat.divisor_le he
  calc
    _ ≤ 1 * ((r:ℝ)*s) * (2*(T:ℝ)) :=
      mul_le_mul (mul_le_mul hM (mul_le_mul hd' he' he₀.le (by positivity))
        (by positivity) zero_le_one) h (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma cov_sum_error {r s T : ℕ} {A : ℝ} {f g : ℕ → ℕ → ℝ}
    (he : ∀ d ∈ r.divisors, ∀ e ∈ s.divisors, |f d e - A * g d e| ≤ 2*(T:ℝ)*r*s) :
    |(∑ d ∈ r.divisors, ∑ e ∈ s.divisors, f d e) -
        A * (∑ d ∈ r.divisors, ∑ e ∈ s.divisors, g d e)| ≤ 2*(T:ℝ)*(r:ℝ)^2*(s:ℝ)^2 := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _d ∈ r.divisors, ∑ _e ∈ s.divisors, 2*(T:ℝ)*r*s := by
      refine sum_le_sum fun d hd => ?_
      rw [mul_sum, ← sum_sub_distrib]
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (he d hd))
    _ ≤ (r:ℝ) * (s * (2*(T:ℝ)*r*s)) := by
      simp only [sum_const, nsmul_eq_mul]
      have hr : (r.divisors.card:ℝ) ≤ r := by exact_mod_cast Nat.card_divisors_le_self r
      have hs : (s.divisors.card:ℝ) ≤ s := by exact_mod_cast Nat.card_divisors_le_self s
      gcongr
    _ = _ := by ring

lemma cov {r s p q h T : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hp : p.Coprime r)
    (hq : q.Coprime s) (hh : h.Coprime r) :
    |∑ t ∈ Icc 1 T, (t:ℝ) * rc r (p*t+h) * rc s (q*t+h)| ≤
      (if r = s then (T:ℝ)^2 * kern r p q else 0) + 2*(T:ℝ)*(r:ℝ)^2*(s:ℝ)^2 := by
  let A := ∑ t ∈ Icc 1 T, (t:ℝ)
  have hA : 0 ≤ A := sum_nonneg fun t _ => Nat.cast_nonneg t
  have hA' : A ≤ (T:ℝ)^2 := by
    calc
      _ ≤ ∑ _t ∈ Icc 1 T, (T:ℝ) := sum_le_sum fun _ ht =>
        Nat.cast_le.mpr (mem_Icc.mp ht).2
      _ = _ := by simp [Nat.card_Icc, sq]
  have hm : |A * (if r = s then rc r (Nat.dist p q) else 0)| ≤
      (if r = s then (T:ℝ)^2 * kern r p q else 0) := by
    by_cases he : r = s
    · rw [ite_eq_left he, ite_eq_left he, abs_mul, abs_of_nonneg hA]
      exact mul_le_mul hA' (rc_le r p q) (abs_nonneg _) (by positivity)
    · simp [he]
  apply le_trans _ (add_le_add hm le_rfl)
  apply sub_le_iff_le_add'.mp
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [cov_expand, ← cov_main hr hs p q]
  apply cov_sum_error
  intro d hd e he
  have hdr := Nat.dvd_of_mem_divisors hd
  have hes := Nat.dvd_of_mem_divisors he
  exact cov_one_error hd he (cov_ap (T:=T) (Nat.pos_of_mem_divisors hd)
    (Nat.pos_of_mem_divisors he) (hp.of_dvd_right hdr) (hq.of_dvd_right hes)
    (hh.of_dvd_right ((Nat.gcd_dvd_left d e).trans hdr)))

end
end ASingle.TI
