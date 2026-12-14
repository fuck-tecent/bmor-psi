import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.SmoothDefs

/-!
Comparing the exact average over the unit classes to the zero Fourier
frequency. The discrepancy of the third interval follows from Möbius
inversion. All statements allow empty intervals and modulus one.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Dwork.Tau.Mean

variable {q : ℕ}

private theorem sum_unit_indicator (hq : 0 < q) (n : ℕ) :
    (∑ b ∈ (range q).filter (fun b => q.Coprime b),
      if n % q = b % q then (1 : ℝ) else 0) =
      if n.Coprime q then 1 else 0 := by
  have h (b : ℕ) (hb : b ∈ (range q).filter (fun b => q.Coprime b)) :
      (if n % q = b % q then (1 : ℝ) else 0) = if n % q = b then 1 else 0 := by
    rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)]
  rw [sum_congr rfl h, sum_ite_eq _ _ (fun _ => (1 : ℝ))]
  apply if_congr _ rfl rfl
  rw [mem_filter, mem_range, and_iff_right (Nat.mod_lt n hq), Nat.coprime_comm,
    Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm q n]

theorem sum_unit_boxes (hq : 0 < q) (u U v V w W : ℕ) :
    (∑ b ∈ (range q).filter (fun b => q.Coprime b),
      N q b (Ioc u U) (Ioc v V) (Ioc w W)) =
      ((Recip.units q u U).card : ℝ) * (Recip.units q v V).card * (Recip.units q w W).card := by
  unfold N
  rw [sum_comm]
  trans ∑ x ∈ Ioc u U, ∑ y ∈ Ioc v V, ∑ z ∈ Ioc w W,
    (if x.Coprime q then (1 : ℝ) else 0) * (if y.Coprime q then 1 else 0) *
      (if z.Coprime q then 1 else 0)
  · refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_unit_indicator hq]
    simp only [Nat.coprime_mul_iff_left,ite_mul, one_mul, zero_mul, ite_and]
  · simp only [← mul_sum, ← sum_mul, sum_boole, Recip.units]

private theorem coprime_mobius (hq : 0 < q) (n : ℕ) :
    (if n.Coprime q then (1 : ℝ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ n then (μ d : ℝ) else 0 := by
  have ht : ∀ m > 0, (∑ d ∈ Nat.divisors m, if d = 1 then (1 : ℝ) else 0) = 1 := by
    intro m hm
    simp [Nat.mem_divisors,hm.ne']
  have he := (sum_eq_iff_sum_mul_moebius_eq (f := fun d => if d = 1 then (1 : ℝ) else 0)
    (g := fun _ => 1)).mp ht (n.gcd q) (Nat.gcd_pos_of_pos_right n hq)
  rw [Nat.sum_divisorsAntidiagonal (fun d _ => (μ d : ℝ) * 1)] at he
  simp only [mul_one] at he
  have hd : (q.divisors.filter (fun d => d ∣ n)) = (n.gcd q).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, hq.ne', (Nat.gcd_pos_of_pos_right n hq).ne',
      Nat.dvd_gcd_iff, ne_eq, not_false_eq_true, true_and, and_comm]
  rw [← sum_filter, hd]
  exact he.symm

private theorem totient_mobius (hq : 0 < q) :
    (q.totient : ℝ) = ∑ d ∈ q.divisors, (μ d : ℝ) * ((q : ℝ) / d) := by
  have he := (sum_eq_iff_sum_mul_moebius_eq (f := fun d => (Nat.totient d : ℝ))
    (g := fun m => (m : ℝ))).mp
    (fun m _ => by exact_mod_cast Nat.sum_totient m) q hq
  rw [← he,Nat.sum_divisorsAntidiagonal (fun d n => (μ d : ℝ) * (n : ℝ))]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')]

private theorem prefix_units (hq : 0 < q) (W : ℕ) :
    ((Recip.units q 0 W).card : ℝ) =
      ∑ d ∈ q.divisors, (μ d : ℝ) * ((W / d : ℕ) : ℝ) := by
  rw [Recip.units, ← sum_boole]
  simp_rw [coprime_mobius hq]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]

private theorem floor_error (W : ℕ) {d : ℕ} (hd : 0 < d) :
    |((W / d : ℕ) : ℝ) - (W : ℝ) / d| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : ((W / d : ℕ) : ℝ) ≤ (W : ℝ) / d :=
    (le_div_iff₀ hd').mpr (by exact_mod_cast Nat.div_mul_le_self W d)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, sub_le_iff_le_add, div_le_iff₀ hd', add_mul, one_mul, add_comm]
  exact_mod_cast (Nat.lt_div_mul_add (a := W) hd).le

theorem prefix_units_bound (hq : 0 < q) (W : ℕ) :
    |((Recip.units q 0 W).card : ℝ) - (W : ℝ) * q.totient / q| ≤ q.divisors.card := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [prefix_units hq, totient_mobius hq, mul_sum, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ q.divisors, (1 : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have e : (W : ℝ) * ((μ d : ℝ) * ((q : ℝ) / d)) / q = (μ d : ℝ) * ((W : ℝ) / d) := by
        field_simp
      rw [e, ← mul_sub, abs_mul]
      have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans
        ((one_mul _).trans_le (floor_error W (Nat.pos_of_mem_divisors hd)))
    _ = _ := by simp


theorem interval_units_bound (hq : 0 < q) (w W : ℕ) :
    |((Recip.units q w W).card : ℝ) - ((Ioc w W).card : ℝ) * q.totient / q| ≤
      2 * (q.divisors.card : ℝ) := by
  rcases le_total w W with h | h
  · have hi : ((Recip.units q 0 w).card : ℝ) + (Recip.units q w W).card =
        ((Recip.units q 0 W).card : ℝ) := by
      simpa only [Recip.units,sum_boole] using sum_Ioc_consecutive
        (fun x => if x.Coprime q then (1 : ℝ) else 0) (Nat.zero_le w) h
    rw [Nat.card_Ioc,Nat.cast_sub h,two_mul]
    have he :
        ((Recip.units q w W).card : ℝ) - ((W : ℝ) - w) * q.totient / q =
        (((Recip.units q 0 W).card : ℝ) - (W : ℝ) * q.totient / q) -
        (((Recip.units q 0 w).card : ℝ) - (w : ℝ) * q.totient / q) := by
      rw [← hi]
      ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add (prefix_units_bound hq W) (prefix_units_bound hq w))
  · simp only [Recip.units,Ioc_eq_empty_of_le h,filter_empty,card_empty,Nat.cast_zero,zero_mul,
      zero_div,sub_zero,abs_zero]
    positivity

theorem q_le_tau_totient (hq : 0 < q) : q ≤ q.divisors.card * q.totient := by
  calc
    q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient _).symm
    _ ≤ ∑ _ ∈ q.divisors, q.totient :=
      sum_le_sum fun _ hd => Nat.le_of_dvd (Nat.totient_pos.mpr hq)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem unit_ratio_bound (hq : 0 < q) (w W : ℕ) :
    |((Ioc w W).card : ℝ) / q - ((Recip.units q w W).card : ℝ) / q.totient| ≤
      2 * (q.divisors.card : ℝ) ^ 2 / q := by
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hp' : (0 : ℝ) < q := by exact_mod_cast hq
  have hD : (q : ℝ) ≤ (q.divisors.card : ℝ) * q.totient := by exact_mod_cast q_le_tau_totient hq
  rw [abs_sub_comm,show ((Recip.units q w W).card : ℝ) / q.totient - ((Ioc w W).card : ℝ) / q =
      (((Recip.units q w W).card : ℝ) - ((Ioc w W).card : ℝ) * q.totient / q) / q.totient by
      field_simp,abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right (interval_units_bound hq w W) hp.le).trans ?_
  rw [div_le_div_iff₀ hp hp']
  exact (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2 * (q.divisors.card : ℝ))).trans_eq
    (by ring)

theorem err_le_osc_divisors (a : ℤ) (q u U v V w W : ℕ) (hq : 0 < q) :
    err a q u U v V w W ≤ osc a q u U v V w W +
      2 * (q.divisors.card : ℝ) ^ 2 * U * V / q := by
  unfold err dev
  rw [sum_unit_boxes hq]
  refine (abs_sub_le _ (main q u U v V (Ioc w W)) _).trans (add_le_add le_rfl ?_)
  unfold main
  rw [show ∀ (A B D E : ℝ), A * B * D / (q : ℝ) -
       1 / q.totient * (A * B * E) = A * B * (D / q - E / q.totient) by intros; ring,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤
      ((Recip.units q u U).card : ℝ) * (Recip.units q v V).card)]
  have hU : ((Recip.units q u U).card : ℝ) ≤ U := by exact_mod_cast Recip.units_card_le q u U
  have hV : ((Recip.units q v V).card : ℝ) ≤ V := by exact_mod_cast Recip.units_card_le q v V
  refine (mul_le_mul (mul_le_mul hU hV (by positivity) (by positivity))
    (unit_ratio_bound hq w W) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem err_le_osc (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℤ) (X q u U v V w W : ℕ),
      3 ≤ X → 1 ≤ q → q ≤ X →
        err a q u U v V w W ≤ osc a q u U v V w W +
          C * (X : ℝ) ^ η * U * V / q := by
  obtain ⟨D,hD,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow _ (half_pos hη)
  have hD' : 0 < D := zero_lt_one.trans_le hD
  refine ⟨2 * D ^ 2,by positivity,?_⟩
  intro a X q u U v V w W hX hq hqX
  have h : (q.divisors.card : ℝ) ≤ D * (X : ℝ) ^ (η / 2) :=
    (hτ q hq).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hqX) (half_pos hη).le) hD'.le)
  have hs : 2 * (q.divisors.card : ℝ) ^ 2 ≤ 2 * D ^ 2 * (X : ℝ) ^ η := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    rw [mul_pow, sq ((X : ℝ) ^ (η / 2)), ← Real.rpow_add (by positivity : (0 : ℝ) < X), add_halves,mul_assoc]
  refine (err_le_osc_divisors a q u U v V w W hq).trans ?_
  gcongr

end Dwork.Tau.Mean
