import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MainTermAux5

/-!
Helpers for the MAIN TERM family, part 6: the Ramanujan-sum expansion of `Kq` and the
Dirichlet series `Σ_h K_q(h) (h/q)^(-z) = D_q(z)` for `Re z > 1` (paper (2.11)).
-/

namespace GouB2

open Filter

/-- `n ↦ n^w` as an arithmetic function. -/
noncomputable def mtPow (w : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (n : ℂ) ^ w, by simp⟩

theorem mtPow_apply (w : ℂ) {n : ℕ} (hn : n ≠ 0) : mtPow w n = (n : ℂ) ^ w := by
  show (if n = 0 then 0 else (n : ℂ) ^ w) = _
  rw [if_neg hn]

theorem mtPow_mult (w : ℂ) : (mtPow w).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [mtPow_apply w one_ne_zero]; simp, fun {m n} hm hn _ => ?_⟩
  rw [mtPow_apply w (mul_ne_zero hm hn), mtPow_apply w hm, mtPow_apply w hn, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]

theorem mt_sum_moebius_cpow (q : ℕ) (hq : q ≠ 0) (w : ℂ) :
    ∑ e ∈ q.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) * (e : ℂ) ^ w =
      ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ w) := by
  have h := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub (mtPow w) (mtPow_mult w) hq
  rw [Finset.prod_congr rfl (fun p hp => by
    rw [mtPow_apply w (Nat.prime_of_mem_primeFactors hp).ne_zero])] at h
  rw [h]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [mtPow_apply w (Nat.pos_of_mem_divisors he).ne']

theorem mt_div_cpow (h q : ℕ) (z : ℂ) : ((h : ℂ) / (q : ℂ)) ^ (-z) = (q : ℂ) ^ z * (h : ℂ) ^ (-z) := by
  have := Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
    (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (-z)
  simp only [Complex.ofReal_natCast] at this
  rw [this, Complex.cpow_neg (q : ℂ) z, div_inv_eq_mul, mul_comm]

/-- The arithmetic identity behind (2.11): `Σ_{d ∣ q} d μ(q/d) d^(-z) = q^(1-z) Π_{p ∣ q} (1 - p^(z-1))`. -/
theorem mt_ramanujan_sum (q : ℕ) (hq : 0 < q) (z : ℂ) :
    ∑ d ∈ q.divisors, (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) * (d : ℂ) ^ (-z) =
      (q : ℂ) ^ (1 - z) * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1)) := by
  have hq0 : q ≠ 0 := hq.ne'
  rw [← Nat.sum_div_divisors q (fun e => (e : ℂ) * ((ArithmeticFunction.moebius (q / e) : ℤ) : ℂ) *
    (e : ℂ) ^ (-z))]
  rw [← mt_sum_moebius_cpow q hq0 (z - 1), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hD0 : q / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq hdq) (Nat.pos_of_ne_zero hd0)).ne'
  rw [Nat.div_div_self hdq hq0]
  have hDd : (((q / d : ℕ)) : ℂ) ^ (1 - z) * (d : ℂ) ^ (1 - z) = (q : ℂ) ^ (1 - z) := by
    rw [← Complex.natCast_mul_natCast_cpow, ← Nat.cast_mul, Nat.div_mul_cancel hdq]
  have hD1 : (((q / d : ℕ)) : ℂ) * (((q / d : ℕ)) : ℂ) ^ (-z) = (((q / d : ℕ)) : ℂ) ^ (1 - z) := by
    rw [show (1 : ℂ) - z = 1 + (-z) by ring, Complex.cpow_add _ _ (by exact_mod_cast hD0),
      Complex.cpow_one]
  have hdd : (d : ℂ) ^ (1 - z) * (d : ℂ) ^ (z - 1) = 1 := by
    rw [show z - 1 = -(1 - z) by ring, Complex.cpow_neg, mul_inv_cancel₀]
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hd0 (by exact_mod_cast h.1)
  calc (((q / d : ℕ)) : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (((q / d : ℕ)) : ℂ) ^ (-z)
      = ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((((q / d : ℕ)) : ℂ) ^ (1 - z) * 1) := by
        rw [← hD1]; ring
    _ = ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((((q / d : ℕ)) : ℂ) ^ (1 - z) *
          ((d : ℂ) ^ (1 - z) * (d : ℂ) ^ (z - 1))) := by rw [hdd]
    _ = (q : ℂ) ^ (1 - z) * (((ArithmeticFunction.moebius d : ℤ) : ℂ) * (d : ℂ) ^ (z - 1)) := by
        rw [← hDd]; ring

/-- Paper (2.11), with absolute convergence: `Σ_h K_q(h) (h/q)^(-z) = D_q(z)` for `Re z > 1`. -/
theorem mt_Dq_series (q : ℕ) (hq : 0 < q) (z : ℂ) (hz : 1 < z.re) :
    HasSum (fun h : ℕ => ((Kq q h : ℝ) : ℂ) * ((h : ℂ) / (q : ℂ)) ^ (-z)) (Dq q z) ∧
      Summable (fun h : ℕ => ‖((Kq q h : ℝ) : ℂ) * ((h : ℂ) / (q : ℂ)) ^ (-z)‖) := by
  classical
  obtain ⟨hT, hTn⟩ := mt_T_series q hq hz
  have hq0 : q ≠ 0 := hq.ne'
  have hd_sum : ∀ d ∈ q.divisors, HasSum (fun h : ℕ =>
      if d ∣ h then ((mtT q h : ℝ) : ℂ) * (h : ℂ) ^ (-z) else 0)
      ((d : ℂ) ^ (-z) * (riemannZeta z * Gq q z)) := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hinj : Function.Injective (fun k : ℕ => d * k) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hdpos h
    have hoff : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ => d * k) →
        (if d ∣ m then ((mtT q m : ℝ) : ℂ) * (m : ℂ) ^ (-z) else 0) = 0 := by
      intro m hm
      rw [if_neg]
      rintro ⟨k, hk⟩
      exact hm ⟨k, hk.symm⟩
    have key : HasSum ((fun h : ℕ => if d ∣ h then ((mtT q h : ℝ) : ℂ) * (h : ℂ) ^ (-z) else 0) ∘
        (fun k : ℕ => d * k)) ((d : ℂ) ^ (-z) * (riemannZeta z * Gq q z)) := by
      have e : ((fun h : ℕ => if d ∣ h then ((mtT q h : ℝ) : ℂ) * (h : ℂ) ^ (-z) else 0) ∘
          (fun k : ℕ => d * k)) =
          fun k => (d : ℂ) ^ (-z) * (((mtT q k : ℝ) : ℂ) * (k : ℂ) ^ (-z)) := by
        funext k
        simp only [Function.comp, if_pos (dvd_mul_right d k)]
        rw [mt_T_dvd_mul q d k hdq, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        ring
      rw [e]
      exact hT.mul_left _
    exact (hinj.hasSum_iff hoff).mp key
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun d : ℕ => (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ) :=
    ⟨_, rfl⟩
  have hall : HasSum (fun h : ℕ => ∑ d ∈ q.divisors, ((a d : ℝ) : ℂ) *
      (if d ∣ h then ((mtT q h : ℝ) : ℂ) * (h : ℂ) ^ (-z) else 0))
      (∑ d ∈ q.divisors, ((a d : ℝ) : ℂ) * ((d : ℂ) ^ (-z) * (riemannZeta z * Gq q z))) :=
    hasSum_sum (fun d hd => (hd_sum d hd).mul_left ((a d : ℝ) : ℂ))
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℂ, C0 = (((q : ℝ) / (Nat.totient q : ℝ) ^ 2 : ℝ) : ℂ) * (q : ℂ) ^ z :=
    ⟨_, rfl⟩
  have hfun : ∀ h : ℕ, ((Kq q h : ℝ) : ℂ) * ((h : ℂ) / (q : ℂ)) ^ (-z) =
      C0 * ∑ d ∈ q.divisors, ((a d : ℝ) : ℂ) *
        (if d ∣ h then ((mtT q h : ℝ) : ℂ) * (h : ℂ) ^ (-z) else 0) := by
    intro h
    have hdiv : (q.gcd h).divisors = q.divisors.filter (· ∣ h) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩
        exact ⟨⟨h1, hq0⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left h hq).ne'⟩
    have e3 : (((∑ d ∈ q.divisors.filter (· ∣ h),
        (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)) : ℝ) : ℂ) =
        ∑ d ∈ q.divisors, if d ∣ h then ((a d : ℝ) : ℂ) else 0 := by
      rw [Finset.sum_filter, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [ha]
      split_ifs <;> simp
    have e2 : ∑ d ∈ q.divisors, ((a d : ℝ) : ℂ) *
        (if d ∣ h then ((mtT q h : ℝ) : ℂ) * (h : ℂ) ^ (-z) else 0) =
        (∑ d ∈ q.divisors, if d ∣ h then ((a d : ℝ) : ℂ) else 0) *
          (((mtT q h : ℝ) : ℂ) * (h : ℂ) ^ (-z)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      split_ifs <;> ring
    rw [mt_Kq_eq, hdiv, mt_div_cpow h q z, Complex.ofReal_mul, Complex.ofReal_mul, e3, e2, hC0]
    ring
  have hval : C0 * ∑ d ∈ q.divisors, ((a d : ℝ) : ℂ) * ((d : ℂ) ^ (-z) *
      (riemannZeta z * Gq q z)) = Dq q z := by
    have hr := mt_ramanujan_sum q hq z
    have e4 : ∑ d ∈ q.divisors, ((a d : ℝ) : ℂ) * ((d : ℂ) ^ (-z) * (riemannZeta z * Gq q z)) =
        (∑ d ∈ q.divisors, (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) *
          (d : ℂ) ^ (-z)) * (riemannZeta z * Gq q z) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [ha]
      push_cast
      ring
    rw [e4, hr, hC0]
    have hqq : (q : ℂ) ^ z * (q : ℂ) ^ (1 - z) = (q : ℂ) := by
      rw [← Complex.cpow_add _ _ (by exact_mod_cast hq0), show z + (1 - z) = 1 by ring,
        Complex.cpow_one]
    have hphi : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    unfold Dq qfac
    push_cast
    calc _ = (q : ℂ) / (Nat.totient q : ℂ) ^ 2 * ((q : ℂ) ^ z * (q : ℂ) ^ (1 - z)) *
          (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1))) * (riemannZeta z * Gq q z) := by ring
      _ = _ := by
        rw [hqq]
        field_simp
  refine ⟨?_, ?_⟩
  · rw [show (fun h : ℕ => ((Kq q h : ℝ) : ℂ) * ((h : ℂ) / (q : ℂ)) ^ (-z)) =
      fun h : ℕ => C0 * ∑ d ∈ q.divisors, ((a d : ℝ) : ℂ) *
        (if d ∣ h then ((mtT q h : ℝ) : ℂ) * (h : ℂ) ^ (-z) else 0) from funext hfun, ← hval]
    exact hall.mul_left C0
  · have hs : Summable (fun h : ℕ => (‖C0‖ * ∑ d ∈ q.divisors, ‖((a d : ℝ) : ℂ)‖) *
        ‖((mtT q h : ℝ) : ℂ) * (h : ℂ) ^ (-z)‖) := hTn.mul_left _
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_) hs
    rw [hfun h, norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro d _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _

end GouB2
