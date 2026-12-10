import Mathlib
open scoped BigOperators ArithmeticFunction
open ArithmeticFunction

namespace ParityDisc49

private def delta (q : ℕ) : ℂ :=
  (moebius q : ℂ) + if 2 ∣ q then (moebius (q / 2) : ℂ) else 0

private lemma delta_mul_odd {a b : ℕ} (h : a.Coprime b) (hb : ¬ 2 ∣ b) :
    delta (a * b) = delta a * delta b := by
  classical
  have hm := isMultiplicative_moebius.map_mul_of_coprime h
  by_cases ha : 2 ∣ a
  · obtain ⟨k, rfl⟩ := ha
    have hk : k.Coprime b := Nat.Coprime.of_dvd_left (dvd_mul_left k 2) h
    have hm' := isMultiplicative_moebius.map_mul_of_coprime hk
    have hdiv : 2 ∣ 2 * k * b := dvd_mul_of_dvd_left (dvd_mul_right 2 k) b
    have hhalf : 2*k*b / 2 = k*b := by rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    simp only [delta, ite_eq_left hdiv, ite_eq_left (dvd_mul_right 2 k), ite_eq_right hb, add_zero, hhalf,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), hm, hm', Int.cast_mul]
    ring
  · have hab : ¬2 ∣ a*b := fun hd => (Nat.prime_two.dvd_mul.mp hd).elim ha hb
    simp [delta, hab, ha, hb, hm]

private lemma delta_mul {a b : ℕ} (h : a.Coprime b) : delta (a*b) = delta a * delta b := by
  by_cases hb : 2 ∣ b
  · have ha : ¬ 2 ∣ a := fun ha => (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2, Nat.prime_two, ha, hb⟩) h
    simpa [mul_comm] using (delta_mul_odd h.symm ha)
  · exact delta_mul_odd h hb

private noncomputable def weight (z : ℂ) (r : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun q => delta q * (q:ℂ)^(-z) * ∏ p ∈ q.primeFactors, r p, by simp [delta]⟩

private lemma w_one (z : ℂ) (r : ℕ → ℂ) : weight z r 1 = 1 := by
  simp [weight, delta]

private lemma w_mult (z : ℂ) (r : ℕ → ℂ) : (weight z r).IsMultiplicative := by
  refine ⟨w_one z r, fun {m n} h => ?_⟩
  change delta (m*n) * ((m*n:ℕ):ℂ)^(-z) * _ = _ * _
  simp only [weight, ArithmeticFunction.coe_mk, delta_mul h, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow, h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  ring

private lemma two_delta (k : ℕ) : delta (2^(k+1)) =
    if k = 1 then -1 else 0 := by
  have hpow : 2^(k+1) = 2*2^k := pow_succ' _ _
  have hd : 2 ∣ 2^(k+1) := hpow ▸ dvd_mul_right _ _
  have half : 2^(k+1)/2 = 2^k := by rw [hpow, Nat.mul_div_cancel_left _ (by decide)]
  rw [delta, ite_eq_left hd, half, moebius_apply_prime_pow Nat.prime_two (by omega)]
  rcases k with _ | k
  · norm_num
  · rw [moebius_apply_prime_pow Nat.prime_two (by omega)]
    simp

private lemma w_odd_pow (z : ℂ) (r : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    weight z r (p^(k+1)) = if k = 0 then -(p:ℂ)^(-z) * r p else 0 := by
  have hd : ¬ 2 ∣ p^(k+1) := fun d =>
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow d)).symm
  change delta _ * _ * _ = _
  rw [delta, ite_eq_right hd, moebius_apply_prime_pow hp (by omega),
    Nat.primeFactors_prime_pow (by omega) hp]
  by_cases hk : k = 0
  · subst k
    simp
  · simp [hk]

private lemma w_two_pow (z : ℂ) (r : ℕ → ℂ) (k : ℕ) :
    weight z r (2^(k+1)) = if k = 1 then -(4:ℂ)^(-z)*r 2 else 0 := by
  change delta _ * _ * _ = _
  rw [two_delta, Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
  by_cases hk : k=1
  · subst k
    norm_num
  · simp [hk]

private lemma sum_odd_pow (z : ℂ) (r : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k : ℕ) :
    ∑ d ∈ (p^(k+1)).divisors, weight z r d = 1 - (p:ℂ)^(-z) * r p := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.sum_range_zero, pow_zero, zero_add, w_one]
    rw [w_odd_pow z r hp hp2 0]
    simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, w_odd_pow z r hp hp2 (k+1)]
    simp

private lemma sum_two_pow (z : ℂ) (r : ℕ → ℂ) (k : ℕ) :
    ∑ d ∈ (2^k).divisors, weight z r d =
      if 2 ≤ k then 1 - (4:ℂ)^(-z)*r 2 else 1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  rcases k with _ | _ | k
  · simp [w_one]
  · rw [Finset.sum_range_succ]
    have h2 : weight z r 2 = 0 := by simpa using w_two_pow z r 0
    simp [h2, w_one]
  · induction k with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Finset.sum_range_zero, pow_zero, zero_add, w_one]
      rw [w_two_pow z r 0, w_two_pow z r 1]
      norm_num; ring
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, w_two_pow z r (k+2)]
      simp

/-- The contribution at 2 comes only from exponents zero and two. At an odd
    prime the first power is the only positive exponent with nonzero coefficient. -/
theorem parity_factorization (N : ℕ) (z : ℂ) (r : ℕ → ℂ) (hN : N ≠ 0) :
    (∑ q ∈ N.divisors, ((moebius q : ℂ) +
      if 2 ∣ q then (moebius (q/2) : ℂ) else 0) *
      (q:ℂ)^(-z) * ∏ p ∈ q.primeFactors, r p) =
      (if 4 ∣ N then 1 - (4:ℂ)^(-z)*r 2 else 1) *
        ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (1-(p:ℂ)^(-z)*r p) := by
  classical
  let W := weight z r
  let G := W * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)
  have hG : G.IsMultiplicative := (w_mult z r).mul isMultiplicative_zeta.natCast
  have hGv (n : ℕ) : G n = ∑ d ∈ n.divisors, weight z r d := coe_mul_zeta_apply
  change (∑ q ∈ N.divisors, weight z r q) = _
  rw [← hGv, hG.multiplicative_factorization G hN, Nat.prod_factorization_eq_prod_primeFactors]
  let T : ℂ := if 4 ∣ N then 1 - (4:ℂ)^(-z)*r 2 else 1
  let f (p : ℕ) : ℂ := 1-(p:ℂ)^(-z)*r p
  calc
    (∏ p ∈ N.primeFactors, G (p ^ N.factorization p)) =
        ∏ p ∈ N.primeFactors, ((if p=2 then T else 1) * (if 2<p then f p else 1)) := by
          apply Finset.prod_congr rfl
          intro p hp
          have hprime := Nat.prime_of_mem_primeFactors hp
          rw [hGv]
          by_cases h : p=2
          · subst p
            have hiff : (2 ≤ N.factorization 2) ↔ (4 ∣ N) :=
              (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hN).symm
            simp [sum_two_pow, hiff, T]
          · have hgt : 2 < p := lt_of_le_of_ne hprime.two_le (Ne.symm h)
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
              (hprime.factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors hp)).ne'
            rw [hk, sum_odd_pow z r hprime h]
            simp [h,hgt,f]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ← Finset.prod_filter]
      change (if 2 ∈ N.primeFactors then T else 1) * _ = T * _
      by_cases h2 : 2 ∈ N.primeFactors
      · simp [h2,f]
      · have h4 : ¬4 ∣ N := fun h => h2 (Nat.prime_two.mem_primeFactors
            (dvd_trans (by decide : 2 ∣ 4) h) hN)
        simp [h2,T,h4,f]
end ParityDisc49
namespace ParityLocal49

noncomputable def D (p : ℕ) (z : ℂ) : ℂ :=
  1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1-z)

noncomputable def R (p : ℕ) (z : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-1+z)) / D p z

theorem denom_scaled {p : ℕ} (hp : 0 < p) (z : ℂ) :
    D p z * (p:ℂ) = (p:ℂ) - 2 + (p:ℂ)^(-z) := by
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [D, sub_eq_add_neg (-1 : ℂ) z, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
  field_simp

theorem denom_ne {p : ℕ} (hp : 2 < p) {z : ℂ} (hz : 0 < z.re) :
    D p z ≠ 0 := by
  have pr : (2:ℝ) < p := by exact_mod_cast hp
  have pr3 : (3:ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have hu : ‖(p:ℂ)^(-z)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < p), Complex.neg_re]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<p by linarith) (show -z.re < 0 by linarith)
  intro h
  have heq := denom_scaled (p:=p) (by omega) z
  rw [h,zero_mul] at heq
  have hu' : (p:ℂ)^(-z) = ((2-(p:ℝ):ℝ):ℂ) := by push_cast; linear_combination -heq
  rw [hu', Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)] at hu
  linarith

theorem odd_factor (p : ℕ) (z : ℂ) (hp : 2 < p) (hz : 0 < z.re) :
    1-(p:ℂ)^(-z)*R p z = (1-1/(p:ℂ))*(1-(p:ℂ)^(-z))/D p z := by
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hd := denom_ne hp hz
  have hz0 : (p:ℂ)^z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp0)
  rw [R, eq_div_iff hd, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd]
  rw [D, sub_eq_add_neg (-1 : ℂ) z, Complex.cpow_add _ _ hp0, Complex.cpow_add _ _ hp0,
    Complex.cpow_neg_one, Complex.cpow_neg]
  field_simp
  <;> ring

theorem two_factor (z : ℂ) :
    1-((2:ℂ)^(-z))^2 * R 2 z = 2*(1-(2:ℂ)^(-z)) := by
  have h : (2:ℂ) ≠ 0 := by norm_num
  have hz0 : (2:ℂ)^z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h)
  change 1-((2:ℂ)^(-z))^2 * ((1-(2:ℂ)^(-1+z))/(1-2/2+(2:ℂ)^(-1-z))) = _
  rw [sub_eq_add_neg (-1 : ℂ) z, Complex.cpow_add _ _ h, Complex.cpow_add _ _ h,
      Complex.cpow_neg_one, Complex.cpow_neg]
  field_simp
  <;> ring

theorem four_factor (z : ℂ) :
    1-(4:ℂ)^(-z)*R 2 z = 2*(1-(2:ℂ)^(-z)) := by
  have h : (4:ℂ)^(-z) = ((2:ℂ)^(-z))^2 := by
    simpa only [Nat.cast_ofNat, show (2:ℂ)*2=4 by norm_num, pow_two] using
      Complex.natCast_mul_natCast_cpow 2 2 (-z)
  rw [h,two_factor]

end ParityLocal49
namespace ParityCentral49

open Complex Finset

private theorem exp_sub_one_left {w : ℂ} (hw : w.re ≤ 0) : ‖1 - Complex.exp w‖ ≤ ‖w‖ := by
  let f : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * w)
  have hder (t : ℝ) : HasDerivAt f (Complex.exp ((t : ℂ) * w) * w) t := by
    simpa [f] using ((Complex.ofRealCLM.hasDerivAt.mul_const w).cexp :
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * w)) _ t)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun x _ => (hder x).hasDerivWithinAt) (C := ‖w‖) (fun x hx => by
      rw [norm_mul, Complex.norm_exp]
      have hr : ((x : ℂ)*w).re ≤ 0 := by
        simpa using mul_nonpos_of_nonneg_of_nonpos hx.1 hw
      simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hr) (norm_nonneg w))
  simpa [f,norm_sub_rev] using h

private theorem negpow_exp (p : ℕ) (hp : 0 < p) (z : ℂ) :
    (p : ℂ)^(-z) = Complex.exp ((Real.log (p : ℝ) : ℂ) * (-z)) := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  change ((p : ℝ) : ℂ)^(-z) = _
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'), ← Complex.ofReal_log hpos.le]

private theorem norm_pow_le {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz : 0 < z.re) :
    ‖(p : ℂ)^(-z)‖ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [negpow_exp p (by omega), Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re] using
    mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg h1) (neg_nonpos.mpr hz.le)

theorem norm_one_sub_negpow {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz : 0 < z.re) :
    ‖1 - (p : ℂ)^(-z)‖ ≤ min 2 (‖z‖ * Real.log (p : ℝ)) := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hl := Real.log_nonneg h1
  refine le_min ?_ ?_
  · have h := norm_sub_le (1 : ℂ) ((p : ℂ)^(-z))
    rw [norm_one] at h
    linarith [norm_pow_le hp hz]
  · rw [negpow_exp p (by omega)]
    have hr : (((Real.log (p : ℝ) : ℝ) : ℂ) * (-z)).re ≤ 0 := by
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re] using
        mul_nonpos_of_nonneg_of_nonpos hl (neg_nonpos.mpr hz.le)
    have hs := exp_sub_one_left hr
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl, norm_neg,
      mul_comm (Real.log (p : ℝ))] using hs

private theorem three_power_re {z : ℂ} (hy : |z.im| ≤ 1) : 0 ≤ ((3 : ℂ)^(-z)).re := by
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hpi : Real.log 3 ≤ Real.pi / 2 := by linarith [Real.log_three_lt_d9, Real.pi_gt_three]
  have ha : |Real.log 3 * (-z.im)| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_nonneg hlog,abs_neg]
    exact (mul_le_of_le_one_right hlog hy).trans hpi
  rw [show (3 : ℂ)^(-z) = Complex.exp ((Real.log (3 : ℝ) : ℂ) * (-z)) by
    simpa using negpow_exp 3 (by decide) z, Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  simpa only [Set.mem_Icc,Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_im,zero_mul,add_zero] using abs_le.mp ha

private theorem denom_lower {p : ℕ} (hp : p.Prime) (ht : 2 < p) {z : ℂ}
    (hz : 0 < z.re) (hy : |z.im| ≤ 1) :
    (p : ℝ)-1 ≤ 2 * ‖(p : ℂ)-2+(p : ℂ)^(-z)‖ := by
  by_cases h3 : p = 3
  · subst p
    have h := Complex.re_le_norm ((1 : ℂ) + (3 : ℂ)^(-z))
    have hr := three_power_re hy
    rw [Complex.add_re, Complex.one_re] at h
    norm_num
    linarith
  · have h5 : 5 ≤ p := by
      by_contra! h
      interval_cases p <;> norm_num at *
    have h5' : (5 : ℝ) ≤ p := by exact_mod_cast h5
    have hnorm : ‖(p : ℂ)-2‖ = (p:ℝ)-2 := by
      rw [show (p : ℂ)-2 = (((p:ℝ)-2:ℝ):ℂ) by push_cast; rfl,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    have he := norm_sub_le ((p : ℂ)-2+(p : ℂ)^(-z)) ((p : ℂ)^(-z))
    rw [add_sub_cancel_right, hnorm] at he
    linarith [norm_pow_le hp.one_lt.le hz]

theorem local_norm {p : ℕ} (hp : p.Prime) (ht : 2 < p) {z : ℂ}
    (hz : 0 < z.re) (hy : |z.im| ≤ 1) :
    ‖(1 - 1 / (p : ℂ)) * (1 - (p : ℂ)^(-z)) /
      (1 - 2 / (p : ℂ) + (p : ℂ)^(-1-z))‖ ≤
      2 * min 2 (‖z‖ * Real.log (p : ℝ)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp' : (2 : ℝ) < p := by exact_mod_cast ht
  have hlow := denom_lower hp ht hz hy
  have hden : (p : ℂ)-2+(p:ℂ)^(-z) ≠ 0 := by
    intro hh
    rw [hh,norm_zero] at hlow
    linarith
  have hpow : (p : ℂ)^(-1-z) = (p:ℂ)⁻¹ * (p:ℂ)^(-z) := by
    rw [sub_eq_add_neg,Complex.cpow_add _ _ hp0,Complex.cpow_neg_one]
  have hfactor : (1 - 1 / (p : ℂ)) * (1 - (p : ℂ)^(-z)) /
      (1 - 2 / (p : ℂ) + (p : ℂ)^(-1-z)) =
      ((p-1 : ℂ) / ((p : ℂ)-2+(p : ℂ)^(-z))) * (1 - (p : ℂ)^(-z)) := by
    rw [hpow,show 1 - 2/(p:ℂ)+(p:ℂ)⁻¹*(p:ℂ)^(-z) =
        ((p:ℂ)-2+(p:ℂ)^(-z))/(p:ℂ) by field_simp]
    field_simp
  have hnorm : ‖(p : ℂ)-1‖ = (p:ℝ)-1 := by
    rw [show (p : ℂ)-1 = (((p:ℝ)-1:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  rw [hfactor,norm_mul,norm_div,hnorm]
  exact mul_le_mul ((div_le_iff₀ (norm_pos_iff.mpr hden)).mpr hlow)
    (norm_one_sub_negpow hp.one_lt.le hz) (norm_nonneg _) (by norm_num)

theorem budget_of_product {N : ℕ} {z W : ℂ} (hz : 0 < z.re) (hy : |z.im| ≤ 1)
    (h : W = (if 4 ∣ N then 2 * (1 - (2 : ℂ) ^ (-z)) else 1) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
        (1 - 1 / (p : ℂ)) * (1 - (p : ℂ) ^ (-z)) /
          (1 - 2 / (p : ℂ) + (p : ℂ)^(-1-z))) :
    ‖W‖ ≤ (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
        2 * min 2 (‖z‖ * Real.log (p : ℝ)) := by
  rw [h,norm_mul,norm_prod]
  have ht : ‖(if 4 ∣ N then 2 * (1 - (2 : ℂ)^(-z)) else 1)‖ ≤
      (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) := by
    split_ifs
    · simpa [norm_mul] using
        (mul_le_mul_of_nonneg_left (norm_one_sub_negpow (p:=2) (by decide) hz) (by norm_num : (0:ℝ) ≤ 2))
    · simp
  apply mul_le_mul ht (Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p hp => ?_))
    (Finset.prod_nonneg fun p _ => norm_nonneg _) ((norm_nonneg _).trans ht)
  exact local_norm (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    (Finset.mem_filter.mp hp).2 hz hy

end ParityCentral49
theorem Conjectures.Goldbach.AlpogeRouteSignedParityCentralBudget : (
by
  classical
  exact
    let Delta : ℕ → ℂ := fun q => (ArithmeticFunction.moebius q : ℂ) +
      if 2 ∣ q then (ArithmeticFunction.moebius (q/2) : ℂ) else 0
    let D : ℕ → ℂ → ℂ := fun p z => 1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1-z)
    let R : ℕ → ℂ → ℂ := fun p z => (1 - (p : ℂ) ^ (-1+z)) / D p z
    let S : ℕ → ℂ → ℂ := fun N z =>
      ∑ q ∈ N.divisors, Delta q * (q : ℂ) ^ (-z) * (∏ p ∈ q.primeFactors, R p z)
    ∀ (N : ℕ) (z : ℂ), 2 ≤ N → 0 < z.re → |z.im| ≤ 1 →
      ‖S N z‖ ≤
        (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) *
          ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
            2 * min 2 (‖z‖ * Real.log (p : ℝ))
) := by
  dsimp only
  intro N z hN hz hy
  apply ParityCentral49.budget_of_product (N := N) hz hy
  change (∑ q ∈ N.divisors, ((ArithmeticFunction.moebius q : ℂ) +
      if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) *
      (q : ℂ)^(-z) * ∏ p ∈ q.primeFactors, ParityLocal49.R p z) =
    (if 4 ∣ N then 2 * (1 - (2 : ℂ)^(-z)) else 1) *
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
        (1 - 1/(p:ℂ))*(1-(p:ℂ)^(-z))/ParityLocal49.D p z
  classical
  rw [ParityDisc49.parity_factorization N z (fun p => ParityLocal49.R p z) (by omega)]
  congr 1
  · split_ifs
    · exact ParityLocal49.four_factor z
    · rfl
  · refine Finset.prod_congr rfl fun p hp => ?_
    exact ParityLocal49.odd_factor p z (Finset.mem_filter.mp hp).2 hz
