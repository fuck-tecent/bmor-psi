import Mathlib
import Conjectures.SieveParity.KloostermanGeneralWeilBound

/-!
Auxiliary analytic and arithmetic lemmas for Duke-Friedlander-Iwaniec (1997) Theorem 1.
Uses Conjectures.SieveParity.KloostermanGeneralWeilBound for the complete Kloosterman Weil bound.
-/

namespace Dfi1997Thm1

open Finset BigOperators

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

lemma e_zero : e 0 = 1 := by
  unfold e
  simp

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  unfold e
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, e_add]

lemma star_e (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_eq_of_int_sub {x y : ℝ} {k : ℤ} (h : x - y = (k : ℝ)) : e x = e y := by
  have hx : x = y + (k : ℝ) := by linarith
  rw [hx, e_add, e_int, mul_one]

lemma norm_e_sub_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : e x - e y = e y * (Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one]
    have hmul : e y * Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) = e x := by
      unfold e
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hmul]
  rw [h1, norm_mul, norm_e, one_mul]
  have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - y))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h2
  exact h2

lemma e_pow_nat (x : ℝ) (n : ℕ) : (e x) ^ n = e ((n : ℝ) * x) := by
  induction n with
  | zero => simp [e_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← e_add]
    congr 1
    push_cast
    ring

lemma coprime_lcm_right {m a b : ℕ} (h1 : Nat.Coprime m a) (h2 : Nat.Coprime m b) :
    Nat.Coprime m (Nat.lcm a b) :=
  (h1.mul_right h2).coprime_dvd_right (Nat.lcm_dvd_mul a b)

lemma gcd_mul_le_mul_gcd (x y z : ℕ) : Nat.gcd (x * y) z ≤ Nat.gcd x z * Nat.gcd y z := by
  by_cases hz : z = 0
  · subst hz; simp
  have hz_pos : 0 < z := Nat.pos_of_ne_zero hz
  let g := Nat.gcd x z
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x hz_pos
  have hgx : g ∣ x := Nat.gcd_dvd_left x z
  have hgz : g ∣ z := Nat.gcd_dvd_right x z
  have hcop : Nat.Coprime (x / g) (z / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hrew : Nat.gcd (x * y) z = g * Nat.gcd ((x / g) * y) (z / g) := by
    have hx : x = g * (x / g) := (Nat.mul_div_cancel' hgx).symm
    have hzeq : z = g * (z / g) := (Nat.mul_div_cancel' hgz).symm
    conv_lhs => rw [hx, hzeq, mul_assoc]
    exact Nat.gcd_mul_left g ((x / g) * y) (z / g)
  have hcancel : Nat.gcd ((x / g) * y) (z / g) = Nat.gcd y (z / g) := by
    rw [mul_comm (x / g) y, hcop.gcd_mul_right_cancel]
  have hle : Nat.gcd y (z / g) ≤ Nat.gcd y z :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right y hz_pos)
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.div_dvd_of_dvd hgz)))
  rw [hrew, hcancel]
  exact Nat.mul_le_mul_left g hle

lemma norm_one_sub_e_neg (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    4 * min θ (1 - θ) ≤ ‖1 - e (-θ)‖ := by
  have hfact : 1 - e (-θ) =
      e (-(θ / 2)) * (Complex.exp ((Real.pi * θ : ℝ) * Complex.I) -
        Complex.exp (-((Real.pi * θ : ℝ) * Complex.I))) := by
    rw [mul_sub]
    have ha : e (-(θ / 2)) * Complex.exp ((Real.pi * θ : ℝ) * Complex.I) = 1 := by
      unfold e
      rw [← Complex.exp_add]
      have hz : 2 * (Real.pi : ℂ) * Complex.I * ((-(θ / 2) : ℝ) : ℂ) +
          ((Real.pi * θ : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast
        ring
      rw [hz, Complex.exp_zero]
    have hb : e (-(θ / 2)) * Complex.exp (-((Real.pi * θ : ℝ) * Complex.I)) = e (-θ) := by
      unfold e
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [ha, hb]
  rw [hfact, norm_mul, norm_e, one_mul]
  have hsin : Complex.exp ((Real.pi * θ : ℝ) * Complex.I) -
      Complex.exp (-((Real.pi * θ : ℝ) * Complex.I)) =
      2 * Complex.I * ((Real.sin (Real.pi * θ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1' : ((Real.pi * θ : ℝ) : ℂ) * Complex.I = (Real.pi * θ : ℂ) * Complex.I := by
      push_cast
      rfl
    have h2' : -((Real.pi * θ : ℝ) : ℂ) * Complex.I = -((Real.pi * θ : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h1', h2']
    have hI2 : (2 * Complex.I) * (2 * Complex.I) = -4 := by
      calc
        (2 * Complex.I) * (2 * Complex.I) = 4 * Complex.I ^ 2 := by ring
        _ = 4 * (-1) := by rw [Complex.I_sq]
        _ = -4 := by norm_num
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [h2I]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real]
  set r : ℝ := min θ (1 - θ)
  have hr_pos : 0 < r := lt_min h0 (by linarith)
  have hr_half : r ≤ 1 / 2 := by
    by_cases hle : θ ≤ 1 - θ
    · have : r = θ := min_eq_left hle
      linarith
    · have : r = 1 - θ := min_eq_right (le_of_not_ge hle)
      linarith
  have hsin_eq : Real.sin (Real.pi * θ) = Real.sin (Real.pi * r) := by
    by_cases hle : θ ≤ 1 - θ
    · rw [show r = θ from min_eq_left hle]
    · rw [show r = 1 - θ from min_eq_right (le_of_not_ge hle)]
      have harg : Real.pi * (1 - θ) = Real.pi - Real.pi * θ := by ring
      rw [harg, Real.sin_pi_sub]
  rw [hsin_eq]
  have hpi_r_nonneg : 0 ≤ Real.pi * r := by positivity
  have hpi_r_le : Real.pi * r ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpi_r_nonneg (by linarith [Real.pi_pos])
  rw [Real.norm_eq_abs, abs_of_nonneg hsin_nonneg]
  have hbound : 2 / Real.pi * (Real.pi * r) ≤ Real.sin (Real.pi * r) :=
    Real.mul_le_sin hpi_r_nonneg hpi_r_le
  have hsimp : 2 / Real.pi * (Real.pi * r) = 2 * r := by
    field_simp [Real.pi_ne_zero]
  rw [hsimp] at hbound
  linarith

lemma geom_sum_e_bound (q : ℕ) (hq : 1 ≤ q) (h : ℕ) (hh1 : 1 ≤ h) (hh2 : h < q)
    (A B : ℕ) :
    ‖∑ m ∈ Finset.Ioc A B, e (-((h : ℝ) * (m : ℝ) / (q : ℝ)))‖ ≤
      (q : ℝ) / (2 * ((min h (q - h) : ℕ) : ℝ)) := by
  by_cases hAB : A < B
  · set z : ℂ := e (-((h : ℝ) / (q : ℝ)))
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hθ0 : 0 < (h : ℝ) / (q : ℝ) := by positivity
    have hθ1 : (h : ℝ) / (q : ℝ) < 1 := by
      rw [div_lt_one hq_pos]
      exact_mod_cast hh2
    have h1sub : 4 * min ((h : ℝ) / (q : ℝ)) (1 - (h : ℝ) / (q : ℝ)) ≤ ‖1 - z‖ :=
      norm_one_sub_e_neg ((h : ℝ) / (q : ℝ)) hθ0 hθ1
    have hmin_eq : min ((h : ℝ) / (q : ℝ)) (1 - (h : ℝ) / (q : ℝ)) =
        ((min h (q - h) : ℕ) : ℝ) / (q : ℝ) := by
      have hsub : 1 - (h : ℝ) / (q : ℝ) = ((q - h : ℕ) : ℝ) / (q : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hh2)]
        field_simp [hq_pos.ne']
      rw [hsub]
      by_cases hle : h ≤ q - h
      · have hleR : (h : ℝ) / (q : ℝ) ≤ ((q - h : ℕ) : ℝ) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle) hq_pos.le
        rw [min_eq_left hleR, min_eq_left hle]
      · have hle' : q - h ≤ h := le_of_not_ge hle
        have hleR : ((q - h : ℕ) : ℝ) / (q : ℝ) ≤ (h : ℝ) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle') hq_pos.le
        rw [min_eq_right hleR, min_eq_right hle']
    rw [hmin_eq] at h1sub
    have hr_pos : (0 : ℝ) < ((min h (q - h) : ℕ) : ℝ) := by
      exact_mod_cast (lt_min (show 0 < h by omega) (show 0 < q - h by omega))
    have hnorm_pos : 0 < ‖1 - z‖ := by
      have : 0 < 4 * (((min h (q - h) : ℕ) : ℝ) / (q : ℝ)) := by positivity
      linarith
    have hz_ne : z ≠ 1 := by
      intro hz
      rw [hz, sub_self, norm_zero] at hnorm_pos
      exact lt_irrefl 0 hnorm_pos
    have hsum_eq : ∑ m ∈ Finset.Ioc A B, e (-((h : ℝ) * (m : ℝ) / (q : ℝ))) =
        z ^ (A + 1) * ∑ j ∈ Finset.range (B - A), z ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - (A + 1)) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Ioc] at hm
        rw [Finset.mem_range]
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.mem_Ioc] at hm₁ hm₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨A + 1 + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Ioc] at hm
        rw [← pow_add, show A + 1 + (m - (A + 1)) = m by omega, e_pow_nat]
        congr 1
        ring
    rw [hsum_eq, geom_sum_eq hz_ne, norm_mul, norm_pow, norm_e, one_pow, one_mul, norm_div]
    have hnum : ‖z ^ (B - A) - 1‖ ≤ 2 := by
      calc
        ‖z ^ (B - A) - 1‖ ≤ ‖z ^ (B - A)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, norm_e, one_pow, norm_one]
        _ = 2 := by norm_num
    have hden : ‖z - 1‖ = ‖1 - z‖ := norm_sub_rev z 1
    rw [hden]
    calc
      ‖z ^ (B - A) - 1‖ / ‖1 - z‖ ≤ 2 / (4 * (((min h (q - h) : ℕ) : ℝ) / (q : ℝ))) :=
        div_le_div₀ (by positivity) hnum (by positivity) h1sub
      _ = (q : ℝ) / (2 * ((min h (q - h) : ℕ) : ℝ)) := by
        field_simp [hq_pos.ne', hr_pos.ne']
        ring
  · have hemp : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity

lemma harmonic_le_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ Real.log (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hexp : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((m + 1 : ℕ) : ℝ))) := by
        have h1 := Real.add_one_le_exp (-(1 / ((m + 1 : ℕ) : ℝ)))
        have h2 : -(1 / ((m + 1 : ℕ) : ℝ)) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp [hm1_pos.ne']
          ring
        linarith
      have hlog := Real.log_le_log (by positivity) hexp
      rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_exp] at hlog
      linarith
    linarith

lemma sum_range_e_mod_eq_zero {d : ℕ} (hd : 1 ≤ d) {b : ℤ}
    (hndvd : ¬ ((d : ℤ) ∣ b)) :
    ∑ t ∈ Finset.range d, e ((b : ℝ) * (t : ℝ) / (d : ℝ)) = 0 := by
  set z : ℂ := e ((b : ℝ) / (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsum : ∑ t ∈ Finset.range d, e ((b : ℝ) * (t : ℝ) / (d : ℝ)) =
      ∑ t ∈ Finset.range d, z ^ t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [e_pow_nat]
    congr 1
    ring
  rw [hsum]
  have hz_ne : z ≠ 1 := by
    intro hz
    unfold z e at hz
    rw [Complex.exp_eq_one_iff] at hz
    obtain ⟨k, hk⟩ := hz
    have hpiI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcast : ((b : ℝ) / (d : ℝ) : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hpiI
      calc
        2 * (Real.pi : ℂ) * Complex.I * ((b : ℝ) / (d : ℝ) : ℂ)
            = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
                simpa [div_eq_mul_inv] using hk
        _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
    have hreal : (b : ℝ) / (d : ℝ) = (k : ℝ) := by exact_mod_cast hcast
    have hintR : (b : ℝ) = (d : ℝ) * (k : ℝ) := by
      field_simp [hd_pos.ne'] at hreal
      linarith
    have hint : b = (d : ℤ) * k := by exact_mod_cast hintR
    exact hndvd ⟨k, hint⟩
  rw [geom_sum_eq hz_ne]
  have hpow : z ^ d = 1 := by
    rw [e_pow_nat]
    have hmul : (d : ℝ) * ((b : ℝ) / (d : ℝ)) = (b : ℝ) := by
      field_simp [hd_pos.ne']
    rw [hmul, e_int]
  rw [hpow, sub_self, zero_div]

set_option maxHeartbeats 800000 in
private lemma ramanujan_mobius_swap (q : ℕ) (hq : 1 ≤ q) (b : ℤ) :
    ∑ y ∈ (Finset.range q).filter (fun y => Nat.Coprime y q),
      e ((b : ℝ) * ((y : ℝ) / (q : ℝ))) =
    ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
      ∑ t ∈ Finset.range (q / d), e ((b : ℝ) * (t : ℝ) / ((q / d : ℕ) : ℝ)) := by
  have hq0 : q ≠ 0 := by omega
  have hmob :
      ∑ y ∈ (Finset.range q).filter (fun y => Nat.Coprime y q),
        e ((b : ℝ) * ((y : ℝ) / (q : ℝ))) =
      ∑ y ∈ Finset.range q,
        (∑ d ∈ (Nat.gcd y q).divisors, (ArithmeticFunction.moebius d : ℂ)) *
          e ((b : ℝ) * ((y : ℝ) / (q : ℝ))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hg : ∑ d ∈ (Nat.gcd y q).divisors, (ArithmeticFunction.moebius d : ℂ) =
        if Nat.gcd y q = 1 then 1 else 0 := by
      have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ))
          (Nat.gcd y q) = ∑ d ∈ (Nat.gcd y q).divisors, ArithmeticFunction.moebius d :=
        ArithmeticFunction.coe_mul_zeta_apply
      rw [ArithmeticFunction.moebius_mul_coe_zeta] at h1
      have h2 : ∑ d ∈ (Nat.gcd y q).divisors, (ArithmeticFunction.moebius d : ℤ) =
          if Nat.gcd y q = 1 then 1 else 0 := by
        simpa [ArithmeticFunction.one_apply] using h1.symm
      have h3 : ((∑ d ∈ (Nat.gcd y q).divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) =
          if Nat.gcd y q = 1 then (1 : ℂ) else 0 := by
        rw [h2]
        split_ifs <;> simp
      simpa using h3
    rw [hg]
    unfold Nat.Coprime
    split_ifs <;> simp
  rw [hmob]
  have hstep1 :
      ∑ y ∈ Finset.range q,
        (∑ d ∈ (Nat.gcd y q).divisors, (ArithmeticFunction.moebius d : ℂ)) *
          e ((b : ℝ) * ((y : ℝ) / (q : ℝ))) =
      ∑ y ∈ Finset.range q, ∑ d ∈ q.divisors,
        if d ∣ y then (ArithmeticFunction.moebius d : ℂ) * e ((b : ℝ) * ((y : ℝ) / (q : ℝ)))
        else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun d _ => rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdy, hdq⟩, _⟩
      exact ⟨⟨hdq, hq0⟩, hdy⟩
    · rintro ⟨⟨hdq, _⟩, hdy⟩
      exact ⟨⟨hdy, hdq⟩, (Nat.gcd_pos_of_pos_right y (by omega)).ne'⟩
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun y _ => y / d) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    rw [Finset.mem_range]
    exact Nat.div_lt_div_of_lt_of_dvd hd_dvd hy.1
  · intro y₁ hy₁ y₂ hy₂ hdiv
    rw [Finset.mem_filter] at hy₁ hy₂
    have h1 := Nat.mul_div_cancel' hy₁.2
    have h2 := Nat.mul_div_cancel' hy₂.2
    rw [← h1, ← h2, hdiv]
  · intro t ht
    rw [Finset.mem_range] at ht
    refine ⟨d * t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right d t⟩,
      Nat.mul_div_cancel_left t hd_pos⟩
    calc
      d * t < d * (q / d) := Nat.mul_lt_mul_of_pos_left ht hd_pos
      _ = q := Nat.mul_div_cancel' hd_dvd
  · intro y hy
    rw [Finset.mem_filter] at hy
    congr 1
    have hq_eq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
    have hy_eq : (y : ℝ) = (d : ℝ) * ((y / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hy.2).symm
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    rw [hq_eq, hy_eq]
    field_simp [hd_ne]

lemma norm_ramanujan_sum_le (q : ℕ) [NeZero q] (b : ℤ) :
    ‖∑ x : (ZMod q)ˣ, e ((b : ℝ) * ((((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)))‖ ≤
      ((Nat.divisors q).card : ℝ) * (Nat.gcd b.natAbs q : ℝ) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
  have hinv_sum :
      ∑ x : (ZMod q)ˣ, e ((b : ℝ) * ((((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ))) =
      ∑ x : (ZMod q)ˣ, e ((b : ℝ) * (((x : ZMod q).val : ℝ) / (q : ℝ))) := by
    refine Finset.sum_bij (fun x _ => x⁻¹) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x _ y _ h; exact inv_injective h
    · intro y _; exact ⟨y⁻¹, Finset.mem_univ _, inv_inv y⟩
    · intro x _; rfl
  rw [hinv_sum]
  have hrange :
      ∑ x : (ZMod q)ˣ, e ((b : ℝ) * (((x : ZMod q).val : ℝ) / (q : ℝ))) =
      ∑ y ∈ (Finset.range q).filter (fun y => Nat.Coprime y q),
        e ((b : ℝ) * ((y : ℝ) / (q : ℝ))) := by
    refine Finset.sum_bij (fun x _ => (x : ZMod q).val) ?_ ?_ ?_ ?_
    · intro x _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      have hu : IsUnit ((x : ZMod q).val : ZMod q) := by
        rw [ZMod.natCast_zmod_val]
        exact x.isUnit
      exact (ZMod.isUnit_iff_coprime _ q).mp hu
    · intro x _ y _ h
      exact Units.ext (ZMod.val_injective q h)
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_range] at hy
      have hu : IsUnit (y : ZMod q) := (ZMod.isUnit_iff_coprime y q).mpr hy.2
      exact ⟨hu.unit, Finset.mem_univ _, by simp [ZMod.val_natCast_of_lt hy.1]⟩
    · intro x _; rfl
  rw [hrange, ramanujan_mobius_swap q hq b]
  calc
    ‖∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ t ∈ Finset.range (q / d), e ((b : ℝ) * (t : ℝ) / ((q / d : ℕ) : ℝ))‖
      ≤ ∑ d ∈ q.divisors, ‖(ArithmeticFunction.moebius d : ℂ) *
          ∑ t ∈ Finset.range (q / d), e ((b : ℝ) * (t : ℝ) / ((q / d : ℕ) : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ q.divisors, (Nat.gcd b.natAbs q : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd).1
        have hqd_pos : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd)
          (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
        rw [norm_mul]
        have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          have habs : |ArithmeticFunction.moebius d| ≤ 1 := by
            by_cases hsq : Squarefree d
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one,
                one_pow]
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, abs_zero]
              norm_num
          exact_mod_cast habs
        by_cases hdiv : ((q / d : ℕ) : ℤ) ∣ b
        · have hdiv_nat : (q / d) ∣ b.natAbs := Int.natCast_dvd.mp hdiv
          have hdiv_q : (q / d) ∣ q := Nat.div_dvd_of_dvd hd_dvd
          have hle_gcd : (q / d) ≤ Nat.gcd b.natAbs q :=
            Nat.le_of_dvd (Nat.gcd_pos_of_pos_right b.natAbs (by omega))
              (Nat.dvd_gcd hdiv_nat hdiv_q)
          have hinner :
              ‖∑ t ∈ Finset.range (q / d), e ((b : ℝ) * (t : ℝ) / ((q / d : ℕ) : ℝ))‖ ≤
                ((q / d : ℕ) : ℝ) := by
            calc
              ‖∑ t ∈ Finset.range (q / d), e ((b : ℝ) * (t : ℝ) / ((q / d : ℕ) : ℝ))‖
                  ≤ ∑ t ∈ Finset.range (q / d), ‖e ((b : ℝ) * (t : ℝ) / ((q / d : ℕ) : ℝ))‖ :=
                    norm_sum_le _ _
              _ = ∑ _t ∈ Finset.range (q / d), (1 : ℝ) :=
                    Finset.sum_congr rfl fun _ _ => norm_e _
              _ = ((q / d : ℕ) : ℝ) := by simp
          calc
            ‖(ArithmeticFunction.moebius d : ℂ)‖ *
                ‖∑ t ∈ Finset.range (q / d), e ((b : ℝ) * (t : ℝ) / ((q / d : ℕ) : ℝ))‖
              ≤ 1 * ((q / d : ℕ) : ℝ) := mul_le_mul hmu hinner (norm_nonneg _) zero_le_one
            _ ≤ (Nat.gcd b.natAbs q : ℝ) := by
                rw [one_mul]
                exact_mod_cast hle_gcd
        · rw [sum_range_e_mod_eq_zero hqd_pos hdiv, norm_zero, mul_zero]
          positivity
    _ = ((Nat.divisors q).card : ℝ) * (Nat.gcd b.natAbs q : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]

lemma norm_complete_kloosterman_int_le (q : ℕ) [NeZero q] (h : ℕ) (b : ℤ) :
    ‖∑ x : (ZMod q)ˣ,
        e ((((h : ℝ) * ((x : ZMod q).val : ℝ)) +
          ((b : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ))‖ ≤
      ((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd h q : ℝ) * (q : ℝ)) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
  let n : ℕ := (Int.emod b (q : ℤ)).toNat
  have hn_eq : (n : ℤ) = Int.emod b (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg b (by exact_mod_cast hq0))
  have hsum_eq :
      ∑ x : (ZMod q)ˣ,
        e ((((h : ℝ) * ((x : ZMod q).val : ℝ)) +
          ((b : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ)) =
      ∑ x : (ZMod q)ˣ,
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
          (((h * (x : ZMod q).val + n * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) / (q : ℂ))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hdiv : (q : ℤ) ∣ (b - (n : ℤ)) := by
      rw [hn_eq]
      refine ⟨Int.ediv b (q : ℤ), ?_⟩
      have h1 := Int.emod_add_mul_ediv b (q : ℤ)
      exact (eq_sub_of_add_eq' h1).symm
    obtain ⟨k, hk⟩ := hdiv
    have hdiff :
        (((h : ℝ) * ((x : ZMod q).val : ℝ)) +
          ((b : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ) -
        (((h : ℝ) * ((x : ZMod q).val : ℝ)) +
          ((n : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ) =
        ((k * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) : ℤ) : ℝ) := by
      have hkR : (b : ℝ) - (n : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
      push_cast
      field_simp [hqR]
      nlinarith [hkR]
    rw [e_eq_of_int_sub hdiff]
    unfold e
    congr 1
    push_cast
    ring
  rw [hsum_eq]
  have hweil := Conjectures.SieveParity.KloostermanGeneralWeilBound q h n hq
  dsimp only at hweil
  simp only [hq0, ↓reduceDIte] at hweil
  refine le_trans hweil ?_
  have hgcd_le : Nat.gcd (Nat.gcd h n) q ≤ Nat.gcd h q :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right h (by omega))
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
  have hgcd_leR : (Nat.gcd (Nat.gcd h n) q : ℝ) ≤ (Nat.gcd h q : ℝ) := by exact_mod_cast hgcd_le
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hgcd_leR (Nat.cast_nonneg q)))
    (Nat.cast_nonneg _)

lemma sum_e_zmod_orthog (q : ℕ) [NeZero q] (m : ℕ) (x : (ZMod q)ˣ) :
    ∑ h ∈ Finset.range q,
      e ((h : ℝ) * (((x : ZMod q).val : ℝ) - (m : ℝ)) / (q : ℝ)) =
    if (m : ZMod q) = (x : ZMod q) then (q : ℂ) else 0 := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
  let diff : ℤ := ((x : ZMod q).val : ℤ) - (m : ℤ)
  have hcast : ∀ h : ℕ,
      (h : ℝ) * (((x : ZMod q).val : ℝ) - (m : ℝ)) / (q : ℝ) =
        (diff : ℝ) * (h : ℝ) / (q : ℝ) := by
    intro h
    dsimp [diff]
    push_cast
    ring
  simp_rw [hcast]
  by_cases hmx : (m : ZMod q) = (x : ZMod q)
  · simp only [hmx, ↓reduceIte]
    have hdvd : (q : ℤ) ∣ diff := by
      have hz : (diff : ZMod q) = 0 := by
        dsimp [diff]
        push_cast
        rw [ZMod.natCast_zmod_val, hmx, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd diff q).mp hz
    obtain ⟨k, hk⟩ := hdvd
    have hterm : ∀ h ∈ Finset.range q, e ((diff : ℝ) * (h : ℝ) / (q : ℝ)) = 1 := by
      intro h _
      have hkR : (diff : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
      have hval : (diff : ℝ) * (h : ℝ) / (q : ℝ) = ((k * (h : ℤ) : ℤ) : ℝ) := by
        rw [hkR]
        push_cast
        field_simp [hqR]
      rw [hval, e_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hmx, ↓reduceIte]
    have hndvd : ¬ ((q : ℤ) ∣ diff) := by
      intro hdvd
      have hz : (diff : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd diff q).mpr hdvd
      dsimp [diff] at hz
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      exact hmx (sub_eq_zero.mp hz).symm
    exact sum_range_e_mod_eq_zero hq hndvd

lemma sum_sqrt_gcd_div_le (q : ℕ) (hq : 1 ≤ q) :
    ∑ r ∈ Finset.Icc 1 q, Real.sqrt (Nat.gcd r q : ℝ) / (r : ℝ) ≤
      ((Nat.divisors q).card : ℝ) * (Real.log (q : ℝ) + 1) := by
  have hmaps : ∀ r ∈ Finset.Icc 1 q, Nat.gcd r q ∈ q.divisors := fun r _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right r q, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    ∑ g ∈ q.divisors, ∑ r ∈ (Finset.Icc 1 q).filter (fun r => Nat.gcd r q = g),
        Real.sqrt (Nat.gcd r q : ℝ) / (r : ℝ)
      ≤ ∑ g ∈ q.divisors, (Real.log (q : ℝ) + 1) := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hg_dvd : g ∣ q := (Nat.mem_divisors.mp hg).1
        have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd (by omega)
        have hstep1 :
            ∑ r ∈ (Finset.Icc 1 q).filter (fun r => Nat.gcd r q = g),
              Real.sqrt (Nat.gcd r q : ℝ) / (r : ℝ) ≤
            (Real.sqrt (g : ℝ) / (g : ℝ)) * ∑ t ∈ Finset.Icc 1 q, (1 : ℝ) / (t : ℝ) := by
          rw [Finset.mul_sum]
          have hrew :
              ∑ r ∈ (Finset.Icc 1 q).filter (fun r => Nat.gcd r q = g),
                Real.sqrt (Nat.gcd r q : ℝ) / (r : ℝ) =
              ∑ t ∈ Finset.image (fun r => r / g) ((Finset.Icc 1 q).filter (fun r => Nat.gcd r q = g)),
                (Real.sqrt (g : ℝ) / (g : ℝ)) * ((1 : ℝ) / (t : ℝ)) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun r hr => ?_
              rw [Finset.mem_filter] at hr
              have hgr : g ∣ r := hr.2 ▸ Nat.gcd_dvd_left r q
              have hr_eq : (r : ℝ) = (g : ℝ) * ((r / g : ℕ) : ℝ) := by
                exact_mod_cast (Nat.mul_div_cancel' hgr).symm
              rw [hr.2, hr_eq]
              ring
            · intro r₁ hr₁ r₂ hr₂ hdiv
              rw [Finset.mem_coe, Finset.mem_filter] at hr₁ hr₂
              have h1 := Nat.mul_div_cancel' (hr₁.2 ▸ Nat.gcd_dvd_left r₁ q)
              have h2 := Nat.mul_div_cancel' (hr₂.2 ▸ Nat.gcd_dvd_left r₂ q)
              rw [← h1, ← h2]
              exact congrArg (g * ·) hdiv
          rw [hrew]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨r, hr, rfl⟩
          rw [Finset.mem_filter, Finset.mem_Icc] at hr
          have hgr : g ∣ r := hr.2 ▸ Nat.gcd_dvd_left r q
          have hpos_div : 1 ≤ r / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgr) (by omega)
          exact Finset.mem_Icc.mpr ⟨hpos_div, (Nat.div_le_self r g).trans hr.1.2⟩
        have hsqrt_le : Real.sqrt (g : ℝ) / (g : ℝ) ≤ 1 := by
          have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
          have hsq : Real.sqrt (g : ℝ) ≤ (g : ℝ) := by
            nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (g : ℝ)),
              Real.sqrt_nonneg (g : ℝ)]
          exact (div_le_one (by positivity)).mpr hsq
        have hharm := harmonic_le_log_add_one q hq
        have hharm_nonneg : 0 ≤ ∑ t ∈ Finset.Icc 1 q, (1 : ℝ) / (t : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        calc
          ∑ r ∈ (Finset.Icc 1 q).filter (fun r => Nat.gcd r q = g),
              Real.sqrt (Nat.gcd r q : ℝ) / (r : ℝ)
            ≤ (Real.sqrt (g : ℝ) / (g : ℝ)) * ∑ t ∈ Finset.Icc 1 q, (1 : ℝ) / (t : ℝ) := hstep1
          _ ≤ 1 * (Real.log (q : ℝ) + 1) :=
              mul_le_mul hsqrt_le hharm hharm_nonneg zero_le_one
          _ = Real.log (q : ℝ) + 1 := one_mul _
    _ = ((Nat.divisors q).card : ℝ) * (Real.log (q : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]

lemma incomplete_kloosterman_bound (q : ℕ) (hq : 1 ≤ q) (b : ℤ) (A B : ℕ) (hAB : A ≤ B) :
    ‖∑ m ∈ (Finset.Ioc A B).filter (fun m => Nat.Coprime m q),
        e ((b : ℝ) * ((m : ZMod q)⁻¹.val : ℝ) / (q : ℝ))‖ ≤
      ((B - A : ℕ) : ℝ) / (q : ℝ) * ((Nat.divisors q).card : ℝ) * (Nat.gcd b.natAbs q : ℝ) +
        ((Nat.divisors q).card : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ) := by
  letI : NeZero q := ⟨by omega⟩
  have hq0 : q ≠ 0 := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  by_cases hq1 : q = 1
  · subst hq1
    have hnorm :
        ‖∑ m ∈ (Finset.Ioc A B).filter (fun m => Nat.Coprime m 1),
            e ((b : ℝ) * ((m : ZMod 1)⁻¹.val : ℝ) / (1 : ℝ))‖ ≤ ((B - A : ℕ) : ℝ) := by
      calc
        ‖∑ m ∈ (Finset.Ioc A B).filter (fun m => Nat.Coprime m 1),
            e ((b : ℝ) * ((m : ZMod 1)⁻¹.val : ℝ) / (1 : ℝ))‖
          ≤ ∑ m ∈ (Finset.Ioc A B).filter (fun m => Nat.Coprime m 1),
              ‖e ((b : ℝ) * ((m : ZMod 1)⁻¹.val : ℝ) / (1 : ℝ))‖ := norm_sum_le _ _
        _ = (((Finset.Ioc A B).filter (fun m => Nat.Coprime m 1)).card : ℝ) := by
              simp [norm_e]
        _ ≤ ((Finset.Ioc A B).card : ℝ) := by
              exact_mod_cast Finset.card_filter_le _ _
        _ = ((B - A : ℕ) : ℝ) := by rw [Nat.card_Ioc]
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, div_one, mul_one,
      Nat.gcd_one_right, Real.log_one, zero_add, Real.sqrt_one, one_pow]
    simp only [div_one] at hnorm
    linarith [hnorm]
  · have hq2 : 2 ≤ q := by omega
    let S : ℕ → ℂ := fun h =>
      ∑ x : (ZMod q)ˣ,
        e ((((h : ℝ) * ((x : ZMod q).val : ℝ)) +
          ((b : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ))
    let G : ℕ → ℂ := fun h =>
      ∑ m ∈ Finset.Ioc A B, e (-((h : ℝ) * (m : ℝ) / (q : ℝ)))
    have hfour :
        (q : ℂ) * ∑ m ∈ (Finset.Ioc A B).filter (fun m => Nat.Coprime m q),
            e ((b : ℝ) * ((m : ZMod q)⁻¹.val : ℝ) / (q : ℝ)) =
        ∑ h ∈ Finset.range q, S h * G h := by
      have hlhs :
          (q : ℂ) * ∑ m ∈ (Finset.Ioc A B).filter (fun m => Nat.Coprime m q),
              e ((b : ℝ) * ((m : ZMod q)⁻¹.val : ℝ) / (q : ℝ)) =
          ∑ m ∈ Finset.Ioc A B, ∑ x : (ZMod q)ˣ,
            (if (m : ZMod q) = (x : ZMod q) then (q : ℂ) else 0) *
              e ((b : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hcop : Nat.Coprime m q
        · rw [if_pos hcop]
          have hu : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hcop
          have hpick :
              ∑ x : (ZMod q)ˣ,
                (if (m : ZMod q) = (x : ZMod q) then (q : ℂ) else 0) *
                  e ((b : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) =
              (q : ℂ) * e ((b : ℝ) * (((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) := by
            rw [Finset.sum_eq_single hu.unit]
            · rw [hu.unit_spec]
              simp
            · intro x _ hne
              have hvalne : (m : ZMod q) ≠ (x : ZMod q) := by
                intro heq
                exact hne (Units.ext (by rw [hu.unit_spec, heq]))
              simp [hvalne]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          rw [hpick]
          congr 3
          have hmul1 : (m : ZMod q) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
            calc
              (m : ZMod q) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q)
                = (hu.unit : ZMod q) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [hu.unit_spec]
              _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          have hinv_eq : (m : ZMod q)⁻¹ = ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by
            calc
              (m : ZMod q)⁻¹ = (m : ZMod q)⁻¹ * 1 := (mul_one _).symm
              _ = (m : ZMod q)⁻¹ * ((m : ZMod q) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
                    rw [hmul1]
              _ = ((m : ZMod q) * (m : ZMod q)⁻¹) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by ring
              _ = 1 * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := by
                    rw [ZMod.mul_inv_of_unit _ hu]
              _ = ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) := one_mul _
          rw [hinv_eq]
        · simp only [hcop, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : (m : ZMod q) ≠ (x : ZMod q) := by
            intro heq
            have hu : IsUnit (m : ZMod q) := heq.symm ▸ x.isUnit
            exact hcop ((ZMod.isUnit_iff_coprime m q).mp hu)
          simp [hne]
      rw [hlhs]
      have horth :
          ∑ m ∈ Finset.Ioc A B, ∑ x : (ZMod q)ˣ,
            (if (m : ZMod q) = (x : ZMod q) then (q : ℂ) else 0) *
              e ((b : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) =
          ∑ m ∈ Finset.Ioc A B, ∑ x : (ZMod q)ˣ, ∑ h ∈ Finset.range q,
            e ((((h : ℝ) * ((x : ZMod q).val : ℝ)) +
              ((b : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ)) *
              e (-((h : ℝ) * (m : ℝ) / (q : ℝ))) := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => ?_
        rw [← sum_e_zmod_orthog q m x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← e_add, ← e_add]
        congr 1
        ring
      rw [horth]
      calc
        ∑ m ∈ Finset.Ioc A B, ∑ x : (ZMod q)ˣ, ∑ h ∈ Finset.range q,
            e ((((h : ℝ) * ((x : ZMod q).val : ℝ)) +
              ((b : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ)) *
              e (-((h : ℝ) * (m : ℝ) / (q : ℝ)))
          = ∑ m ∈ Finset.Ioc A B, ∑ h ∈ Finset.range q, ∑ x : (ZMod q)ˣ,
              e ((((h : ℝ) * ((x : ZMod q).val : ℝ)) +
                ((b : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ)) *
                e (-((h : ℝ) * (m : ℝ) / (q : ℝ))) := by
              refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
        _ = ∑ h ∈ Finset.range q, ∑ m ∈ Finset.Ioc A B, ∑ x : (ZMod q)ˣ,
              e ((((h : ℝ) * ((x : ZMod q).val : ℝ)) +
                ((b : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ)) *
                e (-((h : ℝ) * (m : ℝ) / (q : ℝ))) := Finset.sum_comm
        _ = ∑ h ∈ Finset.range q, S h * G h := by
              refine Finset.sum_congr rfl fun h _ => ?_
              dsimp only [S, G]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_mul]
    have hsplit : ∑ h ∈ Finset.range q, S h * G h =
        S 0 * G 0 + ∑ h ∈ Finset.Ico 1 q, S h * G h := by
      have hset : Finset.range q = insert 0 (Finset.Ico 1 q) := by
        ext h
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hset, Finset.sum_insert (by simp)]
    have hS0 : ‖S 0‖ ≤ ((Nat.divisors q).card : ℝ) * (Nat.gcd b.natAbs q : ℝ) := by
      have h0eq : S 0 = ∑ x : (ZMod q)ˣ,
          e ((b : ℝ) * ((((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ))) := by
        dsimp only [S]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        simp
        ring
      rw [h0eq]
      exact norm_ramanujan_sum_le q b
    have hG0 : ‖G 0‖ = ((B - A : ℕ) : ℝ) := by
      dsimp only [G]
      have h1 : ∀ m ∈ Finset.Ioc A B, e (-(((0 : ℕ) : ℝ) * (m : ℝ) / (q : ℝ))) = 1 := by
        intro m _
        simp [e_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one,
        Complex.norm_natCast]
    have hnonzero :
        ‖∑ h ∈ Finset.Ico 1 q, S h * G h‖ ≤
          (q : ℝ) * (((Nat.divisors q).card : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ)) := by
      calc
        ‖∑ h ∈ Finset.Ico 1 q, S h * G h‖
          ≤ ∑ h ∈ Finset.Ico 1 q, ‖S h * G h‖ := norm_sum_le _ _
        _ ≤ ∑ h ∈ Finset.Ico 1 q,
              (((Nat.divisors q).card : ℝ) * Real.sqrt ((Nat.gcd h q : ℝ) * (q : ℝ))) *
                ((q : ℝ) / (2 * ((min h (q - h) : ℕ) : ℝ))) := by
              refine Finset.sum_le_sum fun h hh => ?_
              rw [Finset.mem_Ico] at hh
              rw [norm_mul]
              exact mul_le_mul (norm_complete_kloosterman_int_le q h b)
                (geom_sum_e_bound q hq h hh.1 hh.2 A B) (norm_nonneg _) (by positivity)
        _ = (q : ℝ) * ((Nat.divisors q).card : ℝ) * Real.sqrt (q : ℝ) / 2 *
              ∑ h ∈ Finset.Ico 1 q, Real.sqrt (Nat.gcd h q : ℝ) / ((min h (q - h) : ℕ) : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Real.sqrt_mul (Nat.cast_nonneg _)]
              ring
        _ ≤ (q : ℝ) * ((Nat.divisors q).card : ℝ) * Real.sqrt (q : ℝ) / 2 *
              (2 * ∑ r ∈ Finset.Icc 1 q, Real.sqrt (Nat.gcd r q : ℝ) / (r : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hdom :
                  ∑ h ∈ Finset.Ico 1 q, Real.sqrt (Nat.gcd h q : ℝ) / ((min h (q - h) : ℕ) : ℝ) ≤
                  ∑ h ∈ Finset.Ico 1 q,
                    (Real.sqrt (Nat.gcd h q : ℝ) / (h : ℝ) +
                      Real.sqrt (Nat.gcd (q - h) q : ℝ) / ((q - h : ℕ) : ℝ)) := by
                refine Finset.sum_le_sum fun h hh => ?_
                rw [Finset.mem_Ico] at hh
                have hgcd_sym : Nat.gcd (q - h) q = Nat.gcd h q := by
                  have hadd : (q - h) + h = q := Nat.sub_add_cancel (le_of_lt hh.2)
                  calc
                    Nat.gcd (q - h) q = Nat.gcd (q - h) ((q - h) + h) := by rw [hadd]
                    _ = Nat.gcd (q - h) h := Nat.gcd_self_add_right (q - h) h
                    _ = Nat.gcd h (q - h) := Nat.gcd_comm _ _
                    _ = Nat.gcd h ((q - h) + h) := by
                          rw [add_comm, Nat.gcd_self_add_right]
                    _ = Nat.gcd h q := by rw [hadd]
                rw [hgcd_sym]
                by_cases hle : h ≤ q - h
                · rw [min_eq_left hle]
                  have hnn : 0 ≤ Real.sqrt (Nat.gcd h q : ℝ) / ((q - h : ℕ) : ℝ) := by positivity
                  linarith
                · rw [min_eq_right (le_of_not_ge hle)]
                  have hnn : 0 ≤ Real.sqrt (Nat.gcd h q : ℝ) / (h : ℝ) := by positivity
                  linarith
              have hsym :
                  ∑ h ∈ Finset.Ico 1 q, Real.sqrt (Nat.gcd (q - h) q : ℝ) / ((q - h : ℕ) : ℝ) =
                  ∑ h ∈ Finset.Ico 1 q, Real.sqrt (Nat.gcd h q : ℝ) / (h : ℝ) := by
                refine Finset.sum_bij (fun h _ => q - h) ?_ ?_ ?_ ?_
                · intro h hh; rw [Finset.mem_Ico] at hh ⊢; omega
                · intro h₁ hh₁ h₂ hh₂ heq; rw [Finset.mem_Ico] at hh₁ hh₂; omega
                · intro r hr; rw [Finset.mem_Ico] at hr
                  exact ⟨q - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro h _; rfl
              have hsub :
                  ∑ h ∈ Finset.Ico 1 q, Real.sqrt (Nat.gcd h q : ℝ) / (h : ℝ) ≤
                  ∑ r ∈ Finset.Icc 1 q, Real.sqrt (Nat.gcd r q : ℝ) / (r : ℝ) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro h hh; rw [Finset.mem_Ico] at hh; exact Finset.mem_Icc.mpr ⟨hh.1, le_of_lt hh.2⟩
              rw [Finset.sum_add_distrib, hsym] at hdom
              linarith
        _ ≤ (q : ℝ) * ((Nat.divisors q).card : ℝ) * Real.sqrt (q : ℝ) / 2 *
              (2 * (((Nat.divisors q).card : ℝ) * (Real.log (q : ℝ) + 1))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith [sum_sqrt_gcd_div_le q hq]
        _ = (q : ℝ) * (((Nat.divisors q).card : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ)) := by
              ring
    have htotal :
        (q : ℝ) * ‖∑ m ∈ (Finset.Ioc A B).filter (fun m => Nat.Coprime m q),
            e ((b : ℝ) * ((m : ZMod q)⁻¹.val : ℝ) / (q : ℝ))‖ ≤
        (q : ℝ) * (((B - A : ℕ) : ℝ) / (q : ℝ) * ((Nat.divisors q).card : ℝ) * (Nat.gcd b.natAbs q : ℝ) +
          ((Nat.divisors q).card : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ)) := by
      have hnorm_lhs :
          (q : ℝ) * ‖∑ m ∈ (Finset.Ioc A B).filter (fun m => Nat.Coprime m q),
              e ((b : ℝ) * ((m : ZMod q)⁻¹.val : ℝ) / (q : ℝ))‖ =
          ‖∑ h ∈ Finset.range q, S h * G h‖ := by
        rw [← hfour, norm_mul, Complex.norm_natCast]
      rw [hnorm_lhs, hsplit]
      calc
        ‖S 0 * G 0 + ∑ h ∈ Finset.Ico 1 q, S h * G h‖
          ≤ ‖S 0 * G 0‖ + ‖∑ h ∈ Finset.Ico 1 q, S h * G h‖ := norm_add_le _ _
        _ ≤ (((Nat.divisors q).card : ℝ) * (Nat.gcd b.natAbs q : ℝ)) * ((B - A : ℕ) : ℝ) +
              (q : ℝ) * (((Nat.divisors q).card : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ)) := by
              rw [norm_mul, hG0]
              exact add_le_add (mul_le_mul_of_nonneg_right hS0 (Nat.cast_nonneg _)) hnonzero
        _ = (q : ℝ) * (((B - A : ℕ) : ℝ) / (q : ℝ) * ((Nat.divisors q).card : ℝ) * (Nat.gcd b.natAbs q : ℝ) +
              ((Nat.divisors q).card : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) * Real.sqrt (q : ℝ)) := by
              field_simp [hqR_pos.ne']
    exact le_of_mul_le_mul_left htotal hqR_pos

private lemma prod_rpow_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (δ : ℝ) :
    (∏ i ∈ s, f i) ^ δ = ∏ i ∈ s, (f i) ^ δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma divisors_card_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ D * (n : ℝ) ^ δ := by
  have h2δ : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  set c : ℝ := (2 : ℝ) ^ δ - 1
  have hc_pos : 0 < c := by linarith
  set B : ℝ := max 1 (1 / c)
  have hB1 : 1 ≤ B := le_max_left _ _
  set P0 : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ)) + 1
  refine ⟨B ^ P0, one_le_pow₀ hB1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard : ((Nat.divisors n).card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    have hnat : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
      Nat.card_divisors hn0
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
  have hfac : (n : ℝ) ^ δ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      have hnat : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
      exact_mod_cast hnat.symm
    rw [hprod, prod_rpow_eq _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
      Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hratio : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) / (((p : ℝ) ^ δ) ^ (n.factorization p)) ≤
        if p < P0 then B else 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    set k : ℕ := n.factorization p
    have hden_pos : 0 < ((p : ℝ) ^ δ) ^ k := by positivity
    split_ifs with hlt
    · have hpow : 1 + (k : ℝ) * c ≤ ((p : ℝ) ^ δ) ^ k := by
        have h1 : 1 + c ≤ (p : ℝ) ^ δ := by
          have hpδ_ge : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hp2 hδ.le
          dsimp [c]; linarith
        have h2 : 1 + (k : ℝ) * c ≤ (1 + c) ^ k := one_add_mul_le_pow (by linarith) k
        exact h2.trans (pow_le_pow_left₀ (by linarith) h1 k)
      have hnum : (k : ℝ) + 1 ≤ B * (1 + (k : ℝ) * c) := by
        have hBc : 1 ≤ B * c := by
          have : 1 / c ≤ B := le_max_right _ _
          have := mul_le_mul_of_nonneg_right this hc_pos.le
          rwa [div_mul_cancel₀ _ hc_pos.ne'] at this
        nlinarith [hB1, (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      rw [div_le_iff₀ hden_pos]
      exact hnum.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
    · have hp_ge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have hceil : Nat.ceil ((2 : ℝ) ^ (1 / δ)) ≤ p := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have hpδ2 : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have h1 := Real.rpow_le_rpow (by positivity) hp_ge hδ.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
      have hpow : (k : ℝ) + 1 ≤ ((p : ℝ) ^ δ) ^ k := by
        have h1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
          have hnat : k + 1 ≤ 2 ^ k := by
            induction k with
            | zero => norm_num
            | succ j ih =>
              have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
              omega
          exact_mod_cast hnat
        exact h1.trans (pow_le_pow_left₀ (by positivity) hpδ2 k)
      exact (div_le_one hden_pos).mpr hpow
  have hprod_le :
      ((Nat.divisors n).card : ℝ) / ((n : ℝ) ^ δ) ≤
        ∏ p ∈ n.primeFactors, (if p < P0 then B else 1) := by
    rw [hcard, hfac, ← Finset.prod_div_distrib]
    have hprod_mono : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
        (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
      intro s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
          (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
          ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
    exact hprod_mono n.primeFactors
      (fun p => ((n.factorization p : ℝ) + 1) / (((p : ℝ) ^ δ) ^ (n.factorization p)))
      (fun p => if p < P0 then B else 1)
      (fun p _ => by positivity) hratio
  have hprod_B : ∏ p ∈ n.primeFactors, (if p < P0 then B else 1) ≤ B ^ P0 := by
    have hfilter :
        ∏ p ∈ n.primeFactors, (if p < P0 then B else 1) =
        ∏ _p ∈ n.primeFactors.filter (fun p => p < P0), B := by
      rw [← Finset.prod_filter]
    rw [hfilter, Finset.prod_const]
    have hcard_le : (n.primeFactors.filter (fun p => p < P0)).card ≤ P0 := by
      calc
        (n.primeFactors.filter (fun p => p < P0)).card
            ≤ (Finset.range P0).card := by
              refine Finset.card_le_card fun p hp => ?_
              rw [Finset.mem_filter] at hp
              exact Finset.mem_range.mpr hp.2
        _ = P0 := Finset.card_range P0
    exact pow_le_pow_right₀ hB1 hcard_le
  have hden_pos : 0 < (n : ℝ) ^ δ := by positivity
  exact (div_le_iff₀ hden_pos).mp (hprod_le.trans hprod_B)

lemma row_sum_gcd_lcm_bound (a X : ℕ) (ha : 1 ≤ a) (hX : 1 ≤ X)
    (u : ℕ) (hu : u ∈ Finset.Ioc X (2 * X)) :
    ∑ v ∈ (Finset.Ioc X (2 * X)).filter (fun v => v ≠ u),
      (Nat.gcd (a * Int.natAbs (((v / Nat.gcd u v : ℕ) : ℤ) - ((u / Nat.gcd u v : ℕ) : ℤ)))
        (Nat.lcm u v) : ℝ) / (Nat.lcm u v : ℝ) ≤
    2 * ((Nat.divisors u).card : ℝ) ^ 2 * ((Nat.divisors a).card : ℝ) := by
  have hu_pos : 0 < u := by rw [Finset.mem_Ioc] at hu; omega
  have ha_pos : 0 < a := by omega
  let S := (Finset.Ioc X (2 * X)).filter (fun v => v ≠ u)
  let T := (u.divisors ×ˢ u.divisors) ×ˢ a.divisors
  let f : ℕ → (ℕ × ℕ) × ℕ := fun v =>
    let d := Nat.gcd u v
    let u' := u / d
    let v' := v / d
    ((d, Nat.gcd (Int.natAbs ((v' : ℤ) - (u' : ℤ))) d), Nat.gcd a v')
  have hmaps : ∀ v ∈ S, f v ∈ T := by
    intro v hv
    dsimp only [f, T]
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left u v, hu_pos.ne'⟩
    · exact Nat.mem_divisors.mpr
        ⟨dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left u v), hu_pos.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left a _, ha_pos.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ t ∈ T,
      ∑ v ∈ S.filter (fun v => f v = t),
        (Nat.gcd (a * Int.natAbs (((v / Nat.gcd u v : ℕ) : ℤ) - ((u / Nat.gcd u v : ℕ) : ℤ)))
          (Nat.lcm u v) : ℝ) / (Nat.lcm u v : ℝ) ≤ 2 := by
    rintro ⟨⟨d, k⟩, r2⟩ ht
    dsimp only [T] at ht
    rcases Finset.mem_product.mp ht with ⟨hdk, hr2⟩
    rcases Finset.mem_product.mp hdk with ⟨hd, hk⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hu_pos
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk).1 hu_pos
    have hr2_pos : 0 < r2 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hr2).1 ha_pos
    let F := S.filter (fun v => f v = ((d, k), r2))
    let step : ℕ := d * r2 * k
    have hstep_pos : 0 < step := by positivity
    have hterm : ∀ v ∈ F,
        (Nat.gcd (a * Int.natAbs (((v / Nat.gcd u v : ℕ) : ℤ) - ((u / Nat.gcd u v : ℕ) : ℤ)))
          (Nat.lcm u v) : ℝ) / (Nat.lcm u v : ℝ) ≤
        min 1 ((step : ℝ) / (X : ℝ)) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, hfv⟩
      rcases Finset.mem_filter.mp hvS with ⟨hvIoc, _⟩
      have hv_pos : 0 < v := by rw [Finset.mem_Ioc] at hvIoc; omega
      have hf1 : Nat.gcd u v = d := congrArg (fun x => x.1.1) hfv
      have hf2 : Nat.gcd (Int.natAbs (((v / d : ℕ) : ℤ) - ((u / d : ℕ) : ℤ))) d = k := by
        simpa [f, hf1] using congrArg (fun x => x.1.2) hfv
      have hf3 : Nat.gcd a (v / d) = r2 := by
        simpa [f, hf1] using congrArg (fun x => x.2) hfv
      have hlcm_pos : 0 < Nat.lcm u v := Nat.lcm_pos hu_pos hv_pos
      have hle1 :
          (Nat.gcd (a * Int.natAbs (((v / Nat.gcd u v : ℕ) : ℤ) - ((u / Nat.gcd u v : ℕ) : ℤ)))
            (Nat.lcm u v) : ℝ) / (Nat.lcm u v : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hlcm_pos)]
        exact_mod_cast Nat.le_of_dvd hlcm_pos (Nat.gcd_dvd_right _ _)
      have hcop_uv : Nat.Coprime (u / d) (v / d) := by
        rw [← hf1]
        exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left v hu_pos)
      have hlcm_eq : Nat.lcm u v = u * (v / d) := by
        have h1 := Nat.gcd_mul_lcm u v
        rw [hf1] at h1
        have hdv : d ∣ v := hf1 ▸ Nat.gcd_dvd_right u v
        have h2 : d * (u * (v / d)) = u * v := by
          calc
            d * (u * (v / d)) = u * (d * (v / d)) := by ring
            _ = u * v := by rw [Nat.mul_div_cancel' hdv]
        exact Nat.eq_of_mul_eq_mul_left hd_pos (h1.trans h2.symm)
      have hlcm_eq' : Nat.lcm u v = d * (u / d) * (v / d) := by
        have hdu : d ∣ u := hf1 ▸ Nat.gcd_dvd_left u v
        rw [hlcm_eq, Nat.mul_div_cancel' hdu]
      set delta : ℕ := Int.natAbs (((v / d : ℕ) : ℤ) - ((u / d : ℕ) : ℤ))
      have hcop_delta_u' : Nat.Coprime delta (u / d) := by
        refine Nat.Coprime.symm ?_
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
        have hpu : p ∣ u / d := dvd_trans hpd (Nat.gcd_dvd_left _ _)
        have hpdel : p ∣ delta := dvd_trans hpd (Nat.gcd_dvd_right _ _)
        have hpdelZ : (p : ℤ) ∣ (((v / d : ℕ) : ℤ) - ((u / d : ℕ) : ℤ)) :=
          Int.natCast_dvd.mpr hpdel
        have hpuZ : (p : ℤ) ∣ ((u / d : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpu
        have hpvZ : (p : ℤ) ∣ ((v / d : ℕ) : ℤ) := by
          have := dvd_add hpdelZ hpuZ
          simpa using this
        have hpv : p ∣ v / d := Int.natCast_dvd_natCast.mp hpvZ
        exact hp.not_dvd_one (hcop_uv ▸ Nat.dvd_gcd hpu hpv)
      have hcop_delta_v' : Nat.Coprime delta (v / d) := by
        refine Nat.Coprime.symm ?_
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
        have hpv : p ∣ v / d := dvd_trans hpd (Nat.gcd_dvd_left _ _)
        have hpdel : p ∣ delta := dvd_trans hpd (Nat.gcd_dvd_right _ _)
        have hpdelZ : (p : ℤ) ∣ (((v / d : ℕ) : ℤ) - ((u / d : ℕ) : ℤ)) :=
          Int.natCast_dvd.mpr hpdel
        have hpvZ : (p : ℤ) ∣ ((v / d : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpv
        have hpuZ : (p : ℤ) ∣ ((u / d : ℕ) : ℤ) := by
          have := dvd_sub hpvZ hpdelZ
          simpa using this
        have hpu : p ∣ u / d := Int.natCast_dvd_natCast.mp hpuZ
        exact hp.not_dvd_one (hcop_uv ▸ Nat.dvd_gcd hpu hpv)
      have hgcd_delta_lcm : Nat.gcd delta (Nat.lcm u v) = k := by
        rw [hlcm_eq', mul_assoc]
        have hcop_prod : Nat.Coprime delta ((u / d) * (v / d)) :=
          hcop_delta_u'.mul_right hcop_delta_v'
        rw [Nat.gcd_comm, hcop_prod.symm.gcd_mul_right_cancel, Nat.gcd_comm]
        exact hf2
      have hgcd_a_lcm : Nat.gcd a (Nat.lcm u v) ≤ u * r2 := by
        rw [hlcm_eq, Nat.gcd_comm]
        have h1 := gcd_mul_le_mul_gcd u (v / d) a
        rw [Nat.gcd_comm (v / d) a, hf3, Nat.gcd_comm u a] at h1
        have hau : Nat.gcd a u ≤ u := Nat.le_of_dvd hu_pos (Nat.gcd_dvd_right a u)
        exact h1.trans (Nat.mul_le_mul_right r2 hau)
      have hgcd_prod :
          Nat.gcd (a * delta) (Nat.lcm u v) ≤ u * r2 * k := by
        have h1 := gcd_mul_le_mul_gcd a delta (Nat.lcm u v)
        rw [hgcd_delta_lcm] at h1
        exact h1.trans (Nat.mul_le_mul_right k hgcd_a_lcm)
      have hle2 :
          (Nat.gcd (a * Int.natAbs (((v / Nat.gcd u v : ℕ) : ℤ) - ((u / Nat.gcd u v : ℕ) : ℤ)))
            (Nat.lcm u v) : ℝ) / (Nat.lcm u v : ℝ) ≤ (step : ℝ) / (X : ℝ) := by
        rw [hf1]
        have hnumR : (Nat.gcd (a * delta) (Nat.lcm u v) : ℝ) ≤ (u : ℝ) * (r2 : ℝ) * (k : ℝ) := by
          exact_mod_cast hgcd_prod
        have hv'pos : 0 < v / d := by
          have hdv : d ∣ v := hf1 ▸ Nat.gcd_dvd_right u v
          exact Nat.div_pos (Nat.le_of_dvd hv_pos hdv) hd_pos
        have hdv_ge : (X : ℝ) ≤ (d : ℝ) * ((v / d : ℕ) : ℝ) := by
          have hdv : d ∣ v := hf1 ▸ Nat.gcd_dvd_right u v
          have hvX : X ≤ v := by rw [Finset.mem_Ioc] at hvIoc; omega
          have : d * (v / d) = v := Nat.mul_div_cancel' hdv
          exact_mod_cast (this.symm ▸ hvX)
        have hlcmR : (Nat.lcm u v : ℝ) = (u : ℝ) * ((v / d : ℕ) : ℝ) := by
          exact_mod_cast hlcm_eq
        have hstepR : (step : ℝ) = (d : ℝ) * (r2 : ℝ) * (k : ℝ) := by
          dsimp [step]; push_cast; rfl
        rw [hlcmR, hstepR]
        have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
        have hv'R : (0 : ℝ) < ((v / d : ℕ) : ℝ) := by exact_mod_cast hv'pos
        have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
        calc
          (Nat.gcd (a * delta) (Nat.lcm u v) : ℝ) / ((u : ℝ) * ((v / d : ℕ) : ℝ))
            ≤ ((u : ℝ) * (r2 : ℝ) * (k : ℝ)) / ((u : ℝ) * ((v / d : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right hnumR (by positivity)
          _ = ((r2 : ℝ) * (k : ℝ)) / ((v / d : ℕ) : ℝ) := by
              field_simp [huR.ne', hv'R.ne']
          _ ≤ ((d : ℝ) * (r2 : ℝ) * (k : ℝ)) / (X : ℝ) := by
              rw [div_le_div_iff₀ hv'R hXR]
              nlinarith [hdv_ge, show (0 : ℝ) ≤ (r2 : ℝ) * (k : ℝ) by positivity]
      exact le_min hle1 hle2
    have hcard : (F.card : ℝ) ≤ (X : ℝ) / (step : ℝ) + 1 := by
      have hcard_nat : F.card ≤ X / step + 1 := by
        have hinj : Set.InjOn (fun v => (v - (X + 1)) / step) (F : Set ℕ) := by
          intro v₁ hv₁ v₂ hv₂ hdiv
          have hv₁' : v₁ ∈ F := hv₁
          have hv₂' : v₂ ∈ F := hv₂
          rcases Finset.mem_filter.mp hv₁' with ⟨hv₁S, hfv₁⟩
          rcases Finset.mem_filter.mp hv₂' with ⟨hv₂S, hfv₂⟩
          rcases Finset.mem_filter.mp hv₁S with ⟨hv₁I, _⟩
          rcases Finset.mem_filter.mp hv₂S with ⟨hv₂I, _⟩
          rw [Finset.mem_Ioc] at hv₁I hv₂I
          have hd1 : Nat.gcd u v₁ = d := congrArg (fun x => x.1.1) hfv₁
          have hd2 : Nat.gcd u v₂ = d := congrArg (fun x => x.1.1) hfv₂
          have hk1 : Nat.gcd (Int.natAbs (((v₁ / d : ℕ) : ℤ) - ((u / d : ℕ) : ℤ))) d = k := by
            simpa [f, hd1] using congrArg (fun x => x.1.2) hfv₁
          have hk2 : Nat.gcd (Int.natAbs (((v₂ / d : ℕ) : ℤ) - ((u / d : ℕ) : ℤ))) d = k := by
            simpa [f, hd2] using congrArg (fun x => x.1.2) hfv₂
          have hr1 : Nat.gcd a (v₁ / d) = r2 := by
            simpa [f, hd1] using congrArg (fun x => x.2) hfv₁
          have hr2' : Nat.gcd a (v₂ / d) = r2 := by
            simpa [f, hd2] using congrArg (fun x => x.2) hfv₂
          have hcop_r2_k : Nat.Coprime r2 k := by
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne1
            obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
            have hpr : p ∣ r2 := dvd_trans hpd (Nat.gcd_dvd_left _ _)
            have hpk : p ∣ k := dvd_trans hpd (Nat.gcd_dvd_right _ _)
            have hpv1 : p ∣ v₁ / d := dvd_trans hpr (hr1 ▸ Nat.gcd_dvd_right a (v₁ / d))
            have hpdel : p ∣ Int.natAbs (((v₁ / d : ℕ) : ℤ) - ((u / d : ℕ) : ℤ)) :=
              dvd_trans hpk (hk1 ▸ Nat.gcd_dvd_left _ d)
            have hpdelZ : (p : ℤ) ∣ (((v₁ / d : ℕ) : ℤ) - ((u / d : ℕ) : ℤ)) :=
              Int.natCast_dvd.mpr hpdel
            have hpv1Z : (p : ℤ) ∣ ((v₁ / d : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpv1
            have hpuZ : (p : ℤ) ∣ ((u / d : ℕ) : ℤ) := by
              have := dvd_sub hpv1Z hpdelZ
              simpa using this
            have hpu : p ∣ u / d := Int.natCast_dvd_natCast.mp hpuZ
            have hcop_uv1 : Nat.Coprime (u / d) (v₁ / d) := by
              rw [← hd1]
              exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left v₁ hu_pos)
            exact hp.not_dvd_one (hcop_uv1 ▸ Nat.dvd_gcd hpu hpv1)
          have hr2_diff : (r2 : ℤ) ∣ (((v₁ / d : ℕ) : ℤ) - ((v₂ / d : ℕ) : ℤ)) := by
            have h1 : (r2 : ℤ) ∣ ((v₁ / d : ℕ) : ℤ) :=
              Int.natCast_dvd_natCast.mpr (hr1 ▸ Nat.gcd_dvd_right a _)
            have h2 : (r2 : ℤ) ∣ ((v₂ / d : ℕ) : ℤ) :=
              Int.natCast_dvd_natCast.mpr (hr2' ▸ Nat.gcd_dvd_right a _)
            exact dvd_sub h1 h2
          have hk_diff : (k : ℤ) ∣ (((v₁ / d : ℕ) : ℤ) - ((v₂ / d : ℕ) : ℤ)) := by
            have h1 : (k : ℤ) ∣ (((v₁ / d : ℕ) : ℤ) - ((u / d : ℕ) : ℤ)) :=
              Int.natCast_dvd.mpr (hk1 ▸ Nat.gcd_dvd_left _ d)
            have h2 : (k : ℤ) ∣ (((v₂ / d : ℕ) : ℤ) - ((u / d : ℕ) : ℤ)) :=
              Int.natCast_dvd.mpr (hk2 ▸ Nat.gcd_dvd_left _ d)
            have hsub := dvd_sub h1 h2
            simpa using hsub
          have hr2k_diff : ((r2 * k : ℕ) : ℤ) ∣ (((v₁ / d : ℕ) : ℤ) - ((v₂ / d : ℕ) : ℤ)) := by
            have h1 : r2 ∣ Int.natAbs (((v₁ / d : ℕ) : ℤ) - ((v₂ / d : ℕ) : ℤ)) :=
              Int.natCast_dvd.mp hr2_diff
            have h2 : k ∣ Int.natAbs (((v₁ / d : ℕ) : ℤ) - ((v₂ / d : ℕ) : ℤ)) :=
              Int.natCast_dvd.mp hk_diff
            exact Int.natCast_dvd.mpr (hcop_r2_k.mul_dvd_of_dvd_of_dvd h1 h2)
          have hstep_dvd : (step : ℤ) ∣ ((v₁ : ℤ) - (v₂ : ℤ)) := by
            have hdv1 : d ∣ v₁ := hd1 ▸ Nat.gcd_dvd_right u v₁
            have hdv2 : d ∣ v₂ := hd2 ▸ Nat.gcd_dvd_right u v₂
            have hv1_eq : (v₁ : ℤ) = (d : ℤ) * ((v₁ / d : ℕ) : ℤ) := by
              exact_mod_cast (Nat.mul_div_cancel' hdv1).symm
            have hv2_eq : (v₂ : ℤ) = (d : ℤ) * ((v₂ / d : ℕ) : ℤ) := by
              exact_mod_cast (Nat.mul_div_cancel' hdv2).symm
            rw [hv1_eq, hv2_eq, ← mul_sub]
            have hst : (step : ℤ) = (d : ℤ) * ((r2 * k : ℕ) : ℤ) := by
              dsimp [step]; push_cast; ring
            rw [hst]
            exact mul_dvd_mul_left (d : ℤ) hr2k_diff
          have hlt_step : Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ)) < step := by
            have hq1 := Nat.div_add_mod (v₁ - (X + 1)) step
            have hq2 := Nat.div_add_mod (v₂ - (X + 1)) step
            have hm1 := Nat.mod_lt (v₁ - (X + 1)) hstep_pos
            have hm2 := Nat.mod_lt (v₂ - (X + 1)) hstep_pos
            have hdiv' : (v₁ - (X + 1)) / step = (v₂ - (X + 1)) / step := hdiv
            rw [hdiv'] at hq1
            have hge1 : X + 1 ≤ v₁ := hv₁I.1
            have hge2 : X + 1 ≤ v₂ := hv₂I.1
            omega
          have hdvd_nat : step ∣ Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ)) :=
            Int.natCast_dvd.mp hstep_dvd
          have hzero : Int.natAbs ((v₁ : ℤ) - (v₂ : ℤ)) = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt_step
          omega
        calc
          F.card = (F.image (fun v => (v - (X + 1)) / step)).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (X / step + 1)).card := by
            refine Finset.card_le_card fun y hy => ?_
            rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
            rcases Finset.mem_filter.mp hv with ⟨hvS, _⟩
            rcases Finset.mem_filter.mp hvS with ⟨hvI, _⟩
            rw [Finset.mem_Ioc] at hvI
            rw [Finset.mem_range]
            have hle : (v - (X + 1)) / step ≤ X / step :=
              Nat.div_le_div_right (by omega)
            omega
          _ = X / step + 1 := Finset.card_range _
      have hdivR : ((X / step : ℕ) : ℝ) ≤ (X : ℝ) / (step : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hstep_pos)]
        exact_mod_cast Nat.div_mul_le_self X step
      have h1 : (F.card : ℝ) ≤ ((X / step : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
      linarith
    calc
      ∑ v ∈ F,
          (Nat.gcd (a * Int.natAbs (((v / Nat.gcd u v : ℕ) : ℤ) - ((u / Nat.gcd u v : ℕ) : ℤ)))
            (Nat.lcm u v) : ℝ) / (Nat.lcm u v : ℝ)
        ≤ ∑ _v ∈ F, min 1 ((step : ℝ) / (X : ℝ)) := Finset.sum_le_sum hterm
      _ = (F.card : ℝ) * min 1 ((step : ℝ) / (X : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((X : ℝ) / (step : ℝ) + 1) * min 1 ((step : ℝ) / (X : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (le_min zero_le_one (by positivity))
      _ = ((X : ℝ) / (step : ℝ)) * min 1 ((step : ℝ) / (X : ℝ)) +
            1 * min 1 ((step : ℝ) / (X : ℝ)) := by ring
      _ ≤ ((X : ℝ) / (step : ℝ)) * ((step : ℝ) / (X : ℝ)) + 1 * 1 := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            · exact mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_one
      _ = 2 := by
            have hstepR : (step : ℝ) ≠ 0 := by exact_mod_cast hstep_pos.ne'
            have hXR : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
            field_simp [hstepR, hXR]
            norm_num
  calc
    ∑ t ∈ T, ∑ v ∈ S.filter (fun v => f v = t),
        (Nat.gcd (a * Int.natAbs (((v / Nat.gcd u v : ℕ) : ℤ) - ((u / Nat.gcd u v : ℕ) : ℤ)))
          (Nat.lcm u v) : ℝ) / (Nat.lcm u v : ℝ)
      ≤ ∑ _t ∈ T, (2 : ℝ) := Finset.sum_le_sum hfiber
    _ = 2 * ((Nat.divisors u).card : ℝ) ^ 2 * ((Nat.divisors a).card : ℝ) := by
        simp only [T, Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
        ring

lemma phase_merge_direct (a m n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (h1 : Nat.Coprime m n₁) (h2 : Nat.Coprime m n₂) :
    e (((a * (m : ZMod n₁)⁻¹.val : ℕ) : ℝ) / (n₁ : ℝ) -
        ((a * (m : ZMod n₂)⁻¹.val : ℕ) : ℝ) / (n₂ : ℝ)) =
    e ((((a : ℤ) * (((n₂ / Nat.gcd n₁ n₂ : ℕ) : ℤ) - ((n₁ / Nat.gcd n₁ n₂ : ℕ) : ℤ)) : ℤ) : ℝ) *
        ((m : ZMod (Nat.lcm n₁ n₂))⁻¹.val : ℝ) / (Nat.lcm n₁ n₂ : ℝ)) := by
  let d := Nat.gcd n₁ n₂
  let q := Nat.lcm n₁ n₂
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n₂ (by omega)
  have hq_pos : 0 < q := Nat.lcm_pos (by omega) (by omega)
  letI : NeZero n₁ := ⟨by omega⟩
  letI : NeZero n₂ := ⟨by omega⟩
  letI : NeZero q := ⟨hq_pos.ne'⟩
  have hmq : Nat.Coprime m q := coprime_lcm_right h1 h2
  have hinv_cong : ∀ n : ℕ, [NeZero n] → n ∣ q → Nat.Coprime m n →
      ((n : ℤ) ∣ (((m : ZMod n)⁻¹.val : ℤ) - ((m : ZMod q)⁻¹.val : ℤ))) := by
    intro n _ hnq hmn
    have hmul_q : m * (m : ZMod q)⁻¹.val ≡ 1 [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using ZMod.mul_inv_of_unit (m : ZMod q) ((ZMod.isUnit_iff_coprime m q).mpr hmq)
    have hmul_n : m * (m : ZMod n)⁻¹.val ≡ 1 [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using ZMod.mul_inv_of_unit (m : ZMod n) ((ZMod.isUnit_iff_coprime m n).mpr hmn)
    have hmul_q_n : m * (m : ZMod q)⁻¹.val ≡ 1 [MOD n] := hmul_q.of_dvd hnq
    have heq_m : m * (m : ZMod n)⁻¹.val ≡ m * (m : ZMod q)⁻¹.val [MOD n] :=
      hmul_n.trans hmul_q_n.symm
    have heq : (m : ZMod n)⁻¹.val ≡ (m : ZMod q)⁻¹.val [MOD n] :=
      Nat.ModEq.cancel_left_of_coprime hmn.symm heq_m
    exact (Nat.modEq_iff_dvd.mp heq.symm)
  obtain ⟨k₁, hk₁⟩ := hinv_cong n₁ (Nat.dvd_lcm_left n₁ n₂) h1
  obtain ⟨k₂, hk₂⟩ := hinv_cong n₂ (Nat.dvd_lcm_right n₁ n₂) h2
  have hq1 : (q : ℝ) = (n₁ : ℝ) * ((n₂ / d : ℕ) : ℝ) := by
    have hmul := Nat.gcd_mul_lcm n₁ n₂
    have hdn₂ : d ∣ n₂ := Nat.gcd_dvd_right n₁ n₂
    have hnat : d * (n₁ * (n₂ / d)) = d * q := by
      calc
        d * (n₁ * (n₂ / d)) = n₁ * (d * (n₂ / d)) := by ring
        _ = n₁ * n₂ := by rw [Nat.mul_div_cancel' hdn₂]
        _ = d * q := hmul.symm
    exact_mod_cast (Nat.eq_of_mul_eq_mul_left hd_pos hnat).symm
  have hq2 : (q : ℝ) = (n₂ : ℝ) * ((n₁ / d : ℕ) : ℝ) := by
    have hmul := Nat.gcd_mul_lcm n₁ n₂
    have hdn₁ : d ∣ n₁ := Nat.gcd_dvd_left n₁ n₂
    have hnat : d * (n₂ * (n₁ / d)) = d * q := by
      calc
        d * (n₂ * (n₁ / d)) = (d * (n₁ / d)) * n₂ := by ring
        _ = n₁ * n₂ := by rw [Nat.mul_div_cancel' hdn₁]
        _ = d * q := hmul.symm
    exact_mod_cast (Nat.eq_of_mul_eq_mul_left hd_pos hnat).symm
  refine e_eq_of_int_sub (k := (a : ℤ) * (k₁ - k₂)) ?_
  have hk₁R : ((m : ZMod n₁)⁻¹.val : ℝ) - ((m : ZMod q)⁻¹.val : ℝ) = (n₁ : ℝ) * (k₁ : ℝ) := by
    exact_mod_cast hk₁
  have hk₂R : ((m : ZMod n₂)⁻¹.val : ℝ) - ((m : ZMod q)⁻¹.val : ℝ) = (n₂ : ℝ) * (k₂ : ℝ) := by
    exact_mod_cast hk₂
  have hn₁R : (n₁ : ℝ) ≠ 0 := by positivity
  have hn₂R : (n₂ : ℝ) ≠ 0 := by positivity
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have h1frac :
      ((m : ZMod n₁)⁻¹.val : ℝ) / (n₁ : ℝ) = ((m : ZMod q)⁻¹.val : ℝ) / (n₁ : ℝ) + (k₁ : ℝ) := by
    field_simp [hn₁R]
    linarith [hk₁R]
  have h2frac :
      ((m : ZMod n₂)⁻¹.val : ℝ) / (n₂ : ℝ) = ((m : ZMod q)⁻¹.val : ℝ) / (n₂ : ℝ) + (k₂ : ℝ) := by
    field_simp [hn₂R]
    linarith [hk₂R]
  have hdiff_inv : (1 : ℝ) / (n₁ : ℝ) - (1 : ℝ) / (n₂ : ℝ) =
      (((n₂ / d : ℕ) : ℝ) - ((n₁ / d : ℕ) : ℝ)) / (q : ℝ) := by
    field_simp [hn₁R, hn₂R, hqR]
    nlinarith [hq1, hq2]
  push_cast
  calc
    (a : ℝ) * ((m : ZMod n₁)⁻¹.val : ℝ) / (n₁ : ℝ) -
      (a : ℝ) * ((m : ZMod n₂)⁻¹.val : ℝ) / (n₂ : ℝ) -
      (a : ℝ) * (((n₂ / d : ℕ) : ℝ) - ((n₁ / d : ℕ) : ℝ)) * ((m : ZMod q)⁻¹.val : ℝ) / (q : ℝ)
      = (a : ℝ) * (((m : ZMod n₁)⁻¹.val : ℝ) / (n₁ : ℝ) - ((m : ZMod n₂)⁻¹.val : ℝ) / (n₂ : ℝ)) -
          (a : ℝ) * ((((n₂ / d : ℕ) : ℝ) - ((n₁ / d : ℕ) : ℝ)) / (q : ℝ)) *
            ((m : ZMod q)⁻¹.val : ℝ) := by ring
    _ = (a : ℝ) * ((((m : ZMod q)⁻¹.val : ℝ) / (n₁ : ℝ) + (k₁ : ℝ)) -
          (((m : ZMod q)⁻¹.val : ℝ) / (n₂ : ℝ) + (k₂ : ℝ))) -
          (a : ℝ) * ((1 : ℝ) / (n₁ : ℝ) - (1 : ℝ) / (n₂ : ℝ)) * ((m : ZMod q)⁻¹.val : ℝ) := by
          rw [h1frac, h2frac, hdiff_inv]
    _ = (a : ℝ) * ((k₁ : ℝ) - (k₂ : ℝ)) := by ring

lemma bezout_reciprocity_int (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (h : Nat.Coprime m n) :
    ∃ z : ℤ, ((m : ZMod n)⁻¹.val : ℝ) / (n : ℝ) + ((n : ZMod m)⁻¹.val : ℝ) / (m : ℝ) =
      1 / ((m : ℝ) * (n : ℝ)) + (z : ℝ) := by
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero n := ⟨by omega⟩
  have h1 : m * (m : ZMod n)⁻¹.val ≡ 1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using ZMod.mul_inv_of_unit (m : ZMod n) ((ZMod.isUnit_iff_coprime m n).mpr h)
  have h2 : n * (n : ZMod m)⁻¹.val ≡ 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using ZMod.mul_inv_of_unit (n : ZMod m) ((ZMod.isUnit_iff_coprime n m).mpr h.symm)
  have hmod : 1 ≡ m * (m : ZMod n)⁻¹.val + n * (n : ZMod m)⁻¹.val [MOD m * n] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
    constructor
    · rw [add_comm, Nat.modEq_add_modulus_mul_iff]
      exact h2.symm
    · rw [Nat.modEq_add_modulus_mul_iff]
      exact h1.symm
  obtain ⟨z, hz⟩ := Nat.modEq_iff_dvd.mp hmod
  refine ⟨z, ?_⟩
  have hzR : (m : ℝ) * ((m : ZMod n)⁻¹.val : ℝ) + (n : ℝ) * ((n : ZMod m)⁻¹.val : ℝ) - 1 =
      (m : ℝ) * (n : ℝ) * (z : ℝ) := by
    push_cast at hz
    exact_mod_cast hz
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hnR : (n : ℝ) ≠ 0 := by positivity
  field_simp [hmR, hnR]
  linarith [hzR]

lemma phase_merge_reciprocity (a n m₁ m₂ : ℕ) (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h1 : Nat.Coprime m₁ n) (h2 : Nat.Coprime m₂ n) :
    e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
        ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ)) =
    e ((((a : ℤ) * (((m₁ / Nat.gcd m₁ m₂ : ℕ) : ℤ) - ((m₂ / Nat.gcd m₁ m₂ : ℕ) : ℤ)) : ℤ) : ℝ) *
        ((n : ZMod (Nat.lcm m₁ m₂))⁻¹.val : ℝ) / (Nat.lcm m₁ m₂ : ℝ)) *
      e ((a : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ)) / ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ))) := by
  obtain ⟨z₁, hz₁⟩ := bezout_reciprocity_int m₁ n hm₁ hn h1
  obtain ⟨z₂, hz₂⟩ := bezout_reciprocity_int m₂ n hm₂ hn h2
  have hstep1 :
      e (((a * (m₁ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ) -
          ((a * (m₂ : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ)) =
      e (-(((a * (n : ZMod m₁)⁻¹.val : ℕ) : ℝ) / (m₁ : ℝ) -
          ((a * (n : ZMod m₂)⁻¹.val : ℕ) : ℝ) / (m₂ : ℝ))) *
        e ((a : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ)) / ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ))) := by
    rw [← e_add]
    refine e_eq_of_int_sub (k := (a : ℤ) * (z₁ - z₂)) ?_
    have hm₁R : (m₁ : ℝ) ≠ 0 := by positivity
    have hm₂R : (m₂ : ℝ) ≠ 0 := by positivity
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have hdiff_arch :
        1 / ((m₁ : ℝ) * (n : ℝ)) - 1 / ((m₂ : ℝ) * (n : ℝ)) =
          ((m₂ : ℝ) - (m₁ : ℝ)) / ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ)) := by
      field_simp [hm₁R, hm₂R, hnR]
    have hsub_rec :
        (((m₁ : ZMod n)⁻¹.val : ℝ) / (n : ℝ) - ((m₂ : ZMod n)⁻¹.val : ℝ) / (n : ℝ)) -
        (-(((n : ZMod m₁)⁻¹.val : ℝ) / (m₁ : ℝ) - ((n : ZMod m₂)⁻¹.val : ℝ) / (m₂ : ℝ)) +
          ((m₂ : ℝ) - (m₁ : ℝ)) / ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ))) =
        (z₁ : ℝ) - (z₂ : ℝ) := by
      linarith [hz₁, hz₂, hdiff_arch]
    push_cast
    calc
      (a : ℝ) * ((m₁ : ZMod n)⁻¹.val : ℝ) / (n : ℝ) -
        (a : ℝ) * ((m₂ : ZMod n)⁻¹.val : ℝ) / (n : ℝ) -
        (-((a : ℝ) * ((n : ZMod m₁)⁻¹.val : ℝ) / (m₁ : ℝ) -
          (a : ℝ) * ((n : ZMod m₂)⁻¹.val : ℝ) / (m₂ : ℝ)) +
          (a : ℝ) * ((m₂ : ℝ) - (m₁ : ℝ)) / ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ)))
        = (a : ℝ) * ((((m₁ : ZMod n)⁻¹.val : ℝ) / (n : ℝ) - ((m₂ : ZMod n)⁻¹.val : ℝ) / (n : ℝ)) -
            (-(((n : ZMod m₁)⁻¹.val : ℝ) / (m₁ : ℝ) - ((n : ZMod m₂)⁻¹.val : ℝ) / (m₂ : ℝ)) +
              ((m₂ : ℝ) - (m₁ : ℝ)) / ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ)))) := by ring
      _ = (a : ℝ) * ((z₁ : ℝ) - (z₂ : ℝ)) := by rw [hsub_rec]
  rw [hstep1]
  congr 1
  have hdir := phase_merge_direct a n m₂ m₁ hm₂ hm₁ h2.symm h1.symm
  have hneg :
      -(((a * (n : ZMod m₁)⁻¹.val : ℕ) : ℝ) / (m₁ : ℝ) -
          ((a * (n : ZMod m₂)⁻¹.val : ℕ) : ℝ) / (m₂ : ℝ)) =
      ((a * (n : ZMod m₂)⁻¹.val : ℕ) : ℝ) / (m₂ : ℝ) -
        ((a * (n : ZMod m₁)⁻¹.val : ℕ) : ℝ) / (m₁ : ℝ) := by ring
  rw [hneg, hdir]
  have hgcd_comm : Nat.gcd m₂ m₁ = Nat.gcd m₁ m₂ := Nat.gcd_comm m₂ m₁
  have hlcm_comm : Nat.lcm m₂ m₁ = Nat.lcm m₁ m₂ := Nat.lcm_comm m₂ m₁
  rw [hgcd_comm, hlcm_comm]

lemma abel_sum_Ioc (A B : ℕ) (hAB : A ≤ B) (f w : ℕ → ℂ)
    (V S : ℝ) (hV : 0 ≤ V) (hS : 0 ≤ S)
    (hw : ∀ n ∈ Finset.Ioc A B, ‖w n‖ = 1)
    (hd : ∀ n ∈ Finset.Ico (A + 1) B, ‖w n - w (n + 1)‖ ≤ V)
    (hf : ∀ C, A ≤ C → C ≤ B → ‖∑ n ∈ Finset.Ioc A C, f n‖ ≤ S) :
    ‖∑ n ∈ Finset.Ioc A B, f n * w n‖ ≤ (1 + ((B - A - 1 : ℕ) : ℝ) * V) * S := by
  by_cases hlt : A < B
  · let P : ℕ → ℂ := fun k => ∑ n ∈ Finset.Ioc A k, f n
    have hid : ∀ L : ℕ, 1 ≤ L →
        ∑ n ∈ Finset.Ioc A (A + L), f n * w n =
        P (A + L) * w (A + L) +
          ∑ n ∈ Finset.Ico (A + 1) (A + L), P n * (w n - w (n + 1)) := by
      intro L hL
      induction L, hL using Nat.le_induction with
      | base =>
        have hIoc : Finset.Ioc A (A + 1) = {A + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        have hIco : Finset.Ico (A + 1) (A + 1) = ∅ := Finset.Ico_self _
        simp [P, hIoc, hIco]
      | succ k hk ih =>
        have hIoc : Finset.Ioc A (A + (k + 1)) = insert (A + k + 1) (Finset.Ioc A (A + k)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIco : Finset.Ico (A + 1) (A + (k + 1)) =
            insert (A + k) (Finset.Ico (A + 1) (A + k)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot1 : A + k + 1 ∉ Finset.Ioc A (A + k) := by simp
        have hnot2 : A + k ∉ Finset.Ico (A + 1) (A + k) := by simp
        rw [hIoc, Finset.sum_insert hnot1, ih, hIco, Finset.sum_insert hnot2]
        have hPsucc : P (A + (k + 1)) = P (A + k) + f (A + k + 1) := by
          dsimp only [P]
          rw [hIoc, Finset.sum_insert hnot1, add_comm]
        rw [hPsucc]
        have heq1 : A + (k + 1) = A + k + 1 := by omega
        rw [heq1]
        ring
    have hBL : A + (B - A) = B := Nat.add_sub_of_le hAB
    have hidB := hid (B - A) (by omega)
    rw [hBL] at hidB
    rw [hidB]
    have hhead : ‖P B * w B‖ ≤ S := by
      rw [norm_mul, hw B (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩), mul_one]
      exact hf B hAB le_rfl
    have htail :
        ‖∑ n ∈ Finset.Ico (A + 1) B, P n * (w n - w (n + 1))‖ ≤
          ((B - A - 1 : ℕ) : ℝ) * V * S := by
      calc
        ‖∑ n ∈ Finset.Ico (A + 1) B, P n * (w n - w (n + 1))‖
          ≤ ∑ n ∈ Finset.Ico (A + 1) B, ‖P n * (w n - w (n + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ico (A + 1) B, S * V := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [norm_mul]
              rw [Finset.mem_Ico] at hn
              exact mul_le_mul (hf n (by omega) (by omega))
                (hd n (Finset.mem_Ico.mpr hn)) (norm_nonneg _) hS
        _ = ((B - (A + 1) : ℕ) : ℝ) * (S * V) := by
              simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = ((B - A - 1 : ℕ) : ℝ) * V * S := by
              rw [show B - (A + 1) = B - A - 1 by omega]
              ring
    calc
      ‖P B * w B + ∑ n ∈ Finset.Ico (A + 1) B, P n * (w n - w (n + 1))‖
        ≤ ‖P B * w B‖ + ‖∑ n ∈ Finset.Ico (A + 1) B, P n * (w n - w (n + 1))‖ := norm_add_le _ _
      _ ≤ S + ((B - A - 1 : ℕ) : ℝ) * V * S := add_le_add hhead htail
      _ = (1 + ((B - A - 1 : ℕ) : ℝ) * V) * S := by ring
  · have hemp : Finset.Ioc A B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity

lemma sum_Ioc_partition (N K : ℕ) (hK : 1 ≤ K) (g : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc N (2 * N), g n =
      ∑ j ∈ Finset.range K,
        ∑ n ∈ Finset.Ioc (N + j * N / K) (N + (j + 1) * N / K), g n := by
  have haux : ∀ r : ℕ,
      ∑ n ∈ Finset.Ioc N (N + r * N / K), g n =
        ∑ j ∈ Finset.range r,
          ∑ n ∈ Finset.Ioc (N + j * N / K) (N + (j + 1) * N / K), g n := by
    intro r
    induction r with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hmono : N + s * N / K ≤ N + (s + 1) * N / K :=
        Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right N (Nat.le_succ s))) N
      have hdisj : Disjoint (Finset.Ioc N (N + s * N / K))
          (Finset.Ioc (N + s * N / K) (N + (s + 1) * N / K)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Ioc] at hx1 hx2
        omega
      have hunion :
          Finset.Ioc N (N + (s + 1) * N / K) =
          Finset.Ioc N (N + s * N / K) ∪
            Finset.Ioc (N + s * N / K) (N + (s + 1) * N / K) := by
        have hbase : N ≤ N + s * N / K := Nat.le_add_right N _
        ext x
        simp only [Finset.mem_Ioc, Finset.mem_union]
        omega
      rw [hunion, Finset.sum_union hdisj]
  have htop := haux K
  have h2N : N + K * N / K = 2 * N := by
    rw [Nat.mul_div_cancel_left N (by omega)]
    omega
  rwa [h2N] at htop

end Dfi1997Thm1
