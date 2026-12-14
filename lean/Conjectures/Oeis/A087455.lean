import Mathlib
import Conjectures.Goldbach.OaiDec12B09FourExponentialsConjecture

/-!
# Benford law for OEIS A087455

The integer recurrence `a 0 = 1`, `a 1 = 1`, `a (n + 2) = 2 * a (n + 1) - 3 * a n`
admits the closed form `a n = (√3)^n * cos (n * θ)` where `θ = arccos (1 / √3)`.
Every term is odd, hence nonzero, so for `t ∈ [1, 10)` the significand inequality
`significand (a n) ≤ t` is equivalent to
`Int.fract (n * α + log₁₀ |cos (2π * (n * β))|) ≤ log₁₀ t`,
with `α = log 3 / (2 * log 10)` and `β = θ / (2 * π)`.

We prove `ℚ`-linear independence of `(1, α, β)` using
`Conjectures.Goldbach.OaiDec12B09FourExponentialsConjecture` together with an
elementary mod-3 recurrence showing `β ∉ ℚ` and unique prime factorization showing
`log 3 / log 10 ∉ ℚ`.  Complex Stone-Weierstrass on `AddCircle 1 × AddCircle 1`
then yields 2D Weyl equidistribution for continuous `ℤ²`-periodic functions.
Finally, continuous `ℤ²`-periodic upper and lower envelopes that excise thin strips
around the zeros of `cos (2π y)` squeeze the limiting density of `{n | significand (a n) ≤ t}`
to `Real.logb 10 t`.
-/

namespace A087455

noncomputable section

open Filter Topology

/-- The characteristic angle `θ = arccos (1 / √3)`. -/
private def θ : ℝ := Real.arccos (1 / Real.sqrt 3)

/-- The radial log-base-10 frequency `α = log 3 / (2 * log 10)`. -/
private def α : ℝ := Real.log 3 / (2 * Real.log 10)

/-- The angular frequency `β = θ / (2 * π)`. -/
private def β : ℝ := θ / (2 * Real.pi)

/-! ### Section 1: Basic trigonometric facts and closed form -/

private lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_ne_zero : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'

private lemma sqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma one_lt_sqrt3 : (1 : ℝ) < Real.sqrt 3 := by
  have h : (1 : ℝ) ^ 2 < (Real.sqrt 3) ^ 2 := by rw [sqrt3_sq]; norm_num
  nlinarith [sqrt3_pos]

private lemma cos_θ : Real.cos θ = 1 / Real.sqrt 3 := by
  unfold θ
  apply Real.cos_arccos
  · have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := div_pos zero_lt_one sqrt3_pos
    linarith
  · rw [div_le_one sqrt3_pos]
    exact one_lt_sqrt3.le

private lemma sin_θ : Real.sin θ = Real.sqrt 2 / Real.sqrt 3 := by
  unfold θ
  rw [Real.sin_arccos]
  have h1 : 1 - (1 / Real.sqrt 3) ^ 2 = 2 / 3 := by
    rw [div_pow, one_pow, sqrt3_sq]
    norm_num
  rw [h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]

private lemma log10_pos : (0 : ℝ) < Real.log 10 := Real.log_pos (by norm_num)

private lemma log3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma s_eq_real (s : ℕ → ℤ)
    (h0 : s 0 = 1) (h1 : s 1 = 1) (hrec : ∀ n, s (n + 2) = 2 * s (n + 1) - 3 * s n) :
    ∀ n : ℕ, (s n : ℝ) = (Real.sqrt 3) ^ n * Real.cos ((n : ℝ) * θ) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [h0]
  | one =>
    simp only [h1, Int.cast_one, pow_one, Nat.cast_one, one_mul, cos_θ]
    field_simp [sqrt3_ne_zero]
  | more k ih0 ih1 =>
    have hstep : (s (k + 2) : ℝ) = 2 * (s (k + 1) : ℝ) - 3 * (s k : ℝ) := by
      exact_mod_cast hrec k
    rw [hstep, ih0, ih1]
    have hcos_add : Real.cos (((k + 2 : ℕ) : ℝ) * θ) =
        Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
        Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      have : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      rw [this, Real.cos_add]
    have hcos_sub : Real.cos ((k : ℝ) * θ) =
        Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
        Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      have : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [this, Real.cos_sub]
    have hsum : Real.cos (((k + 2 : ℕ) : ℝ) * θ) + Real.cos ((k : ℝ) * θ) =
        2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
      linarith
    have hpow2 : (Real.sqrt 3) ^ (k + 2) = 3 * (Real.sqrt 3) ^ k := by
      rw [pow_add, sqrt3_sq]; ring
    have hpow1 : (Real.sqrt 3) ^ (k + 2) = Real.sqrt 3 * (Real.sqrt 3) ^ (k + 1) := by
      rw [pow_succ']
    have hmul : (Real.sqrt 3) ^ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) +
        3 * (Real.sqrt 3) ^ k * Real.cos ((k : ℝ) * θ) =
        2 * (Real.sqrt 3) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
      calc
        (Real.sqrt 3) ^ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) +
            3 * (Real.sqrt 3) ^ k * Real.cos ((k : ℝ) * θ)
          = (Real.sqrt 3) ^ (k + 2) *
              (Real.cos (((k + 2 : ℕ) : ℝ) * θ) + Real.cos ((k : ℝ) * θ)) := by
              rw [hpow2]; ring
        _ = (Real.sqrt 3) ^ (k + 2) *
              (2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * (1 / Real.sqrt 3)) := by
              rw [hsum, cos_θ]
        _ = 2 * (Real.sqrt 3) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
              rw [hpow1]
              field_simp [sqrt3_ne_zero]
    linarith

private lemma s_odd (s : ℕ → ℤ)
    (h0 : s 0 = 1) (h1 : s 1 = 1) (hrec : ∀ n, s (n + 2) = 2 * s (n + 1) - 3 * s n) :
    ∀ n : ℕ, Odd (s n) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rw [h0]; exact ⟨0, by norm_num⟩
  | one => rw [h1]; exact ⟨0, by norm_num⟩
  | more k ih0 _ =>
    rcases ih0 with ⟨m, hm⟩
    refine ⟨s (k + 1) - 3 * m - 2, ?_⟩
    rw [hrec k, hm]
    ring

private lemma s_ne_zero (s : ℕ → ℤ)
    (h0 : s 0 = 1) (h1 : s 1 = 1) (hrec : ∀ n, s (n + 2) = 2 * s (n + 1) - 3 * s n)
    (n : ℕ) : s n ≠ 0 := by
  rcases s_odd s h0 h1 hrec n with ⟨m, hm⟩
  omega

private lemma cos_mul_θ_ne_zero (s : ℕ → ℤ)
    (h0 : s 0 = 1) (h1 : s 1 = 1) (hrec : ∀ n, s (n + 2) = 2 * s (n + 1) - 3 * s n)
    (n : ℕ) : Real.cos ((n : ℝ) * θ) ≠ 0 := by
  intro hcos
  have h1' := s_eq_real s h0 h1 hrec n
  rw [hcos, mul_zero] at h1'
  have : s n = 0 := by exact_mod_cast h1'
  exact s_ne_zero s h0 h1 hrec n this

/-! ### Section 2: Significand characterization via `Int.fract` -/

private lemma significand_le_iff {x : ℤ} (hx : x ≠ 0) {t : ℝ} (ht1 : 1 ≤ t) :
    (x.natAbs : ℝ) / (10 : ℝ) ^ ((Nat.digits 10 x.natAbs).length - 1) ≤ t ↔
      Int.fract (Real.logb 10 (x.natAbs : ℝ)) ≤ Real.logb 10 t := by
  have hxnat : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hxpos : (0 : ℝ) < (x.natAbs : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxnat)
  have htpos : (0 : ℝ) < t := by linarith
  have h10 : (1 : ℝ) < 10 := by norm_num
  set k : ℕ := (Nat.digits 10 x.natAbs).length - 1
  have hlen_pos : 1 ≤ (Nat.digits 10 x.natAbs).length := by
    have hne : Nat.digits 10 x.natAbs ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hxnat
    exact List.length_pos_of_ne_nil hne
  have hk1 : k + 1 = (Nat.digits 10 x.natAbs).length := Nat.sub_add_cancel hlen_pos
  have hlo_nat : 10 ^ k ≤ x.natAbs := by
    have hbase := Nat.base_pow_length_digits_le 10 x.natAbs (by norm_num) hxnat
    rw [← hk1, pow_succ'] at hbase
    exact Nat.le_of_mul_le_mul_left hbase (by norm_num)
  have hhi_nat : x.natAbs < 10 ^ (k + 1) := by
    rw [hk1]
    exact Nat.lt_base_pow_length_digits (by norm_num)
  have hlo_real : (10 : ℝ) ^ k ≤ (x.natAbs : ℝ) := by exact_mod_cast hlo_nat
  have hhi_real : (x.natAbs : ℝ) < (10 : ℝ) ^ (k + 1) := by exact_mod_cast hhi_nat
  have hlog_lo : (k : ℝ) ≤ Real.logb 10 (x.natAbs : ℝ) := by
    have := (Real.logb_le_logb h10 (by positivity) hxpos).mpr hlo_real
    rwa [Real.logb_pow, Real.logb_self_eq_one h10, mul_one] at this
  have hlog_hi : Real.logb 10 (x.natAbs : ℝ) < (k : ℝ) + 1 := by
    have := Real.logb_lt_logb h10 hxpos hhi_real
    rw [Real.logb_pow, Real.logb_self_eq_one h10, mul_one, Nat.cast_add, Nat.cast_one] at this
    exact this
  have hfloor : ⌊Real.logb 10 (x.natAbs : ℝ)⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hlog_lo, by exact_mod_cast hlog_hi⟩
  have hfract : Int.fract (Real.logb 10 (x.natAbs : ℝ)) =
      Real.logb 10 ((x.natAbs : ℝ) / (10 : ℝ) ^ k) := by
    rw [Int.fract, hfloor, Int.cast_natCast, Real.logb_div hxpos.ne' (by positivity),
      Real.logb_pow, Real.logb_self_eq_one h10, mul_one]
  rw [hfract, Real.logb_le_logb h10 (div_pos hxpos (by positivity)) htpos]

private lemma logb_natAbs_eq (s : ℕ → ℤ)
    (h0 : s 0 = 1) (h1 : s 1 = 1) (hrec : ∀ n, s (n + 2) = 2 * s (n + 1) - 3 * s n)
    (n : ℕ) :
    Real.logb 10 ((s n).natAbs : ℝ) =
      (n : ℝ) * α + Real.logb 10 |Real.cos (2 * Real.pi * ((n : ℝ) * β))| := by
  have habs : ((s n).natAbs : ℝ) = |(s n : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hcos_ne : Real.cos ((n : ℝ) * θ) ≠ 0 := cos_mul_θ_ne_zero s h0 h1 hrec n
  have hangle : 2 * Real.pi * ((n : ℝ) * β) = (n : ℝ) * θ := by
    unfold β
    field_simp [two_pi_pos.ne']
  rw [habs, s_eq_real s h0 h1 hrec n, abs_mul, abs_of_pos (pow_pos sqrt3_pos n),
    Real.logb_mul (pow_pos sqrt3_pos n).ne' (abs_ne_zero.mpr hcos_ne),
    Real.logb_pow, hangle]
  congr 1
  unfold α Real.logb
  rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-! ### Section 3: Rational linear independence of `(1, α, β)` -/

private lemma indep_log10_log3 :
    ∀ m n : ℤ, (m : ℝ) * Real.log 10 + (n : ℝ) * Real.log 3 = 0 → m = 0 ∧ n = 0 := by
  have hpos_case : ∀ m n : ℤ, 0 ≤ n →
      (m : ℝ) * Real.log 10 + (n : ℝ) * Real.log 3 = 0 → m = 0 ∧ n = 0 := by
    intro m n hn heq
    have hm_le : m ≤ 0 := by
      by_contra hlt
      push Not at hlt
      have h1 : (0 : ℝ) < (m : ℝ) * Real.log 10 := mul_pos (by exact_mod_cast hlt) log10_pos
      have h2 : (0 : ℝ) ≤ (n : ℝ) * Real.log 3 := mul_nonneg (by exact_mod_cast hn) log3_pos.le
      linarith
    set a : ℕ := (-m).toNat
    set b : ℕ := n.toNat
    have ha : (a : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hb : (b : ℤ) = n := Int.toNat_of_nonneg hn
    have hlog_eq : (b : ℝ) * Real.log 3 = (a : ℝ) * Real.log 10 := by
      have haR : (a : ℝ) = -(m : ℝ) := by exact_mod_cast ha
      have hbR : (b : ℝ) = (n : ℝ) := by exact_mod_cast hb
      rw [haR, hbR]
      linarith
    have hexp : Real.exp ((b : ℝ) * Real.log 3) = Real.exp ((a : ℝ) * Real.log 10) := by
      rw [hlog_eq]
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10)] at hexp
    have hnat : 3 ^ b = 10 ^ a := by exact_mod_cast hexp
    have ha0 : a = 0 := by
      by_contra hane
      have h2div10 : 2 ∣ 10 ^ a := dvd_pow (by decide : 2 ∣ 10) hane
      rw [← hnat] at h2div10
      have hodd : Odd (3 ^ b) := Odd.pow (by decide : Odd 3)
      rcases hodd with ⟨k, hk⟩
      rcases h2div10 with ⟨j, hj⟩
      omega
    have hb0 : b = 0 := by
      rw [ha0, pow_zero] at hnat
      by_contra hbne
      have : 3 ≤ 3 ^ b := by
        calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr hbne)
      omega
    omega
  intro m n heq
  rcases le_total 0 n with hn | hn
  · exact hpos_case m n hn heq
  · have hneg : (-m : ℤ) * Real.log 10 + (-n : ℤ) * Real.log 3 = 0 := by
      push_cast; linarith
    have ⟨hm, hn'⟩ := hpos_case (-m) (-n) (by omega) hneg
    omega

/-- Auxiliary integer sequences satisfying `(-1 + 2 * √2 * I) ^ m = A m + B m * √2 * I`. -/
private def recurAB : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 =>
    let p := recurAB m
    (-p.1 - 4 * p.2, 2 * p.1 - p.2)

private lemma recurAB_pow (m : ℕ) :
    ((-1 : ℂ) + 2 * (Real.sqrt 2 : ℂ) * Complex.I) ^ m =
      ((recurAB m).1 : ℂ) + ((recurAB m).2 : ℂ) * (Real.sqrt 2 : ℂ) * Complex.I := by
  induction m with
  | zero => simp [recurAB]
  | succ k ih =>
    rw [pow_succ', ih]
    simp only [recurAB, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
    have hsq2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      ((-1 : ℂ) + 2 * (Real.sqrt 2 : ℂ) * Complex.I) *
          (((recurAB k).1 : ℂ) + ((recurAB k).2 : ℂ) * (Real.sqrt 2 : ℂ) * Complex.I)
        = (-(recurAB k).1 + 2 * (recurAB k).2 * ((Real.sqrt 2 : ℂ) ^ 2) * Complex.I ^ 2) +
            (2 * (recurAB k).1 - (recurAB k).2) * (Real.sqrt 2 : ℂ) * Complex.I := by ring
      _ = (-(recurAB k).1 - 4 * (recurAB k).2) +
            (2 * (recurAB k).1 - (recurAB k).2) * (Real.sqrt 2 : ℂ) * Complex.I := by
            rw [hsq2, hI2]; ring

private lemma recurAB_mod3 (m : ℕ) (hm : 1 ≤ m) :
    (∃ k : ℤ, (recurAB m).1 - 2 = 3 * k) ∧ (∃ l : ℤ, (recurAB m).2 - 2 = 3 * l) := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨⟨-1, ?_⟩, ⟨0, ?_⟩⟩ <;> simp [recurAB]
  | succ n _ ih =>
    rcases ih with ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    refine ⟨⟨-k - 4 * l - 4, ?_⟩, ⟨2 * k - l, ?_⟩⟩ <;> simp only [recurAB] <;> omega

private lemma exp_θI :
    Complex.exp ((θ : ℂ) * Complex.I) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) + ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_θ, sin_θ]

private lemma exp_θI_sq :
    (Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 =
      ((-1 : ℂ) + 2 * (Real.sqrt 2 : ℂ) * Complex.I) / 3 := by
  rw [exp_θI]
  have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast sqrt3_sq
  have hsq2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast sqrt3_ne_zero
  push_cast
  field_simp [hne]
  ring_nf
  rw [hsq2, hI2, hsq3]
  ring

private lemma irrational_beta :
    ∀ p r : ℤ, (p : ℝ) + (r : ℝ) * β = 0 → p = 0 ∧ r = 0 := by
  intro p r heq
  by_cases hr : r = 0
  · subst hr
    simp only [Int.cast_zero, zero_mul, add_zero] at heq
    exact ⟨by exact_mod_cast heq, rfl⟩
  · exfalso
    set m : ℕ := r.natAbs
    have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hr)
    have hrθ : (r : ℝ) * θ = -(p : ℝ) * (2 * Real.pi) := by
      unfold β at heq
      have h2pi := two_pi_pos.ne'
      field_simp [h2pi] at heq
      linarith
    have hpow_one : (Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * m) = 1 := by
      rw [← Complex.exp_nat_mul]
      have hsign : (m : ℝ) = (r : ℝ) ∨ (m : ℝ) = -(r : ℝ) := by
        rcases le_total 0 r with h | h
        · left
          have hZ : (m : ℤ) = r := Int.natAbs_of_nonneg h
          exact_mod_cast hZ
        · right
          have hZ : (m : ℤ) = -r := Int.ofNat_natAbs_of_nonpos h
          exact_mod_cast hZ
      rcases hsign with hs | hs
      · have harg : ((2 * m : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
            ((-2 * p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          have hreal : 2 * (m : ℝ) * θ = -2 * (p : ℝ) * (2 * Real.pi) := by
            rw [hs]; linarith
          have hc : ((2 * (m : ℝ) * θ : ℝ) : ℂ) = ((-2 * (p : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
            congrArg Complex.ofReal hreal
          push_cast at hc
          linear_combination Complex.I * hc
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I (-2 * p)
      · have harg : ((2 * m : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
            ((2 * p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          have hreal : 2 * (m : ℝ) * θ = 2 * (p : ℝ) * (2 * Real.pi) := by
            rw [hs]; linarith
          have hc : ((2 * (m : ℝ) * θ : ℝ) : ℂ) = ((2 * (p : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
            congrArg Complex.ofReal hreal
          push_cast at hc
          linear_combination Complex.I * hc
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I (2 * p)
    have h3m : (3 : ℂ) ^ m = ((recurAB m).1 : ℂ) + ((recurAB m).2 : ℂ) * (Real.sqrt 2 : ℂ) * Complex.I := by
      rw [← recurAB_pow]
      have h1 : ((-1 : ℂ) + 2 * (Real.sqrt 2 : ℂ) * Complex.I) =
          3 * (Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 := by
        rw [exp_θI_sq]; ring
      rw [h1, mul_pow, ← pow_mul, hpow_one, mul_one]
    have him := congrArg Complex.im h3m
    have h3m_im : ((3 : ℂ) ^ m).im = 0 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_im]
    rw [h3m_im] at him
    simp only [Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, sub_zero, Complex.intCast_re] at him
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hB0 : (recurAB m).2 = 0 := by
      have : ((recurAB m).2 : ℝ) = 0 := by
        rcases mul_eq_zero.mp him.symm with h | h
        · exact h
        · exact absurd h hsqrt2_ne
      exact_mod_cast this
    rcases (recurAB_mod3 m hm_pos).2 with ⟨l, hl⟩
    omega

private lemma isAlgebraic_exp_θI : IsAlgebraic ℚ (Complex.exp ((θ : ℂ) * Complex.I)) := by
  let P : Polynomial ℚ := 3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 + 3
  refine ⟨P, ?_, ?_⟩
  · intro hP
    have h0 := congrArg (fun f : Polynomial ℚ => Polynomial.eval 0 f) hP
    simp [P] at h0
  · set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hu2 : 3 * u ^ 2 + 1 = 2 * (Real.sqrt 2 : ℂ) * Complex.I := by
      rw [exp_θI_sq]; ring
    have hu4 : (3 * u ^ 2 + 1) ^ 2 = -8 := by
      rw [hu2]
      have hsq2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc
        (2 * (Real.sqrt 2 : ℂ) * Complex.I) ^ 2 = 4 * ((Real.sqrt 2 : ℂ) ^ 2) * Complex.I ^ 2 := by ring
        _ = -8 := by rw [hsq2, hI2]; ring
    have heval : Polynomial.aeval u P = 3 * u ^ 4 + 2 * u ^ 2 + 3 := by
      simp [P, map_add, map_mul, map_pow, map_ofNat]
    rw [heval]
    linear_combination hu4 / 3

private lemma isAlgebraic_exp_neg_pi_div (r : ℤ) (hr : r ≠ 0) :
    IsAlgebraic ℚ (Complex.exp (((-Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I)) := by
  set n : ℕ := 2 * r.natAbs
  have hn_pos : 0 < n := by
    have : 0 < r.natAbs := Int.natAbs_pos.mpr hr
    omega
  let P : Polynomial ℚ := Polynomial.X ^ n - 1
  refine ⟨P, ?_, ?_⟩
  · intro hP
    have h0 := congrArg (fun f : Polynomial ℚ => Polynomial.eval 0 f) hP
    simp [P, zero_pow hn_pos.ne'] at h0
  · have hpow : (Complex.exp (((-Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I)) ^ n = 1 := by
      rw [← Complex.exp_nat_mul]
      have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
      rcases le_total 0 r with h | h
      · have hm : (r.natAbs : ℝ) = (r : ℝ) := by
          have hZ : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg h
          simpa [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hZ
        have harg : (n : ℂ) * (((-Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I) =
            ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hreal : (n : ℝ) * (-Real.pi / (r : ℝ)) = -(2 * Real.pi) := by
            change (2 * r.natAbs : ℕ) * (-Real.pi / (r : ℝ)) = -(2 * Real.pi)
            push_cast
            rw [hm]
            field_simp [hrR]
          have hc := congrArg Complex.ofReal hreal
          push_cast at hc ⊢
          linear_combination Complex.I * hc
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I (-1)
      · have hm : (r.natAbs : ℝ) = -(r : ℝ) := by
          have hZ : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos h
          simpa [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast : ℤ → ℝ) hZ
        have harg : (n : ℂ) * (((-Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I) =
            ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hreal : (n : ℝ) * (-Real.pi / (r : ℝ)) = 2 * Real.pi := by
            change (2 * r.natAbs : ℕ) * (-Real.pi / (r : ℝ)) = 2 * Real.pi
            push_cast
            rw [hm]
            field_simp [hrR]
          have hc := congrArg Complex.ofReal hreal
          push_cast at hc ⊢
          linear_combination Complex.I * hc
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I 1
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, map_one]
    rw [hpow, sub_self]

private lemma indep_one_alpha_beta :
    ∀ p q r : ℤ, (p : ℝ) + (q : ℝ) * α + (r : ℝ) * β = 0 → p = 0 ∧ q = 0 ∧ r = 0 := by
  intro p q r heq
  by_cases hr : r = 0
  · subst hr
    simp only [Int.cast_zero, zero_mul, add_zero] at heq
    have hlin : ((2 * p : ℤ) : ℝ) * Real.log 10 + (q : ℝ) * Real.log 3 = 0 := by
      unfold α at heq
      have hlog10 := log10_pos.ne'
      push_cast
      field_simp [hlog10] at heq
      linarith
    have ⟨h2p, hq⟩ := indep_log10_log3 (2 * p) q hlin
    exact ⟨by omega, hq, rfl⟩
  · by_cases hq : q = 0
    · subst hq
      simp only [Int.cast_zero, zero_mul, add_zero] at heq
      have ⟨hp, hr0⟩ := irrational_beta p r heq
      exact ⟨hp, rfl, hr0⟩
    · exfalso
      let x : Fin 2 → ℂ :=
        ![(Real.log 10 : ℂ), (((2 * p : ℝ) * Real.log 10 + (q : ℝ) * Real.log 3 : ℝ) : ℂ)]
      let y : Fin 2 → ℂ :=
        ![(1 : ℂ), (((-Real.pi / ((r : ℝ) * Real.log 10) : ℝ) : ℂ) * Complex.I)]
      have hx_indep : LinearIndependent ℚ x := by
        rw [linearIndependent_fin2]
        refine ⟨?_, ?_⟩
        · intro hx1
          have hre := congrArg Complex.re hx1
          simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_re,
            Complex.zero_re] at hre
          have hlin : ((2 * p : ℤ) : ℝ) * Real.log 10 + (q : ℝ) * Real.log 3 = 0 := by
            push_cast; exact hre
          exact hq (indep_log10_log3 (2 * p) q hlin).2
        · intro a ha
          have hre := congrArg Complex.re ha
          simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero, Rat.smul_def,
            Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero] at hre
          have hden_pos : (0 : ℝ) < (a.den : ℝ) := Nat.cast_pos.mpr a.den_pos
          have ha_eq : (a : ℝ) = (a.num : ℝ) / (a.den : ℝ) := Rat.cast_def a
          have hlin : ((a.num * (2 * p) - (a.den : ℤ) : ℤ) : ℝ) * Real.log 10 +
              ((a.num * q : ℤ) : ℝ) * Real.log 3 = 0 := by
            rw [ha_eq] at hre
            push_cast
            have hmul := congrArg (fun v => v * (a.den : ℝ)) hre
            field_simp [hden_pos.ne'] at hmul
            linarith
          have ⟨h1, h2⟩ := indep_log10_log3 (a.num * (2 * p) - (a.den : ℤ)) (a.num * q) hlin
          have hnum0 : a.num = 0 := by
            rcases mul_eq_zero.mp h2 with h | h
            · exact h
            · exact absurd h hq
          rw [hnum0, zero_mul, zero_sub, neg_eq_zero] at h1
          have : a.den = 0 := by exact_mod_cast h1
          exact a.den_pos.ne' this
      have hy_indep : LinearIndependent ℚ y := by
        rw [linearIndependent_fin2]
        refine ⟨?_, ?_⟩
        · intro hy1
          have him := congrArg Complex.im hy1
          simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, add_zero, Complex.zero_im] at him
          have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
          have hne : -Real.pi / ((r : ℝ) * Real.log 10) ≠ 0 :=
            div_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero) (mul_ne_zero hrR log10_pos.ne')
          exact hne him
        · intro a ha
          have hre := congrArg Complex.re ha
          simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero, Rat.smul_def,
            Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
            mul_zero, mul_one, sub_zero, zero_sub] at hre
          norm_num at hre
      obtain ⟨i, j, htrans⟩ :=
        Conjectures.Goldbach.OaiDec12B09FourExponentialsConjecture x y hx_indep hy_indep
      have hlog10_ne : Real.log 10 ≠ 0 := log10_pos.ne'
      have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
      fin_cases i <;> fin_cases j
      · -- i = 0, j = 0: exp (log 10) = 10
        apply htrans
        have h00 : Complex.exp (x 0 * y 0) = algebraMap ℚ ℂ 10 := by
          simp only [x, y, Fin.isValue, Matrix.cons_val_zero, mul_one, map_ofNat]
          rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
          norm_num
        change IsAlgebraic ℚ (Complex.exp (x 0 * y 0))
        rw [h00]
        exact isAlgebraic_algebraMap (10 : ℚ)
      · -- i = 0, j = 1: exp ((-π / r) * I)
        apply htrans
        have h01 : x 0 * y 1 = (((-Real.pi / (r : ℝ) : ℝ) : ℂ) * Complex.I) := by
          simp only [x, y, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hreal : Real.log 10 * (-Real.pi / ((r : ℝ) * Real.log 10)) = -Real.pi / (r : ℝ) := by
            field_simp [hlog10_ne, hrR]
          have hc := congrArg Complex.ofReal hreal
          push_cast at hc ⊢
          linear_combination Complex.I * hc
        change IsAlgebraic ℚ (Complex.exp (x 0 * y 1))
        rw [h01]
        exact isAlgebraic_exp_neg_pi_div r hr
      · -- i = 1, j = 0: exp (2 * p * log 10 + q * log 3) = 10 ^ (2 * p) * 3 ^ q
        apply htrans
        have h10 : Complex.exp (x 1 * y 0) =
            algebraMap ℚ ℂ ((10 : ℚ) ^ (2 * p) * (3 : ℚ) ^ q) := by
          simp only [x, y, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
          have hexp10 : Real.exp ((2 * (p : ℝ)) * Real.log 10) = (10 : ℝ) ^ (2 * p) := by
            have : (2 * (p : ℝ)) * Real.log 10 = Real.log 10 * ((2 * p : ℤ) : ℝ) := by
              push_cast; ring
            rw [this, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), Real.rpow_intCast]
          have hexp3 : Real.exp ((q : ℝ) * Real.log 3) = (3 : ℝ) ^ q := by
            rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.rpow_intCast]
          rw [← Complex.ofReal_exp, Real.exp_add, hexp10, hexp3]
          simp only [map_mul, map_zpow₀, map_ofNat, Complex.ofReal_mul, Complex.ofReal_zpow,
            Complex.ofReal_ofNat]
        change IsAlgebraic ℚ (Complex.exp (x 1 * y 0))
        rw [h10]
        exact isAlgebraic_algebraMap ((10 : ℚ) ^ (2 * p) * (3 : ℚ) ^ q)
      · -- i = 1, j = 1: exp (θ * I)
        apply htrans
        have h11 : x 1 * y 1 = (θ : ℂ) * Complex.I := by
          simp only [x, y, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
          have hrel : (2 * (p : ℝ) * Real.log 10 + (q : ℝ) * Real.log 3) *
              (-Real.pi / ((r : ℝ) * Real.log 10)) = θ := by
            unfold α β at heq
            have h2pi := two_pi_pos.ne'
            field_simp [hlog10_ne, hrR, h2pi] at heq ⊢
            linarith
          have hc := congrArg Complex.ofReal hrel
          push_cast at hc ⊢
          linear_combination Complex.I * hc
        change IsAlgebraic ℚ (Complex.exp (x 1 * y 1))
        rw [h11]
        exact isAlgebraic_exp_θI

/-! ### Section 4: 2D Weyl equidistribution on `AddCircle 1 × AddCircle 1` -/

private abbrev T1 := AddCircle (1 : ℝ)
private abbrev T2 := T1 × T1

private instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private def char2D (kl : ℤ × ℤ) : C(T2, ℂ) where
  toFun z := fourier (T := (1 : ℝ)) kl.1 z.1 * fourier (T := (1 : ℝ)) kl.2 z.2
  continuous_toFun :=
    ((fourier (T := (1 : ℝ)) kl.1).continuous.comp continuous_fst).mul
      ((fourier (T := (1 : ℝ)) kl.2).continuous.comp continuous_snd)

private lemma char2D_zero : char2D (0, 0) = 1 := by
  ext z
  simp [char2D]

private lemma char2D_mul (a b : ℤ × ℤ) : char2D a * char2D b = char2D (a.1 + b.1, a.2 + b.2) := by
  ext z
  simp only [ContinuousMap.mul_apply, char2D, ContinuousMap.coe_mk]
  rw [fourier_add, fourier_add]
  ring

private lemma char2D_star (a : ℤ × ℤ) : star (char2D a) = char2D (-a.1, -a.2) := by
  ext z
  simp only [ContinuousMap.star_apply, char2D, ContinuousMap.coe_mk, star_mul',
    RCLike.star_def, fourier_neg]

private def fourierSubalgebra2D : StarSubalgebra ℂ C(T2, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range char2D)
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range char2D) ≤ star (Algebra.adjoin ℂ (Set.range char2D))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, rfl⟩
    exact Algebra.subset_adjoin ⟨(-a.1, -a.2), (char2D_star a).symm⟩

private lemma fourierSubalgebra2D_coe :
    Subalgebra.toSubmodule fourierSubalgebra2D.toSubalgebra =
      Submodule.span ℂ (Set.range char2D) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨(0, 0), char2D_zero⟩ ?_ hx
  rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨(a.1 + b.1, a.2 + b.2), (char2D_mul a b).symm⟩

private lemma fourierSubalgebra2D_separatesPoints : fourierSubalgebra2D.SeparatesPoints := by
  intro z₁ z₂ hne
  by_cases h1 : z₁.1 ≠ z₂.1
  · refine ⟨_, ⟨char2D (1, 0), Algebra.subset_adjoin ⟨(1, 0), rfl⟩, rfl⟩, ?_⟩
    simp only [char2D, ContinuousMap.coe_mk, fourier_one, fourier_zero, mul_one]
    contrapose h1
    rw [Circle.coe_inj] at h1
    exact AddCircle.injective_toCircle one_ne_zero h1
  · push Not at h1
    have h2 : z₁.2 ≠ z₂.2 := by
      intro h2
      exact hne (Prod.ext h1 h2)
    refine ⟨_, ⟨char2D (0, 1), Algebra.subset_adjoin ⟨(0, 1), rfl⟩, rfl⟩, ?_⟩
    simp only [char2D, ContinuousMap.coe_mk, fourier_one, fourier_zero, one_mul]
    contrapose h2
    rw [Circle.coe_inj] at h2
    exact AddCircle.injective_toCircle one_ne_zero h2

private lemma span_char2D_closure_eq_top :
    (Submodule.span ℂ (Set.range char2D)).topologicalClosure = ⊤ := by
  rw [← fourierSubalgebra2D_coe]
  exact congr_arg (Subalgebra.toSubmodule ∘ StarSubalgebra.toSubalgebra)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      fourierSubalgebra2D fourierSubalgebra2D_separatesPoints)

private lemma continuous_intervalIntegral_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (G : ℝ × ℝ → E) (hG : Continuous G) :
    Continuous (fun y : ℝ => ∫ x in (0 : ℝ)..1, G (x, y)) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (y₀ - 1) (y₀ + 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn G K := hK.uniformContinuousOn_of_continuous hG.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, ?_⟩
  intro y hy
  have hy_lt1 : dist y y₀ < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hy_ltδ : dist y y₀ < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy_mem : y ∈ Set.Icc (y₀ - 1) (y₀ + 1) := by
    rw [Real.dist_eq, abs_lt] at hy_lt1
    exact ⟨by linarith, by linarith⟩
  have hy0_mem : y₀ ∈ Set.Icc (y₀ - 1) (y₀ + 1) := ⟨by linarith, by linarith⟩
  have hint1 : IntervalIntegrable (fun x => G (x, y)) MeasureTheory.volume 0 1 :=
    (hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun x => G (x, y₀)) MeasureTheory.volume 0 1 :=
    (hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint1 hint2]
  have hbound : ‖∫ x in (0 : ℝ)..1, (G (x, y) - G (x, y₀))‖ ≤ ε / 2 * |1 - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hdist : dist (x, y) (x, y₀) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hy_ltδ
    have hle := hδ (x, y) ⟨hx_mem, hy_mem⟩ (x, y₀) ⟨hx_mem, hy0_mem⟩ hdist
    rw [dist_eq_norm] at hle
    exact hle.le
  simp only [sub_zero, abs_one, mul_one] at hbound
  linarith

private lemma integral_exp_two_pi_I_int (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, false_or]
      exact hm
    have h1 := integral_exp_mul_complex (a := (0 : ℝ)) (b := (1 : ℝ)) hc
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h1
    have hexp1 : Complex.exp c = 1 := by
      have : c = (m : ℂ) * (2 * Real.pi * Complex.I) := by simp only [c]; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hexp1, sub_self, zero_div] at h1
    exact h1

private def avg2D (f : C(T2, ℂ)) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range N, f (((n : ℝ) * α : ℝ), ((n : ℝ) * β : ℝ))) / (N : ℂ)

private def int2D (f : C(T2, ℂ)) : ℂ :=
  ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f ((x : T1), (y : T1))

private lemma avg2D_tendsto_char2D (kl : ℤ × ℤ) :
    Tendsto (avg2D (char2D kl)) atTop (nhds (int2D (char2D kl))) := by
  have heval : ∀ (x y : ℝ), char2D kl ((x : T1), (y : T1)) =
      Complex.exp (2 * Real.pi * Complex.I * (kl.1 : ℂ) * (x : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (kl.2 : ℂ) * (y : ℂ)) := by
    intro x y
    simp only [char2D, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one]
  have hint : int2D (char2D kl) = (if kl.1 = 0 then (1 : ℂ) else 0) * (if kl.2 = 0 then (1 : ℂ) else 0) := by
    unfold int2D
    simp_rw [heval]
    have hinner : ∀ y : ℝ,
        (∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (kl.1 : ℂ) * (x : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (kl.2 : ℂ) * (y : ℂ))) =
        (if kl.1 = 0 then (1 : ℂ) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * (kl.2 : ℂ) * (y : ℂ)) := by
      intro y
      rw [intervalIntegral.integral_mul_const, integral_exp_two_pi_I_int]
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
  by_cases hkl : kl.1 = 0 ∧ kl.2 = 0
  · rcases hkl with ⟨hk0, hl0⟩
    rw [hint, ite_eq_left_iff.mpr (fun h => absurd hk0 h),
      ite_eq_left_iff.mpr (fun h => absurd hl0 h), mul_one]
    have hev : ∀ᶠ N : ℕ in atTop, avg2D (char2D kl) N = 1 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      unfold avg2D
      have hterm : ∀ n : ℕ, char2D kl (((n : ℝ) * α : ℝ), ((n : ℝ) * β : ℝ)) = 1 := by
        intro n
        rw [heval, hk0, hl0]
        simp
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact div_self (Nat.cast_ne_zero.mpr (by omega))
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · have hint0 : int2D (char2D kl) = 0 := by
      rw [hint]
      by_cases hk : kl.1 = 0
      · have hl : kl.2 ≠ 0 := fun h => hkl ⟨hk, h⟩
        simp [hk, hl]
      · simp [hk]
    rw [hint0]
    set γ : ℝ := (kl.1 : ℝ) * α + (kl.2 : ℝ) * β
    set w : ℂ := Complex.exp ((2 * Real.pi * γ : ℝ) * Complex.I)
    have hw_ne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨m, hm⟩
      have hmul : (2 * Real.pi * γ : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simpa [Complex.ofReal_mul] using hm
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hγC : (γ : ℂ) = (m : ℂ) := by
        apply mul_right_cancel₀ h2piI
        linear_combination hmul
      have hγR : γ = (m : ℝ) := by exact_mod_cast hγC
      have hdep : ((-m : ℤ) : ℝ) + (kl.1 : ℝ) * α + (kl.2 : ℝ) * β = 0 := by
        simp only [γ] at hγR
        push_cast
        linarith
      have ⟨_, hk0, hl0⟩ := indep_one_alpha_beta (-m) kl.1 kl.2 hdep
      exact hkl ⟨hk0, hl0⟩
    have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hterm_pow : ∀ n : ℕ, char2D kl (((n : ℝ) * α : ℝ), ((n : ℝ) * β : ℝ)) = w ^ n := by
      intro n
      rw [heval, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      simp only [γ, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_natCast, Complex.ofReal_ofNat]
      ring
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hden_pos : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (ε * ‖w - 1‖))
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hN))
    have hN_gt : 2 / (ε * ‖w - 1‖) < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
    rw [dist_zero_right]
    unfold avg2D
    simp_rw [hterm_pow]
    rw [geom_sum_eq hw_ne, norm_div, norm_div, Complex.norm_natCast]
    have hnum : ‖w ^ N - 1‖ ≤ 2 := by
      calc ‖w ^ N - 1‖ ≤ ‖w ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 ^ N + 1 := by rw [norm_pow, hw_norm, norm_one]
        _ = 2 := by norm_num
    calc
      ‖w ^ N - 1‖ / ‖w - 1‖ / (N : ℝ) ≤ 2 / ‖w - 1‖ / (N : ℝ) := by
        gcongr
      _ < ε := by
        rw [div_div, div_lt_iff₀ (mul_pos hden_pos hN_pos)]
        have := (div_lt_iff₀ (mul_pos hε hden_pos)).mp hN_gt
        linarith

private lemma avg2D_tendsto_span (g : C(T2, ℂ))
    (hg : g ∈ Submodule.span ℂ (Set.range char2D)) :
    Tendsto (avg2D g) atTop (nhds (int2D g)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨kl, rfl⟩
    exact avg2D_tendsto_char2D kl
  · have havg : avg2D 0 = fun _ => 0 := by
      ext N; simp [avg2D]
    have hint : int2D 0 = 0 := by
      simp [int2D]
    rw [havg, hint]
    exact tendsto_const_nhds
  · intro f₁ f₂ _ _ h₁ h₂
    have havg : avg2D (f₁ + f₂) = fun N => avg2D f₁ N + avg2D f₂ N := by
      ext N
      simp only [avg2D, ContinuousMap.add_apply, Finset.sum_add_distrib, add_div]
    have hint : int2D (f₁ + f₂) = int2D f₁ + int2D f₂ := by
      unfold int2D
      have hc1 : Continuous (fun p : ℝ × ℝ => f₁ ((p.1 : T1), (p.2 : T1))) :=
        f₁.continuous.comp ((AddCircle.continuous_mk' 1).prodMap (AddCircle.continuous_mk' 1))
      have hc2 : Continuous (fun p : ℝ × ℝ => f₂ ((p.1 : T1), (p.2 : T1))) :=
        f₂.continuous.comp ((AddCircle.continuous_mk' 1).prodMap (AddCircle.continuous_mk' 1))
      have hinner : ∀ y : ℝ,
          (∫ x in (0 : ℝ)..1, (f₁ + f₂) ((x : T1), (y : T1))) =
          (∫ x in (0 : ℝ)..1, f₁ ((x : T1), (y : T1))) +
          (∫ x in (0 : ℝ)..1, f₂ ((x : T1), (y : T1))) := by
        intro y
        exact intervalIntegral.integral_add
          ((hc1.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
          ((hc2.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
      simp_rw [hinner]
      exact intervalIntegral.integral_add
        ((continuous_intervalIntegral_param _ hc1).intervalIntegrable 0 1)
        ((continuous_intervalIntegral_param _ hc2).intervalIntegrable 0 1)
    rw [havg, hint]
    exact h₁.add h₂
  · intro c f _ hf
    have havg : avg2D (c • f) = fun N => c * avg2D f N := by
      ext N
      simp only [avg2D, ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
    have hint : int2D (c • f) = c * int2D f := by
      unfold int2D
      simp only [ContinuousMap.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
    rw [havg, hint]
    exact hf.const_mul c

private lemma avg2D_tendsto_all (f : C(T2, ℂ)) :
    Tendsto (avg2D f) atTop (nhds (int2D f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem : f ∈ closure (Submodule.span ℂ (Set.range char2D) : Set C(T2, ℂ)) := by
    change f ∈ (Submodule.span ℂ (Set.range char2D)).topologicalClosure
    rw [span_char2D_closure_eq_top]
    trivial
  obtain ⟨g, hg_span, hdist_fg⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
  have hfg_pt : ∀ z : T2, ‖f z - g z‖ ≤ ε / 3 := by
    intro z
    calc ‖f z - g z‖ = ‖(f - g) z‖ := rfl
      _ ≤ ‖f - g‖ := ContinuousMap.norm_coe_le_norm (f - g) z
      _ = dist f g := (dist_eq_norm f g).symm
      _ ≤ ε / 3 := hdist_fg.le
  have havg_diff : ∀ N : ℕ, 1 ≤ N → ‖avg2D f N - avg2D g N‖ ≤ ε / 3 := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold avg2D
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    calc
      ‖∑ n ∈ Finset.range N, (f (((n : ℝ) * α : ℝ), ((n : ℝ) * β : ℝ)) -
          g (((n : ℝ) * α : ℝ), ((n : ℝ) * β : ℝ)))‖ / (N : ℝ)
        ≤ (∑ n ∈ Finset.range N, ‖f (((n : ℝ) * α : ℝ), ((n : ℝ) * β : ℝ)) -
            g (((n : ℝ) * α : ℝ), ((n : ℝ) * β : ℝ))‖) / (N : ℝ) := by
            gcongr; exact norm_sum_le _ _
      _ ≤ (∑ _n ∈ Finset.range N, (ε / 3)) / (N : ℝ) := by
            gcongr with n _
            exact hfg_pt _
      _ = ε / 3 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hN_pos.ne']
  have hint_diff : ‖int2D f - int2D g‖ ≤ ε / 3 := by
    unfold int2D
    have hcf : Continuous (fun p : ℝ × ℝ => f ((p.1 : T1), (p.2 : T1))) :=
      f.continuous.comp ((AddCircle.continuous_mk' 1).prodMap (AddCircle.continuous_mk' 1))
    have hcg : Continuous (fun p : ℝ × ℝ => g ((p.1 : T1), (p.2 : T1))) :=
      g.continuous.comp ((AddCircle.continuous_mk' 1).prodMap (AddCircle.continuous_mk' 1))
    rw [← intervalIntegral.integral_sub
      ((continuous_intervalIntegral_param _ hcf).intervalIntegrable 0 1)
      ((continuous_intervalIntegral_param _ hcg).intervalIntegrable 0 1)]
    have hle : ‖∫ y in (0 : ℝ)..1,
        ((∫ x in (0 : ℝ)..1, f ((x : T1), (y : T1))) -
         (∫ x in (0 : ℝ)..1, g ((x : T1), (y : T1))))‖ ≤ ε / 3 * |1 - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y _
      have hfy : IntervalIntegrable (fun x : ℝ => f ((x : T1), (y : T1))) MeasureTheory.volume 0 1 :=
        (hcf.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
      have hgy : IntervalIntegrable (fun x : ℝ => g ((x : T1), (y : T1))) MeasureTheory.volume 0 1 :=
        (hcg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_sub hfy hgy]
      have hinner := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun x => f ((x : T1), (y : T1)) - g ((x : T1), (y : T1))) (C := ε / 3)
        (fun x _ => hfg_pt _)
      simpa using hinner
    simpa using hle
  have hg_tend := Metric.tendsto_atTop.mp (avg2D_tendsto_span g hg_span) (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hg_tend
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have h1 := havg_diff N (le_trans (le_max_right _ _) hN)
  have h2 : ‖avg2D g N - int2D g‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N (le_trans (le_max_left _ _) hN)
  rw [dist_eq_norm]
  calc
    ‖avg2D f N - int2D f‖
      = ‖(avg2D f N - avg2D g N) + (avg2D g N - int2D g) + (int2D g - int2D f)‖ := by ring_nf
    _ ≤ ‖avg2D f N - avg2D g N‖ + ‖avg2D g N - int2D g‖ + ‖int2D g - int2D f‖ := by
        exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖avg2D f N - avg2D g N‖ + ‖avg2D g N - int2D g‖ + ‖int2D f - int2D g‖ := by
        rw [norm_sub_rev (int2D g) (int2D f)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma periodic_add_int {F : ℝ × ℝ → ℝ}
    (h1 : ∀ x y, F (x + 1, y) = F (x, y)) (h2 : ∀ x y, F (x, y + 1) = F (x, y)) :
    ∀ (x y : ℝ) (k l : ℤ), F (x + k, y + l) = F (x, y) := by
  have hp1 : ∀ (y : ℝ), Function.Periodic (fun x => F (x, y)) 1 := fun y x => h1 x y
  have hp2 : ∀ (x : ℝ), Function.Periodic (fun y => F (x, y)) 1 := fun x y => h2 x y
  intro x y k l
  have s1 : F (x + k, y + l) = F (x, y + l) := by
    simpa [zsmul_eq_mul, mul_one] using (hp1 (y + l)).int_mul k x
  have s2 : F (x, y + l) = F (x, y) := by
    simpa [zsmul_eq_mul, mul_one] using (hp2 x).int_mul l y
  exact s1.trans s2

private lemma weyl_equidist_2d
    (F : ℝ × ℝ → ℝ)
    (hF_cont : Continuous F)
    (hF_per1 : ∀ x y, F (x + 1, y) = F (x, y))
    (hF_per2 : ∀ x y, F (x, y + 1) = F (x, y)) :
    Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range N, F ((n : ℝ) * α, (n : ℝ) * β)) / (N : ℝ))
      atTop
      (nhds (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F (x, y))) := by
  have hperZ := periodic_add_int hF_per1 hF_per2
  let fRaw : T2 → ℂ := fun z =>
    Quotient.liftOn₂ z.1 z.2 (fun x y => (F (x, y) : ℂ)) (by
      intro x₁ y₁ x₂ y₂ hx hy
      change QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) x₁ x₂ at hx
      change QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) y₁ y₂ at hy
      rw [QuotientAddGroup.leftRel_apply] at hx hy
      rw [AddSubgroup.mem_zmultiples_iff] at hx hy
      rcases hx with ⟨k, hk⟩
      rcases hy with ⟨l, hl⟩
      simp only [zsmul_eq_mul, mul_one] at hk hl
      have hx_eq : x₂ = x₁ + k := by linarith
      have hy_eq : y₂ = y₁ + l := by linarith
      rw [hx_eq, hy_eq, hperZ x₁ y₁ k l])
  have hfRaw_coe : ∀ x y : ℝ, fRaw ((x : T1), (y : T1)) = (F (x, y) : ℂ) := fun _ _ => rfl
  have hfRaw_cont : Continuous fRaw := by
    have hq : IsOpenQuotientMap
        (Prod.map (QuotientAddGroup.mk : ℝ → T1) (QuotientAddGroup.mk : ℝ → T1)) :=
      QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    rw [← hq.continuous_comp_iff]
    have hcomp : fRaw ∘ Prod.map (QuotientAddGroup.mk : ℝ → T1) (QuotientAddGroup.mk : ℝ → T1) =
        fun p : ℝ × ℝ => (F p : ℂ) := by
      ext ⟨x, y⟩; rfl
    rw [hcomp]
    exact Complex.continuous_ofReal.comp hF_cont
  let f : C(T2, ℂ) := ⟨fRaw, hfRaw_cont⟩
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (avg2D_tendsto_all f)
  have hfun : (fun N : ℕ => (avg2D f N).re) =
      fun N : ℕ => (∑ n ∈ Finset.range N, F ((n : ℝ) * α, (n : ℝ) * β)) / (N : ℝ) := by
    ext N
    unfold avg2D
    have hsum : (∑ n ∈ Finset.range N, f (((n : ℝ) * α : ℝ), ((n : ℝ) * β : ℝ))) =
        ((∑ n ∈ Finset.range N, F ((n : ℝ) * α, (n : ℝ) * β) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact hfRaw_coe ((n : ℝ) * α) ((n : ℝ) * β)
    rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hlim : (int2D f).re = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F (x, y) := by
    unfold int2D
    have hinner : ∀ y : ℝ, (∫ x in (0 : ℝ)..1, f ((x : T1), (y : T1))) =
        ((∫ x in (0 : ℝ)..1, F (x, y) : ℝ) : ℂ) := by
      intro y
      change (∫ x in (0 : ℝ)..1, (F (x, y) : ℂ)) = _
      exact intervalIntegral.integral_ofReal
    simp_rw [hinner]
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  simpa only [Function.comp_def, hfun, hlim] using ht

/-! ### Section 5: Continuous `ℤ²`-periodic envelopes and Benford density -/

/-- Distance to the nearest integer: `d1 v = arccos (cos (2π v)) / (2π)`. -/
private def d1 (v : ℝ) : ℝ := Real.arccos (Real.cos (2 * Real.pi * v)) / (2 * Real.pi)

private lemma d1_continuous : Continuous d1 := by
  unfold d1
  fun_prop

private lemma d1_periodic : Function.Periodic d1 1 := by
  intro v
  unfold d1
  have h : 2 * Real.pi * (v + 1) = 2 * Real.pi * v + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi]

private lemma d1_neg (v : ℝ) : d1 (-v) = d1 v := by
  unfold d1
  have h : 2 * Real.pi * (-v) = -(2 * Real.pi * v) := by ring
  rw [h, Real.cos_neg]

private lemma d1_eq_of_mem_Icc {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) : d1 v = v := by
  unfold d1
  rw [Real.arccos_cos (by positivity) (by nlinarith [Real.pi_pos])]
  field_simp [two_pi_pos.ne']

private lemma d1_eq_abs_of_abs_le {v : ℝ} (hv : |v| ≤ 1 / 2) : d1 v = |v| := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h] at hv ⊢
    exact d1_eq_of_mem_Icc h hv
  · rw [abs_of_nonpos h] at hv ⊢
    rw [← d1_neg]
    exact d1_eq_of_mem_Icc (neg_nonneg.mpr h) hv

private lemma d1_nonneg (v : ℝ) : 0 ≤ d1 v := by
  unfold d1
  exact div_nonneg (Real.arccos_nonneg _) two_pi_pos.le

private lemma fract_le_iff_d1_le {u₀ : ℝ} (hu0 : 0 ≤ u₀) (hu1 : u₀ < 1) (u : ℝ) :
    Int.fract u ≤ u₀ ↔ d1 (u - u₀ / 2) ≤ u₀ / 2 := by
  set v : ℝ := Int.fract u
  have hv0 : 0 ≤ v := Int.fract_nonneg u
  have hv1 : v < 1 := Int.fract_lt_one u
  have hd_eq : d1 (u - u₀ / 2) = d1 (v - u₀ / 2) := by
    have hrel : u - u₀ / 2 = (v - u₀ / 2) + (⌊u⌋ : ℝ) * 1 := by
      simp only [v, Int.fract]
      ring
    rw [hrel]
    simpa [zsmul_eq_mul] using d1_periodic.int_mul ⌊u⌋ (v - u₀ / 2)
  rw [hd_eq]
  constructor
  · intro hv
    have habs : |v - u₀ / 2| ≤ u₀ / 2 := by
      rw [abs_le]; constructor <;> linarith
    have habs_half : |v - u₀ / 2| ≤ 1 / 2 := le_trans habs (by linarith)
    rw [d1_eq_abs_of_abs_le habs_half]
    exact habs
  · intro hd
    by_contra hlt
    push Not at hlt
    rcases le_total (v - u₀ / 2) (1 / 2) with hle | hge
    · have h0 : 0 ≤ v - u₀ / 2 := by linarith
      rw [d1_eq_of_mem_Icc h0 hle] at hd
      linarith
    · have h1 : (v - u₀ / 2 - 1) + 1 = v - u₀ / 2 := by ring
      have h2 : -(v - u₀ / 2 - 1) = 1 - (v - u₀ / 2) := by ring
      have hper : d1 (v - u₀ / 2) = d1 (1 - (v - u₀ / 2)) := by
        calc d1 (v - u₀ / 2) = d1 ((v - u₀ / 2 - 1) + 1) := by rw [h1]
          _ = d1 (v - u₀ / 2 - 1) := d1_periodic _
          _ = d1 (-(v - u₀ / 2 - 1)) := (d1_neg _).symm
          _ = d1 (1 - (v - u₀ / 2)) := by rw [h2]
      rw [hper, d1_eq_of_mem_Icc (by linarith) (by linarith)] at hd
      linarith

/-- Smoothly clamped 1-periodic trapezoid centered at `c` with flat top `2 * r` and ramp `η`. -/
private def trap (c r η u : ℝ) : ℝ :=
  max 0 (min 1 (1 - (d1 (u - c) - r) / η))

private lemma trap_continuous (c r η : ℝ) : Continuous (trap c r η) := by
  unfold trap
  exact continuous_const.max (continuous_const.min
    (continuous_const.sub (((d1_continuous.comp (continuous_id.sub continuous_const)).sub
      continuous_const).div_const η)))

private lemma trap_periodic (c r η : ℝ) : Function.Periodic (trap c r η) 1 := by
  intro u
  unfold trap
  have h : u + 1 - c = (u - c) + 1 := by ring
  rw [h, d1_periodic]

private lemma trap_nonneg (c r η u : ℝ) : 0 ≤ trap c r η u := le_max_left _ _

private lemma trap_le_one (c r η u : ℝ) : trap c r η u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma trap_eq_one_of_le {c r η u : ℝ} (hη : 0 < η) (h : d1 (u - c) ≤ r) :
    trap c r η u = 1 := by
  unfold trap
  have hdiv : (d1 (u - c) - r) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma trap_eq_zero_of_ge {c r η u : ℝ} (hη : 0 < η) (h : r + η ≤ d1 (u - c)) :
    trap c r η u = 0 := by
  unfold trap
  have hdiv : 1 ≤ (d1 (u - c) - r) / η := (one_le_div hη).mpr (by linarith)
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma integral_trap (c : ℝ) {r η : ℝ} (hr : 0 ≤ r) (hη : 0 < η) (hrη : r + η ≤ 1 / 2) :
    ∫ u in (0 : ℝ)..1, trap c r η u = 2 * r + η := by
  have hper : Function.Periodic (trap c r η) 1 := trap_periodic c r η
  have hshift : ∫ u in (0 : ℝ)..1, trap c r η u = ∫ u in (c - 1 / 2)..(c + 1 / 2), trap c r η u := by
    have h1 := hper.intervalIntegral_add_eq (0 : ℝ) (c - 1 / 2)
    have h2 : (c - 1 / 2) + 1 = c + 1 / 2 := by ring
    rw [zero_add, h2] at h1
    exact h1
  rw [hshift]
  have hsub : ∫ u in (c - 1 / 2)..(c + 1 / 2), trap c r η u =
      ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ), trap 0 r η v := by
    have hc := intervalIntegral.integral_comp_sub_right (f := fun v => trap 0 r η v)
      (a := c - 1 / 2) (b := c + 1 / 2) c
    have h1 : c - 1 / 2 - c = -1 / 2 := by ring
    have h2 : c + 1 / 2 - c = 1 / 2 := by ring
    have h3 : (fun u => trap 0 r η (u - c)) = trap c r η := by
      ext u; simp [trap]
    rw [h1, h2, h3] at hc
    exact hc
  rw [hsub]
  have heven : ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ), trap 0 r η v =
      2 * ∫ v in (0 : ℝ)..(1 / 2 : ℝ), trap 0 r η v := by
    have hcont : Continuous (trap 0 r η) := trap_continuous 0 r η
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1 / 2) 0) (hcont.intervalIntegrable 0 (1 / 2))]
    have hneg : ∫ v in (-1 / 2 : ℝ)..0, trap 0 r η v = ∫ v in (0 : ℝ)..(1 / 2 : ℝ), trap 0 r η v := by
      have hsym : ∀ v, trap 0 r η (-v) = trap 0 r η v := by
        intro v; simp [trap, d1_neg]
      have hc := intervalIntegral.integral_comp_neg (f := trap 0 r η) (a := (0 : ℝ)) (b := 1 / 2)
      simp only [hsym, neg_zero] at hc
      have hhalf : (-1 / 2 : ℝ) = -(1 / 2) := by ring
      rw [hhalf]
      exact hc.symm
    linarith
  rw [heven]
  have hcont : Continuous (trap 0 r η) := trap_continuous 0 r η
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 r)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) r (r + η))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (r + η))
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (r + η) (1 / 2))
  have hI1 : ∫ v in (0 : ℝ)..r, trap 0 r η v = r := by
    have heq : Set.EqOn (trap 0 r η) (fun _ => (1 : ℝ)) (Set.uIcc 0 r) := by
      intro v hv
      rw [Set.uIcc_of_le hr] at hv
      have hd : d1 (v - 0) = v := by
        rw [sub_zero]; exact d1_eq_of_mem_Icc hv.1 (by linarith [hv.2])
      exact trap_eq_one_of_le hη (by rw [hd]; exact hv.2)
    rw [intervalIntegral.integral_congr heq]
    simp
  have hI2 : ∫ v in r..(r + η), trap 0 r η v = η / 2 := by
    have heq : Set.EqOn (trap 0 r η) (fun v => 1 - (v - r) / η) (Set.uIcc r (r + η)) := by
      intro v hv
      rw [Set.uIcc_of_le (by linarith : r ≤ r + η)] at hv
      have hd : d1 (v - 0) = v := by
        rw [sub_zero]; exact d1_eq_of_mem_Icc (by linarith [hv.1]) (by linarith [hv.2])
      unfold trap
      rw [hd]
      have hle1 : 1 - (v - r) / η ≤ 1 := by
        have : 0 ≤ (v - r) / η := div_nonneg (by linarith [hv.1]) hη.le
        linarith
      have hge0 : 0 ≤ 1 - (v - r) / η := by
        have : (v - r) / η ≤ 1 := (div_le_one hη).mpr (by linarith [hv.2])
        linarith
      rw [min_eq_right hle1, max_eq_right hge0]
    rw [intervalIntegral.integral_congr heq]
    have hcomp := intervalIntegral.integral_comp_sub_right (f := fun w => 1 - w / η)
      (a := r) (b := r + η) r
    have h1 : r - r = 0 := by ring
    have h2 : r + η - r = η := by ring
    rw [h1, h2] at hcomp
    have hdiv_int : IntervalIntegrable (fun x : ℝ => x / η) MeasureTheory.volume 0 η :=
      (continuous_id.div_const η).intervalIntegrable 0 η
    rw [hcomp, intervalIntegral.integral_sub intervalIntegrable_const hdiv_int,
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
    simp only [sub_zero, smul_eq_mul, mul_one, zero_pow two_ne_zero]
    field_simp [hη.ne']
    ring
  have hI3 : ∫ v in (r + η)..(1 / 2 : ℝ), trap 0 r η v = 0 := by
    have heq : Set.EqOn (trap 0 r η) (fun _ => (0 : ℝ)) (Set.uIcc (r + η) (1 / 2)) := by
      intro v hv
      rw [Set.uIcc_of_le hrη] at hv
      have hd : d1 (v - 0) = v := by
        rw [sub_zero]; exact d1_eq_of_mem_Icc (by linarith [hv.1]) hv.2
      exact trap_eq_zero_of_ge hη (by rw [hd]; exact hv.1)
    rw [intervalIntegral.integral_congr heq]
    simp
  linarith

/-- Regularized log-cosine `g_τ(y) = log₁₀ (max |cos (2π y)| τ)`. -/
private def regLog (τ y : ℝ) : ℝ :=
  Real.logb 10 (max |Real.cos (2 * Real.pi * y)| τ)

private lemma regLog_continuous {τ : ℝ} (hτ : 0 < τ) : Continuous (regLog τ) := by
  unfold regLog Real.logb
  refine Continuous.div_const ?_ _
  refine Continuous.log ?_ ?_
  · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs).max continuous_const
  · intro y
    exact (lt_of_lt_of_le hτ (le_max_right _ _)).ne'

private lemma regLog_periodic (τ : ℝ) : Function.Periodic (regLog τ) 1 := by
  intro y
  unfold regLog
  have h : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi]

private lemma regLog_eq_of_ge {τ y : ℝ} (h : τ ≤ |Real.cos (2 * Real.pi * y)|) :
    regLog τ y = Real.logb 10 |Real.cos (2 * Real.pi * y)| := by
  unfold regLog
  rw [max_eq_left h]

/-- Cutoff around the zeros of `cos (2π y)`: `1` when `|cos (2π y)| ≤ τ`, `0` when `≥ 2 τ`. -/
private def chi (τ y : ℝ) : ℝ :=
  max 0 (min 1 (2 - |Real.cos (2 * Real.pi * y)| / τ))

private lemma chi_continuous (τ : ℝ) : Continuous (chi τ) := by
  unfold chi
  exact continuous_const.max (continuous_const.min
    (continuous_const.sub
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs).div_const τ)))

private lemma chi_periodic (τ : ℝ) : Function.Periodic (chi τ) 1 := by
  intro y
  unfold chi
  have h : 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi]

private lemma chi_nonneg (τ y : ℝ) : 0 ≤ chi τ y := le_max_left _ _

private lemma chi_le_one (τ y : ℝ) : chi τ y ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma chi_eq_one_of_le {τ y : ℝ} (hτ : 0 < τ) (h : |Real.cos (2 * Real.pi * y)| ≤ τ) :
    chi τ y = 1 := by
  unfold chi
  have hdiv : |Real.cos (2 * Real.pi * y)| / τ ≤ 1 := (div_le_one hτ).mpr h
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma chi_eq_zero_of_ge {τ y : ℝ} (hτ : 0 < τ) (h : 2 * τ ≤ |Real.cos (2 * Real.pi * y)|) :
    chi τ y = 0 := by
  unfold chi
  have hdiv : 2 ≤ |Real.cos (2 * Real.pi * y)| / τ := (le_div_iff₀ hτ).mpr h
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma abs_cos_two_pi_ge_first {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    4 * |y - 1 / 4| ≤ |Real.cos (2 * Real.pi * y)| := by
  have hcos : Real.cos (2 * Real.pi * y) = Real.sin (2 * Real.pi * (1 / 4 - y)) := by
    have : 2 * Real.pi * (1 / 4 - y) = Real.pi / 2 - 2 * Real.pi * y := by ring
    rw [this, Real.sin_pi_div_two_sub]
  rw [hcos]
  have hz0 : 0 ≤ 2 * Real.pi * |y - 1 / 4| := by positivity
  have hz1 : 2 * Real.pi * |y - 1 / 4| ≤ Real.pi / 2 := by
    have habs : |y - 1 / 4| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin hz0 hz1
  have hsin_eq : Real.sin (2 * Real.pi * |y - 1 / 4|) = |Real.sin (2 * Real.pi * (1 / 4 - y))| := by
    rcases le_total (1 / 4 : ℝ) y with h | h
    · have h1 : |y - 1 / 4| = y - 1 / 4 := abs_of_nonneg (by linarith)
      have h2 : 2 * Real.pi * (1 / 4 - y) = -(2 * Real.pi * (y - 1 / 4)) := by ring
      rw [h1, h2, Real.sin_neg, abs_neg, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    · have h1 : |y - 1 / 4| = 1 / 4 - y := by rw [abs_of_nonpos (by linarith)]; ring
      rw [h1, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [hsin_eq] at hsin
  have h4 : 2 / Real.pi * (2 * Real.pi * |y - 1 / 4|) = 4 * |y - 1 / 4| := by
    field_simp [Real.pi_ne_zero]; ring
  linarith

private lemma abs_cos_two_pi_ge_second {y : ℝ} (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 1) :
    4 * |y - 3 / 4| ≤ |Real.cos (2 * Real.pi * y)| := by
  have hshift : |Real.cos (2 * Real.pi * y)| = |Real.cos (2 * Real.pi * (y - 1 / 2))| := by
    have : 2 * Real.pi * y = 2 * Real.pi * (y - 1 / 2) + Real.pi := by ring
    rw [this, Real.cos_add_pi, abs_neg]
  rw [hshift]
  have h := abs_cos_two_pi_ge_first (y := y - 1 / 2) (by linarith) (by linarith)
  have heq : y - 1 / 2 - 1 / 4 = y - 3 / 4 := by ring
  rwa [heq] at h

private lemma integral_chi_le {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2) :
    ∫ y in (0 : ℝ)..1, chi τ y ≤ 2 * τ := by
  have hcont : Continuous (chi τ) := chi_continuous τ
  set a₁ : ℝ := 1 / 4 - τ / 2 with ha₁
  set b₁ : ℝ := 1 / 4 + τ / 2 with hb₁
  set a₂ : ℝ := 3 / 4 - τ / 2 with ha₂
  set b₂ : ℝ := 3 / 4 + τ / 2 with hb₂
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 a₁)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) a₁ b₁)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 b₁)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) b₁ a₂)
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 a₂)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) a₂ b₂)
  have hs4 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 b₂)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) b₂ 1)
  have hJ1 : ∫ y in (0 : ℝ)..a₁, chi τ y = 0 := by
    have heq : Set.EqOn (chi τ) (fun _ => (0 : ℝ)) (Set.uIcc 0 a₁) := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith [ha₁] : (0 : ℝ) ≤ a₁)] at hy
      apply chi_eq_zero_of_ge hτ
      have hcos := abs_cos_two_pi_ge_first hy.1 (by linarith [hy.2, ha₁])
      have habs : τ / 2 ≤ |y - 1 / 4| := by
        rw [abs_of_nonpos (by linarith [hy.2, ha₁])]; linarith [hy.2, ha₁]
      linarith
    rw [intervalIntegral.integral_congr heq]; simp
  have hJ2 : ∫ y in a₁..b₁, chi τ y ≤ τ := by
    calc ∫ y in a₁..b₁, chi τ y
        ≤ ∫ _y in a₁..b₁, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on (by linarith [ha₁, hb₁])
            (hcont.intervalIntegrable _ _) (intervalIntegrable_const (μ := MeasureTheory.volume))
          intro y _; exact chi_le_one τ y
      _ = τ := by simp [a₁, b₁]
  have hJ3 : ∫ y in b₁..a₂, chi τ y = 0 := by
    have heq : Set.EqOn (chi τ) (fun _ => (0 : ℝ)) (Set.uIcc b₁ a₂) := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith [hb₁, ha₂] : b₁ ≤ a₂)] at hy
      apply chi_eq_zero_of_ge hτ
      rcases le_total y (1 / 2) with hhalf | hhalf
      · have hcos := abs_cos_two_pi_ge_first (by linarith [hy.1, hb₁]) hhalf
        have habs : τ / 2 ≤ |y - 1 / 4| := by
          rw [abs_of_nonneg (by linarith [hy.1, hb₁])]; linarith [hy.1, hb₁]
        linarith
      · have hcos := abs_cos_two_pi_ge_second hhalf (by linarith [hy.2, ha₂])
        have habs : τ / 2 ≤ |y - 3 / 4| := by
          rw [abs_of_nonpos (by linarith [hy.2, ha₂])]; linarith [hy.2, ha₂]
        linarith
    rw [intervalIntegral.integral_congr heq]; simp
  have hJ4 : ∫ y in a₂..b₂, chi τ y ≤ τ := by
    calc ∫ y in a₂..b₂, chi τ y
        ≤ ∫ _y in a₂..b₂, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on (by linarith [ha₂, hb₂])
            (hcont.intervalIntegrable _ _) (intervalIntegrable_const (μ := MeasureTheory.volume))
          intro y _; exact chi_le_one τ y
      _ = τ := by simp [a₂, b₂]
  have hJ5 : ∫ y in b₂..1, chi τ y = 0 := by
    have heq : Set.EqOn (chi τ) (fun _ => (0 : ℝ)) (Set.uIcc b₂ 1) := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith [hb₂] : b₂ ≤ 1)] at hy
      apply chi_eq_zero_of_ge hτ
      have hcos := abs_cos_two_pi_ge_second (by linarith [hy.1, hb₂]) hy.2
      have habs : τ / 2 ≤ |y - 3 / 4| := by
        rw [abs_of_nonneg (by linarith [hy.1, hb₂])]; linarith [hy.1, hb₂]
      linarith
    rw [intervalIntegral.integral_congr heq]; simp
  linarith

private lemma satisfiesBenford_of_rec (s : ℕ → ℤ)
    (h0 : s 0 = 1) (h1 : s 1 = 1) (hrec : ∀ n, s (n + 2) = 2 * s (n + 1) - 3 * s n) :
    ∀ t ∈ Set.Ico (1 : ℝ) 10,
      Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter (fun n =>
            ((s n).natAbs : ℝ) / (10 : ℝ) ^ ((Nat.digits 10 (s n).natAbs).length - 1) ≤ t)).card : ℝ) /
            (N : ℝ))
        atTop
        (nhds (Real.logb 10 t)) := by
  intro t ht
  rcases ht with ⟨ht1, ht10⟩
  have h10 : (1 : ℝ) < 10 := by norm_num
  set u₀ : ℝ := Real.logb 10 t
  have hu0 : 0 ≤ u₀ := Real.logb_nonneg h10 ht1
  have hu1 : u₀ < 1 := by
    have := Real.logb_lt_logb h10 (by linarith : (0 : ℝ) < t) ht10
    rwa [Real.logb_self_eq_one h10] at this
  let P : ℕ → Prop := fun n =>
    ((s n).natAbs : ℝ) / (10 : ℝ) ^ ((Nat.digits 10 (s n).natAbs).length - 1) ≤ t
  have hP_iff : ∀ n : ℕ, P n ↔
      Int.fract ((n : ℝ) * α + Real.logb 10 |Real.cos (2 * Real.pi * ((n : ℝ) * β))|) ≤ u₀ := by
    intro n
    dsimp only [P]
    rw [significand_le_iff (s_ne_zero s h0 h1 hrec n) ht1, logb_natAbs_eq s h0 h1 hrec n]
  let ind : ℕ → ℝ := fun n => if P n then 1 else 0
  have hcard_eq : ∀ N : ℕ,
      (((Finset.range N).filter P).card : ℝ) / (N : ℝ) =
      (∑ n ∈ Finset.range N, ind n) / (N : ℝ) := by
    intro N
    congr 1
    simp only [ind, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hfn_eq :
      (fun N : ℕ =>
        (((Finset.range N).filter (fun n =>
          ((s n).natAbs : ℝ) / (10 : ℝ) ^ ((Nat.digits 10 (s n).natAbs).length - 1) ≤ t)).card : ℝ) /
          (N : ℝ)) =
      fun N : ℕ => (∑ n ∈ Finset.range N, ind n) / (N : ℝ) := funext hcard_eq
  rw [hfn_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper envelope parameters
  set η_hi : ℝ := min (ε / 4) ((1 - u₀) / 2)
  have hη_hi_pos : 0 < η_hi := lt_min (by positivity) (by linarith)
  have hη_hi_le1 : η_hi ≤ ε / 4 := min_le_left _ _
  have hη_hi_le2 : u₀ / 2 + η_hi ≤ 1 / 2 := by
    have : η_hi ≤ (1 - u₀) / 2 := min_le_right _ _
    linarith
  set τ : ℝ := min (ε / 8) (1 / 4)
  have hτ_pos : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ_le1 : τ ≤ ε / 8 := min_le_left _ _
  have hτ_lt : τ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  -- Upper envelope F_hi
  let F_hi : ℝ × ℝ → ℝ := fun p => trap (u₀ / 2) (u₀ / 2) η_hi (p.1 + regLog τ p.2) + chi τ p.2
  have hF_hi_cont : Continuous F_hi :=
    ((trap_continuous _ _ _).comp (continuous_fst.add ((regLog_continuous hτ_pos).comp continuous_snd))).add
      ((chi_continuous τ).comp continuous_snd)
  have hF_hi_per1 : ∀ x y, F_hi (x + 1, y) = F_hi (x, y) := by
    intro x y
    dsimp only [F_hi]
    have h : x + 1 + regLog τ y = (x + regLog τ y) + 1 := by ring
    rw [h, trap_periodic]
  have hF_hi_per2 : ∀ x y, F_hi (x, y + 1) = F_hi (x, y) := by
    intro x y
    dsimp only [F_hi]
    rw [regLog_periodic, chi_periodic]
  have hF_hi_dom : ∀ n : ℕ, ind n ≤ F_hi ((n : ℝ) * α, (n : ℝ) * β) := by
    intro n
    dsimp only [ind, F_hi]
    by_cases hcos : |Real.cos (2 * Real.pi * ((n : ℝ) * β))| ≤ τ
    · rw [chi_eq_one_of_le hτ_pos hcos]
      have htr := trap_nonneg (u₀ / 2) (u₀ / 2) η_hi ((n : ℝ) * α + regLog τ ((n : ℝ) * β))
      split_ifs <;> linarith
    · push Not at hcos
      rw [regLog_eq_of_ge hcos.le]
      have hchi := chi_nonneg τ ((n : ℝ) * β)
      split_ifs with hPn
      · have hfr := (hP_iff n).mp hPn
        have hd := (fract_le_iff_d1_le hu0 hu1 _).mp hfr
        rw [trap_eq_one_of_le hη_hi_pos hd]
        linarith
      · have htr := trap_nonneg (u₀ / 2) (u₀ / 2) η_hi
          ((n : ℝ) * α + Real.logb 10 |Real.cos (2 * Real.pi * ((n : ℝ) * β))|)
        linarith
  have hF_hi_int : ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F_hi (x, y) ≤ u₀ + η_hi + 2 * τ := by
    have hinner : ∀ y : ℝ, (∫ x in (0 : ℝ)..1, F_hi (x, y)) = (u₀ + η_hi) + chi τ y := by
      intro y
      dsimp only [F_hi]
      have htc : Continuous (fun x => trap (u₀ / 2) (u₀ / 2) η_hi (x + regLog τ y)) :=
        (trap_continuous _ _ _).comp (continuous_id.add continuous_const)
      rw [intervalIntegral.integral_add (htc.intervalIntegrable 0 1) intervalIntegrable_const]
      rw [intervalIntegral.integral_comp_add_right (f := trap (u₀ / 2) (u₀ / 2) η_hi) (regLog τ y)]
      have hper := (trap_periodic (u₀ / 2) (u₀ / 2) η_hi).intervalIntegral_add_eq (regLog τ y) 0
      simp only [zero_add] at hper
      have hshift_eq : ∫ x in (0 + regLog τ y)..(1 + regLog τ y), trap (u₀ / 2) (u₀ / 2) η_hi x =
          ∫ x in (0 : ℝ)..1, trap (u₀ / 2) (u₀ / 2) η_hi x := by
        have h0' : 0 + regLog τ y = regLog τ y := zero_add _
        have h1' : 1 + regLog τ y = regLog τ y + 1 := add_comm _ _
        rw [h0', h1']
        exact hper
      rw [hshift_eq, integral_trap (u₀ / 2) (by linarith) hη_hi_pos hη_hi_le2]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_add intervalIntegrable_const ((chi_continuous τ).intervalIntegrable 0 1),
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]
    have hchi_int := integral_chi_le hτ_pos hτ_lt
    linarith
  have hhi_ev : ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.range N, ind n) / (N : ℝ) < u₀ + ε := by
    have ht_hi := Metric.tendsto_atTop.mp (weyl_equidist_2d F_hi hF_hi_cont hF_hi_per1 hF_hi_per2)
      (ε / 4) (by positivity)
    rcases ht_hi with ⟨N₁, hN₁⟩
    filter_upwards [Filter.eventually_ge_atTop (max N₁ 1)] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hN))
    have h1 : (∑ n ∈ Finset.range N, ind n) / (N : ℝ) ≤
        (∑ n ∈ Finset.range N, F_hi ((n : ℝ) * α, (n : ℝ) * β)) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hN_pos.le
      exact Finset.sum_le_sum fun n _ => hF_hi_dom n
    have h2 := hN₁ N (le_trans (le_max_left _ _) hN)
    rw [Real.dist_eq, abs_lt] at h2
    linarith
  -- Lower bound: split on u₀ = 0 vs u₀ > 0
  have hlo_ev : ∀ᶠ N : ℕ in atTop,
      u₀ - ε < (∑ n ∈ Finset.range N, ind n) / (N : ℝ) := by
    rcases hu0.eq_or_lt with hu0_eq | hu0_pos
    · filter_upwards with N
      have hnonneg : 0 ≤ (∑ n ∈ Finset.range N, ind n) / (N : ℝ) := by
        apply div_nonneg _ (Nat.cast_nonneg N)
        exact Finset.sum_nonneg fun n _ => by dsimp only [ind]; split_ifs <;> norm_num
      linarith
    · set η_lo : ℝ := min (ε / 4) (u₀ / 2)
      have hη_lo_pos : 0 < η_lo := lt_min (by positivity) (by linarith)
      have hη_lo_le1 : η_lo ≤ ε / 4 := min_le_left _ _
      have hη_lo_le2 : η_lo ≤ u₀ / 2 := min_le_right _ _
      let F_lo : ℝ × ℝ → ℝ := fun p =>
        trap (u₀ / 2) (u₀ / 2 - η_lo) η_lo (p.1 + regLog τ p.2) - chi τ p.2
      have hF_lo_cont : Continuous F_lo :=
        ((trap_continuous _ _ _).comp (continuous_fst.add ((regLog_continuous hτ_pos).comp continuous_snd))).sub
          ((chi_continuous τ).comp continuous_snd)
      have hF_lo_per1 : ∀ x y, F_lo (x + 1, y) = F_lo (x, y) := by
        intro x y
        dsimp only [F_lo]
        have h : x + 1 + regLog τ y = (x + regLog τ y) + 1 := by ring
        rw [h, trap_periodic]
      have hF_lo_per2 : ∀ x y, F_lo (x, y + 1) = F_lo (x, y) := by
        intro x y
        dsimp only [F_lo]
        rw [regLog_periodic, chi_periodic]
      have hF_lo_dom : ∀ n : ℕ, F_lo ((n : ℝ) * α, (n : ℝ) * β) ≤ ind n := by
        intro n
        dsimp only [ind, F_lo]
        by_cases hcos : |Real.cos (2 * Real.pi * ((n : ℝ) * β))| ≤ τ
        · rw [chi_eq_one_of_le hτ_pos hcos]
          have htr := trap_le_one (u₀ / 2) (u₀ / 2 - η_lo) η_lo ((n : ℝ) * α + regLog τ ((n : ℝ) * β))
          split_ifs <;> linarith
        · push Not at hcos
          rw [regLog_eq_of_ge hcos.le]
          have hchi := chi_nonneg τ ((n : ℝ) * β)
          split_ifs with hPn
          · have htr := trap_le_one (u₀ / 2) (u₀ / 2 - η_lo) η_lo
              ((n : ℝ) * α + Real.logb 10 |Real.cos (2 * Real.pi * ((n : ℝ) * β))|)
            linarith
          · have hnfr : ¬ (Int.fract ((n : ℝ) * α + Real.logb 10 |Real.cos (2 * Real.pi * ((n : ℝ) * β))|) ≤ u₀) :=
              fun h => hPn ((hP_iff n).mpr h)
            have hnd : ¬ (d1 ((n : ℝ) * α + Real.logb 10 |Real.cos (2 * Real.pi * ((n : ℝ) * β))| - u₀ / 2) ≤ u₀ / 2) :=
              fun h => hnfr ((fract_le_iff_d1_le hu0 hu1 _).mpr h)
            push Not at hnd
            rw [trap_eq_zero_of_ge hη_lo_pos (by linarith)]
            linarith
      have hF_lo_int : u₀ - η_lo - 2 * τ ≤ ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F_lo (x, y) := by
        have hinner : ∀ y : ℝ, (∫ x in (0 : ℝ)..1, F_lo (x, y)) = (u₀ - η_lo) - chi τ y := by
          intro y
          dsimp only [F_lo]
          have htc : Continuous (fun x => trap (u₀ / 2) (u₀ / 2 - η_lo) η_lo (x + regLog τ y)) :=
            (trap_continuous _ _ _).comp (continuous_id.add continuous_const)
          rw [intervalIntegral.integral_sub (htc.intervalIntegrable 0 1) intervalIntegrable_const]
          rw [intervalIntegral.integral_comp_add_right (f := trap (u₀ / 2) (u₀ / 2 - η_lo) η_lo) (regLog τ y)]
          have hper := (trap_periodic (u₀ / 2) (u₀ / 2 - η_lo) η_lo).intervalIntegral_add_eq (regLog τ y) 0
          simp only [zero_add] at hper
          have hshift_eq : ∫ x in (0 + regLog τ y)..(1 + regLog τ y),
              trap (u₀ / 2) (u₀ / 2 - η_lo) η_lo x =
              ∫ x in (0 : ℝ)..1, trap (u₀ / 2) (u₀ / 2 - η_lo) η_lo x := by
            have h0' : 0 + regLog τ y = regLog τ y := zero_add _
            have h1' : 1 + regLog τ y = regLog τ y + 1 := add_comm _ _
            rw [h0', h1']
            exact hper
          rw [hshift_eq, integral_trap (u₀ / 2) (by linarith) hη_lo_pos (by linarith)]
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
          ring
        simp_rw [hinner]
        rw [intervalIntegral.integral_sub intervalIntegrable_const ((chi_continuous τ).intervalIntegrable 0 1),
          intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul, one_mul]
        have hchi_int := integral_chi_le hτ_pos hτ_lt
        linarith
      have ht_lo := Metric.tendsto_atTop.mp (weyl_equidist_2d F_lo hF_lo_cont hF_lo_per1 hF_lo_per2)
        (ε / 4) (by positivity)
      rcases ht_lo with ⟨N₂, hN₂⟩
      filter_upwards [Filter.eventually_ge_atTop (max N₂ 1)] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hN))
      have h1 : (∑ n ∈ Finset.range N, F_lo ((n : ℝ) * α, (n : ℝ) * β)) / (N : ℝ) ≤
          (∑ n ∈ Finset.range N, ind n) / (N : ℝ) := by
        apply div_le_div_of_nonneg_right _ hN_pos.le
        exact Finset.sum_le_sum fun n _ => hF_lo_dom n
      have h2 := hN₂ N (le_trans (le_max_left _ _) hN)
      rw [Real.dist_eq, abs_lt] at h2
      linarith
  rcases Filter.eventually_atTop.mp (hhi_ev.and hlo_ev) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨hhi, hlo⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end

end A087455

private abbrev A087455Target : Prop :=
  open scoped Classical in
  letI := Classical.propDecidable;
  let rec a : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * a (n + 1) - 3 * a n
  let significand (x : ℤ) : ℝ := (x.natAbs : ℝ) / 10 ^ ((Nat.digits 10 x.natAbs).length - 1)
  let SatisfiesBenford (s : ℕ → ℤ) : Prop := ∀ t ∈ Set.Ico (1 : ℝ) 10,
    Filter.Tendsto
      (fun N : ℕ =>
        ((Finset.range N).filter (fun n => significand (s n) ≤ t)).card / (N : ℝ))
      Filter.atTop
      (nhds (Real.logb 10 t))
  SatisfiesBenford a

theorem Conjectures.Oeis.A087455 : A087455Target := by
  exact A087455.satisfiesBenford_of_rec A087455Target.a rfl rfl (fun _ => rfl)
