import Mathlib

open MeasureTheory

private lemma f5_strictMono : StrictMono (fun s : ℝ => s + s ^ 5) := by
  have hp : StrictMono (fun s : ℝ => s ^ 5) :=
    (show Odd (5 : ℕ) from ⟨2, by decide⟩).strictMono_pow
  intro a b hab
  exact add_lt_add hab (hp hab)

private lemma f5_surjective : Function.Surjective (fun s : ℝ => s + s ^ 5) := by
  let f : ℝ → ℝ := fun s => s + s ^ 5
  intro z
  have hf_cont : Continuous f := by fun_prop
  by_cases hz : 0 ≤ z
  · have h0 : f 0 ≤ z := by dsimp [f]; linarith
    have hz_le : z ≤ f z := by
      dsimp [f]
      have : 0 ≤ z ^ 5 := pow_nonneg hz 5
      linarith
    have hmem : z ∈ Set.Icc (f 0) (f z) := ⟨h0, hz_le⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hz hf_cont.continuousOn hmem
    exact ⟨s, hs⟩
  · have hz_neg : z ≤ 0 := le_of_not_ge hz
    have hle : f z ≤ z := by
      dsimp [f]
      have : z ^ 5 ≤ 0 := by
        have h1 : 0 ≤ (-z) ^ 5 := pow_nonneg (neg_nonneg.mpr hz_neg) 5
        have h2 : (-z) ^ 5 = - (z ^ 5) := by ring
        linarith
      linarith
    have h0 : z ≤ f 0 := by dsimp [f]; linarith
    have hmem : z ∈ Set.Icc (f z) (f 0) := ⟨hle, h0⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hz_neg hf_cont.continuousOn hmem
    exact ⟨s, hs⟩

private lemma measurable_w5 : Measurable (Function.invFun (fun s : ℝ => s + s ^ 5)) := by
  let f : ℝ → ℝ := fun s => s + s ^ 5
  let w : ℝ → ℝ := Function.invFun f
  have hw_mono : Monotone w := by
    intro a b hab
    have hfa : f (w a) = a := Function.invFun_eq (f5_surjective a)
    have hfb : f (w b) = b := Function.invFun_eq (f5_surjective b)
    exact f5_strictMono.le_iff_le.mp (show f (w a) ≤ f (w b) by rw [hfa, hfb]; exact hab)
  exact hw_mono.measurable

private lemma w5_prop (z : ℝ) (hz0 : 0 ≤ z) (hz3 : z ≤ 3) :
    let y := Function.invFun (fun s : ℝ => s + s ^ 5) z
    y + y ^ 5 = z ∧ 0 ≤ y ∧ y ≤ z ∧ y < 6 / 5 := by
  let f : ℝ → ℝ := fun s => s + s ^ 5
  let y : ℝ := Function.invFun f z
  have hy_eq : f y = z := Function.invFun_eq (f5_surjective z)
  have hy0 : 0 ≤ y := f5_strictMono.le_iff_le.mp (show f 0 ≤ f y by rw [hy_eq]; dsimp [f]; linarith)
  have hyz : y ≤ z := f5_strictMono.le_iff_le.mp (show f y ≤ f z by
    rw [hy_eq]
    dsimp [f]
    have : 0 ≤ z ^ 5 := pow_nonneg hz0 5
    linarith)
  have hy65 : y < 6 / 5 := f5_strictMono.lt_iff_lt.mp (show f y < f (6 / 5) by
    rw [hy_eq]
    dsimp [f]
    norm_num at hz3 ⊢
    linarith)
  exact ⟨hy_eq, hy0, hyz, hy65⟩

private lemma src_pointwise_bounds (vt s : ℝ) (hv0 : 0 ≤ vt) (hv1 : vt ≤ 1)
    (hs0 : 0 ≤ s) (hvs : vt * s ≤ 3) (h1vs : (1 - vt) * s ≤ 12 / 25) :
    let z := vt * s
    let b := if vt = 1 then (3 : ℝ) else min 3 ((12 / 25) * vt / (1 - vt))
    let c := max (-b) (min b z)
    let y := Function.invFun (fun r : ℝ => r + r ^ 5) c
    let val := if vt = 0 then (0 : ℝ) else 5 / vt ^ 2 * (y ^ 3 + 3 * y ^ 2 / (1 + 5 * y ^ 4) * (z - c))
    0 ≤ val ∧ val ≤ 5 * s ∧ val ≤ 6 * s ^ 2 := by
  intro z b c y val
  have hz0 : 0 ≤ z := mul_nonneg hv0 hs0
  have hzb : z ≤ b := by
    dsimp only [b]
    split_ifs with h1
    · exact hvs
    · refine le_min hvs ((le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne hv1 h1))).mpr ?_)
      calc z * (1 - vt) = vt * ((1 - vt) * s) := by dsimp only [z]; ring
        _ ≤ vt * (12 / 25) := mul_le_mul_of_nonneg_left h1vs hv0
        _ = 12 / 25 * vt := by ring
  have hb0 : 0 ≤ b := hz0.trans hzb
  have hc_eq : c = z := by
    dsimp only [c]
    rw [min_eq_right hzb, max_eq_right (le_trans (neg_nonpos.mpr hb0) hz0)]
  have hy_prop : y + y ^ 5 = z ∧ 0 ≤ y ∧ y ≤ z ∧ y < 6 / 5 := by
    simpa [y, hc_eq] using w5_prop z hz0 hvs
  rcases hy_prop with ⟨hy_eq, hy0, hyz, hy65⟩
  have hval_simp : val = if vt = 0 then (0 : ℝ) else 5 / vt ^ 2 * y ^ 3 := by
    dsimp only [val]
    rw [hc_eq, sub_self, mul_zero, add_zero]
  rw [hval_simp]
  split_ifs with hvz
  · refine ⟨le_refl 0, by positivity, by positivity⟩
  · have hv_pos : 0 < vt := lt_of_le_of_ne hv0 (Ne.symm hvz)
    have hnonneg : 0 ≤ 5 / vt ^ 2 * y ^ 3 := by positivity
    have hle5 : 5 / vt ^ 2 * y ^ 3 ≤ 5 * s := by
      by_cases hhalf : vt < 1 / 2
      · have h1m : 1 / 2 < 1 - vt := by linarith
        have hs_lt : s < 24 / 25 := by nlinarith
        have hy3 : y ^ 3 ≤ (vt * s) ^ 3 := pow_le_pow_left₀ hy0 hyz 3
        have hstep : 5 / vt ^ 2 * y ^ 3 ≤ 5 * vt * s ^ 3 := by
          have h5 : 0 ≤ 5 / vt ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hy3 h5
          have hid : 5 / vt ^ 2 * (vt * s) ^ 3 = 5 * vt * s ^ 3 := by field_simp
          linarith
        have hs2 : s ^ 2 ≤ (24 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs_lt.le 2
        have hstep2 : 5 * vt * s ^ 3 = (5 * vt * s ^ 2) * s := by ring
        have hcoeff : 5 * vt * s ^ 2 ≤ 5 := by nlinarith
        nlinarith
      · have hv_ge : 1 / 2 ≤ vt := not_lt.mp hhalf
        have h1y4 : 0 < 1 + y ^ 4 := by positivity
        have hy2_le : y ^ 2 / (1 + y ^ 4) ≤ 1 / 2 := by
          rw [div_le_iff₀ h1y4]
          nlinarith [sq_nonneg (y ^ 2 - 1)]
        have hy3_eq : y ^ 3 = (y ^ 2 / (1 + y ^ 4)) * (y + y ^ 5) := by
          field_simp
        have hy3_le : y ^ 3 ≤ (1 / 2) * (vt * s) := by
          rw [hy3_eq, hy_eq]
          exact mul_le_mul_of_nonneg_right hy2_le hz0
        have hstep : 5 / vt ^ 2 * y ^ 3 ≤ 5 / vt ^ 2 * ((1 / 2) * (vt * s)) :=
          mul_le_mul_of_nonneg_left hy3_le (by positivity)
        have hsimp : 5 / vt ^ 2 * ((1 / 2) * (vt * s)) = (5 / (2 * vt)) * s := by field_simp
        have hdiv : 5 / (2 * vt) ≤ 5 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        nlinarith
    have hle6 : 5 / vt ^ 2 * y ^ 3 ≤ 6 * s ^ 2 := by
      have hy2 : y ^ 2 ≤ (vt * s) ^ 2 := pow_le_pow_left₀ hy0 hyz 2
      have hy3 : y ^ 3 ≤ (6 / 5) * (vt * s) ^ 2 := by
        calc y ^ 3 = y * y ^ 2 := by ring
          _ ≤ (6 / 5) * (vt * s) ^ 2 := mul_le_mul hy65.le hy2 (sq_nonneg y) (by norm_num)
      have hstep : 5 / vt ^ 2 * y ^ 3 ≤ 5 / vt ^ 2 * ((6 / 5) * (vt * s) ^ 2) :=
        mul_le_mul_of_nonneg_left hy3 (by positivity)
      have hid : 5 / vt ^ 2 * ((6 / 5) * (vt * s) ^ 2) = 6 * s ^ 2 := by field_simp
      linarith
    exact ⟨hnonneg, hle5, hle6⟩

private lemma interval_integral_cos_nat_mul (k : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ)) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hcomp := intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hkne (a := (0 : ℝ)) (b := Real.pi)
    have hcos_int : (∫ x in (0 : ℝ)..((k : ℝ) * Real.pi), Real.cos x) =
        Real.sin ((k : ℝ) * Real.pi) - Real.sin 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sin x)
        (Continuous.intervalIntegrable Real.continuous_cos _ _)
    rw [hcomp, mul_zero, hcos_int, Real.sin_nat_mul_pi, Real.sin_zero, sub_zero,
      smul_zero]
    simp [hk]

private lemma interval_integral_sin_mul_sin (l m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin (((l : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ)) =
      if l = m then Real.pi / 2 else 0 := by
  wlog hml : m ≤ l
  · have hlm : l ≤ m := le_of_not_ge hml
    have hcomm : (fun θ : ℝ => Real.sin (((l : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ)) =
        (fun θ : ℝ => Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((l : ℝ) + 1) * θ)) := by
      ext θ; ring
    rw [hcomm, this m l hlm]
    simp [eq_comm]
  have hid : ∀ θ : ℝ, Real.sin (((l : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ) =
      (Real.cos ((((l - m : ℕ) : ℝ) * θ)) - Real.cos ((((l + m + 2 : ℕ) : ℝ) * θ))) / 2 := by
    intro θ
    have hsub : (((l - m : ℕ) : ℝ) * θ) = ((l : ℝ) + 1) * θ - ((m : ℝ) + 1) * θ := by
      rw [Nat.cast_sub hml]; ring
    have hadd : (((l + m + 2 : ℕ) : ℝ) * θ) = ((l : ℝ) + 1) * θ + ((m : ℝ) + 1) * θ := by
      push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hid, intervalIntegral.integral_div]
  have hi1 : IntervalIntegrable (fun θ => Real.cos (((l - m : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
  have hi2 : IntervalIntegrable (fun θ => Real.cos (((l + m + 2 : ℕ) : ℝ) * θ)) volume 0 Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
  rw [intervalIntegral.integral_sub hi1 hi2, interval_integral_cos_nat_mul (l - m),
    interval_integral_cos_nat_mul (l + m + 2)]
  have hne : l + m + 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  by_cases hlm : l = m
  · simp [hlm]
  · have hsub_ne : l - m ≠ 0 := by omega
    simp [hlm, hsub_ne]

private lemma chebyshev_U_cos_mul_sin (l : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos θ) * Real.sin θ =
      Real.sin (((l : ℝ) + 1) * θ) := by
  induction l using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [Polynomial.Chebyshev.U_zero]
    · rw [show ((0 + 1 : ℕ) : ℤ) = 1 by rfl, Polynomial.Chebyshev.U_one]
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      rw [show (↑(0 + 1 : ℕ) + (1 : ℝ)) * θ = 2 * θ by norm_num, Real.sin_two_mul]
      ring
    · have hrec : Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (k : ℤ) := by
        simp [Nat.cast_add, Polynomial.Chebyshev.U_add_two]
      rw [hrec]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hlin : (2 * Real.cos θ * (Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval (Real.cos θ) -
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ)) * Real.sin θ =
          2 * Real.cos θ * ((Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval (Real.cos θ) * Real.sin θ) -
          ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ) := by ring
      rw [hlin, ih1, ih0]
      have ha : (((k + 2 : ℕ) : ℝ) + 1) * θ = (((k + 1 : ℕ) : ℝ) + 1) * θ + θ := by push_cast; ring
      have hb : ((k : ℝ) + 1) * θ = (((k + 1 : ℕ) : ℝ) + 1) * θ - θ := by push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring

private lemma abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * Real.sin θ := by
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  induction n with
  | zero => simp
  | succ k ih =>
    have harg : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
    rw [harg, Real.sin_add]
    have h1 := abs_add_le (Real.sin ((k : ℝ) * θ) * Real.cos θ) (Real.cos ((k : ℝ) * θ) * Real.sin θ)
    have h2 : |Real.sin ((k : ℝ) * θ) * Real.cos θ| ≤ (k : ℝ) * Real.sin θ := by
      rw [abs_mul]
      calc |Real.sin ((k : ℝ) * θ)| * |Real.cos θ|
          ≤ ((k : ℝ) * Real.sin θ) * 1 := mul_le_mul ih (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
        _ = (k : ℝ) * Real.sin θ := mul_one _
    have h3 : |Real.cos ((k : ℝ) * θ) * Real.sin θ| ≤ Real.sin θ := by
      rw [abs_mul, abs_of_nonneg hsin_nn]
      calc |Real.cos ((k : ℝ) * θ)| * Real.sin θ
          ≤ 1 * Real.sin θ := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hsin_nn
        _ = Real.sin θ := one_mul _
    push_cast
    linarith

private lemma chebyshev_U_eval_one (l : ℕ) :
    (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval 1 = (l : ℝ) + 1 := by
  induction l using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [Polynomial.Chebyshev.U_zero]
    · simp [Polynomial.Chebyshev.U_one]; norm_num
    · have hrec : Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (k : ℤ) := by
        simp [Nat.cast_add, Polynomial.Chebyshev.U_add_two]
      rw [hrec]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, mul_one]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      ring

private lemma chebyshev_U_eval_neg_one (l : ℕ) :
    (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (-1) = (-1 : ℝ) ^ l * ((l : ℝ) + 1) := by
  induction l using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [Polynomial.Chebyshev.U_zero]
    · simp [Polynomial.Chebyshev.U_one]; ring
    · have hrec : Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (k : ℤ) := by
        simp [Nat.cast_add, Polynomial.Chebyshev.U_add_two]
      rw [hrec]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      ring

private lemma chebyshev_U_bound (l : ℕ) (x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    |(Polynomial.Chebyshev.U ℝ (l : ℤ)).eval x| ≤ (l : ℝ) + 1 := by
  by_cases h1 : x = 1
  · rw [h1, chebyshev_U_eval_one, abs_of_nonneg (by positivity)]
  · by_cases hm1 : x = -1
    · rw [hm1, chebyshev_U_eval_neg_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity)]
    · have hlt1 : x < 1 := lt_of_le_of_ne hx2 h1
      have hgt_m1 : -1 < x := lt_of_le_of_ne hx1 (Ne.symm hm1)
      let θ : ℝ := Real.arccos x
      have hθ_pos : 0 < θ := Real.arccos_pos.mpr hlt1
      have hθ_lt_pi : θ < Real.pi := Real.arccos_lt_pi.mpr hgt_m1
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
      have hcos : Real.cos θ = x := Real.cos_arccos hx1 hx2
      have hmul : |(Polynomial.Chebyshev.U ℝ (l : ℤ)).eval x| * Real.sin θ ≤ ((l : ℝ) + 1) * Real.sin θ := by
        calc |(Polynomial.Chebyshev.U ℝ (l : ℤ)).eval x| * Real.sin θ
            = |(Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos θ) * Real.sin θ| := by
              rw [hcos, abs_mul, abs_of_pos hsin_pos]
          _ = |Real.sin (((l : ℝ) + 1) * θ)| := by rw [chebyshev_U_cos_mul_sin]
          _ ≤ ((l : ℝ) + 1) * Real.sin θ := by
              have := abs_sin_nat_mul_le (l + 1) θ hθ_pos.le hθ_lt_pi.le
              simpa [Nat.cast_add, Nat.cast_one] using this
      exact le_of_mul_le_mul_right hmul hsin_pos

private lemma chebyshev_U_deg_lead (l : ℕ) :
    (Polynomial.Chebyshev.U ℝ (l : ℤ)).natDegree = l ∧
      (Polynomial.Chebyshev.U ℝ (l : ℤ)).leadingCoeff = (2 : ℝ) ^ l := by
  induction l using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [Polynomial.Chebyshev.U_zero]
    · have h1U : Polynomial.Chebyshev.U ℝ ((1 : ℕ) : ℤ) = Polynomial.C 2 * Polynomial.X ^ 1 := by
        rw [show ((1 : ℕ) : ℤ) = 1 by rfl, Polynomial.Chebyshev.U_one, pow_one,
          ← map_ofNat (Polynomial.C : ℝ →+* Polynomial ℝ) 2]
      rw [h1U, Polynomial.natDegree_C_mul_X_pow 1 2 (by norm_num),
        Polynomial.leadingCoeff_C_mul_X_pow]
      norm_num
    · have hrec : Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.U ℝ (k : ℤ) := by
        simp [Nat.cast_add, Polynomial.Chebyshev.U_add_two]
      obtain ⟨hd1, hl1⟩ := ih (k + 1) (by omega)
      obtain ⟨hd0, hl0⟩ := ih k (by omega)
      have h2X : (2 * Polynomial.X : Polynomial ℝ) = Polynomial.C 2 * Polynomial.X ^ 1 := by
        rw [pow_one, ← map_ofNat (Polynomial.C : ℝ →+* Polynomial ℝ) 2]
      have h2X_deg : (2 * Polynomial.X : Polynomial ℝ).natDegree = 1 := by
        rw [h2X, Polynomial.natDegree_C_mul_X_pow 1 2 (by norm_num)]
      have h2X_lead : (2 * Polynomial.X : Polynomial ℝ).leadingCoeff = 2 := by
        rw [h2X, Polynomial.leadingCoeff_C_mul_X_pow]
      have hne1 : Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) ≠ 0 := by
        intro hz; rw [hz, Polynomial.leadingCoeff_zero] at hl1; exact (pow_ne_zero (k + 1) (by norm_num)) hl1.symm
      have hne2X : (2 * Polynomial.X : Polynomial ℝ) ≠ 0 := by
        intro hz; rw [hz, Polynomial.leadingCoeff_zero] at h2X_lead; norm_num at h2X_lead
      have hmul_deg : (2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_mul hne2X hne1, h2X_deg, hd1]
        omega
      have hmul_lead : (2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).leadingCoeff = (2 : ℝ) ^ (k + 2) := by
        rw [Polynomial.leadingCoeff_mul, h2X_lead, hl1]
        ring
      have hlt : (Polynomial.Chebyshev.U ℝ (k : ℤ)).natDegree <
          (2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).natDegree := by
        rw [hd0, hmul_deg]; omega
      rw [hrec]
      have hdeg_eq : (2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.U ℝ (k : ℤ)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hmul_deg]
      refine ⟨hdeg_eq, ?_⟩
      rw [Polynomial.leadingCoeff, hdeg_eq, Polynomial.coeff_sub,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Polynomial.Chebyshev.U ℝ (k : ℤ)).natDegree < k + 2),
        sub_zero]
      conv_lhs => rw [← hmul_deg, ← Polynomial.leadingCoeff, hmul_lead]

private lemma poly_in_chebyshev_U_span (P : Polynomial ℝ) :
    ∃ a : ℕ → ℝ, P = ∑ l ∈ Finset.range (P.natDegree + 1), Polynomial.C (a l) * Polynomial.Chebyshev.U ℝ (l : ℤ) := by
  have hmain : ∀ d : ℕ, ∀ Q : Polynomial ℝ, Q.natDegree ≤ d →
      ∃ a : ℕ → ℝ, Q = ∑ l ∈ Finset.range (d + 1), Polynomial.C (a l) * Polynomial.Chebyshev.U ℝ (l : ℤ) := by
    intro d
    induction d with
    | zero =>
      intro Q hQ
      have hdeg0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hQ
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      refine ⟨fun _ => Q.coeff 0, ?_⟩
      simp [Polynomial.Chebyshev.U_zero]
    | succ k ih =>
      intro Q hQ
      by_cases hlt : Q.natDegree ≤ k
      · obtain ⟨a, ha⟩ := ih Q hlt
        let a' : ℕ → ℝ := fun l => if l ≤ k then a l else 0
        refine ⟨a', ?_⟩
        rw [Finset.sum_range_succ]
        have hdrop : Polynomial.C (a' (k + 1)) * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ) = 0 := by
          simp [a']
        rw [hdrop, add_zero, ha]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        simp [a', hlk]
      · have hdeg : Q.natDegree = k + 1 := by omega
        obtain ⟨hudeg, hulead⟩ := chebyshev_U_deg_lead (k + 1)
        let c0 : ℝ := Q.leadingCoeff / (2 : ℝ) ^ (k + 1)
        let R : Polynomial ℝ := Q - Polynomial.C c0 * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)
        have hc0_ne : c0 ≠ 0 := by
          apply div_ne_zero
          · exact Polynomial.leadingCoeff_ne_zero.mpr (by intro hz; rw [hz, Polynomial.natDegree_zero] at hdeg; omega)
          · exact pow_ne_zero (k + 1) (by norm_num)
        have hterm_deg : (Polynomial.C c0 * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).natDegree = k + 1 := by
          rw [Polynomial.natDegree_C_mul hc0_ne, hudeg]
        have hterm_lead : (Polynomial.C c0 * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).leadingCoeff = Q.leadingCoeff := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hulead]
          dsimp only [c0]
          field_simp
        have hR_deg_lt : R.natDegree ≤ k := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
          have hm1 : k + 1 ≤ m := hm
          dsimp only [R]
          rw [Polynomial.coeff_sub]
          by_cases hmeq : m = k + 1
          · subst hmeq
            have hQc : Q.coeff (k + 1) = Q.leadingCoeff := by rw [← hdeg]; rfl
            have hUc : (Polynomial.C c0 * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).coeff (k + 1) =
                (Polynomial.C c0 * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).leadingCoeff := by
              rw [Polynomial.leadingCoeff, hterm_deg]
            rw [hQc, hUc, hterm_lead, sub_self]
          · have hm_gt : k + 1 < m := by omega
            have hQ0 : Q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hU0 : (Polynomial.C c0 * Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).coeff m = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hQ0, hU0, sub_zero]
        obtain ⟨a, ha⟩ := ih R hR_deg_lt
        let a' : ℕ → ℝ := fun l => if l ≤ k then a l else c0
        refine ⟨a', ?_⟩
        rw [Finset.sum_range_succ]
        have hsum_k : (∑ l ∈ Finset.range (k + 1), Polynomial.C (a' l) * Polynomial.Chebyshev.U ℝ (l : ℤ)) = R := by
          rw [ha]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          simp [a', hlk]
        have hlast : a' (k + 1) = c0 := by simp [a']
        rw [hsum_k, hlast]
        dsimp only [R]
        ring
  exact hmain P.natDegree P (le_refl _)

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ℕ) (f : ℕ → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert k s hks ih =>
    have hf' : ∀ i ∈ s, Continuous (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun a => ∑ i ∈ insert k s, f i a) = fun a => f k a + ∑ i ∈ s, f i a := by
      ext a; rw [Finset.sum_insert hks]
    rw [heq]
    exact (hf k (Finset.mem_insert_self k s)).add (ih hf')

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    have hf' : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun a => ∑ i ∈ insert k s, f i a) = fun a => f k a + ∑ i ∈ s, f i a := by
      ext a; rw [Finset.sum_insert hks]
    rw [heq]
    exact (hf k (Finset.mem_insert_self k s)).add (ih hf')

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    have hf' : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun a => ∑ i ∈ insert k s, f i a) = fun a => f k a + ∑ i ∈ s, f i a := by
      ext a; rw [Finset.sum_insert hks]
    rw [heq, integral_add (hf k (Finset.mem_insert_self k s)) (integrable_sum_finset s f hf'),
      ih hf', Finset.sum_insert hks]

theorem Conjectures.Tfc.Q4PositiveConstantMode : (by
    classical
    exact
    let I := Set.Icc (-1 : ℝ) 1;
    let Field := ContinuousMap I ℝ;
    let μ := ((MeasureTheory.volume : MeasureTheory.Measure ℝ).comap (Subtype.val : I → ℝ)).withDensity
      (fun t => ENNReal.ofReal ((2/Real.pi)*Real.sqrt (1-(t.val)^2)));
    let v := fun t : I => (1+t.val)/2;
    let U := fun (l : ℕ) (t : I) => (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval t.val;
    let cf := fun (W : I → ℝ) (l : ℕ) => ∫ t, W t*U l t ∂μ;
    let w := Function.invFun (fun s : ℝ => s+s^5);
    let src := fun (t : I) (s : ℝ) =>
      let z := v t*s;
      let b := if v t = 1 then 3 else min 3 ((12/25)*v t/(1-v t));
      let c := max (-b) (min b z);
      let y := w c;
      if v t = 0 then 0 else 5/(v t)^2*(y^3+3*y^2/(1+5*y^4)*(z-c));
    let ns := fun (W : Field) t => src t (W t);
    let graph := fun (k : ℕ) (c : Fin k → ℝ) (W : Field) =>
      (∀ i : Fin k, cf W i = c i) ∧ (∀ j : ℕ, k ≤ j → ((j:ℝ)+1)*cf W j = cf (ns W) j);
    let field := fun (k : ℕ) (c : Fin k → ℝ) => Classical.epsilon (graph k c);
    let residual := fun (k : ℕ) (c : Fin k → ℝ) (i : Fin k) =>
      cf (ns (field k c)) i/((i:ℝ)+1)-c i;
    ∀ W : Field, W ≠ 0 →
      (∀ t : I, 0 ≤ W t ∧ v t*W t ≤ 3 ∧ (1-v t)*W t ≤ 12/25) →
      (∀ l : ℕ, ((l:ℝ)+1)*cf W l = cf (ns W) l) →
      7/1000 < cf W 0) := by
  classical
  intro I Field μ v U cf w src ns graph field _residual W hW_ne hW_bdd hW_eq
  let ρ : ℝ → ℝ := fun x => (2 / Real.pi) * Real.sqrt (1 - x ^ 2)
  have hρ_nonneg : ∀ x : ℝ, 0 ≤ ρ x := fun x => by
    dsimp only [ρ]
    positivity
  have hρ_le : ∀ x : ℝ, ρ x ≤ 2 / Real.pi := fun x => by
    dsimp only [ρ]
    have hsq : Real.sqrt (1 - x ^ 2) ≤ 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      linarith [sq_nonneg x]
    exact mul_le_of_le_one_right (by positivity) hsq
  have hρ_cont : Continuous ρ := by dsimp only [ρ]; fun_prop
  have hcomap_univ : ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) Set.univ = 2 := by
    have h1 := MeasureTheory.Measure.comap_apply (Subtype.val : I → ℝ) Subtype.coe_injective
      (fun s hs => measurableSet_Icc.subtype_image hs) volume MeasurableSet.univ
    simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq] at h1
    rw [h1, Real.volume_Icc]
    norm_num
  have hμ_finite : IsFiniteMeasure μ := by
    constructor
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ]
    have hle : (∫⁻ a : I in Set.univ, ENNReal.ofReal (ρ a.val) ∂((volume : Measure ℝ).comap Subtype.val)) ≤
        ∫⁻ _ : I in Set.univ, ENNReal.ofReal (2 / Real.pi) ∂((volume : Measure ℝ).comap Subtype.val) := by
      refine setLIntegral_mono_ae' MeasurableSet.univ (Filter.Eventually.of_forall fun a _ => ?_)
      exact ENNReal.ofReal_le_ofReal (hρ_le a.val)
    refine lt_of_le_of_lt hle ?_
    rw [setLIntegral_const, hcomap_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)
  have h_mu_integral_eq : ∀ G : I → ℝ, (∫ t : I, G t ∂μ) =
      ∫ x in (-1 : ℝ)..1, ρ x * (if hx : x ∈ I then G ⟨x, hx⟩ else 0) := by
    intro G
    let ρnn : I → NNReal := fun t => Real.toNNReal (ρ t.val)
    have hρnn_meas : Measurable ρnn := (hρ_cont.comp continuous_subtype_val).measurable.real_toNNReal
    have hμ_eq : μ = ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)).withDensity (fun t => (ρnn t : ENNReal)) := by
      dsimp only [μ, ρnn]
      have hfn : (fun t : I => ENNReal.ofReal (ρ t.val)) = fun t : I => (ρnn t : ENNReal) :=
        funext fun t => by dsimp only [ρnn]; rfl
      rw [hfn]
    rw [hμ_eq, ← setIntegral_univ (μ := ((volume : Measure ℝ).comap Subtype.val).withDensity _),
      setIntegral_withDensity_eq_setIntegral_smul hρnn_meas G MeasurableSet.univ,
      setIntegral_univ]
    let extG : ℝ → ℝ := fun x => ρ x * (if hx : x ∈ I then G ⟨x, hx⟩ else 0)
    have hsmul : (fun t : I => ρnn t • G t) = fun t : I => extG t.val := by
      ext t
      dsimp only [ρnn, extG]
      rw [NNReal.smul_def, Real.coe_toNNReal _ (hρ_nonneg t.val), smul_eq_mul]
      simp [t.2]
    rw [hsmul, integral_subtype_comap measurableSet_Icc extG]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h_mu_cont_eq : ∀ F : ℝ → ℝ, ContinuousOn F I → (∫ t : I, F t.val ∂μ) =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, F (Real.cos θ) * Real.sin θ ^ 2 := by
    intro F hF
    rw [h_mu_integral_eq (fun t => F t.val)]
    have hcongr : ∫ x in (-1 : ℝ)..1, ρ x * (if hx : x ∈ I then F (⟨x, hx⟩ : I).val else 0) =
        ∫ x in (-1 : ℝ)..1, ρ x * F x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      have hxI : x ∈ I := by
        rw [Set.uIcc_of_le (by norm_num)] at hx
        exact hx
      simp [hxI]
    rw [hcongr]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt Real.cos (-Real.sin θ) θ :=
      fun θ _ => Real.hasDerivAt_cos θ
    have hcont_deriv : ContinuousOn (fun θ : ℝ => -Real.sin θ) (Set.uIcc 0 Real.pi) :=
      (continuous_neg.comp Real.continuous_sin).continuousOn
    have hcont_g : ContinuousOn (fun x => ρ x * F x) (Real.cos '' Set.uIcc 0 Real.pi) := by
      refine ContinuousOn.mono (hρ_cont.continuousOn.mul hF) ?_
      rintro _ ⟨θ, _, rfl⟩
      exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_deriv hcont_g
    rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at hsub
    dsimp only [Function.comp_apply] at hsub
    have hneg : ∫ θ in (0 : ℝ)..Real.pi, (fun x => ρ x * F x) (Real.cos θ) * (-Real.sin θ) =
        -(∫ θ in (0 : ℝ)..Real.pi, ρ (Real.cos θ) * F (Real.cos θ) * Real.sin θ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      ring
    rw [hneg] at hsub
    have hint_eq : ∫ x in (-1 : ℝ)..1, ρ x * F x =
        ∫ θ in (0 : ℝ)..Real.pi, ρ (Real.cos θ) * F (Real.cos θ) * Real.sin θ := by linarith
    rw [hint_eq]
    have htrig : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        ρ (Real.cos θ) * F (Real.cos θ) * Real.sin θ =
          (2 / Real.pi) * (F (Real.cos θ) * Real.sin θ ^ 2) := by
      intro θ hθ
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
      dsimp only [ρ]
      have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [hsq, Real.sqrt_sq hsin_nn]
      ring
    rw [intervalIntegral.integral_congr htrig, intervalIntegral.integral_const_mul]
  have hU_ortho : ∀ l m : ℕ, (∫ t : I, U l t * U m t ∂μ) = if l = m then 1 else 0 := by
    intro l m
    let Flm : ℝ → ℝ := fun x => (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval x *
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x
    have hFlm_cont : ContinuousOn Flm I := by
      dsimp only [Flm]
      exact (Polynomial.continuous _).continuousOn.mul (Polynomial.continuous _).continuousOn
    have h1 := h_mu_cont_eq Flm hFlm_cont
    have h2 : (∫ t : I, U l t * U m t ∂μ) = ∫ t : I, Flm t.val ∂μ := rfl
    rw [h2, h1]
    have htrig : ∀ θ : ℝ, Flm (Real.cos θ) * Real.sin θ ^ 2 =
        Real.sin (((l : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ) := by
      intro θ
      dsimp only [Flm]
      calc (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos θ) *
            (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ) * Real.sin θ ^ 2
          = ((Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos θ) * Real.sin θ) *
            ((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos θ) * Real.sin θ) := by ring
        _ = Real.sin (((l : ℝ) + 1) * θ) * Real.sin (((m : ℝ) + 1) * θ) := by
            rw [chebyshev_U_cos_mul_sin l θ, chebyshev_U_cos_mul_sin m θ]
    simp_rw [htrig, interval_integral_sin_mul_sin l m]
    split_ifs with hlm
    · field_simp [Real.pi_ne_zero]
    · simp
  have hU0_eq_one : ∀ t : I, U 0 t = 1 := fun t => by
    dsimp only [U]
    simp [Polynomial.Chebyshev.U_zero]
  have h_mu_one : (∫ _ : I, (1 : ℝ) ∂μ) = 1 := by
    have h0 := hU_ortho 0 0
    simp only [hU0_eq_one, mul_one] at h0
    exact h0
  have hU_cont : ∀ l : ℕ, Continuous (U l) := fun l => by
    dsimp only [U]
    exact (Polynomial.continuous _).comp continuous_subtype_val
  have hU_bdd : ∀ (l : ℕ) (t : I), |U l t| ≤ (l : ℝ) + 1 := fun l t =>
    chebyshev_U_bound l t.val t.2.1 t.2.2
  have h_int_of_bdd_meas : ∀ (f : I → ℝ) (B : ℝ), AEStronglyMeasurable f μ → (∀ t : I, |f t| ≤ B) →
      Integrable f μ ∧ Integrable (fun t => f t ^ 2) μ := by
    intro f B hf_meas hfB
    have h1 : Integrable f μ :=
      Integrable.of_bound hf_meas B (Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hfB t)
    have h2 : Integrable (fun t => f t ^ 2) μ :=
      Integrable.of_bound (hf_meas.pow 2) (B ^ 2) (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_sq]
        exact sq_le_sq' (by linarith [abs_le.mp (hfB t)]) (abs_le.mp (hfB t)).2)
    exact ⟨h1, h2⟩
  have h_finite_bessel : ∀ (f : I → ℝ) (B : ℝ) (M : ℕ), AEStronglyMeasurable f μ → (∀ t : I, |f t| ≤ B) →
      ∑ l ∈ Finset.range M, (cf f l) ^ 2 ≤ ∫ t, f t ^ 2 ∂μ := by
    intro f B M hf_meas hfB
    obtain ⟨hf_int, hf2_int⟩ := h_int_of_bdd_meas f B hf_meas hfB
    let S : I → ℝ := fun t => ∑ l ∈ Finset.range M, cf f l * U l t
    have hS_cont : Continuous S := continuous_sum_finset (Finset.range M)
      (fun l t => cf f l * U l t) fun l _ => continuous_const.mul (hU_cont l)
    have hS_bdd : ∃ BS : ℝ, ∀ t : I, |S t| ≤ BS := by
      refine ⟨∑ l ∈ Finset.range M, |cf f l| * ((l : ℝ) + 1), fun t => ?_⟩
      dsimp only [S]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hU_bdd l t) (abs_nonneg _)
    rcases hS_bdd with ⟨BS, hBS⟩
    obtain ⟨hS_int, hS2_int⟩ := h_int_of_bdd_meas S BS hS_cont.aestronglyMeasurable hBS
    have hfU_int : ∀ l : ℕ, Integrable (fun t => f t * U l t) μ := fun l => by
      refine (h_int_of_bdd_meas (fun t => f t * U l t) (B * ((l : ℝ) + 1))
        (hf_meas.mul (hU_cont l).aestronglyMeasurable) fun t => ?_).1
      rw [abs_mul]
      exact mul_le_mul (hfB t) (hU_bdd l t) (abs_nonneg _) (le_trans (abs_nonneg (f t)) (hfB t))
    have hUU_int : ∀ l m : ℕ, Integrable (fun t => U l t * U m t) μ := fun l m => by
      refine (h_int_of_bdd_meas (fun t => U l t * U m t) (((l : ℝ) + 1) * ((m : ℝ) + 1))
        ((hU_cont l).mul (hU_cont m)).aestronglyMeasurable fun t => ?_).1
      rw [abs_mul]
      exact mul_le_mul (hU_bdd l t) (hU_bdd m t) (abs_nonneg _) (by positivity)
    have hfS_int : Integrable (fun t => f t * S t) μ := by
      have hsum : (fun t => f t * S t) = fun t => ∑ l ∈ Finset.range M, cf f l * (f t * U l t) := by
        ext t; dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsum]
      exact integrable_sum_finset _ _ fun l _ => (hfU_int l).const_mul _
    have h_fS_eq : (∫ t, f t * S t ∂μ) = ∑ l ∈ Finset.range M, (cf f l) ^ 2 := by
      have hsum : (fun t => f t * S t) = fun t => ∑ l ∈ Finset.range M, cf f l * (f t * U l t) := by
        ext t; dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsum, integral_sum_finset _ _ fun l _ => (hfU_int l).const_mul _]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul]
      dsimp only [cf]
      ring
    have h_S2_eq : (∫ t, S t ^ 2 ∂μ) = ∑ l ∈ Finset.range M, (cf f l) ^ 2 := by
      have hsum : (fun t => S t ^ 2) = fun t => ∑ l ∈ Finset.range M, ∑ m ∈ Finset.range M,
          (cf f l * cf f m) * (U l t * U m t) := by
        ext t
        dsimp only [S]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsum, integral_sum_finset _ _ fun l _ =>
        integrable_sum_finset _ _ fun m _ => (hUU_int l m).const_mul _]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [integral_sum_finset _ _ fun m _ => (hUU_int l m).const_mul _]
      have hrow : (∑ m ∈ Finset.range M, ∫ t, (cf f l * cf f m) * (U l t * U m t) ∂μ) = (cf f l) ^ 2 := by
        have hterm : ∀ m ∈ Finset.range M,
            (∫ t, (cf f l * cf f m) * (U l t * U m t) ∂μ) = if l = m then (cf f l) ^ 2 else 0 := by
          intro m _
          rw [integral_const_mul, hU_ortho l m]
          split_ifs with hlm
          · subst hlm; ring
          · ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h => absurd hl h)]
      exact hrow
    have hdiff_nn : 0 ≤ ∫ t, (f t - S t) ^ 2 ∂μ :=
      integral_nonneg fun t => sq_nonneg _
    have hdiff_eq : ∀ t, (f t - S t) ^ 2 = (f t ^ 2 - 2 * (f t * S t)) + S t ^ 2 := fun t => by ring
    simp_rw [hdiff_eq] at hdiff_nn
    have hf_sub_int : Integrable (fun t => f t ^ 2 - 2 * (f t * S t)) μ :=
      hf2_int.sub (hfS_int.const_mul 2)
    have h_int_split1 : (∫ t, (f t ^ 2 - 2 * (f t * S t)) + S t ^ 2 ∂μ) =
        (∫ t, f t ^ 2 - 2 * (f t * S t) ∂μ) + (∫ t, S t ^ 2 ∂μ) :=
      integral_add hf_sub_int hS2_int
    have h_int_split2 : (∫ t, f t ^ 2 - 2 * (f t * S t) ∂μ) =
        (∫ t, f t ^ 2 ∂μ) - (∫ t, 2 * (f t * S t) ∂μ) :=
      integral_sub hf2_int (hfS_int.const_mul 2)
    rw [h_int_split1, h_int_split2, integral_const_mul, h_fS_eq, h_S2_eq] at hdiff_nn
    linarith
  have hW_nonneg : ∀ t : I, 0 ≤ W t := fun t => (hW_bdd t).1
  have hW_max : ∃ BW : ℝ, ∀ t : I, |W t| ≤ BW := by
    have hne : (Set.univ : Set I).Nonempty := ⟨⟨0, by norm_num, by norm_num⟩, Set.mem_univ _⟩
    obtain ⟨t0, _, ht0⟩ := IsCompact.exists_isMaxOn isCompact_univ hne W.continuous.continuousOn
    refine ⟨|W t0|, fun t => ?_⟩
    rw [abs_of_nonneg (hW_nonneg t), abs_of_nonneg (hW_nonneg t0)]
    exact ht0 (Set.mem_univ t)
  rcases hW_max with ⟨BW, hBW⟩
  have hns_bdd : ∀ t : I, 0 ≤ ns W t ∧ ns W t ≤ 5 * W t ∧ ns W t ≤ 6 * W t ^ 2 := by
    intro t
    have hv0 : 0 ≤ v t := by dsimp only [v]; linarith [t.2.1]
    have hv1 : v t ≤ 1 := by dsimp only [v]; linarith [t.2.2]
    exact src_pointwise_bounds (v t) (W t) hv0 hv1 (hW_bdd t).1 (hW_bdd t).2.1 (hW_bdd t).2.2
  have hns_meas : Measurable (ns W) := by
    have hv_meas : Measurable v := by dsimp only [v]; fun_prop
    have hW_meas : Measurable (W : I → ℝ) := W.continuous.measurable
    let zf : I → ℝ := fun t => v t * W t
    let bf : I → ℝ := fun t => if v t = 1 then 3 else min 3 ((12 / 25) * v t / (1 - v t))
    let cf_fn : I → ℝ := fun t => max (-bf t) (min (bf t) (zf t))
    have hzf_meas : Measurable zf := hv_meas.mul hW_meas
    have hbf_meas : Measurable bf := by
      dsimp only [bf]
      refine Measurable.ite (hv_meas (MeasurableSet.singleton 1)) measurable_const ?_
      exact measurable_const.min ((measurable_const.mul hv_meas).div (measurable_const.sub hv_meas))
    have hcf_meas : Measurable cf_fn := hbf_meas.neg.max (hbf_meas.min hzf_meas)
    have hy_meas : Measurable (fun t => w (cf_fn t)) := measurable_w5.comp hcf_meas
    dsimp only [ns, src]
    refine Measurable.ite (hv_meas (MeasurableSet.singleton 0)) measurable_const ?_
    refine (measurable_const.div (hv_meas.pow_const 2)).mul ?_
    refine (hy_meas.pow_const 3).add ?_
    refine ((measurable_const.mul (hy_meas.pow_const 2)).div
      (measurable_const.add (measurable_const.mul (hy_meas.pow_const 4)))).mul (hzf_meas.sub hcf_meas)
  have hns_abs_bdd : ∀ t : I, |ns W t| ≤ 5 * BW := fun t => by
    rw [abs_of_nonneg (hns_bdd t).1]
    have hW_le : W t ≤ BW := (abs_le.mp (hBW t)).2
    linarith [(hns_bdd t).2.1]
  have hW_pos_cf0 : 0 < cf W 0 := by
    have h_ex : ∃ t0 : I, 0 < W t0 := by
      by_contra hnone
      apply hW_ne
      ext t
      have h0 : ¬ 0 < W t := fun hlt => hnone ⟨t, hlt⟩
      exact le_antisymm (not_lt.mp h0) (hW_nonneg t)
    rcases h_ex with ⟨t0, ht0⟩
    have h_ex_int : ∃ t1 : I, -1 < t1.val ∧ t1.val < 1 ∧ 0 < W t1 := by
      have h_open : IsOpen {t : I | 0 < W t} := isOpen_lt continuous_const W.continuous
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp h_open t0 ht0
      let x1 : ℝ := if t0.val = -1 then -1 + min (r / 2) (1 / 2)
        else if t0.val = 1 then 1 - min (r / 2) (1 / 2)
        else t0.val
      have hx1_I : x1 ∈ I := by
        dsimp only [x1]
        split_ifs
        · exact ⟨by linarith [lt_min (half_pos hr_pos) (by norm_num : (0 : ℝ) < 1 / 2)],
            by linarith [min_le_right (r / 2) (1 / 2)]⟩
        · exact ⟨by linarith [min_le_right (r / 2) (1 / 2)],
            by linarith [lt_min (half_pos hr_pos) (by norm_num : (0 : ℝ) < 1 / 2)]⟩
        · exact t0.2
      have hx1_gt : -1 < x1 := by
        dsimp only [x1]
        split_ifs with h1 h2
        · linarith [lt_min (half_pos hr_pos) (by norm_num : (0 : ℝ) < 1 / 2)]
        · linarith [min_le_right (r / 2) (1 / 2)]
        · exact lt_of_le_of_ne t0.2.1 (Ne.symm h1)
      have hx1_lt : x1 < 1 := by
        dsimp only [x1]
        split_ifs with h1 h2
        · linarith [min_le_right (r / 2) (1 / 2)]
        · linarith [lt_min (half_pos hr_pos) (by norm_num : (0 : ℝ) < 1 / 2)]
        · exact lt_of_le_of_ne t0.2.2 h2
      refine ⟨⟨x1, hx1_I⟩, hx1_gt, hx1_lt, hr_sub ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      dsimp only [x1]
      split_ifs with h1 h2
      · rw [h1, abs_lt]
        have hm1 : 0 < min (r / 2) (1 / 2) := lt_min (half_pos hr_pos) (by norm_num)
        have hm2 : min (r / 2) (1 / 2) ≤ r / 2 := min_le_left _ _
        constructor <;> linarith
      · rw [h2, abs_lt]
        have hm1 : 0 < min (r / 2) (1 / 2) := lt_min (half_pos hr_pos) (by norm_num)
        have hm2 : min (r / 2) (1 / 2) ≤ r / 2 := min_le_left _ _
        constructor <;> linarith
      · simp [hr_pos]
    rcases h_ex_int with ⟨t1, ht1_gt, ht1_lt, ht1_pos⟩
    let Wext : ℝ → ℝ := fun x =>
      W ⟨max (-1) (min 1 x), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
    have hWext_cont : Continuous Wext := by
      dsimp only [Wext]
      refine W.continuous.comp (Continuous.subtype_mk ?_ _)
      fun_prop
    have hWext_eq : ∀ t : I, W t = Wext t.val := fun t => by
      dsimp only [Wext]
      congr 1
      apply Subtype.ext
      dsimp only
      rw [min_eq_right t.2.2, max_eq_right t.2.1]
    have h_cf0_eq : cf W 0 = ∫ t : I, Wext t.val ∂μ := by
      dsimp only [cf]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [hU0_eq_one, mul_one, hWext_eq]
    rw [h_cf0_eq, h_mu_cont_eq Wext hWext_cont.continuousOn]
    let gθ : ℝ → ℝ := fun θ => Wext (Real.cos θ) * Real.sin θ ^ 2
    have hgθ_cont : ContinuousOn gθ (Set.Icc 0 Real.pi) :=
      ((hWext_cont.comp Real.continuous_cos).mul (Real.continuous_sin.pow 2)).continuousOn
    have hgθ_nn : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, 0 ≤ gθ θ := fun θ _ => by
      dsimp only [gθ]
      have hmem : max (-1) (min 1 (Real.cos θ)) ∈ I :=
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      exact mul_nonneg (hW_nonneg ⟨_, hmem⟩) (sq_nonneg _)
    let θ1 : ℝ := Real.arccos t1.val
    have hθ1_mem : θ1 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hθ1_pos : 0 < gθ θ1 := by
      dsimp only [gθ, θ1]
      rw [Real.cos_arccos t1.2.1 t1.2.2, ← hWext_eq t1]
      have hsin_pos : 0 < Real.sin (Real.arccos t1.val) :=
        Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr ht1_lt) (Real.arccos_lt_pi.mpr ht1_gt)
      exact mul_pos ht1_pos (sq_pos_of_pos hsin_pos)
    have hint_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, gθ θ :=
      intervalIntegral.integral_pos Real.pi_pos hgθ_cont hgθ_nn ⟨θ1, hθ1_mem, hθ1_pos⟩
    exact mul_pos (by positivity) hint_pos
  have hcf_ns0_eq : cf (ns W) 0 = cf W 0 := by
    have h := (hW_eq 0).symm
    simpa using h
  have hBW_nonneg : 0 ≤ BW := (abs_nonneg _).trans (hBW ⟨0, by norm_num, by norm_num⟩)
  have h_mode_bdd : ∀ l : ℕ, |cf W l| ≤ cf W 0 := by
    intro l
    have hl_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    have h_eq : ((l : ℝ) + 1) * |cf W l| = |cf (ns W) l| := by
      rw [← abs_of_pos hl_pos, ← abs_mul, hW_eq l]
    have h_int_nsU : Integrable (fun t : I => ns W t * U l t) μ := by
      refine (h_int_of_bdd_meas (fun t => ns W t * U l t) ((5 * BW) * ((l : ℝ) + 1))
        (hns_meas.aestronglyMeasurable.mul (hU_cont l).aestronglyMeasurable) fun t => ?_).1
      rw [abs_mul]
      exact mul_le_mul (hns_abs_bdd t) (hU_bdd l t) (abs_nonneg _) (by positivity)
    have h_int_ns_const : Integrable (fun t : I => ns W t * ((l : ℝ) + 1)) μ := by
      refine (h_int_of_bdd_meas (fun t => ns W t * ((l : ℝ) + 1)) ((5 * BW) * ((l : ℝ) + 1))
        (hns_meas.aestronglyMeasurable.mul aestronglyMeasurable_const) fun t => ?_).1
      rw [abs_mul, abs_of_pos hl_pos]
      exact mul_le_mul_of_nonneg_right (hns_abs_bdd t) hl_pos.le
    have h_le_int : |cf (ns W) l| ≤ ((l : ℝ) + 1) * cf W 0 := by
      calc |cf (ns W) l| = |∫ t, ns W t * U l t ∂μ| := rfl
        _ ≤ ∫ t, ‖ns W t * U l t‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ t, ns W t * ((l : ℝ) + 1) ∂μ := by
            refine integral_mono h_int_nsU.norm h_int_ns_const fun t => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hns_bdd t).1]
            exact mul_le_mul_of_nonneg_left (hU_bdd l t) (hns_bdd t).1
        _ = ((l : ℝ) + 1) * cf (ns W) 0 := by
            rw [integral_mul_const]
            have h0 : cf (ns W) 0 = ∫ t, ns W t ∂μ := by
              dsimp only [cf]; simp only [hU0_eq_one, mul_one]
            rw [h0]; ring
        _ = ((l : ℝ) + 1) * cf W 0 := by rw [hcf_ns0_eq]
    rw [← h_eq] at h_le_int
    exact le_of_mul_le_mul_left h_le_int hl_pos
  have h_bessel_ns : ∀ M : ℕ, ∑ l ∈ Finset.range M, (cf (ns W) l) ^ 2 ≤ ∫ t, ns W t ^ 2 ∂μ :=
    fun M => h_finite_bessel (ns W) (5 * BW) M hns_meas.aestronglyMeasurable hns_abs_bdd
  obtain ⟨hW_int, hW2_int⟩ := h_int_of_bdd_meas W BW W.continuous.aestronglyMeasurable hBW
  obtain ⟨hns_int, hns2_int⟩ := h_int_of_bdd_meas (ns W) (5 * BW) hns_meas.aestronglyMeasurable hns_abs_bdd
  have h_weierstrass : ∀ ε : ℝ, 0 < ε →
      ∃ M : ℕ, 5 ≤ M ∧ (∫ t, W t ^ 2 ∂μ) - ε ^ 2 ≤ ∑ l ∈ Finset.range M, (cf W l) ^ 2 := by
    intro ε hε
    have h_top : (W : Field) ∈ ((polynomialFunctions I).topologicalClosure : Set Field) := by
      rw [polynomialFunctions_closure_eq_top (-1 : ℝ) 1]
      trivial
    have h_closure : (W : Field) ∈ closure (polynomialFunctions I : Set Field) := h_top
    obtain ⟨Pmap, hPmap_mem, hdist⟩ := Metric.mem_closure_iff.mp h_closure ε hε
    change Pmap ∈ (polynomialFunctions I : Set Field) at hPmap_mem
    rw [polynomialFunctions_coe] at hPmap_mem
    rcases hPmap_mem with ⟨P, rfl⟩
    obtain ⟨a0, ha0⟩ := poly_in_chebyshev_U_span P
    let M : ℕ := max 5 (P.natDegree + 1)
    let a : ℕ → ℝ := fun l => if l ≤ P.natDegree then a0 l else 0
    let Qfn : I → ℝ := fun t => ∑ l ∈ Finset.range M, a l * U l t
    have hQ_eq : ∀ t : I, Qfn t = (Polynomial.toContinuousMapOnAlgHom I P) t := by
      intro t
      dsimp only [Qfn, Polynomial.toContinuousMapOnAlgHom_apply, Polynomial.toContinuousMapOn_apply]
      have h_split : ∑ l ∈ Finset.range M, a l * U l t =
          ∑ l ∈ Finset.range (P.natDegree + 1), a0 l * U l t := by
        have hsub : Finset.range (P.natDegree + 1) ⊆ Finset.range M :=
          Finset.range_mono (le_max_right 5 _)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun l hl => ?_
          have hl_le : l ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          simp [a, hl_le]
        · intro l hl hnot
          have hl_gt : P.natDegree < l := by
            rw [Finset.mem_range] at hnot
            omega
          simp [a, not_le.mpr hl_gt]
      rw [h_split]
      conv_rhs => rw [ha0]
      change (∑ l ∈ Finset.range (P.natDegree + 1), a0 l * U l t) =
        (Polynomial.evalRingHom t.val) (∑ l ∈ Finset.range (P.natDegree + 1),
          Polynomial.C (a0 l) * Polynomial.Chebyshev.U ℝ (l : ℤ))
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [U]
    have hWQ_bdd : ∀ t : I, |W t - Qfn t| ≤ ε := fun t => by
      rw [hQ_eq t]
      have hle : dist (W t) ((Polynomial.toContinuousMapOnAlgHom I P) t) ≤
          dist W (Polynomial.toContinuousMapOnAlgHom I P) := by
        rw [dist_eq_norm, dist_eq_norm]
        exact ContinuousMap.norm_coe_le_norm (W - Polynomial.toContinuousMapOnAlgHom I P) t
      rw [Real.dist_eq] at hle
      exact hle.trans hdist.le
    have hQ_cont : Continuous Qfn := continuous_sum_finset (Finset.range M)
      (fun l t => a l * U l t) fun l _ => continuous_const.mul (hU_cont l)
    have hQ_bdd : ∃ BQ : ℝ, ∀ t : I, |Qfn t| ≤ BQ := by
      refine ⟨∑ l ∈ Finset.range M, |a l| * ((l : ℝ) + 1), fun t => ?_⟩
      dsimp only [Qfn]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hU_bdd l t) (abs_nonneg _)
    rcases hQ_bdd with ⟨BQ, hBQ⟩
    obtain ⟨hQ_int, hQ2_int⟩ := h_int_of_bdd_meas Qfn BQ hQ_cont.aestronglyMeasurable hBQ
    have hWQ_int : Integrable (fun t => (W t - Qfn t) ^ 2) μ := by
      refine (h_int_of_bdd_meas (fun t => W t - Qfn t) ε
        (W.continuous.aestronglyMeasurable.sub hQ_cont.aestronglyMeasurable) hWQ_bdd).2
    have h_int_le_eps2 : (∫ t, (W t - Qfn t) ^ 2 ∂μ) ≤ ε ^ 2 := by
      have hε_int : Integrable (fun _ : I => ε ^ 2) μ := integrable_const _
      have h1 : (∫ _ : I, ε ^ 2 ∂μ) = ∫ _ : I, ε ^ 2 * (1 : ℝ) ∂μ := by simp_rw [mul_one]
      calc ∫ t, (W t - Qfn t) ^ 2 ∂μ
          ≤ ∫ _ : I, ε ^ 2 ∂μ := by
            refine integral_mono hWQ_int hε_int fun t => ?_
            exact sq_le_sq' (by linarith [abs_le.mp (hWQ_bdd t)]) (abs_le.mp (hWQ_bdd t)).2
        _ = ε ^ 2 := by rw [h1, integral_const_mul, h_mu_one, mul_one]
    have hWU_int : ∀ l : ℕ, Integrable (fun t => W t * U l t) μ := fun l => by
      refine (h_int_of_bdd_meas (fun t => W t * U l t) (BW * ((l : ℝ) + 1))
        (W.continuous.aestronglyMeasurable.mul (hU_cont l).aestronglyMeasurable) fun t => ?_).1
      rw [abs_mul]
      exact mul_le_mul (hBW t) (hU_bdd l t) (abs_nonneg _) (by positivity)
    have hUU_int : ∀ l m : ℕ, Integrable (fun t => U l t * U m t) μ := fun l m => by
      refine (h_int_of_bdd_meas (fun t => U l t * U m t) (((l : ℝ) + 1) * ((m : ℝ) + 1))
        ((hU_cont l).mul (hU_cont m)).aestronglyMeasurable fun t => ?_).1
      rw [abs_mul]
      exact mul_le_mul (hU_bdd l t) (hU_bdd m t) (abs_nonneg _) (by positivity)
    have hWQ_cross_int : Integrable (fun t => W t * Qfn t) μ := by
      have hsum : (fun t => W t * Qfn t) = fun t => ∑ l ∈ Finset.range M, a l * (W t * U l t) := by
        ext t; dsimp only [Qfn]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsum]
      exact integrable_sum_finset _ _ fun l _ => (hWU_int l).const_mul _
    have h_cross_eq : (∫ t, W t * Qfn t ∂μ) = ∑ l ∈ Finset.range M, a l * cf W l := by
      have hsum : (fun t => W t * Qfn t) = fun t => ∑ l ∈ Finset.range M, a l * (W t * U l t) := by
        ext t; dsimp only [Qfn]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsum, integral_sum_finset _ _ fun l _ => (hWU_int l).const_mul _]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul]
    have h_Q2_eq : (∫ t, Qfn t ^ 2 ∂μ) = ∑ l ∈ Finset.range M, (a l) ^ 2 := by
      have hsum : (fun t => Qfn t ^ 2) = fun t => ∑ l ∈ Finset.range M, ∑ m ∈ Finset.range M,
          (a l * a m) * (U l t * U m t) := by
        ext t; dsimp only [Qfn]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsum, integral_sum_finset _ _ fun l _ =>
        integrable_sum_finset _ _ fun m _ => (hUU_int l m).const_mul _]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [integral_sum_finset _ _ fun m _ => (hUU_int l m).const_mul _]
      have hterm : ∀ m ∈ Finset.range M,
          (∫ t, (a l * a m) * (U l t * U m t) ∂μ) = if l = m then (a l) ^ 2 else 0 := by
        intro m _
        rw [integral_const_mul, hU_ortho l m]
        split_ifs with hlm
        · subst hlm; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h => absurd hl h)]
    have h_exp : (∫ t, (W t - Qfn t) ^ 2 ∂μ) =
        (∫ t, W t ^ 2 ∂μ) - ∑ l ∈ Finset.range M, (cf W l) ^ 2 +
          ∑ l ∈ Finset.range M, (cf W l - a l) ^ 2 := by
      have hsub : ∀ t : I, (W t - Qfn t) ^ 2 = (W t ^ 2 - 2 * (W t * Qfn t)) + Qfn t ^ 2 := fun t => by ring
      simp_rw [hsub]
      have hW_sub_int : Integrable (fun t => W t ^ 2 - 2 * (W t * Qfn t)) μ :=
        hW2_int.sub (hWQ_cross_int.const_mul 2)
      have h_int_split1 : (∫ t, (W t ^ 2 - 2 * (W t * Qfn t)) + Qfn t ^ 2 ∂μ) =
          (∫ t, W t ^ 2 - 2 * (W t * Qfn t) ∂μ) + (∫ t, Qfn t ^ 2 ∂μ) :=
        integral_add hW_sub_int hQ2_int
      have h_int_split2 : (∫ t, W t ^ 2 - 2 * (W t * Qfn t) ∂μ) =
          (∫ t, W t ^ 2 ∂μ) - (∫ t, 2 * (W t * Qfn t) ∂μ) :=
        integral_sub hW2_int (hWQ_cross_int.const_mul 2)
      rw [h_int_split1, h_int_split2, integral_const_mul, h_cross_eq, h_Q2_eq]
      have h_id : ∑ l ∈ Finset.range M, (cf W l - a l) ^ 2 =
          ∑ l ∈ Finset.range M, (cf W l) ^ 2 - 2 * ∑ l ∈ Finset.range M, a l * cf W l +
            ∑ l ∈ Finset.range M, (a l) ^ 2 := by
        have h1 : ∑ l ∈ Finset.range M, (cf W l - a l) ^ 2 =
            ∑ l ∈ Finset.range M, ((cf W l) ^ 2 - 2 * (a l * cf W l) + (a l) ^ 2) :=
          Finset.sum_congr rfl fun l _ => by ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have h_sq_nn : 0 ≤ ∑ l ∈ Finset.range M, (cf W l - a l) ^ 2 :=
      Finset.sum_nonneg fun l _ => sq_nonneg _
    refine ⟨M, le_max_left 5 _, ?_⟩
    linarith
  have h_ns2_le_25W2 : (∫ t, ns W t ^ 2 ∂μ) ≤ 25 * (∫ t, W t ^ 2 ∂μ) := by
    calc ∫ t, ns W t ^ 2 ∂μ
        ≤ ∫ t, (5 * W t) ^ 2 ∂μ := by
          refine integral_mono hns2_int (hW2_int.const_mul 25 |>.congr (Filter.Eventually.of_forall fun t => by ring)) fun t => ?_
          exact pow_le_pow_left₀ (hns_bdd t).1 (hns_bdd t).2.1 2
      _ = 25 * ∫ t, W t ^ 2 ∂μ := by
          have h25 : (fun t : I => (5 * W t) ^ 2) = fun t => 25 * W t ^ 2 := by ext t; ring
          rw [h25, integral_const_mul]
  have h_mode_ub : ∀ M : ℕ, 5 ≤ M →
      ∑ l ∈ Finset.range M, (cf W l) ^ 2 ≤ 5 * (cf W 0) ^ 2 + (25 / 36 : ℝ) * (∫ t, W t ^ 2 ∂μ) := by
    intro M hM5
    have hsplit : ∑ l ∈ Finset.range M, (cf W l) ^ 2 =
        (∑ l ∈ Finset.range 5, (cf W l) ^ 2) + ∑ l ∈ Finset.Ico 5 M, (cf W l) ^ 2 := by
      rw [← Finset.sum_range_add_sum_Ico _ hM5]
    have hhead : ∑ l ∈ Finset.range 5, (cf W l) ^ 2 ≤ 5 * (cf W 0) ^ 2 := by
      calc ∑ l ∈ Finset.range 5, (cf W l) ^ 2
          ≤ ∑ _ ∈ Finset.range 5, (cf W 0) ^ 2 := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [← sq_abs (cf W l), ← sq_abs (cf W 0)]
            exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (h_mode_bdd l) (le_abs_self _)) 2
        _ = 5 * (cf W 0) ^ 2 := by simp
    have htail : ∑ l ∈ Finset.Ico 5 M, (cf W l) ^ 2 ≤ (1 / 36 : ℝ) * ∑ l ∈ Finset.range M, (cf (ns W) l) ^ 2 := by
      have hterm : ∀ l ∈ Finset.Ico 5 M, (cf W l) ^ 2 ≤ (1 / 36 : ℝ) * (cf (ns W) l) ^ 2 := by
        intro l hl
        have hl5 : 5 ≤ l := (Finset.mem_Ico.mp hl).1
        have hden : (6 : ℝ) ≤ (l : ℝ) + 1 := by
          have : (5 : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hl5
          linarith
        have hcf_eq : cf W l = cf (ns W) l / ((l : ℝ) + 1) := by
          have h := hW_eq l
          have hlpos : (l : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hlpos] at h ⊢
          linarith
        rw [hcf_eq, div_pow]
        have hsq36 : (36 : ℝ) ≤ ((l : ℝ) + 1) ^ 2 := by nlinarith
        have hinv : 1 / ((l : ℝ) + 1) ^ 2 ≤ 1 / 36 :=
          one_div_le_one_div_of_le (by norm_num) hsq36
        calc (cf (ns W) l) ^ 2 / ((l : ℝ) + 1) ^ 2
            = (1 / ((l : ℝ) + 1) ^ 2) * (cf (ns W) l) ^ 2 := by ring
          _ ≤ (1 / 36) * (cf (ns W) l) ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
      calc ∑ l ∈ Finset.Ico 5 M, (cf W l) ^ 2
          ≤ ∑ l ∈ Finset.Ico 5 M, (1 / 36 : ℝ) * (cf (ns W) l) ^ 2 := Finset.sum_le_sum hterm
        _ = (1 / 36 : ℝ) * ∑ l ∈ Finset.Ico 5 M, (cf (ns W) l) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ (1 / 36 : ℝ) * ∑ l ∈ Finset.range M, (cf (ns W) l) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2)
              (fun _ _ _ => sq_nonneg _)
    have hbes := h_bessel_ns M
    nlinarith
  have hW2_le : (11 / 36 : ℝ) * (∫ t, W t ^ 2 ∂μ) ≤ 5 * (cf W 0) ^ 2 := by
    by_contra hbad
    have hgap : 0 < (11 / 36 : ℝ) * (∫ t, W t ^ 2 ∂μ) - 5 * (cf W 0) ^ 2 := by linarith
    obtain ⟨ε, hε_pos, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ^ 2 < (11 / 36 : ℝ) * (∫ t, W t ^ 2 ∂μ) - 5 * (cf W 0) ^ 2 := by
      set δ := (11 / 36 : ℝ) * (∫ t, W t ^ 2 ∂μ) - 5 * (cf W 0) ^ 2
      have hδ_pos : 0 < δ := hgap
      refine ⟨min (δ / 2) (1 / 2), lt_min (by linarith) (by norm_num), ?_⟩
      have hle1 : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
      have hle2 : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hnn : 0 ≤ min (δ / 2) (1 / 2) := le_min (by linarith) (by norm_num)
      nlinarith
    obtain ⟨M, hM5, hMw⟩ := h_weierstrass ε hε_pos
    have hMu := h_mode_ub M hM5
    linarith
  have h_cf0_le_6W2 : cf W 0 ≤ 6 * (∫ t, W t ^ 2 ∂μ) := by
    rw [← hcf_ns0_eq]
    have h0 : cf (ns W) 0 = ∫ t, ns W t ∂μ := by
      dsimp only [cf]; simp only [hU0_eq_one, mul_one]
    rw [h0]
    calc ∫ t, ns W t ∂μ
        ≤ ∫ t, 6 * W t ^ 2 ∂μ := integral_mono hns_int (hW2_int.const_mul 6) fun t => (hns_bdd t).2.2
      _ = 6 * ∫ t, W t ^ 2 ∂μ := integral_const_mul 6 _
  nlinarith
