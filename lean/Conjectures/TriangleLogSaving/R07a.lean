import Mathlib

open Set

lemma r07aMono (K a b : ℝ) (Θ : ℝ → ℝ) (hK : 10 ≤ K)
    (hC : ContDiff ℝ 2 Θ)
    (hB : ∀ x ∈ Icc a b, (1/2 : ℝ)*Real.log K ≤ deriv Θ x) :
    StrictMonoOn Θ (Icc a b) := by
  have hlog : 0 < Real.log K := Real.log_pos (by linarith)
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hC.continuous.continuousOn
  intro x hx
  have hb := hB x (interior_subset hx)
  linarith

lemma r07aRoot (a b v : ℝ) (Θ : ℝ → ℝ) (hab : a < b)
    (hc : Continuous Θ) (hm : StrictMonoOn Θ (Icc a b))
    (hv : Θ a ≤ v ∧ v ≤ Θ b) : ∃! x : ℝ, x ∈ Icc a b ∧ Θ x = v := by
  obtain ⟨x, hx, hval⟩ := intermediate_value_Icc hab.le hc.continuousOn hv
  refine ⟨x, ⟨hx, hval⟩, ?_⟩
  intro y hy
  exact hm.injOn hy.1 hx (hy.2.trans hval.symm)

lemma r07aTaylor (K a b x y : ℝ) (Θ : ℝ → ℝ)
    (_hK : 0 < K) (hxy : x < y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hC : ContDiff ℝ 2 Θ)
    (hB : ∀ z ∈ Icc a b, |deriv (deriv Θ) z| ≤ 1/K) :
    |Θ y - Θ x - deriv Θ x*(y-x)| ≤ (y-x)^2/(2*K) := by
  have hne : x ≠ y := ne_of_lt hxy
  obtain ⟨z, hz, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Θ) (n := 1) hne hC.contDiffOn
  have hinterval : uIcc x y = Icc x y := uIcc_of_le hxy.le
  have hpoly : taylorWithinEval Θ 1 (uIcc x y) x y = Θ x + deriv Θ x*(y-x) := by
    rw [show (1:ℕ)=0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (hC.contDiffAt.of_le (by norm_num)) (left_mem_uIcc), iteratedDeriv_one]
    simp only [Nat.cast_zero, Nat.factorial_zero, mul_one, zero_add, inv_one,
      Nat.cast_one, pow_one, smul_eq_mul]
    ring
  have hzi : z ∈ Icc a b := by
    rw [uIoo_of_lt hxy] at hz
    exact ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
  rw [hpoly] at ht
  have hderiv2 : iteratedDeriv (1+1) Θ z = deriv (deriv Θ) z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hderiv2] at ht
  have ht' : Θ y - Θ x - deriv Θ x*(y-x) = deriv (deriv Θ) z * (y-x)^2/2 := by
    norm_num at ht
    linarith
  rw [ht', abs_div, abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
  norm_num
  calc
    _ ≤ (1/K)*(y-x)^2/2 := by gcongr; exact hB z hzi
    _ = _ := by ring

lemma r07aError (K d Δ : ℝ) (hK : 0 < K) (hl : 0 < Real.log K)
    (hd : (1/2 : ℝ)*Real.log K ≤ d) (hΔ : 0 ≤ Δ)
    (hup : Δ ≤ 2*Real.pi/Real.log K)
    (ht : |Real.pi - d*Δ| ≤ Δ^2/(2*K)) :
    |Δ-Real.pi/d| ≤ 4*Real.pi^2/(K*(Real.log K)^3) := by
  have hdp : 0 < d := by linarith
  have hden : K*Real.log K ≤ 2*K*d := by
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hd)]
  have he : Δ-Real.pi/d = -(Real.pi-d*Δ)/d := by field_simp; ring
  have hsq : Δ^2 ≤ (2*Real.pi/Real.log K)^2 := by
    simpa only [pow_two] using mul_le_mul hup hup hΔ (by positivity)
  rw [he, abs_div, abs_neg, abs_of_pos hdp]
  calc
    _ ≤ (Δ^2/(2*K))/d := div_le_div_of_nonneg_right ht hdp.le
    _ = Δ^2/(2*K*d) := by field_simp
    _ ≤ Δ^2/(K*Real.log K) :=
      div_le_div_of_nonneg_left (sq_nonneg Δ) (by positivity) hden
    _ ≤ (2*Real.pi/Real.log K)^2/(K*Real.log K) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    _ = _ := by field_simp; ring


theorem Conjectures.TriangleLogSaving.R07a : (∀ (K a b : ℝ) (Θ : ℝ → ℝ),
  10 ≤ K → a < b →
  ContDiff ℝ 2 Θ →
  (∀ x ∈ Set.Icc a b,
    (1 / 2 : ℝ) * Real.log K ≤ deriv Θ x ∧
    deriv Θ x ≤ Real.log K + 2 ∧
    |deriv (deriv Θ) x| ≤ 1 / K) →
  StrictMonoOn Θ (Set.Icc a b) ∧
  ∀ k : ℤ,
    Θ a ≤ Real.pi / 2 + Real.pi * (k : ℝ) →
    Real.pi / 2 + Real.pi * ((k + 1 : ℤ) : ℝ) ≤ Θ b →
    ∃! τ0 : ℝ, τ0 ∈ Set.Icc a b ∧ Θ τ0 = Real.pi / 2 + Real.pi * (k : ℝ) ∧
    ∃! τ1 : ℝ, τ1 ∈ Set.Icc a b ∧ Θ τ1 = Real.pi / 2 + Real.pi * ((k + 1 : ℤ) : ℝ) ∧
      Real.cos (Θ τ0) = 0 ∧
      deriv (fun x : ℝ => Real.cos (Θ x)) τ0 ≠ 0 ∧
      Real.pi / (Real.log K + 2) ≤ τ1 - τ0 ∧
      τ1 - τ0 ≤ 2 * Real.pi / Real.log K ∧
      |(τ1 - τ0) - Real.pi / deriv Θ τ0| ≤ 4 * Real.pi ^ 2 / (K * (Real.log K) ^ 3)) := by
  intro K a b Θ hK hab hC hB
  have hKpos : 0 < K := by linarith
  have hlog : 0 < Real.log K := Real.log_pos (by linarith)
  have hmono : StrictMonoOn Θ (Set.Icc a b) :=
    r07aMono K a b Θ hK hC (fun x hx => (hB x hx).1)
  refine ⟨hmono, ?_⟩
  intro k hka hkb
  let v0 : ℝ := Real.pi/2 + Real.pi*(k : ℝ)
  let v1 : ℝ := Real.pi/2 + Real.pi*((k+1 : ℤ) : ℝ)
  have hgap : v1-v0 = Real.pi := by dsimp only [v0,v1]; push_cast; ring
  have h01 : v0 < v1 := by linarith [Real.pi_pos]
  obtain ⟨x, ⟨hx,hxv⟩, hxu⟩ := r07aRoot a b v0 Θ hab hC.continuous hmono
    ⟨hka, h01.le.trans hkb⟩
  obtain ⟨y, ⟨hy,hyv⟩, hyu⟩ := r07aRoot a b v1 Θ hab hC.continuous hmono
    ⟨hka.trans h01.le, hkb⟩
  have hxy : x < y := by
    by_contra hh
    have hle := hmono.monotoneOn hy hx (le_of_not_gt hh)
    rw [hxv,hyv] at hle
    linarith
  have hphase : Θ y - Θ x = Real.pi := by rw [hxv,hyv]; exact hgap
  have hd0 : 0 < deriv Θ x := by linarith [(hB x hx).1]
  have hcos : Real.cos (Θ x) = 0 := by
    rw [hxv]
    dsimp only [v0]
    rw [mul_comm Real.pi (k : ℝ), Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  have hsin : Real.sin (Θ x) ≠ 0 := by
    rw [hxv]
    dsimp only [v0]
    rw [mul_comm Real.pi (k : ℝ), Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
    exact zpow_ne_zero k (by norm_num)
  have hderiv : deriv (fun t : ℝ => Real.cos (Θ t)) x ≠ 0 := by
    have he : deriv (fun t : ℝ => Real.cos (Θ t)) x = -Real.sin (Θ x)*deriv Θ x :=
      ((hC.differentiable (by norm_num)).differentiableAt.hasDerivAt.cos).deriv
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr hsin) hd0.ne'
  have hdiff : DifferentiableOn ℝ Θ (interior (Set.Icc a b)) :=
    (hC.differentiable (by norm_num)).differentiableOn
  have hlo := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    hC.continuous.continuousOn hdiff (fun t ht => (hB t (interior_subset ht)).1) x hx y hy hxy.le
  have hhi := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    hC.continuous.continuousOn hdiff (fun t ht => (hB t (interior_subset ht)).2.1) x hx y hy hxy.le
  rw [hphase] at hlo hhi
  have hlower : Real.pi/(Real.log K+2) ≤ y-x :=
    (div_le_iff₀ (by linarith : 0 < Real.log K+2)).mpr (by nlinarith [hhi])
  have hupper : y-x ≤ 2*Real.pi/Real.log K :=
    (le_div_iff₀ hlog).mpr (by nlinarith [hlo])
  have htaylor := r07aTaylor K a b x y Θ hKpos hxy hx hy hC (fun t ht => (hB t ht).2.2)
  rw [hphase] at htaylor
  have herr := r07aError K (deriv Θ x) (y-x) hKpos hlog (hB x hx).1
    (sub_nonneg.mpr hxy.le) hupper htaylor
  refine ⟨x, ⟨hx, hxv, y, ⟨hy, hyv, hcos, hderiv, hlower, hupper, herr⟩, ?_⟩, ?_⟩
  · intro y' hy'
    exact hyu y' ⟨hy'.1, hy'.2.1⟩
  · intro x' hx'
    exact hxu x' ⟨hx'.1, hx'.2.1⟩
