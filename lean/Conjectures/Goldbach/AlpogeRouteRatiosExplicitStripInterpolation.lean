import Mathlib

namespace Conjectures.Goldbach.AlpogeRouteRatiosExplicitStripInterpolationAux

open Complex.HadamardThreeLines

/-- One-variable maximum of `t ^ m * exp (-rate * t ^ 2 / 2)`. -/
theorem peak (rate : ℝ) (hrate : 0 < rate) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    t ^ m * Real.exp (-rate * t ^ 2 / 2) ≤
      ((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h1 : Real.exp (-rate * t ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    simpa using h1
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hmne : (m : ℝ) ≠ 0 := hm'.ne'
    have hrne : rate ≠ 0 := hrate.ne'
    have hX0 : 0 ≤ (m : ℝ) / (Real.exp 1 * rate) := by positivity
    have h1 : rate * t ^ 2 / m ≤ Real.exp (rate * t ^ 2 / m - 1) := by
      linarith [Real.add_one_le_exp (rate * t ^ 2 / m - 1)]
    have h2 : rate * t ^ 2 / m * Real.exp (-(rate * t ^ 2 / m)) ≤ Real.exp (-1) := by
      have e : Real.exp (rate * t ^ 2 / m - 1) * Real.exp (-(rate * t ^ 2 / m)) =
          Real.exp (-1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc rate * t ^ 2 / m * Real.exp (-(rate * t ^ 2 / m))
          ≤ Real.exp (rate * t ^ 2 / m - 1) * Real.exp (-(rate * t ^ 2 / m)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-1) := e
    have hbase : t ^ 2 * Real.exp (-(rate * t ^ 2 / m)) ≤ (m : ℝ) / (Real.exp 1 * rate) := by
      have e1 : t ^ 2 * Real.exp (-(rate * t ^ 2 / m)) =
          (rate * t ^ 2 / m * Real.exp (-(rate * t ^ 2 / m))) * ((m : ℝ) / rate) := by
        field_simp
      have e2 : (m : ℝ) / (Real.exp 1 * rate) = Real.exp (-1) * ((m : ℝ) / rate) := by
        rw [Real.exp_neg]
        field_simp
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hsq : (t ^ m * Real.exp (-rate * t ^ 2 / 2)) ^ 2 =
        (t ^ 2 * Real.exp (-(rate * t ^ 2 / m))) ^ m := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul]
      congr 2
      push_cast
      field_simp
    have hXsq : (((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2)) ^ 2 =
        ((m : ℝ) / (Real.exp 1 * rate)) ^ m := by
      rw [← Real.rpow_natCast (((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2)) 2,
        ← Real.rpow_mul hX0, ← Real.rpow_natCast ((m : ℝ) / (Real.exp 1 * rate)) m]
      congr 1
      push_cast
      ring
    have hle : (t ^ m * Real.exp (-rate * t ^ 2 / 2)) ^ 2 ≤
        (((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2)) ^ 2 := by
      rw [hsq, hXsq]
      exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le) hbase m
    exact (sq_le_sq₀ (mul_nonneg (pow_nonneg ht m) (Real.exp_pos _).le)
      (Real.rpow_nonneg hX0 _)).mp hle

/-- Polynomial growth against half of the Gaussian damping. -/
theorem envelope (rate : ℝ) (hrate : 0 < rate) (m : ℕ) (y : ℝ) :
    (1 + |y|) ^ m * Real.exp (-rate * y ^ 2 / 2) ≤
      (2 : ℝ) ^ m * (1 + ((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2)) := by
  have ht : 0 ≤ |y| := abs_nonneg y
  have hE : Real.exp (-rate * y ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
  have hE0 : 0 ≤ Real.exp (-rate * y ^ 2 / 2) := (Real.exp_pos _).le
  have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
  have h1 : (1 + |y|) ^ m ≤ 2 ^ m * (1 + |y| ^ m) := by
    rcases le_total |y| 1 with h | h
    · calc (1 + |y|) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
        _ ≤ 2 ^ m * (1 + |y| ^ m) :=
          le_mul_of_one_le_right h2m (by linarith [pow_nonneg ht m])
    · calc (1 + |y|) ^ m ≤ (2 * |y|) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
        _ = 2 ^ m * |y| ^ m := mul_pow _ _ _
        _ ≤ 2 ^ m * (1 + |y| ^ m) := mul_le_mul_of_nonneg_left (by linarith) h2m
  have hp := peak rate hrate m |y| ht
  rw [sq_abs] at hp
  calc (1 + |y|) ^ m * Real.exp (-rate * y ^ 2 / 2)
      ≤ 2 ^ m * (1 + |y| ^ m) * Real.exp (-rate * y ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 hE0
    _ = 2 ^ m * (Real.exp (-rate * y ^ 2 / 2) + |y| ^ m * Real.exp (-rate * y ^ 2 / 2)) := by
      ring
    _ ≤ 2 ^ m * (1 + ((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hE hp) h2m

theorem main (f : ℂ → ℂ) (h rate T A B R : ℝ) (m : ℕ)
    (hh : 0 < h) (hrate : 0 < rate) (hT : 0 ≤ T) (hA : 0 < A) (hB : 0 < B) (hR : 0 < R)
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.re ∧ z.re ≤ h})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re ∧ z.re < h})
    (hgrow : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ h → ‖f z‖ ≤ B * (1 + |z.im|) ^ m)
    (hleft : ∀ y : ℝ, |y| ≤ T → ‖f ((y : ℂ) * Complex.I)‖ ≤ A)
    (hright : ∀ y : ℝ, ‖f ((h : ℂ) + (y : ℂ) * Complex.I)‖ ≤ R * (1 + |y|) ^ m)
    (x : ℝ) (hx0 : 0 ≤ x) (hxh : x ≤ h) :
    ‖f (x : ℂ)‖ ≤ Real.exp (-rate * x ^ 2) *
      (max A (B * ((2 : ℝ) ^ m * (1 + ((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2))) *
        Real.exp (-rate * T ^ 2 / 2))) ^ (1 - x / h) *
      (R * ((2 : ℝ) ^ m * (1 + ((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2))) *
        Real.exp (rate * h ^ 2)) ^ (x / h) := by
  have hP0 : 0 ≤ (2 : ℝ) ^ m * (1 + ((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2)) := by
    have : 0 ≤ ((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2) :=
      Real.rpow_nonneg (by positivity) _
    positivity
  have hnormG : ∀ z : ℂ, ‖f z * Complex.exp ((rate : ℂ) * z ^ 2)‖ =
      ‖f z‖ * Real.exp (rate * (z.re ^ 2 - z.im ^ 2)) := by
    intro z
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp [pow_two]
  have hopen : verticalStrip 0 h = {z : ℂ | 0 < z.re ∧ z.re < h} := by
    ext z
    simp [verticalStrip]
  have hclosed : verticalClosedStrip 0 h = {z : ℂ | 0 ≤ z.re ∧ z.re ≤ h} := by
    ext z
    simp [verticalClosedStrip]
  have hexpd : Differentiable ℂ (fun z : ℂ => Complex.exp ((rate : ℂ) * z ^ 2)) := by
    fun_prop
  have hisClosed : IsClosed (verticalClosedStrip 0 h) := by
    rw [hclosed]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)
  have hsubset : verticalStrip 0 h ⊆ verticalClosedStrip 0 h := by
    rw [hopen, hclosed]
    intro z hz
    exact ⟨hz.1.le, hz.2.le⟩
  have hd : DiffContOnCl ℂ (fun z : ℂ => f z * Complex.exp ((rate : ℂ) * z ^ 2))
      (verticalStrip 0 h) := by
    refine ⟨?_, ?_⟩
    · rw [hopen]
      exact hdiff.mul hexpd.differentiableOn
    · refine ContinuousOn.mono ?_ (closure_minimal hsubset hisClosed)
      rw [hclosed]
      exact hcont.mul hexpd.continuous.continuousOn
  have half : ∀ y : ℝ, Real.exp (-(rate * y ^ 2)) ≤ Real.exp (-rate * y ^ 2 / 2) := by
    intro y
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
  have hBdd : BddAbove ((norm ∘ fun z : ℂ => f z * Complex.exp ((rate : ℂ) * z ^ 2)) ''
      verticalClosedStrip 0 h) := by
    refine ⟨B * ((2 : ℝ) ^ m * (1 + ((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2))) *
      Real.exp (rate * h ^ 2), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [hclosed] at hz
    simp only [Function.comp_apply]
    rw [hnormG z]
    have e : Real.exp (rate * (z.re ^ 2 - z.im ^ 2)) =
        Real.exp (rate * z.re ^ 2) * Real.exp (-(rate * z.im ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e1 : Real.exp (rate * z.re ^ 2) ≤ Real.exp (rate * h ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 2) hrate.le)
    have e2 := envelope rate hrate m z.im
    have e3 := hgrow z hz.1 hz.2
    rw [e]
    calc ‖f z‖ * (Real.exp (rate * z.re ^ 2) * Real.exp (-(rate * z.im ^ 2)))
        ≤ (B * (1 + |z.im|) ^ m) *
            (Real.exp (rate * h ^ 2) * Real.exp (-rate * z.im ^ 2 / 2)) :=
          mul_le_mul e3 (mul_le_mul e1 (half z.im) (Real.exp_pos _).le (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = B * ((1 + |z.im|) ^ m * Real.exp (-rate * z.im ^ 2 / 2)) * Real.exp (rate * h ^ 2) := by
        ring
      _ ≤ B * ((2 : ℝ) ^ m * (1 + ((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2))) *
          Real.exp (rate * h ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hB.le) (Real.exp_pos _).le
  have ha : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)},
      ‖f z * Complex.exp ((rate : ℂ) * z ^ 2)‖ ≤
        max A (B * ((2 : ℝ) ^ m * (1 + ((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2))) *
          Real.exp (-rate * T ^ 2 / 2)) := by
    intro z hz
    have hre : z.re = 0 := hz
    have hzeq : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    rw [hnormG z, hre]
    have e : Real.exp (rate * ((0 : ℝ) ^ 2 - z.im ^ 2)) = Real.exp (-(rate * z.im ^ 2)) := by
      congr 1
      ring
    rw [e]
    rcases le_or_gt |z.im| T with hy | hy
    · have h1 : ‖f z‖ ≤ A := by
        rw [hzeq]
        exact hleft z.im hy
      have h2 : Real.exp (-(rate * z.im ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z.im])
      calc ‖f z‖ * Real.exp (-(rate * z.im ^ 2)) ≤ A * 1 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le hA.le
        _ = A := mul_one A
        _ ≤ _ := le_max_left _ _
    · have h1 := hgrow z (by rw [hre]) (by rw [hre]; exact hh.le)
      have hsq : T ^ 2 ≤ z.im ^ 2 := by
        rw [← sq_abs z.im]
        exact pow_le_pow_left₀ hT hy.le 2
      have h2 : Real.exp (-(rate * z.im ^ 2)) ≤
          Real.exp (-rate * z.im ^ 2 / 2) * Real.exp (-rate * T ^ 2 / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have e2 := envelope rate hrate m z.im
      calc ‖f z‖ * Real.exp (-(rate * z.im ^ 2))
          ≤ (B * (1 + |z.im|) ^ m) *
              (Real.exp (-rate * z.im ^ 2 / 2) * Real.exp (-rate * T ^ 2 / 2)) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = B * ((1 + |z.im|) ^ m * Real.exp (-rate * z.im ^ 2 / 2)) *
            Real.exp (-rate * T ^ 2 / 2) := by ring
        _ ≤ B * ((2 : ℝ) ^ m * (1 + ((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2))) *
            Real.exp (-rate * T ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hB.le) (Real.exp_pos _).le
        _ ≤ _ := le_max_right _ _
  have hb : ∀ z ∈ Complex.re ⁻¹' {h},
      ‖f z * Complex.exp ((rate : ℂ) * z ^ 2)‖ ≤
        R * ((2 : ℝ) ^ m * (1 + ((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2))) *
          Real.exp (rate * h ^ 2) := by
    intro z hz
    have hre : z.re = h := hz
    have hzeq : z = (h : ℂ) + (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    rw [hnormG z, hre]
    have e : Real.exp (rate * (h ^ 2 - z.im ^ 2)) =
        Real.exp (rate * h ^ 2) * Real.exp (-(rate * z.im ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    have h1 : ‖f z‖ ≤ R * (1 + |z.im|) ^ m := by
      rw [hzeq]
      simpa using hright z.im
    have e2 := envelope rate hrate m z.im
    calc ‖f z‖ * (Real.exp (rate * h ^ 2) * Real.exp (-(rate * z.im ^ 2)))
        ≤ (R * (1 + |z.im|) ^ m) *
            (Real.exp (rate * h ^ 2) * Real.exp (-rate * z.im ^ 2 / 2)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left (half z.im) (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = R * ((1 + |z.im|) ^ m * Real.exp (-rate * z.im ^ 2 / 2)) * Real.exp (rate * h ^ 2) := by
        ring
      _ ≤ R * ((2 : ℝ) ^ m * (1 + ((m : ℝ) / (Real.exp 1 * rate)) ^ ((m : ℝ) / 2))) *
          Real.exp (rate * h ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hR.le) (Real.exp_pos _).le
  have hxmem : (x : ℂ) ∈ verticalClosedStrip 0 h := by
    rw [hclosed]
    exact ⟨by simpa using hx0, by simpa using hxh⟩
  have key := norm_le_interp_of_mem_verticalClosedStrip' hh hxmem hd hBdd ha hb
  rw [hnormG (x : ℂ)] at key
  simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero] at key
  have e0 : Real.exp (rate * (x ^ 2 - (0 : ℝ) ^ 2)) = Real.exp (rate * x ^ 2) := by
    congr 1
    ring
  rw [e0] at key
  have e3 : Real.exp (-rate * x ^ 2) * Real.exp (rate * x ^ 2) = 1 := by
    rw [← Real.exp_add]
    have : -rate * x ^ 2 + rate * x ^ 2 = 0 := by ring
    rw [this, Real.exp_zero]
  calc ‖f (x : ℂ)‖ = Real.exp (-rate * x ^ 2) * (‖f (x : ℂ)‖ * Real.exp (rate * x ^ 2)) := by
        rw [mul_comm ‖f (x : ℂ)‖, ← mul_assoc, e3, one_mul]
    _ ≤ Real.exp (-rate * x ^ 2) * (_ * _) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = _ := by ring

end Conjectures.Goldbach.AlpogeRouteRatiosExplicitStripInterpolationAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosExplicitStripInterpolation : (∀ (f : ℂ → ℂ) (h rate T A B R : ℝ) (m : ℕ),
  0 < h → 0 < rate → 0 ≤ T → 0 < A → 0 < B → 0 < R →
  ContinuousOn f {z : ℂ | 0 ≤ z.re ∧ z.re ≤ h} →
  DifferentiableOn ℂ f {z : ℂ | 0 < z.re ∧ z.re < h} →
  (∀ z : ℂ, 0 ≤ z.re → z.re ≤ h →
    ‖f z‖ ≤ B*(1+|z.im|)^m) →
  (∀ y : ℝ, |y| ≤ T → ‖f ((y : ℂ)*Complex.I)‖ ≤ A) →
  (∀ y : ℝ, ‖f ((h : ℂ)+(y : ℂ)*Complex.I)‖ ≤ R*(1+|y|)^m) →
  let P : ℝ := (2 : ℝ)^m * (1+((m : ℝ)/(Real.exp 1*rate))^((m : ℝ)/2))
  ∀ x : ℝ, 0 ≤ x → x ≤ h →
    ‖f (x : ℂ)‖ ≤ Real.exp (-rate*x^2) *
      (max A (B*P*Real.exp (-rate*T^2/2)))^(1-x/h) *
      (R*P*Real.exp (rate*h^2))^(x/h)) := by
  intro f h rate T A B R m hh hrate hT hA hB hR hcont hdiff hgrow hleft hright P x hx0 hxh
  exact Conjectures.Goldbach.AlpogeRouteRatiosExplicitStripInterpolationAux.main f h rate T A B R m
    hh hrate hT hA hB hR hcont hdiff hgrow hleft hright x hx0 hxh
