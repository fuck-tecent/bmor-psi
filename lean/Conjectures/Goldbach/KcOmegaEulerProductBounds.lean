import Mathlib

theorem Conjectures.Goldbach.KcOmegaEulerProductBounds : (by
  classical
  exact
    let sb : ℤ → ℝ := fun b => ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)
    let pR : ℝ → ℕ := fun R => sInf {p : ℕ | Nat.Prime p ∧ R < (p:ℝ)}
    let Phi : ℤ → ℂ → ℕ → ℂ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℂ)-1)*ξ/(((p:ℂ)-2)*((p:ℂ)-ξ)) else if p = 2 then (if Even b then 1 else 1/(2-ξ)) else 1
    let Phib : ℤ → ℂ → ℕ → ℂ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℂ)-1)*ξ/(((p:ℂ)-2)*(p:ℂ)) else if p = 2 then (if Even b then 1 else 1/2) else 1
    let Gpart : ℤ → ℂ → ℕ → ℂ := fun b ξ y => ∏ p ∈ (Finset.range y).filter Nat.Prime, Complex.exp (ξ * (Real.log (1 - 1/(p:ℝ)) : ℂ)) * Phi b ξ p
    let Gbpart : ℤ → ℂ → ℕ → ℂ := fun b ξ y => ∏ p ∈ (Finset.range y).filter Nat.Prime, Complex.exp (ξ * (Real.log (1 - 1/(p:ℝ)) : ℂ)) * Phib b ξ p
    ∀ R : ℝ, 0 < R → ∃ K1 : ℝ, 1 ≤ K1 ∧
      (∀ b : ℤ, b ≠ 0 → (∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → (p:ℤ) ∣ b) →
        (∀ ξ : ℂ, ‖ξ‖ ≤ (R + (pR R : ℝ)) / 2 → ∃ G : ℂ, Filter.Tendsto (fun y : ℕ => Gpart b ξ y) Filter.atTop (nhds G) ∧ ‖Complex.exp (ξ * (sb b : ℂ)) * G / Complex.Gamma (1 + ξ)‖ ≤ K1) ∧
        (∀ α : ℝ, 0 ≤ α → α ≤ (R + (pR R : ℝ)) / 2 → ∃ G : ℂ, Filter.Tendsto (fun y : ℕ => Gpart b (α:ℂ) y) Filter.atTop (nhds G) ∧ 1 / K1 ≤ (Complex.exp ((α:ℂ) * (sb b : ℂ)) * G / Complex.Gamma (1 + (α:ℂ))).re ∧ (Complex.exp ((α:ℂ) * (sb b : ℂ)) * G / Complex.Gamma (1 + (α:ℂ))).im = 0)) ∧
      (∀ b : ℤ, b ≠ 0 →
        (∀ ξ : ℂ, ‖ξ‖ ≤ R + 1 → ∃ G : ℂ, Filter.Tendsto (fun y : ℕ => Gbpart b ξ y) Filter.atTop (nhds G) ∧ ‖Complex.exp (ξ * (sb b : ℂ)) * G / Complex.Gamma (1 + ξ)‖ ≤ K1) ∧
        (∀ α : ℝ, 0 ≤ α → α ≤ R + 1 → ∃ G : ℂ, Filter.Tendsto (fun y : ℕ => Gbpart b (α:ℂ) y) Filter.atTop (nhds G) ∧ 1 / K1 ≤ (Complex.exp ((α:ℂ) * (sb b : ℂ)) * G / Complex.Gamma (1 + (α:ℂ))).re ∧ (Complex.exp ((α:ℂ) * (sb b : ℂ)) * G / Complex.Gamma (1 + (α:ℂ))).im = 0))) := by
  classical
  let nextPrime (R : ℝ) : ℕ :=
    sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}

  let rad (R : ℝ) (flat : Bool) : ℝ :=
    if flat then R + 1 else (R + (nextPrime R : ℝ)) / 2

  let allowed (R : ℝ) (flat : Bool) (b : ℤ) : Prop :=
    flat = false → ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b

  let phi (flat : Bool) (b : ℤ) (z : ℂ) (p : ℕ) : ℂ :=
    if Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b) then
      if flat then 1 + ((p : ℂ) - 1) * z / (((p : ℂ) - 2) * (p : ℂ))
      else 1 + ((p : ℂ) - 1) * z / (((p : ℂ) - 2) * ((p : ℂ) - z))
    else if p = 2 then (if Even b then 1 else if flat then 1 / 2 else 1 / (2 - z))
    else 1

  let fac (flat : Bool) (b : ℤ) (z : ℂ) (p : ℕ) : ℂ :=
    if Nat.Prime p then
      if 2 < p ∧ (p : ℤ) ∣ b then
        Complex.exp (z * (((1 / (p : ℝ)) + Real.log (1 - 1 / (p : ℝ)) : ℝ) : ℂ))
      else Complex.exp (z * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) * phi flat b z p
    else 1

  -- The two unramified estimates follow KcOmegaEulerProductHolomorphic by L1ssandra.
  have kcScaled {R t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 1/4)
      (hst : R*t ≤ 1/2) (z w : ℂ) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
      ‖Complex.exp (z * (Real.log (1 - t) : ℂ)) *
        (1 + (z*(t:ℂ)*(1-t)) / ((1-2*(t:ℂ))*(1-w*t))) - 1‖ ≤
        (4*R^2 + 2*R + 4*R*(1+2*R) + 16*R^2)*t^2 := by
    have hR := (norm_nonneg z).trans hz
    have ht1 : t < 1 := by linarith
    have hlog := Real.abs_log_sub_add_sum_range_le (x := t) (by rwa [abs_of_nonneg ht]) 1
    simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, pow_one, div_one,
      abs_of_nonneg ht] at hlog
    have hlog' : |t + Real.log (1-t)| ≤ 2*t^2 := by
      refine hlog.trans ?_
      apply (div_le_iff₀ (by linarith : 0 < 1-t)).2
      change t^2 ≤ 2*t^2*(1-t)
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]
    have hlognorm : |Real.log (1-t)| ≤ 2*t := by
      rw [abs_le] at hlog' ⊢
      have htq := mul_nonneg ht (show 0 ≤ 1-2*t by linarith)
      constructor <;> nlinarith [hlog'.1, hlog'.2]
    let u := z * (Real.log (1 - t) : ℂ)
    let D := (1-2*(t:ℂ))*(1-w*t)
    let A := (z*(t:ℂ)*(1-t)) / D
    have hnt : ‖(t:ℂ)‖ = t := by simp [Complex.norm_real, abs_of_nonneg ht, Real.norm_eq_abs]
    have hnu : ‖u‖ ≤ 2*R*t := by
      dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖z‖ * |Real.log (1-t)| ≤ R * (2*t) := mul_le_mul hz hlognorm (abs_nonneg _) hR
           _ = _ := by ring
    have hun : ‖u‖ ≤ 1 := by linarith
    have hexp := Complex.norm_exp_sub_one_sub_id_le hun
    have hexp1 := Complex.norm_exp_sub_one_le hun
    have hwt : ‖w*(t:ℂ)‖ ≤ R*t := by
      rw [norm_mul, hnt]
      gcongr
    have hD1 : ‖1-2*(t:ℂ)‖ = 1-2*t := by
      rw [show (1-2*(t:ℂ)) = ((1-2*t:ℝ):ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hD2 : 1/2 ≤ ‖1-w*(t:ℂ)‖ := by
      have h := norm_sub_norm_le (1:ℂ) (w*(t:ℂ))
      rw [norm_one] at h
      linarith
    have hD : 1/4 ≤ ‖D‖ := by
      dsimp [D]
      rw [norm_mul, hD1]
      calc (1/4:ℝ) = (1/2)*(1/2) := by norm_num
           _ ≤ _ := mul_le_mul (by linarith) hD2 (by norm_num) (by linarith)
    have hDn : 0 < ‖D‖ := by linarith
    have hDn' : D ≠ 0 := norm_pos_iff.mp hDn
    have h1t : ‖(1:ℂ)-t‖ ≤ 1 := by
      rw [show (1:ℂ)-t = ((1-t:ℝ):ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have hA : ‖A‖ ≤ 4*R*t := by
      dsimp only [A]
      rw [norm_div, norm_mul, norm_mul, hnt, div_le_iff₀ hDn]
      calc
        _ ≤ R*t*1 := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hR ht) (show 0 ≤ 4*‖D‖-1 by linarith)]
    have hbrack : ‖1+w-2*(t:ℂ)*w‖ ≤ 1+2*R := by
      calc
        _ ≤ ‖(1:ℂ)+w‖ + ‖2*(t:ℂ)*w‖ := norm_sub_le _ _
        _ ≤ (‖(1:ℂ)‖ + ‖w‖) + ‖2*(t:ℂ)*w‖ := by gcongr; exact norm_add_le _ _
        _ ≤ _ := by
          rw [norm_one, norm_mul, norm_mul, hnt]
          norm_num
          nlinarith [mul_nonneg (norm_nonneg w) (show 0 ≤ 1-2*t by linarith)]
    have hAd : ‖A-z*t‖ ≤ (4*R*(1+2*R))*t^2 := by
      have hid : A-z*t = z*(t:ℂ)^2*(1+w-2*t*w)/D := by
        dsimp only [A]
        field_simp [hDn']
        dsimp [D]
        ring
      rw [hid, norm_div, norm_mul, norm_mul, norm_pow, hnt, div_le_iff₀ hDn]
      calc
        _ ≤ R*t^2*(1+2*R) := by gcongr
        _ ≤ _ := by
          nlinarith [mul_nonneg (show 0 ≤ R*t^2*(1+2*R) by positivity)
            (show 0 ≤ 4*‖D‖-1 by linarith)]
    have huadd : ‖u+z*t‖ ≤ R*(2*t^2) := by
      rw [show u+z*t = z*((t+Real.log (1-t):ℝ):ℂ) by dsimp [u]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hz hlog' (abs_nonneg _) hR
    change ‖Complex.exp u * (1+A)-1‖ ≤ _
    -- Split off the opposite linear terms in the exponential and the rational factor.
    have he : Complex.exp u * (1+A)-1 =
        (Complex.exp u - 1 - u) + (u+z*t) + (A-z*t) + (Complex.exp u-1)*A := by ring
    rw [he]
    calc
      _ ≤ ‖Complex.exp u - 1 - u‖ + ‖u+z*t‖ + ‖A-z*t‖ + ‖(Complex.exp u-1)*A‖ := by
        apply (norm_add_le _ _).trans
        gcongr
        apply (norm_add_le _ _).trans
        gcongr
        exact norm_add_le _ _
      _ ≤ (2*R*t)^2 + R*(2*t^2) + (4*R*(1+2*R))*t^2 + (2*(2*R*t))*(4*R*t) := by
        rw [norm_mul]
        gcongr
        · exact hexp.trans (by gcongr)
        · exact hexp1.trans (by gcongr)
      _ = _ := by ring

  have kcTail (R : ℝ) : ∃ C : ℝ, ∀ᶠ p : ℕ in Filter.atTop,
      ∀ z w : ℂ, ‖z‖ ≤ R → ‖w‖ ≤ R →
      ‖Complex.exp (z * (Real.log (1 - 1 / (p:ℝ)) : ℂ)) *
        (1 + ((p:ℂ)-1)*z/(((p:ℂ)-2)*((p:ℂ)-w))) - 1‖ ≤ C * (1/(p:ℝ)^2) := by
    refine ⟨4*R^2 + 2*R + 4*R*(1+2*R) + 16*R^2, ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (2*R))
    filter_upwards [Filter.eventually_ge_atTop N] with p hp
    have hp' : (N:ℝ) ≤ p := by exact_mod_cast hp
    have hp4 : 4 < (p:ℝ) := (le_max_left _ _).trans_lt (hN.trans_le hp')
    have hpR : 2*R < (p:ℝ) := (le_max_right _ _).trans_lt (hN.trans_le hp')
    have hp0 : 0 < (p:ℝ) := by linarith
    intro z w hz hw
    have h := kcScaled (R := R) (t := 1/(p:ℝ)) (by positivity)
      ((div_le_iff₀ hp0).2 (by linarith)) (by rw [mul_one_div, div_le_iff₀ hp0]; linarith)
      z w hz hw
    push_cast at h
    rw [div_pow, one_pow] at h
    have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    have hconv (v : ℂ) : 1-v*(1/(p:ℂ)) = ((p:ℂ)-v)/p := by
      field_simp [hpC]
    rw [hconv, hconv, show (1:ℂ)-1/(p:ℂ) = ((p:ℂ)-1)/p by field_simp [hpC]] at h
    rw [show z*(1/(p:ℂ))*(((p:ℂ)-1)/p) /
        ((((p:ℂ)-2)/p)*(((p:ℂ)-w)/p)) = ((p:ℂ)-1)*z/(((p:ℂ)-2)*((p:ℂ)-w)) by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      calc
        _ = (((p:ℂ)-1)*z*(((p:ℂ)-w)⁻¹*((p:ℂ)-2)⁻¹)) *
          (((p:ℂ)⁻¹*p)*((p:ℂ)⁻¹*p)) := by ring
        _ = _ := by simp [hpC]] at h
    exact h
  -- For an odd prime dividing b, the correction cancels the linear term of the logarithm.
  have kcCompScaled {D t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 1/4)
      (hst : D*t ≤ 1/2) (z : ℂ) (hz : ‖z‖ ≤ D) :
      ‖Complex.exp (z * ((t + Real.log (1 - t) : ℝ) : ℂ)) - 1‖ ≤ 4*D*t^2 := by
    have hD := (norm_nonneg z).trans hz
    have ht1 : t < 1 := by linarith
    have hlog := Real.abs_log_sub_add_sum_range_le (x := t) (by rwa [abs_of_nonneg ht]) 1
    simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, pow_one, div_one,
      abs_of_nonneg ht] at hlog
    have hlog' : |t + Real.log (1-t)| ≤ 2*t^2 := by
      refine hlog.trans ?_
      apply (div_le_iff₀ (by linarith : 0 < 1-t)).2
      change t^2 ≤ 2*t^2*(1-t)
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]
    have hu : ‖z * ((t + Real.log (1 - t) : ℝ) : ℂ)‖ ≤ D*(2*t^2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hz hlog' (abs_nonneg _) hD
    have hsmall : D * (2*t^2) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hst ht]
    have he := Complex.norm_exp_sub_one_le (hu.trans hsmall)
    linarith


  have tail (D : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : ℕ in Filter.atTop,
      ∀ (flat : Bool) (b : ℤ) (z : ℂ), ‖z‖ ≤ D →
      ‖fac flat b z p - 1‖ ≤ C * (1 / (p : ℝ)) ^ 2 := by
    obtain ⟨A, hA⟩ := kcTail D
    let C := max 0 (max A (4*D))
    have hC : 0 ≤ C := le_max_left _ _
    refine ⟨C, hC, ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (2*D))
    filter_upwards [Filter.eventually_ge_atTop N, hA] with p hp ha
    have hp' : (N:ℝ) ≤ p := by exact_mod_cast hp
    have hp4 : 4 < (p:ℝ) := (le_max_left _ _).trans_lt (hN.trans_le hp')
    have hpD : 2*D < (p:ℝ) := (le_max_right _ _).trans_lt (hN.trans_le hp')
    have hp0 : 0 < (p:ℝ) := by linarith
    have hp2 : 2 < p := by exact_mod_cast (show (2:ℝ) < p by linarith)
    intro flat b z hz
    by_cases hprime : Nat.Prime p
    · by_cases hd : (p:ℤ) ∣ b
      · simp only [fac, ite_eq_left hprime, ite_eq_left (And.intro hp2 hd)]
        refine (kcCompScaled (D := D) (t := 1/(p:ℝ)) (by positivity)
          ((div_le_iff₀ hp0).2 (by linarith))
          (by rw [mul_one_div, div_le_iff₀ hp0]; linarith) z hz).trans ?_
        exact mul_le_mul_of_nonneg_right ((le_max_right A _).trans (le_max_right 0 _)) (sq_nonneg _)
      · have hreg : Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b) := ⟨hprime, hp2, hd⟩
        have hn : ¬ (2 < p ∧ (p:ℤ) ∣ b) := fun h => hd h.2
        simp only [fac, ite_eq_left hprime, ite_eq_right hn, phi, ite_eq_left hreg]
        have hb (w : ℂ) (hw : ‖w‖ ≤ D) := (ha z w hz hw).trans
          (mul_le_mul_of_nonneg_right ((le_max_left A (4*D)).trans (le_max_right 0 _))
            (show 0 ≤ 1/(p:ℝ)^2 by positivity))
        cases flat
        · simpa [div_pow] using hb z hz
        · simpa [div_pow] using hb 0 (by simpa using (norm_nonneg z).trans hz)
    · simp only [fac, ite_eq_right hprime, sub_self, norm_zero]
      exact mul_nonneg hC (sq_nonneg _)

  have localRadius (R : ℝ) (b : ℤ) (hb : allowed R false b)
      {p : ℕ} (hp : Nat.Prime p) (hd : ¬ ((p : ℤ) ∣ b)) : rad R false < (p : ℝ) := by
    have hRp : R < (p : ℝ) := lt_of_not_ge fun h => hd (hb rfl p hp h)
    have hnp : nextPrime R ≤ p := Nat.sInf_le
      (show p ∈ {q : ℕ | Nat.Prime q ∧ R < (q : ℝ)} from ⟨hp, hRp⟩)
    have hh : (nextPrime R : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnp
    simp only [rad, Bool.false_eq_true, ite_false]
    linarith

  have localContinuous (R : ℝ) (flat : Bool) (b : ℤ) (hb : allowed R flat b)
      (p : ℕ) : ContinuousOn (fun z => fac flat b z p) (Metric.closedBall 0 (rad R flat)) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have hnorm : ‖z‖ ≤ rad R flat := by simpa using hz
    have hpole (hb' : allowed R false b) (hn : ‖z‖ ≤ rad R false)
        (p : ℕ) (hp : Nat.Prime p) (hd : ¬ ((p : ℤ) ∣ b)) : (p : ℂ) - z ≠ 0 := by
      have hlt := hn.trans_lt (localRadius R b hb' hp hd)
      intro heq
      rw [← sub_eq_zero.mp heq, Complex.norm_natCast] at hlt
      exact (lt_irrefl _ hlt)
    by_cases hp : Nat.Prime p
    · by_cases hc : 2 < p ∧ (p : ℤ) ∣ b
      · simp only [fac, ite_eq_left hp, ite_eq_left hc]
        fun_prop
      simp only [fac, ite_eq_left hp, ite_eq_right hc]
      by_cases hu : Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b)
      · have h2 : (p : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne_of_gt hu.2.1)
        have h0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
        cases flat with
        | false =>
          have hd := mul_ne_zero h2 (hpole hb hnorm p hp hu.2.2)
          simp only [phi, ite_eq_left hu, Bool.false_eq_true, ite_false]
          fun_prop (disch := assumption)
        | true =>
          have hd := mul_ne_zero h2 h0
          simp only [phi, ite_eq_left hu, ite_true]
          fun_prop (disch := assumption)
      by_cases h2 : p = 2
      · subst p
        by_cases he : Even b
        · simp only [phi, ite_eq_right hu, ite_true, ite_eq_left he]
          fun_prop
        cases flat with
        | false =>
          have hden : (2 : ℂ) - z ≠ 0 := by
            simpa using hpole hb hnorm 2 Nat.prime_two (by simpa [even_iff_two_dvd] using he)
          simp only [phi, ite_eq_right hu, ite_true, ite_eq_right he, Bool.false_eq_true, ite_false]
          fun_prop (disch := assumption)
        | true =>
          simp only [phi, ite_eq_right hu, ite_true, ite_eq_right he]
          fun_prop
      simp only [phi, ite_eq_right hu, ite_eq_right h2]
      fun_prop
    · simp only [fac, ite_eq_right hp]
      fun_prop

  have localReal (R : ℝ) (flat : Bool) (b : ℤ) (hb : allowed R flat b)
      (p : ℕ) (a : ℝ) (ha : 0 ≤ a) (har : a ≤ rad R flat) :
      ∃ x : ℝ, fac flat b (a : ℂ) p = (x : ℂ) ∧ 0 < x := by
    by_cases hp : Nat.Prime p
    · by_cases hc : 2 < p ∧ (p : ℤ) ∣ b
      · refine ⟨Real.exp (a * (1 / p + Real.log (1 - 1 / p))), ?_, Real.exp_pos _⟩
        simp [fac, hp, hc, Complex.ofReal_exp]
      have hh : ∃ x : ℝ, phi flat b (a : ℂ) p = (x : ℂ) ∧ 0 < x := by
        by_cases hu : Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b)
        · have h2 : 2 < (p : ℝ) := by exact_mod_cast hu.2.1
          have h1 : 0 < (p : ℝ) - 1 := by linarith
          have ht : 0 < (p : ℝ) - 2 := by linarith
          cases flat with
          | false =>
            have hd : 0 < (p : ℝ) - a := sub_pos.mpr (har.trans_lt (localRadius R b hb hp hu.2.2))
            refine ⟨1 + ((p : ℝ) - 1) * a / (((p : ℝ) - 2) * ((p : ℝ) - a)), ?_, by positivity⟩
            simp [phi, hu]
          | true =>
            refine ⟨1 + ((p : ℝ) - 1) * a / (((p : ℝ) - 2) * p), ?_, by positivity⟩
            simp [phi, hu]
        by_cases h2 : p = 2
        · subst p
          by_cases he : Even b
          · exact ⟨1, by simp [phi, he], by norm_num⟩
          cases flat with
          | false =>
            have ht : rad R false < 2 := by
              simpa using localRadius R b hb Nat.prime_two (by simpa [even_iff_two_dvd] using he)
            have hd : 0 < 2 - a := by linarith
            exact ⟨1 / (2 - a), by simp [phi, he], by positivity⟩
          | true => exact ⟨1 / 2, by simp [phi, he], by norm_num⟩
        exact ⟨1, by simp [phi, hu, h2], by norm_num⟩
      obtain ⟨x, hx, hxpos⟩ := hh
      refine ⟨Real.exp (a * Real.log (1 - 1 / p)) * x, ?_, mul_pos (Real.exp_pos _) hxpos⟩
      simp [fac, hp, hc, hx, Complex.ofReal_exp]
    · exact ⟨1, by simp [fac, hp], by norm_num⟩



  let localControl (R : ℝ) (p : ℕ) (flat : Bool) (b : ℤ) (M : ℝ) : Prop :=
    (∀ z : ℂ, ‖z‖ ≤ rad R flat → ‖fac flat b z p‖ ≤ M) ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ rad R flat →
        ∃ x : ℝ, fac flat b (a : ℂ) p = (x : ℂ) ∧ 1 / M ≤ x

  have localFixed (R : ℝ) (hR : 0 < R) (p : ℕ) (flat : Bool) (b : ℤ)
      (hb : allowed R flat b) : ∃ M : ℝ, 1 ≤ M ∧ localControl R p flat b M := by
    have hnon : 0 ≤ rad R flat := by
      cases flat <;> simp [rad] <;> positivity
    have hc := localContinuous R flat b hb p
    obtain ⟨U, hU⟩ := (isCompact_closedBall (0 : ℂ) (rad R flat)).exists_bound_of_continuousOn hc
    have hmap : Set.MapsTo (fun a : ℝ => (a : ℂ)) (Set.Icc 0 (rad R flat))
        (Metric.closedBall 0 (rad R flat)) := by
      intro a ha
      simpa [Real.norm_eq_abs, abs_of_nonneg ha.1] using ha.2
    have hrc : ContinuousOn (fun a : ℝ => (fac flat b (a : ℂ) p).re) (Set.Icc 0 (rad R flat)) :=
      Complex.continuous_re.comp_continuousOn
        (hc.comp Complex.continuous_ofReal.continuousOn hmap)
    obtain ⟨a₀, ha₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hnon) hrc
    obtain ⟨x₀, hx₀, hpos⟩ := localReal R flat b hb p a₀ ha₀.1 ha₀.2
    let M := max 1 (max U (1 / x₀))
    have h₁ : 1 ≤ M := le_max_left _ _
    have hm : max U (1 / x₀) ≤ M := le_max_right _ _
    refine ⟨M, h₁, ?_, ?_⟩
    · intro z hz
      exact (hU z (by simpa using hz)).trans ((le_max_left _ _).trans hm)
    · intro a ha har
      obtain ⟨x, hx, _⟩ := localReal R flat b hb p a ha har
      refine ⟨x, hx, ?_⟩
      have hxx : x₀ ≤ x := by
        simpa [hx₀, hx] using hmin (show a ∈ Set.Icc 0 (rad R flat) from ⟨ha, har⟩)
      apply le_trans _ hxx
      have hh : 1 / x₀ ≤ M := (le_max_right _ _).trans hm
      simpa using one_div_le_one_div_of_le (one_div_pos.mpr hpos) hh

  have localSame (flat : Bool) (b c : ℤ) (p : ℕ)
      (he : Even b ↔ Even c) (hd : (p : ℤ) ∣ b ↔ (p : ℤ) ∣ c) (z : ℂ) :
      fac flat b z p = fac flat c z p := by
    simp only [fac, phi, he, hd]

  -- At a fixed prime the factor depends only on the product type, parity, and divisibility.
  have localBounds (R : ℝ) (hR : 0 < R) (p : ℕ) :
      ∃ M : ℝ, 1 ≤ M ∧
        (∀ (flat : Bool) (b : ℤ), allowed R flat b →
          ∀ z : ℂ, ‖z‖ ≤ rad R flat → ‖fac flat b z p‖ ≤ M) ∧
        (∀ (flat : Bool) (b : ℤ), allowed R flat b →
          ∀ a : ℝ, 0 ≤ a → a ≤ rad R flat →
            ∃ x : ℝ, fac flat b (a : ℂ) p = (x : ℂ) ∧ 1 / M ≤ x) := by
    classical
    let key (b : ℤ) : Bool × Bool := (decide (Even b), decide ((p : ℤ) ∣ b))
    have hk (i : Bool × (Bool × Bool)) : ∃ M : ℝ, 1 ≤ M ∧
        ∀ b : ℤ, key b = i.2 → allowed R i.1 b → localControl R p i.1 b M := by
      by_cases hex : ∃ c : ℤ, key c = i.2 ∧ allowed R i.1 c
      · obtain ⟨c, hci, hc⟩ := hex
        obtain ⟨M, hm, hctrl⟩ := localFixed R hR p i.1 c hc
        refine ⟨M, hm, ?_⟩
        intro b hbi _
        have hbc := hbi.trans hci.symm
        have he : Even b ↔ Even c := by simpa [key] using congrArg Prod.fst hbc
        have hd : (p : ℤ) ∣ b ↔ (p : ℤ) ∣ c := by simpa [key] using congrArg Prod.snd hbc
        simpa only [localControl, localSame i.1 b c p he hd] using hctrl
      · exact ⟨1, le_rfl, fun b hbi hb => False.elim (hex ⟨b, hbi, hb⟩)⟩
    choose C hC hctrl using hk
    let M := Finset.univ.sup' Finset.univ_nonempty C
    have hm (i : Bool × (Bool × Bool)) : C i ≤ M := Finset.le_sup' C (Finset.mem_univ i)
    refine ⟨M, (hC (false, false, false)).trans (hm _), ?_, ?_⟩
    · intro flat b hb z hz
      exact ((hctrl (flat, key b) b rfl hb).1 z hz).trans (hm _)
    · intro flat b hb a ha har
      obtain ⟨x, hx, hxl⟩ := (hctrl (flat, key b) b rfl hb).2 a ha har
      exact ⟨x, hx, (one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (hC _)) (hm _)).trans hxl⟩

  -- One summable exponent controls the upper product and the reciprocal of the real product.
  have products {ι : Type} (f : ι → ℕ → ℂ) (realCase : ι → Prop) (w : ℕ → ℝ)
      (hw : Summable w) (hw0 : ∀ p, 0 ≤ w p)
      (ht : ∀ᶠ p : ℕ in Filter.atTop, ∀ i, ‖f i p - 1‖ ≤ w p)
      (hl : ∀ p, ∃ M : ℝ, 1 ≤ M ∧ (∀ i, ‖f i p‖ ≤ M) ∧
        ∀ i, realCase i → ∃ x : ℝ, f i p = (x : ℂ) ∧ 1 / M ≤ x) :
      ∃ K : ℝ, 1 ≤ K ∧ ∀ i, ∃ H : ℂ,
        Filter.Tendsto (fun y : ℕ => ∏ p ∈ Finset.range y, f i p) Filter.atTop (nhds H) ∧
        ‖H‖ ≤ K ∧ (realCase i → ∃ x : ℝ, H = (x : ℂ) ∧ 1 / K ≤ x) := by
    classical
    choose M hM hupper hreal using hl
    have hsmall : ∀ᶠ p : ℕ in Filter.atTop, w p < 1 / 2 :=
      hw.tendsto_atTop_zero.eventually_lt_const (by norm_num)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.and hsmall)
    let v (p : ℕ) : ℝ := if N ≤ p then 2 * w p else M p
    have hv : Summable v := by
      apply (hw.mul_left 2).congr_cofinite
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [Filter.eventually_ge_atTop N] with p hp
      simp [v, hp]
    have hv0 (p : ℕ) : 0 ≤ v p := by
      dsimp [v]
      split
      · exact mul_nonneg (by norm_num) (hw0 p)
      · exact zero_le_one.trans (hM p)
    let S := ∑' p, v p
    have hS (y : ℕ) : ∑ p ∈ Finset.range y, v p ≤ S :=
      hv.sum_le_tsum _ (fun p _ => hv0 p)
    have hhead (p : ℕ) : M p ≤ Real.exp (M p) := by linarith [Real.add_one_le_exp (M p)]
    have hfac (i : ι) (p : ℕ) : ‖f i p‖ ≤ Real.exp (v p) := by
      by_cases hp : N ≤ p
      · have hd := (hN p hp).1 i
        have h := norm_add_le (f i p - 1) (1 : ℂ)
        simp only [sub_add_cancel, norm_one] at h
        simp only [v, ite_eq_left hp]
        linarith [Real.add_one_le_exp (2 * w p), hw0 p]
      · simpa [v, hp] using (hupper p i).trans (hhead p)
    refine ⟨Real.exp S, Real.one_le_exp (tsum_nonneg hv0), ?_⟩
    intro i
    have ha : Summable (fun p => ‖f i p - 1‖) := by
      apply hw.of_norm_bounded_eventually
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [ht] with p hp
      simpa using hp i
    have hm : Multipliable (f i) := by
      simpa only [add_comm (1 : ℂ), sub_add_cancel] using multipliable_one_add_of_summable ha
    let H := ∏' p, f i p
    have hlim : Filter.Tendsto (fun y : ℕ => ∏ p ∈ Finset.range y, f i p)
        Filter.atTop (nhds H) := hm.tendsto_prod_tprod_nat
    refine ⟨H, hlim, le_of_tendsto hlim.norm (.of_forall fun y => ?_), ?_⟩
    · calc
        ‖∏ p ∈ Finset.range y, f i p‖ = _ := norm_prod _ _
        _ ≤ ∏ p ∈ Finset.range y, Real.exp (v p) :=
          Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p _ => hfac i p)
        _ = Real.exp (∑ p ∈ Finset.range y, v p) := (Real.exp_sum _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (hS y)
    intro hi
    choose r hr hlower using fun p => hreal p i hi
    have hr0 (p : ℕ) : 0 < r p := lt_of_lt_of_le
      (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (hM p))) (hlower p)
    have hflo (p : ℕ) : Real.exp (-(v p)) ≤ r p := by
      rw [Real.exp_neg, ← one_div]
      by_cases hp : N ≤ p
      · have hd := (hN p hp).1 i
        rw [hr p, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
        have hx := (abs_le.mp hd).1
        have hhalf := (hN p hp).2
        have hd2 : 1 ≤ r p * (2 * w p + 1) := by
          nlinarith [mul_nonneg (show 0 ≤ r p - (1 - w p) by linarith) (hw0 p),
            mul_nonneg (hw0 p) (show 0 ≤ 1 - 2 * w p by linarith)]
        apply (div_le_iff₀ (Real.exp_pos _)).2
        exact hd2.trans (mul_le_mul_of_nonneg_left
          (by simpa [v, hp] using Real.add_one_le_exp (2 * w p)) (hr0 p).le)
      · exact (one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (hM p))
          (by simpa [v, hp] using hhead p)).trans (hlower p)
    have hcast (y : ℕ) :
        ∏ p ∈ Finset.range y, f i p = ((∏ p ∈ Finset.range y, r p : ℝ) : ℂ) := by
      simp only [Complex.ofReal_prod, hr]
    have hlimre : Filter.Tendsto (fun y : ℕ => ∏ p ∈ Finset.range y, r p)
        Filter.atTop (nhds H.re) := by
      simpa only [Function.comp_def, hcast, Complex.ofReal_re] using
        Complex.continuous_re.continuousAt.tendsto.comp hlim
    refine ⟨H.re, tendsto_nhds_unique hlim ?_, ge_of_tendsto hlimre (.of_forall fun y => ?_)⟩
    · simpa only [Function.comp_def, ← hcast] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hlimre
    · calc
        1 / Real.exp S = Real.exp (-S) := by rw [Real.exp_neg, one_div]
        _ ≤ Real.exp (-(∑ p ∈ Finset.range y, v p)) := Real.exp_le_exp.mpr (neg_le_neg (hS y))
        _ = ∏ p ∈ Finset.range y, Real.exp (-(v p)) := by rw [← Finset.sum_neg_distrib, Real.exp_sum]
        _ ≤ ∏ p ∈ Finset.range y, r p :=
          Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) (fun p _ => hflo p)

  let sbVal (b : ℤ) : ℝ :=
    ∑ p ∈ b.natAbs.primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)

  let raw (flat : Bool) (b : ℤ) (z : ℂ) (y : ℕ) : ℂ :=
    ∏ p ∈ (Finset.range y).filter Nat.Prime,
      Complex.exp (z * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) * phi flat b z p

  -- Once the range contains every prime divisor, its correction product equals the full exponential.
  have absorb (flat : Bool) (b : ℤ) (hb : b ≠ 0) (z : ℂ) :
      ∀ᶠ y : ℕ in Filter.atTop,
        Complex.exp (z * (sbVal b : ℂ)) * raw flat b z y =
          ∏ p ∈ Finset.range y, fac flat b z p := by
    classical
    filter_upwards [Filter.eventually_gt_atTop b.natAbs] with y hy
    let s := (Finset.range y).filter Nat.Prime
    have hs : s.filter (fun p : ℕ => 2 < p ∧ (p : ℤ) ∣ b) =
        b.natAbs.primeFactors.filter (fun p => 2 < p) := by
      ext p
      simp only [s, Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors, Int.natCast_dvd]
      constructor
      · rintro ⟨⟨_, hp⟩, hp2, hd⟩
        exact ⟨⟨hp, hd, Int.natAbs_ne_zero.mpr hb⟩, hp2⟩
      · rintro ⟨⟨hp, hd, hab⟩, hp2⟩
        exact ⟨⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hab) hd) hy, hp⟩, hp2, hd⟩
    have hprod : (∏ p ∈ Finset.range y, fac flat b z p) = ∏ p ∈ s, fac flat b z p := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p _
      by_cases hp : p.Prime <;> simp [fac, hp]
    rw [hprod]
    have hsum : (sbVal b : ℂ) =
        ∑ p ∈ s, if 2 < p ∧ (p : ℤ) ∣ b then ((1 / (p : ℝ) : ℝ) : ℂ) else 0 := by
      rw [← Finset.sum_filter, hs]
      exact Complex.ofReal_sum _ _
    rw [hsum, Finset.mul_sum, Complex.exp_sum]
    change (∏ p ∈ s, _) * (∏ p ∈ s, _) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    by_cases hd : 2 < p ∧ (p : ℤ) ∣ b
    · have hphi : phi flat b z p = 1 := by
        simp [phi, hd.2, show p ≠ 2 by omega]
      simp only [fac, ite_eq_left hprime, ite_eq_left hd, hphi, mul_one, ← Complex.exp_add,
        Complex.ofReal_add, mul_add]
    · simp [fac, hprime, hd]

  have gammaBounds (D U L : ℝ) (hL : 0 < L) :
      ∃ K : ℝ, 1 ≤ K ∧
        (∀ z A : ℂ, ‖z‖ ≤ D → ‖A‖ ≤ U → ‖A / Complex.Gamma (1 + z)‖ ≤ K) ∧
        (∀ (a : ℝ) (A : ℂ), 0 ≤ a → a ≤ D → L ≤ A.re → A.im = 0 →
          1 / K ≤ (A / Complex.Gamma (1 + (a : ℂ))).re ∧
          (A / Complex.Gamma (1 + (a : ℂ))).im = 0) := by
    have hcont : Continuous (fun z : ℂ => (Complex.Gamma (1 + z))⁻¹) :=
      Complex.differentiable_one_div_Gamma.continuous.comp (continuous_const.add continuous_id)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) D).exists_bound_of_continuousOn
      hcont.continuousOn
    have hrcont : ContinuousOn (fun a : ℝ => Real.Gamma (1 + a)) (Set.Icc 0 D) := by
      intro a ha
      have hstart : 0 < 1 + a := by linarith [ha.1]
      have hx : ContinuousAt Real.Gamma (1 + a) :=
        (Real.differentiableAt_Gamma fun m => by
          have : (0 : ℝ) ≤ m := by positivity
          linarith).continuousAt
      exact (hx.comp (continuous_const.add continuous_id).continuousAt).continuousWithinAt
    obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hrcont
    let K := max 1 (max (U * max M 0) (Q / L))
    have hK : 1 ≤ K := le_max_left _ _
    refine ⟨K, hK, ?_, ?_⟩
    · intro z A hz hA
      have hm := hM z (by simpa using hz)
      change ‖(Complex.Gamma (1 + z))⁻¹‖ ≤ M at hm
      rw [div_eq_mul_inv, norm_mul]
      refine (mul_le_mul hA (hm.trans (le_max_left M 0)) (norm_nonneg _) ((norm_nonneg A).trans hA)).trans ?_
      exact (le_max_left _ _).trans (le_max_right _ _)
    · intro a A ha haD hA hi
      have hg := Real.Gamma_pos_of_pos (show 0 < 1 + a by linarith)
      have hq := hQ a ⟨ha, haD⟩
      change ‖Real.Gamma (1 + a)‖ ≤ Q at hq
      rw [Real.norm_eq_abs, abs_of_pos hg] at hq
      have hqK : Q / L ≤ K := (le_max_right _ _).trans (le_max_right _ _)
      have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
      have hlower : 1 / K ≤ A.re / Real.Gamma (1 + a) := by
        apply (div_le_div_iff₀ hK0 hg).2
        calc
          _ = Real.Gamma (1 + a) := one_mul _
          _ ≤ Q := hq
          _ ≤ K * L := (div_le_iff₀ hL).1 hqK
          _ ≤ A.re * K := by simpa [mul_comm] using (mul_le_mul_of_nonneg_left hA hK0.le)
      have hid : A / Complex.Gamma (1 + (a : ℂ)) = ((A.re / Real.Gamma (1 + a) : ℝ) : ℂ) := by
        rw [show (1 : ℂ) + a = ((1 + a : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
          Complex.ofReal_div]
        congr 1
        apply Complex.ext <;> simp [hi]
      rw [hid]
      exact ⟨hlower, rfl⟩

  have uniform (R : ℝ) (hR : 0 < R) :
      ∃ K : ℝ, 1 ≤ K ∧ ∀ (flat : Bool) (b : ℤ), b ≠ 0 → allowed R flat b →
        ∀ z : ℂ, ‖z‖ ≤ rad R flat → ∃ G : ℂ,
          Filter.Tendsto (raw flat b z) Filter.atTop (nhds G) ∧
          ‖Complex.exp (z * (sbVal b : ℂ)) * G / Complex.Gamma (1 + z)‖ ≤ K ∧
          (∀ a : ℝ, 0 ≤ a → z = (a : ℂ) → ∃ x : ℝ,
            Complex.exp (z * (sbVal b : ℂ)) * G / Complex.Gamma (1 + z) = (x : ℂ) ∧
            1 / K ≤ x) := by
    classical
    let D := max (rad R false) (rad R true)
    have hr (flat : Bool) : rad R flat ≤ D := by
      cases flat
      · exact le_max_left _ _
      · exact le_max_right _ _
    let I := {t : Bool × ℤ × ℂ // allowed R t.1 t.2.1 ∧ ‖t.2.2‖ ≤ rad R t.1}
    let f (i : I) (p : ℕ) := fac i.1.1 i.1.2.1 i.1.2.2 p
    let realCase (i : I) : Prop := ∃ a : ℝ, 0 ≤ a ∧ i.1.2.2 = (a : ℂ)
    obtain ⟨C, hC, ht⟩ := tail D
    let w (p : ℕ) : ℝ := C * (1 / (p : ℝ)) ^ 2
    have hw : Summable w := by
      simpa only [w, div_pow, one_pow] using
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C
    have hw0 (p : ℕ) : 0 ≤ w p := mul_nonneg hC (sq_nonneg _)
    have htail : ∀ᶠ p : ℕ in Filter.atTop, ∀ i : I, ‖f i p - 1‖ ≤ w p := by
      filter_upwards [ht] with p hp i using hp _ _ _ (i.2.2.trans (hr _))
    have hlocal (p : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ (∀ i : I, ‖f i p‖ ≤ M) ∧
        ∀ i : I, realCase i → ∃ x : ℝ, f i p = (x : ℂ) ∧ 1 / M ≤ x := by
      obtain ⟨M, hM, hu, hl⟩ := localBounds R hR p
      refine ⟨M, hM, fun i => hu _ _ i.2.1 _ i.2.2, ?_⟩
      intro i hi
      obtain ⟨a, ha, he⟩ := hi
      have h := i.2.2
      rw [he, Complex.norm_real, Real.norm_of_nonneg ha] at h
      simpa only [f, he] using hl _ _ i.2.1 a ha h
    obtain ⟨B, hB, hlim⟩ := products f realCase w hw hw0 htail hlocal
    obtain ⟨K, hK, hu, hl⟩ := gammaBounds D B (1 / B)
      (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hB))
    refine ⟨K, hK, ?_⟩
    intro flat b hb had z hz
    let i : I := ⟨(flat, b, z), had, hz⟩
    obtain ⟨H, htH, hnorm, hreal⟩ := hlim i
    let E := Complex.exp (z * (sbVal b : ℂ))
    have hE : E ≠ 0 := Complex.exp_ne_zero _
    have hprod : Filter.Tendsto (fun y => E * raw flat b z y) Filter.atTop (nhds H) :=
      htH.congr' (Filter.EventuallyEq.symm (absorb flat b hb z))
    have hraw : Filter.Tendsto (raw flat b z) Filter.atTop (nhds (H / E)) := by
      simpa only [mul_div_cancel_left₀ _ hE] using hprod.div_const E
    have heq : E * (H / E) = H := by field_simp
    refine ⟨H / E, hraw, ?_, ?_⟩
    · change ‖E * (H / E) / _‖ ≤ K
      rw [heq]
      exact hu z H (hz.trans (hr flat)) hnorm
    · intro a ha he
      obtain ⟨x, hHx, hx⟩ := hreal ⟨a, ha, he⟩
      have hD := hz.trans (hr flat)
      rw [he, Complex.norm_real, Real.norm_of_nonneg ha] at hD
      have hxre : 1 / B ≤ H.re := by simpa only [hHx, Complex.ofReal_re] using hx
      have hxim : H.im = 0 := by rw [hHx, Complex.ofReal_im]
      obtain ⟨hlo, him⟩ := hl a H ha hD hxre hxim
      change ∃ x : ℝ, E * (H / E) / Complex.Gamma (1 + z) = (x : ℂ) ∧ 1 / K ≤ x
      rw [heq, he]
      refine ⟨_, ?_, hlo⟩
      apply Complex.ext <;> simp [him]

  intro sb pR Phi Phib Gpart Gbpart R hR
  obtain ⟨K, hK, h⟩ := uniform R hR
  refine ⟨K, hK, ?_, ?_⟩
  · intro b hb hd
    have had : allowed R false b := fun _ => hd
    constructor
    · intro z hz
      obtain ⟨G, hlim, hupper, _⟩ := h false b hb had z hz
      exact ⟨G, hlim, hupper⟩
    · intro a ha haR
      have hz : ‖(a : ℂ)‖ ≤ rad R false := by
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] using
          (show a ≤ rad R false from haR)
      obtain ⟨G, hlim, _, hr⟩ := h false b hb had (a : ℂ) hz
      obtain ⟨x, hx, hlow⟩ := hr a ha rfl
      refine ⟨G, hlim, ?_, ?_⟩
      · exact (congrArg Complex.re hx).symm ▸ hlow
      · exact congrArg Complex.im hx
  · intro b hb
    have had : allowed R true b := by intro ht; contradiction
    constructor
    · intro z hz
      obtain ⟨G, hlim, hupper, _⟩ := h true b hb had z hz
      exact ⟨G, hlim, hupper⟩
    · intro a ha haR
      have hz : ‖(a : ℂ)‖ ≤ rad R true := by
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] using
          (show a ≤ rad R true from haR)
      obtain ⟨G, hlim, _, hr⟩ := h true b hb had (a : ℂ) hz
      obtain ⟨x, hx, hlow⟩ := hr a ha rfl
      refine ⟨G, hlim, ?_, ?_⟩
      · exact (congrArg Complex.re hx).symm ▸ hlow
      · exact congrArg Complex.im hx
