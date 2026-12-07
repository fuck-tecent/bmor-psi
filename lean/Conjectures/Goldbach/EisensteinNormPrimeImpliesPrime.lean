import Mathlib

private lemma eisenstein_norm_formula (z : QuadraticAlgebra ℤ (-1) 1) :
    QuadraticAlgebra.norm z = z.re * z.re + z.re * z.im + z.im * z.im := by
  rw [QuadraticAlgebra.norm_def]
  ring

private lemma eisenstein_norm_nonneg (z : QuadraticAlgebra ℤ (-1) 1) :
    0 ≤ QuadraticAlgebra.norm z := by
  rw [eisenstein_norm_formula]
  nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

private lemma eisenstein_norm_eq_zero_iff (z : QuadraticAlgebra ℤ (-1) 1) :
    QuadraticAlgebra.norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [eisenstein_norm_formula] at h
    have him : z.im = 0 := by
      nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
    have hre : z.re = 0 := by
      rw [him] at h
      nlinarith [sq_nonneg z.re]
    ext
    · exact hre
    · exact him
  · intro h
    rw [h]
    exact QuadraticAlgebra.norm_zero

private lemma eisenstein_norm_pos_of_ne_zero {z : QuadraticAlgebra ℤ (-1) 1} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  have hnn := eisenstein_norm_nonneg z
  have hne : QuadraticAlgebra.norm z ≠ 0 := by
    intro h0
    exact hz ((eisenstein_norm_eq_zero_iff z).mp h0)
  omega

private lemma eisenstein_isUnit_iff_norm_natAbs_eq_one (z : QuadraticAlgebra ℤ (-1) 1) :
    IsUnit z ↔ (QuadraticAlgebra.norm z).natAbs = 1 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq]

private lemma exists_int_nearest (x d : ℤ) (hd : 0 < d) :
    ∃ q : ℤ, -d ≤ 2 * (x - q * d) ∧ 2 * (x - q * d) ≤ d := by
  have hdiv : d * Int.ediv x d + Int.emod x d = x := Int.mul_ediv_add_emod x d
  have hr0 : 0 ≤ Int.emod x d := Int.emod_nonneg x (ne_of_gt hd)
  have hrd : Int.emod x d < d := Int.emod_lt_of_pos x hd
  by_cases h : 2 * Int.emod x d ≤ d
  · refine ⟨Int.ediv x d, ?_, ?_⟩
    · linarith
    · linarith
  · refine ⟨Int.ediv x d + 1, ?_, ?_⟩
    · linarith
    · linarith

private lemma eisenstein_div_exists (u v : QuadraticAlgebra ℤ (-1) 1) (hv : v ≠ 0) :
    ∃ q : QuadraticAlgebra ℤ (-1) 1,
      (QuadraticAlgebra.norm (u - q * v)).natAbs < (QuadraticAlgebra.norm v).natAbs := by
  set d : ℤ := QuadraticAlgebra.norm v with hd_def
  have hd_pos : 0 < d := eisenstein_norm_pos_of_ne_zero hv
  set w : QuadraticAlgebra ℤ (-1) 1 := u * star v with hw_def
  obtain ⟨q1, hq1_lo, hq1_hi⟩ := exists_int_nearest w.re d hd_pos
  obtain ⟨q2, hq2_lo, hq2_hi⟩ := exists_int_nearest w.im d hd_pos
  set q : QuadraticAlgebra ℤ (-1) 1 := ⟨q1, q2⟩
  set r1 : ℤ := w.re - q1 * d
  set r2 : ℤ := w.im - q2 * d
  set t : QuadraticAlgebra ℤ (-1) 1 := ⟨r1, r2⟩
  have hprod : (u - q * v) * star v = t := by
    have hvstar : v * star v = algebraMap ℤ (QuadraticAlgebra ℤ (-1) 1) d :=
      (QuadraticAlgebra.algebraMap_norm_eq_mul_star v).symm
    calc
      (u - q * v) * star v = u * star v - q * (v * star v) := by ring
      _ = w - q * algebraMap ℤ (QuadraticAlgebra ℤ (-1) 1) d := by rw [hvstar]
      _ = t := by
        ext <;> simp [q, t, r1, r2]
  have hnorm_eq : QuadraticAlgebra.norm (u - q * v) * d = QuadraticAlgebra.norm t := by
    have h1 : QuadraticAlgebra.norm ((u - q * v) * star v) = QuadraticAlgebra.norm t :=
      congrArg QuadraticAlgebra.norm hprod
    rw [map_mul, QuadraticAlgebra.norm_star] at h1
    exact h1
  have hr1_sq : (2 * r1) * (2 * r1) ≤ d * d := by
    nlinarith
  have hr2_sq : (2 * r2) * (2 * r2) ≤ d * d := by
    nlinarith
  have ht_lt : QuadraticAlgebra.norm t < d * d := by
    have ht_eq : QuadraticAlgebra.norm t = r1 * r1 + r1 * r2 + r2 * r2 :=
      eisenstein_norm_formula t
    nlinarith [sq_nonneg (r1 - r2)]
  have hrem_lt : QuadraticAlgebra.norm (u - q * v) < d := by
    nlinarith
  have hrem_nn : 0 ≤ QuadraticAlgebra.norm (u - q * v) := eisenstein_norm_nonneg (u - q * v)
  refine ⟨q, ?_⟩
  omega

private lemma eisenstein_bezout {z : QuadraticAlgebra ℤ (-1) 1} (hz : z ≠ 0)
    (x : QuadraticAlgebra ℤ (-1) 1) :
    ∃ d a b : QuadraticAlgebra ℤ (-1) 1, d = a * z + b * x ∧ d ∣ z ∧ d ∣ x := by
  classical
  let P : ℕ → Prop := fun n =>
    0 < n ∧ ∃ a b : QuadraticAlgebra ℤ (-1) 1,
      (QuadraticAlgebra.norm (a * z + b * x)).natAbs = n
  have hex : ∃ n : ℕ, P n := by
    refine ⟨(QuadraticAlgebra.norm z).natAbs, ?_, 1, 0, by simp⟩
    have hpos := eisenstein_norm_pos_of_ne_zero hz
    omega
  let m : ℕ := Nat.find hex
  have hm : P m := Nat.find_spec hex
  rcases hm with ⟨hm_pos, a, b, hab⟩
  set d : QuadraticAlgebra ℤ (-1) 1 := a * z + b * x with hd_def
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, QuadraticAlgebra.norm_zero] at hab
    simp at hab
    omega
  have hd_dvd_z : d ∣ z := by
    obtain ⟨q, hq⟩ := eisenstein_div_exists z d hd_ne
    by_cases hrem : z - q * d = 0
    · refine ⟨q, ?_⟩
      calc
        z = q * d := sub_eq_zero.mp hrem
        _ = d * q := mul_comm q d
    · exfalso
      have hpos_rem : 0 < (QuadraticAlgebra.norm (z - q * d)).natAbs := by
        have hpos := eisenstein_norm_pos_of_ne_zero hrem
        omega
      have hlt_m : (QuadraticAlgebra.norm (z - q * d)).natAbs < m := by
        rw [← hab]
        exact hq
      have hP_rem : P (QuadraticAlgebra.norm (z - q * d)).natAbs := by
        refine ⟨hpos_rem, 1 - q * a, -(q * b), ?_⟩
        have hlin : (1 - q * a) * z + -(q * b) * x = z - q * d := by
          rw [hd_def]
          ring
        rw [hlin]
      exact Nat.find_min hex hlt_m hP_rem
  have hd_dvd_x : d ∣ x := by
    obtain ⟨q, hq⟩ := eisenstein_div_exists x d hd_ne
    by_cases hrem : x - q * d = 0
    · refine ⟨q, ?_⟩
      calc
        x = q * d := sub_eq_zero.mp hrem
        _ = d * q := mul_comm q d
    · exfalso
      have hpos_rem : 0 < (QuadraticAlgebra.norm (x - q * d)).natAbs := by
        have hpos := eisenstein_norm_pos_of_ne_zero hrem
        omega
      have hlt_m : (QuadraticAlgebra.norm (x - q * d)).natAbs < m := by
        rw [← hab]
        exact hq
      have hP_rem : P (QuadraticAlgebra.norm (x - q * d)).natAbs := by
        refine ⟨hpos_rem, -(q * a), 1 - q * b, ?_⟩
        have hlin : -(q * a) * z + (1 - q * b) * x = x - q * d := by
          rw [hd_def]
          ring
        rw [hlin]
      exact Nat.find_min hex hlt_m hP_rem
  exact ⟨d, a, b, rfl, hd_dvd_z, hd_dvd_x⟩

theorem Conjectures.Goldbach.EisensteinNormPrimeImpliesPrime : (by
    classical
    exact ∀ z : QuadraticAlgebra ℤ (-1) 1,
      (QuadraticAlgebra.norm z).natAbs.Prime → Prime z) := by
  classical
  intro z hzp
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, QuadraticAlgebra.norm_zero] at hzp
    exact hzp.ne_zero rfl
  have hzu : ¬ IsUnit z := by
    intro hu
    have h1 := (eisenstein_isUnit_iff_norm_natAbs_eq_one z).mp hu
    exact hzp.ne_one h1
  refine ⟨hz0, hzu, ?_⟩
  intro x y hxy
  obtain ⟨d, a, b, hd_eq, hd_dvd_z, hd_dvd_x⟩ := eisenstein_bezout hz0 x
  obtain ⟨w, hw⟩ := hd_dvd_z
  have hnorm_mul :
      (QuadraticAlgebra.norm z).natAbs =
        (QuadraticAlgebra.norm d).natAbs * (QuadraticAlgebra.norm w).natAbs := by
    rw [hw, map_mul, Int.natAbs_mul]
  have hd_norm_dvd : (QuadraticAlgebra.norm d).natAbs ∣ (QuadraticAlgebra.norm z).natAbs :=
    ⟨(QuadraticAlgebra.norm w).natAbs, hnorm_mul⟩
  rcases hzp.eq_one_or_self_of_dvd _ hd_norm_dvd with hd1 | hdz
  · right
    have hd_unit : IsUnit d := (eisenstein_isUnit_iff_norm_natAbs_eq_one d).mpr hd1
    rcases hd_unit.exists_left_inv with ⟨u, hu⟩
    obtain ⟨k, hk⟩ := hxy
    refine ⟨u * a * y + u * b * k, ?_⟩
    calc
      y = 1 * y := (one_mul y).symm
      _ = (u * d) * y := by rw [hu]
      _ = u * (a * z + b * x) * y := by rw [hd_eq]
      _ = z * (u * a * y) + u * b * (x * y) := by ring
      _ = z * (u * a * y) + u * b * (z * k) := by rw [hk]
      _ = z * (u * a * y + u * b * k) := by ring
  · left
    have hw1 : (QuadraticAlgebra.norm w).natAbs = 1 := by
      have hz_ne : (QuadraticAlgebra.norm z).natAbs ≠ 0 := hzp.ne_zero
      rw [hdz] at hnorm_mul
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz_ne) (by simpa using hnorm_mul.symm)
    have hw_unit : IsUnit w := (eisenstein_isUnit_iff_norm_natAbs_eq_one w).mpr hw1
    rcases hw_unit.exists_right_inv with ⟨u, hu⟩
    have hz_dvd_d : z ∣ d := by
      refine ⟨u, ?_⟩
      calc
        d = d * 1 := (mul_one d).symm
        _ = d * (w * u) := by rw [hu]
        _ = (d * w) * u := by ring
        _ = z * u := by rw [← hw]
    exact dvd_trans hz_dvd_d hd_dvd_x
