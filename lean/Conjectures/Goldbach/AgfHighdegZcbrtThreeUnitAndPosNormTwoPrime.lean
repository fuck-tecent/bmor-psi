import Mathlib

open Polynomial

set_option maxHeartbeats 800000 in

theorem Conjectures.Goldbach.AgfHighdegZcbrtThreeUnitAndPosNormTwoPrime : (by
  classical
  exact
    let I : Ideal (Polynomial ℤ) := Ideal.span {Polynomial.X ^ 3 - Polynomial.C 3}
    let mk3 : ℤ → ℤ → ℤ → Polynomial ℤ ⧸ I := fun a b c =>
      Ideal.Quotient.mk I (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2)
    let norm3 : ℤ → ℤ → ℤ → ℤ := fun a b c => a ^ 3 + 3 * b ^ 3 + 9 * c ^ 3 - 9 * a * b * c
    (norm3 4 3 2 = 1 ∧ IsUnit (mk3 4 3 2)) ∧
    (norm3 2 1 1 = 2 ∧ Prime (mk3 2 1 1))) := by
  let I : Ideal ℤ[X] := Ideal.span {X ^ 3 - C 3}
  let q := Ideal.Quotient.mk I
  let x := q X
  have hx : x ^ 3 = 3 := by
    have he : q (X ^ 3 - C 3) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    norm_num [map_sub, map_pow] at he
    exact sub_eq_zero.mp he
  have hne : x - 1 ≠ 0 := by
    intro h
    have he : q (X - 1) = 0 := by simpa [map_sub, x] using h
    have hd : X ^ 3 - C (3 : ℤ) ∣ X - 1 :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
    have hd0 := eval_dvd (x := (0 : ℤ)) hd
    norm_num at hd0
  have h2 : x - 1 ∣ 2 := by
    refine ⟨x ^ 2 + x + 1, ?_⟩
    linear_combination -hx
  have hiff (p : ℤ[X]) : x - 1 ∣ q p ↔ 2 ∣ p.eval 1 := by
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      have he : q (p - (X - 1) * r) = 0 := by
        rw [map_sub, map_mul, map_sub, map_one, hy]
        exact sub_self _
      have hd : X ^ 3 - C (3 : ℤ) ∣ p - (X - 1) * r :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
      have h1 := eval_dvd (x := (1 : ℤ)) hd
      norm_num at h1
      omega
    · intro h
      have hsub : x - 1 ∣ q p - q (C (p.eval 1)) := by
        simpa [x] using map_dvd q (X_sub_C_dvd_sub_C_eval (a := 1) (p := p))
      have hc : (2 : ℤ[X] ⧸ I) ∣ q (C (p.eval 1)) := by
        simpa [map_ofNat] using map_dvd q (map_dvd C h)
      exact (dvd_sub_left (h2.trans hc)).mp hsub
  have hp : Prime (x - 1) := by
    refine ⟨hne, ?_, ?_⟩
    · intro hu
      have h := (hiff 1).mp hu.dvd
      norm_num at h
    · intro y z
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      change x - 1 ∣ q p * q r → x - 1 ∣ q p ∨ x - 1 ∣ q r
      rw [← map_mul, hiff, hiff, hiff, eval_mul]
      exact (show Prime (2 : ℤ) by norm_num).dvd_or_dvd
  have hu : IsUnit (4 + 3*x + 2*x^2) := by
    apply IsUnit.of_mul_eq_one (x^2 - 2)
    linear_combination (2*x + 3)*hx
  have he : 2 + x + x^2 = (x - 1)*(4 + 3*x + 2*x^2) := by
    linear_combination -2*hx
  refine ⟨⟨by norm_num, ?_⟩, by norm_num, ?_⟩
  · simpa [x, q, map_ofNat] using hu
  · have h := (prime_mul_isUnit hu).mpr hp
    rw [← he] at h
    simpa [x, q, map_ofNat] using h
