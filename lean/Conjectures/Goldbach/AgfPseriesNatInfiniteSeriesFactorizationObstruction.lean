import Mathlib.RingTheory.PowerSeries.Basic

open PowerSeries

private theorem term_le_product (p q : PowerSeries ℕ) (i j : ℕ) :
    coeff i p * coeff j q ≤ coeff (i+j) (p*q) := by
  rw [coeff_mul]
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ => coeff x.1 p * coeff x.2 q)
    (fun _ _ => Nat.zero_le _) (a := (i,j)) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

private theorem nonunit_of_term {p : PowerSeries ℕ} (i : ℕ) (hi : i ≠ 0)
    (hp : coeff i p ≠ 0) : ¬ IsUnit p := by
  intro hu
  obtain ⟨q,hq⟩ := hu.exists_right_inv
  have h0 := congrArg constantCoeff hq
  rw [map_mul, map_one] at h0
  have he := Nat.eq_one_of_mul_eq_one_left h0
  have hb := term_le_product p q i 0
  rw [hq, Nat.add_zero, coeff_one, ite_eq_right hi, coeff_zero_eq_constantCoeff_apply,
    he, mul_one] at hb
  exact hp (Nat.eq_zero_of_le_zero hb)

private theorem zero_terms {p : PowerSeries ℕ} (h : Irreducible p)
    (h0 : coeff 0 p = 0) (h1 : coeff 1 p = 0) : False := by
  rw [coeff_zero_eq_constantCoeff_apply] at h0
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr h0
  rw [hq, coeff_one_mul, coeff_X, constantCoeff_X] at h1
  have hz : constantCoeff q = 0 := by simpa using h1
  rcases h.isUnit_or_isUnit hq with hu | hu
  · have hh := isUnit_constantCoeff _ hu
    simp at hh
  · have hh := isUnit_constantCoeff _ hu
    simp [hz] at hh


theorem Conjectures.Goldbach.AgfPseriesNatInfiniteSeriesFactorizationObstruction : (by
  classical
  exact
    let f : PowerSeries ℕ := PowerSeries.mk (fun n =>
      if n = 0 then 1 else if n = 2 then 1 else if Even n then 2 else 0)
    let u : PowerSeries ℕ := (1 : PowerSeries ℕ) + PowerSeries.X ^ 2
    let v : PowerSeries ℕ := PowerSeries.mk (fun n =>
      if n = 0 then 1 else if n % 4 = 0 then 2 else 0)
    f = u * v ∧ ¬ Irreducible f ∧
    ¬ ∃ g h : PowerSeries ℕ, Irreducible g ∧ Irreducible h ∧ g + h = f) := by
  intro f u v
  have he : f = u * v := by
    apply PowerSeries.ext
    intro n
    unfold f u v
    rw [add_mul, one_mul, map_add, coeff_X_pow_mul']
    simp only [coeff_mk, Nat.even_iff]
    split_ifs <;> omega
  refine ⟨he, ?_, ?_⟩
  · intro hirr
    rcases hirr.isUnit_or_isUnit he with hu | hv
    · apply nonunit_of_term 2 (by decide) _ hu
      simp [u, coeff_one, coeff_X_pow]
    · apply nonunit_of_term 4 (by decide) _ hv
      simp [v]
  · rintro ⟨g,h,hg,hh,hs⟩
    have h0 : coeff 0 g + coeff 0 h = 1 := by
      rw [← map_add, hs]
      simp only [f, coeff_mk, ↓reduceIte]
    have h1 : coeff 1 g + coeff 1 h = 0 := by
      rw [← map_add, hs]
      simp only [f, coeff_mk, Nat.even_iff]
      decide
    by_cases hz : coeff 0 g = 0
    · exact zero_terms hg hz (by omega)
    · exact zero_terms hh (by omega) (by omega)
