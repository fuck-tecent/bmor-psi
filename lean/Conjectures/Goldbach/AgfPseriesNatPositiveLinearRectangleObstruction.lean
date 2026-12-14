import Mathlib

open PowerSeries

private theorem rect_unit {u : PowerSeries ℕ} (hu : IsUnit u) : u = 1 := by
  obtain ⟨v, hv⟩ := isUnit_iff_dvd_one.mp hu
  have hc : constantCoeff u * constantCoeff v = 1 := by
    rw [← map_mul, ← hv, map_one]
  obtain ⟨hu0, hv0⟩ := mul_eq_one.mp hc
  ext n
  by_cases hn : n = 0
  · subst n
    simp [coeff_zero_eq_constantCoeff, hu0]
  have h : coeff n u * coeff 0 v ≤ coeff n (u * v) := by
    rw [coeff_mul]
    exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => coeff ij.1 u * coeff ij.2 v)
      (fun _ _ => Nat.zero_le _) (show (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n by simp)
  rw [coeff_zero_eq_constantCoeff, hv0, mul_one, ← hv] at h
  rw [coeff_one, ite_eq_right hn] at h ⊢
  exact Nat.eq_zero_of_le_zero h

private theorem rect_X {g : PowerSeries ℕ} (hg : Irreducible g)
    (h : constantCoeff g = 0) : g = X := by
  obtain ⟨u, he⟩ := X_dvd_iff.mpr h
  rcases hg.isUnit_or_isUnit he with hx | hu
  · have := congrArg constantCoeff (rect_unit hx)
    simp at this
  · rw [he, rect_unit hu, mul_one]

private theorem rect_nonunit (a : ℕ) (ha : 0 < a) :
    ¬ IsUnit (1 + C a * X : PowerSeries ℕ) := by
  intro h
  have he := congrArg (coeff 1) (rect_unit h)
  simp [coeff_one] at he
  omega

private theorem rect_mul (a b : ℕ) :
    (1 + C a * X : PowerSeries ℕ) * (1 + C b * X) =
      1 + C (a + b) * X + C (a * b) * X ^ 2 := by
  rw [map_add, map_mul]
  ring

theorem Conjectures.Goldbach.AgfPseriesNatPositiveLinearRectangleObstruction : (by
  classical
  exact ∀ t : ℕ, 1 ≤ t →
    let f : PowerSeries ℕ :=
      (1 : PowerSeries ℕ) + (PowerSeries.C (3 * t + 2) : PowerSeries ℕ) * PowerSeries.X +
      (PowerSeries.C (2 * t * (t + 1)) : PowerSeries ℕ) * PowerSeries.X ^ 2
    ¬ Irreducible f ∧
    ¬ ∃ g h : PowerSeries ℕ, Irreducible g ∧ Irreducible h ∧ g + h = f) := by
  intro t ht f
  have h1 : f = (1 + C t * X) * (1 + C (2*t+2) * X) := by
    rw [rect_mul, show t + (2*t+2) = 3*t+2 by ring,
        show t * (2*t+2) = 2*t*(t+1) by ring]
  have h2 : f = X + (1 + C (t+1) * X) * (1 + C (2*t) * X) := by
    rw [rect_mul, show (t+1) * (2*t) = 2*t*(t+1) by ring]
    unfold f
    rw [show 3*t+2 = ((t+1)+2*t)+1 by ring, map_add, map_one]
    ring
  constructor
  · intro hi
    exact (hi.isUnit_or_isUnit h1).elim (rect_nonunit _ ht) (rect_nonunit _ (by omega))
  · rintro ⟨g, h, hg, hh, he⟩
    have bad (u : PowerSeries ℕ) (hu : Irreducible u) (hxu : X + u = f) : False := by
      have hu' : u = (1 + C (t+1) * X) * (1 + C (2*t) * X) := by
        ext n
        have e := congrArg (coeff n) (hxu.trans h2)
        rw [map_add, map_add] at e
        exact Nat.add_left_cancel e
      exact (hu.isUnit_or_isUnit hu').elim (rect_nonunit _ (by omega)) (rect_nonunit _ (by omega))
    have hc : constantCoeff g + constantCoeff h = 1 := by
      rw [← map_add, he]
      simp [f]
    rcases (show constantCoeff g = 0 ∨ constantCoeff h = 0 by omega) with h0 | h0
    · rw [rect_X hg h0] at he
      exact bad h hh he
    · rw [rect_X hh h0, add_comm] at he
      exact bad g hg he
