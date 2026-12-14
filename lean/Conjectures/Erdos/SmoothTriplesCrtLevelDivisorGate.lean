import Mathlib

theorem Conjectures.Erdos.SmoothTriplesCrtLevelDivisorGate : (by
  classical
  exact ∀ (c q d x y t : ℤ), 0 < c → d ∣ q → d ∣ t^2 - 1 →
    c * q ∣ (x - c * t) * (y + c * t) - 1 →
    (¬ c ∣ x - 1) → (¬ c ∣ x + 1) →
    let A := (x * y - 1) / c - c
    let F := A^2 - (x - y)^2
    F ≠ 0 ∧ d ∣ F) := by
  classical
  intro c q d x y t hc hdq hdt hE hx1 hx2
  show ((x * y - 1) / c - c) ^ 2 - (x - y) ^ 2 ≠ 0 ∧
    d ∣ ((x * y - 1) / c - c) ^ 2 - (x - y) ^ 2
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hcE : c ∣ (x - c * t) * (y + c * t) - 1 := by
    obtain ⟨k, hk⟩ := hE
    exact ⟨q * k, by rw [hk]; ring⟩
  have h1m : c ∣ c * (t * (x - y)) := ⟨t * (x - y), rfl⟩
  have h2m : c ∣ c ^ 2 * t ^ 2 := ⟨c * t ^ 2, by ring⟩
  have hc_dvd : c ∣ x * y - 1 := by
    have hxy : x * y - 1 =
        ((x - c * t) * (y + c * t) - 1) - c * (t * (x - y)) + c ^ 2 * t ^ 2 := by
      ring
    rw [hxy]
    exact dvd_add (dvd_sub hcE h1m) h2m
  obtain ⟨u, hu⟩ := hc_dvd
  have hu_div : (x * y - 1) / c = u :=
    Int.ediv_eq_of_eq_mul_left hc0 (by rw [hu, mul_comm])
  rw [hu_div]
  have hEeq : (x - c * t) * (y + c * t) - 1 =
      c * (u + t * (x - y) - c * t ^ 2) := by
    have hxy : (x - c * t) * (y + c * t) - 1 =
        (x * y - 1) + c * (t * (x - y)) - c ^ 2 * t ^ 2 := by ring
    rw [hxy, hu]
    ring
  have hcdE : c * d ∣ (x - c * t) * (y + c * t) - 1 := by
    obtain ⟨k, hk⟩ := hE
    obtain ⟨k', hk'⟩ := hdq
    exact ⟨k' * k, by rw [hk, hk']; ring⟩
  have hw : d ∣ u + t * (x - y) - c * t ^ 2 := by
    obtain ⟨k, hk⟩ := hcdE
    refine ⟨k, ?_⟩
    have hcwk : c * (u + t * (x - y) - c * t ^ 2) = c * (d * k) := by
      calc c * (u + t * (x - y) - c * t ^ 2)
          = (x - c * t) * (y + c * t) - 1 := hEeq.symm
        _ = c * d * k := hk
        _ = c * (d * k) := by ring
    exact mul_left_cancel₀ hc0 hcwk
  obtain ⟨k1, hk1⟩ := hdt
  have hA : d ∣ (u - c) + t * (x - y) := by
    obtain ⟨k, hk⟩ := hw
    refine ⟨k + c * k1, ?_⟩
    have hsq : (u - c) + t * (x - y) =
        (u + t * (x - y) - c * t ^ 2) + c * (t ^ 2 - 1) := by ring
    rw [hsq, hk, hk1]
    ring
  have hFdvd : d ∣ (u - c) ^ 2 - (x - y) ^ 2 := by
    obtain ⟨k, hk⟩ := hA
    refine ⟨k * ((u - c) - t * (x - y)) + (x - y) ^ 2 * k1, ?_⟩
    have hfac : (u - c) ^ 2 - (x - y) ^ 2 =
        ((u - c) + t * (x - y)) * ((u - c) - t * (x - y)) +
          (x - y) ^ 2 * (t ^ 2 - 1) := by ring
    rw [hfac, hk, hk1]
    ring
  refine ⟨?_, hFdvd⟩
  intro hF0
  have hsq : (u - c) ^ 2 - (x - y) ^ 2 =
      ((u - c) - (x - y)) * ((u - c) + (x - y)) := by ring
  rw [hsq] at hF0
  rcases mul_eq_zero.mp hF0 with hz | hz
  · have hu' : u = x - y + c := by linarith
    have hp : (x + c) * (y - c) = 1 := by
      linear_combination hu + c * hu'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hp with h | h
    · exact hx1 ⟨-1, by linarith⟩
    · exact hx2 ⟨-1, by linarith⟩
  · have hu' : u = y - x + c := by linarith
    have hp : (x - c) * (y + c) = 1 := by
      linear_combination hu + c * hu'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hp with h | h
    · exact hx1 ⟨1, by linarith⟩
    · exact hx2 ⟨1, by linarith⟩
