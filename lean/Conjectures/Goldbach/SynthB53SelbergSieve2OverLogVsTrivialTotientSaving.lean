import Mathlib

theorem Conjectures.Goldbach.SynthB53SelbergSieve2OverLogVsTrivialTotientSaving : (letI := Classical.propDecidable;
∀ (x alpha phi_q c0 : ℝ),
  1 < x → 0 < alpha → alpha < 1 → 0 < c0 → c0 ≤ 1 →
  let q : ℝ := x ^ alpha
  c0 * q ≤ phi_q →
  let BT : ℝ := 2 * x / (phi_q * Real.log (x / q))
  let T : ℝ := x / q
  (BT < T ↔ 2 * q / phi_q < (1 - alpha) * Real.log x) ∧
  (2 / (c0 * (1 - alpha)) < Real.log x → BT / T < 1)) := by
  intro x alpha phi_q c0 hx ha ha1 hc0 hc01 q hqphi BT T
  have hx0 : (0 : ℝ) < x := by linarith
  have hqdef : q = x ^ alpha := rfl
  have hq0 : (0 : ℝ) < q := by
    rw [hqdef]
    exact Real.rpow_pos_of_pos hx0 _
  have hphi0 : (0 : ℝ) < phi_q := lt_of_lt_of_le (by positivity : (0 : ℝ) < c0 * q) hqphi
  have hlogq : Real.log q = alpha * Real.log x := by
    rw [hqdef, Real.log_rpow hx0]
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos hx
  have hL : Real.log (x / q) = (1 - alpha) * Real.log x := by
    rw [Real.log_div hx0.ne' hq0.ne', hlogq]
    ring
  have hLpos : (0 : ℝ) < Real.log (x / q) := by
    rw [hL]
    nlinarith [hlogx]
  have hT0 : (0 : ℝ) < T := by
    rw [show T = x / q from rfl]
    positivity
  have hratio : BT / T = 2 * q / (phi_q * Real.log (x / q)) := by
    rw [show BT = 2 * x / (phi_q * Real.log (x / q)) from rfl, show T = x / q from rfl]
    field_simp <;> ring
  constructor
  · constructor
    · intro h
      have h1 : BT / T < 1 := (div_lt_one hT0).mpr h
      rw [hratio, hL] at h1
      rw [div_lt_one (by positivity : (0 : ℝ) < phi_q * ((1 - alpha) * Real.log x))] at h1
      rw [div_lt_iff₀ hphi0]
      nlinarith [h1]
    · intro h
      have h1 : 2 * q / (phi_q * ((1 - alpha) * Real.log x)) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < phi_q * ((1 - alpha) * Real.log x))]
        rw [div_lt_iff₀ hphi0] at h
        nlinarith [h]
      have h2 : BT / T < 1 := by
        rw [hratio, hL]
        exact h1
      exact (div_lt_one hT0).mp h2
  · intro hbig
    have h1 : 2 * q / (phi_q * Real.log (x / q)) ≤ 2 / (c0 * ((1 - alpha) * Real.log x)) := by
      rw [hL]
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < phi_q * ((1 - alpha) * Real.log x))
        (by positivity : (0 : ℝ) < c0 * ((1 - alpha) * Real.log x))]
      nlinarith [hqphi, hlogx, ha1, hc0]
    rw [hratio]
    have h2 : 2 / (c0 * ((1 - alpha) * Real.log x)) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℝ) < c0 * ((1 - alpha) * Real.log x))]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < c0 * (1 - alpha))] at hbig
      nlinarith [hbig]
    linarith [h1, h2]
