import Mathlib

namespace Conjectures.Goldbach.SynthB50PaleyBrauerLandauExtremalGateAux

theorem l1 (D h w eps : ℝ) (hD : 4 ≤ D) (hh : 0 < h) (hw2 : 2 ≤ w) (hw6 : w ≤ 6)
    (hl : ((1 : ℝ) / 2 - eps) * Real.log D ≤ Real.log h)
    (hu : Real.log h ≤ ((1 : ℝ) / 2 + eps) * Real.log D) :
    (D ^ ((1 : ℝ) / 2 - eps) ≤ h ∧ h ≤ D ^ ((1 : ℝ) / 2 + eps)) ∧
    ((Real.pi / 3) * D ^ (-eps) ≤ 2 * Real.pi * h / (w * Real.sqrt D) ∧
      2 * Real.pi * h / (w * Real.sqrt D) ≤ Real.pi * D ^ eps) := by
  have hD0 : 0 < D := by linarith
  have hw0 : 0 < w := by linarith
  have p1 : D ^ ((1 : ℝ) / 2 - eps) ≤ h := by
    calc D ^ ((1 : ℝ) / 2 - eps) = Real.exp (Real.log D * ((1 : ℝ) / 2 - eps)) :=
          Real.rpow_def_of_pos hD0 _
      _ ≤ Real.exp (Real.log h) :=
          Real.exp_le_exp.mpr (by linarith [mul_comm (Real.log D) ((1 : ℝ) / 2 - eps)])
      _ = h := Real.exp_log hh
  have p2 : h ≤ D ^ ((1 : ℝ) / 2 + eps) := by
    calc h = Real.exp (Real.log h) := (Real.exp_log hh).symm
      _ ≤ Real.exp (Real.log D * ((1 : ℝ) / 2 + eps)) :=
          Real.exp_le_exp.mpr (by linarith [mul_comm (Real.log D) ((1 : ℝ) / 2 + eps)])
      _ = D ^ ((1 : ℝ) / 2 + eps) := (Real.rpow_def_of_pos hD0 _).symm
  have hs : Real.sqrt D = D ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow D
  have hsq : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD0
  have e1 : D ^ ((1 : ℝ) / 2 - eps) = Real.sqrt D * D ^ (-eps) := by
    rw [hs, ← Real.rpow_add hD0]
    congr 1
  have e2 : D ^ ((1 : ℝ) / 2 + eps) = Real.sqrt D * D ^ eps := by
    rw [hs, ← Real.rpow_add hD0]
  have ha : 0 < D ^ (-eps) := Real.rpow_pos_of_pos hD0 _
  have hb : 0 < D ^ eps := Real.rpow_pos_of_pos hD0 _
  have hpi := Real.pi_pos
  have q1 := p1
  have q2 := p2
  rw [e1] at q1
  rw [e2] at q2
  refine ⟨⟨p1, p2⟩, ?_, ?_⟩
  · rw [le_div_iff₀ (mul_pos hw0 hsq)]
    nlinarith [mul_le_mul_of_nonneg_left hw6 (mul_pos hpi (mul_pos hsq ha)).le,
      mul_le_mul_of_nonneg_left q1 hpi.le]
  · rw [div_le_iff₀ (mul_pos hw0 hsq)]
    nlinarith [mul_le_mul_of_nonneg_left hw2 (mul_pos hpi (mul_pos hsq hb)).le,
      mul_le_mul_of_nonneg_left q2 hpi.le]

end Conjectures.Goldbach.SynthB50PaleyBrauerLandauExtremalGateAux

theorem Conjectures.Goldbach.SynthB50PaleyBrauerLandauExtremalGate : (letI := Classical.propDecidable;
∀ (D h w eps_bs q c_P C_PV x psi_x beta eps_ls c0 M : ℝ),
  4 ≤ D → 0 < h → 2 ≤ w → w ≤ 6 → 0 < eps_bs → eps_bs < (1 : ℝ) / 2 →
  (((1 : ℝ) / 2 - eps_bs) * Real.log D ≤ Real.log h ∧ Real.log h ≤ ((1 : ℝ) / 2 + eps_bs) * Real.log D) →
  Real.exp (Real.exp 1) ≤ q → 0 < c_P → c_P ≤ C_PV →
  1 ≤ x → (1 : ℝ) / 2 < beta → 0 < eps_ls → eps_ls < beta - (1 : ℝ) / 2 → 0 < c0 → 0 < M →
  (c0 * x ^ (beta - eps_ls) ≤ |psi_x - x|) →
  ((M / c0) ^ (1 / (beta - (1 : ℝ) / 2 - eps_ls)) < x) →
  let L1 : ℝ := 2 * Real.pi * h / (w * Real.sqrt D);
  ((Real.pi / 3) * D ^ (-eps_bs) ≤ L1 ∧ L1 ≤ Real.pi * D ^ eps_bs) ∧
  (c_P * Real.sqrt q * Real.log (Real.log q) < C_PV * Real.sqrt q * Real.log q) ∧
  (M * Real.sqrt x < |psi_x - x|)) := by
  intro D h w eps_bs q c_P C_PV x psi_x beta eps_ls c0 M hD hh hw2 hw6 he he2 hlu hq hcP hcle hx hbeta hels hels2 hc0 hM hlow hlt L1
  refine ⟨(Conjectures.Goldbach.SynthB50PaleyBrauerLandauExtremalGateAux.l1 D h w eps_bs hD hh hw2 hw6 hlu.1 hlu.2).2, ?_, ?_⟩
  · have hq0 : 0 < q := lt_of_lt_of_le (Real.exp_pos _) hq
    have hL : Real.exp 1 ≤ Real.log q := by
      rw [Real.le_log_iff_exp_le hq0]
      exact hq
    have hL0 : 0 < Real.log q := lt_of_lt_of_le (Real.exp_pos 1) hL
    have hLL : Real.log (Real.log q) < Real.log q := by
      have h1 := Real.log_le_sub_one_of_pos hL0
      linarith
    have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
    have a1 : c_P * Real.log (Real.log q) < c_P * Real.log q := mul_lt_mul_of_pos_left hLL hcP
    have a2 : c_P * Real.log q ≤ C_PV * Real.log q := mul_le_mul_of_nonneg_right hcle hL0.le
    have a3 := mul_lt_mul_of_pos_right (lt_of_lt_of_le a1 a2) hsq
    have e1 : c_P * Real.sqrt q * Real.log (Real.log q) = c_P * Real.log (Real.log q) * Real.sqrt q := by ring
    have e2 : C_PV * Real.sqrt q * Real.log q = C_PV * Real.log q * Real.sqrt q := by ring
    rw [e1, e2]
    exact a3
  · have hg : 0 < beta - (1 : ℝ) / 2 - eps_ls := by linarith
    have hy : 0 < M / c0 := div_pos hM hc0
    have hx0 : 0 < x := by linarith
    have h1 : M / c0 < x ^ (beta - (1 : ℝ) / 2 - eps_ls) := by
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hy.le _) hlt hg
      rw [← Real.rpow_mul hy.le, one_div_mul_cancel hg.ne', Real.rpow_one] at h2
      exact h2
    have h3 : M < c0 * x ^ (beta - (1 : ℝ) / 2 - eps_ls) := by
      rw [div_lt_iff₀ hc0] at h1
      linarith
    have e : x ^ (beta - eps_ls) = x ^ (beta - (1 : ℝ) / 2 - eps_ls) * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
      congr 1
      ring
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    calc M * Real.sqrt x < c0 * x ^ (beta - (1 : ℝ) / 2 - eps_ls) * Real.sqrt x :=
          mul_lt_mul_of_pos_right h3 hsx
      _ = c0 * x ^ (beta - eps_ls) := by rw [e]; ring
      _ ≤ |psi_x - x| := hlow
