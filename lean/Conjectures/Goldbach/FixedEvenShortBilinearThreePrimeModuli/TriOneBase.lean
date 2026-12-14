import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriScale
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFiber

/- TriRanges -/
section

/-! Consequences of the common size hypotheses. For the lower bound on the
frequency quotient, we retain the shared factor D in both input constraints. -/

open Filter Real
namespace Tri

theorem l_big (C : ℝ) : ∀ᶠ x : ℕ in atTop, C ≤ L x :=
  ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.000001)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

theorem l_pow (x k : ℕ) : L x ^ k = (x:ℝ) ^ (0.000001 * (k:ℝ)) :=
  (Real.rpow_mul_natCast (Nat.cast_nonneg x) _ k).symm

namespace Scale

variable {x D Q U : ℕ} (h : Scale x D Q U)

include h

theorem x_pos : 0 < (x : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) h.hx)

theorem d_pos : 0 < (D : ℝ) := Nat.cast_pos.mpr h.hd

theorem q_pos : 0 < (Q : ℝ) := Nat.cast_pos.mpr h.hq

theorem u_pos : 0 < (U : ℝ) := Nat.cast_pos.mpr h.hu

theorem m_pos : 0 < M x U := div_pos h.x_pos h.u_pos

theorem f_pos : 0 < F Q U := div_pos h.u_pos h.q_pos

theorem b_pos : 0 < B x D Q U :=
  div_pos (mul_pos h.q_pos (pow_pos h.d_pos 2)) h.m_pos

private theorem lower {t α : ℝ} (ht : 0 < t) (hl : α * log x ≤ log t) :
    (x:ℝ)^α ≤ t := by
  apply (log_le_log_iff (rpow_pos_of_pos h.x_pos _) ht).mp
  rwa [log_rpow h.x_pos]

private theorem upper {t α : ℝ} (ht : 0 < t) (hl : log t ≤ α * log x) :
    t ≤ (x:ℝ)^α := by
  apply (log_le_log_iff ht (rpow_pos_of_pos h.x_pos _)).mp
  rwa [log_rpow h.x_pos]

private theorem logs :
    0.14868 * log x ≤ log D ∧ log D ≤ 0.151 * log x ∧
    0.500001 * log x ≤ log D + log Q ∧ log D + log Q ≤ 0.547 * log x ∧
    0.49998 * log x ≤ log U + log D / 2 ∧ log U ≤ 0.435 * log x := by
  have h₁ := log_le_log (rpow_pos_of_pos h.x_pos _) h.dlo
  have h₂ := log_le_log h.d_pos h.dhi
  have h₃ := log_le_log (rpow_pos_of_pos h.x_pos _) h.qlo
  have h₄ := log_le_log (mul_pos h.d_pos h.q_pos) h.qhi
  have h₅ := log_le_log (rpow_pos_of_pos h.x_pos _) h.ulo
  have h₆ := log_le_log h.u_pos h.uhi
  rw [log_rpow h.x_pos] at h₁ h₂ h₃ h₄ h₅ h₆
  rw [log_mul h.d_pos.ne' h.q_pos.ne'] at h₃ h₄
  rw [log_mul h.u_pos.ne' (sqrt_pos_of_pos h.d_pos).ne', log_sqrt h.d_pos.le] at h₅
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

theorem q_lower : (x:ℝ)^(0.349:ℝ) ≤ Q := by
  apply h.lower h.q_pos
  obtain ⟨_, hd, hq, _⟩ := h.logs
  linarith only [hd, hq, log_natCast_nonneg x]

theorem q_upper : (Q:ℝ) ≤ (x:ℝ)^(0.39832:ℝ) := by
  apply h.upper h.q_pos
  obtain ⟨hd, _, _, hq, _⟩ := h.logs
  linarith only [hd, hq]

theorem u_lower : (x:ℝ)^(0.42448:ℝ) ≤ U := by
  apply h.lower h.u_pos
  obtain ⟨_, hd, _, _, hu, _⟩ := h.logs
  linarith only [hd, hu]

private theorem log_m : log (M x U) = log x - log U := log_div h.x_pos.ne' h.u_pos.ne'

theorem m_lower : (x:ℝ)^(0.565:ℝ) ≤ M x U := by
  apply h.lower h.m_pos
  rw [h.log_m]
  obtain ⟨_, _, _, _, _, hu⟩ := h.logs
  linarith only [hu]

theorem m_upper : M x U ≤ (x:ℝ)^(0.57552:ℝ) := by
  apply h.upper h.m_pos
  rw [h.log_m]
  obtain ⟨_, hd, _, _, hu, _⟩ := h.logs
  linarith only [hd, hu]

theorem f_lower : (x:ℝ)^(0.02730:ℝ) ≤ F Q U := by
  apply h.lower h.f_pos
  rw [F, log_div h.u_pos.ne' h.q_pos.ne']
  obtain ⟨hd, _, _, hq, hu, _⟩ := h.logs
  linarith only [hd, hq, hu, log_natCast_nonneg x]

theorem f_upper : F Q U ≤ (x:ℝ)^(0.086:ℝ) := by
  apply h.upper h.f_pos
  rw [F, log_div h.u_pos.ne' h.q_pos.ne']
  obtain ⟨_, hd, hq, _, _, hu⟩ := h.logs
  linarith only [hd, hq, hu, log_natCast_nonneg x]

private theorem log_b : log (B x D Q U) = log Q + 2 * log D - (log x - log U) := by
  rw [B, log_div (mul_pos h.q_pos (pow_pos h.d_pos 2)).ne' h.m_pos.ne',
    log_mul h.q_pos.ne' (pow_pos h.d_pos 2).ne', log_pow, h.log_m]
  norm_num

theorem b_lower : (x:ℝ)^(0.073:ℝ) ≤ B x D Q U := by
  apply h.lower h.b_pos
  rw [h.log_b]
  obtain ⟨hd, _, hq, _, hu, _⟩ := h.logs
  linarith only [hd, hq, hu, log_natCast_nonneg x]

theorem b_upper : B x D Q U ≤ (x:ℝ)^(0.133:ℝ) := by
  apply h.upper h.b_pos
  rw [h.log_b]
  obtain ⟨_, hd, _, hq, _, hu⟩ := h.logs
  linarith only [hd, hq, hu]

theorem qdd : (Q:ℝ) * (D:ℝ)^2 ≤ (x:ℝ)^(0.698:ℝ) := by
  apply h.upper (mul_pos h.q_pos (pow_pos h.d_pos 2))
  rw [log_mul h.q_pos.ne' (pow_pos h.d_pos 2).ne', log_pow]
  push_cast
  obtain ⟨_, hd, _, hq, _⟩ := h.logs
  linarith only [hd, hq]

theorem mdq : (x:ℝ)^(0.018:ℝ) ≤ M x U / ((Q:ℝ)*D) := by
  apply h.lower (div_pos h.m_pos (mul_pos h.q_pos h.d_pos))
  rw [log_div h.m_pos.ne' (mul_pos h.q_pos h.d_pos).ne',
    log_mul h.q_pos.ne' h.d_pos.ne', h.log_m]
  obtain ⟨_, _, _, hq, _, hu⟩ := h.logs
  linarith only [hq, hu]

end Scale
end Tri

end

/- TriOneBase -/
section

/-! Small factors and the prime interval in the second dispersion. -/

open Finset
namespace Tri.Cluster

variable {x D Q U E p t j : ℕ} (h : Cluster x D Q U E p t j)

include h

theorem ep : 0 < (E : ℝ) := Nat.cast_pos.mpr h.he

theorem pp : 0 < (p : ℝ) := Nat.cast_pos.mpr h.hp

theorem jp : 0 < (j : ℝ) := Nat.cast_pos.mpr h.hj

theorem tp : 0 < (t : ℝ) := Nat.cast_pos.mpr (mem_filter.mp h.ht).2.1.pos

theorem f_lt_d : F Q U < D := by
  have hx : (1:ℝ) < x := by exact_mod_cast (show 1 < x from h.hx)
  exact h.toScale.f_upper.trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num : (0.086:ℝ) < 0.14868)).trans_le h.dlo)

theorem j_lt : j < D := by
  have e : (1:ℝ) ≤ E := by exact_mod_cast h.he
  have r : (1:ℝ) ≤ p := by exact_mod_cast h.hp
  have z : (j:ℝ) ≤ E * (p:ℝ) * j := le_mul_of_one_le_left h.jp.le (one_le_mul_of_one_le_of_one_le e r)
  exact_mod_cast (z.trans h.size).trans_lt h.f_lt_d

theorem p_lt : p < D := by
  have e : (1:ℝ) ≤ E := by exact_mod_cast h.he
  have r : (1:ℝ) ≤ j := by exact_mod_cast h.hj
  have z : (p:ℝ) ≤ E * (p:ℝ) * j :=
    (le_mul_of_one_le_left h.pp.le e).trans (le_mul_of_one_le_right (mul_nonneg h.ep.le h.pp.le) r)
  exact_mod_cast (z.trans h.size).trans_lt h.f_lt_d

theorem s_coprime_j {s : ℕ} (hs : s ∈ sset x D) : s.Coprime j := by
  obtain ⟨hI, hP, _⟩ := mem_filter.mp hs
  exact hP.coprime_iff_not_dvd.mpr fun e =>
    (h.j_lt.trans_le (mem_Ico.mp hI).1).not_ge (Nat.le_of_dvd h.hj e)

theorem s_coprime_p {s : ℕ} (hs : s ∈ sset x D) : s.Coprime p := by
  obtain ⟨hI, hP, _⟩ := mem_filter.mp hs
  exact hP.coprime_iff_not_dvd.mpr fun e =>
    (h.p_lt.trans_le (mem_Ico.mp hI).1).not_ge (Nat.le_of_dvd h.hp e)

theorem s_coprime_A {s : ℕ} (hs : s ∈ sset x D) : s.Coprime (E*(2*x)) := by
  obtain ⟨_, hP, hC⟩ := mem_filter.mp hs
  exact Nat.coprime_mul_iff_right.mpr ⟨hP.coprime_iff_not_dvd.mpr fun e =>
    hP.coprime_iff_not_dvd.mp hC (h.bad s hP e), hC⟩

theorem s_coprime_t {s : ℕ} (hs : s ∈ (sset x D).erase t) : s.Coprime t :=
  (Nat.coprime_primes (mem_filter.mp (mem_erase.mp hs).2).2.1 (mem_filter.mp h.ht).2.1).mpr
    (mem_erase.mp hs).1

omit h in
theorem s_odd {s : ℕ} (hs : s ∈ sset x D) : Odd s :=
  Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp (mem_filter.mp hs).2.2).1

end Tri.Cluster

end
