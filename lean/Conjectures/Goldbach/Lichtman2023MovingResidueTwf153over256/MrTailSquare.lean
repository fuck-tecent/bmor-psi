import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrTailMoment

/-! Reciprocal mass estimates and the moduli divisible by a large square. -/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
namespace MR

theorem recip_tau_moment (r : ℕ) :
    ∃ D : ℕ, ∀ᶠ H : ℕ in atTop,
      (∑ n ∈ Icc 1 H, (n.divisors.card:ℝ)^r / n) ≤ Real.log H ^ D := by
  obtain ⟨C, hC, hf⟩ := FouvryRadziwill.sum_tau_pow_div_le r
  let j := 2^r+1
  refine ⟨j+1, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (C * 2^j))] with H hh hlog
  change C * 2^j ≤ Real.log H at hlog
  have hh' : (2:ℝ) ≤ H := by exact_mod_cast hh
  have hz := Real.log_natCast_nonneg H
  have hl : Real.log (2*H) ≤ 2 * Real.log H := by
    simpa using Real.log_le_log (by positivity) (show (2:ℝ)*H ≤ (H:ℝ)^2 by nlinarith)
  have h := hf H (by linarith)
  rw [Nat.floor_natCast] at h
  refine h.trans ?_
  calc
    _ ≤ C * (2 * Real.log H)^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hl j) hC.le
    _ = C * 2^j * (Real.log H)^j := by rw [mul_pow, mul_assoc]
    _ ≤ Real.log H * (Real.log H)^j := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = _ := by rw [pow_succ' _ j]

private theorem square_count {H Z : ℕ} (hz : 0 < Z) (V : Finset ℕ) (hv : V ⊆ Ioc 0 H)
    (hb : ∀ q ∈ V, ∃ p : ℕ, Z < p ∧ p^2 ∣ q) :
    (∑ q ∈ V, 1/(q:ℝ)) ≤
      (∑ p ∈ Icc 1 H, 1/(p:ℝ)) * (∑ m ∈ Icc 1 H, 1/(m:ℝ)) * (Z:ℝ)⁻¹ := by
  let f (p m : ℕ) : ℝ := (1/p) * (1/m) * (Z:ℝ)⁻¹
  have hfn (p m : ℕ) : 0 ≤ f p m := by unfold f; positivity
  have hz' : 0 < (Z:ℝ) := by positivity
  calc
    _ ≤ ∑ q ∈ V, ∑ p ∈ Icc 1 H, ∑ m ∈ Icc 1 H,
          if p^2 * m = q then f p m else 0 := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hqp, hqH⟩ := mem_Ioc.mp (hv hq)
      obtain ⟨p, hp, m, rfl⟩ := hb q hq
      have hpp : 0 < p := by omega
      have hmp : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hqp)
      have hpH : p ∈ Icc 1 H := mem_Icc.mpr ⟨hpp,
        (Nat.le_of_dvd hqp (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) m)).trans hqH⟩
      have hmH : m ∈ Icc 1 H :=
        mem_Icc.mpr ⟨hmp, (Nat.le_of_dvd hqp (dvd_mul_left m (p^2))).trans hqH⟩
      refine le_trans ?_ (single_le_sum (fun u _ => sum_nonneg fun v _ =>
        ite_nonneg (hfn u v) le_rfl) hpH)
      refine le_trans ?_ (single_le_sum (fun v _ => ite_nonneg (hfn p v) le_rfl) hmH)
      rw [ite_eq_left rfl]
      unfold f
      push_cast
      have hp' : (Z:ℝ) ≤ p := by exact_mod_cast hp.le
      field_simp
      exact hp'
    _ ≤ ∑ p ∈ Icc 1 H, ∑ m ∈ Icc 1 H, f p m := by
      rw [sum_comm]
      apply sum_le_sum
      intro p _
      rw [sum_comm]
      apply sum_le_sum
      intro m _
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact hfn p m
    _ = _ := by rw [sum_comm]; simp only [f, sum_mul, mul_sum]

theorem big_square (D : ℕ) : ∀ᶠ H : ℕ in atTop, ∀ V ⊆ Ioc 0 H,
    (∀ q∈V, ∃ p : ℕ, ablRoughPrimeBound (H:ℝ) < p ∧ p^2 ∣ q) →
    (∑ q∈V, 1/(q:ℝ)) ≤ 1/(Real.log H)^D := by
  obtain ⟨j, hj⟩ := recip_tau_moment 0
  filter_upwards [hj, eventually_ge_atTop (2:ℕ),
    tendsto_natCast_atTop_atTop.eventually (abl_eventually_roughPrime_omega_budget 1 (D+(j+j)))]
    with H h hh hz
  have hh' : (2:ℝ) ≤ H := by exact_mod_cast hh
  have hl := Real.log_pos (show (1:ℝ) < H by linarith)
  simp only [pow_zero] at h
  obtain ⟨hp, hq⟩ := hz
  have hZ : (ablRoughPrimeBound H : ℝ)⁻¹ ≤ (Real.log H ^ (D+(j+j)))⁻¹ := by
    simpa [Nat.prime_two.primeFactors] using
      hq 2 (by decide) (by simpa using hh')
  intro V hv hb
  refine (square_count hp V hv hb).trans ?_
  calc
    _ ≤ Real.log H ^ j * Real.log H ^ j * (Real.log H ^ (D+(j+j)))⁻¹ := by gcongr
    _ = _ := by rw [pow_add, pow_add]; field_simp

end MR
end
