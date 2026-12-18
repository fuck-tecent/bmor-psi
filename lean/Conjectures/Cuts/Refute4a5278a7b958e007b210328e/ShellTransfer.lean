import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ShellEdge

open MeasureTheory Set Filter
noncomputable section
namespace Shift18
open Shell

private theorem wave_diff (K N : ℕ) (x ω : ℝ) :
    |‖wave (rho K) x ω‖ - ‖wave (rho N) x ω‖| ≤ distmass N K x := by
  let f := fun (j : ℕ) (t : ℝ) => ((g (t-x)*rho j t:ℝ):ℂ) * e (ω*(t-x))
  have hc (j : ℕ) : Continuous (f j) := by
    unfold f
    have := rho_cont j
    have := g_cont
    have := e_cont
    fun_prop
  have hi (j : ℕ) : wave (rho j) x ω = ∫ t in Icc (x-7) (x+7), f j t := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hag : a ≤ |t-x| := by
      by_contra! h
      obtain ⟨hl,hu⟩ := abs_lt.mp h
      exact ht ⟨by linarith [a_bounds.2], by linarith [a_bounds.2]⟩
    simp [f, g_zero hag]
  rw [hi, hi]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [← integral_sub (hc K).integrableOn_Icc (hc N).integrableOn_Icc]
  apply (norm_integral_le_integral_norm _).trans
  apply setIntegral_mono_on (hc K |>.sub (hc N) |>.norm |>.integrableOn_Icc)
    ((rho_cont K).sub (rho_cont N)).abs.integrableOn_Icc measurableSet_Icc
  intro t _
  change ‖f K t-f N t‖ ≤ |rho K t-rho N t|
  unfold f
  rw [← sub_mul, ← Complex.ofReal_sub, ← mul_sub, norm_mul, e_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (g_range _).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (g_range _).2

theorem shell_transfer (B : ℝ) (hB : 1 ≤ B) : ∀ᶠ N : ℕ in atTop,
    ∀ (K : ℕ) (s : ℝ), N ≤ K → (K:ℝ) ≤ B*N → (N:ℝ) ≤ s → s ≤ 3/2*(N:ℝ) →
    pressure N s 0 ≤ q N^104 →
    (∀ x ∈ Icc (s-1) (s+q N+1), (∫ t in Icc (x-7) (x+7), rho K t) ≤ q N^110 ∧
     ∀ ω : ℝ, |‖wave (rho K) x ω‖ - ‖wave (rho N) x ω‖| ≤ 1/q N^180) ∧
    (∀ ω : ℝ, (∫ x in Icc (s-1) (s+q N+1), ‖wave (rho K) x ω‖) ≤ 1/q N^160 →
     (∫ x in Icc (s-1) (s+q N+1), ‖wave (rho N) x ω‖) ≤ 2/q N^160) := by
  filter_upwards [near_small B hB, q_large.eventually (eventually_ge_atTop 100)] with N hne hq
  intro K s hnk hk hs ht hp
  have ha (x : ℝ) (hx : x ∈ Icc (s-1) (s+q N+1)) :=
    edge hq hp hx (fun t ht' => hne K s x t hnk hk hs ht hx ht')
  refine ⟨fun x hx => ⟨(ha x hx).1, fun ω => (wave_diff K N x ω).trans (ha x hx).2⟩, ?_⟩
  intro ω hw
  have hpos : 0 < q N := by linarith
  have hlen : q N+2 ≤ q N^20 :=
    (show q N+2 ≤ q N^2 by nlinarith only [hq]).trans (pow_le_pow_right₀ (by linarith) (by decide))
  have hj : IntegrableOn (fun _ : ℝ => 1/q N^180) (Icc (s-1) (s+q N+1)) :=
    integrableOn_const measure_Icc_lt_top.ne
  calc
    _ ≤ ∫ x in Icc (s-1) (s+q N+1), upper K ω x + 1/q N^180 := by
      apply setIntegral_mono_on (upper_cont N ω).integrableOn_Icc
        ((upper_cont K ω).integrableOn_Icc.add hj) measurableSet_Icc
      intro x hx
      have h := (wave_diff K N x ω).trans (ha x hx).2
      rw [abs_sub_comm] at h
      dsimp only [upper,Pi.add_apply]
      linarith only [(abs_le.mp h).2]
    _ ≤ 1/q N^160 + 1/q N^160 := by
      rw [integral_add (upper_cont K ω).integrableOn_Icc hj, setIntegral_const,
        Real.volume_real_Icc, smul_eq_mul, max_eq_left (by linarith)]
      refine add_le_add hw ?_
      rw [show s+q N+1-(s-1) = q N+2 by ring, mul_one_div, div_le_div_iff₀
        (by positivity) (by positivity), one_mul, show q N^180 = q N^20 * q N^160 from
          pow_add (q N) 20 160]
      exact mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = _ := by rw [← add_div]; norm_num

end Shift18
