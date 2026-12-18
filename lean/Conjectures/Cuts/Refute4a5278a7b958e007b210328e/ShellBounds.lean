import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Orbit
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Pressure
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.High

open MeasureTheory Set Filter
noncomputable section
namespace Shift18.Shell

def low (K : ℕ) (L s : ℝ) := ∫ v in Icc (-(2/L)) (2/L), pressure K s v
def upper (K : ℕ) (ω s : ℝ) := ‖wave (rho K) s ω‖
def block (K : ℕ) (ω Q s : ℝ) := ∫ x in Icc (s-1) (s+Q+1), upper K ω x

theorem q_large : Tendsto q atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/100)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem q_power {N : ℕ} (hN : 100 ≤ N) : q N^100 = Real.log N := by
  have hn : 0 ≤ Real.log N := by linarith [mass_log hN]
  simpa [q, one_div] using Real.rpow_inv_natCast_pow hn (by norm_num : 100 ≠ (0:ℕ))

theorem low_cont (K : ℕ) {L : ℝ} (hl : 0 < L) : Continuous (low K L) := by
  have he : -(2/L) ≤ 2/L := neg_le_self (by positivity)
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := pressure K) (pressure_cont₂ K) (-(2/L)) (2/L)
  unfold low
  simpa only [intervalIntegral.integral_of_le he, integral_Icc_eq_integral_Ioc] using h

theorem upper_cont (K : ℕ) (ω : ℝ) : Continuous (upper K ω) := by
  have h : Continuous (rho K) := by have := F_cont K; unfold rho; fun_prop
  have he := e_cont
  have hv : upper K ω = fun s =>
      ‖∫ x in (-a)..a, (((Real.cos (Real.pi*(x/a)/2))^2 * rho K (x+s):ℝ):ℂ)*e (ω*x)‖ := by
    funext s
    exact congrArg norm (wave_int _ _ _ h)
  rw [hv]
  fun_prop

theorem block_shift {Q : ℝ} (hq : 0 < Q) (K : ℕ) (ω s : ℝ) :
    block K ω Q s = ∫ t in (-1)..(Q+1), upper K ω (t+s) := by
  rw [block, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show s-1 ≤ s+Q+1 by linarith),
    intervalIntegral.integral_comp_add_right (upper K ω) s,
    show -1+s = s-1 by ring, show Q+1+s = s+Q+1 by ring]

theorem block_cont {Q : ℝ} (hq : 0 < Q) (K : ℕ) (ω : ℝ) :
    Continuous (block K ω Q) := by
  have he : block K ω Q = fun s =>
      ∫ t in (-1)..(Q+1), upper K ω (t+s) := funext (block_shift hq K ω)
  rw [he]
  have := upper_cont K ω
  fun_prop

theorem bound_block {N K : ℕ} {δ Q ω C : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hq : 0 < Q) (hNK : N ≤ K)
    (hb : ∀ u : ℝ, ∫ s in Icc u (u+K), upper K ω s ≤ C) :
    ∫ s in Icc (N:ℝ) (N+δ*N), block K ω Q s ≤ (Q+2)*C := by
  have hu := upper_cont K ω
  have hs : (N:ℝ) ≤ N + δ*N := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have ht : -1 ≤ Q+1 := by linarith
  have hsub : δ * N ≤ K := by
    exact (mul_le_of_le_one_left (Nat.cast_nonneg N) hd').trans (by exact_mod_cast hNK)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
  simp_rw [block_shift hq]
  have hf : Continuous (Function.uncurry fun s t : ℝ => upper K ω (t+s)) := by
    unfold Function.uncurry
    fun_prop
  rw [intervalIntegral_intervalIntegral_swap ((hf.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))]
  calc
    _ ≤ ∫ _t in -1..(Q+1), C := by
      have hg : Continuous (Function.uncurry fun t s : ℝ => upper K ω (t+s)) :=
        hu.comp (continuous_fst.add continuous_snd)
      apply intervalIntegral.integral_mono_on ht
        ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hg (N:ℝ) (N+δ*N)).intervalIntegrable _ _) intervalIntegrable_const
      intro t _
      simp_rw [add_comm t]
      rw [intervalIntegral.integral_comp_add_right (upper K ω) t,
        intervalIntegral.integral_of_le (show (N:ℝ)+t ≤ N+δ*N+t by linarith), ← integral_Icc_eq_integral_Ioc]
      refine le_trans ?_ (hb (N+t))
      refine setIntegral_mono_set (f := upper K ω) hu.integrableOn_Icc (.of_forall fun _ => norm_nonneg _) ?_
      exact .of_forall fun x hx => ⟨hx.1, hx.2.trans (by linarith)⟩
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end Shift18.Shell
