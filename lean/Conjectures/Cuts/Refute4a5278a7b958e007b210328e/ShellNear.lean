import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ShellBounds
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.LowZeta

open MeasureTheory Set Filter
noncomputable section
namespace Shift18.Shell

theorem rho_cont (K : ℕ) : Continuous (rho K) := by
  have := F_cont K
  unfold rho
  fun_prop

theorem rho_local (N : ℕ) (x : ℝ) :
    (∫ t in Icc (x-7) (x+7), rho N t) ≤ 27 * pressure N x 0 := by
  let F₀ (t : ℝ) := 2/(4+(t-x)^2) * rho N t
  have he (t : ℝ) : 2/(4+(t+ -x)^2) *
      ‖F N ((x+(t+ -x):ℝ)+Complex.I*((0:ℝ):ℂ))‖^2 = F₀ t := by
    simp [sub_eq_add_neg, F₀, rho, show x+(t+ -x) = t by ring]
  have hp : (∫ t, F₀ t) = pressure N x 0 := by
    unfold pressure
    conv_rhs => rw [← integral_add_right_eq_self _ (-x)]
    apply integral_congr_ae
    exact .of_forall (fun t => (he t).symm)
  have hf : Integrable F₀ :=
    ((pressure_int N x 0).comp_add_right (-x)).congr (.of_forall he)
  rw [← hp, ← integral_const_mul]
  have hn : ∀ t, 0 ≤ 27 * F₀ t := by
    intro t
    unfold F₀ rho
    positivity
  refine le_trans ?_ (setIntegral_le_integral (s := Icc (x-7) (x+7)) (hf.const_mul (27:ℝ))
    (.of_forall hn))
  apply setIntegral_mono_on (rho_cont N).integrableOn_Icc (hf.const_mul _).integrableOn
    measurableSet_Icc
  intro t ht
  dsimp only [F₀]
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]

theorem near_small (B : ℝ) (hB : 1 ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ (K : ℕ) (s x t : ℝ), N ≤ K → (K:ℝ) ≤ B*N →
      (N:ℝ) ≤ s → s ≤ 3/2*(N:ℝ) → x ∈ Icc (s-1) (s+q N+1) →
      t ∈ Icc (x-7) (x+7) →
      ‖F K t - F N t‖ ≤ 1/(q N)^300 := by
  have hb : 0 < B := by linarith
  obtain ⟨C,hC,ha⟩ := zeta_approx (1/(2*B)) (by positivity)
  have hg := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : 0 < (3:ℝ)/8)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hg.def (by positivity : 0 < 1/(2*C)), eventually_ge_atTop 100,
    q_large.eventually (eventually_ge_atTop 100)] with N hN h0 hq
  intro K s x t hnk hk hs1 hs2 hx ht
  have hn : (100:ℝ) ≤ N := by exact_mod_cast h0
  have hnp : 0 < (N:ℝ) := by linarith
  have hq1 : 1 ≤ q N := by linarith
  have hqp : 0 < q N := by linarith
  have hq2 : q N ≤ (N:ℝ)/10 := by
    have hle := pow_le_pow_right₀ hq1 (show 2 ≤ 100 by norm_num)
    rw [q_power h0] at hle
    nlinarith [Real.log_le_sub_one_of_pos hnp]
  have t1 : (N:ℝ)/2 ≤ t := by linarith [hx.1,ht.1]
  have t2 : t ≤ 2*(N:ℝ) := by linarith [hx.2,ht.2]
  have hz (k : ℕ) (hnk : N ≤ k) (hk : (k:ℝ) ≤ B*N) :
      ‖F k t - Z t‖ ≤ C*(N:ℝ)^(-(3:ℝ)/8) := by
    have hn' : (N:ℝ) ≤ k := by exact_mod_cast hnk
    have hu : 1/(2*B) * k ≤ t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    refine (ha k t (by omega) (by simp; linarith) (by simpa using hu)
      (by simp; linarith) (by simp)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hnp hn' (by norm_num)) hC.le
  rw [← dist_eq_norm]
  refine (dist_triangle _ (Z t) _).trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  rw [norm_sub_rev (Z t)]
  refine (add_le_add (hz K hnk hk)
    (hz N le_rfl (le_mul_of_one_le_left hnp.le hB))).trans ?_
  simp only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_ofNat,
    abs_of_nonneg (show 0 ≤ (N:ℝ)^((3:ℝ)/8) by positivity)] at hN
  have hp : q N ^ 300 ≤ 1/(2*C) * (N:ℝ)^((3:ℝ)/8) := by
    rw [show 300 = (100:ℕ)*3 by rfl, pow_mul, q_power h0]
    exact (le_abs_self _).trans hN
  have hnr : 0 < (N:ℝ)^((3:ℝ)/8) := by positivity
  rw [neg_div, Real.rpow_neg hnp.le]
  field_simp at hp ⊢
  linarith

end Shift18.Shell
