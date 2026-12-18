import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Orbit
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.LocalEnergy
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Pressure
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.WaveLip

open MeasureTheory Set Filter

noncomputable section
namespace Shift18

theorem rho_cont (N : ℕ) : Continuous (rho N) :=
  (((F_cont N).comp Complex.continuous_ofReal).norm).pow 2

theorem rho_nonneg (N : ℕ) (x : ℝ) : 0 ≤ rho N x := sq_nonneg _

private theorem rho_local (N : ℕ) (y : ℝ) :
    (∫ x in Icc (y-7) (y+7), rho N x) ≤ 27 * pressure N y 0 := by
  let f (x : ℝ) := (2 / (4+(x-y)^2)) * rho N x
  have h₁ : Integrable f := by
    have h := (pressure_int N y 0).comp_add_right (-y)
    convert h using 1
    ext x
    unfold f rho
    simp [show y+(x + -y)=x by ring,sub_eq_add_neg]
  have h₂ : ∫ x, f x = pressure N y 0 := by
    calc
      _ = ∫ x, f (x+y) := (integral_add_right_eq_self _ y).symm
      _ = _ := by
        unfold pressure
        apply integral_congr_ae
        apply ae_of_all
        intro x
        simp [f,rho,add_comm x y]
  rw [← h₂, ← integral_const_mul]
  calc
    _ ≤ ∫ x in Icc (y-7) (y+7), 27 * f x := by
      apply setIntegral_mono_on (rho_cont N).integrableOn_Icc (h₁.const_mul _).integrableOn measurableSet_Icc
      intro x hx
      change rho N x ≤ 27 * ((2 / (4+(x-y)^2)) * rho N x)
      rw [← mul_assoc]
      have hs : |x-y| ≤ 7 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have hs' : (x-y)^2 ≤ 49 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hs 2
        norm_num [sq_abs] at this ⊢
        exact this
      refine le_mul_of_one_le_left (rho_nonneg N x) ?_
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith only [hs']
    _ ≤ _ := by
      apply setIntegral_le_integral (h₁.const_mul _)
      exact .of_forall (fun x => mul_nonneg (by norm_num)
        (mul_nonneg (by positivity) (rho_nonneg N x)))

theorem M_le_rho_local (N : ℕ) (y : ℝ) :
    M (rho N) y ≤ ∫ x in Icc (y-7) (y+7), rho N x := by
  unfold M
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun x => g (x-y)*rho N x) (s := Icc (y-7) (y+7))]
  · apply setIntegral_mono_on
      ((g_cont.comp (continuous_id.sub continuous_const)).mul (rho_cont N)).integrableOn_Icc
      (rho_cont N).integrableOn_Icc measurableSet_Icc
    intro x _
    exact mul_le_of_le_one_left (rho_nonneg N x) (g_range _).2
  · intro x hx
    have hh : 7 ≤ |x-y| := le_of_not_gt (fun h => hx
      ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩)
    rw [g_zero (by linarith only [a_bounds.2,hh]),zero_mul]

theorem q_tendsto : Tendsto q atTop atTop := by
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem eventually_scout_mass : ∀ᶠ N : ℕ in atTop,
    ∀ s : ℝ, pressure N s 0 ≤ q N^104 → ∀ y ∈ Icc s (s+q N),
      1/q N^50 ≤ M (rho N) y ∧
      (∫ x in Icc (y-7) (y+7), rho N x) ≤ q N^110 := by
  obtain ⟨c,hc,h⟩ := local_mass
  filter_upwards [q_tendsto.eventually_ge_atTop 6, q_tendsto.eventually_ge_atTop (1/c),
    eventually_ge_atTop (1:ℕ)] with N hq hcq hN
  intro s hs y hy
  let Q := q N
  have Q1 : 1 ≤ Q := by change 6 ≤ Q at hq; linarith
  have Q0 : 0 < Q := zero_lt_one.trans_le Q1
  have hp : pressure N y 0 ≤ Q^108 := by
    have he := pressure_compare (K := N) Q (by linarith) (v := 0)
      (show |y-s| ≤ Q by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2])
    calc
      _ ≤ Q^2 * pressure N s 0 := he
      _ ≤ Q^2 * Q^104 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ ≤ Q^108 := by
        rw [← pow_add]
        exact pow_le_pow_right₀ Q1 (by norm_num)
  have hq108 : 2 ≤ Q^108 := by
    calc
      _ ≤ Q := by linarith
      _ = Q^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ Q1 (by norm_num)
  have hp' := h N y (Q^108) hN hq108 hp
  have he : Q^(-(49:ℝ)) ≤ (Q^108 : ℝ)^(-(45:ℝ)/100) := by
    rw [← Real.rpow_natCast_mul Q0.le]
    apply Real.rpow_le_rpow_of_exponent_le Q1
    norm_num
  have hc' : 1 ≤ c*Q := by
    have hh := mul_le_mul_of_nonneg_left hcq hc.le
    rwa [mul_one_div_cancel hc.ne'] at hh
  refine ⟨?_,(rho_local N y).trans ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans ?_)⟩
  · calc
      1/Q^50 ≤ c*Q^(-(49:ℝ)) := by
        rw [Real.rpow_neg Q0.le, Real.rpow_ofNat]
        apply (div_le_iff₀ (by positivity : 0 < Q^50)).2
        rw [show Q^50 = Q^49 * Q by simp only [pow_succ],
          mul_assoc, ← mul_assoc ((Q^49)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ Q0.ne'), one_mul]
        exact hc'
      _ ≤ _ := (mul_le_mul_of_nonneg_left he hc.le).trans hp'
  · rw [show Q^110 = Q^2*Q^108 by rw [← pow_add]]
    have hh : (6:ℝ)^2 ≤ Q^2 := pow_le_pow_left₀ (by norm_num) hq 2
    exact mul_le_mul_of_nonneg_right ((by norm_num : (27:ℝ) ≤ 6^2).trans hh) (pow_nonneg Q0.le _)

end Shift18
