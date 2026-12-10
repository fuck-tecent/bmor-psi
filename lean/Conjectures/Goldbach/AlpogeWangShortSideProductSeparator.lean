import Conjectures.Goldbach.KcTargetCor28Bilinear.Perron
import Conjectures.Goldbach.AlpogeWangShortSideProductSeparator.Bounds
open Real KcCor28 MeasureTheory Set ShortSeparator
theorem Conjectures.Goldbach.AlpogeWangShortSideProductSeparator : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (X lo hi : ℕ), 2 ≤ X → 1 ≤ lo → lo ≤ hi → hi ≤ 16*X →
      ∃ A : ℝ → ℂ, MeasureTheory.Integrable A ∧
        Function.support A ⊆ Set.Icc (-(X : ℝ)^3) ((X : ℝ)^3) ∧
        (∫ t : ℝ, ‖A t‖) ≤ C*Real.log (2*(X : ℝ)) ∧
        ∀ n : ℕ, 1 ≤ n → n ≤ 16*X →
          ‖(∫ t : ℝ, A t*Complex.exp (((t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)) -
            (if lo ≤ n ∧ n ≤ hi then (1 : ℂ) else 0)‖ ≤ C/(X : ℝ)^2) := by
  classical
  refine ⟨100,by norm_num,?_⟩
  intro X lo hi hX hlo hle hhi
  let α := (lo:ℝ)-1/2
  let β := (hi:ℝ)+1/2
  let T := (X:ℝ)^3
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) < X := by linarith
  have ha : 1/2 ≤ α := by dsimp [α]; linarith [show (1:ℝ) ≤ lo by exact_mod_cast hlo]
  have hap : 0 < α := by linarith
  have hab : α ≤ β := by dsimp [α,β]; linarith [show (lo:ℝ) ≤ hi by exact_mod_cast hle]
  have hbp := hap.trans_le hab
  have hb : β ≤ 17*(X:ℝ) := by dsimp [β]; linarith [show (hi:ℝ) ≤ 16*(X:ℝ) by exact_mod_cast hhi]
  have hT : 1 ≤ T := one_le_pow₀ (by linarith : (1:ℝ) ≤ X)
  have ht : -T ≤ T := by linarith
  let A := (Ioc (-T) T).indicator (perronKernel α β)
  refine ⟨A,?_,?_,?_,?_⟩
  · exact integrable_indicator_iff measurableSet_Ioc |>.mpr ((continuous_perronKernel hap hab).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  · exact support_indicator_subset.trans Ioc_subset_Icc_self
  · simp only [A,norm_indicator_eq_indicator_norm,integral_indicator measurableSet_Ioc]
    rw [← intervalIntegral.integral_of_le ht]
    exact (integral_norm_perronKernel_le hap hab hT).trans (log_mass hx ha hb hab)
  · intro n hn hnX
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hns : (n:ℝ) ≤ 17*(X:ℝ) := by linarith [show (n:ℝ) ≤ 16*(X:ℝ) by exact_mod_cast hnX]
    obtain ⟨gl,il⟩ := lower_half n lo
    obtain ⟨gr,ir⟩ := upper_half n hi
    change 1/2 ≤ |(n:ℝ)-α| at gl
    change 1/2 ≤ |(n:ℝ)-β| at gr
    change α < n ↔ lo ≤ n at il
    change (n:ℝ) < β ↔ n ≤ hi at ir
    have hna : (n:ℝ) ≠ α := by intro hh; rw [hh,sub_self,abs_zero] at gl; linarith
    have hnb : (n:ℝ) ≠ β := by intro hh; rw [hh,sub_self,abs_zero] at gr; linarith
    have H := perron_truncated_indicator hap hab hn' hna hnb (zero_lt_one.trans_le hT)
    simp only [il,ir] at H
    have phaseeq (t:ℝ) : Complex.exp (((t*Real.log (n:ℝ):ℝ):ℂ)*Complex.I) = ((n:ℝ):ℂ)^(Complex.I*(t:ℂ)) := by
      rw [cpow_eq_cexp_log hn']
      congr 1
      push_cast
      ring
    simp_rw [phaseeq]
    change ‖(∫ t:ℝ, (Ioc (-T) T).indicator (perronKernel α β) t * ((n:ℝ):ℂ)^(Complex.I*(t:ℂ))) - _‖ ≤ _
    simp_rw [← indicator_mul_left (Ioc (-T) T) (perronKernel α β) (fun t:ℝ => ((n:ℝ):ℂ)^(Complex.I*(t:ℂ)))]
    rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le ht]
    apply H.trans
    have h1 := endpoint_error hap hn' hx0 (hab.trans hb) hns gl
    have h2 := endpoint_error hbp hn' hx0 hb hns gr
    dsimp only [T]
    calc
      _ ≤ _ := add_le_add h1 h2
      _ = 68/(X:ℝ)^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)