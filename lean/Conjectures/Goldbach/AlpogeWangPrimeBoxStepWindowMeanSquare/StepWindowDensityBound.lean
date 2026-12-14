import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowPrimeCellEnergy
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowPrimeAdditiveEnergy

open MeasureTheory Set Finset
open scoped BigOperators Interval ENNReal
noncomputable section
namespace StepWindowDensityBound

open StepWindowPrimeCellEnergy StepWindowLogRectangles StepWindowSumPushforward
open scoped Classical

set_option maxHeartbeats 1500000 in
private theorem norm_logfactor (J : Set ℝ) (hJ : ∀ x ∈ J, 2 ≤ x) (s : ℝ) :
    ‖coordinateFactor J s‖ ≤ Real.exp s * (Real.log 2)⁻¹ := by
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  by_cases hs : s ∈ Real.exp ⁻¹' J
  · have hle : Real.log (2 : ℝ) ≤ s :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr (hJ _ hs)
    unfold coordinateFactor
    rw [Set.indicator_of_mem hs, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),abs_of_pos (hl2.trans_le hle),
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hl2 hle) (Real.exp_pos _).le
  · unfold coordinateFactor
    rw [Set.indicator_of_notMem hs, norm_zero]
    positivity

set_option maxHeartbeats 1500000 in
theorem log_density_norm (k d : ℕ) (χ : DirichletCharacter ℂ d)
    (Y a b : Fin (k+1) → ℝ) (hY : ∀ i, 2 ≤ Y i ∧ Y i ≤ a i ∧ b i ≤ 2*Y i)
    (u : ℝ) : ‖rho k d χ a b u‖ ≤ Real.exp u / Real.log 2 := by
  classical
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  unfold rho
  split_ifs
  swap
  · simpa using div_nonneg (Real.exp_pos _).le hl2.le
  let J (i : Fin (k+1)) := Ico (a i) (b i)
  let f (i : Fin (k+1)) := coordinateFactor (J i)
  let l := Fin.last k
  let g (z : Fin k → ℝ) := f l (u-∑ i, z i) * ∏ i : Fin k, f i.castSucc (z i)
  let S := Set.univ.pi (fun i : Fin k => Ico (Real.log (Y i.castSucc)) (Real.log (2*Y i.castSucc)))
  have hS : MeasurableSet S := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hy0 (i : Fin (k+1)) : 0 < Y i := (by norm_num : (0 : ℝ)<2).trans_le (hY i).1
  have hzero (z : Fin k → ℝ) (hz : z ∉ S) : g z = 0 := by
    obtain ⟨i,hi⟩ := not_forall.mp
      (fun hp : ∀ i, z i ∈ Ico (Real.log (Y i.castSucc)) (Real.log (2*Y i.castSucc)) =>
        hz (Set.mem_univ_pi.mpr hp))
    have hj : z i ∉ Real.exp ⁻¹' J i.castSucc := by
      intro h
      have h' : Real.exp (z i) ∈ J i.castSucc := h
      apply hi
      exact ⟨(Real.log_le_iff_le_exp (hy0 _)).mpr ((hY _).2.1.trans h'.1),
        (Real.lt_log_iff_exp_lt (mul_pos (by norm_num : (0 : ℝ)<2) (hy0 i.castSucc))).mpr
          (h'.2.trans_le (hY _).2.2)⟩
    have hfi : f i.castSucc (z i) = 0 := by
      dsimp only [f,coordinateFactor]
      exact Set.indicator_of_notMem hj _
    change f l (u-∑ i, z i)*(∏ i, f i.castSucc (z i)) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hfi,mul_zero]
  have he : (∫ z : Fin k → ℝ, g z) = ∫ z in S, g z := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz,hzero z hz]
  have normf (i : Fin (k+1)) (s : ℝ) :
      ‖f i s‖ ≤ Real.exp s*(Real.log 2)⁻¹ :=
    norm_logfactor (J i) (fun y hy => (hY i).1.trans ((hY i).2.1.trans hy.1)) s
  have hg (z : Fin k → ℝ) : ‖g z‖ ≤ Real.exp u*((Real.log (2 : ℝ))⁻¹)^(k+1) := by
    dsimp only [g]
    rw [norm_mul,norm_prod]
    refine (mul_le_mul (normf _ _) (prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => normf i.castSucc (z i))) (prod_nonneg (fun _ _ => norm_nonneg _))
      (by positivity)).trans_eq ?_
    rw [prod_mul_distrib, ← Real.exp_sum, prod_const, Finset.card_univ, Fintype.card_fin]
    rw [pow_succ]
    calc
      _ = (Real.exp (u-∑ i, z i)*Real.exp (∑ i, z i)) *
          (((Real.log (2 : ℝ))⁻¹)^k*(Real.log (2 : ℝ))⁻¹) := by ring
      _ = _ := by rw [← Real.exp_add, sub_add_cancel]
  have hlog (i : Fin k) : Real.log (2*Y i.castSucc) - Real.log (Y i.castSucc) = Real.log 2 := by
    rw [Real.log_mul (by norm_num) (hy0 _).ne']
    ring
  have hvol : volume S = ENNReal.ofReal ((Real.log (2 : ℝ))^k) := by
    dsimp only [S]
    rw [Real.volume_pi_Ico]
    simp_rw [hlog]
    rw [prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hl2.le]
  have hV : volume S < ∞ := by rw [hvol]; exact ENNReal.ofReal_lt_top
  have hVr : volume.real S = (Real.log (2 : ℝ))^k := by
    rw [measureReal_def,hvol,ENNReal.toReal_ofReal (by positivity)]
  change ‖∫ z : Fin k → ℝ, g z‖ ≤ _
  rw [he]
  refine (norm_setIntegral_le_of_norm_le_const hV (fun z _ => hg z)).trans_eq ?_
  rw [hVr,pow_succ,div_eq_mul_inv,inv_pow]
  field_simp [hl2.ne']

set_option maxHeartbeats 1500000 in
theorem model_increment_norm (k d : ℕ) (χ : DirichletCharacter ℂ d)
    (Y a b : Fin (k+1) → ℝ) (hY : ∀ i, 2 ≤ Y i ∧ Y i ≤ a i ∧ b i ≤ 2*Y i)
    (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    ‖∫ s in Ioc (Real.log x) (Real.log y), rho k d χ a b s‖ ≤ (y-x)/Real.log 2 := by
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
  have hEt : IntervalIntegrable (fun s : ℝ => Real.exp s / Real.log 2) volume (Real.log x) (Real.log y) :=
    (Real.continuous_exp.div_const _).intervalIntegrable _ _
  have hE : IntegrableOn (fun s : ℝ => Real.exp s/Real.log 2) (Ioc (Real.log x) (Real.log y)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlog).mp hEt
  have hI : IntegrableOn (fun s => ‖rho k d χ a b s‖) (Ioc (Real.log x) (Real.log y)) := by
    have hM : 2 ≤ 2*∑ i, Y i := by
      have hh := Finset.single_le_sum (f := Y) (fun i _ => (by linarith [(hY i).1] : 0 ≤ Y i))
        (Finset.mem_univ (Fin.last k))
      linarith [(hY (Fin.last k)).1]
    have hrho := rho_int k d χ a b (2*∑ i, Y i) hM (fun i => by
      refine ⟨(hY i).1.trans (hY i).2.1, (hY i).2.2.trans ?_⟩
      have := Finset.single_le_sum (f := Y) (fun j _ => (by linarith [(hY j).1] : 0 ≤ Y j)) (Finset.mem_univ i)
      linarith)
    exact hrho.norm.integrableOn
  have hh := setIntegral_mono_on hI hE measurableSet_Ioc
    (fun s _ => log_density_norm k d χ Y a b hY s)
  refine (norm_integral_le_integral_norm _).trans (hh.trans_eq ?_)
  rw [← intervalIntegral.integral_of_le hlog, intervalIntegral.integral_div, integral_exp,
    Real.exp_log hx, Real.exp_log (hx.trans_le hxy)]

end StepWindowDensityBound
end
