import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Mass
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Basic

open MeasureTheory
noncomputable section
namespace Shift18

private def envelope (K : ℕ) (v : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 K, (n:ℝ)^(-1/2+v)

private def density (K : ℕ) (v x t : ℝ) : ℝ :=
  (2/(4+t^2)) * ‖F K ((x+t:ℝ)+Complex.I*(v:ℂ))‖^2

private theorem continuous_density (K : ℕ) (v : ℝ) :
    Continuous (Function.uncurry (density K v)) := by
  have hf := F_cont K
  unfold Function.uncurry density
  fun_prop (disch := intro x; positivity)

private theorem density_bound (K : ℕ) (v x t : ℝ) :
    ‖density K v x t‖ ≤ 2 * (1+t^2)⁻¹ * (envelope K v)^2 := by
  have hf : ‖F K ((x+t:ℝ)+Complex.I*(v:ℂ))‖ ≤ envelope K v := by
    unfold F envelope
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro n hn
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn']
    simp [Complex.mul_re, Complex.mul_im]
  unfold density
  rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
  gcongr
  linarith

private theorem density_int (K : ℕ) (v x : ℝ) : Integrable (density K v x) := by
  refine ((integrable_inv_one_add_sq.const_mul (2:ℝ)).mul_const
     (envelope K v ^2)).mono' ?_ (.of_forall (density_bound K v x))
  exact ((continuous_density K v).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

theorem pressure_cont (K : ℕ) (v : ℝ) : Continuous (fun x => pressure K x v) := by
  apply continuous_of_dominated (F := density K v)
    (bound := fun t => 2 * (1+t^2)⁻¹ * (envelope K v)^2)
  · exact fun x => (density_int K v x).aestronglyMeasurable
  · exact fun x => .of_forall (density_bound K v x)
  · exact (integrable_inv_one_add_sq.const_mul (2:ℝ)).mul_const _
  · refine .of_forall fun t => ?_
    have hf := F_cont K
    unfold density
    fun_prop (disch := positivity)

theorem pressure_nonneg (K : ℕ) (x v : ℝ) : 0 ≤ pressure K x v :=
  integral_nonneg fun _ => by positivity

theorem pressure_compare {K : ℕ} {x y v : ℝ} (A : ℝ) (hA : 2 ≤ A)
    (hxy : |x-y| ≤ A) : pressure K x v ≤ A^2*pressure K y v := by
  change (∫ t, density K v x t) ≤ A^2 * ∫ t, density K v y t
  rw [← integral_add_right_eq_self _ (y-x), ← integral_const_mul]
  apply integral_mono ((density_int K v x).comp_add_right (y-x))
    ((density_int K v y).const_mul _)
  intro t
  unfold density
  dsimp only
  rw [show x + (t+(y-x)) = y+t by ring, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hs : (x-y)^2 ≤ A^2 := sq_le_sq.mpr (hxy.trans (le_abs_self A))
  have ha2 : 4 ≤ A^2 := by nlinarith
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((t+(y-x)) - (x-y)), mul_nonneg
    (show 0 ≤ A^2-2 by linarith) (sq_nonneg (t+(y-x)))]

theorem pressure_mean2 : ∃ C : ℝ, 0<C ∧ ∀ (K : ℕ) (u v : ℝ), 100 ≤ K →
    |v| ≤ 2/Real.log K → (∫ x in Set.Icc u (u+K), pressure K x v) ≤ C*K*Real.log K := by
  obtain ⟨C,hC,h⟩ := field_mean2
  let W := fun t : ℝ => 2 * (1+t^2)⁻¹
  have hw : Integrable W := integrable_inv_one_add_sq.const_mul (2:ℝ)
  have hp : 0 ≤ ∫ t, W t := integral_nonneg fun t => by unfold W; positivity
  refine ⟨((∫ t, W t) + 1)*C, by positivity, ?_⟩
  intro K u v hK hv
  let μ := volume.restrict (Set.Icc u (u+K))
  have hf : Integrable (Function.uncurry (density K v)) (μ.prod volume) := by
    refine ((hw.mul_const ((envelope K v)^2)).comp_snd μ).mono'
      (continuous_density K v).aestronglyMeasurable (.of_forall ?_)
    exact fun p => density_bound K v p.1 p.2
  change (∫ x, ∫ t, density K v x t ∂volume ∂μ) ≤ _
  rw [integral_integral_swap hf]
  calc
    _ ≤ ∫ t, W t * (C*K*Real.log K) := by
      apply integral_mono hf.integral_prod_right (hw.mul_const _)
      intro t
      unfold density
      dsimp only [Function.uncurry]
      rw [integral_const_mul]
      have hk : (u:ℝ) ≤ u+K := by simp
      have ht := h K (u+t) v hK hv
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
        (show u+t ≤ u+t+K by simp), show u+t+K = u+K+t by ring] at ht
      unfold μ W
      refine mul_le_mul ?_ ?_ (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      · rw [div_eq_mul_inv]
        gcongr
        linarith
      · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hk,
          intervalIntegral.integral_comp_add_right
            (fun x => ‖F K ((x:ℂ)+Complex.I*(v:ℂ))‖^2) t]
        exact ht
    _ ≤ _ := by
      rw [integral_mul_const]
      have hL := mass_log hK
      have hpL : 0 ≤ Real.log K := by linarith
      linarith [show 0 ≤ C*K*Real.log K by positivity]

theorem pressure_mean : ∃ C : ℝ, 0<C ∧ ∀ (K : ℕ) (u v : ℝ), 100 ≤ K →
    |v| ≤ 1/Real.log K → (∫ x in Set.Icc u (u+K), pressure K x v) ≤ C*K*Real.log K := by
  obtain ⟨C, hC, H⟩ := pressure_mean2
  refine ⟨C, hC, fun K u v hK hv => H K u v hK (hv.trans ?_)⟩
  exact div_le_div_of_nonneg_right (by norm_num) (show 0 ≤ Real.log K by linarith [mass_log hK])

theorem pressure_int (K : ℕ) (x v : ℝ) :
    Integrable (fun t : ℝ => (2/(4+t^2)) * ‖F K ((x+t:ℝ)+Complex.I*(v:ℂ))‖^2) :=
  density_int K v x

theorem pressure_cont₂ (K : ℕ) : Continuous (fun p : ℝ × ℝ => pressure K p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let B := envelope K (p.2+1)
  apply continuousAt_of_dominated (F := fun p : ℝ × ℝ => density K p.2 p.1)
    (bound := fun t => 2 * (1+t^2)⁻¹ * B^2)
  · exact Filter.Eventually.of_forall fun q => (density_int K q.2 q.1).aestronglyMeasurable
  · filter_upwards [continuous_snd.continuousAt.eventually
      (gt_mem_nhds (show p.2 < p.2+1 by linarith))] with q hq
    change q.2 < p.2+1 at hq
    refine .of_forall fun t => (density_bound K q.2 q.1 t).trans ?_
    have h0 : 0 ≤ envelope K q.2 := by unfold envelope; positivity
    have h1 : envelope K q.2 ≤ B := by
      unfold B envelope
      apply Finset.sum_le_sum
      intro n hn
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
        (by linarith)
    gcongr
  · exact (integrable_inv_one_add_sq.const_mul (2:ℝ)).mul_const _
  · refine .of_forall fun t => ?_
    have hf := F_cont K
    unfold density
    fun_prop (disch := positivity)

theorem strip_mean : ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (u L : ℝ), 100 ≤ K →
    Real.log K ≤ L →
    (∫ x in Set.Icc u (u+K), (∫ v in Set.Icc (-2/L) (2/L), pressure K x v)) ≤ C*K := by
  obtain ⟨C,hC,h⟩ := pressure_mean2
  refine ⟨4*C, by positivity, ?_⟩
  intro K u L hK hL
  have h0 : 0 < Real.log K := by linarith [mass_log hK]
  have h1 : 0 < L := h0.trans_le hL
  have h2 : -2/L ≤ 2/L := div_le_div_of_nonneg_right (by norm_num) h1.le
  have hf : Integrable (Function.uncurry (pressure K))
      ((volume.restrict (Set.Icc u (u+K))).prod (volume.restrict (Set.Icc (-2/L) (2/L)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (pressure_cont₂ K).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_integral_swap hf]
  calc
    _ ≤ ∫ _v in Set.Icc (-2/L) (2/L), C*K*Real.log K := by
      apply integral_mono_ae hf.integral_prod_right (integrable_const _)
      filter_upwards [ae_restrict_mem (measurableSet_Icc (a := -2/L) (b := 2/L))] with v hv
      refine h K u v hK ?_
      have hv' : |v| ≤ 2/L := by rw [abs_le, ← neg_div]; exact hv
      exact hv'.trans (div_le_div_of_nonneg_left (by norm_num) h0 hL)
    _ ≤ _ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr h2)]
      calc
        _ ≤ (2/L - -2/L) * (C*K*L) := by gcongr
        _ = 4*C*K := by field_simp; ring

end Shift18
