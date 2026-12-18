import Conjectures.Cuts.Refute20a9f61063251284452456cd.ResPoint
import Conjectures.Cuts.Refute20a9f61063251284452456cd.GoodDefs

open MeasureTheory Set Filter Shift18
noncomputable section
namespace Shift20.Lock

private def J := Icc (-7:ℝ) 7
private def I₀ := Icc (-(1/20:ℝ)) (1/20)
private lemma out {h d : ℝ} (hd : |d| ≤ 1/20) (hh : h ∉ J) : g (h+d) = 0 := by
  apply g_zero
  by_contra! h'
  have hl : |h| ≤ 7 := by
    have hb := abs_sub (h+d) d
    rw [add_sub_cancel_right] at hb
    linarith [a_bounds.2]
  exact hh (abs_le.mp hl)

private lemma rotated (K : ℕ) (y d v φ : ℝ) (hd : |d| ≤ 1/20) :
    (∫ h in J, signal K y d v φ h) = e (-φ)*raw K (y-d) v := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun h hh => by rw [signal,out hd hh,Complex.ofReal_zero,zero_mul])]
  unfold raw
  conv_rhs => rw [← integral_add_right_eq_self _ y,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with h
  have he : e (2*v*(y+h)-φ) = e (-φ)*e (v*(h+y))^2 := by
    rw [pow_two,e,e,e,← Complex.exp_add,←Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [signal,he,show h+y-(y-d) = h+d by ring, mul_pow]
  conv_rhs => rw [show h+y = y+h by ring]
  ring_nf

private lemma total (K : ℕ) (y d v φ : ℝ) (hd : |d| ≤ 1/20) :
    (∫ h in J, ‖signal K y d v φ h‖) = M (rho K) (y-d) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun h hh => by
    rw [signal_norm,out hd hh,zero_mul])]
  unfold M
  conv_rhs => rw [← integral_add_right_eq_self _ y]
  apply integral_congr_ae
  filter_upwards with h
  rw [signal_norm,show h+y-(y-d) = h+d by ring, add_comm h y]

private lemma lower (K : ℕ) (y d v φ : ℝ)
    (hs : ∀ h : ℝ, |h| ≤ 1/20 → (97/100)*rho K (y+h) - 1/1000 ≤
      (signal K y d v φ h).re)
    (hi : IntegrableOn (signal K y d v φ) J) :
    (197/100)*innerMass K y - 1/10000 ≤ (∫ h in J, signal K y d v φ h).re +
      (innerMass K y + outerMass K y) := by
  let R := fun h => rho K (y+h)
  have hc : Continuous R := ((F_cont K).comp
    (Complex.continuous_ofReal.comp (continuous_const.add continuous_id))).norm.pow 2
  have hr : IntegrableOn R I₀ := hc.integrableOn_Icc
  have hq : IntegrableOn R J := hc.integrableOn_Icc
  let A := signal K y d v φ
  have hre : IntegrableOn (fun h => (A h).re) J := hi.re
  have hsum : IntegrableOn (fun h => (A h).re + R h) J := hre.add hq
  have ht : ∀ h, 0 ≤ (A h).re + R h := by
    intro h
    have H : ‖A h‖ ≤ R h := by
      rw [show A h = signal K y d v φ h from rfl,signal_norm]
      exact mul_le_of_le_one_left (sq_nonneg _) (g_range _).2
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans H)).1]
  have hsub : I₀ ⊆ J := Icc_subset_Icc (by norm_num) (by norm_num)
  have hcl : IntegrableOn (fun _ : ℝ => (1:ℝ)/1000) I₀ := continuous_const.integrableOn_Icc
  have hz : (∫ h in I₀, (197/100)*R h - 1/1000) ≤
      ∫ h in J, (A h).re + R h := by
    refine le_trans ?_ (setIntegral_mono_set hsum (.of_forall ht) (.of_forall hsub))
    apply setIntegral_mono_on ((hr.const_mul _).sub hcl) (hsum.mono_set hsub) measurableSet_Icc
    intro h hh
    have H : (97/100)*R h-1/1000 ≤ (A h).re := hs h (abs_le.mpr hh)
    simp only [Pi.sub_apply]
    linarith
  rw [integral_sub (hr.const_mul _) hcl,integral_const_mul,setIntegral_const,
      integral_add hre hq] at hz
  have hv : volume.real I₀ = 1/10 := by
    rw [I₀,Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have he : (∫ h in J, (A h).re) = (∫ h in J, A h).re := integral_re hi
  rw [hv,smul_eq_mul,he] at hz
  rw [outerMass, add_sub_cancel]
  change (197/100)*(∫ h in I₀, R h)-1/10000 ≤ (∫ h in J,A h).re + ∫ h in J, R h
  linarith

theorem mass (K : ℕ) (y d v φ : ℝ) (hd : |d| ≤ 1/20)
    (h₁ : 1 ≤ innerMass K y) (h₂ : 1000 * outerMass K y ≤ innerMass K y)
    (hs : ∀ h : ℝ, |h| ≤ 1/20 → (97/100)*rho K (y+h) - 1/1000 ≤
      (signal K y d v φ h).re) :
    0 < M (rho K) (y-d) ∧ 9*M (rho K) (y-d) ≤ 10*‖raw K (y-d) v‖ := by
  have hE := e_cont
  have hF := F_cont K
  have hG := g_cont
  have hC : Continuous (signal K y d v φ) := by unfold signal; fun_prop
  have hi : IntegrableOn (signal K y d v φ) J := hC.integrableOn_Icc
  have hL := lower K y d v φ hs hi
  have hR := Complex.re_le_norm (∫ h in J, signal K y d v φ h)
  have hN := norm_integral_le_integral_norm (μ := volume.restrict J) (signal K y d v φ)
  have hu : (∫ h in J, ‖signal K y d v φ h‖) ≤ innerMass K y + outerMass K y := by
    rw [outerMass,add_sub_cancel]
    have hq : Continuous (fun h => rho K (y+h)) := ((F_cont K).comp
      (Complex.continuous_ofReal.comp (continuous_const.add continuous_id))).norm.pow 2
    refine integral_mono hi.norm hq.integrableOn_Icc ?_
    intro h
    change ‖signal K y d v φ h‖ ≤ rho K (y+h)
    rw [signal_norm]
    exact mul_le_of_le_one_left (sq_nonneg _) (g_range _).2
  rw [total K y d v φ hd] at hN hu
  rw [rotated K y d v φ hd,norm_mul,e_norm,one_mul] at hR hN
  rw [rotated K y d v φ hd] at hL
  constructor <;> linarith

end Shift20.Lock
