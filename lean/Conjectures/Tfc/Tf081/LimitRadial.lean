import Conjectures.Tfc.Tf081.NormBase
import Conjectures.Tfc.Tf086SmoothTests.Upstream.Bubble
import Conjectures.Tfc.Tf081.MomentData

open MeasureTheory Filter Topology Set TF082Q TfcTf000 Real
open Tf086LocalProof.TF086compact (polar3 ampl ampl_sq)
noncomputable section
namespace TF081

def centeredWitness {k e t : ℝ} {u : X → ℝ}
    (hu : IsGroundState (params k e t) u) (hc : TF082.centered (fun x => u (0+x))) :
    RadialBoundary.WeakRadialWitness u := by
  let r := Classical.choose hc
  obtain ⟨hr,hf⟩ := Classical.choose_spec hc
  refine ⟨fun s => max (r s) 0,?_,fun _ _ => le_max_right _ _,?_⟩
  · intro x hx y hy hxy
    exact max_le_max (hr ((show 0 < x from hx).le) ((show 0 < y from hy).le) hxy) le_rfl
  · have hn : ∀ᵐ x ∂volume, 0 ≤ u x := hu.isSolution.2.1
    change ∀ᵐ x ∂volume, u x = max (r ‖x‖) 0
    filter_upwards [hn,hf] with x hx hh
    change u (0+x) = r ‖x‖ at hh
    rw [zero_add] at hh
    rw [← hh,max_eq_left hx]

private lemma massUpper {x e t : ℝ} (ht : 0 < t) (hx : 0 < x) :
    (t+1)*x^2 ≤ t*x^(2-e) + x^(2+t*e) := by
  rw [Real.rpow_sub hx,Real.rpow_add hx,Real.rpow_two,Real.rpow_def_of_pos hx e,
    Real.rpow_def_of_pos hx (t*e),div_eq_mul_inv,← Real.exp_neg]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(log x * e))) ht.le
  have h' := Real.add_one_le_exp (log x * (t*e))
  have h'' : t + 1 ≤ t*exp (-(log x*e)) + exp (log x*(t*e)) := by linarith only [h,h']
  linarith only [mul_le_mul_of_nonneg_left h'' (sq_nonneg x)]

lemma rawMoments {loss k e t : ℝ} {u : X → ℝ} {r : ℝ → ℝ} (hk : 1/2≤k) (hk' : k≤2) (he : 0 < e) (he' : e < 1/2)
    (ht : 0 < t) (hu : tuple k e t u) (hm : Measurable r) (hp : ∀ x, 0 < x → 0 < r x)
    (hr : ∀ᵐ x ∂volume, normF k e t u x = r ‖x‖)
    (ha : 1-area (normF k e t u) ≤ 12*loss*t*e^2) :
    MM e t (12*loss) (fun s => r (exp s)) ∧
    (∫ s, rad s * (r (exp s))^2) ≤ 1 := by
  obtain ⟨h1,h2,_⟩ := norm_moments hk hk' he he' ht (ground hk hk' he he' ht hu)
  have hP (a : ℝ) (h : (∫ x, |normF k e t u x|^a) = 1) :
      (∫ s, rad s * (r (exp s))^a) = 1 := by
    rw [← h]
    refine Eq.trans ?_ (Eq.trans (polar3 (fun z => |r z|^a)).1.symm ?_)
    · apply integral_congr_ae
      filter_upwards with s
      rw [abs_of_pos (hp _ (exp_pos s))]
      rfl
    · apply integral_congr_ae
      filter_upwards [hr] with x hx using by rw [hx]
  have hi := hP _ h1
  have hj := hP _ h2
  have hs : area (normF k e t u) = ∫ s, rad s * (r (exp s))^2 := by
    refine Eq.trans ?_ (polar3 (fun z => r z ^2)).1
    apply integral_congr_ae
    filter_upwards [hr] with x hx using by rw [hx]
  have hl : Integrable (fun s => rad s * (r (exp s))^(2-e)) volume :=
    by by_contra hh; rw [integral_undef hh] at hi; exact zero_ne_one hi
  have hh : Integrable (fun s => rad s * (r (exp s))^(2+t*e)) volume :=
    by by_contra hh; rw [integral_undef hh] at hj; exact zero_ne_one hj
  have hb : (∫ s, rad s * (r (exp s))^2) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < t+1 by positivity)
    rw [← integral_const_mul]
    have hu' := (hl.const_mul t).add hh
    apply le_trans (integral_mono_of_nonneg (ae_of_all _ (fun s => by unfold rad; positivity))
      hu' ?_)
    · simp only [Pi.add_apply]
      rw [integral_add (hl.const_mul t) hh,integral_const_mul,hi,hj]
      exact le_of_eq (by ring)
    · filter_upwards with s
      have hc : 0 ≤ rad s := by unfold rad; positivity
      simp only [Pi.add_apply]
      linarith only [mul_le_mul_of_nonneg_left
        (massUpper (e := e) ht (hp _ (exp_pos s))) hc]
  have hsq : Integrable (fun s => rad s * (r (exp s))^2) volume := by
    refine (hl.add hh).mono' (by unfold rad; fun_prop) ?_
    filter_upwards with s
    have hc : 0 ≤ rad s := by unfold rad; positivity
    rw [Pi.add_apply,Real.norm_of_nonneg (mul_nonneg hc (sq_nonneg _)),← mul_add]
    exact mul_le_mul_of_nonneg_left (TF082.Density.sq_le he (mul_pos ht he)
      (hp _ (exp_pos s)).le) hc
  exact ⟨⟨fun s => hp _ (exp_pos s),hi,hj,by linarith only [ha,hs],hsq⟩,hb⟩

end TF081
