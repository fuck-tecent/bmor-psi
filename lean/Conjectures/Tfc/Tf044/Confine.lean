import Conjectures.Tfc.Tf044.Prior45Weight
import Conjectures.Tfc.Tf044.Prior45Plateau

noncomputable section
open MeasureTheory Set TfcTf000 TF45
open Tf042Selection.Selection033 (maxer)
open Dot042 (offset)
namespace TF44

def confining (m : ℝ) (N : ℕ) (g : ℝ → ℝ) (A μ t : ℝ) :=
  A-2*t+2*(m/((N:ℝ)*(2-m)))*(m-1)*(g (Real.exp t))^(m-2)+2*μ

theorem meas (m : ℝ) (N : ℕ) {g : ℝ → ℝ} (hg : AntitoneOn g (Ici 0)) (A μ : ℝ) :
    Measurable (confining m N g A μ) := by
  have ha : Antitone (fun t => g (Real.exp t)) := fun x y xy =>
    hg (Real.exp_pos x).le (Real.exp_pos y).le (Real.exp_le_exp.mpr xy)
  have h := ha.measurable
  unfold confining
  exact ((measurable_const.sub (measurable_const.mul measurable_id)).add
    (measurable_const.mul (h.pow_const (m-2)))).add measurable_const

variable {N : ℕ} {m : ℝ} {f : Profile N} {g : ℝ → ℝ}

private theorem grow (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : AntitoneOn g (Ici 0))
    (he : ∀ᵐ x ∂volume, f x=g ‖x‖) (A μ : ℝ) :
    ∃ ε c D : ℝ, 0 < ε ∧ 0 < c ∧ ∀ t, 1 + |t| + c*Real.exp (ε*t) ≤ confining m N g A μ t+D := by
  let _ : NeZero N := ⟨by omega⟩
  let d := (N:ℝ)*(2-m)/m
  have hm0 := zero_lt_one.trans hm
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have hd : 0 < d := div_pos (mul_pos hn0 (sub_pos.mpr hu)) hm0
  let L := 2*(m/((N:ℝ)*(2-m)))*(m-1)
  have hl : 0 < L := mul_pos (mul_pos (by norm_num) (div_pos hm0
    (mul_pos hn0 (sub_pos.mpr hu)))) (sub_pos.mpr hm)
  obtain ⟨_,hS,hs,_⟩ := noPlateau hn hm hu hf
  have hpos : ∀ᵐ x ∂volume, 0 < f x := hS.mono fun x hx => hs x hx
  obtain ⟨c,C,hc,_,hb⟩ := uniformGrowth (N:=N) hm hu 0 L hl
  have hb' := hb hg he hf.1.2.2.1 (radialPos hg he hpos)
  let z := Real.log (6/(c*d))
  let B := |3/d*(z-1)|
  refine ⟨d,c/2,1+B+C-A-2*μ,hd,by positivity,?_⟩
  intro t
  have hlower : c*Real.exp (d*t)-C ≤ L*(g (Real.exp t))^(m-2) := by
    have h := hb' (Real.exp t) (Real.exp_pos t).le
    rw [zero_add] at h
    have hpow := Real.rpow_le_rpow (Real.exp_pos t).le
      (show Real.exp t ≤ 1+Real.exp t by linarith) hd.le
    rw [←Real.exp_mul,mul_comm t d] at hpow
    exact (sub_le_sub (mul_le_mul_of_nonneg_left hpow hc.le) (le_refl C)).trans h
  have hv : 2*t + |t| ≤ c/2*Real.exp (d*t)+B := by
    rcases le_total t 0 with ht|ht
    · rw [abs_of_nonpos ht]
      have h0 : 0 ≤ c/2*Real.exp (d*t)+B := by unfold B; positivity
      linarith
    rw [abs_of_nonneg ht]
    have he' := Real.add_one_le_exp (d*t-z)
    rw [Real.exp_sub,show Real.exp z = 6/(c*d) from Real.exp_log (by positivity)] at he'
    have hw := mul_le_mul_of_nonneg_left he' (show 0 ≤ 3/d by positivity)
    rw [show 3/d*(Real.exp (d*t)/(6/(c*d))) = c/2*Real.exp (d*t) by field_simp; norm_num,
      show 3/d*(d*t-z+1) = 3*t-3/d*(z-1) by field_simp; ring] at hw
    linarith only [hw,show 3/d*(z-1) ≤ B from le_abs_self _]
  change _ ≤ A-2*t+L*(g (Real.exp t))^(m-2)+2*μ+_
  linarith only [hlower,hv]

theorem confine (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : AntitoneOn g (Ici 0))
    (he : ∀ᵐ x ∂volume, f x=g ‖x‖) (A μ : ℝ) :
    ∃ C : ℝ, (∀ᵐ x : ℝ ∂volume, 1 ≤ confining m N g A μ x+C) ∧
    (∀ M : ℝ, ∃ R : ℝ, ∀ᵐ x : ℝ ∂volume, R≤|x| → M≤confining m N g A μ x+C) := by
  obtain ⟨ε,c,D,_,hc,hd⟩ := grow hn hm hu hf hg he A μ
  refine ⟨D,.of_forall fun x => ?_,fun M => ⟨M,.of_forall fun x hx => ?_⟩⟩
  · linarith only [hd x,abs_nonneg x,mul_pos hc (Real.exp_pos (ε*x))]
  · linarith only [hx,hd x,mul_pos hc (Real.exp_pos (ε*x))]

theorem costs (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : AntitoneOn g (Ici 0))
    (he : ∀ᵐ x ∂volume, f x=g ‖x‖) (A μ : ℝ) {C : ℝ} {v : ℝ → ℝ}
    (hv : MemLp v 2 volume)
    (hi : Integrable (fun t => (confining m N g A μ t+C)*v t^2) volume) :
    Integrable (fun t => t*v t^2) volume ∧
    Integrable (fun t => g (Real.exp t)^(m-2)*v t^2) volume ∧
    ∃ ε : ℝ, 0 < ε ∧ Integrable (fun t => Real.exp (ε*t)*v t^2) volume := by
  obtain ⟨ε,c,D,hε,hc,hd⟩ := grow hn hm hu hf hg he A μ
  have hv2 : Integrable (fun t => v t^2) volume := hv.integrable_sq
  have iw : Integrable (fun t => (confining m N g A μ t+D)*v t^2) volume := by
    apply (hi.add (hv2.const_mul (D-C))).congr
    filter_upwards with t
    simp only [Pi.add_apply]
    ring
  have it : Integrable (fun t => t*v t^2) volume := by
    refine iw.mono' (measurable_id.aestronglyMeasurable.mul hv2.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (v t))]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd t,mul_pos hc (Real.exp_pos (ε*t))])
      (sq_nonneg _)
  have ie : Integrable (fun t => Real.exp (ε*t)*v t^2) volume := by
    have ie' : Integrable (fun t => c*(Real.exp (ε*t)*v t^2)) volume := by
      refine iw.mono' (((measurable_const.mul measurable_id).exp.aestronglyMeasurable.mul
        hv2.aestronglyMeasurable).const_mul c) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ c*(Real.exp (ε*t)*v t^2)),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hd t, abs_nonneg t]) (sq_nonneg _)
    simpa only [inv_mul_cancel_left₀ hc.ne'] using ie'.const_mul c⁻¹
  refine ⟨it,?_,ε,hε,ie⟩
  let L := 2*(m/((N:ℝ)*(2-m)))*(m-1)
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn
  have hl : 0 < L := mul_pos (mul_pos (by norm_num) (div_pos (zero_lt_one.trans hm)
    (mul_pos hn0 (sub_pos.mpr hu)))) (sub_pos.mpr hm)
  apply (((hi.add (it.const_mul 2)).sub (hv2.const_mul (A+2*μ+C))).const_mul L⁻¹).congr
  filter_upwards with t
  simp only [Pi.sub_apply,Pi.add_apply]
  apply mul_left_cancel₀ hl.ne'
  rw [mul_inv_cancel_left₀ hl.ne']
  unfold confining L
  ring

end TF44
