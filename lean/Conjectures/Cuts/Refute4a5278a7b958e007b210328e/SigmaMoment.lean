import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.SigmaDivide

noncomputable section
open Metric Set Filter MeasureTheory Real
namespace Shift18.Sig

def Control (f : ℂ → ℂ) (m D : ℝ) : Prop :=
  (∀ᵐ x : ℝ ∂μ, 0 < ‖f x‖) ∧ Integrable (fun x => (W f m x)^2) μ ∧
    (∫ x, (W f m x)^2 ∂μ) ≤ D

lemma by_majorant {f m z} (hf : Good f m z) {G : ℝ → ℝ} {D : ℝ}
    (hg : Integrable G μ) (hi : (∫ t, G t ∂μ) ≤ D)
    (hd : ∀ᵐ t : ℝ ∂μ, 0 < ‖f t‖ ∧ (W f m t)^2 ≤ G t) : Control f m D := by
  have hm := hd.mono (fun _ h => h.2)
  have hsq : Integrable (fun x => (W f m x)^2) μ :=
    hg.mono' ((meas hf.diff m).pow_const (2:ℕ)).aestronglyMeasurable
      (hm.mono fun t ht => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (W f m t))] using ht)
  exact ⟨hd.mono (fun _ h => h.1),hsq,(integral_mono_ae hsq hg hm).trans hi⟩

private lemma sq_est {w u v b c : ℝ} (h : u+v-c ≤ w) (h' : w ≤ b) :
    w^2 ≤ b^2 + 3*c^2 + 3*(u^2+v^2) := by
  rcases le_total 0 w with h0|h0
  · have hl := pow_le_pow_left₀ h0 h' 2
    nlinarith only [hl,sq_nonneg c,sq_nonneg u,sq_nonneg v]
  · have hl := pow_le_pow_left₀ (neg_nonneg.mpr h0) (neg_le_neg h) 2
    nlinarith only [hl,sq_nonneg b,sq_nonneg (u-v),sq_nonneg (u+c),sq_nonneg (v+c)]

private def V := U^2 + 3*(Real.log 30)^2

private theorem Vpos : 0 < V := by
  have hp : 0 < U := lt_of_lt_of_le one_pos U_one
  unfold V
  positivity

private theorem initial {f m z} (hf : Good f m z)
    (hm : ∀ x ∈ seg, m/20 < ‖f x‖) {D : ℝ} (hD : 7*V ≤ D) :
    Control f m D := by
  apply by_majorant hf (G := fun _ => V) (integrable_const _)
  · rw [integral_const,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right mass_seg Vpos.le).trans hD
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet seg from measurableSet_Icc)]
    with t ht
  have h1 : m/30 ≤ ‖f t‖ := by linarith [hm t ht,hf.pos]
  have h2 : 0 < ‖f t‖ := by linarith [hf.pos]
  have hlo := Real.log_le_log (div_pos hf.pos (by norm_num)) h1
  rw [Real.log_div hf.pos.ne' (by norm_num)] at hlo
  refine ⟨h2,?_⟩
  have hlow : 0+0-Real.log 30 ≤ W f m t := by unfold W;linarith
  simpa only [V,zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero,add_zero] using
    sq_est hlow (hf.W_le ht h2)

private theorem promote {f m z} (hf : Good f m z)
    {a : ℝ} (_ha : a ∈ seg) (hmin : ∀ t ∈ seg, ‖f a‖ ≤ ‖f t‖)
    {I K : ℝ} (hI : Control (cut f a) m I)
    (hint : Integrable (fun t => (Real.log |t-a|)^2) μ)
    (hk : (∫ t, (Real.log |t-a|)^2 ∂μ) ≤ K) :
    Control f m (7*V + 3*(I+K)) := by
  have hu : Integrable (fun t => (W (cut f a) m t)^2 + (Real.log |t-a|)^2) μ := hI.2.1.add hint
  apply by_majorant hf (G := fun t => V + 3*((W (cut f a) m t)^2 + (Real.log |t-a|)^2))
    ((integrable_const _).add (hu.const_mul 3))
  · rw [integral_add (integrable_const _) (hu.const_mul 3),integral_const,smul_eq_mul,
      integral_const_mul,integral_add hI.2.1 hint]
    exact add_le_add (mul_le_mul_of_nonneg_right mass_seg Vpos.le)
      (mul_le_mul_of_nonneg_left (add_le_add hI.2.2 hk) (by norm_num))
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet seg from measurableSet_Icc),
    Measure.ae_ne μ a,hI.1] with t ht hne hg
  obtain ⟨hp,hl⟩ := cut_lower hf (hmin t ht) hne hg
  exact ⟨hp,sq_est hl (hf.W_le ht hp)⟩

private theorem step (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {f m z}, Good f m z →
      U*m < (6/5:ℝ)^n * ‖f z‖ → Control f m D := by
  induction n with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro f m z hf h
    rw [pow_zero,one_mul] at h
    exact False.elim ((not_lt_of_ge hf.at_z) h)
  | succ n ih =>
    obtain ⟨I,hi,H⟩ := ih
    obtain ⟨K,hk,Hk⟩ := log_square_shift
    have hv := Vpos
    refine ⟨7*V+3*(I+K),by positivity,?_⟩
    intro f m z hf h
    obtain ⟨a,ha,hmin⟩ := real_min hf
    by_cases h0 : ‖f a‖ ≤ m/20
    · have hg := cut_step hf ha h0
      rw [pow_succ,mul_assoc] at h
      have hg' := H hg.1 (lt_of_lt_of_le h
        (mul_le_mul_of_nonneg_left hg.2 (by positivity)))
      exact promote hf ha hmin hg' (Hk a ha).1 (Hk a ha).2
    · exact initial hf (fun x hx => lt_of_lt_of_le (lt_of_not_ge h0) (hmin x hx))
        (by linarith)

theorem uniform :
    ∃ D : ℝ, 0 < D ∧ ∀ {f m z}, Good f m z → Control f m D := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*U) (show (1:ℝ) < 6/5 by norm_num)
  obtain ⟨D,hD,H⟩ := step n
  refine ⟨D,hD,?_⟩
  intro f m z hf
  apply H hf
  have h := mul_lt_mul_of_pos_right hn hf.pos
  have h' := mul_le_mul_of_nonneg_left hf.large (show 0 ≤ (6/5:ℝ)^n by positivity)
  linarith

theorem Control.int {f m z D} (h : Control f m D) (hf : Good f m z) :
    Integrable (fun x : ℝ => Real.log ‖f x‖) μ := by
  have i : MemLp (W f m) 2 μ :=
    (memLp_two_iff_integrable_sq (meas hf.diff m).aestronglyMeasurable).mpr h.2.1
  have j : Integrable (fun t => W f m t + Real.log m) μ := (i.integrable (by norm_num)).add (integrable_const (Real.log m))
  simpa only [W,sub_add_cancel] using j
end Shift18.Sig
