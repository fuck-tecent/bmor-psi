import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Basic

open MeasureTheory Set Filter

noncomputable section
namespace Shift18

private theorem halfwin_cont : Continuous halfwin := by unfold halfwin; fun_prop

private theorem halfwin_change (u v : ℝ) : |halfwin u - halfwin v| ≤ |u-v| := by
  unfold halfwin
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  have h := abs_min_sub_min_le_max (|u|/a) 1 (|v|/a) 1
  simp only [sub_self, abs_zero, ← sub_div,
    abs_div, abs_of_pos a_pos] at h
  rw [max_eq_left (div_nonneg (abs_nonneg _) a_pos.le)] at h
  have h₂ : |min (|u| / a) 1 - min (|v| / a) 1| ≤ |u-v| / a :=
    h.trans (div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub u v) a_pos.le)
  calc
    |Real.pi * min (|u| / a) 1 / 2 - Real.pi * min (|v| / a) 1 / 2| =
        (Real.pi/2) * |min (|u| / a) 1 - min (|v| / a) 1| := by
      rw [show Real.pi * min (|u| / a) 1 / 2 - Real.pi * min (|v| / a) 1 / 2 =
        Real.pi/2 * (min (|u| / a) 1 - min (|v| / a) 1) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)]
    _ ≤ (Real.pi/2) * (|u-v| / a) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ |u-v| := by
      have h₃ : Real.pi / 2 ≤ a := by linarith [Real.pi_lt_four,a_bounds.1]
      calc
        _ ≤ a * (|u-v| / a) := mul_le_mul_of_nonneg_right h₃ (div_nonneg (abs_nonneg _) a_pos.le)
        _ = _ := by field_simp [a_pos.ne']

private theorem g_change (u v : ℝ) :
    |g u - g v| ≤ 2 * |halfwin u| * |u-v| + |u-v|^2 := by
  rw [g_half, g_half, show halfwin u ^ 2 - halfwin v ^ 2 =
    2 * halfwin u * (halfwin u - halfwin v) - (halfwin u - halfwin v)^2 by ring]
  have h := halfwin_change u v
  calc
    _ ≤ |2*halfwin u*(halfwin u-halfwin v)| + |(halfwin u-halfwin v)^2|  := by simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le _ (0:ℝ) _)
    _ ≤ _ := by
      rw [show |(halfwin u-halfwin v)^2| = |halfwin u-halfwin v|^2 by rw [sq_abs,abs_of_nonneg (sq_nonneg _)], abs_mul,abs_mul,show |(2:ℝ)| = 2 by norm_num]
      exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
        (pow_le_pow_left₀ (abs_nonneg _) h 2)

private theorem e_add (u v : ℝ) : e (u+v) = e u * e v := by
  simp [e,Complex.ofReal_add,mul_add,Complex.exp_add]

private theorem phase_change (u v : ℝ) : ‖e u - e v‖ ≤ |u-v| := by
  rw [show e u - e v = (e (u-v) - 1)*e v by
    rw [sub_mul, ← e_add, sub_add_cancel,one_mul],
    norm_mul,e_norm,mul_one]
  simpa only [e, Complex.norm_real, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u-v))

private theorem density_support {μ : ℝ → ℝ} {c d x : ℝ} (hcd : |c-d| ≤ 1)
    (hx : x ∉ Icc (c-7) (c+7)) : g (x-d)*μ x = 0 := by
  have hxc : 7 ≤ |x-c| := le_of_not_gt fun h => by
    have h' := abs_lt.mp h
    exact hx ⟨by linarith only [h'.1], by linarith only [h'.2]⟩
  have h := abs_sub_le (x-c) (x-d) 0
  simp only [sub_zero,sub_sub_sub_cancel_left,abs_sub_comm d c] at h
  rw [g_zero (by linarith only [h, hxc, hcd, a_bounds.2]),zero_mul]

private theorem mass_window {μ : ℝ → ℝ} (c : ℝ) :
    (∫ x in Icc (c-7) (c+7), g (x-c)*μ x) = M μ c := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact fun x hx => density_support (c := c) (d := c) (by simp) hx

private theorem halfwin_moment {μ : ℝ → ℝ} (hμ : Continuous μ) (hn : ∀ x, 0 ≤ μ x)
    (c B : ℝ) (hB : (∫ x in Icc (c-7) (c+7), μ x) ≤ B) :
    (∫ x in Icc (c-7) (c+7), |halfwin (x-c)| * μ x)
      ≤ Real.sqrt (M μ c) * Real.sqrt B := by
  let U := Icc (c-7) (c+7)
  let f (x : ℝ) := |halfwin (x-c)| * Real.sqrt (μ x)
  let h (x : ℝ) := Real.sqrt (μ x)
  have hf : Continuous f :=
    ((halfwin_cont.comp (continuous_id.sub continuous_const)).abs).mul (Real.continuous_sqrt.comp hμ)
  have hh : Continuous h := Real.continuous_sqrt.comp hμ
  have f2 : ∀ x, f x ^ 2 = g (x-c)*μ x := by
    intro x
    simp [f,mul_pow,sq_abs,Real.sq_sqrt (hn x),g_half]
  have h2 : ∀ x, h x ^ 2 = μ x := fun x => Real.sq_sqrt (hn x)
  have fh : ∀ x, f x * h x = |halfwin (x-c)| * μ x := by
    intro x
    have hp := h2 x
    unfold f
    rw [mul_assoc,← pow_two,hp]
  have hc : (2:ℝ).HolderConjugate 2 := by
    constructor <;> norm_num
  have hfLp : MemLp f 2 (volume.restrict U) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
      ((hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hhLp : MemLp h 2 (volume.restrict U) :=
    (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).2
      ((hh.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hf' : MemLp f (ENNReal.ofReal 2) (volume.restrict U) := by simpa using hfLp
  have hh' : MemLp h (ENNReal.ofReal 2) (volume.restrict U) := by simpa using hhLp
  have him := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Eventually.of_forall (fun x => show 0 ≤ f x by unfold f; positivity))
    (Eventually.of_forall (fun x => show 0 ≤ h x from Real.sqrt_nonneg _)) hf' hh'
  simp_rw [fh,Real.rpow_two,f2,h2,← Real.sqrt_eq_rpow] at him
  change (∫ x in Icc (c-7) (c+7), |halfwin (x-c)| * μ x) ≤
    Real.sqrt (∫ x in Icc (c-7) (c+7), g (x-c)*μ x) *
      Real.sqrt (∫ x in Icc (c-7) (c+7), μ x) at him
  rw [mass_window] at him
  exact him.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _))

private theorem wave_eq_window {μ : ℝ → ℝ} {c d : ℝ} (hcd : |c-d| ≤ 1) (τ : ℝ) :
    e (τ*(d-c)) * wave μ d τ =
      ∫ x in Icc (c-7) (c+7), ((g (x-d)*μ x : ℝ):ℂ) * e (τ*(x-c)) := by
  rw [wave,← integral_const_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x =>
    ((g (x-d)*μ x : ℝ):ℂ) * e (τ*(x-c))) (fun x hx => by
      rw [density_support hcd hx, Complex.ofReal_zero,zero_mul])]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [← mul_assoc, mul_comm (e (τ * (d-c))), mul_assoc, ← e_add]
  congr 2; ring

private def carrier (μ : ℝ → ℝ) (c s t x : ℝ) : ℂ :=
  ((g (x-s)*μ x:ℝ):ℂ)*e (t*(x-c))

private theorem carrier_cont {μ : ℝ → ℝ} (hμ : Continuous μ) (c s t : ℝ) :
    Continuous (carrier μ c s t) := by
  unfold carrier
  exact (Complex.continuous_ofReal.comp ((g_cont.comp (continuous_id.sub continuous_const)).mul hμ)).mul
    (e_cont.comp (by fun_prop))

set_option maxHeartbeats 300000 in
theorem wave_lip : ∃ C : ℝ, 0 < C ∧ ∀ (μ : ℝ → ℝ) (c d ω τ B : ℝ),
    Continuous μ → (∀ x, 0 ≤ μ x) → 0 ≤ B → |c-d| ≤ 1 →
    (∫ x in Icc (c-7) (c+7), μ x) ≤ B →
    |‖wave μ c ω‖-‖wave μ d τ‖| ≤
      C*(|c-d| *Real.sqrt B*(Real.sqrt (M μ c)+|c-d| *Real.sqrt B) + |ω-τ| *M μ c) := by
  refine ⟨7,by norm_num,?_⟩
  intro μ c d ω τ B hμ hn hBn hcd hB
  let U := Icc (c-7) (c+7)
  have hw₁ : wave μ c ω = ∫ x in U, carrier μ c c ω x := by
    have hh := wave_eq_window (μ := μ) (c := c) (d := c) (by simp : |c-c| ≤ 1) ω
    rw [sub_self,mul_zero,show e 0 = 1 by simp [e],one_mul] at hh
    exact hh
  have hw₂ : ‖wave μ d τ‖ = ‖∫ x in U, carrier μ c d τ x‖ := by
    have hh := congrArg norm (wave_eq_window (μ := μ) hcd τ)
    rwa [norm_mul,e_norm,one_mul] at hh
  rw [hw₁,hw₂]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← integral_sub ((carrier_cont hμ c c ω).continuousOn.integrableOn_compact isCompact_Icc)
    ((carrier_cont hμ c d τ).continuousOn.integrableOn_compact isCompact_Icc)]
  refine (norm_integral_le_integral_norm _).trans ?_
  let f (x : ℝ) := (7*|ω-τ|) * (g (x-c)*μ x) +
    (2*|c-d|) * (|halfwin (x-c)| *μ x) + |c-d|^2 * μ x
  have hh₁ : Continuous (fun x : ℝ => g (x-c)*μ x) :=
    (g_cont.comp (continuous_id.sub continuous_const)).mul hμ
  have hh₂ : Continuous (fun x : ℝ => |halfwin (x-c)| * μ x) :=
    ((halfwin_cont.comp (continuous_id.sub continuous_const)).abs).mul hμ
  have hfF : Continuous f :=
    ((continuous_const.mul hh₁).add (continuous_const.mul hh₂)).add (continuous_const.mul hμ)
  have hu : ∀ x ∈ U, ‖carrier μ c c ω x - carrier μ c d τ x‖ ≤ f x := by
    intro x hx
    have hxc : |x-c| ≤ 7 := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hphase := (phase_change (ω*(x-c)) (τ*(x-c))).trans (show
        |ω*(x-c)-τ*(x-c)| ≤ 7*|ω-τ| by
      rw [← sub_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left hxc (abs_nonneg _)).trans (by rw [mul_comm]))
    have hg := g_change (x-c) (x-d)
    rw [sub_sub_sub_cancel_left,abs_sub_comm d c] at hg
    have he : carrier μ c c ω x-carrier μ c d τ x =
        ((g (x-c)*μ x:ℝ):ℂ)*(e (ω*(x-c))-e (τ*(x-c))) +
        (((g (x-c)-g (x-d))*μ x:ℝ):ℂ)*e (τ*(x-c)) := by
      push_cast
      unfold carrier
      push_cast
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,e_norm,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (g_range _).1 (hn x)),
      abs_mul,abs_of_nonneg (hn x)]
    calc
      _ ≤ (g (x-c)*μ x)*(7*|ω-τ|) +
          (2*|halfwin (x-c)| *|c-d| + |c-d|^2)*μ x := add_le_add (mul_le_mul_of_nonneg_left hphase (mul_nonneg (g_range _).1 (hn x)))
          (mul_le_mul_of_nonneg_right hg (hn x))
      _ = f x := by unfold f; ring
  refine (setIntegral_mono_on (((carrier_cont hμ c c ω).sub
      (carrier_cont hμ c d τ)).norm.continuousOn.integrableOn_compact isCompact_Icc)
      (hfF.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hu).trans ?_
  have hi₁ := hh₁.continuousOn.integrableOn_compact (μ := volume) (K := U) isCompact_Icc
  have hi₂ := hh₂.continuousOn.integrableOn_compact (μ := volume) (K := U) isCompact_Icc
  have hi₃ := hμ.continuousOn.integrableOn_compact (μ := volume) (K := U) isCompact_Icc
  have hi : (∫ x in U, f x) =
      (7 * |ω-τ|) * (∫ x in U, g (x-c)*μ x) +
      (2 * |c-d|) * (∫ x in U, |halfwin (x-c)| * μ x) +
      |c-d|^2 * (∫ x in U, μ x) := by
    have h₁ := integral_add (hi₁.const_mul (7 * |ω-τ|)) (hi₂.const_mul (2 * |c-d|))
    have h₂ := integral_add ((hi₁.const_mul (7 * |ω-τ|)).add
      (hi₂.const_mul (2 * |c-d|))) (hi₃.const_mul (|c-d|^2))
    dsimp only [Pi.add_apply] at h₂
    unfold f
    rw [h₂,h₁]
    simp only [integral_const_mul]
  change (∫ x in U, f x) ≤ _
  rw [hi]
  rw [mass_window]
  have hin := halfwin_moment hμ hn c B hB
  have hS := Real.sq_sqrt hBn
  have hSq : (|c-d|^2 * B) = (|c-d| * Real.sqrt B)^2 := by rw [mul_pow,hS]
  calc
    _ ≤ (7*|ω-τ|)*M μ c + (2*|c-d|)*(Real.sqrt (M μ c)*Real.sqrt B) +
          |c-d|^2*B := by
       exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hin (show 0 ≤ 2 * |c-d| by positivity)) _)
         (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
    _ ≤ _ := by
      rw [hSq]
      nlinarith only [show 0 ≤ |c-d| *Real.sqrt B*Real.sqrt (M μ c) by positivity,
        sq_nonneg (|c-d| * Real.sqrt B)]

theorem wave_zero_mass {μ : ℝ → ℝ} (hn : ∀ x, 0 ≤ μ x) (c : ℝ) :
    ‖wave μ c 0‖ = M μ c := by
  simp only [wave,zero_mul,e,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,M]
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact integral_nonneg fun x => mul_nonneg (g_range _).1 (hn x)

end Shift18
