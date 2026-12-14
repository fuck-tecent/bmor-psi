import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSModel
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Units

/- TransformLip -/
section SourceTransformLip

namespace WangDS
open MeasureTheory Function DS5Plan

noncomputable section

namespace ModelMajor

/- Adapted from Droll et al., goldbach-frontier b9a1090c, ModelMajorAux2,
   Apache-2.0, for compiler version 4.36.0. -/
theorem norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have e2 : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [e_eq_exp_I_mul, Complex.norm_exp_I_mul_ofReal_sub_one, e2, Real.norm_eq_abs, abs_mul,
    abs_two]

theorem norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [norm_e_sub_one]
  have h : |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  linarith

theorem phase_lip (x y : ℝ) : ‖e x - e y‖ ≤ 2*Real.pi*|x-y| := by
  have hx := ModelMajor.e_add (x-y) y
  rw [sub_add_cancel] at hx
  rw [hx, ← sub_one_mul, norm_mul, norm_e, mul_one]
  exact norm_e_sub_one_le _

end ModelMajor

namespace Rectangle

def rect : Set (ℝ × ℝ) := Set.Icc (0:ℝ) 3 ×ˢ Set.Icc (0:ℝ) 3

def vanishes (W : ℝ → ℝ → ℂ) := ∀ u v, u ∉ Set.Icc (1/2:ℝ) 3 ∨ v ∉ Set.Icc (1/2:ℝ) 3 →
  W u v = 0

def wave (W : ℝ → ℝ → ℂ) (s t : ℝ) (p : ℝ × ℝ) := W p.1 p.2 * e (-(s*p.1+t*p.2))

theorem off {W : ℝ → ℝ → ℂ} (hw : vanishes W) (p : ℝ × ℝ) (hp : p ∉ rect) :
    W p.1 p.2 = 0 := by
  apply hw
  rw [← not_and_or]
  intro h
  exact hp ⟨⟨by linarith [h.1.1],h.1.2⟩,⟨by linarith [h.2.1],h.2.2⟩⟩

theorem integrable_wave {W : ℝ → ℝ → ℂ} (hw : vanishes W) (hc : Continuous (uncurry W))
    (s t : ℝ) : Integrable (wave W s t) (volume.prod volume) := by
  have he : Continuous (fun p : ℝ × ℝ => e (-(s*p.1+t*p.2))) := by unfold e; fun_prop
  apply (hc.mul he).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc :
    IsCompact rect)
  intro p hp
  change W p.1 p.2 * e _ = 0
  rw [off hw p hp, zero_mul]

theorem norm_2d {f : ℝ × ℝ → ℂ} {M : ℝ} (hz : ∀ p ∉ rect, f p = 0)
    (hf : ∀ p ∈ rect, ‖f p‖ ≤ M) :
    ‖∫ p, f p ∂(volume.prod volume)‖ ≤ 9*M := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hfin : (volume.prod volume) rect < ⊤ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact rect).measure_lt_top
  refine (norm_setIntegral_le_of_norm_le_const hfin hf).trans_eq ?_
  rw [Measure.real, rect, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num)]
  ring

theorem ft_bound {W : ℝ → ℝ → ℂ} {M : ℝ}
    (hw : vanishes W) (hc : Continuous (uncurry W)) (hm : ∀ p, ‖uncurry W p‖ ≤ M) (s t : ℝ) :
    ‖ft2 W s t‖ ≤ 9*M := by
  rw [show ft2 W s t = ∫ p, wave W s t p ∂volume.prod volume from (integral_prod _ (integrable_wave hw hc s t)).symm]
  apply norm_2d
  · intro p hp
    rw [wave, off hw _ hp, zero_mul]
  intro p _
  rw [wave, norm_mul, ModelMajor.norm_e, mul_one]
  exact hm p

theorem phase_diff {s t s' t' : ℝ} (p : ℝ × ℝ) (hp : p ∈ rect) :
    |-(s*p.1+t*p.2) - -(s'*p.1+t'*p.2)| ≤ (|s-s'|+|t-t'|)*3 := by
  rw [show -(s*p.1+t*p.2) - -(s'*p.1+t'*p.2) = -((s-s')*p.1 + (t-t')*p.2) by ring,
    abs_neg, add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hp.1.1,abs_of_nonneg hp.2.1]
  exact add_le_add (mul_le_mul_of_nonneg_left hp.1.2 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hp.2.2 (abs_nonneg _))

set_option maxHeartbeats 500000 in
theorem ft_lip {W : ℝ → ℝ → ℂ} {M : ℝ}
    (hw : vanishes W) (hc : Continuous (uncurry W)) (hm : ∀ p, ‖uncurry W p‖ ≤ M)
    (s t s' t' : ℝ) :
    ‖ft2 W s t - ft2 W s' t'‖ ≤ 54*Real.pi*M*(|s-s'|+|t-t'|) := by
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hm (0,0))
  have hi := integrable_wave hw hc s t
  have hi' := integrable_wave hw hc s' t'
  have eq (u v : ℝ) : ft2 W u v = ∫ p, wave W u v p ∂volume.prod volume :=
    (integral_prod _ (integrable_wave hw hc u v)).symm
  rw [eq,eq, ← integral_sub hi hi']
  rw [show 54*Real.pi*M*(|s-s'|+|t-t'|)=9*(M*(2*Real.pi*((|s-s'|+|t-t'|)*3))) by ring]
  apply norm_2d
  · intro p hp
    simp only [wave,off hw p hp,zero_mul,sub_self]
  intro p hp
  rw [wave,wave, ← mul_sub, norm_mul]
  exact mul_le_mul (hm p) ((ModelMajor.phase_lip _ _).trans
    (mul_le_mul_of_nonneg_left (phase_diff p hp) (by positivity))) (norm_nonneg _) h0

end Rectangle
end
end WangDS

end SourceTransformLip

/- WangSieve -/
section SourceWangSieve

namespace WangSieve

open Finset

noncomputable def phase (q : ℕ) [NeZero q] (t : (ZMod q)ˣ) (x : ℚ) : ℂ :=
  ZMod.stdAddChar ((t : ZMod q) * (x.num : ZMod q) * (x.den : ZMod q)⁻¹)

noncomputable def transform (A : Finset ℚ) (b : ℚ → ℂ)
    (q : ℕ) [NeZero q] (t : (ZMod q)ˣ) : ℂ :=
  ∑ x ∈ A.filter (fun x => x.den.Coprime q), b x * phase q t x

def RationalSieve : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ Q M L : ℕ, 1 ≤ Q → 1 ≤ M → 1 ≤ L →
    ∀ (A : Finset ℚ) (b : ℚ → ℂ),
    (∀ x ∈ A, x.num.natAbs ≤ M ∧ x.den ≤ L) →
    (∑ i ∈ range Q, ∑ t : (ZMod (i+1))ˣ, ‖transform A b (i+1) t‖ ^ 2) ≤
      C * ((Q:ℝ) * M * L)^ε * ((Q:ℝ)^2 + (M:ℝ)*L) * ∑ x ∈ A, ‖b x‖^2

end WangSieve

end SourceWangSieve
