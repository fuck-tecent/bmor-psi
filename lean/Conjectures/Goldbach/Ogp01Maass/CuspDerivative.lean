import Conjectures.Goldbach.Ogp01Maass.CuspGradient

noncomputable section
namespace MaassReduction.Harcos

-- The scale invariant interior estimate for the real derivative.
def Gradient (f : ℂ → ℂ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ z : ℂ, 0 < z.im → ‖fderiv ℝ f z‖ ≤ L / z.im

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

set_option maxHeartbeats 1000000 in
lemma cusp_derivative (H : Form χ f a) {L : ℝ}
    (hg : ∀ z : ℂ, 0 < z.im → ‖fderiv ℝ f z‖ ≤ L / z.im)
    {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => f (-1/(z+s))) t ∧
    ‖deriv (fun s : ℝ => f (-1/(z+s))) t‖ ≤ L / z.im := by
  let w := z + (t:ℂ)
  have hi : w.im = z.im := by simp [w]
  have hw : 0 < w.im := hi.symm ▸ hz
  have hn : w ≠ 0 := fun h => by simp [h] at hw
  have hu : HasDerivAt (fun s : ℝ => z + (s:ℂ)) 1 t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add z
  have hv : HasDerivAt (fun s : ℝ => -1/(z+s)) (1/w^2) t := by
    simpa only [Pi.neg_apply, Pi.inv_apply, neg_div, one_div, neg_neg, w] using!
      (hu.inv hn).neg
  have ho : IsOpen {x : ℂ | 0 < x.im} := isOpen_lt continuous_const Complex.continuous_im
  have hp : -1/w ∈ {x : ℂ | 0 < x.im} := negative_inverse_pos hw
  have hf : DifferentiableAt ℝ f (-1/w) :=
    (H.smooth.differentiableOn (by norm_num) _ hp).differentiableAt (ho.mem_nhds hp)
  have hc : HasDerivAt (fun s : ℝ => f (-1/(z+s))) (fderiv ℝ f (-1/w) (1/w^2)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hv
  refine ⟨hc.differentiableAt,?_⟩
  rw [hc.deriv]
  refine ((fderiv ℝ f (-1/w)).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (hg _ hp) (norm_nonneg _)).trans_eq ?_)
  rw [neg_div,one_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg,
    Complex.normSq_eq_norm_sq,hi,norm_div,norm_one,norm_pow]
  have hnorm := norm_pos_iff.mpr hn
  field_simp

theorem cusp_lipschitz (H : Form χ f a) (hg : Gradient f) : CuspLipschitz f := by
  obtain ⟨L,hL,hg⟩ := hg
  refine ⟨L,hL,fun z hz t => ?_⟩
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (cusp_derivative H hg hz s).1)
    (fun s _ => (cusp_derivative H hg hz s).2)
    (Set.mem_univ 0) (Set.mem_univ t)
  simpa only [Complex.ofReal_zero,add_zero,sub_zero,Real.norm_eq_abs,div_mul_eq_mul_div]
    using h

end MaassReduction.Harcos
end
