import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SoftDefs

/-! Conformal invariance of the weighted gradient (gap_and_operator Lemma 1.4).

For `g` in SL(2,Z) the Moebius map `w ↦ (A w + B)/(C w + D)` is holomorphic on the upper
half-plane with derivative `1/(C w + D)^2`; its real differential is multiplication by that
complex number, and `Im (g z) = Im z / |C z + D|^2`. Hence the weighted gradient pairing
`gradPair` is invariant. -/

namespace DISoft.SR

open Complex UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups ComplexConjugate

/-- The Moebius map of `g` on all of the complex plane (junk where the denominator vanishes). -/
noncomputable def mobC (g : SL(2, ℤ)) (w : ℂ) : ℂ :=
  (((g 0 0 : ℤ) : ℂ) * w + ((g 0 1 : ℤ) : ℂ)) / (((g 1 0 : ℤ) : ℂ) * w + ((g 1 1 : ℤ) : ℂ))

/-- Its complex derivative `1/(C w + D)^2`. -/
noncomputable def mobD (g : SL(2, ℤ)) (w : ℂ) : ℂ :=
  1 / (((g 1 0 : ℤ) : ℂ) * w + ((g 1 1 : ℤ) : ℂ)) ^ 2

theorem coe_smul_eq_mobC (g : SL(2, ℤ)) (τ : ℍ) : ((g • τ : ℍ) : ℂ) = mobC g τ := by
  rw [coe_specialLinearGroup_apply]
  simp [mobC]

theorem mobC_det (g : SL(2, ℤ)) :
    ((g 0 0 : ℤ) : ℂ) * ((g 1 1 : ℤ) : ℂ) - ((g 0 1 : ℤ) : ℂ) * ((g 1 0 : ℤ) : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem mobC_den_ne (g : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    ((g 1 0 : ℤ) : ℂ) * w + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp at h1 h2
  have hc : g 1 0 = 0 := by
    rcases h1 with h1 | h1
    · exact_mod_cast h1
    · linarith
  have hd : ((g 1 1 : ℤ) : ℂ) = 0 := by
    rw [hc] at h2
    simp at h2
    simp [h2]
  have := mobC_det g
  rw [hc, hd] at this
  simp at this

theorem hasDerivAt_mobC (g : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (mobC g) (mobD g w) w := by
  have hd := mobC_den_ne g hw
  have h := (((hasDerivAt_id w).const_mul ((g 0 0 : ℤ) : ℂ)).add_const ((g 0 1 : ℤ) : ℂ)).div
    (((hasDerivAt_id w).const_mul ((g 1 0 : ℤ) : ℂ)).add_const ((g 1 1 : ℤ) : ℂ)) hd
  have hn : ((g 0 0 : ℤ) : ℂ) * 1 * (((g 1 0 : ℤ) : ℂ) * id w + ((g 1 1 : ℤ) : ℂ)) -
      (((g 0 0 : ℤ) : ℂ) * id w + ((g 0 1 : ℤ) : ℂ)) * (((g 1 0 : ℤ) : ℂ) * 1) = 1 := by
    simp only [id]
    linear_combination mobC_det g
  rw [hn] at h
  exact h

theorem mobC_im_pos (g : SL(2, ℤ)) {w : ℂ} (hw : 0 < w.im) : 0 < (mobC g w).im := by
  have := coe_smul_eq_mobC g ⟨w, hw⟩
  have h2 : (mobC g w) = ((g • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) := by rw [this]
  rw [h2]
  exact (g • (⟨w, hw⟩ : ℍ)).im_pos

theorem lift_comp_smul_apply (g : SL(2, ℤ)) (f : ℍ → ℂ) {w : ℂ} (hw : 0 < w.im) :
    lift (fun τ => f (g • τ)) w = lift f (mobC g w) := by
  obtain ⟨τ, rfl⟩ : ∃ τ : ℍ, (τ : ℂ) = w := ⟨⟨w, hw⟩, rfl⟩
  rw [← coe_smul_eq_mobC]
  simp only [lift, ofComplex_apply]

theorem isOpen_upper : IsOpen {w : ℂ | 0 < w.im} :=
  isOpen_lt continuous_const Complex.continuous_im

theorem coe_mem_upper (z : ℍ) : (z : ℂ) ∈ {w : ℂ | 0 < w.im} := by
  simpa using z.im_pos

theorem lift_comp_smul_eventuallyEq (g : SL(2, ℤ)) (f : ℍ → ℂ) (z : ℍ) :
    lift (fun w => f (g • w)) =ᶠ[nhds (z : ℂ)]
      (lift f) ∘ (fun w : ℂ => ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)) := by
  refine Filter.EventuallyEq.of_eq (funext fun w => ?_)
  simp [lift]

theorem lift_comp_smul_eventuallyEq_mobC (g : SL(2, ℤ)) (f : ℍ → ℂ) (z : ℍ) :
    lift (fun w => f (g • w)) =ᶠ[nhds (z : ℂ)] (lift f) ∘ (mobC g) := by
  filter_upwards [isOpen_upper.mem_nhds (coe_mem_upper z)] with w hw
  exact lift_comp_smul_apply g f hw

theorem hasFDerivAt_lift_comp_smul (g : SL(2, ℤ)) {a : ℍ → ℂ} {z : ℍ} {L : ℂ →L[ℝ] ℂ}
    (ha : HasFDerivAt (lift a) L ((g • z : ℍ) : ℂ)) :
    HasFDerivAt (lift (fun w => a (g • w)))
      (L.comp (mobD g z • (1 : ℂ →L[ℝ] ℂ))) (z : ℂ) := by
  have hm := (hasDerivAt_mobC g (coe_mem_upper z)).complexToReal_fderiv
  rw [coe_smul_eq_mobC] at ha
  exact (ha.comp (z : ℂ) hm).congr_of_eventuallyEq (lift_comp_smul_eventuallyEq_mobC g a z)

theorem differentiableAt_lift_comp_smul (g : SL(2, ℤ)) {a : ℍ → ℂ} {z : ℍ}
    (ha : DifferentiableAt ℝ (lift a) ((g • z : ℍ) : ℂ)) :
    DifferentiableAt ℝ (lift (fun w => a (g • w))) (z : ℂ) :=
  (hasFDerivAt_lift_comp_smul g ha.hasFDerivAt).differentiableAt

theorem contDiffOn_lift_comp_smul (g : SL(2, ℤ)) {a : ℍ → ℂ}
    (ha : ContDiffOn ℝ 1 (lift a) {w : ℂ | 0 < w.im}) :
    ContDiffOn ℝ 1 (lift (fun w => a (g • w))) {w : ℂ | 0 < w.im} := by
  have hdiff : DifferentiableOn ℂ (mobC g) {w : ℂ | 0 < w.im} := fun w hw =>
    (hasDerivAt_mobC g hw).differentiableAt.differentiableWithinAt
  have hm : ContDiffOn ℝ 1 (mobC g) {w : ℂ | 0 < w.im} :=
    (hdiff.contDiffOn isOpen_upper).restrict_scalars ℝ
  have hc := ha.comp hm (fun w hw => mobC_im_pos g hw)
  exact hc.congr (fun w hw => lift_comp_smul_apply g a hw)

theorem clm_apply_eq (L : ℂ →L[ℝ] ℂ) (m : ℂ) :
    L m = (m.re : ℂ) * L 1 + (m.im : ℂ) * L Complex.I := by
  have e : m = (m.re : ℝ) • (1 : ℂ) + (m.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, real_smul, real_smul]

theorem clm_apply_mul_I (L : ℂ →L[ℝ] ℂ) (m : ℂ) :
    L (m * Complex.I) = (m.re : ℂ) * L Complex.I - (m.im : ℂ) * L 1 := by
  have e : m * Complex.I = (m.re : ℝ) • Complex.I + (-m.im : ℝ) • (1 : ℂ) := by
    apply Complex.ext <;> simp
  rw [e, map_add, map_smul, map_smul, real_smul, real_smul]
  push_cast
  ring

theorem dX_comp_smul (g : SL(2, ℤ)) {a : ℍ → ℂ} {z : ℍ}
    (ha : DifferentiableAt ℝ (lift a) ((g • z : ℍ) : ℂ)) :
    dX (fun w => a (g • w)) z = fderiv ℝ (lift a) ((g • z : ℍ) : ℂ) (mobD g z) := by
  unfold dX
  rw [(hasFDerivAt_lift_comp_smul g ha.hasFDerivAt).fderiv]
  simp

theorem dY_comp_smul (g : SL(2, ℤ)) {a : ℍ → ℂ} {z : ℍ}
    (ha : DifferentiableAt ℝ (lift a) ((g • z : ℍ) : ℂ)) :
    dY (fun w => a (g • w)) z = fderiv ℝ (lift a) ((g • z : ℍ) : ℂ) (mobD g z * Complex.I) := by
  unfold dY
  rw [(hasFDerivAt_lift_comp_smul g ha.hasFDerivAt).fderiv]
  simp

theorem im_smul_sq (g : SL(2, ℤ)) (z : ℍ) :
    (g • z).im ^ 2 = z.im ^ 2 * ((mobD g z).re ^ 2 + (mobD g z).im ^ 2) := by
  have hd := mobC_den_ne g (coe_mem_upper z)
  have hn : Complex.normSq (((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ)) ≠ 0 :=
    (Complex.normSq_pos.mpr hd).ne'
  have e1 : (mobD g z).re ^ 2 + (mobD g z).im ^ 2 = Complex.normSq (mobD g z) := by
    rw [Complex.normSq_apply]; ring
  rw [e1, ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, mobD, map_div₀, map_one,
    map_pow]
  field_simp

theorem gradPair_comp_smul (g : SL(2, ℤ)) {a b : ℍ → ℂ} {z : ℍ}
    (ha : DifferentiableAt ℝ (lift a) ((g • z : ℍ) : ℂ))
    (hb : DifferentiableAt ℝ (lift b) ((g • z : ℍ) : ℂ)) :
    gradPair (fun w => a (g • w)) (fun w => b (g • w)) z = gradPair a b (g • z) := by
  unfold gradPair
  rw [dX_comp_smul g ha, dY_comp_smul g ha, dX_comp_smul g hb, dY_comp_smul g hb,
    clm_apply_mul_I (fderiv ℝ (lift a) ((g • z : ℍ) : ℂ)),
    clm_apply_mul_I (fderiv ℝ (lift b) ((g • z : ℍ) : ℂ)),
    clm_apply_eq (fderiv ℝ (lift a) ((g • z : ℍ) : ℂ)) (mobD g z),
    clm_apply_eq (fderiv ℝ (lift b) ((g • z : ℍ) : ℂ)) (mobD g z)]
  have hk : (((g • z).im : ℝ) : ℂ) ^ 2 =
      ((z.im : ℝ) : ℂ) ^ 2 * (((mobD g z).re : ℂ) ^ 2 + ((mobD g z).im : ℂ) ^ 2) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) (im_smul_sq g z)
    push_cast at this
    exact this
  rw [hk]
  simp only [map_add, map_sub, map_mul, conj_ofReal]
  unfold dX dY
  ring

theorem normSq_sum_eq_gradPair (b : ℍ → ℂ) (z : ℍ) :
    (((‖(z.im : ℂ) * dX b z‖ ^ 2 + ‖(z.im : ℂ) * dY b z‖ ^ 2 : ℝ)) : ℂ) = gradPair b b z := by
  simp only [Complex.sq_norm]
  rw [ofReal_add, ← mul_conj, ← mul_conj]
  unfold gradPair
  simp only [map_mul, conj_ofReal]
  ring

theorem wgrad_comp_smul (g : SL(2, ℤ)) {a : ℍ → ℂ} {z : ℍ}
    (ha : DifferentiableAt ℝ (lift a) ((g • z : ℍ) : ℂ)) :
    ‖(z.im : ℂ) * dX (fun w => a (g • w)) z‖ ^ 2 + ‖(z.im : ℂ) * dY (fun w => a (g • w)) z‖ ^ 2
      = ‖((g • z).im : ℂ) * dX a (g • z)‖ ^ 2 + ‖((g • z).im : ℂ) * dY a (g • z)‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [normSq_sum_eq_gradPair, normSq_sum_eq_gradPair]
  exact gradPair_comp_smul g ha ha

/-- with an invariant second argument -/
theorem gradPair_comp_smul_inv (g : SL(2, ℤ)) {a v : ℍ → ℂ} (hv : IsModInv v) {z : ℍ}
    (ha : DifferentiableAt ℝ (lift a) ((g • z : ℍ) : ℂ))
    (hvd : DifferentiableAt ℝ (lift v) ((g • z : ℍ) : ℂ)) :
    gradPair (fun w => a (g • w)) v z = gradPair a v (g • z) := by
  have e : v = fun w => v (g • w) := funext fun w => (hv g w).symm
  have := gradPair_comp_smul g ha hvd
  rw [← e] at this
  exact this

end DISoft.SR
