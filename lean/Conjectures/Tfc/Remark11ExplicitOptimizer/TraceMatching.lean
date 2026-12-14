import Conjectures.Tfc.Remark11ExplicitOptimizer.TraceVariation

/-!
# Matching the square mass and its axial moment

The reference scale is chosen by the axial moment. The amplitude is
then fixed by total mass. Two supporting lines control the local q-th
moment and the low spherical moments of bounded source truncations.
-/

noncomputable section
open MeasureTheory Filter TfcRemark11SphereAux
open TfcTf000.SphericalTests TfcTf000.PotentialComparison
open scoped Topology ENNReal

namespace TfcOptimizer
variable {N : ℕ} {α a b : ℝ} {u v : Profile N}

private theorem pole_int (hu : admissible u) (b : ℝ) :
    Integrable (fun x => |u x|^2 * pole N b x) volume := by
  refine (mass_integrable hu).mul_bdd (c := 1) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold pole
    fun_prop
  · exact ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (pole_bound b x)

private theorem plus_int (hu : admissible u) (b : ℝ) :
    let W := fun x => |u x|^2 * (1+pole N b x)
    Integrable W volume ∧ (∫ x, W x) = mass u + axialMoment b u := by
  dsimp only
  simp_rw [mul_add,mul_one]
  exact ⟨(mass_integrable hu).add (pole_int hu b),
    integral_add (mass_integrable hu) (pole_int hu b)⟩

private theorem minus_int (hu : admissible u) (b : ℝ) :
    let W := fun x => |u x|^2 * (1-pole N b x)
    Integrable W volume ∧ (∫ x, W x) = mass u - axialMoment b u := by
  dsimp only
  simp_rw [mul_sub,mul_one]
  exact ⟨(mass_integrable hu).sub (pole_int hu b),
    integral_sub (mass_integrable hu) (pole_int hu b)⟩

private theorem local_line {x y r : ℝ} (hr : 2 < r) (hx : 0 ≤ x) (hy : 0 < y) :
    r/2*(x^2*y^(r-2)) ≤ x^r + (r/2-1)*y^r := by
  have hs := one_add_mul_self_le_rpow_one_add
    (by linarith [show (0:ℝ) ≤ x^2/y^2 by positivity] : -1 ≤ x^2/y^2 - 1)
    (by linarith : 1 ≤ r/2)
  have hp (z : ℝ) (hz : 0 ≤ z) : (z^2) ^ (r/2) = z^r := by
    rw [← Real.rpow_two,← Real.rpow_mul hz,show (2:ℝ)*(r/2) = r by ring]
  rw [show 1 + (x^2/y^2-1) = x^2/y^2 by ring,Real.div_rpow (by positivity) (by positivity),
    hp x hx,hp y hy.le] at hs
  rw [Real.rpow_sub hy r 2,Real.rpow_two]
  have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hy r)).mp hs
  field_simp at hh ⊢
  linarith only [hh]

private theorem local_compare (hu : admissible u) (ha : 0 < a) (hb : 0 < b)
    (hv : admissible (rescale a b (bubble N)))
    (hm : mass u = mass (rescale a b (bubble N)))
    (hz : axialMoment b u = axialMoment b (rescale a b (bubble N))) :
    localTerm (rescale a b (bubble N)) ≤ localTerm u := by
  let v := rescale a b (bubble N)
  let A := a^(q N-2)/2
  have hh (x : X N) : |v x|^(q N-2) = A*(1+pole N b x) := by
    unfold v A
    rw [bubble_height ha hb,pole,add_sub_cancel]
    ring
  have hp (x : X N) : 0 < |v x| := abs_pos.mpr (show 0 < v x by unfold v rescale bubble; positivity).ne'
  obtain ⟨h₁,r₁⟩ := plus_int hu b
  obtain ⟨h₂,r₂⟩ := plus_int hv b
  have hi := integral_mono ((h₁.const_mul A).const_mul (q N/2))
    ((moment_integrable hu).add ((moment_integrable hv).const_mul (q N/2-1))) (by
      intro x
      have h := local_line (q_gt_two N) (abs_nonneg (u x)) (hp x)
      rw [hh] at h
      change q N/2 * (A * (|u x|^2*(1+pole N b x))) ≤ |u x|^q N + (q N/2-1)*|v x|^q N
      linarith only [h])
  have he : A*(mass v + axialMoment b v) = localTerm v := by
    rw [← show (∫ x, |v x|^2*(1+pole N b x)) = _ from r₂,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [mul_left_comm,← hh,Real.rpow_sub (hp _) _ 2,Real.rpow_two]
    have := hp x
    field_simp
  rw [integral_const_mul,integral_const_mul,r₁,hm,hz,he,integral_add'
    (moment_integrable hu) ((moment_integrable hv).const_mul _),integral_const_mul] at hi
  change q N/2*localTerm v ≤ localTerm u+(q N/2-1)*localTerm v at hi
  linarith only [hi]

theorem match_axis (hN : 0 < N) (hu : admissible u) (hv : admissible (bubble N)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      let v := rescale a b (bubble N)
      admissible v ∧ mass u = mass v ∧ localTerm v ≤ localTerm u ∧
      axialMoment b u = meanPole N * mass u ∧ axialMoment b u = axialMoment b v := by
  obtain ⟨b,hb,hz⟩ := balance_axis hN hu
  let L := b ^ (-(N:ℝ))*mass (bubble N)
  have hM := (positive_moments hu).1
  have hL : 0 < L := mul_pos (Real.rpow_pos_of_pos hb _) (positive_moments hv).1
  let a := Real.sqrt (mass u/L)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hM hL)
  let v := rescale a b (bubble N)
  have h : mass u = mass v := by
    have hh : mass v = a^2*b^(-(N:ℝ))*mass (bubble N) := by
      simpa only [Real.rpow_two,mass] using moment_rescale (bubble N) 2 ha hb
    rw [hh,mul_assoc,show a^2 = mass u/L from Real.sq_sqrt (by positivity)]
    exact (div_mul_cancel₀ _ hL.ne').symm
  have hw : admissible v := by
    refine ⟨memLp_rescale hv.1 a hb,memLp_rescale hv.2.1 a hb,?_⟩
    intro he
    apply hM.ne'
    rw [h,mass]
    apply integral_eq_zero_of_ae
    filter_upwards [he] with x hx
    change v x = 0 at hx
    simp [hx]
  have hp : axialMoment b v = meanPole N * mass v :=
    (pole_moments (sq_pos_of_pos ha) (mass_integrable hw) (scaled_sq hb)).1
  have ht : axialMoment b u = axialMoment b v := by rw [hp,hz,h]
  exact ⟨a,b,ha,hb,hw,h,local_compare hu ha hb hw h ht,hz,ht⟩

private theorem source_line {p x y : ℝ} (hp : 0 < p) (hp' : p < 2)
    (hx : 0 ≤ x) (hy : 0 < y) :
    y^2*(x^p/y^p) ≤ (1-p/2)*y^2+p/2*x^2 := by
  have h := one_add_mul_self_le_rpow_one_add
    (by linarith [show 0 ≤ x^p/y^p by positivity] : -1 ≤ x^p/y^p-1)
    ((one_le_div hp).mpr hp'.le)
  rw [show 1+(x^p/y^p-1)=x^p/y^p by ring,
    Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hx,
    ← Real.rpow_mul hy.le,mul_div_cancel₀ _ hp.ne',Real.rpow_two,Real.rpow_two] at h
  field_simp at h ⊢
  linarith only [h]

private theorem cap_weight {p : ℝ} (hp : 0 < p) (hp' : p < 2)
    (hv : ∀ x, 0 < |v x|) {G W : Profile N}
    (hi : Integrable (fun x => |u x|^2*W x) volume)
    (hj : Integrable (fun x => |v x|^2*W x) volume)
    (he : (∫ x, |u x|^2*W x) = ∫ x, |v x|^2*W x)
    (hw : ∀ x, 0 ≤ W x) (hn : ∀ x, 0 ≤ G x)
    (hg : ∀ᵐ x ∂volume, G x ≤ |u x|^p/|v x|^p) :
    (∫ x, |v x|^2*(W x*G x)) ≤ ∫ x, |v x|^2*W x := by
  have h := integral_mono_of_nonneg
    (ae_of_all volume (fun x => mul_nonneg (sq_nonneg (|v x|)) (mul_nonneg (hw x) (hn x))))
    ((hj.const_mul (1-p/2)).add (hi.const_mul (p/2))) (by
      filter_upwards [hg] with x hx
      have ht := (mul_le_mul_of_nonneg_left hx (sq_nonneg (|v x|))).trans
        (source_line hp hp' (abs_nonneg (u x)) (hv x))
      simp only [Pi.add_apply]
      linarith only [mul_le_mul_of_nonneg_right ht (hw x)])
  rw [integral_add' (hj.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,he] at h
  linarith only [h]

theorem cap_bounds {p : ℝ} (hN : 0 < N) (hp : 0 < p) (hp' : p < 2)
    (hb : 0 < b) (hu : admissible u) (hv : admissible v)
    (hv' : ∀ x, 0 < |v x|) {A : ℝ}
    (h₂ : ∀ x, |v x|^2 = A*(OmegaFun N (b • x))^N*height (stereo b x))
    (hm : mass u = mass v)
    (he : axialMoment b u = meanPole N * mass u)
    (hz : axialMoment b u = axialMoment b v)
    {F : Sphere N → ℝ} (hf : Measurable F) (hn : ∀ y, 0 ≤ F y)
    (hg : ∀ᵐ x ∂volume, F (stereo b x) ≤ |u x|^p/|v x|^p) :
    (∫ y, height y * F y ∂prob N) ≤ 1 ∧
    (∫ y, (1-coord N (Fin.last N) y)*(height y*F y) ∂prob N) ≤ 1-1/((N:ℝ)+1) := by
  have hM := (positive_moments hv).1
  let G := fun x => F (stereo b x)
  have hG (x) : 0 ≤ G x := hn _
  constructor
  · have h := cap_weight (W := fun _ => 1) hp hp' hv'
      (by simpa only [mul_one] using mass_integrable hu)
      (by simpa only [mul_one] using mass_integrable hv)
      (by simpa only [mul_one,mass] using hm) (fun _ => zero_le_one) hG hg
    simp only [one_mul,mul_one,G] at h
    apply le_of_mul_le_mul_left _ hM
    rw [mul_one,show mass v * (∫ y, height y * F y ∂prob N) = _ from
      (square_image hN hb h₂ F hf).symm]
    exact h
  obtain ⟨h₁,r₁⟩ := minus_int hu b
  obtain ⟨h₃,r₃⟩ := minus_int hv b
  have h := cap_weight hp hp' hv' h₁ h₃ (by rw [r₁,r₃,hm,hz])
    (fun x => sub_nonneg.mpr (le_trans (le_abs_self _) (pole_bound b x))) hG hg
  let J := fun y => (1-coord N (Fin.last N) y)*F y
  have hJ : Measurable J :=
    (measurable_const.sub (coord N (Fin.last N)).continuous.measurable).mul hf
  have h₄ : (∫ y, (1-coord N (Fin.last N) y)*(height y*F y) ∂prob N) =
      ∫ y, height y*J y ∂prob N := by
    apply integral_congr_ae
    filter_upwards with y
    unfold J
    ring
  rw [h₄]
  apply le_of_mul_le_mul_left _ hM
  have hid : mass v*(1-1/((N:ℝ)+1)) = mass v - axialMoment b v := by
    rw [← hz,he,hm,meanPole]
    ring
  rw [show mass v * (∫ y, height y * J y ∂prob N) = _ from
    (square_image hN hb h₂ J hJ).symm,hid,← r₃]
  simpa only [J,pole_stereo hb,G] using h

/-- Truncate the relative source before transporting either quadratic form.
The truncations are bounded even if the original ratio has no global bound. -/
theorem make_caps (hN : 0 < N) (hc : centered u) (hc' : centered v)
    (hb : 0 < b) (p : ℝ) :
    ∃ F : ℕ → Sphere N → ℝ, (∀ j, Measurable (F j)) ∧
      (∀ j y, 0 ≤ F j y ∧ F j y ≤ (j:ℝ)) ∧
      ∀ j, ∀ᵐ x ∂volume, F j (stereo b x) = min (|u x|^p/|v x|^p) (j:ℝ) := by
  obtain ⟨_,hg,_,hg'⟩ := hc
  obtain ⟨_,hj,_,hj'⟩ := hc'
  obtain ⟨g,mg,eg⟩ := radial_meas hN hg hg'
  obtain ⟨z,mz,ez⟩ := radial_meas hN hj hj'
  let r (y : Sphere N) := radius b (coord N (Fin.last N) y)
  have mr : Measurable r := by
    have mt := (coord N (Fin.last N)).continuous.measurable
    unfold r radius
    fun_prop
  let G := fun y => |g (r y)|^p / |z (r y)|^p
  have hm : Measurable G :=
    ((mg.comp mr).abs.pow_const p).div ((mz.comp mr).abs.pow_const p)
  refine ⟨fun j y => min (G y) (j:ℝ),fun _ => hm.min measurable_const,?_,?_⟩
  · intro j y
    exact ⟨le_min (by unfold G; positivity) (by positivity),min_le_right _ _⟩
  intro j
  filter_upwards [eg,ez] with x hx hy
  simp only [G,r,radius_eq hb,hx,hy]

end TfcOptimizer
