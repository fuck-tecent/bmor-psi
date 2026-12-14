import Conjectures.Tfc.Remark11ExplicitOptimizer.RadialComparison
import Conjectures.Tfc.Remark11ExplicitOptimizer.SphericalTests

/-!
# Stereographic transfer of the Riesz interaction

Disintegrate the explicit square-mass law as (1+t) times normalized
spherical area. The chordal distance formula transports the Riesz kernel
with the same normalization for the profile and its coordinate multiples.
-/

noncomputable section
open MeasureTheory Filter TfcRemark11SphereAux
open TfcTf000.SphericalTests

namespace TfcTf000.PotentialComparison

variable {N : ℕ} {b a : ℝ}
def stereo (b : ℝ) (x : Space N) : Sphere N :=
  ⟨omegaFun N (b • x),omegaFun_mem_sphere _⟩

def height (y : Sphere N) := 1+coord N (Fin.last N) y

theorem height_stereo (b : ℝ) (x : Space N) :
    height (stereo b x) = OmegaFun N (b • x) := by
  change 1 + omegaFun N (b • x) (Fin.last N) = _
  rw [omegaFun_last]
  ring

theorem pole_stereo (hb : 0 < b) (x : Space N) :
    coord N (Fin.last N) (stereo b x) = pole N b x := by
  change omegaFun N (b • x) (Fin.last N) = _
  rw [omegaFun_last,OmegaFun,pole,norm_smul,Real.norm_eq_abs,abs_of_pos hb]

theorem height_meas (N : ℕ) : Measurable (height (N := N)) :=
  measurable_const.add (coord N (Fin.last N)).continuous.measurable

private theorem stereo_area (hN : 0 < N) (hb : 0 < b)
    (F : Sphere N → ℝ) (hF : Measurable F) :
    (∫ x : Space N, (OmegaFun N (b • x))^N * F (stereo b x)) =
      b^(-(N:ℝ)) * (∫ y, F y ∂(volume : Measure (Euc (N+1))).toSphere) := by
  let j : Space N → Sphere N := fun x => ⟨omegaFun N x,omegaFun_mem_sphere _⟩
  have hj : Measurable j := (continuous_omegaFun.subtype_mk _).measurable
  let W := fun x => ENNReal.ofReal ((OmegaFun N x)^N)
  have hm : Measurable W := by unfold W OmegaFun; fun_prop
  have he := integral_map (μ := volume.withDensity W) hj.aemeasurable hF.aestronglyMeasurable
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  have hmap : Measure.map j (volume.withDensity W) = (volume : Measure (Euc (N+1))).toSphere :=
    map_omegaFun_withDensity_eq_toSphere hN omegaFun_mem_sphere
  rw [hmap] at he
  have h (x : Space N) : (W x).toReal = (OmegaFun N x)^N :=
    ENNReal.toReal_ofReal (pow_nonneg (OmegaFun_pos _).le _)
  simp_rw [h,smul_eq_mul] at he
  rw [he]
  exact integral_dilate (fun x => (OmegaFun N x)^N * F (j x)) hb

theorem height_one (hN : 0 < N) : (∫ y, height y ∂prob N) = 1 := by
  let := probability N
  have hi := (coord N (Fin.last N)).continuous.integrable_of_hasCompactSupport
    (μ := prob N) (HasCompactSupport.of_compactSpace _)
  unfold height
  rw [integral_add (integrable_const _) hi,coord_mean hN,integral_const,probReal_univ,one_smul,add_zero]

theorem square_image (hN : 0 < N) (hb : 0 < b) {v : Profile N}
    (hv : ∀ x, |v x|^2 = a*(OmegaFun N (b • x))^N*height (stereo b x))
    (F : Sphere N → ℝ) (hF : Measurable F) :
    (∫ x, |v x|^2*F (stereo b x)) = massL2 v * ∫ y, height y*F y ∂prob N := by
  let σ := (volume : Measure (Euc (N+1))).toSphere
  have h (G : Sphere N → ℝ) (hG : Measurable G) :
      (∫ x, |v x|^2*G (stereo b x)) =
        (a*b^(-(N:ℝ))*(σ Set.univ).toReal) * (∫ y, height y*G y ∂prob N) := by
    have hn : σ Set.univ ≠ 0 := by
      unfold σ
      rw [Measure.toSphere_apply_univ,finrank_euclideanSpace_fin]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
        (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    have ht := ENNReal.toReal_pos hn (measure_lt_top σ Set.univ).ne
    have hh := stereo_area hN hb (fun y => height y*G y) ((height_meas _).mul hG)
    simp_rw [hv, mul_assoc]
    rw [integral_const_mul]
    rw [hh]
    dsimp only [prob]
    rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
    unfold σ at ht ⊢
    field_simp
  have h₁ := h (fun _ => 1) measurable_const
  simp only [mul_one,height_one hN] at h₁
  rw [h F hF,show massL2 v = _ from h₁]

variable {P : Parameters} {v f : Profile P.N}

private theorem chord_identity {α : ℝ} (hb : 0 < b) {x y : Space N} (h : x ≠ y) :
    chord α (stereo b x) (stereo b y) =
      (OmegaFun N (b • x))^((α-N)/2) * (OmegaFun N (b • y))^((α-N)/2) *
        (b^(α-N)*‖x-y‖^(α-N)) := by
  have hx := OmegaFun_pos (b • x)
  have hy := OmegaFun_pos (b • y)
  have hs : stereo b x ≠ stereo b y := by
    intro he
    have h₁ := omegaFun_injective (show omegaFun N (b • x) = omegaFun N (b • y) from
      congrArg Subtype.val he)
    exact h (smul_right_injective _ hb.ne' h₁)
  have hsq (z : ℝ) (hz : 0 ≤ z) : (z^2)^((α-N)/2) = z^(α-N) := by
    rw [← Real.rpow_two,← Real.rpow_mul hz,show (2:ℝ)*((α-N)/2) = α-N by ring]
  rw [chord,ite_eq_right hs,neg_sub,← hsq _ (norm_nonneg _)]
  change (‖omegaFun N (b • x) - omegaFun N (b • y)‖^2)^_ = _
  rw [dist_sq_omegaFun,Real.mul_rpow (mul_pos hx hy).le (sq_nonneg _),Real.mul_rpow hx.le hy.le,
    hsq _ (norm_nonneg _),← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hb,
    Real.mul_rpow hb.le (norm_nonneg _)]

private theorem kernel_identity (hP : P.IsAdmissible) (hb : 0 < b) {c : ℝ}
    (hp : ∀ x, |v x|^P.p = c * (OmegaFun P.N (b • x))^((P.alpha-P.N)/2) * |v x|^2)
    (x y : Space P.N) :
    let R := rieszConstant P.N P.alpha * c^2 * row P.N P.alpha / b^(P.alpha-P.N)
    |v x|^P.p * (rieszKernel P.N P.alpha (x-y) * |v y|^P.p) =
      R*|v x|^2*(|v y|^2 * normalized P.alpha (stereo b x) (stereo b y)) := by
  have hn := (spherical_eigen hP.1 hP.alpha_pos hP.alpha_lt_N).1
  have hd := Real.rpow_pos_of_pos hb (P.alpha-P.N)
  by_cases h : x = y
  · subst y
    simp [normalized,chord]
  rw [rieszKernel,rieszKernelWithOrigin,ite_eq_right (sub_ne_zero.mpr h),normalized,
    chord_identity hb h,hp x,hp y]
  dsimp only
  field_simp

theorem transfer_action (hP : P.IsAdmissible) (hb : 0 < b) {a c : ℝ}
    (hv : ∀ x, |v x|^2 = a*(OmegaFun P.N (b • x))^P.N*height (stereo b x))
    (hp : ∀ x, |v x|^P.p = c * (OmegaFun P.N (b • x))^((P.alpha-P.N)/2) * |v x|^2)
    {F : Sphere P.N → ℝ} (hm : Measurable F)
    (he : ∀ᵐ x ∂volume, f x = F (stereo b x)) (x : Space P.N) :
    let R := rieszConstant P.N P.alpha * c^2 * row P.N P.alpha / b^(P.alpha-P.N)
    |v x|^P.p * (∫ y, rieszKernel P.N P.alpha (x-y)*(|v y|^P.p*f y)) =
      R*massL2 v*|v x|^2 * act (prob P.N) (normalized P.alpha)
        (fun y => height y*F y) (stereo b x) := by
  intro R
  let G := fun y => normalized P.alpha (stereo b x) y*F y
  have hG : Measurable G := ((chord_meas P.N P.alpha).comp
    (measurable_const.prodMk measurable_id)).mul hm
  have hh := square_image hP.1 hb hv G hG
  calc
    _ = R*|v x|^2*(∫ y, |v y|^2*G (stereo b y)) := by
      rw [← integral_const_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [he] with y hy
      rw [hy,← mul_assoc (rieszKernel _ _ _),← mul_assoc (|v x|^P.p),
        kernel_identity hP hb hp]
      unfold G R
      ring
    _ = _ := by
      have h' (y) : height y*G y =
          normalized P.alpha (stereo b x) y*(height y*F y) := by unfold G; ring
      rw [hh,act]
      simp_rw [h']
      ring

/-! ### Measurable radial representatives and profile powers -/

def radius (b t : ℝ) := Real.sqrt (2/(1+t)-1) / b

theorem radius_eq (hb : 0 < b) (x : Space N) :
    radius b (coord N (Fin.last N) (stereo b x)) = ‖x‖ := by
  rw [pole_stereo hb,radius,pole,show 1+(2/(1+(b*‖x‖)^2)-1) = 2/(1+(b*‖x‖)^2) by ring,
    div_div_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0),show 1+(b*‖x‖)^2-1 = (b*‖x‖)^2 by ring,
    Real.sqrt_sq (by positivity),mul_div_cancel_left₀ _ hb.ne']

theorem radial_meas {w : Profile N} {g : ℝ → ℝ} (hn : 0 < N)
    (hg : AntitoneOn g (Set.Ioi 0)) (he : ∀ᵐ x ∂volume, w x = g ‖x‖) :
    ∃ j : ℝ → ℝ, Measurable j ∧ ∀ᵐ x ∂volume, w x = j ‖x‖ := by
  let t := fun r : ℝ => if 0 < r then r else 1
  have ht (r) : t r ∈ Set.Ioi (0:ℝ) := by
    change 0 < t r
    unfold t
    split <;> first | assumption | norm_num
  have hm : Measurable t := Measurable.ite measurableSet_Ioi measurable_id measurable_const
  have h : Antitone (fun r : Set.Ioi (0:ℝ) => g r.val) :=
    fun r s hrs => hg r.property s.property hrs
  refine ⟨fun r => g (t r),h.measurable.comp (hm.subtype_mk (h := ht)),?_⟩
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  filter_upwards [he,(volume : Measure (Space N)).ae_ne 0] with x hx hx'
  rw [hx,show t ‖x‖ = ‖x‖ from ite_eq_left (norm_pos_iff.mpr hx')]

theorem image_powers (hp : P.p = ((P.N:ℝ)+P.alpha+2)/((P.N:ℝ)+1))
    (hb : 0 < b) {A : ℝ} (ha : 0 < A)
    (he : ∀ x, |v x|^2 = A * radialPower P.N b ((P.N:ℝ)+1) x) :
    ∃ a c : ℝ, (∀ x, |v x|^2 = a*(OmegaFun P.N (b • x))^P.N*height (stereo b x)) ∧
      ∀ x, |v x|^P.p = c * (OmegaFun P.N (b • x))^((P.alpha-P.N)/2) * |v x|^2 := by
  let a := A / (2:ℝ)^((P.N:ℝ)+1)
  have ha' : 0 < a := by unfold a; positivity
  have h (x : Space P.N) :
      |v x|^2 = a*(OmegaFun P.N (b • x))^((P.N:ℝ)+1) := by
    rw [he,OmegaFun,norm_smul,Real.norm_eq_abs,abs_of_pos hb,radialPower,Real.rpow_neg
      (by positivity),Real.div_rpow two_pos.le (by positivity)]
    unfold a
    field_simp
  refine ⟨a,a^(P.p/2-1),?_,?_⟩
  · intro x
    rw [h,height_stereo,Real.rpow_add_one (OmegaFun_pos _).ne',Real.rpow_natCast,mul_assoc]
  · intro x
    have hz := OmegaFun_pos (b • x)
    have h₀ : |v x|^P.p = (|v x|^2)^(P.p/2) := by
      rw [← Real.rpow_two,← Real.rpow_mul (abs_nonneg _),show (2:ℝ)*(P.p/2) = P.p by ring]
    have h₁ : ((P.N:ℝ)+1)*(P.p/2) = (P.alpha-P.N)/2+((P.N:ℝ)+1) := by
      rw [hp]; field_simp; ring
    rw [h₀,h,Real.mul_rpow ha'.le (Real.rpow_nonneg hz.le _),← Real.rpow_mul hz.le,h₁,
      Real.rpow_add hz,Real.rpow_sub ha' _ 1,Real.rpow_one]
    field_simp

end TfcTf000.PotentialComparison
