import Conjectures.Tfc.Remark11ExplicitOptimizer.PotentialComparison

/-!
# Radial tests at the explicit stationary profile

Compute the first two moments of the last stereographic coordinate under
the square-mass measure. These control the radial first harmonic of a test.
We keep the energy estimate on the higher harmonics as an explicit hypothesis.
-/

noncomputable section
open MeasureTheory Filter
namespace TfcTf000.PotentialComparison

variable {N : ℕ}
theorem integral_dilate (f : Profile N) {b : ℝ} (hb : 0 < b) :
    (∫ x, f (b • x)) = b ^ (-(N:ℝ)) * ∫ x, f x := by
  have h := Measure.integral_comp_smul_of_nonneg volume f b (hR := hb.le)
  rw [show Module.finrank ℝ (Space N) = N from finrank_euclideanSpace_fin, smul_eq_mul,
    ← Real.rpow_natCast b N, ← Real.rpow_neg hb.le] at h
  exact h

private theorem tilt_floor {x z m : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (hm : 1 ≤ m) :
    (1+x)^(-m) + m*(1-z)*((1+x)^(-m) - (1+x)^(-m-1)) ≤
      (1+z*x)^(-m) := by
  let t := (1+x)/(1+z*x)
  have ht : 0 < t := by unfold t; positivity
  have hs : (1-z)*x/(1+x) ≤ t-1 := by
    unfold t
    field_simp
    nlinarith [sq_nonneg (x-z*x)]
  have hb := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ t-1) hm
  rw [show 1+(t-1)=t by ring] at hb
  have he : (1+z*x)^(-m) = (1+x)^(-m) * t^m := by
    unfold t
    rw [Real.div_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity)]
    field_simp
  rw [he,Real.rpow_sub (by positivity : 0 < 1+x) (-m) 1,Real.rpow_one]
  calc
    _ = (1+x)^(-m)*(1+m*((1-z)*x/(1+x))) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by linarith))).trans hb) (by positivity)

def radialPower (N : ℕ) (b e : ℝ) : Profile N :=
  fun x => (1+(b*‖x‖)^2)^(-e)

theorem dilation_moment {b e : ℝ} (he : 1 ≤ e)
    (hi : Integrable (radialPower N b e)) :
    Integrable (radialPower N b (e+1)) ∧
    2*e*(∫ x, radialPower N b (e+1) x) = (2*e-(N:ℝ))*(∫ x, radialPower N b e x) := by
  have hj : Integrable (radialPower N b (e+1)) := by
    have hc : Continuous (radialPower N b (e+1)) := by
      unfold radialPower
      apply Continuous.rpow_const (by fun_prop)
      intro x
      left
      positivity
    refine hi.mono' hc.aestronglyMeasurable ?_
    filter_upwards with x
    unfold radialPower
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)
  let A := ∫ x, radialPower N b e x
  let B := ∫ x, radialPower N b (e+1) x
  let F := fun z : ℝ => z ^ (-(N:ℝ)) * A - (A + e*(1-z^2)*(A-B))
  have hmin : IsLocalMin F 1 := by
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ)<1)] with z hz
    let c := e*(1-z^2)
    have h := integral_mono (hi.add ((hi.sub hj).const_mul c)) (hi.comp_smul hz.ne') (by
      intro x
      simp only [Pi.add_apply,Pi.sub_apply,radialPower,norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      rw [show b*(z*‖x‖) = z*(b*‖x‖) by ring,mul_pow z,show -(e+1) = -e-1 by ring]
      exact tilt_floor (sq_nonneg (b*‖x‖)) (sq_pos_of_pos hz) he)
    rw [integral_add' hi ((hi.sub hj).const_mul c),integral_const_mul,integral_sub' hi hj,
      integral_dilate (radialPower N b e) hz] at h
    change A + c*(A-B) ≤ z^(-(N:ℝ))*A at h
    change F 1 ≤ F z
    simpa only [F,Real.one_rpow,one_mul,one_pow,sub_self,mul_zero,zero_mul,add_zero,
      sub_nonneg] using (sub_nonneg.mpr h)
  have hid := hasDerivAt_id' (1:ℝ)
  have hd := ((Real.hasDerivAt_rpow_const (x := 1) (p := -(N:ℝ))
    (Or.inl one_ne_zero)).mul_const A).sub
      ((((hid.pow 2).const_sub 1).const_mul e).mul_const (A-B) |>.const_add A)
  have h := hmin.hasDerivAt_eq_zero hd
  simp only [Real.one_rpow,one_pow,mul_one,Nat.cast_ofNat] at h
  refine ⟨hj,?_⟩
  change 2*e*B = (2*e-(N:ℝ))*A
  linarith

def pole (N : ℕ) (b : ℝ) : Profile N := fun x => 2/(1+(b*‖x‖)^2)-1

def meanPole (N : ℕ) : ℝ := 1/((N:ℝ)+1)

theorem pole_bound (b : ℝ) (x : Space N) : |pole N b x| ≤ 1 := by
  have hh : 1 ≤ 1+(b*‖x‖)^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hl := div_le_self two_pos.le hh
  have hn : 0 ≤ 2/(1+(b*‖x‖)^2) := by positivity
  unfold pole
  rw [abs_le]
  constructor <;> linarith

private theorem pole_scalar {A B C : ℝ}
    (h₁ : 2*((N:ℝ)+1)*B = (2*((N:ℝ)+1)-N)*A)
    (h₂ : 2*((N:ℝ)+1+1)*C = (2*((N:ℝ)+1+1)-N)*B) :
    2*B-A = meanPole N * A ∧ 4*C-4*B+A = meanPole N * A := by
  have h₃ : 4*C - 6*B + 2*A = 0 := by
    apply mul_left_cancel₀ (show (N:ℝ)+1+1 ≠ 0 by positivity)
    linarith only [h₁,h₂]
  have h₄ : 2*B-A = meanPole N*A := by
    unfold meanPole
    field_simp
    linarith only [h₁]
  exact ⟨h₄,by linarith only [h₃,h₄]⟩

/-- The first and second moments coincide for the square-mass law,
which has an extra factor 1+t compared with spherical area. -/
theorem pole_moments {v : Profile N} {b a : ℝ} (ha : 0 < a)
    (hv : Integrable (fun x => |v x|^2))
    (he : ∀ x, |v x|^2 = a * radialPower N b ((N:ℝ)+1) x) :
    (∫ x, |v x|^2 * pole N b x) = meanPole N * massL2 v ∧
    (∫ x, |v x|^2 * (pole N b x)^2) = meanPole N * massL2 v := by
  let n := (N:ℝ)+1
  let W := radialPower N b
  have h₀ : Integrable (W n) := by
    refine (hv.div_const a).congr (ae_of_all _ fun x => ?_)
    change |v x|^2/a = radialPower N b ((N:ℝ)+1) x
    rw [he,mul_div_cancel_left₀ _ ha.ne']
  obtain ⟨h₁,he₁⟩ := dilation_moment (show 1 ≤ n by unfold n; simp) h₀
  obtain ⟨h₂,he₂⟩ := dilation_moment (show 1 ≤ n+1 by unfold n; linarith [Nat.cast_nonneg (α := ℝ) N]) h₁
  obtain ⟨h₃,h₄⟩ := pole_scalar (N := N) he₁ he₂
  have h (x : Space N) (e : ℝ) : W (e+1) x = W e x/(1+(b*‖x‖)^2) := by
    unfold W radialPower
    rw [show -(e+1) = -e-1 by ring,Real.rpow_sub (by positivity),Real.rpow_one]
  have h₅ (x : Space N) : |v x|^2*pole N b x = a*(2*W (n+1) x-W n x) := by
    rw [he,pole,h x n]
    change a*W n x*_ = _
    ring
  have h₆ (x : Space N) : |v x|^2*(pole N b x)^2 =
      a*(4*W (n+1+1) x-4*W (n+1) x+W n x) := by
    rw [he,pole,h x (n+1),h x n]
    change a*W n x*_ = _
    ring
  unfold massL2 lebesgue
  simp_rw [h₅,h₆,he]
  unfold W at h₀ ⊢
  rw [integral_const_mul,integral_sub (h₁.const_mul _) h₀,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_add (f := fun x => 4*radialPower N b (n+1+1) x-4*radialPower N b (n+1) x)
      ((h₂.const_mul 4).sub (h₁.const_mul 4)) h₀,
    integral_sub (h₂.const_mul _) (h₁.const_mul _),integral_const_mul,integral_const_mul]
  rw [h₃,h₄]
  unfold n
  constructor <;> ring

variable {P : Parameters} {u v f : Profile P.N} {C S : ℝ}

private theorem bounded_weight {v g : Profile N}
    (hi : Integrable (fun x => |v x|^2)) (hg : AEMeasurable g volume)
    (hb : ∀ᵐ x ∂volume, |g x| ≤ 1) :
    Integrable (fun x => |v x|^2*g x) := by
  refine hi.mono' (hi.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) hx

private theorem gram_nonneg {v f t : Profile N} {m : ℝ}
    (hi : Integrable (fun x => |v x|^2))
    (hf : AEMeasurable f volume) (hf' : ∀ᵐ x ∂volume, |f x| ≤ 1)
    (ht : AEMeasurable t volume) (ht' : ∀ x, |t x| ≤ 1)
    (h₁ : (∫ x, |v x|^2*t x) = m*massL2 v)
    (h₂ : (∫ x, |v x|^2*(t x)^2) = m*massL2 v) (a b c : ℝ) :
    let M := massL2 v
    let W := ∫ x, |v x|^2*(f x)^2
    let F := ∫ x, |v x|^2*f x
    let U := ∫ x, |v x|^2*(t x*f x)
    0 ≤ a^2*W + b^2*M + c^2*(m*M) + (2*a*b)*F + (2*a*c)*U + (2*b*c)*(m*M) := by
  have hb {x : ℝ} (hx : |x| ≤ 1) : |x^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
  have hW := (bounded_weight hi (hf.pow_const (2:ℕ)) (hf'.mono fun _ hx => hb hx)).const_mul (a^2)
  have hM := hi.const_mul (b^2)
  have hT := (bounded_weight hi (ht.pow_const (2:ℕ))
    (ae_of_all _ fun x => hb (ht' x))).const_mul (c^2)
  have hF := (bounded_weight hi hf hf').const_mul (2*a*b)
  have hU := (bounded_weight (g := fun x => t x * f x) hi (ht.mul hf) (by
    filter_upwards [hf'] with x hx
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (ht' x))).const_mul (2*a*c)
  have hV := (bounded_weight hi ht (ae_of_all _ ht')).const_mul (2*b*c)
  have h := integral_nonneg (μ := volume) (f :=
    (fun x => a^2*(|v x|^2*(f x)^2)) + (fun x => b^2*|v x|^2) +
    (fun x => c^2*(|v x|^2*(t x)^2)) + (fun x => (2*a*b)*(|v x|^2*f x)) +
    (fun x => (2*a*c)*(|v x|^2*(t x*f x))) + (fun x => (2*b*c)*(|v x|^2*t x))) (by
      intro x
      simp only [Pi.add_apply,Pi.zero_apply]
      linarith only [mul_nonneg (sq_nonneg (|v x|)) (sq_nonneg (a*f x+b+c*t x))])
  rw [integral_add' ((((hW.add hM).add hT).add hF).add hU) hV,
    integral_add' (((hW.add hM).add hT).add hF) hU,integral_add' ((hW.add hM).add hT) hF,
    integral_add' (hW.add hM) hT,integral_add' hW hM] at h
  simp only [integral_const_mul,h₁,h₂] at h
  exact h

private theorem covariance {M W F U m : ℝ} (hM : 0 < M) (hm : 0 < m) (hm' : m < 1)
    (h : ∀ a b c : ℝ, 0 ≤ a^2*W + b^2*M + c^2*(m*M) + (2*a*b)*F + (2*a*c)*U +
        (2*b*c)*(m*M)) :
    (U-m*F)^2 ≤ m*(1-m)*(M*W-F^2) := by
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hm (sub_pos.mpr hm')) hM)
  linarith only [h (m*(1-m)*M) (m*(U-F)) (m*F-U)]

/-- The two low modes cannot exhaust the diagonal term for a radial test
with nonnegative residual. Here M is the reference mass, F and U are
the pairings of the test with 1 and t, E is the integral residual. -/
private theorem project {M W F U m a B E : ℝ} (hM : 0 < M) (hm : 0 < m)
    (ha : 0 < a) (hf : -M ≤ F) (he : 0 ≤ E) (ht : E = -F-a*U) (hb : B ≤ E)
    (hc : (U-m*F)^2 ≤ m*(1-m)*(M*W-F^2))
    (hp : a*m*M*W ≤ m*M*B + m*(1+a)*F^2 + a*U^2) :
    a*m*W ≤ 3*E := by
  have h₁ : a*m*M*W ≤ M*B - 2*F*E - F^2 := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hp,mul_le_mul_of_nonneg_left hc ha.le,congrArg (fun z => 2*m*F*z) ht]
  apply le_of_mul_le_mul_left _ hM
  linarith only [h₁,mul_le_mul_of_nonneg_left hb hM.le,mul_le_mul_of_nonneg_right hf he,
    sq_nonneg F]

def slope (P : Parameters) := (2-P.p)/P.p

private theorem trace_point {x : Space P.N} (hP : P.IsAdmissible) (hy : 0 < v x)
    (ht : potential P v x = v x^(2-P.p)+v x^(P.q-P.p)) {b D : ℝ}
    (hD : 0 < D) (he : (2*P.p-P.q)*|v x|^(P.q-2) = (2-P.p)*(1+pole P.N b x)) :
    let f := direction P u v D
    let w := clipped P u v D
    linearError P w v x +
      D*(|v x|^2*f x + slope P*(|v x|^2*(pole P.N b x*f x))) =
      potential P v x * |w x|^P.p - potential P w x * |v x|^P.p := by
  let w := clipped P u v D
  let f := direction P u v D
  have hz : |v x|^P.p * (D*f x) = |w x|^P.p - |v x|^P.p := by
    unfold f direction w
    rw [mul_div_cancel₀ _ hD.ne',Real.div_rpow (abs_nonneg _) (abs_nonneg _),mul_sub,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos (abs_pos.mpr hy.ne') _).ne',mul_one]
  have hr : potential P v x * |v x|^P.p = |v x|^2 + |v x|^P.q := by
    rw [ht,abs_of_pos hy,add_mul,← Real.rpow_add hy,← Real.rpow_add hy,
      sub_add_cancel,sub_add_cancel,Real.rpow_two]
  have hq : |v x|^(P.q-2)*|v x|^2 = |v x|^P.q := by
    rw [← Real.rpow_two,← Real.rpow_add (abs_pos.mpr hy.ne'),sub_add_cancel]
  have hc : (2-P.p)/P.p*|v x|^2 + (P.q-P.p)/P.p*|v x|^P.q + |v x|^2 +
      slope P*|v x|^2*pole P.N b x = potential P v x*|v x|^P.p := by
    rw [hr,slope]
    have hy' := hP.p_pos
    field_simp
    have hh := congrArg (fun z => z*|v x|^2) he
    rw [mul_assoc (2*P.p-P.q),hq] at hh
    linarith only [hh]
  have hf : (|w x|/|v x|)^P.p-1 = D*f x := (mul_div_cancel₀ _ hD.ne').symm
  change linearError P w v x + D*(|v x|^2*f x + slope P*(|v x|^2*(pole P.N b x*f x))) =
    potential P v x * |w x|^P.p - potential P w x * |v x|^P.p
  rw [linearError,hf]
  linarith only [congrArg (fun z => z*(D*f x)) hc,congrArg (fun z => potential P v x*z) hz]

private theorem pole_meas (N : ℕ) (b : ℝ) : AEMeasurable (pole N b) volume := by
  have hm : Continuous (fun x : Space N => 1+(b*‖x‖)^2) := by fun_prop
  exact (aemeasurable_const.div hm.aemeasurable).sub aemeasurable_const

/-- Symmetry of the kernel computes the first pairing of the linearized
operator exactly, with no spectral assumption. -/
theorem jacobi_trace (hP : P.IsAdmissible) (hu : AdmissibleFunction P u)
    (hv : AdmissibleFunction P v) (ht : StationaryGap.Solves P v)
    {b D : ℝ} (hD : 0 < D)
    (he : ∀ x, (2*P.p-P.q)*|v x|^(P.q-2) = (2-P.p)*(1+pole P.N b x))
    (h : BoundedMode P v (direction P u v D) C S) :
    let f := direction P u v D
    (∫ x, jacobi P v f x) = -(∫ x, |v x|^2*f x) -
      slope P*(∫ x, |v x|^2*(pole P.N b x*f x)) := by
  let f := direction P u v D
  let w := clipped P u v D
  have hw : AdmissibleFunction P w := (cap_admissible hu hv D).1
  obtain ⟨hF,hG,hFG⟩ := StationaryGap.cross_identity hP hw hv
  have hi : Integrable (fun x => |v x|^2) := hv.massL2_integrable
  have hf : AEMeasurable f volume := h.1.aemeasurable
  have hb : ∀ᵐ x ∂volume, |f x| ≤ 1 := h.2.1
  have h₁ := bounded_weight hi hf hb
  have h₂ := (bounded_weight (g := fun x => pole P.N b x*f x) hi
    ((pole_meas _ _).mul hf) (by
      filter_upwards [hb] with x hx
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (pole_bound b x))).const_mul (slope P)
  have hj : Integrable (jacobi P v f) := h.2.2.2.1
  have h₃ : jacobi P v f + ((fun x => |v x|^2*f x) +
      (fun x => slope P*(|v x|^2*(pole P.N b x*f x)))) =ᵐ[volume]
      fun x => (potential P v x * absPow P.p w x - potential P w x * absPow P.p v x)/D := by
    filter_upwards [ht,jacobi_direction hP hu hv ht D] with x hx hx'
    simp only [Pi.add_apply]
    rw [show jacobi P v f x = linearError P w v x / D from hx']
    have h₄ : linearError P w v x + D*(|v x|^2*f x + slope P*(|v x|^2*(pole P.N b x*f x))) =
        potential P v x * absPow P.p w x - potential P w x * absPow P.p v x :=
      trace_point (u := u) hP hx.1 hx.2 hD (he x)
    rw [← h₄,add_div,mul_div_cancel_left₀ _ hD.ne']
  unfold lebesgue at hF hG hFG
  have h₄ := integral_congr_ae h₃
  rw [integral_add' hj (h₁.add h₂),integral_add' h₁ h₂,integral_const_mul,integral_div,
    integral_sub hF hG,hFG,sub_self,zero_div] at h₄
  change (∫ x, jacobi P v f x) = -(∫ x, |v x|^2*f x) -
    slope P*(∫ x, |v x|^2*(pole P.N b x*f x))
  linarith only [h₄]

private theorem mode_size (hv : AdmissibleFunction P v)
    (hM : 0 < massL2 v) (h : BoundedMode P v f C S) :
    1 ≤ 4*C^2*massL2 v*(∫ x, |v x|^2*(f x)^2) := by
  let M := massL2 v
  have hi : Integrable (fun x => |v x|^2) := hv.massL2_integrable
  have hf : AEMeasurable f volume := h.1.aemeasurable
  have hb : ∀ᵐ x ∂volume, |f x| ≤ 1 := h.2.1
  have h₁ := (bounded_weight hi hf.abs (hb.mono fun x hx => (abs_abs _).le.trans hx)).const_mul (4*C*M)
  have h₂ := (bounded_weight hi (hf.pow_const (2:ℕ)) (by
    filter_upwards [hb] with x hx
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hx)).const_mul (4*C^2*M^2)
  have he := integral_mono h₁ (h₂.add hi) (by
    intro x
    simp only [Pi.add_apply]
    have h₃ := mul_nonneg (sq_nonneg (|v x|)) (sq_nonneg (2*C*M*|f x|-1))
    rw [sub_sq,mul_pow,sq_abs (f x)] at h₃
    linarith only [h₃])
  rw [integral_const_mul,integral_add' h₂ hi,integral_const_mul] at he
  have h₄ : 1 ≤ 2*C*(∫ x, |v x|^2*|f x|) := h.2.2.1
  have he' : (∫ x, |v x|^2) = M := rfl
  rw [he'] at he
  apply le_of_mul_le_mul_left _ hM
  change M*1 ≤ M*(4*C^2*M*(∫ x, |v x|^2*(f x)^2))
  linarith only [he,mul_le_mul_of_nonneg_left h₄ (show 0 ≤ M from hM.le)]

private theorem mode_pairing (hv : AdmissibleFunction P v) (h : BoundedMode P v f C S) :
    -(massL2 v) ≤ (∫ x, |v x|^2*f x) ∧
    (∫ x, f x*jacobi P v f x) ≤ ∫ x, jacobi P v f x := by
  have hi : Integrable (fun x => |v x|^2) := hv.massL2_integrable
  have hf : AEMeasurable f volume := h.1.aemeasurable
  have hb : ∀ᵐ x ∂volume, |f x| ≤ 1 := h.2.1
  have hj : Integrable (jacobi P v f) := h.2.2.2.1
  have hn : ∀ᵐ x ∂volume, 0 ≤ jacobi P v f x := h.2.2.2.2.1
  constructor
  · change -(∫ x, |v x|^2) ≤ _
    rw [← integral_neg]
    refine integral_mono_ae hi.neg (bounded_weight hi hf hb) ?_
    filter_upwards [hb] with x hx
    simpa using mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (sq_nonneg (|v x|))
  · have h₁ : Integrable (fun x => f x*jacobi P v f x) := by
      refine hj.mono' (hf.aestronglyMeasurable.mul hj.aestronglyMeasurable) ?_
      filter_upwards [hb,hn] with x hx hx'
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hx']
      exact mul_le_of_le_one_left hx' hx
    refine integral_mono_ae h₁ hj ?_
    filter_upwards [hb,hn] with x hx hx'
    exact mul_le_of_le_one_left hx' (abs_le.mp hx).2

/-- In the variables of the Jacobi operator, this is the energy estimate
retaining the constant and axial projections and applying the degree-two
bound to their orthogonal complement. Only the single displayed test is
needed. -/
def ProjectionBound (P : Parameters) (b : ℝ) (v f : Profile P.N) : Prop :=
  let a := slope P
  let m := meanPole P.N
  let M := massL2 v
  let W := ∫ x, |v x|^2*(f x)^2
  let F := ∫ x, |v x|^2*f x
  let U := ∫ x, |v x|^2*(pole P.N b x*f x)
  let B := ∫ x, f x*jacobi P v f x
  a*m*M*W ≤ m*M*B + m*(1+a)*F^2 + a*U^2

/-- Under the projected energy inequality small strict deviations are
excluded. The scale b and all constants are those of the reference profile. -/
theorem radial_separation (hP : P.IsAdmissible) (hp : P.p < 2)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v) (ht : StationaryGap.Solves P v)
    (hM : 0 < massL2 v) {A b D : ℝ} (ha : 0 < A)
    (he : ∀ x, |v x|^2 = A * radialPower P.N b ((P.N:ℝ)+1) x)
    (hy : ∀ x, (2*P.p-P.q)*|v x|^(P.q-2) = (2-P.p)*(1+pole P.N b x))
    (hD : 0 < D) (h : BoundedMode P v (direction P u v D) C S)
    (hproj : ProjectionBound P b v (direction P u v D)) :
    slope P * meanPole P.N ≤ 12*C^2*massL2 v*errorFactor P*S := by
  let f := direction P u v D
  have hm : 0 < meanPole P.N := by unfold meanPole; positivity
  have hn : 0 < (P.N:ℝ) := Nat.cast_pos.mpr hP.1
  have hm' : meanPole P.N < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h₀ : 0 < slope P := div_pos (sub_pos.mpr hp) hP.p_pos
  have hi : Integrable (fun x => |v x|^2) := hv.massL2_integrable
  obtain ⟨h₁,h₂⟩ := pole_moments ha hi he
  have hb : ∀ᵐ x ∂volume, |f x| ≤ 1 := h.2.1
  have hc := covariance hM hm hm'
    (gram_nonneg hi (show AEMeasurable f volume from h.1.aemeasurable)
      hb (pole_meas _ b) (pole_bound b) h₁ h₂)
  have ht' := jacobi_trace hP hu hv ht hD hy h
  obtain ⟨hF,hB⟩ := mode_pairing hv h
  have hj : 0 ≤ ∫ x, jacobi P v f x := integral_nonneg_of_ae h.2.2.2.2.1
  have h₃ := project hM hm h₀ hF hj ht' hB hc hproj
  have h₄ : (∫ x, jacobi P v f x) ≤ errorFactor P*S := h.2.2.2.2.2
  have h₅ : 0 ≤ C^2*massL2 v := mul_nonneg (sq_nonneg _) hM.le
  have h₆ := mode_size hv hM h
  unfold f at h₃ h₄
  linarith only [mul_le_mul_of_nonneg_left h₃ h₅,mul_le_mul_of_nonneg_left h₄ h₅,
    mul_le_mul_of_nonneg_left h₆ (mul_pos h₀ hm).le]

end TfcTf000.PotentialComparison
