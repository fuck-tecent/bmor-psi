import Conjectures.Tfc.Tf032.Minimizer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Comparing stationary profiles at their original scale

Symmetry cancels the mixed Riesz terms. The remaining mass difference is
a signed sum of two pointwise remainders. Both remainders are cubic in
the difference of the corresponding half-powers near equality.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace TfcTf000.StationaryGap

section Scalar

open Real

private theorem rise {f : ℝ → ℝ} (h₀ : f 0 = 0)
    (hd : ∀ x : ℝ, 0 ≤ x → ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt f d x)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have ha (x : ℝ) (hx : x ∈ Ici (0:ℝ)) : DifferentiableAt ℝ f x := by
    obtain ⟨_,_,h⟩ := hd x hx
    exact h.differentiableAt
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (ha x hx).continuousAt.continuousWithinAt)
      (fun x hx => (ha x (interior_subset hx)).differentiableWithinAt) ?_
    intro x hx
    obtain ⟨_,hn,h⟩ := hd x (interior_subset hx)
    rwa [h.deriv]
  exact h₀.symm.trans_le (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)

private theorem sinh_scale {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 ≤ t) :
    sinh (a*t) ≤ a*sinh t := by
  apply sub_nonneg.mp
  refine rise (f := fun x => a*sinh x - sinh (a*x)) (by simp) ?_ ht
  intro x hx
  refine ⟨_,?_,((hasDerivAt_sinh x).const_mul a).sub
    (((hasDerivAt_id' x).const_mul a).sinh)⟩
  have h : cosh (a*x) ≤ cosh x :=
    cosh_strictMonoOn.monotoneOn (mul_nonneg ha hx) hx (mul_le_of_le_one_left hx ha')
  linarith only [mul_le_mul_of_nonneg_left h ha]

private theorem sinh_cubic {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 ≤ t) :
    sinh (a*t) - a*t ≤ a^3 * (sinh t - t) := by
  apply sub_nonneg.mp
  refine rise (f := fun x => a^3*(sinh x-x) - (sinh (a*x)-a*x)) (by simp) ?_ ht
  intro x hx
  have h := (hasDerivAt_id' x).const_mul a
  refine ⟨_,?_,(((hasDerivAt_sinh x).sub (hasDerivAt_id' x)).const_mul (a^3)).sub
    (h.sinh.sub h)⟩
  have he (z : ℝ) : cosh z - 1 = 2 * sinh (z/2)^2 := by
    have h' := cosh_two_mul (z/2)
    rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at h'
    linarith [cosh_sq_sub_sinh_sq (z/2)]
  have hs := sinh_scale ha ha' (by positivity : 0 ≤ x/2)
  have hh := pow_le_pow_left₀ (sinh_nonneg_iff.mpr (mul_nonneg ha (by positivity))) hs 2
  rw [← mul_div_assoc] at hh
  have hc : cosh (a*x) - 1 ≤ a^2 * (cosh x - 1) := by
    rw [he,he]
    linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_left hc ha]

private def halfSlope (t : ℝ) := sinh t / (cosh t + 1)

private theorem halfSlope_deriv (x : ℝ) :
    HasDerivAt halfSlope (1 / (cosh x + 1)) x := by
  have h := cosh_pos x
  have he : (cosh x * (cosh x + 1) - sinh x * sinh x) / (cosh x + 1)^2 =
      1 / (cosh x + 1) := by
    field_simp
    linarith [cosh_sq_sub_sinh_sq x]
  rw [← he]
  exact (hasDerivAt_sinh x).div ((hasDerivAt_cosh x).add_const 1)
    (by dsimp; positivity)

private theorem log_bracket {t : ℝ} (ht : 0 ≤ t) :
    2 * halfSlope t ≤ t ∧ 3*t ≤ sinh t + 4 * halfSlope t := by
  constructor
  · apply sub_nonneg.mp
    refine rise (f := fun x => x - 2 * halfSlope x) (by simp [halfSlope]) ?_ ht
    intro x _
    refine ⟨_,?_,(hasDerivAt_id' x).sub ((halfSlope_deriv x).const_mul 2)⟩
    have h := cosh_pos x
    field_simp
    linarith [one_le_cosh x]
  · apply sub_nonneg.mp
    refine rise (f := fun x => sinh x + 4 * halfSlope x - 3*x) (by simp [halfSlope]) ?_ ht
    intro x _
    refine ⟨_,?_,((hasDerivAt_sinh x).add ((halfSlope_deriv x).const_mul 4)).sub
      ((hasDerivAt_id' x).const_mul 3)⟩
    have h := cosh_pos x
    field_simp
    nlinarith [sq_nonneg (cosh x - 1)]

/-- Relative coefficient in the lower cubic estimate. -/
def strength (a : ℝ) := 2/3 * (1-a^2)

private theorem hyperbolic_bounds {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 ≤ t) :
    strength a * a * (sinh t - 2*halfSlope t) ≤ a * sinh t - sinh (a*t) ∧
    a * sinh t - sinh (a*t) ≤ a * (sinh t - 2*halfSlope t) := by
  obtain ⟨h₁,h₂⟩ := log_bracket ht
  constructor
  · have h : 0 ≤ a * (1-a^2) := mul_nonneg ha (by nlinarith)
    unfold strength
    linarith only [sinh_cubic ha ha' ht,mul_le_mul_of_nonneg_left h₂ h]
  · linarith only [self_le_sinh_iff.mpr (mul_nonneg ha ht),mul_le_mul_of_nonneg_left h₁ ha]

/-- Positive directional cubic difference, with the same homogeneity as a square. -/
def cube (x y : ℝ) := (max (y-x) 0)^3 / (x+y)

private theorem exp_log_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    exp (log y - log x) = y / x := by rw [exp_sub,exp_log hx,exp_log hy]

private theorem cube_formula {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y) :
    2*x*y*(sinh (log y - log x) - 2*halfSlope (log y - log x)) = cube x y := by
  unfold cube halfSlope
  rw [max_eq_left (sub_nonneg.mpr h),sinh_eq,cosh_eq,exp_neg,
    exp_log_diff hx hy,inv_div]
  field_simp
  ring

/-- Coefficient (2p-r)/r in the two mixed-power identities. -/
def coeff (p r : ℝ) := (2*p-r)/r

def remainder (p r x y : ℝ) :=
  coeff p r * (y^r-x^r) - (y^p*x^(r-p) - x^p*y^(r-p))

private theorem half_sq {x : ℝ} (hx : 0 < x) (r : ℝ) : (x^(r/2))^2 = x^r := by
  rw [← rpow_two,← rpow_mul hx.le,div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]

private theorem exp_weight {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (p : ℝ) :
    x^(r/2)*y^(r/2)*exp (coeff p r * (log (y^(r/2))-log (x^(r/2)))) =
      y^p*x^(r-p) := by
  rw [log_rpow hy,log_rpow hx]
  have h : coeff p r * (r/2*log y - r/2*log x) =
      log y * (p-r/2) + log x * (r/2-p) := by unfold coeff; field_simp; ring
  rw [h,Real.exp_add,← rpow_def_of_pos hy,← rpow_def_of_pos hx]
  calc
    _ = y^(r/2)*y^(p-r/2)*(x^(r/2)*x^(r/2-p)) := by ring
    _ = _ := by rw [← rpow_add hy,← rpow_add hx]; ring_nf

private theorem remainder_formula {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (p : ℝ) :
    let t := log (y^(r/2)) - log (x^(r/2))
    2*x^(r/2)*y^(r/2) * (coeff p r * sinh t - sinh (coeff p r * t)) =
      remainder p r x y := by
  intro t
  have h₁ : 2*x^(r/2)*y^(r/2)*sinh t = y^r-x^r := by
    have hX := rpow_pos_of_pos hx (r/2)
    have hY := rpow_pos_of_pos hy (r/2)
    unfold t
    rw [sinh_eq,exp_neg,exp_log_diff hX hY,inv_div,← half_sq hx r,← half_sq hy r]
    field_simp
  have h₂ : 2*x^(r/2)*y^(r/2)*sinh (coeff p r * t) = y^p*x^(r-p) - x^p*y^(r-p) := by
    unfold t
    rw [sinh_eq,← mul_neg,neg_sub]
    linarith only [exp_weight hx hy hr p, exp_weight hy hx hr p]
  unfold remainder
  linarith only [congrArg (coeff p r * ·) h₁,h₂]

private theorem remainder_ordered {p r x y : ℝ}
    (hr : 0 < r) (hp : p ≤ r) (hp' : r ≤ 2*p)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    let a := coeff p r
    let C := cube (x^(r/2)) (y^(r/2))
    strength a * a * C ≤ remainder p r x y ∧ remainder p r x y ≤ a * C := by
  have hX := rpow_pos_of_pos hx (r/2)
  have hY := rpow_pos_of_pos hy (r/2)
  have h := rpow_le_rpow hx.le hxy (by positivity : 0 ≤ r/2)
  have ha : 0 ≤ coeff p r := div_nonneg (by linarith) hr.le
  have ha' : coeff p r ≤ 1 := (div_le_one hr).mpr (by linarith)
  have ht := sub_nonneg.mpr (log_le_log hX h)
  obtain ⟨hl,hu⟩ := hyperbolic_bounds ha ha' ht
  have H : 0 ≤ 2*x^(r/2)*y^(r/2) := by positivity
  dsimp only
  rw [← remainder_formula hx hy hr, ← cube_formula hX hY h]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl H]
  · linarith only [mul_le_mul_of_nonneg_left hu H]

private theorem cube_vanish {x y : ℝ} (h : x ≤ y) : cube y x = 0 := by
  simp [cube,max_eq_right (sub_nonpos.mpr h)]

/-- Cubic upper and lower controls with both directions retained. -/
theorem remainder_bounds {p r x y : ℝ}
    (hr : 0 < r) (hp : p ≤ r) (hp' : r ≤ 2*p) (hx : 0 < x) (hy : 0 < y) :
    let a := coeff p r
    let C := cube (x^(r/2)) (y^(r/2))
    let D := cube (y^(r/2)) (x^(r/2))
    strength a * a * C - a * D ≤ remainder p r x y ∧
      remainder p r x y ≤ a * C - strength a * a * D := by
  dsimp only
  rcases le_total x y with h|h
  · rw [cube_vanish (rpow_le_rpow hx.le h (by positivity : 0 ≤ r/2)),mul_zero,
      mul_zero,sub_zero,sub_zero]
    exact remainder_ordered hr hp hp' hx hy h
  · have he : remainder p r x y = -remainder p r y x := by unfold remainder; ring
    have hd := remainder_ordered hr hp hp' hy hx h
    rw [he,cube_vanish (rpow_le_rpow hy.le h (by positivity : 0 ≤ r/2)),mul_zero,mul_zero]
    constructor <;> linarith only [hd.1,hd.2]

end Scalar

private theorem cross_finite {P : Parameters} {u v : Profile P.N}
    (h : Integrable (coulombPairIntegrand P (absPow P.p u)
      (absPow P.p v)) ((lebesgue P.N).prod (lebesgue P.N))) :
    Integrable (fun x => potential P v x * absPow P.p u x)
      (lebesgue P.N) := by
  let : SFinite (lebesgue P.N) := by unfold lebesgue; infer_instance
  apply h.integral_prod_left.congr
  filter_upwards with x
  simp only [coulombPairIntegrand, integral_const_mul, potential, mul_comm]

/-- Mixed Riesz symmetry without any order assumption on the two profiles. -/
theorem cross_identity {P : Parameters} (hP : P.IsAdmissible)
    {u v : Profile P.N} (hu : AdmissibleFunction P u)
    (hv : AdmissibleFunction P v) :
    let F := fun x => potential P v x * absPow P.p u x
    let G := fun x => potential P u x * absPow P.p v x
    let μ := lebesgue P.N
    Integrable F μ ∧ Integrable G μ ∧ (∫ x, F x ∂μ) = ∫ x, G x ∂μ := by
  have hmeas (w : Profile P.N) (hw : AdmissibleFunction P w) :
      AEStronglyMeasurable (absPow P.p w) (lebesgue P.N) := by
    unfold absPow
    simpa only [Real.norm_eq_abs] using
      (hw.1.aestronglyMeasurable.norm.aemeasurable.pow_const P.p).aestronglyMeasurable
  let w := fun x => |u x| + |v x|
  have hw : AdmissibleFunction P w := by
    refine ⟨?_,?_⟩
    · simpa only [Pi.add_def,Real.norm_eq_abs,w] using! hu.1.norm.add hv.1.norm
    · simpa only [Pi.add_def,Real.norm_eq_abs,w] using! hu.2.norm.add hv.2.norm
  have hu' (x : Space P.N) : |u x| ≤ |w x| :=
    (le_add_of_nonneg_right (abs_nonneg (v x))).trans (le_abs_self _)
  have hv' (x : Space P.N) : |v x| ≤ |w x| :=
    (le_add_of_nonneg_left (abs_nonneg (u x))).trans (le_abs_self _)
  have hI : Integrable (coulombPairIntegrand P (absPow P.p u)
      (absPow P.p v)) ((lebesgue P.N).prod (lebesgue P.N)) := by
    apply OuterShell.coulombPair_integrable_of_nonneg_le hP (H := absPow P.p w)
      (hw.coulomb_integrable hP) (hmeas u hu) (hmeas v hv)
    · exact Eventually.of_forall fun x => ⟨Real.rpow_nonneg (abs_nonneg _) _,
        Real.rpow_le_rpow (abs_nonneg _) (hu' x) hP.p_pos.le⟩
    · exact Eventually.of_forall fun x => ⟨Real.rpow_nonneg (abs_nonneg _) _,
        Real.rpow_le_rpow (abs_nonneg _) (hv' x) hP.p_pos.le⟩
  have hJ := coulombPair_integrable_swap hI
  refine ⟨cross_finite hI,cross_finite hJ,?_⟩
  exact (coulombPair_density_eq_potential v _ hI).symm.trans
    ((coulombPair_symm _ _ _).trans
      (coulombPair_density_eq_potential u _ hJ))

/-! ### The signed integral identity -/

variable {P : Parameters} {u v : Profile P.N}

/-- Both profiles solve the equation with the same fixed coefficients. -/
def Solves (P : Parameters) (u : Profile P.N) : Prop :=
  ∀ᵐ x ∂lebesgue P.N, 0 < u x ∧
    potential P u x = u x ^ (2 - P.p) + u x ^ (P.q - P.p)

def momentSum (P : Parameters) (u : Profile P.N) : ℝ :=
  coeff P.p 2 * massL2 u + coeff P.p P.q * localLq P.q u

def momentDensity (P : Parameters) (w : Profile P.N) (x : Space P.N) :=
  coeff P.p 2 * |w x|^2 + coeff P.p P.q * absPow P.q w x

theorem density_integral (hP : P.IsAdmissible) (hu : AdmissibleFunction P u) :
    Integrable (momentDensity P u) (lebesgue P.N) ∧
    (∫ x, momentDensity P u x ∂lebesgue P.N) = momentSum P u := by
  have h2 := hu.massL2_integrable.const_mul (coeff P.p 2)
  have hq := (hu.localLq_integrable hP.q_pos).const_mul (coeff P.p P.q)
  refine ⟨h2.add hq,?_⟩
  unfold momentDensity
  rw [integral_add h2 hq,integral_const_mul,integral_const_mul]
  rfl

def difference (P : Parameters) (u v : Profile P.N) : Profile P.N :=
  fun x => remainder P.p 2 |u x| |v x| + remainder P.p P.q |u x| |v x|

/-- Mixed potential terms disappear on integration even for unordered profiles. -/
theorem integral_difference (hP : P.IsAdmissible)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) :
    Integrable (difference P u v) (lebesgue P.N) ∧
    (∫ x, difference P u v x ∂lebesgue P.N) = momentSum P v - momentSum P u := by
  obtain ⟨hF,hG,hI⟩ := cross_identity hP hu hv
  obtain ⟨hi,h₁⟩ := density_integral hP hv
  obtain ⟨hj,h₂⟩ := density_integral hP hu
  have he : difference P u v =ᵐ[lebesgue P.N] (momentDensity P v - momentDensity P u) +
      ((fun x => potential P v x * absPow P.p u x) -
        (fun x => potential P u x * absPow P.p v x)) := by
    filter_upwards [hs,ht] with x hx hy
    simp only [difference,remainder,momentDensity,Pi.add_apply,Pi.sub_apply,hx.2,hy.2,absPow,
      abs_of_pos hx.1,abs_of_pos hy.1,Real.rpow_two]
    ring
  refine ⟨((hi.sub hj).add (hF.sub hG)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add' (hi.sub hj) (hF.sub hG),
    integral_sub' hi hj,integral_sub' hF hG,hI,sub_self,add_zero,h₁,h₂]

private theorem cube_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ cube x y ∧ cube x y ≤ y^2 := by
  have h : max (y-x) 0 ≤ y := max_le (sub_le_self _ hx.le) hy.le
  unfold cube
  refine ⟨by positivity,(div_le_iff₀ (by positivity : 0 < x+y)).mpr ?_⟩
  exact (pow_le_pow_left₀ (le_max_right _ _) h 3).trans
    (by nlinarith [mul_nonneg (sq_nonneg y) hx.le])

def part {n : ℕ} (r : ℝ) (u v : Profile n) : Profile n :=
  fun x => cube (|u x|^(r/2)) (|v x|^(r/2))

/-- T_r(u,v) records only the region |u| < |v|, vanishing cubically at contact. -/
def cubic {n : ℕ} (r : ℝ) (u v : Profile n) : ℝ :=
  ∫ x, part r u v x ∂lebesgue n

private theorem part_integrable (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) {r : ℝ}
    (hi : Integrable (absPow r v) (lebesgue P.N)) :
    Integrable (part r u v) (lebesgue P.N) := by
  have hm (w : Profile P.N) (hw : AdmissibleFunction P w) :=
    hw.1.aestronglyMeasurable.aemeasurable.abs.pow_const (r/2)
  have h := hm u hu
  have k := hm v hv
  have hp : AEStronglyMeasurable (part r u v) (lebesgue P.N) :=
    ((((k.sub h).max aemeasurable_const).pow_const (3:ℕ)).div (h.add k)).aestronglyMeasurable
  apply hi.mono' hp
  filter_upwards [hs,ht] with x hx hy
  have h' := abs_pos.mpr hx.1.ne'
  have k' := abs_pos.mpr hy.1.ne'
  have hc := cube_le (Real.rpow_pos_of_pos h' (r/2)) (Real.rpow_pos_of_pos k' (r/2))
  unfold part
  rw [Real.norm_of_nonneg hc.1]
  rw [← Real.rpow_two,← Real.rpow_mul k'.le,div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at hc
  exact hc.2

private def sideDensity (P : Parameters) (b : ℝ → ℝ) (u v : Profile P.N) : Profile P.N :=
  fun x => b (coeff P.p 2) * coeff P.p 2 * part 2 u v x +
    b (coeff P.p P.q) * coeff P.p P.q * part P.q u v x

def side (P : Parameters) (b : ℝ → ℝ) (u v : Profile P.N) : ℝ :=
  b (coeff P.p 2) * coeff P.p 2 * cubic 2 u v +
  b (coeff P.p P.q) * coeff P.p P.q * cubic P.q u v

private theorem side_integral (hP : P.IsAdmissible) (hu : AdmissibleFunction P u)
    (hv : AdmissibleFunction P v) (hs : Solves P u) (ht : Solves P v) (b : ℝ → ℝ) :
    Integrable (sideDensity P b u v) (lebesgue P.N) ∧
    (∫ x, sideDensity P b u v x ∂lebesgue P.N) = side P b u v := by
  have h2 : Integrable (absPow 2 v) (lebesgue P.N) := by
    unfold absPow
    simpa only [Real.rpow_two] using hv.massL2_integrable
  have hi := (part_integrable hu hv hs ht h2).const_mul (b (coeff P.p 2)*coeff P.p 2)
  have hj := (part_integrable hu hv hs ht (hv.localLq_integrable hP.q_pos)).const_mul
    (b (coeff P.p P.q)*coeff P.p P.q)
  refine ⟨hi.add hj,?_⟩
  unfold sideDensity
  rw [integral_add hi hj,integral_const_mul,integral_const_mul]
  rfl

/-- Only the portion where v exceeds u can increase the signed gap.
The opposite portion gives a strict saving if it has positive measure. -/
theorem cubic_bound (hP : P.IsAdmissible) (hp : P.p ≤ 2) (hq : P.q ≤ 2*P.p)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) :
    momentSum P v - momentSum P u ≤ side P (fun _ => 1) u v - side P strength v u := by
  obtain ⟨hd,he⟩ := integral_difference hP hu hv hs ht
  obtain ⟨hi,hi'⟩ := side_integral hP hu hv hs ht (fun _ => 1)
  obtain ⟨hj,hj'⟩ := side_integral hP hv hu ht hs strength
  rw [← he,← hi',← hj',← integral_sub' hi hj]
  refine integral_mono_ae hd (hi.sub hj) ?_
  filter_upwards [hs,ht] with x hx hy
  have hx' := abs_pos.mpr hx.1.ne'
  have hy' := abs_pos.mpr hy.1.ne'
  have h2 := (remainder_bounds two_pos hp (by linarith [hP.p_gt_one]) hx' hy').2
  have hq' := (remainder_bounds hP.q_pos (hp.trans hP.q_gt_two.le) hq hx' hy').2
  simp only [difference,Pi.sub_apply,sideDensity,part,one_mul]
  linarith only [h2,hq']

/-! ### Localizing a strict loss on a measurable set -/

/-- The relative loss allowed when the ratio of half-powers is at least t. -/
def loss (t : ℝ) := (1-t)^3 / (1+t)

private theorem cube_ratio {x y t : ℝ} (hy : 0 < y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (h : t*y ≤ x) : cube x y ≤ loss t * y^2 := by
  have hm : max (y-x) 0 ≤ (1-t)*y :=
    max_le (by linarith) (mul_nonneg (sub_nonneg.mpr ht') hy.le)
  calc
    _ ≤ ((1-t)*y)^3 / ((1+t)*y) := by
      unfold cube
      exact div_le_div₀ (pow_nonneg (mul_nonneg (sub_nonneg.mpr ht') hy.le) _)
        (pow_le_pow_left₀ (le_max_right _ _) hm 3) (by positivity)
        (by linarith)
    _ = _ := by unfold loss; field_simp

private theorem move_power {x y t e : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ≤ 1) (he : 1 ≤ e) (h : t*y^e ≤ x^e) : t*y ≤ x := by
  rcases le_total y x with h'|h'
  · exact (mul_le_of_le_one_left hy.le ht).trans h'
  have h₁ := (le_div_iff₀ (Real.rpow_pos_of_pos hy e)).mpr h
  rw [← Real.div_rpow hx.le hy.le] at h₁
  refine (le_div_iff₀ hy).mp (h₁.trans ?_)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
    (div_pos hx hy) ((div_le_one hy).mpr h') he

theorem loss_lt {t : ℝ} (ht : 0 < t) (ht' : t < 1) : loss t < 1-t := by
  unfold loss
  rw [div_lt_iff₀ (by positivity : 0 < 1+t)]
  have h : (1-t)^2 < 1+t := by nlinarith
  linarith only [mul_lt_mul_of_pos_left h (sub_pos.mpr ht')]

private theorem coefficients (hP : P.IsAdmissible) (hp : P.p ≤ 2) (hq : P.q ≤ 2*P.p) :
    0 ≤ coeff P.p 2 ∧ coeff P.p 2 ≤ 1 ∧ 0 ≤ coeff P.p P.q ∧ coeff P.p P.q ≤ 1 := by
  unfold coeff
  have h := hP.p_gt_one
  exact ⟨div_nonneg (by linarith) two_pos.le,(div_le_one two_pos).mpr (by linarith),
    div_nonneg (by linarith) hP.q_pos.le,(div_le_one hP.q_pos).mpr (by linarith [hP.q_gt_two])⟩

private theorem side_nonneg (hP : P.IsAdmissible) (hp : P.p ≤ 2) (hq : P.q ≤ 2*P.p)
    (u v : Profile P.N) : 0 ≤ side P strength u v := by
  obtain ⟨ha,ha',hb,hb'⟩ := coefficients hP hp hq
  have h {a : ℝ} (h₁ : 0 ≤ a) (h₂ : a ≤ 1) : 0 ≤ strength a := by
    unfold strength
    nlinarith
  have hC (r : ℝ) : 0 ≤ cubic r u v := by
    apply integral_nonneg
    intro x
    unfold part cube
    positivity
  exact add_nonneg (mul_nonneg (mul_nonneg (h ha ha') ha) (hC _))
    (mul_nonneg (mul_nonneg (h hb hb') hb) (hC _))

private theorem density_bound (hP : P.IsAdmissible) (hp : P.p ≤ 2) (hq : P.q ≤ 2*P.p)
    {x : Space P.N} (hx : 0 < |u x|) (hy : 0 < |v x|)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (h : t*|v x|^(P.q/2) ≤ |u x|^(P.q/2)) :
    sideDensity P (fun _ => 1) u v x ≤ loss t * momentDensity P v x := by
  obtain ⟨ha,_,hb,_⟩ := coefficients hP hp hq
  have hl := cube_ratio hy ht ht' (move_power hx hy ht' (by linarith [hP.q_gt_two]) h)
  have hq' := cube_ratio (Real.rpow_pos_of_pos hy _) ht ht' h
  rw [← Real.rpow_two,← Real.rpow_mul hy.le,div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at hq'
  simp only [sideDensity,part,momentDensity,absPow,one_mul,div_self (two_ne_zero : (2:ℝ) ≠ 0),
    Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_left hl ha,mul_le_mul_of_nonneg_left hq' hb]

/-- Mass bound on any null-measurable region where the ratio of q/2-powers
is bounded below. No radiality or ordering outside the set is needed. -/
theorem local_mass_lower (hP : P.IsAdmissible) (hp : P.p ≤ 2) (hq : P.q ≤ 2*P.p)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    {E : Set (Space P.N)} (hE : NullMeasurableSet E (lebesgue P.N))
    (hl : ∀ᵐ x ∂lebesgue P.N, x ∈ E → t*|v x|^(P.q/2) ≤ |u x|^(P.q/2)) :
    (1 - loss t) * (∫ x in E, momentDensity P v x ∂lebesgue P.N) +
      side P strength v u ≤ momentSum P u := by
  obtain ⟨hi,hi'⟩ := side_integral hP hu hv hs ht (fun _ => 1)
  obtain ⟨hj,hj'⟩ := density_integral hP hv
  have hh := (hj.indicator₀ hE).const_mul (1-loss t)
  have hm := integral_mono_ae (hi.add hh) hj (by
    filter_upwards [hs,ht,hl] with x hx hy hl'
    have hx' := abs_pos.mpr hx.1.ne'
    have hy' := abs_pos.mpr hy.1.ne'
    simp only [Pi.add_apply]
    by_cases he : x ∈ E
    · rw [indicator_of_mem he]
      linarith only [density_bound (u := u) (v := v) hP hp hq hx' hy' ht₀ ht₁ (hl' he)]
    · have hh' := density_bound (u := u) (v := v) hP hp hq hx' hy'
        (t := 0) le_rfl zero_le_one (by simp [Real.rpow_nonneg (abs_nonneg _)])
      simpa [loss,he] using hh')
  rw [integral_add' hi hh,hi',integral_const_mul,integral_indicator₀ hE,hj'] at hm
  linarith only [hm,cubic_bound hP hp hq hu hv hs ht]

theorem mass_lower (hP : P.IsAdmissible) (hp : P.p ≤ 2) (hq : P.q ≤ 2*P.p)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hl : ∀ᵐ x ∂lebesgue P.N, t*|v x|^(P.q/2) ≤ |u x|^(P.q/2)) :
    (1-loss t) * momentSum P v ≤ momentSum P u := by
  have h := local_mass_lower hP hp hq hu hv hs ht ht₀ ht₁ MeasurableSet.univ.nullMeasurableSet
    (hl.mono fun _ hx _ => hx)
  rw [setIntegral_univ,(density_integral hP hv).2] at h
  exact (le_add_of_nonneg_right (side_nonneg hP hp hq v u)).trans h

def below (P : Parameters) (u v : Profile P.N) (t : ℝ) : Set (Space P.N) :=
  {x | |u x|^(P.q/2) < t * |v x|^(P.q/2)}

/-- A quantitative lower bound on the weighted size of the strict sublevel set.
The weight is the explicit profile's moment density when v is the bubble. -/
theorem below_bound (hP : P.IsAdmissible) (hp : P.p ≤ 2) (hq : P.q ≤ 2*P.p)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1-loss t)*momentSum P v - momentSum P u ≤
      (1-loss t) * ∫ x in below P u v t, momentDensity P v x ∂lebesgue P.N := by
  have he : NullMeasurableSet (below P u v t) (lebesgue P.N) :=
    nullMeasurableSet_lt (hu.1.aestronglyMeasurable.aemeasurable.abs.pow_const (P.q/2))
      (aemeasurable_const.mul (hv.1.aestronglyMeasurable.aemeasurable.abs.pow_const (P.q/2)))
  have hl := local_mass_lower hP hp hq hu hv hs ht ht₀ ht₁ he.compl
    (Eventually.of_forall fun x hx => le_of_not_gt hx)
  obtain ⟨hi,hj⟩ := density_integral hP hv
  rw [← hj,← integral_add_compl₀ he hi]
  linarith only [hl,side_nonneg hP hp hq v u]

private theorem potential_ratio {p q x y t : ℝ}
    (hp : p < 2) (hq : 2 < q) (hx : 0 < x) (hy : 0 < y) (ht : t ≤ 1)
    (h : x^(q/2) < t*y^(q/2)) :
    x^(2-p) + x^(q-p) < t^((2-p)/(q/2)) * (y^(2-p) + y^(q-p)) := by
  have hq' : 0 < q/2 := by linarith
  have hy' := Real.rpow_pos_of_pos hy (q/2)
  have hxy : x < y := by
    by_contra! hie
    exact h.not_ge ((mul_le_of_le_one_left hy'.le ht).trans (Real.rpow_le_rpow hy.le hie hq'.le))
  have hl := (div_lt_iff₀ hy').mpr h
  rw [← Real.div_rpow hx.le hy.le] at hl
  have hl' := Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg hx.le hy.le) (q/2))
    hl (div_pos (sub_pos.mpr hp) hq')
  rw [← Real.rpow_mul (div_nonneg hx.le hy.le),mul_div_cancel₀ _ hq'.ne',
    Real.div_rpow hx.le hy.le] at hl'
  have hr := (div_lt_iff₀ (Real.rpow_pos_of_pos hy (2-p))).mp hl'
  have hi : x^(q-2) ≤ y^(q-2) := Real.rpow_le_rpow hx.le hxy.le (sub_nonneg.mpr hq.le)
  have hs := mul_le_mul hr.le hi (Real.rpow_nonneg hx.le _) ((Real.rpow_pos_of_pos hx _).le.trans hr.le)
  rw [mul_assoc (t^((2-p)/(q/2))) _ _,← Real.rpow_add hx,← Real.rpow_add hy,show 2-p+(q-2) = q-p by ring] at hs
  rw [mul_add]
  exact add_lt_add_of_lt_of_le hr hs

theorem potential_below (hP : P.IsAdmissible) (hp : P.p < 2)
    (hs : Solves P u) (ht : Solves P v) {t : ℝ} (ht₁ : t ≤ 1) :
    below P u v t ≤ᵐ[lebesgue P.N]
      {x | potential P u x < t^((2-P.p)/(P.q/2)) * potential P v x} := by
  filter_upwards [hs,ht] with x hx hy
  intro h
  change |u x|^(P.q/2) < t*|v x|^(P.q/2) at h
  rw [abs_of_pos hx.1,abs_of_pos hy.1] at h
  rw [hx.2,hy.2]
  exact potential_ratio hp hP.q_gt_two hx.1 hy.1 ht₁ h

/-- Threshold arising from a relative mass deficit of 1-m. -/
def cutoff (m : ℝ) := 1 - (1-m)^((1:ℝ)/3)

theorem cutoff_bounds {m : ℝ} (h₀ : 0 < m) (h₁ : m < 1) :
    0 < cutoff m ∧ cutoff m < 1 ∧ loss (cutoff m) < 1-m := by
  have hd := sub_pos.mpr h₁
  have h := Real.rpow_pos_of_pos hd ((1:ℝ)/3)
  have hlt := Real.rpow_lt_one hd.le (by linarith : 1-m < 1) (by norm_num : (0:ℝ) < 1/3)
  have hp : 0 < cutoff m := sub_pos.mpr hlt
  refine ⟨hp,sub_lt_self _ h,?_⟩
  have he : (1-cutoff m)^3 = 1-m := by
    rw [cutoff,sub_sub_cancel,← Real.rpow_natCast,← Real.rpow_mul hd.le]
    norm_num
  unfold loss
  rw [he]
  exact div_lt_self hd (by linarith)

private theorem cutoff_algebra {m U V L : ℝ} (h₀ : 0 < m) (h₁ : m < 1)
    (hv : 0 < V) (hm : U = m*V)
    (h : (1-loss (cutoff m))*V - U ≤ (1-loss (cutoff m))*L) :
    (V-U)/4 < L := by
  let t := cutoff m
  have ht : 0 < t := (cutoff_bounds h₀ h₁).1
  have ht' : t < 1 := (cutoff_bounds h₀ h₁).2.1
  have he : (1-t)^3 = 1-m := by
    rw [show t = 1-(1-m)^((1:ℝ)/3) by rfl,sub_sub_cancel,← Real.rpow_natCast,
      ← Real.rpow_mul (sub_pos.mpr h₁).le]
    norm_num
  have hp : 0 < 1-loss t := by
    have hl : loss t < 1-m := (cutoff_bounds h₀ h₁).2.2
    linarith
  apply lt_of_mul_lt_mul_left _ hp.le
  refine lt_of_lt_of_le ?_ h
  change (1-loss t) * ((V-U)/4) < (1-loss t)*V-U
  have hs : 0 < (1-t)^3 * t^2 * (3-t) :=
    mul_pos (mul_pos (pow_pos (sub_pos.mpr ht') _) (by positivity)) (by linarith)
  rw [hm,show m = 1-(1-t)^3 by linarith]
  unfold loss
  field_simp
  linarith only [hs]

/-- At least a quarter of the moment deficit must be visible in the squared
mass of v on the set where both the profile and the potential undershoot. -/
theorem cutoff_mass (hP : P.IsAdmissible) (hp : P.p < 2) (hq : P.q ≤ 2*P.p)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v)
    {m : ℝ} (h₀ : 0 < m) (h₁ : m < 1) (hv' : 0 < momentSum P v)
    (he : momentSum P u = m * momentSum P v)
    (hcap : ∀ x, coeff P.p 2 + coeff P.p P.q * |v x|^(P.q-2) ≤ 1) :
    (momentSum P v - momentSum P u)/4 <
      ∫ x in {x | |u x|^(P.q/2) < cutoff m * |v x|^(P.q/2) ∧
        potential P u x < (cutoff m)^((2-P.p)/(P.q/2)) * potential P v x},
        |v x|^2 ∂lebesgue P.N := by
  obtain ⟨ha,hb,_⟩ := cutoff_bounds h₀ h₁
  have hl := cutoff_algebra h₀ h₁ hv' he (below_bound hP hp.le hq hu hv hs ht ha.le hb.le)
  have hi : ∀ᵐ x ∂lebesgue P.N, momentDensity P v x ≤ |v x|^2 := by
    filter_upwards [ht] with x hx
    have hk : |v x|^(P.q-2) * |v x|^2 = |v x|^P.q := by
      rw [← Real.rpow_two,← Real.rpow_add (abs_pos.mpr hx.1.ne'),sub_add_cancel]
    unfold momentDensity absPow
    rw [← hk]
    linarith only [mul_le_mul_of_nonneg_right (hcap x) (sq_nonneg |v x|)]
  have hd := integral_mono_ae (μ := (lebesgue P.N).restrict (below P u v (cutoff m)))
    (density_integral hP hv).1.integrableOn hv.massL2_integrable.integrableOn
    (ae_restrict_of_ae hi)
  refine (hl.trans_le hd).trans_le (setIntegral_mono_set hv.massL2_integrable.integrableOn
    (Eventually.of_forall fun x => sq_nonneg _) ?_)
  filter_upwards [potential_below hP hp hs ht hb.le] with x hx
  exact fun h => ⟨h,hx h⟩

end TfcTf000.StationaryGap
