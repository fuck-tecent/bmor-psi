import Conjectures.Tfc.Remark11ExplicitOptimizer.GroundVariation
import Conjectures.Tfc.Remark11ExplicitOptimizer.StationaryGap

/-!
# Propagation of a one-sided square-mass discrepancy

Normalize the kernels at two different orders by the same reference
profile. Their powers then involve a common distance variable. Splitting
that variable lets the less singular contribution be controlled by the
mass discrepancy, while the lower-order potential contracts the remaining
pointwise error. The constants are independent of the profile compared
to the reference solution. Keeping the signed remainder also bounds the
two squared distances. A second application of the kernel split controls
the residual when clipping the relative density to obtain a bounded test
for the Jacobi operator.
-/

noncomputable section
open MeasureTheory Filter
open TfcTf000.StationaryGap TfcTf000.GroundVariation
namespace TfcTf000.PotentialComparison

variable {N : ℕ}

/-- For a common choice of scale x and source amplitude y, only the exponent
of this normalized distance changes with the Riesz order. -/
private def base (N : ℕ) (x y r : ℝ) :=
  r⁻¹ * x^(-1/((N:ℝ)+1)) * y^(-1/((N:ℝ)+1))

private theorem normalized {x y r α p : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (hp : p = ((N:ℝ)+α+2)/((N:ℝ)+1)) :
    r^(α-(N:ℝ)) * y^p / x^(2-p) = y^2 * base N x y r ^ ((N:ℝ)-α) := by
  have he : -1/((N:ℝ)+1) * ((N:ℝ)-α) = p-2 := by rw [hp]; field_simp; ring
  have h₁ : 0 < r⁻¹ * x^(-1/((N:ℝ)+1)) := by positivity
  unfold base
  rw [Real.mul_rpow h₁.le (by positivity),Real.mul_rpow (inv_pos.mpr hr).le (by positivity),
    ← Real.rpow_mul hx.le,← Real.rpow_mul hy.le,he,Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le,neg_sub,Real.rpow_sub hy,Real.rpow_two,
    show p-2 = -(2-p) by ring,Real.rpow_neg hx.le]
  field_simp

private theorem power_split {t s b a : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hb : a ≤ b) (ha : 0 ≤ a) :
    s^a ≤ t^a + t^(a-b) * s^b := by
  rcases le_total s t with h|h
  · exact (Real.rpow_le_rpow hs.le h ha).trans (le_add_of_nonneg_right (by positivity))
  have h' : s^(a-b) ≤ t^(a-b) :=
    Real.rpow_le_rpow_of_nonpos ht h (sub_nonpos.mpr hb)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have h'' := mul_le_mul_of_nonneg_right h' (Real.rpow_nonneg hs.le b)
  rwa [← Real.rpow_add hs,sub_add_cancel] at h''

/-- Cost of the part controlled by squared mass. -/
def massFactor (N : ℕ) (α t : ℝ) := rieszConstant N α * t^((N:ℝ)-α)

/-- Coefficient of the more singular, lower-order row. -/
def rowFactor (N : ℕ) (α β t : ℝ) :=
  rieszConstant N α * t^(β-α) / rieszConstant N β

private theorem kernel_split {x y α β p r t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < α) (han : α < (N:ℝ)) (hb : 0 < β) (hba : β < α)
    (hp : p = ((N:ℝ)+α+2)/((N:ℝ)+1)) (hr : r = ((N:ℝ)+β+2)/((N:ℝ)+1))
    (ht : 0 < t) (z : Space N) :
    rieszKernel N α z * y^p / x^(2-p) ≤ massFactor N α t * y^2 +
      rowFactor N α β t * (rieszKernel N β z * y^r / x^(2-r)) := by
  have hA := rieszConstant_pos ha han
  have hB := rieszConstant_pos hb (hba.trans han)
  by_cases hz : z = 0
  · simp only [hz,rieszKernel_zero,zero_mul,zero_div,mul_zero,add_zero,massFactor]
    positivity
  have hn := norm_pos_iff.mpr hz
  have h : 0 < base N x y ‖z‖ := by unfold base; positivity
  have hk := power_split ht h (sub_le_sub_left hba.le (N:ℝ)) (sub_nonneg.mpr han.le)
  rw [show (N:ℝ)-α-((N:ℝ)-β) = β-α by ring] at hk
  simp only [rieszKernel,rieszKernelWithOrigin,hz,↓reduceIte,massFactor,rowFactor]
  rw [mul_assoc (rieszConstant N α),mul_div_assoc,normalized hx hy hn hp,
    mul_assoc (rieszConstant N β),mul_div_assoc (rieszConstant N β),normalized hx hy hn hr]
  have hh := mul_le_mul_of_nonneg_left hk (mul_pos hA (sq_pos_of_pos hy)).le
  rw [← mul_assoc (_ / rieszConstant N β) (rieszConstant N β),div_mul_cancel₀ _ hB.ne']
  linarith only [hh]

def deficit (u v : ℝ) := max (1-(u/v)^2) 0

private theorem source_control {w y p : ℝ} (hw : 0 < w) (hy : 0 < y)
    (hp : 0 < p) (hp' : p ≤ 2) :
    y^p-w^p ≤ y^p * deficit w y ∧ y^2 * deficit w y = max (y^2-w^2) 0 := by
  have hd := div_pos hw hy
  constructor
  · rcases le_total w y with h|h
    · have h' := Real.rpow_le_rpow_of_exponent_ge hd ((div_le_one hy).mpr h) hp'
      rw [Real.rpow_two,Real.div_rpow hw.le hy.le] at h'
      have h'' := (le_div_iff₀ (Real.rpow_pos_of_pos hy p)).mp h'
      have hh : 1-(w/y)^2 ≤ deficit w y := le_max_left _ _
      linarith only [h'',mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hy.le p)]
    · exact (sub_nonpos.mpr (Real.rpow_le_rpow hy.le h hp.le)).trans
        (mul_nonneg (Real.rpow_nonneg hy.le p) (le_max_right _ _))
  · unfold deficit
    rw [mul_max_of_nonneg _ _ (sq_nonneg _),mul_zero,mul_sub,mul_one,div_pow,
      mul_div_cancel₀ _ (sq_pos_of_pos hy).ne']

private theorem source_split {w x y α β p r t M : ℝ} (hw : 0 < w) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < α) (han : α < (N:ℝ)) (hb : 0 < β) (hba : β < α)
    (hp : p = ((N:ℝ)+α+2)/((N:ℝ)+1)) (hr : r = ((N:ℝ)+β+2)/((N:ℝ)+1))
    (ht : 0 < t) (hm : deficit w y ≤ M) (z : Space N) :
    (rieszKernel N α z * y^p - rieszKernel N α z * w^p) / x^(2-p) ≤
      massFactor N α t * max (y^2-w^2) 0 +
      rowFactor N α β t * M * (rieszKernel N β z * y^r / x^(2-r)) := by
  have hp₀ : 0 < p := hp.symm ▸ (by positivity : 0 < ((N:ℝ)+α+2)/((N:ℝ)+1))
  have hp₂ : p ≤ 2 := by rw [hp]; field_simp; linarith
  obtain ⟨hpow,he⟩ := source_control hw hy hp₀ hp₂
  have hk := kernel_split hx hy ha han hb hba hp hr ht z
  have hD : 0 ≤ deficit w y := le_max_right _ _
  have hB := rieszConstant_pos hb (hba.trans han)
  have hA := rieszConstant_pos ha han
  have hr₀ : 0 ≤ rowFactor N α β t := by unfold rowFactor; positivity
  have hI := mul_le_mul_of_nonneg_left hm (mul_nonneg hr₀ (div_nonneg
    (mul_nonneg (rieszKernel_nonneg hb (hba.trans han) z) (Real.rpow_nonneg hy.le r))
    (Real.rpow_nonneg hx.le (2-r))))
  rw [← mul_sub,← he]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
    (rieszKernel_nonneg ha han z)) (Real.rpow_nonneg hx.le _)).trans ?_
  rw [← mul_assoc,mul_div_right_comm]
  linarith only [mul_le_mul_of_nonneg_right hk hD,hI]

private theorem response {x y p q : ℝ} (hx : 0 < x) (hy : 0 < y) (hle : x ≤ y)
    (hp : 0 < p) (hp' : p < 2) (hq : 2 < q) :
    (2-p)/2 * deficit x y ≤
      ((y^(2-p)+y^(q-p)) - (x^(2-p)+x^(q-p))) / y^(2-p) := by
  have hd := div_pos hx hy
  have h : (x/y)^2 ≤ 1 := pow_le_one₀ hd.le ((div_le_one hy).mpr hle)
  have hs := rpow_one_add_le_one_add_mul_self (s := (x/y)^2-1)
    (by linarith [sq_nonneg (x/y)]) (by linarith : 0 ≤ (2-p)/2) (by linarith)
  rw [show 1+((x/y)^2-1) = (x/y)^2 by ring,← Real.rpow_two,
    ← Real.rpow_mul hd.le,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
    Real.div_rpow hx.le hy.le] at hs
  have hy' := Real.rpow_pos_of_pos hy (2-p)
  rw [deficit,max_eq_left (sub_nonneg.mpr h),le_div_iff₀ hy']
  have hl := (div_le_iff₀ hy').mp hs
  have hq' := Real.rpow_le_rpow hx.le hle (by linarith : 0 ≤ q-p)
  rw [Real.rpow_two] at hl
  linear_combination hl + hq'

variable {P : Parameters} {u v : Profile P.N} {β r t L : ℝ}

def lowerOrder (P : Parameters) (β r : ℝ) : Parameters := ⟨P.N,β,r,P.q⟩

def BoundedDeficit {n : ℕ} (u v : Profile n) (M : ℝ) : Prop :=
  ∀ᵐ x ∂lebesgue n, deficit |u x| |v x| ≤ M

/-- A weighted upper bound on the potential of the reference profile at
a lower order. Its strict positivity also gives integrable kernel rows. -/
def RowEstimate (P : Parameters) (v : Profile P.N) (β r L : ℝ) : Prop :=
  ∀ x, 0 < potential (lowerOrder P β r) v x ∧
    potential (lowerOrder P β r) v x ≤ L * |v x|^(2-r)

private theorem row_integral (hP : P.IsAdmissible)
    (hp : P.p = ((P.N:ℝ)+P.alpha+2)/((P.N:ℝ)+1))
    (hb : 0 < β) (hba : β < P.alpha) (hr : r = ((P.N:ℝ)+β+2)/((P.N:ℝ)+1))
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (hv' : Solves P v) (hl : RowEstimate P v β r L)
    (ht : 0 < t) {M : ℝ} (hM : BoundedDeficit u v M) :
    ∀ᵐ x ∂lebesgue P.N, (potential P v x - potential P u x) / |v x|^(2-P.p) ≤
      massFactor P.N P.alpha t * shortfall u v + rowFactor P.N P.alpha β t * M *
      (potential (lowerOrder P β r) v x / |v x|^(2-r)) := by
  have hi : Integrable (fun y => max (|v y|^2 - |u y|^2) 0) (lebesgue P.N) :=
    (hv.massL2_integrable.sub hu.massL2_integrable).sup (integrable_zero _ _ _)
  filter_upwards [hv',hu.potential_integrable_ae hP,hv.potential_integrable_ae hP]
    with x hx hz hy
  have hj : Integrable (fun y => rieszKernel P.N β (x-y) * |v y|^r) (lebesgue P.N) :=
    Integrable.of_integral_ne_zero (hl x).1.ne'
  have h₁ := hi.const_mul (massFactor P.N P.alpha t)
  have h₂ := (hj.div_const (|v x|^(2-r))).const_mul (rowFactor P.N P.alpha β t * M)
  have h₃ := (hy.sub hz).div_const (|v x|^(2-P.p))
  have h := integral_mono_ae h₃ (h₁.add h₂) (by
    filter_upwards [hs,hv',hM] with y hu' hy' hd
    exact source_split (abs_pos.mpr hu'.1.ne') (abs_pos.mpr hx.1.ne') (abs_pos.mpr hy'.1.ne')
      hP.alpha_pos hP.alpha_lt_N hb hba hp hr ht hd (x-y))
  rw [integral_div,integral_sub' hy hz,integral_add' h₁ h₂,integral_const_mul,integral_const_mul,
    integral_div] at h
  exact h

private theorem iterate {n : ℕ} {u v : Profile n} {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ M, 0 ≤ M → BoundedDeficit u v M → BoundedDeficit u v ((D+M)/2)) :
    BoundedDeficit u v D := by
  have hn : ∀ j : ℕ, BoundedDeficit u v (D+(1/2:ℝ)^j) := by
    intro j
    induction j with
    | zero =>
      filter_upwards with x
      unfold deficit
      rw [pow_zero]
      exact max_le (by linarith [sq_nonneg (|u x|/|v x|)]) (by positivity)
    | succ j ih =>
      rw [show D+(1/2:ℝ)^(j+1) = (D+(D+(1/2:ℝ)^j))/2 by ring]
      exact h _ (by positivity) ih
  have hl : Tendsto (fun j : ℕ => D + (1/2:ℝ)^j) atTop (nhds D) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_add D
  unfold BoundedDeficit at *
  filter_upwards [ae_all_iff.mpr hn] with x hx
  exact ge_of_tendsto hl (Eventually.of_forall hx)

private theorem deficit_step {d k S L R z M : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hr : R ≤ L) (ht : k*L ≤ d/2) (h : d*z ≤ S + k*M*R) :
    z ≤ (2*S/d + M)/2 := by
  apply le_of_mul_le_mul_left _ hd
  have h' : d * ((2*S/d+M)/2) = S + d/2*M := by field_simp
  rw [h']
  have he := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hr hk).trans ht) hM
  linarith only [h,he]

/-- The upper bound is simultaneous over all points, up to one null set.
It uses only the one-sided difference of the squares, with no closeness
or radial monotonicity assumption on the compared solution. -/
theorem propagation (hP : P.IsAdmissible)
    (hp : P.p = ((P.N:ℝ)+P.alpha+2)/((P.N:ℝ)+1))
    (hb : 0 < β) (hba : β < P.alpha) (hr : r = ((P.N:ℝ)+β+2)/((P.N:ℝ)+1))
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (hv' : Solves P v) (hl : RowEstimate P v β r L)
    (ht : 0 < t) (hc : rowFactor P.N P.alpha β t * L ≤ ((2-P.p)/2)/2) :
    BoundedDeficit u v (2*(massFactor P.N P.alpha t * shortfall u v)/((2-P.p)/2)) := by
  have ha := hP.alpha_pos
  have han := hP.alpha_lt_N
  have hp' : P.p < 2 := by rw [hp]; field_simp; linarith
  have hd := half_pos (sub_pos.mpr hp')
  have hA := rieszConstant_pos ha han
  have hB := rieszConstant_pos hb (hba.trans han)
  have hj : 0 ≤ rowFactor P.N P.alpha β t := by unfold rowFactor; positivity
  have hl' : 0 ≤ shortfall u v := integral_nonneg fun _ => le_max_right _ _
  have hk : 0 ≤ massFactor P.N P.alpha t := by unfold massFactor; positivity
  have hd' := div_nonneg (mul_nonneg two_pos.le (mul_nonneg hk hl')) hd.le
  refine iterate hd' ?_
  intro M hM h
  filter_upwards [row_integral hP hp hb hba hr hu hv hs hv' hl ht h,hs,hv'] with x hx hx' hy
  rcases le_total (u x) (v x) with hxy|hyx
  · have hR := (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr hy.1.ne') (2-r))).mpr (hl x).2
    apply deficit_step hd hj hM hR hc
    rw [abs_of_pos hx'.1,abs_of_pos hy.1]
    refine (response hx'.1 hy.1 hxy hP.p_pos hp' hP.q_gt_two).trans ?_
    rw [hx'.2,hy.2,abs_of_pos hy.1] at hx
    exact hx
  · have h₁ := (one_le_div hy.1).mpr hyx
    have h₂ : 1 ≤ (u x/v x)^2 := one_le_pow₀ h₁
    rw [abs_of_pos hx'.1,abs_of_pos hy.1,deficit,max_eq_right (sub_nonpos.mpr h₂)]
    exact div_nonneg (add_nonneg hd' hM) two_pos.le

/-- A choice of splitting point for which the new pointwise error has
exactly half its previous coefficient. -/
def scale (P : Parameters) (β L : ℝ) :=
  ((((2-P.p)/2)/2 * rieszConstant P.N β) / (rieszConstant P.N P.alpha * L)) ^
    ((β-P.alpha)⁻¹)

def factor (P : Parameters) (β L : ℝ) :=
  2 * massFactor P.N P.alpha (scale P β L) / ((2-P.p)/2)

theorem factor_pos (hP : P.IsAdmissible) (hp : P.p < 2)
    (hb : 0 < β) (hba : β < P.alpha) (hL : 0 < L) : 0 < factor P β L := by
  have hA := rieszConstant_pos hP.alpha_pos hP.alpha_lt_N
  have hB := rieszConstant_pos hb (hba.trans hP.alpha_lt_N)
  have hd := sub_pos.mpr hp
  unfold factor massFactor scale
  positivity

theorem uniform_deficit (hP : P.IsAdmissible)
    (hp : P.p = ((P.N:ℝ)+P.alpha+2)/((P.N:ℝ)+1))
    (hb : 0 < β) (hba : β < P.alpha) (hr : r = ((P.N:ℝ)+β+2)/((P.N:ℝ)+1))
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (hv' : Solves P v) (hl : RowEstimate P v β r L)
    (hL : 0 < L) : BoundedDeficit u v (factor P β L * shortfall u v) := by
  have han := hP.alpha_lt_N
  have hA := rieszConstant_pos hP.alpha_pos han
  have hB := rieszConstant_pos hb (hba.trans han)
  have hd : 0 < 2-P.p := by rw [hp]; field_simp; linarith
  have he : rowFactor P.N P.alpha β (scale P β L) * L = (2-P.p)/2/2 := by
    unfold rowFactor scale
    rw [Real.rpow_inv_rpow (by positivity) (sub_ne_zero.mpr hba.ne)]
    field_simp
  have h := propagation hP hp hb hba hr hu hv hs hv' hl (by unfold scale; positivity) he.le
  unfold factor
  rw [div_mul_eq_mul_div,mul_assoc]
  exact h

/-! ### A cubic bound in the integral mass discrepancy -/

private theorem cube_deficit {x y e : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : 0 < e) (he' : e ≤ 2) :
    cube (x^e) (y^e) ≤ (y^e)^2 * (deficit x y)^3 := by
  have hh := (source_control hx hy he he').1
  have hn : 0 ≤ deficit x y := le_max_right _ _
  have hp := Real.rpow_pos_of_pos hy e
  have hpos : 0 < x^e+y^e := by positivity
  have h := pow_le_pow_left₀ (le_max_right _ _) (max_le hh (mul_nonneg hp.le hn)) 3
  unfold cube
  rw [div_le_iff₀ hpos]
  refine h.trans ?_
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg (y^e)) (pow_nonneg hn 3))
    (Real.rpow_nonneg hx.le e)]

private theorem remainder_deficit {x y p r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (hr' : r ≤ 4) (hp : p ≤ r) (hp' : r ≤ 2*p) :
    remainder p r x y ≤ coeff p r * y^r * (deficit x y)^3 := by
  have ha : 0 ≤ coeff p r := div_nonneg (by linarith) hr.le
  have hb : coeff p r ≤ 1 := (div_le_one hr).mpr (by linarith)
  have hl : 0 ≤ strength (coeff p r) := by unfold strength; nlinarith
  have h := cube_deficit hx hy (half_pos hr) (show r/2 ≤ 2 by linarith)
  rw [← Real.rpow_two,← Real.rpow_mul hy.le,div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at h
  refine (remainder_bounds hr hp hp' hx hy).2.trans ((sub_le_self _ ?_).trans ?_)
  · exact mul_nonneg (mul_nonneg hl ha) (by unfold cube; positivity)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h ha

private theorem cubic_pointwise (hP : P.IsAdmissible)
    (hp : P.p ≤ 2) (hq : P.q ≤ 2*P.p) {x : Space P.N}
    (hx : 0 < |u x|) (hy : 0 < |v x|) {D : ℝ} (hd : deficit |u x| |v x| ≤ D)
    (hc : coeff P.p 2 + coeff P.p P.q * |v x|^(P.q-2) ≤ 1) :
    difference P u v x ≤ D^2 * max (|v x|^2 - |u x|^2) 0 := by
  have h₂ := remainder_deficit hx hy two_pos (by norm_num) hp (by linarith [hP.p_gt_one])
  have hq' := remainder_deficit hx hy hP.q_pos (by linarith) (hp.trans hP.q_gt_two.le) hq
  have he : |v x|^(P.q-2)*|v x|^2 = |v x|^P.q := by
    rw [← Real.rpow_two,← Real.rpow_add hy,sub_add_cancel]
  have hn : 0 ≤ deficit |u x| |v x| := le_max_right _ _
  have hsum : coeff P.p 2 * |v x|^(2:ℝ) + coeff P.p P.q * |v x|^P.q ≤ |v x|^2 := by
    rw [Real.rpow_two,← he]
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg |v x|)]
  unfold difference
  refine (add_le_add h₂ hq').trans ?_
  rw [← add_mul,← (source_control hx hy hP.p_pos hp).2]
  refine (mul_le_mul_of_nonneg_right hsum (pow_nonneg hn _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hd 2)
    (mul_nonneg (sq_nonneg |v x|) hn)]

theorem cubic_shortfall (hP : P.IsAdmissible) (hp : P.p ≤ 2) (hq : P.q ≤ 2*P.p)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (hv' : Solves P v)
    (hcap : ∀ x, coeff P.p 2 + coeff P.p P.q * |v x|^(P.q-2) ≤ 1)
    {C : ℝ} (hd : BoundedDeficit u v (C * shortfall u v)) :
    momentSum P v - momentSum P u ≤ C^2 * (shortfall u v)^3 := by
  obtain ⟨hi,he⟩ := integral_difference hP hu hv hs hv'
  have hj : Integrable (fun y => max (|v y|^2 - |u y|^2) 0) (lebesgue P.N) :=
    (hv.massL2_integrable.sub hu.massL2_integrable).sup (integrable_zero _ _ _)
  have h := integral_mono_ae hi (hj.const_mul ((C * shortfall u v)^2)) (by
    filter_upwards [hs,hv',hd] with x hx hy hh
    exact cubic_pointwise (u := u) (v := v) hP hp hq
      (abs_pos.mpr hx.1.ne') (abs_pos.mpr hy.1.ne') hh (hcap x))
  rw [he,integral_const_mul] at h
  refine h.trans_eq ?_
  unfold shortfall
  ring

/-! ### Mass of the regions of simultaneous decrease -/

/-- On the common stationary scale these two conditions cut out the same
set as the first inequality alone, up to null sets. -/
def dip (P : Parameters) (u v : Profile P.N) (t : ℝ) : Set (Space P.N) :=
  {x | |u x|^(P.q/2) < t*|v x|^(P.q/2) ∧
    potential P u x < t^((2-P.p)/(P.q/2)) * potential P v x}

private theorem below_meas (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v) (t : ℝ) :
    NullMeasurableSet (below P u v t) (lebesgue P.N) :=
  nullMeasurableSet_lt (hu.1.aestronglyMeasurable.aemeasurable.abs.pow_const (P.q/2))
    (aemeasurable_const.mul (hv.1.aestronglyMeasurable.aemeasurable.abs.pow_const (P.q/2)))

private theorem dip_eq (hP : P.IsAdmissible) (hp : P.p < 2) (hs : Solves P u) (ht : Solves P v)
    {s : ℝ} (hs₁ : s ≤ 1) : dip P u v s =ᵐ[lebesgue P.N] below P u v s := by
  filter_upwards [potential_below hP hp hs ht hs₁] with x hx
  exact ⟨fun h => h.1,fun h => ⟨h,hx h⟩⟩

private theorem low_ratio {x y e s : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : 0 < e) (h₂ : e ≤ 2) (hs : s ≤ 1) (h : x^e < s*y^e) :
    1-s < deficit x y := by
  have h' := (div_lt_iff₀ (Real.rpow_pos_of_pos hy e)).mpr h
  rw [← Real.div_rpow hx.le hy.le] at h'
  have hd := div_pos hx hy
  have hl : x/y ≤ 1 := by
    by_contra! hn
    exact (h'.trans_le hs).not_ge (Real.one_le_rpow hn.le he.le)
  have hq := Real.rpow_le_rpow_of_exponent_ge hd hl h₂
  rw [Real.rpow_two] at hq
  exact (sub_lt_sub_left (hq.trans_lt h') _).trans_le (le_max_left _ _)

theorem dip_upper (hP : P.IsAdmissible) (hp : P.p < 2) (hq : P.q ≤ 4)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) {s : ℝ} (hs₁ : s ≤ 1) :
    (1-s) * (∫ x in dip P u v s, |v x|^2 ∂lebesgue P.N) ≤ shortfall u v := by
  have hE := below_meas hu hv s
  have hi : Integrable (fun y => max (|v y|^2 - |u y|^2) 0) (lebesgue P.N) :=
    (hv.massL2_integrable.sub hu.massL2_integrable).sup (integrable_zero _ _ _)
  rw [setIntegral_congr_set (dip_eq hP hp hs ht hs₁),← integral_indicator₀ hE,
    ← integral_const_mul]
  refine integral_mono_ae ((hv.massL2_integrable.indicator₀ hE).const_mul _) hi ?_
  filter_upwards [hs,ht] with x hx hy
  by_cases he : x ∈ below P u v s
  · rw [Set.indicator_of_mem he]
    have hp' := (source_control (abs_pos.mpr hx.1.ne') (abs_pos.mpr hy.1.ne') hP.p_pos hp.le).2
    have h' := low_ratio (abs_pos.mpr hx.1.ne') (abs_pos.mpr hy.1.ne')
      (half_pos hP.q_pos) (by linarith) hs₁ he
    rw [← hp',mul_comm]
    exact mul_le_mul_of_nonneg_left h'.le (sq_nonneg _)
  · rw [Set.indicator_of_notMem he,mul_zero]
    exact le_max_right _ _

theorem no_dip_of_small (hP : P.IsAdmissible) (hq : P.q ≤ 4)
    (hs : Solves P u) (ht : Solves P v) {s D : ℝ} (hs₁ : s ≤ 1)
    (hd : BoundedDeficit u v D) (hl : D ≤ 1-s) : lebesgue P.N (dip P u v s) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hs,ht,hd] with x hx hy hh
  intro he
  exact (low_ratio (abs_pos.mpr hx.1.ne') (abs_pos.mpr hy.1.ne')
    (half_pos hP.q_pos) (by linarith) hs₁ he.1).not_ge (hh.trans hl)

private theorem high_ratio {x y e s : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : 1 ≤ e) (hs : s ≤ 1) (h : s*y^e ≤ x^e) : deficit x y ≤ 2*(1-s) := by
  have hl : s ≤ x/y := by
    rcases le_total y x with h'|h'
    · exact hs.trans ((one_le_div hy).mpr h')
    have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hy e)).mpr h
    rw [← Real.div_rpow hx.le hy.le] at hh
    refine hh.trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos hx hy) ((div_le_one hy).mpr h') he
  unfold deficit
  exact max_le (by nlinarith [sq_nonneg (1-x/y)]) (by linarith)

/-- The integral shortfall cannot be confined to an arbitrarily small
part of the bubble, even when it tends to zero. -/
theorem dip_lower (hP : P.IsAdmissible) (hp : P.p < 2)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) {s D : ℝ} (hs₁ : s ≤ 1)
    (hd : BoundedDeficit u v D) :
    shortfall u v ≤ 2*(1-s)*massL2 v + D * (∫ x in dip P u v s, |v x|^2 ∂lebesgue P.N) := by
  have hE := below_meas hu hv s
  have hi : Integrable (fun y => max (|v y|^2 - |u y|^2) 0) (lebesgue P.N) :=
    (hv.massL2_integrable.sub hu.massL2_integrable).sup (integrable_zero _ _ _)
  have h₁ := hv.massL2_integrable.const_mul (2*(1-s))
  have h₂ := (hv.massL2_integrable.indicator₀ hE).const_mul D
  have h := integral_mono_ae hi (h₁.add h₂) (by
    filter_upwards [hs,ht,hd] with x hx hy hh
    have hx' := abs_pos.mpr hx.1.ne'
    have hy' := abs_pos.mpr hy.1.ne'
    simp only [Pi.add_apply]
    rw [← (source_control hx' hy' hP.p_pos hp.le).2]
    by_cases he : x ∈ below P u v s
    · rw [Set.indicator_of_mem he]
      have h' := mul_le_mul_of_nonneg_left hh (sq_nonneg |v x|)
      have hn := mul_nonneg (sub_nonneg.mpr hs₁) (sq_nonneg |v x|)
      linarith only [h',hn]
    · rw [Set.indicator_of_notMem he,mul_zero,add_zero,mul_comm]
      have h' := high_ratio hx' hy' (by linarith [hP.q_gt_two] : 1 ≤ P.q/2) hs₁ (le_of_not_gt he)
      exact mul_le_mul_of_nonneg_right h' (sq_nonneg _))
  rw [integral_add' h₁ h₂,integral_const_mul,integral_const_mul,integral_indicator₀ hE] at h
  rw [setIntegral_congr_set (dip_eq hP hp hs ht hs₁)]
  exact h

theorem fixed_mass_dip (hP : P.IsAdmissible) (hp : P.p < 2)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) {C : ℝ} (hC : 0 < C)
    (hd : BoundedDeficit u v (C*shortfall u v))
    (hm : 0 < massL2 v) (hi : 0 < shortfall u v) :
    1/(2*C) ≤ ∫ x in dip P u v (1-shortfall u v/(4*massL2 v)), |v x|^2 ∂lebesgue P.N := by
  let s := 1-shortfall u v/(4*massL2 v)
  have h := dip_lower hP hp hu hv hs ht (show s ≤ 1 from sub_le_self _ (by positivity)) hd
  have he : 2*(1-s)*massL2 v = shortfall u v / 2 := by
    unfold s
    rw [sub_sub_cancel]
    field_simp
    norm_num
  rw [he] at h
  rw [div_le_iff₀ (by positivity : 0 < 2*C)]
  apply le_of_mul_le_mul_left _ hi
  linarith only [h]

/-! ### Two-sided control from the signed remainder -/

private theorem half_power {x : ℝ} (hx : 0 < x) (r : ℝ) : (x^(r/2))^2 = x^r := by
  rw [← Real.rpow_two,← Real.rpow_mul hx.le,div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]

private theorem signed_square {X Y f D : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hf : 0 ≤ f) (hd : f ≤ D) (hl : Y-X ≤ Y*f) :
    2*D*(X-Y)^2 ≤ cube Y X + D^2*(X^2-Y^2+4*Y^2*f) := by
  have hD := hf.trans hd
  rcases le_total X Y with h|h
  · have h₁ : (X-Y)^2 ≤ Y^2*f*D := by
      rw [show (X-Y)^2 = (Y-X)^2 by ring]
      refine (pow_le_pow_left₀ (sub_nonneg.mpr h) hl 2).trans ?_
      linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg (sq_nonneg Y) hf)]
    have h₂ : Y^2-X^2 ≤ 2*Y^2*f := by
      linarith only [mul_le_mul_of_nonneg_left hl hy.le,sq_nonneg (Y-X)]
    have h₃ : 0 ≤ cube Y X := by unfold cube; positivity
    linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hD,mul_le_mul_of_nonneg_left h₂ (sq_nonneg D)]
  · have hh : 2*D*(X-Y)^2 - D^2*(X^2-Y^2) ≤ cube Y X := by
      unfold cube
      rw [max_eq_left (sub_nonneg.mpr h),le_div_iff₀ (add_pos hy hx)]
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (D*(X+Y)-(X-Y)))]
    linarith only [hh,mul_nonneg (sq_nonneg D) (mul_nonneg (sq_nonneg Y) hf)]

def squareFactor (P : Parameters) := strength (coeff P.p 2)

theorem squareFactor_pos (hP : P.IsAdmissible) (hp : P.p < 2) :
    0 < squareFactor P := by
  unfold squareFactor strength coeff
  nlinarith [hP.p_gt_one]

private theorem signed_power {x y r D : ℝ}
    (hP : P.IsAdmissible) (hp : P.p < 2) (hr : 2 ≤ r) (hr' : r ≤ 2*P.p)
    (hx : 0 < x) (hy : 0 < y) (hd : deficit x y ≤ D) :
    let a := coeff P.p r
    let k := squareFactor P
    remainder P.p r x y + 2*k*D*(a*(x^(r/2)-y^(r/2))^2) ≤
      D^2*(5*a*y^r*deficit x y + k*(a*x^r-a*y^r)) := by
  dsimp only
  have hr0 : 0 < r := by linarith
  have ha : 0 ≤ coeff P.p r := div_nonneg (by linarith) hr0.le
  have hb : coeff P.p r ≤ coeff P.p 2 := by
    unfold coeff
    rw [div_le_div_iff₀ hr0 two_pos]
    nlinarith [hP.p_pos]
  have hk := squareFactor_pos hP hp
  have h₁ : squareFactor P ≤ strength (coeff P.p r) := by
    unfold squareFactor strength
    linarith only [pow_le_pow_left₀ ha hb 2]
  have h₂ : squareFactor P ≤ 1 := by
    unfold squareFactor strength
    linarith only [sq_nonneg (coeff P.p 2)]
  have hn : 0 ≤ deficit x y := le_max_right _ _
  have ht : r/2 ≤ 2 := by linarith
  have he := half_pos hr0
  have h₃ := signed_square (Real.rpow_pos_of_pos hx (r/2)) (Real.rpow_pos_of_pos hy (r/2))
    hn hd (source_control hx hy he ht).1
  rw [half_power hx,half_power hy] at h₃
  have h₄ := cube_deficit hx hy he ht
  rw [half_power hy] at h₄
  have h₅ : cube (x^(r/2)) (y^(r/2)) ≤ D^2 * y^r * deficit x y := by
    refine h₄.trans ?_
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hd 2)
      (mul_nonneg (Real.rpow_nonneg hy.le r) hn)]
  have hn' : 0 ≤ cube (y^(r/2)) (x^(r/2)) := by unfold cube; positivity
  have h₆ := (remainder_bounds hr0 (hp.le.trans hr) hr' hx hy).2
  linarith only [h₆,mul_le_mul_of_nonneg_left h₅ ha,
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg ha hn'),
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hk.le ha),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sq_nonneg D)
      (mul_nonneg ha (mul_nonneg (Real.rpow_nonneg hy.le r) hn)))]

/-- Sum of the two squared distances in the moment variables. -/
def distanceSq (P : Parameters) (u v : Profile P.N) : Profile P.N :=
  fun x => (|u x|-|v x|)^2 + (|u x|^(P.q/2)-|v x|^(P.q/2))^2

def gapFactor (P : Parameters) := squareFactor P * coeff P.p P.q

theorem gapFactor_pos (hP : P.IsAdmissible) (hp : P.p < 2) (hq : P.q < 2*P.p) :
    0 < gapFactor P :=
  mul_pos (squareFactor_pos hP hp) (div_pos (sub_pos.mpr hq) hP.q_pos)

private theorem distance_pointwise (hP : P.IsAdmissible)
    (hp : P.p < 2) (hq : P.q ≤ 2*P.p) {x : Space P.N}
    (hx : 0 < |u x|) (hy : 0 < |v x|) {D : ℝ} (hd : deficit |u x| |v x| ≤ D)
    (hc : coeff P.p 2 + coeff P.p P.q * |v x|^(P.q-2) ≤ 1) :
    difference P u v x + 2*gapFactor P*D*distanceSq P u v x ≤
      D^2*(5*max (|v x|^2 - |u x|^2) 0 +
        squareFactor P*(momentDensity P u x - momentDensity P v x)) := by
  have h₂ := signed_power hP hp (le_refl 2) (by linarith [hP.p_gt_one]) hx hy hd
  have hq' := signed_power hP hp hP.q_gt_two.le hq hx hy hd
  have he : |v x|^(P.q-2)*|v x|^2 = |v x|^P.q := by
    rw [← Real.rpow_two,← Real.rpow_add hy,sub_add_cancel]
  have hb : coeff P.p P.q ≤ coeff P.p 2 := by
    unfold coeff
    rw [div_le_div_iff₀ hP.q_pos two_pos]
    nlinarith [hP.p_pos,hP.q_gt_two]
  have hn : 0 ≤ deficit |u x| |v x| := le_max_right _ _
  have hsum : coeff P.p 2 * |v x|^2 + coeff P.p P.q * |v x|^P.q ≤ |v x|^2 := by
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg |v x|)]
  simp only [div_self (two_ne_zero : (2:ℝ) ≠ 0),Real.rpow_one,Real.rpow_two] at h₂
  rw [← (source_control hx hy hP.p_pos hp.le).2]
  unfold difference distanceSq momentDensity absPow gapFactor
  linarith only [h₂,hq',
    mul_le_mul_of_nonneg_right hb (mul_nonneg (mul_nonneg (squareFactor_pos hP hp).le (hn.trans hd))
      (sq_nonneg (|u x|-|v x|))),
    mul_le_mul_of_nonneg_right hsum (mul_nonneg (sq_nonneg D) hn)]

theorem distance_integrable (hP : P.IsAdmissible)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v) :
    Integrable (distanceSq P u v) (lebesgue P.N) := by
  have hu' := hu.1.aestronglyMeasurable.aemeasurable.abs
  have hv' := hv.1.aestronglyMeasurable.aemeasurable.abs
  have hm : AEStronglyMeasurable (distanceSq P u v) (lebesgue P.N) :=
    (((hu'.sub hv').pow_const (2:ℕ)).add
      (((hu'.pow_const (P.q/2)).sub (hv'.pow_const (P.q/2))).pow_const (2:ℕ))).aestronglyMeasurable
  refine ((hu.massL2_integrable.add hv.massL2_integrable).add
    ((hu.localLq_integrable hP.q_pos).add (hv.localLq_integrable hP.q_pos))).mono' hm ?_
  filter_upwards with x
  simp only [distanceSq,Pi.add_apply,absPow,Real.norm_of_nonneg
    (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have h (y : ℝ) : (|y|^(P.q/2))^2 = |y|^P.q := by
    rw [← Real.rpow_two,← Real.rpow_mul (abs_nonneg _),div_mul_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  linarith only [h (u x),h (v x),mul_nonneg (abs_nonneg (u x)) (abs_nonneg (v x)),
    mul_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) (P.q/2))
      (Real.rpow_nonneg (abs_nonneg (v x)) (P.q/2))]

/-- The positive part of the mass difference also controls deviations on
the opposite side. The sign assumption concerns only the two moments. -/
theorem two_sided (hP : P.IsAdmissible) (hp : P.p < 2) (hq : P.q ≤ 2*P.p)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v)
    (hcap : ∀ x, coeff P.p 2 + coeff P.p P.q * |v x|^(P.q-2) ≤ 1)
    {C : ℝ} (hC : 0 < C) (hd : BoundedDeficit u v (C * shortfall u v))
    (hm : momentSum P u ≤ momentSum P v) (hS : 0 < shortfall u v) :
    2*gapFactor P*(∫ x, distanceSq P u v x ∂lebesgue P.N) ≤ 5*C*shortfall u v^2 := by
  let D := C * shortfall u v
  obtain ⟨hi,he⟩ := integral_difference hP hu hv hs ht
  obtain ⟨hj,hj'⟩ := density_integral hP hu
  obtain ⟨hk,hk'⟩ := density_integral hP hv
  have hl := (distance_integrable hP hu hv).const_mul (2*gapFactor P*D)
  have h₀ : Integrable (fun y => max (|v y|^2 - |u y|^2) 0) (lebesgue P.N) :=
    (hv.massL2_integrable.sub hu.massL2_integrable).sup (integrable_zero _ _ _)
  have h₁ := h₀.const_mul (5:ℝ)
  have h₂ := (hj.sub hk).const_mul (squareFactor P)
  have h := integral_mono_ae (hi.add hl) ((h₁.add h₂).const_mul (D^2)) (by
    filter_upwards [hs,ht,hd] with x hx hy hh
    exact distance_pointwise (u := u) (v := v) hP hp hq
      (abs_pos.mpr hx.1.ne') (abs_pos.mpr hy.1.ne') hh (hcap x))
  rw [integral_add' hi hl,he,integral_const_mul,integral_const_mul,integral_add' h₁ h₂,
    integral_const_mul,integral_const_mul,integral_sub' hj hk,hj',hk'] at h
  apply le_of_mul_le_mul_left _ (mul_pos hC hS)
  have hh := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg D) (squareFactor_pos hP hp).le) (sub_nonpos.mpr hm)
  unfold D at h hh
  unfold shortfall at h hh ⊢
  linarith only [h,hh,hm]

/-! ### Linearization in the source density u^p -/

private theorem tangent_bound {s p r : ℝ} (hs : 0 < s)
    (hp : 0 < p) (h₁ : p ≤ r) (h₂ : r ≤ 2*p) :
    0 ≤ 1+(r-p)/p*(s^p-1)-s^(r-p) ∧
    1+(r-p)/p*(s^p-1)-s^(r-p) ≤ (s^(r/2)-1)^2 := by
  have hz : -1 ≤ s^p-1 := by linarith only [Real.rpow_nonneg hs.le p]
  have ha := div_nonneg (sub_nonneg.mpr h₁) hp.le
  have hb := rpow_one_add_le_one_add_mul_self hz ha ((div_le_one hp).mpr (by linarith))
  have hc := one_add_mul_self_le_rpow_one_add hz (show 1 ≤ 1+(r-p)/p by linarith)
  rw [show 1 + (s^p-1) = s^p by ring,← Real.rpow_mul hs.le,mul_div_cancel₀ _ hp.ne'] at hb
  rw [show 1 + (s^p-1) = s^p by ring,← Real.rpow_mul hs.le,mul_add,mul_one,mul_div_cancel₀ _ hp.ne',
    show p+(r-p) = r by ring] at hc
  refine ⟨sub_nonneg.mpr hb,?_⟩
  have h := sq_nonneg (s^(p/2)-s^((r-p)/2))
  rw [sub_sq,half_power hs,half_power hs,mul_assoc,← Real.rpow_add hs,
    show p/2+(r-p)/2 = r/2 by ring] at h
  rw [sub_sq,half_power hs]
  linarith only [hc,h]

private theorem weighted_tangent {x y p r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : 0 < p) (h₁ : p ≤ r) (h₂ : r ≤ 2*p) :
    let E := y^p*(y^(r-p)-x^(r-p)) + (r-p)/p*y^r*((x/y)^p-1)
    0 ≤ E ∧ E ≤ (x^(r/2)-y^(r/2))^2 := by
  dsimp only
  have h := tangent_bound (div_pos hx hy) hp h₁ h₂
  have he : y^p*(y^(r-p)-x^(r-p)) + (r-p)/p*y^r*((x/y)^p-1) =
      y^r*(1+(r-p)/p*((x/y)^p-1)-(x/y)^(r-p)) := by
    have hl : y^p*y^(r-p) = y^r := by rw [← Real.rpow_add hy,show p+(r-p) = r by ring]
    rw [Real.div_rpow hx.le hy.le (r-p),← hl]
    have hn := (Real.rpow_pos_of_pos hy (r-p)).ne'
    field_simp
    ring
  rw [he]
  refine ⟨mul_nonneg (Real.rpow_nonneg hy.le _) h.1,
    (mul_le_mul_of_nonneg_left h.2 (Real.rpow_nonneg hy.le _)).trans_eq ?_⟩
  rw [← half_power hy r,← mul_pow,Real.div_rpow hx.le hy.le, mul_sub,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy _).ne',mul_one]

/-- Multiply the linearized equation for |u|^p - |v|^p at v by |v|^p.
In these variables the error has one sign on both sides of a crossing. -/
def linearError (P : Parameters) (u v : Profile P.N) : Profile P.N :=
  fun x => |v x|^P.p * (potential P v x - potential P u x) +
    ((2-P.p)/P.p*|v x|^2 + (P.q-P.p)/P.p*|v x|^P.q)*((|u x|/|v x|)^P.p-1)

theorem linearError_bounds (hP : P.IsAdmissible) (hp : P.p < 2) (hq : P.q ≤ 2*P.p)
    (hs : Solves P u) (ht : Solves P v) :
    ∀ᵐ x ∂lebesgue P.N, 0 ≤ linearError P u v x ∧ linearError P u v x ≤ distanceSq P u v x := by
  filter_upwards [hs,ht] with x hx hy
  have h₂ := weighted_tangent hx.1 hy.1 hP.p_pos hp.le (by linarith [hP.p_gt_one])
  have hq' := weighted_tangent hx.1 hy.1 hP.p_pos (hp.le.trans hP.q_gt_two.le) hq
  simp only [Real.rpow_two,div_self (two_ne_zero : (2:ℝ) ≠ 0),Real.rpow_one] at h₂
  simp only [linearError,distanceSq,hx.2,hy.2,abs_of_pos hx.1,abs_of_pos hy.1]
  constructor
  · linarith only [h₂.1,hq'.1]
  · linarith only [h₂.2,hq'.2]

private theorem potential_meas (hu : AdmissibleFunction P u) :
    AEMeasurable (potential P u) (lebesgue P.N) :=
  (SmallSetInteraction.densityPotential_aestronglyMeasurable (alpha := P.alpha)
    (hu.1.aestronglyMeasurable.aemeasurable.abs.pow_const P.p).aestronglyMeasurable).aemeasurable

private theorem linearError_meas (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v) :
    AEStronglyMeasurable (linearError P u v) (lebesgue P.N) := by
  have hm := hu.1.aestronglyMeasurable.aemeasurable.abs
  have hn := hv.1.aestronglyMeasurable.aemeasurable.abs
  exact
    (((hn.pow_const P.p).mul ((potential_meas hv).sub (potential_meas hu))).add
      (((aemeasurable_const.mul (hn.pow_const (2:ℕ))).add
        (aemeasurable_const.mul (hn.pow_const P.q))).mul
          (((hm.div hn).pow_const P.p).sub aemeasurable_const))).aestronglyMeasurable

theorem linearError_integral (hP : P.IsAdmissible) (hp : P.p < 2) (hq : P.q ≤ 2*P.p)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) :
    Integrable (linearError P u v) (lebesgue P.N) ∧
    (∫ x, |linearError P u v x| ∂lebesgue P.N) ≤ ∫ x, distanceSq P u v x ∂lebesgue P.N := by
  have hl := linearError_meas hu hv
  have hi := distance_integrable hP hu hv
  have hc : ∀ᵐ x ∂lebesgue P.N, |linearError P u v x| ≤ distanceSq P u v x := by
    filter_upwards [linearError_bounds hP hp hq hs ht] with x hx
    exact (abs_of_nonneg hx.1).le.trans hx.2
  have hh := hi.mono' hl (by simpa only [Real.norm_eq_abs] using hc)
  exact ⟨hh,integral_mono_ae hh.abs hi hc⟩

/-! ### Truncating the large values in the relative source -/

private theorem majorize_source {x y h F D k : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < P.alpha) (han : P.alpha < (P.N:ℝ)) (hb : 0 < β) (hba : β < P.alpha)
    (hp : P.p = ((P.N:ℝ)+P.alpha+2)/((P.N:ℝ)+1))
    (hr : r = ((P.N:ℝ)+β+2)/((P.N:ℝ)+1)) (ht : 0 < t)
    (hh : 0 ≤ h) (hD : h ≤ D) (hF : y^2*h ≤ F)
    (hk : k ≤ y^P.p*h) (z : Space P.N) :
    rieszKernel P.N P.alpha z * k / x^(2-P.p) ≤ massFactor P.N P.alpha t * F +
      rowFactor P.N P.alpha β t * D * (rieszKernel P.N β z * y^r / x^(2-r)) := by
  have h₁ := kernel_split hx hy ha han hb hba hp hr ht z
  have hA := rieszConstant_pos ha han
  have hB := rieszConstant_pos hb (hba.trans han)
  have hm : 0 ≤ massFactor P.N P.alpha t := by unfold massFactor; positivity
  have hn : 0 ≤ rowFactor P.N P.alpha β t := by unfold rowFactor; positivity
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk
    (rieszKernel_nonneg ha han z)) (Real.rpow_nonneg hx.le _)).trans ?_
  rw [← mul_assoc,mul_div_right_comm]
  have h₂ := mul_le_mul_of_nonneg_left hD (mul_nonneg hn (div_nonneg
    (mul_nonneg (rieszKernel_nonneg hb (hba.trans han) z) (Real.rpow_nonneg hy.le r))
    (Real.rpow_nonneg hx.le (2-r))))
  linarith only [mul_le_mul_of_nonneg_right h₁ hh,mul_le_mul_of_nonneg_left hF hm,h₂]

private theorem capped_row (hP : P.IsAdmissible)
    (hp : P.p = ((P.N:ℝ)+P.alpha+2)/((P.N:ℝ)+1))
    (hb : 0 < β) (hba : β < P.alpha) (hr : r = ((P.N:ℝ)+β+2)/((P.N:ℝ)+1))
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (ht : Solves P v) (hl : RowEstimate P v β r L) (hL : 0 < L)
    (hm : massL2 u ≤ massL2 v)
    {k : Profile P.N} {D : ℝ} (hD : D = factor P β L * shortfall u v)
    (hi : ∀ᵐ x ∂lebesgue P.N, Integrable
      (fun y => rieszKernel P.N P.alpha (x-y) * k y) (lebesgue P.N))
    (hk : ∀ᵐ y ∂lebesgue P.N, ∃ h : ℝ, 0 ≤ h ∧ h ≤ D ∧
      |v y|^2*h ≤ max (|u y|^2-|v y|^2) 0 ∧ k y ≤ |v y|^P.p*h) :
    ∀ᵐ x ∂lebesgue P.N,
      (∫ y, rieszKernel P.N P.alpha (x-y)*k y ∂lebesgue P.N) ≤
        (2-P.p)/2*D*|v x|^(2-P.p) := by
  let T := scale P β L
  let A := massFactor P.N P.alpha T
  let B := rowFactor P.N P.alpha β T
  have hA := rieszConstant_pos hP.alpha_pos hP.alpha_lt_N
  have hB := rieszConstant_pos hb (hba.trans hP.alpha_lt_N)
  have hd : 0 < 2-P.p := by rw [hp]; field_simp; linarith [hP.alpha_lt_N]
  have hT : 0 < T := by unfold T scale; positivity
  have ha : 0 < A := by unfold A massFactor; positivity
  have hB' : 0 < B := by unfold B rowFactor; positivity
  have hD' : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (factor_pos hP (by linarith) hb hba hL).le
      (integral_nonneg fun _ => le_max_right _ _)
  have he : B*L = (2-P.p)/2/2 := by
    unfold B T rowFactor scale
    rw [Real.rpow_inv_rpow (by positivity) (sub_ne_zero.mpr hba.ne)]
    field_simp
  have he' : (2-P.p)/2/2*D = A*shortfall u v := by
    rw [hD]
    unfold factor A T
    field_simp
  have h₀ : Integrable (fun y => max (|u y|^2 - |v y|^2) 0) (lebesgue P.N) :=
    (hu.massL2_integrable.sub hv.massL2_integrable).sup (integrable_zero _ _ _)
  have hsum : (∫ y, max (|u y|^2 - |v y|^2) 0 ∂lebesgue P.N) ≤ shortfall u v := by
    have h₁ : Integrable (fun y => max (|v y|^2 - |u y|^2) 0) (lebesgue P.N) :=
      (hv.massL2_integrable.sub hu.massL2_integrable).sup (integrable_zero _ _ _)
    have heq := integral_mono (h₀.add hv.massL2_integrable) (h₁.add hu.massL2_integrable)
      (by intro y; simp only [Pi.add_apply]; grind)
    rw [integral_add' h₀ hv.massL2_integrable,integral_add' h₁ hu.massL2_integrable] at heq
    unfold massL2 at hm
    unfold shortfall
    linarith only [heq,hm]
  filter_upwards [hi,ht] with x hx hx'
  have hj : Integrable (fun y => rieszKernel P.N β (x-y)*|v y|^r) (lebesgue P.N) :=
    Integrable.of_integral_ne_zero (hl x).1.ne'
  have h₁ := h₀.const_mul A
  have h₂ := (hj.div_const (|v x|^(2-r))).const_mul (B*D)
  have h := integral_mono_ae (hx.div_const (|v x|^(2-P.p))) (h₁.add h₂) (by
    filter_upwards [hk,ht] with y hy hy'
    obtain ⟨w,h0,h1,h2,h3⟩ := hy
    exact majorize_source (P := P) (abs_pos.mpr hx'.1.ne') (abs_pos.mpr hy'.1.ne')
      hP.alpha_pos hP.alpha_lt_N hb hba hp hr hT h0 h1 h2 h3 (x-y))
  rw [integral_div,integral_add' h₁ h₂,integral_const_mul,integral_const_mul,integral_div] at h
  have h₃ := (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr hx'.1.ne') (2-r))).mpr (hl x).2
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr hx'.1.ne') (2-P.p))]
  refine h.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hsum ha.le)
    (mul_le_mul_of_nonneg_left h₃ (mul_nonneg hB'.le hD'))).trans_eq ?_
  linarith only [he',congrArg (fun b => b * D) he]

def capScale (P : Parameters) (D : ℝ) := (1+D)^(P.p⁻¹)

def clipped (P : Parameters) (u v : Profile P.N) (D : ℝ) : Profile P.N :=
  fun x => min (u x) (capScale P D * v x)

def high (P : Parameters) (u v : Profile P.N) (D : ℝ) : Set (Space P.N) :=
  {x | capScale P D * v x < u x}

theorem cap_admissible (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (D : ℝ) : AdmissibleFunction P (clipped P u v D) ∧
      NullMeasurableSet (high P u v D) (lebesgue P.N) := by
  classical
  have h : NullMeasurableSet (high P u v D) (lebesgue P.N) :=
    nullMeasurableSet_lt (hv.1.const_mul (capScale P D)).aestronglyMeasurable.aemeasurable
      hu.1.aestronglyMeasurable.aemeasurable
  have he : clipped P u v D = (high P u v D).piecewise (fun x => capScale P D * v x) u := by
    ext x
    by_cases hx : capScale P D * v x < u x
    · rw [Set.piecewise,ite_eq_left (show x ∈ high P u v D from hx)]
      exact min_eq_right hx.le
    · rw [Set.piecewise,ite_eq_right (show x ∉ high P u v D from hx)]
      exact min_eq_left (le_of_not_gt hx)
  rw [he]
  exact ⟨⟨MemLp.piecewise h ((hv.1.const_mul _).restrict _) (hu.1.restrict _),
    MemLp.piecewise h ((hv.2.const_mul _).restrict _) (hu.2.restrict _)⟩,h⟩

private theorem cap_power (hP : P.IsAdmissible) {D : ℝ} (hD : 0 < D) {y : ℝ} (hy : 0 < y) :
    y ≤ capScale P D * y ∧ (capScale P D*y)^P.p = (1+D)*y^P.p := by
  have hs : 1 ≤ capScale P D := Real.one_le_rpow (by linarith) (inv_nonneg.mpr hP.p_pos.le)
  refine ⟨le_mul_of_one_le_left hy.le hs,?_⟩
  rw [Real.mul_rpow (zero_le_one.trans hs) hy.le,capScale,Real.rpow_inv_rpow
    (by positivity) hP.p_pos.ne']

private theorem positive_source {x y p : ℝ} (hp : 0 < p) (hp' : p ≤ 2)
    (hx : 0 < x) (hy : 0 < y) :
    y^2 * max ((x/y)^p-1) 0 ≤ max (x^2-y^2) 0 := by
  rw [mul_max_of_nonneg _ _ (sq_nonneg _),mul_zero]
  rcases le_total x y with h|h
  · have hl := Real.rpow_le_one (div_pos hx hy).le ((div_le_one hy).mpr h) hp.le
    exact max_le (le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hl))
      (le_max_right _ _)) (le_max_right _ _)
  · have hh := Real.rpow_le_rpow_of_exponent_le ((one_le_div hy).mpr h) hp'
    rw [Real.rpow_two] at hh
    refine max_le_max ((mul_le_mul_of_nonneg_left (sub_le_sub_right hh 1)
      (sq_nonneg y)).trans_eq ?_) le_rfl
    rw [mul_sub,mul_one,div_pow,mul_div_cancel₀ _ (sq_pos_of_pos hy).ne']

private theorem clipped_rows (hP : P.IsAdmissible)
    (hp : P.p = ((P.N:ℝ)+P.alpha+2)/((P.N:ℝ)+1))
    (hb : 0 < β) (hba : β < P.alpha) (hr : r = ((P.N:ℝ)+β+2)/((P.N:ℝ)+1))
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) (hl : RowEstimate P v β r L) (hL : 0 < L)
    (hm : massL2 u ≤ massL2 v)
    {D : ℝ} (hD : D = factor P β L * shortfall u v) (hd : 0 < D) :
    let w := clipped P u v D
    let j := (high P u v D).indicator v
    ∀ᵐ x ∂lebesgue P.N,
      potential P w x - potential P v x ≤ (2-P.p)/2*D*|v x|^(2-P.p) ∧
      potential P j x ≤ (2-P.p)/2 * potential P v x := by
  let w := clipped P u v D
  let j := (high P u v D).indicator v
  obtain ⟨hw,hmeas⟩ := cap_admissible hu hv D
  have hj : AdmissibleFunction P j := ⟨hv.1.indicator hmeas,hv.2.indicator hmeas⟩
  have hp' : P.p < 2 := by rw [hp]; field_simp; linarith [hP.alpha_lt_N]
  have h₁ := capped_row hP hp hb hba hr hu hv ht hl hL hm
    (k := fun y => |w y|^P.p-|v y|^P.p) hD (by
      filter_upwards [hw.potential_integrable_ae hP,hv.potential_integrable_ae hP] with x hx hy
      simpa only [mul_sub,Pi.sub_def,absPow,w] using hx.sub hy) (by
      filter_upwards [hs,ht] with x hx hy
      have he := cap_power hP hd hy.1
      have hw₀ : 0 < w x := lt_min hx.1 (hy.1.trans_le he.1)
      have h₁ := Real.rpow_le_rpow hw₀.le (show w x ≤ capScale P D*v x from min_le_right _ _) hP.p_pos.le
      rw [he.2] at h₁
      have h₂ := Real.rpow_le_rpow hw₀.le (show w x ≤ u x from min_le_left _ _) hP.p_pos.le
      have h₃ := positive_source hP.p_pos hp'.le hx.1 hy.1
      rw [Real.div_rpow hx.1.le hy.1.le] at h₃
      rw [abs_of_pos hx.1,abs_of_pos hy.1,abs_of_pos hw₀]
      refine ⟨min D (max ((u x)^P.p/(v x)^P.p-1) 0),le_min hd.le (le_max_right _ _),
        min_le_left _ _,(mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)).trans h₃,?_⟩
      rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hy.1.le _)]
      refine le_min (by linarith only [h₁]) ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg hy.1.le _))
      rw [mul_sub,mul_one,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy.1 _).ne']
      exact sub_le_sub h₂ le_rfl)
  have h₂ := capped_row hP hp hb hba hr hu hv ht hl hL hm
    (k := fun y => D*|j y|^P.p) hD (by
      filter_upwards [hj.potential_integrable_ae hP] with x hx
      simp_rw [mul_left_comm (rieszKernel P.N P.alpha (x-_)) D]
      exact hx.const_mul _) (by
      filter_upwards [hs,ht] with x hx hy
      unfold j
      by_cases hm' : x ∈ high P u v D
      · rw [Set.indicator_of_mem hm',abs_of_pos hx.1,abs_of_pos hy.1]
        refine ⟨D,hd.le,le_rfl,?_,le_of_eq (mul_comm _ _)⟩
        have he := cap_power hP hd hy.1
        have h := Real.rpow_le_rpow (hy.1.trans_le he.1).le
          (show capScale P D*v x < u x from hm').le hP.p_pos.le
        rw [he.2] at h
        refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_left _ _)) (sq_nonneg _))
          (positive_source hP.p_pos hp'.le hx.1 hy.1)
        rw [Real.div_rpow hx.1.le hy.1.le,le_sub_iff_add_le,le_div_iff₀ (Real.rpow_pos_of_pos hy.1 _)]
        simpa only [add_comm D] using h
      · refine ⟨0,le_rfl,hd.le,by rw [mul_zero]; exact le_max_right _ _,?_⟩
        rw [Set.indicator_of_notMem hm',abs_zero,Real.zero_rpow hP.p_pos.ne',mul_zero,mul_zero])
  filter_upwards [h₁,h₂,ht,hw.potential_integrable_ae hP,hv.potential_integrable_ae hP]
    with x h h' hy hw' hv'
  simp_rw [mul_sub] at h
  erw [integral_sub hw' hv'] at h
  refine ⟨h,le_of_mul_le_mul_left ?_ hd⟩
  simp_rw [mul_left_comm (rieszKernel P.N P.alpha (x-_)) D] at h'
  rw [integral_const_mul] at h'
  refine h'.trans ?_
  rw [hy.2,abs_of_pos hy.1]
  linarith only [mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hp'.le))
    (Real.rpow_nonneg hy.1.le (P.q-P.p))]

/-- The margin between the linear coefficient and the row estimate. -/
def margin (P : Parameters) := (2-P.p)/P.p - (2-P.p)/2

theorem margin_pos (hP : P.IsAdmissible) (hp : P.p < 2) : 0 < margin P :=
  sub_pos.mpr (div_lt_div_of_pos_left (sub_pos.mpr hp) hP.p_pos hp)

private theorem row_difference {w j : Profile P.N} (hP : P.IsAdmissible)
    (hu : AdmissibleFunction P u) (hw : AdmissibleFunction P w) (hj : AdmissibleFunction P j) :
    let F := fun x => potential P j x * (|u x|^P.p - |w x|^P.p)
    let G := fun x => (potential P u x - potential P w x) * |j x|^P.p
    Integrable F (lebesgue P.N) ∧ Integrable G (lebesgue P.N) ∧
      (∫ x, F x ∂lebesgue P.N) = ∫ x, G x ∂lebesgue P.N := by
  obtain ⟨h₁,h₂,he⟩ := cross_identity hP hu hj
  obtain ⟨h₃,h₄,he'⟩ := cross_identity hP hw hj
  dsimp only
  unfold absPow at h₁ h₂ h₃ h₄ he he'
  simp_rw [mul_sub,sub_mul]
  refine ⟨h₁.sub h₃,h₂.sub h₄,?_⟩
  rw [integral_sub h₁ h₃,integral_sub h₂ h₄,he,he']

private theorem slope_lower (hP : P.IsAdmissible) {x : Space P.N}
    (hy : 0 < v x) (ht : potential P v x = v x^(2-P.p) + v x^(P.q-P.p)) :
    (2-P.p)/P.p * (potential P v x * |v x|^P.p) ≤
      (2-P.p)/P.p*|v x|^2 + (P.q-P.p)/P.p*|v x|^P.q := by
  rw [ht,abs_of_pos hy,add_mul,← Real.rpow_add hy,← Real.rpow_add hy,
    sub_add_cancel,sub_add_cancel,Real.rpow_two,mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sub_le_sub hP.q_gt_two.le le_rfl) hP.p_pos.le)
    (Real.rpow_nonneg hy.le _))

private theorem error_diff (hP : P.IsAdmissible) {x : Space P.N}
    (hy : 0 < v x) (ht : potential P v x = v x^(2-P.p) + v x^(P.q-P.p))
    {w : Profile P.N} (hw : |w x| ≤ |u x|) :
    (2-P.p)/P.p * (potential P v x * (|u x|^P.p - |w x|^P.p)) + linearError P w v x ≤
      linearError P u v x + (potential P u x - potential P w x) * |v x|^P.p := by
  have h₁ := Real.rpow_le_rpow (abs_nonneg _) hw hP.p_pos.le
  have h₂ := Real.rpow_pos_of_pos (abs_pos.mpr hy.ne') P.p
  have h := mul_le_mul_of_nonneg_right (slope_lower hP hy ht)
    (div_nonneg (sub_nonneg.mpr h₁) h₂.le)
  rw [mul_assoc, mul_assoc (potential P v x),mul_div_cancel₀ _ h₂.ne',sub_div (|u x|^P.p)] at h
  unfold linearError
  rw [Real.div_rpow (abs_nonneg _) (abs_nonneg _),Real.div_rpow (abs_nonneg _) (abs_nonneg _)]
  linarith only [h]

private theorem plateau_nonneg (hP : P.IsAdmissible) (hp : P.p < 2) {D : ℝ} (hd : 0 < D)
    {x : Space P.N} (hy : 0 < v x) {w : Profile P.N} (hw : w x = capScale P D*v x)
    (hr : potential P w x - potential P v x ≤ (2-P.p)/2*D*|v x|^(2-P.p)) :
    0 ≤ linearError P w v x := by
  obtain ⟨h₁,h₂⟩ := cap_power hP hd hy
  have h := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (abs_nonneg (v x)) P.p)
  rw [mul_assoc ((2-P.p)/2*D),← Real.rpow_add (abs_pos.mpr hy.ne'),sub_add_cancel,Real.rpow_two] at h
  have h₃ := Real.rpow_pos_of_pos hy P.p
  unfold linearError
  rw [hw,abs_of_pos (hy.trans_le h₁),abs_of_pos hy, Real.div_rpow (hy.trans_le h₁).le hy.le,
    h₂,mul_div_cancel_right₀ _ h₃.ne']
  rw [abs_of_pos hy] at h
  have h₄ : 0 ≤ (P.q-P.p)/P.p := div_nonneg
    (sub_nonneg.mpr (hp.trans hP.q_gt_two).le) hP.p_pos.le
  have h₅ := margin_pos hP hp
  unfold margin at h₅
  linarith only [h,mul_nonneg h₄ (mul_nonneg (Real.rpow_nonneg hy.le P.q) hd.le),
    mul_nonneg h₅.le (mul_nonneg (sq_nonneg (v x)) hd.le)]

private theorem cap_le (hP : P.IsAdmissible) (hs : Solves P u) (ht : Solves P v)
    {D : ℝ} (hd : 0 < D) :
    ∀ᵐ x ∂lebesgue P.N, |clipped P u v D x| ≤ |u x| ∧
      potential P (clipped P u v D) x ≤ potential P u x := by
  have hc : ∀ᵐ x ∂lebesgue P.N, |clipped P u v D x| ≤ |u x| := by
    filter_upwards [hs,ht] with x hx hy
    have h₁ := (cap_power hP hd hy.1).1
    rw [clipped,abs_of_pos (lt_min hx.1 (hy.1.trans_le h₁)),abs_of_pos hx.1]
    exact min_le_left _ _
  filter_upwards [hc,hs] with x hx hx'
  refine ⟨hx,?_⟩
  have hi : Integrable (fun y => rieszKernel P.N P.alpha (x-y) * absPow P.p u y)
      (lebesgue P.N) := Integrable.of_integral_ne_zero (show potential P u x ≠ 0 by
    rw [hx'.2]; have := hx'.1; positivity)
  apply integral_mono_of_nonneg (ae_of_all _ fun y =>
    mul_nonneg (rieszKernel_nonneg hP.alpha_pos hP.alpha_lt_N (x-y))
      (Real.rpow_nonneg (abs_nonneg _) _)) hi
  filter_upwards [hc] with y hy
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hy hP.p_pos.le)
    (rieszKernel_nonneg hP.alpha_pos hP.alpha_lt_N _)

private theorem clipped_pointwise (hP : P.IsAdmissible) (hp : P.p < 2)
    (hq : P.q ≤ 2*P.p) (hs : Solves P u) (ht : Solves P v)
    {D : ℝ} (hd : 0 < D)
    (hr : ∀ᵐ x ∂lebesgue P.N,
      potential P (clipped P u v D) x - potential P v x ≤ (2-P.p)/2*D*|v x|^(2-P.p) ∧
      potential P ((high P u v D).indicator v) x ≤ (2-P.p)/2 * potential P v x) :
    let w := clipped P u v D
    let j := (high P u v D).indicator v
    ∀ᵐ x ∂lebesgue P.N,
      (0 ≤ linearError P w v x ∧
       linearError P w v x ≤ linearError P u v x + (potential P u x - potential P w x)*|v x|^P.p) ∧
      margin P*(potential P v x*(|u x|^P.p-|w x|^P.p)) +
        potential P j x*(|u x|^P.p-|w x|^P.p) ≤
        linearError P u v x + (potential P u x-potential P w x)*|j x|^P.p := by
  let w := clipped P u v D
  let j := (high P u v D).indicator v
  dsimp only
  filter_upwards [ht,hr,cap_le hP hs ht hd,linearError_bounds hP hp hq hs ht] with x hy hx hw he
  have h₀ := Real.rpow_le_rpow (abs_nonneg _) hw.1 hP.p_pos.le
  have h₁ := error_diff (u := u) (w := w) hP hy.1 hy.2 hw.1
  have hv : 0 < potential P v x := by rw [hy.2]; have := hy.1; positivity
  have h₂ : linearError P w v x ≤
      linearError P u v x + (potential P u x - potential P w x)*|v x|^P.p :=
    le_trans (le_add_of_nonneg_left (mul_nonneg
      (div_nonneg (sub_nonneg.mpr hp.le) hP.p_pos.le)
      (mul_nonneg hv.le (sub_nonneg.mpr h₀)))) h₁
  by_cases h : x ∈ high P u v D
  · have h₃ : w x = capScale P D*v x := min_eq_right (le_of_lt h)
    have h₄ := plateau_nonneg hP hp hd hy.1 h₃ hx.1
    refine ⟨⟨h₄,h₂⟩,?_⟩
    have h₅ : j x = v x := Set.indicator_of_mem h _
    change margin P*(potential P v x*(|u x|^P.p-|w x|^P.p)) +
        potential P j x*(|u x|^P.p-|w x|^P.p) ≤
        linearError P u v x + (potential P u x-potential P w x)*|j x|^P.p
    rw [h₅,margin]
    have hx2 : potential P j x ≤ (2-P.p)/2 * potential P v x := hx.2
    linarith only [h₄,h₁,mul_le_mul_of_nonneg_right hx2 (sub_nonneg.mpr h₀)]
  · have h₃ : w x = u x := min_eq_left (le_of_not_gt h)
    have h₄ := mul_nonneg (sub_nonneg.mpr hw.2) (Real.rpow_nonneg (abs_nonneg (v x)) P.p)
    have h₅ : 0 ≤ linearError P w v x := by
      have h₆ := he.1
      unfold linearError at h₆ ⊢
      rw [h₃]
      linarith only [h₆,h₄]
    refine ⟨⟨h₅,h₂⟩,?_⟩
    rw [show clipped P u v D x = u x from h₃,sub_self,mul_zero,mul_zero,mul_zero,zero_add]
    exact add_nonneg he.1 (mul_nonneg (sub_nonneg.mpr hw.2) (Real.rpow_nonneg (abs_nonneg _) _))

/-- Clipping at the scale of the discrepancy costs only a fixed factor in
the integral residual, even when the full relative source is unbounded. -/
theorem clipped_error (hP : P.IsAdmissible) (hp : P.p < 2)
    (hq : P.q ≤ 2*P.p) (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) {D : ℝ} (hd : 0 < D)
    (hr : ∀ᵐ x ∂lebesgue P.N,
      potential P (clipped P u v D) x - potential P v x ≤ (2-P.p)/2*D*|v x|^(2-P.p) ∧
      potential P ((high P u v D).indicator v) x ≤ (2-P.p)/2 * potential P v x) :
    let w := clipped P u v D
    (∀ᵐ x ∂lebesgue P.N, 0 ≤ linearError P w v x) ∧
    Integrable (linearError P w v) (lebesgue P.N) ∧
    margin P * (∫ x, linearError P w v x ∂lebesgue P.N) ≤
      (1+margin P) * (∫ x, distanceSq P u v x ∂lebesgue P.N) := by
  let w := clipped P u v D
  let j := (high P u v D).indicator v
  obtain ⟨hw,hA⟩ := cap_admissible hu hv D
  have hj : AdmissibleFunction P j := ⟨hv.1.indicator hA,hv.2.indicator hA⟩
  obtain ⟨hF,hG,hFG⟩ := row_difference hP hu hw hv
  obtain ⟨hH,hJ,hHJ⟩ := row_difference hP hu hw hj
  obtain ⟨hU,hU'⟩ := linearError_integral hP hp hq hu hv hs ht
  have h := clipped_pointwise hP hp hq hs ht hd hr
  have h₀ : ∀ᵐ x ∂lebesgue P.N, 0 ≤ linearError P w v x := h.mono fun _ hx => hx.1.1
  have hW := (hU.add hG).mono' (linearError_meas hw hv) (by
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg hx.1.1]
    exact hx.1.2)
  refine ⟨h₀,hW,?_⟩
  have h₁ := integral_mono_ae hW (hU.add hG) (h.mono fun _ hx => hx.1.2)
  have h₂ := integral_mono_ae ((hF.const_mul (margin P)).add hH) (hU.add hJ)
    (h.mono fun _ hx => hx.2)
  rw [integral_add' hU hG] at h₁
  rw [integral_add' (hF.const_mul _) hH,integral_const_mul,integral_add' hU hJ,hFG,hHJ] at h₂
  have h₃ := (integral_mono hU hU.abs (fun x => le_abs_self _)).trans hU'
  have h₄ := (margin_pos hP hp).le
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ h₄,mul_le_mul_of_nonneg_left h₃ h₄]

/-! ### A bounded test for the linearized integral equation -/

/-- The Jacobi operator applied to a relative perturbation of the density,
with the output multiplied by |v|^p. -/
def jacobi (P : Parameters) (v f : Profile P.N) : Profile P.N :=
  fun x => ((2-P.p)/P.p*|v x|^2 + (P.q-P.p)/P.p*|v x|^P.q) * f x -
    |v x|^P.p * (∫ y, rieszKernel P.N P.alpha (x-y) * (|v y|^P.p * f y) ∂lebesgue P.N)

def direction (P : Parameters) (u v : Profile P.N) (D : ℝ) : Profile P.N :=
  fun x => ((|clipped P u v D x| / |v x|)^P.p - 1) / D

private theorem direction_meas (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (D : ℝ) : AEStronglyMeasurable (direction P u v D) (lebesgue P.N) := by
  have hw := (cap_admissible hu hv D).1.1.aestronglyMeasurable.aemeasurable.abs
  have hm := hv.1.aestronglyMeasurable.aemeasurable.abs
  exact ((((hw.div hm).pow_const P.p).sub aemeasurable_const).div_const D).aestronglyMeasurable

theorem jacobi_direction (hP : P.IsAdmissible) (hu : AdmissibleFunction P u)
    (hv : AdmissibleFunction P v) (ht : Solves P v) (D : ℝ) :
    jacobi P v (direction P u v D) =ᵐ[lebesgue P.N]
      fun x => linearError P (clipped P u v D) v x / D := by
  let w := clipped P u v D
  have hw := (cap_admissible hu hv D).1
  filter_upwards [hw.potential_integrable_ae hP,hv.potential_integrable_ae hP] with x hx hy
  have he : (∫ y, rieszKernel P.N P.alpha (x-y) *
      (|v y|^P.p*direction P u v D y) ∂lebesgue P.N) =
      (potential P w x - potential P v x)/D := by
    unfold w potential
    rw [← integral_sub hx hy,← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [ht] with y hy'
    simp only [absPow,direction]
    rw [Real.div_rpow (abs_nonneg _) (abs_nonneg _),← mul_div_assoc,← mul_div_assoc,
      mul_sub (|v y|^P.p),mul_one,mul_div_cancel₀ _ (Real.rpow_pos_of_pos (abs_pos.mpr hy'.1.ne') _).ne',
      mul_sub]
  unfold jacobi linearError
  rw [he]
  unfold direction w
  ring

private theorem direction_scalar {x y w D : ℝ} (hP : P.IsAdmissible)
    (hp : P.p < 2) (hx : 0 < x) (hy : 0 < y)
    (hw : w = min x (capScale P D*y)) (hD : 0 < D) (h : deficit x y ≤ D) :
    let z := ((w/y)^P.p-1)/D
    |z| ≤ 1 ∧ max (y^2-x^2) 0 ≤ 2*D*(y^2*|z|) := by
  dsimp only
  obtain ⟨hc,hc'⟩ := cap_power hP hD hy
  have h₀ : 0 < w := by rw [hw]; exact lt_min hx (hy.trans_le hc)
  have h₁ := Real.rpow_le_rpow h₀.le (show w ≤ capScale P D*y by rw [hw]; exact min_le_right _ _)
    hP.p_pos.le
  rw [hc'] at h₁
  have h₂ : (w/y)^P.p ≤ 1+D := by
    rw [Real.div_rpow h₀.le hy.le,div_le_iff₀ (Real.rpow_pos_of_pos hy _)]
    exact h₁
  rw [abs_div,abs_of_pos hD,div_le_one hD]
  refine ⟨abs_le.mpr ⟨?_,by linarith only [h₂]⟩,?_⟩
  · rcases le_total x y with hxy|hyx
    · rw [hw,min_eq_left (hxy.trans hc)]
      have h₃ := Real.rpow_le_rpow_of_exponent_ge (div_pos hx hy) ((div_le_one hy).mpr hxy) hp.le
      rw [Real.rpow_two] at h₃
      linarith only [h₃,(show 1-(x/y)^2 ≤ D from (le_max_left _ _).trans h)]
    · have hl : y ≤ w := by rw [hw]; exact le_min hyx hc
      linarith only [Real.one_le_rpow ((one_le_div hy).mpr hl) hP.p_pos.le,hD]
  · rw [show 2*D*(y^2*(|(w/y)^P.p-1|/D)) = 2*y^2*|(w/y)^P.p-1| by field_simp]
    rcases le_total x y with hxy|hyx
    · rw [hw,min_eq_left (hxy.trans hc),max_eq_left
        (sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxy 2))]
      have h₃ := Real.rpow_le_rpow_of_exponent_ge (div_pos hx hy)
        ((div_le_one hy).mpr hxy) hP.p_gt_one.le
      rw [Real.rpow_one] at h₃
      have h₄ : 1-x/y ≤ |(x/y)^P.p-1| := by
        linarith only [h₃,neg_le_abs ((x/y)^P.p-1)]
      have h₅ := mul_le_mul_of_nonneg_left h₄ (sq_nonneg y)
      rw [mul_sub,mul_one,show y^2*(x/y)=y*x by field_simp] at h₅
      linarith only [h₅,sq_nonneg (y-x)]
    · rw [max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hy.le hyx 2))]
      positivity

theorem direction_mass (hP : P.IsAdmissible) (hp : P.p < 2)
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) {C : ℝ} (hC : 0 < C)
    (hd : BoundedDeficit u v (C*shortfall u v)) (hS : 0 < shortfall u v) :
    let f := direction P u v (C*shortfall u v)
    (∀ᵐ x ∂lebesgue P.N, |f x| ≤ 1) ∧
    1 ≤ 2*C*(∫ x, |v x|^2 * |f x| ∂lebesgue P.N) := by
  let D := C*shortfall u v
  let f := direction P u v D
  have hD := mul_pos hC hS
  have h : ∀ᵐ x ∂lebesgue P.N, |f x| ≤ 1 ∧
      max (|v x|^2-|u x|^2) 0 ≤ 2*D*(|v x|^2*|f x|) := by
    filter_upwards [hs,ht,hd] with x hx hy hh
    refine direction_scalar (w := |clipped P u v D x|) hP hp (abs_pos.mpr hx.1.ne')
      (abs_pos.mpr hy.1.ne') ?_ hD hh
    have h₀ := hy.1.trans_le (cap_power hP hD hy.1).1
    rw [clipped,abs_of_pos (lt_min hx.1 h₀),abs_of_pos hx.1,abs_of_pos hy.1]
  refine ⟨h.mono fun _ hx => hx.1,?_⟩
  have hi : Integrable (fun x => |v x|^2 * |f x|) (lebesgue P.N) := by
    have hmeas := (hv.1.aestronglyMeasurable.aemeasurable.abs.pow_const (2:ℕ)).mul
      (direction_meas hu hv D).aemeasurable.abs
    refine hv.massL2_integrable.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    exact mul_le_of_le_one_right (sq_nonneg _) hx.1
  have hj : Integrable (fun x => max (|v x|^2-|u x|^2) 0) (lebesgue P.N) :=
    (hv.massL2_integrable.sub hu.massL2_integrable).sup (integrable_zero _ _ _)
  have h₁ : shortfall u v ≤ 2*D*(∫ x, |v x|^2*|f x| ∂lebesgue P.N) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hj (hi.const_mul _) (h.mono fun _ hx => hx.2)
  apply le_of_mul_le_mul_left _ hS
  unfold f D at h₁
  linarith only [h₁]

def errorFactor (P : Parameters) := 5*(1+margin P)/(2*gapFactor P*margin P)

theorem errorFactor_pos (hP : P.IsAdmissible) (hp : P.p < 2) (hq : P.q < 2*P.p) :
    0 < errorFactor P := by
  have hm := margin_pos hP hp
  have hg := gapFactor_pos hP hp hq
  unfold errorFactor
  positivity

/-- A normalized relative perturbation with small, nonnegative linearized
residual. Its weighted mass stays bounded away from zero as S decreases. -/
def BoundedMode (P : Parameters) (v f : Profile P.N) (C S : ℝ) : Prop :=
  AEStronglyMeasurable f (lebesgue P.N) ∧ (∀ᵐ x ∂lebesgue P.N, |f x| ≤ 1) ∧
  1 ≤ 2*C*(∫ x, |v x|^2 * |f x| ∂lebesgue P.N) ∧
  Integrable (jacobi P v f) (lebesgue P.N) ∧ (∀ᵐ x ∂lebesgue P.N, 0 ≤ jacobi P v f x) ∧
  (∫ x, jacobi P v f x ∂lebesgue P.N) ≤ errorFactor P*S

private theorem error_algebra {e m g S C d : ℝ} (hm : 0 < m) (hg : 0 < g) (hs : 0 < S)
    (hc : 0 < C) (he : m*e ≤ (1+m)*d) (hd : 2*g*d ≤ 5*C*S^2) :
    e/(C*S) ≤ 5*(1+m)/(2*g*m)*S := by
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (mul_pos hc hs) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he hg.le,
    mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+m by positivity)]

theorem bounded_direction (hP : P.IsAdmissible)
    (hp : P.p = ((P.N:ℝ)+P.alpha+2)/((P.N:ℝ)+1)) (hq : P.q < 2*P.p)
    (hb : 0 < β) (hba : β < P.alpha) (hr : r = ((P.N:ℝ)+β+2)/((P.N:ℝ)+1))
    (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hs : Solves P u) (ht : Solves P v) (hl : RowEstimate P v β r L) (hL : 0 < L)
    (hcap : ∀ x, coeff P.p 2 + coeff P.p P.q * |v x|^(P.q-2) ≤ 1)
    {C : ℝ} (he : C = factor P β L) (hd : BoundedDeficit u v (C*shortfall u v))
    (hm : massL2 u ≤ massL2 v) (hm' : momentSum P u ≤ momentSum P v)
    (hS : 0 < shortfall u v) :
    let S := shortfall u v
    2*gapFactor P*(∫ x, distanceSq P u v x ∂lebesgue P.N) ≤ 5*C*S^2 ∧
    BoundedMode P v (direction P u v (C*S)) C S := by
  subst C
  let C := factor P β L
  let D := C*shortfall u v
  have hp' : P.p < 2 := by rw [hp]; field_simp; linarith [hP.alpha_lt_N]
  have hC := factor_pos hP hp' hb hba hL
  have hD := mul_pos hC hS
  have h₂ := two_sided hP hp' hq.le hu hv hs ht hcap hC hd hm' hS
  have hr' := clipped_rows hP hp hb hba hr hu hv hs ht hl hL hm rfl hD
  obtain ⟨hw,hi,he⟩ := clipped_error hP hp' hq.le hu hv hs ht hD hr'
  obtain ⟨h₀,h₁⟩ := direction_mass hP hp' hu hv hs ht hC hd hS
  have hj := jacobi_direction hP hu hv ht D
  refine ⟨h₂,direction_meas hu hv D,h₀,h₁,(hi.div_const D).congr hj.symm,?_,?_⟩
  · filter_upwards [hj,hw] with x hx hx'
    exact (div_nonneg hx' hD.le).trans hx.ge
  · rw [integral_congr_ae hj,integral_div]
    exact error_algebra (margin_pos hP hp') (gapFactor_pos hP hp' hq) hS hC he h₂

end TfcTf000.PotentialComparison
