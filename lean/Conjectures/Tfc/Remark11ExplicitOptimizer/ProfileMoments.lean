import Conjectures.Tfc.Remark11NewtonEndpoint
import Conjectures.Tfc.Remark11StationaryIdentification
import Conjectures.Tfc.Remark11ExplicitOptimizer.RadialComparison
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Profiles and moment comparison for Remark 1.1

At equal second and q-th moments, a single bounded radial function detects
the full one-sided squared-mass difference from the explicit profile.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace TfcOptimizer

abbrev X (N : ℕ) := EuclideanSpace ℝ (Fin N)
abbrev Profile (N : ℕ) := X N → ℝ

variable {N : ℕ}

def p (N : ℕ) (α : ℝ) := ((N : ℝ) + α + 2) / (N + 1 : ℝ)
def q (N : ℕ) := 2 * ((N : ℝ) + 2) / (N + 1 : ℝ)
def theta (N : ℕ) (α : ℝ) :=
  (((N : ℝ) + α) * q N - 2*N*p N α) / (N * p N α * (q N - 2))

def kernel (α : ℝ) (z : X N) :=
  if z = 0 then (0 : ℝ) else
    Real.Gamma (((N : ℝ)-α)/2) / (Real.pi^((N : ℝ)/2) * (2:ℝ)^α * Real.Gamma (α/2)) *
      ‖z‖^(α-(N : ℝ))

def potential (α : ℝ) (w : Profile N) (x : X N) :=
  ∫ y : X N, kernel α (x-y) * |w y|^(p N α)

def mass (w : Profile N) := ∫ x, |w x|^(2:ℕ)
def localTerm (w : Profile N) := ∫ x, |w x|^(q N)
def interaction (α : ℝ) (w : Profile N) := ∫ x, potential α w x * |w x|^(p N α)

def rawQ (α : ℝ) (w : Profile N) :=
  interaction α w / ((mass w)^(p N α * theta N α) *
    (localTerm w)^(2 * p N α * (1 - theta N α) / q N))

def Q (α : ℝ) (w : Profile N) :=
  interaction α w / ((mass w)^(2 * α / N) * (localTerm w)^(((N:ℝ) - α) / N))

def admissible (w : Profile N) : Prop :=
  MemLp w 2 volume ∧ MemLp w (ENNReal.ofReal (q N)) volume ∧
    ¬ (w =ᵐ[volume] (fun _ => 0))

def bubble (N : ℕ) (x : X N) : ℝ :=
  (1 + ‖x‖^(2:ℕ))^(-((N:ℝ)+1)/2)

def bound (N : ℕ) (α : ℝ) : ℝ :=
  let n : ℝ := N
  n*(n+α+2) / (Real.pi^(α/2) * (2:ℝ)^(α+1) * (n+2)) *
    (Real.Gamma ((n-α)/2) / Real.Gamma ((n+α)/2+1)) *
    ((n+2)/(2*(n+1)) * (Real.Gamma (n+1) / Real.Gamma (n/2+1)))^(α/n)

def optimal (N : ℕ) (α : ℝ) : Prop :=
  ∀ w : Profile N, admissible w → Q α w ≤ Q α (bubble N)

theorem exponents (hN : 0 < N) {α : ℝ} (ha : 0 < α) :
    p N α * theta N α = 2 * α / N ∧
    2 * p N α * (1 - theta N α) / q N = ((N:ℝ) - α) / N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hq : q N - 2 = 2 / ((N:ℝ)+1) := by unfold q; field_simp; ring
  have hθ : theta N α = (2 * α * ((N:ℝ) + 1)) / (N * ((N:ℝ) + α + 2)) := by
    unfold theta
    rw [hq]
    unfold p q
    field_simp
    ring
  rw [hθ]
  unfold p q
  constructor <;> field_simp
  ring

theorem rawQ_eq (hN : 0 < N) {α : ℝ} (ha : 0 < α) (w : Profile N) :
    rawQ α w = Q α w := by
  unfold rawQ Q
  rw [(exponents hN ha).1, (exponents hN ha).2]

theorem explicit_value (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    admissible (bubble N) ∧ rawQ α (bubble N) = bound N α := by
  rw [rawQ_eq hN ha]
  have h := Conjectures.Tfc.Remark11NewtonEndpoint N hN
  exact ⟨h.2.1, h.1 α ha han⟩

theorem newton (h : 2 < N)
    (hopt : ∀ α : ℝ, 0 < α → α < 2 → optimal N α) : optimal N 2 :=
  (Conjectures.Tfc.Remark11NewtonEndpoint N (by omega)).2.2 h hopt

def stationary (α : ℝ) (u : Profile N) : Prop :=
  ∀ᵐ x ∂volume, 0 < u x ∧
    potential α u x = u x ^ (2 - p N α) + u x ^ (q N - p N α)

def rescale (a b : ℝ) (u : Profile N) : Profile N := fun x => a * u (b • x)

theorem scaled_bubble (hN : 0 < N) {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ admissible (rescale a b (bubble N)) ∧
      stationary α (rescale a b (bubble N)) := by
  obtain ⟨a,b,ha',hb',_,_,h2,hq,hpos,_,heq,_⟩ :=
    (Conjectures.Tfc.Remark11ExplicitStationary N α hN ha han).2
  refine ⟨a,b,ha',hb',⟨h2,hq,?_⟩,Eventually.of_forall (fun x => ⟨hpos x,heq x⟩)⟩
  intro hz
  obtain ⟨x,hx⟩ := hz.exists
  exact (hpos x).ne' hx

theorem q_pos (N : ℕ) : 0 < q N := by unfold q; positivity

def params (N : ℕ) (α : ℝ) : TfcTf000.Parameters := ⟨N, α, p N α, q N⟩

theorem q_gt_two (N : ℕ) : 2 < q N := by
  unfold q
  field_simp
  linarith

theorem moment_integrable {u : Profile N} (hu : admissible u) :
    Integrable (fun x => |u x| ^ q N) volume :=
  TfcTf000.AdmissibleFunction.localLq_integrable (params := params N 1)
    (u := u) ⟨hu.1,hu.2.1⟩ (q_pos N)

theorem bubble_sq (x : X N) :
    |bubble N x| ^ 2 = (1+‖x‖^2)^(-((N:ℝ)+1)) := by
  unfold bubble
  rw [sq_abs,← Real.rpow_two,← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem mass_integrable {u : Profile N} (hu : admissible u) :
    Integrable (fun x => |u x| ^ (2:ℕ)) volume := by
  simpa only [Real.norm_eq_abs] using hu.1.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)

theorem bubble_height {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : X N) :
    |rescale a b (bubble N) x|^(q N - 2) =
      a^(q N - 2) / (1+(b*‖x‖)^2) := by
  have he : (-((N:ℝ)+1)/2)*(q N - 2) = -1 := by unfold q; field_simp; ring
  simp only [rescale,bubble,norm_smul,Real.norm_eq_abs,abs_of_pos hb,
    abs_of_pos (by positivity : 0 < a * (1+(b*‖x‖)^2)^(-((N:ℝ)+1)/2))]
  rw [Real.mul_rpow ha.le (by positivity),← Real.rpow_mul (by positivity),he,Real.rpow_neg_one,
    div_eq_mul_inv]

open TfcTf000.PotentialComparison TfcTf000.GroundVariation

theorem moment_rescale (w : Profile N) (s : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x, |rescale a b w x| ^ s) =
      a ^ s * b ^ (-(N:ℝ)) * ∫ x, |w x| ^ s := by
  simp only [rescale, abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg _)]
  rw [integral_const_mul, integral_dilate (fun x => |w x| ^ s) hb, mul_assoc]

private theorem moment_pos {s : ℝ} (hs : 0 < s) {w : Profile N}
    (hw : MemLp w (ENNReal.ofReal s) volume) (hn : ¬ w =ᵐ[volume] fun _ => 0) :
    0 < ∫ x, |w x| ^ s := by
  have hi : Integrable (fun x => |w x| ^ s) volume := by
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hs.le] using
      hw.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hp (x : X N) : 0 ≤ |w x| ^ s := Real.rpow_nonneg (abs_nonneg _) _
  refine lt_of_le_of_ne (integral_nonneg hp) ?_
  intro he
  apply hn
  filter_upwards [(integral_eq_zero_iff_of_nonneg hp hi).mp he.symm] with x hx
  simpa [Real.rpow_eq_zero (abs_nonneg _) hs.ne'] using hx

/-- Neither moment can vanish on the real comparison class. -/
theorem positive_moments {w : Profile N} (hw : admissible w) :
    0 < mass w ∧ 0 < localTerm w := by
  refine ⟨?_,moment_pos (q_pos N) hw.2.1 hw.2.2⟩
  simpa only [Real.rpow_two,mass] using
    moment_pos (w := w) (s := 2) two_pos (by simpa using hw.1) hw.2.2

def centered (w : Profile N) : Prop :=
  ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ f r) ∧
    ∀ᵐ x ∂volume, w x = f ‖x‖

theorem centered.rescale {w : Profile N} (hw : centered w)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : centered (TfcOptimizer.rescale a b w) := by
  obtain ⟨f,hf,hn,he⟩ := hw
  refine ⟨fun r => a * f (b*r),?_,fun r hr => mul_nonneg ha.le (hn _ (mul_pos hb hr)),?_⟩
  · exact fun x hx y hy h => mul_le_mul_of_nonneg_left
      (hf (mul_pos hb hx) (mul_pos hb hy) (mul_le_mul_of_nonneg_left h hb.le)) ha.le
  · filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (X N)) hb.ne').ae he]
      with x hx
    change a * w (b • x) = a * f (b*‖x‖)
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hb] using congrArg (a * ·) hx

theorem bubble_centered (N : ℕ) : centered (bubble N) := by
  refine ⟨fun r => (1+r^2)^(-((N:ℝ)+1)/2),?_,fun r _ => by positivity,EventuallyEq.rfl⟩
  intro x hx y _ h
  have he : 0 < x := hx
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add le_rfl (pow_le_pow_left₀ he.le h _)) (by
      have : 0 ≤ (N:ℝ) := by positivity
      linarith)

theorem memLp_rescale {w : Profile N} {s : ℝ≥0∞} (hw : MemLp w s volume)
    (a : ℝ) {b : ℝ} (hb : 0 < b) : MemLp (rescale a b w) s volume := by
  have hm : MemLp w s (Measure.map (fun x : X N => b • x) volume) := by
    rw [Measure.map_addHaar_smul _ hb.ne']
    exact hw.smul_measure ENNReal.ofReal_ne_top
  exact (hm.comp_of_map (by fun_prop)).const_mul a

def axialMoment (b : ℝ) (u : Profile N) := ∫ x, |u x|^2 * pole N b x

theorem scaled_sq {a b : ℝ} (hb : 0 < b) (x : X N) :
    |rescale a b (bubble N) x|^2 = a^2 * radialPower N b ((N:ℝ)+1) x := by
  simp only [rescale,abs_mul,mul_pow,sq_abs a,bubble_sq,norm_smul,
    Real.norm_eq_abs,abs_of_pos hb,radialPower]

private theorem tangent_q {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y^(q N-2)*(x-y)^2 ≤
      ((N:ℝ)+1)*(x^(q N)-y^(q N))+((N:ℝ)+2)*y^(q N-2)*(y^2-x^2) := by
  have ht := one_add_mul_self_le_rpow_one_add
    (by linarith [div_nonneg hx hy.le] : -1 ≤ x/y-1) (by linarith [q_gt_two N] : 1 ≤ q N-1)
  rw [show 1+(x/y-1)=x/y by ring,Real.div_rpow hx hy.le] at ht
  have hd := (le_div_iff₀ (Real.rpow_pos_of_pos hy (q N-1))).mp ht
  have h := mul_le_mul_of_nonneg_left hd hx
  rw [show x*x^(q N-1) = x^(q N) by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add_of_nonneg hx (by norm_num : (0:ℝ) ≤ 1)
      (by linarith [q_gt_two N] : 0 ≤ q N-1),show 1+(q N-1) = q N by ring],
    show y^(q N-1) = y^(q N-2)*y by
      nth_rw 3 [← Real.rpow_one y]
      rw [← Real.rpow_add hy]; ring_nf] at h
  rw [show y^(q N) = y^(q N-2)*y^2 by
    rw [← Real.rpow_two,← Real.rpow_add hy]; ring_nf]
  rw [show q N - 1 = ((N:ℝ)+3)/((N:ℝ)+1) by unfold q; field_simp; ring] at h
  field_simp at h
  linarith only [h]

private theorem reciprocal_weight (hN : 0 < N) {a b : ℝ} (hb : 0 < b) :
    let v := rescale a b (bubble N)
    let W := fun x => |v x|^2/(1+pole N b x)
    Integrable W volume ∧ (∫ x, W x) = mass v := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hi : Integrable (radialPower N b (N:ℝ)) volume := by
    have ht := integrable_rpow_neg_one_add_norm_sq (E := X N) (μ := volume) (r := 2*(N:ℝ))
      (by rw [finrank_euclideanSpace_fin]; linarith)
    rw [show -(2*(N:ℝ))/2 = -(N:ℝ) by ring] at ht
    refine (ht.comp_smul hb.ne').congr (ae_of_all _ fun x => ?_)
    simp only [radialPower,norm_smul,Real.norm_eq_abs,abs_of_pos hb]
  obtain ⟨_,hm⟩ := dilation_moment (show 1 ≤ (N:ℝ) by exact_mod_cast hN) hi
  have he (x : X N) : |rescale a b (bubble N) x|^2/(1+pole N b x) =
      a^2/2 * radialPower N b (N:ℝ) x := by
    rw [scaled_sq hb,pole,radialPower,radialPower,show -((N:ℝ)+1) = -(N:ℝ)-1 by ring,
      Real.rpow_sub (by positivity) _ 1,Real.rpow_one]
    field_simp
    ring
  dsimp only
  simp_rw [he]
  refine ⟨hi.const_mul _,?_⟩
  unfold mass
  simp_rw [scaled_sq hb]
  rw [integral_const_mul,integral_const_mul]
  apply mul_left_cancel₀ hn.ne'
  linear_combination -a^2/2 * hm

private theorem short_point {x y L h t : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hL : 0 < L) (hh : 0 < h) (he : y^(q N-2) = L*h) (ht : 0 ≤ t) :
    t * max (y^2-x^2) 0 ≤ ((N:ℝ)+1)/L*(x^(q N)-y^(q N)) +
      ((N:ℝ)+2)*(y^2*h-x^2*h) + t^2*(y^2/h) := by
  have hs : t * max (y^2-x^2) 0 ≤ h*(x-y)^2+t^2*(y^2/h) := by
    rcases le_total (y^2-x^2) 0 with h₀|h₀
    · rw [max_eq_right h₀,mul_zero]
      positivity
    rw [max_eq_left h₀]
    field_simp
    nlinarith only [sq_nonneg (h*(x-y)+t*y),mul_nonneg (mul_nonneg ht hh.le) (sq_nonneg (x-y))]
  refine hs.trans (add_le_add_left ?_ _)
  have hc := tangent_q (N := N) hx hy
  rw [he] at hc
  field_simp
  linarith only [hc]

theorem short_integrable {u v : Profile N} (hu : admissible u) (hv : admissible v) :
    Integrable (fun x => max (|v x|^2-|u x|^2) 0) volume :=
  ((mass_integrable hv).sub (mass_integrable hu)).pos_part

private theorem height_integral {b : ℝ} {u : Profile N} (hu : admissible u) :
    let f := fun x => |u x|^2*(1+pole N b x)
    Integrable f volume ∧ (∫ x, f x) = mass u + axialMoment b u := by
  have ht : Integrable (fun x => |u x|^2*pole N b x) volume := by
    refine (mass_integrable hu).mul_bdd (c := 1) ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold pole
      fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs]
      exact pole_bound b x
  dsimp only
  simp_rw [mul_add,mul_one]
  exact ⟨(mass_integrable hu).add ht,integral_add (mass_integrable hu) ht⟩

/-- The comparison is a scalar test against the bounded stereographic
coordinate. The two moment equalities cancel the affine terms. -/
theorem matched_axial (hN : 0 < N) {u : Profile N} (hu : admissible u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : admissible (rescale a b (bubble N)))
    (hm : mass u = mass (rescale a b (bubble N)))
    (hl : localTerm u = localTerm (rescale a b (bubble N)))
    {t : ℝ} (ht : 0 ≤ t) :
    t * shortfall u (rescale a b (bubble N)) ≤
      ((N:ℝ)+2)*(meanPole N * mass u - axialMoment b u) + t^2 * mass u := by
  let v := rescale a b (bubble N)
  let L := a^(q N-2)/2
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨h₁,r₁⟩ := height_integral (b := b) hu
  obtain ⟨h₂,r₂⟩ := height_integral (b := b) hv
  obtain ⟨h₃,r₃⟩ := reciprocal_weight (a := a) hN hb
  have hp : axialMoment b v = meanPole N * mass v :=
    (pole_moments (sq_pos_of_pos ha) (mass_integrable hv) (scaled_sq hb)).1
  have hi := ((moment_integrable hu).sub (moment_integrable hv)).const_mul (((N:ℝ)+1)/L)
  have hj := (h₂.sub h₁).const_mul ((N:ℝ)+2)
  have hk := h₃.const_mul (t^2)
  have hz := integral_mono ((short_integrable hu hv).const_mul t) ((hi.add hj).add hk) (by
    intro x
    have hy : 0 < |v x| := abs_pos.mpr (show 0 < v x by unfold v rescale bubble; positivity).ne'
    have hh : 0 < 1+pole N b x := by rw [pole,add_sub_cancel]; positivity
    have he : |v x|^(q N-2) = L*(1+pole N b x) := by
      rw [show v = rescale a b (bubble N) from rfl,bubble_height ha hb,pole,add_sub_cancel]
      unfold L
      ring
    exact short_point (abs_nonneg _) hy hL hh he ht)
  rw [integral_add' (hi.add hj) hk,integral_add' hi hj,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul,integral_sub' (moment_integrable hu) (moment_integrable hv),
    integral_sub' h₂ h₁,r₁,r₂,r₃] at hz
  change t * shortfall u v ≤ ((N:ℝ)+1)/L*(localTerm u-localTerm v) +
    ((N:ℝ)+2)*(mass v+axialMoment b v-(mass u+axialMoment b u))+t^2*mass v at hz
  rw [hp,← show mass u = mass v from hm,← show localTerm u = localTerm v from hl] at hz
  linarith only [hz]

theorem compressed_shortfall {u : Profile N} {a b s : ℝ} (hu : admissible u)
    (hb : 0 < b) (hs : 1 < s)
    (hv : admissible (rescale a b (bubble N))) (hw : admissible (rescale a (b*s) (bubble N))) :
    let v := rescale a b (bubble N)
    let w := rescale a (b*s) (bubble N)
    shortfall u v ≤ shortfall u w + (mass v - mass w) := by
  let v := rescale a b (bubble N)
  let w := rescale a (b*s) (bubble N)
  have hm (x : X N) : |w x|^2 ≤ |v x|^2 := by
    unfold v w
    rw [scaled_sq hb,scaled_sq (mul_pos hb (zero_lt_one.trans hs))]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold radialPower
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have h : b ≤ b*s := le_mul_of_one_le_right hb.le hs.le
    gcongr
  have hi := integral_mono (short_integrable hu hv)
    ((short_integrable hu hw).add ((mass_integrable hv).sub (mass_integrable hw))) (by
      intro x
      change max (|v x|^2-|u x|^2) 0 ≤ max (|w x|^2-|u x|^2) 0 + (|v x|^2-|w x|^2)
      exact max_le (by linarith only [le_max_left (|w x|^2-|u x|^2) 0])
        (add_nonneg (le_max_right _ _) (sub_nonneg.mpr (hm x))))
  rw [integral_add' (short_integrable hu hw) ((mass_integrable hv).sub (mass_integrable hw)),
      integral_sub' (mass_integrable hv) (mass_integrable hw)] at hi
  exact hi

def compressionCost (N : ℕ) (α : ℝ) :=
  1 + 2*((N:ℝ)*((N:ℝ)+2)-α)/(α*((N:ℝ)+α))

theorem cost_pos {α : ℝ} (ha : 0 < α) (han : α < (N:ℝ)) :
    0 < compressionCost N α := by
  have hn := ha.trans han
  have h : 0 < (N:ℝ)*((N:ℝ)+2)-α := by nlinarith
  unfold compressionCost
  positivity

/-- The mass lost when the reference profile is compressed is controlled
by the matched shortfall through the second variation estimate. -/
theorem keep_separation {α s M m S δ : ℝ} (ha : 0 < α) (han : α < (N:ℝ))
    (hs : 1 < s) (hm : 0 < m) (hM : m < M) (he : s^(N:ℝ) = M/m)
    (hδ : δ ≤ S + (M-m)) (hS : 0 ≤ S)
    (hi : (N:ℝ)*((N:ℝ)+α)*(1-(s⁻¹)^α)*m ≤ 2*((N:ℝ)*((N:ℝ)+2)-α)*S) :
    δ/(M*compressionCost N α)*m ≤ S := by
  have hn := ha.trans han
  have hM' := hm.trans hM
  have hs' := zero_lt_one.trans hs
  have hc := cost_pos ha han
  have ht := one_add_mul_self_le_rpow_one_add
    (by linarith [Real.rpow_nonneg (inv_pos.mpr hs').le α] : -1 ≤ (s⁻¹)^α-1)
    ((one_le_div ha).mpr han.le)
  rw [show 1+((s⁻¹)^α-1) = (s⁻¹)^α by ring,← Real.rpow_mul (inv_pos.mpr hs').le,
    mul_div_cancel₀ _ ha.ne',Real.inv_rpow hs'.le (N:ℝ),he,inv_div] at ht
  have hd : (M-m) ≤ (N:ℝ)/α*(1-(s⁻¹)^α)*M := by
    linarith only [(le_div_iff₀ hM').mp ht]
  have h : (M-m)*m ≤ (compressionCost N α-1)*M*S := by
    refine (mul_le_mul_of_nonneg_right hd hm.le).trans ?_
    unfold compressionCost
    field_simp
    simp only [one_div]
    linarith only [hi]
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos hM' hc)]
  linarith only [h,mul_le_mul_of_nonneg_right hδ hm.le,mul_le_mul_of_nonneg_left hM.le hS]

theorem axial_gap (hN : 0 < N) {u : Profile N} (hu : admissible u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : admissible (rescale a b (bubble N)))
    (hm : mass u = mass (rescale a b (bubble N)))
    (hl : localTerm u = localTerm (rescale a b (bubble N)))
    {ε : ℝ} (he : 0 < ε) (hs : ε * mass u ≤ shortfall u (rescale a b (bubble N))) :
    axialMoment b u ≤ (meanPole N - ε^2/(4*((N:ℝ)+2))) * mass u := by
  have h := matched_axial hN hu ha hb hv hm hl (half_pos he).le
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_left hs he.le]

/-! ### Finite testing by centered balls -/

private def slice (N : ℕ) (b : ℝ) (k j : ℕ) :=
  {x : X N | (j:ℝ) < (k:ℝ)/(1+(b*‖x‖)^2)}

private theorem slice_meas (N : ℕ) (b : ℝ) (k j : ℕ) : MeasurableSet (slice N b k j) :=
  measurableSet_lt measurable_const (by fun_prop)

private theorem count_slice (b : ℝ) (k : ℕ) (x : X N) (f : Profile N) :
    (∑ j ∈ Finset.range k, (slice N b k j).indicator f x) =
      (⌈(k:ℝ)/(1+(b*‖x‖)^2)⌉₊ : ℝ)*f x := by
  classical
  let y := (k:ℝ)/(1+(b*‖x‖)^2)
  have h : ⌈y⌉₊ ≤ k := Nat.ceil_le.mpr
    (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
  have he : (Finset.range k).filter (fun j : ℕ => (j:ℝ) < y) = Finset.range ⌈y⌉₊ := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,← Nat.lt_ceil]
    exact and_iff_right_of_imp (fun hj => hj.trans_le h)
  have hi (j : ℕ) : (slice N b k j).indicator f x = if (j:ℝ) < y then f x else 0 := by
    by_cases hj : (j:ℝ) < y
    · rw [Set.indicator_of_mem (show x ∈ slice N b k j from hj),ite_eq_left hj]
    · rw [Set.indicator_of_notMem (show x ∉ slice N b k j from hj),ite_eq_right hj]
  simp_rw [hi]
  rw [← Finset.sum_filter,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

private theorem slice_bounds {u : Profile N} (hu : admissible u) (b : ℝ) (k : ℕ) :
    let A := (k:ℝ)/2 * (mass u + axialMoment b u)
    let S := ∑ j ∈ Finset.range k, ∫ x in slice N b k j, |u x|^2
    A ≤ S ∧ S ≤ A + mass u := by
  let f : Profile N := fun x => |u x|^2
  let g := fun j => (slice N b k j).indicator f
  have hf : Integrable f volume := mass_integrable hu
  have hi : ∀ j ∈ Finset.range k, Integrable (g j) volume :=
    fun j _ => hf.indicator (slice_meas N b k j)
  have hj := integrable_finsetSum _ hi
  obtain ⟨hh,he⟩ := height_integral (b := b) hu
  have hl := hh.const_mul ((k:ℝ)/2)
  have ht (x : X N) : (k:ℝ)/2*(f x*(1+pole N b x)) =
      (k:ℝ)/(1+(b*‖x‖)^2)*f x := by rw [pole,add_sub_cancel]; ring
  have h₁ := integral_mono hl hj (by
    intro x
    change (k:ℝ)/2*(f x*(1+pole N b x)) ≤ ∑ j ∈ Finset.range k, (slice N b k j).indicator f x
    rw [ht,count_slice]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _))
  have h₂ := integral_mono hj (hl.add hf) (by
    intro x
    change (∑ j ∈ Finset.range k, (slice N b k j).indicator f x) ≤
      (k:ℝ)/2*(f x*(1+pole N b x))+f x
    rw [ht,count_slice,← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (sq_nonneg _))
  rw [integral_add' hl hf] at h₂
  rw [integral_const_mul,he,integral_finsetSum _ hi] at h₁ h₂
  have hg (j : ℕ) : (∫ x, g j x) = ∫ x in slice N b k j, |u x|^2 :=
    integral_indicator (f := f) (slice_meas _ _ _ _)
  simp_rw [hg] at h₁ h₂
  exact ⟨h₁,h₂⟩

def testRadius (b : ℝ) (k j : ℕ) := Real.sqrt ((k:ℝ)/j-1)/b

private theorem slice_ball {j : ℕ} (hj : 0 < j) {b : ℝ} (hb : 0 < b) (k : ℕ) :
    slice N b k j = Metric.ball 0 (testRadius b k j) := by
  have hr : 0 < (j:ℝ) := by exact_mod_cast hj
  ext x
  change (j:ℝ) < (k:ℝ)/(1+(b*‖x‖)^2) ↔ _
  rw [Metric.mem_ball,dist_zero_right,testRadius,lt_div_iff₀ hb,mul_comm ‖x‖,
    Real.lt_sqrt (by positivity),lt_sub_iff_add_lt,lt_div_iff₀ hr,lt_div_iff₀ (by positivity),
    mul_comm (j:ℝ),add_comm (1:ℝ)]

/-- A shortfall of size γ in the axial moment per unit mass is visible
on a finite list of centered balls, without knowing the crossing radii. -/
theorem finite_ball_gap {u v : Profile N} (hu : admissible u) (hv : admissible v)
    (hm : mass u = mass v) (hm' : 0 < mass u) {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hp : axialMoment b u + γ*mass u ≤ axialMoment b v)
    {k : ℕ} (hk : 4 < (k:ℝ)*γ) :
    ∃ j : ℕ, 0 < j ∧ j < k ∧
      (∫ x in Metric.ball 0 (testRadius b k j), |u x|^2) + γ/4*mass u <
        ∫ x in Metric.ball 0 (testRadius b k j), |v x|^2 := by
  have hk' : 0 < (k:ℝ) := pos_of_mul_pos_left (by linarith only [hk] : 0 < (k:ℝ)*γ) hγ.le
  obtain ⟨_,hu'⟩ := slice_bounds hu b k
  obtain ⟨hv',_⟩ := slice_bounds hv b k
  have hi : ∃ j ∈ Finset.range k,
      (∫ x in slice N b k j, |u x|^2) + γ/4*mass u < ∫ x in slice N b k j, |v x|^2 := by
    by_contra! hn
    have hs := Finset.sum_le_sum hn
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
    rw [← hm] at hv'
    linarith only [hs,hu',hv',mul_lt_mul_of_pos_right hk hm',mul_le_mul_of_nonneg_left hp hk'.le]
  obtain ⟨j,hj,h⟩ := hi
  have hj' : 0 < j := by
    by_contra! hz
    have he : slice N b k j = Set.univ := by
      ext x
      simp only [slice,Set.mem_ofPred_eq,Nat.eq_zero_of_le_zero hz,Nat.cast_zero,
        Set.mem_univ,iff_true]
      positivity
    rw [he,setIntegral_univ,setIntegral_univ] at h
    change mass u + γ/4*mass u < mass v at h
    linarith only [h,hm,mul_pos hγ hm']
  rw [slice_ball hj' hb] at h
  exact ⟨j,hj',Finset.mem_range.mp hj,h⟩

/-- Uniform one-sided tests at a two-moment match. -/
def separates (u v : Profile N) (b γ : ℝ) : Prop :=
  axialMoment b u ≤ (meanPole N - γ)*mass u ∧
  ∀ k : ℕ, 4 < (k:ℝ)*γ → ∃ j : ℕ, 0 < j ∧ j < k ∧
    (∫ x in Metric.ball 0 (testRadius b k j), |u x|^2) + γ/4*mass u <
      ∫ x in Metric.ball 0 (testRadius b k j), |v x|^2

theorem separates_of_shortfall (hN : 0 < N) {u : Profile N} (hu : admissible u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : admissible (rescale a b (bubble N)))
    (hm : mass u = mass (rescale a b (bubble N))) (hm' : 0 < mass u)
    (hl : localTerm u = localTerm (rescale a b (bubble N)))
    {ε : ℝ} (he : 0 < ε) (hs : ε * mass u ≤ shortfall u (rescale a b (bubble N))) :
    separates u (rescale a b (bubble N)) b (ε^2/(4*((N:ℝ)+2))) := by
  have h := axial_gap hN hu ha hb hv hm hl he hs
  refine ⟨h,fun _ hk => finite_ball_gap hu hv hm hm' hb (by positivity) ?_ hk⟩
  have hp : axialMoment b (rescale a b (bubble N)) = meanPole N * mass (rescale a b (bubble N)) :=
    (pole_moments (sq_pos_of_pos ha) (mass_integrable hv) (scaled_sq hb)).1
  rw [hp,← hm]
  linarith only [h]

/-! ### Returning to the original scale -/

private theorem scaled_mass (u : Profile N) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    mass (rescale a b u) = a^2*b^(-(N:ℝ))*mass u := by
  simpa only [mass,Real.rpow_two] using moment_rescale u 2 ha hb

/-- A pair of moment equalities after two independent changes of scale
gives an admissible match with the second profile at its original scale. -/
theorem align_moments {u v : Profile N} (hu : admissible u) (hv : admissible v)
    {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : mass (rescale a b u) = mass (rescale c d v))
    (hl : localTerm (rescale a b u) = localTerm (rescale c d v)) :
    let w := rescale (a/c) (b/d) u
    admissible w ∧ mass w = mass v ∧ localTerm w = localTerm v := by
  let w := rescale (a/c) (b/d) u
  have he : rescale c d w = rescale a b u := by
    funext x
    simp only [w,rescale,← mul_smul,div_mul_cancel₀ _ hd.ne',← mul_assoc,
      mul_div_cancel₀ _ hc.ne']
  rw [← he,scaled_mass _ hc hd,scaled_mass _ hc hd] at hm
  have hm' : mass w = mass v := mul_left_cancel₀ (by positivity) hm
  rw [← he,localTerm,localTerm,moment_rescale _ _ hc hd,moment_rescale _ _ hc hd] at hl
  refine ⟨⟨memLp_rescale hu.1 _ (div_pos hb hd),memLp_rescale hu.2.1 _ (div_pos hb hd),?_⟩,
    hm',mul_left_cancel₀ (by positivity) hl⟩
  intro hz
  apply (positive_moments hv).1.ne'
  rw [← hm',mass]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz] with x hx
  change w x = 0 at hx
  simp [hx]

/-- Two moments fix both parameters of a rescaling. -/
theorem same_scale (hN : 0 < N) {u v : Profile N} (hu : admissible u)
    (hm : mass u = mass v) (hl : localTerm u = localTerm v)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm' : mass (rescale a b u) = mass (rescale c d v))
    (hl' : localTerm (rescale a b u) = localTerm (rescale c d v)) :
    a = c ∧ b = d := by
  obtain ⟨h₁,h₂⟩ := positive_moments hu
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  rw [scaled_mass u ha hb,scaled_mass v hc hd,← hm] at hm'
  change (∫ x, |rescale a b u x|^q N) = ∫ x, |rescale c d v x|^q N at hl'
  rw [moment_rescale u (q N) ha hb,moment_rescale v (q N) hc hd,
    ← show (∫ x, |u x|^q N) = ∫ x, |v x|^q N from hl] at hl'
  have hm₀ := mul_right_cancel₀ h₁.ne' hm'
  have hl₀ := mul_right_cancel₀ h₂.ne' hl'
  have he : a = c := by
    apply (Real.rpow_left_inj ha.le hc.le (sub_pos.mpr (q_gt_two N)).ne').mp
    rw [Real.rpow_sub ha,Real.rpow_sub hc,Real.rpow_two,Real.rpow_two]
    have h := congrArg₂ (fun x y : ℝ => x/y) hl₀ hm₀
    simp only [mul_div_mul_right _ _ (Real.rpow_pos_of_pos hb (-(N:ℝ))).ne',
      mul_div_mul_right _ _ (Real.rpow_pos_of_pos hd (-(N:ℝ))).ne'] at h
    exact h
  subst c
  exact ⟨rfl,(Real.rpow_left_inj hb.le hd.le (neg_ne_zero.mpr hn.ne')).mp
    (mul_left_cancel₀ (sq_pos_of_pos ha).ne' hm₀)⟩

theorem shortfall_scale {u v : Profile N} {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ε * mass (rescale a b u) ≤ shortfall (rescale a b u) (rescale a b v)) :
    ε * mass u ≤ shortfall u v := by
  have he : shortfall (rescale a b u) (rescale a b v) =
      a^2*b^(-(N:ℝ))*shortfall u v := by
    unfold shortfall TfcTf000.lebesgue
    simp only [rescale,abs_mul,mul_pow,sq_abs a,← mul_sub]
    have he (x : ℝ) : max (a^2*x) 0 = a^2 * max x 0 := by
      rw [mul_max_of_nonneg _ _ (sq_nonneg a),mul_zero]
    simp_rw [he]
    rw [integral_const_mul,integral_dilate (fun x => max (|v x|^2-|u x|^2) 0) hb,mul_assoc]
  rw [scaled_mass u ha hb,he,mul_left_comm] at h
  exact le_of_mul_le_mul_left h (by positivity)

def passesBalls (u : Profile N) (k : ℕ) (γ : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → j < k →
    (∫ x in Metric.ball 0 (testRadius 1 k j), |bubble N x|^2) ≤
      (∫ x in Metric.ball 0 (testRadius 1 k j), |u x|^2) + γ/4*mass u

theorem bubble_passes {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    passesBalls (bubble N) k γ := by
  intro j _ _
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (integral_nonneg fun _ => sq_nonneg _))

theorem bubble_axial (N : ℕ) (h : admissible (bubble N)) :
    axialMoment 1 (bubble N) = meanPole N * mass (bubble N) := by
  refine (pole_moments (a := 1) zero_lt_one (mass_integrable h) ?_).1
  intro x
  simp only [bubble_sq,radialPower,one_mul]

theorem normalized_separation (hN : 0 < N) {u : Profile N} (hu : admissible u)
    (hv : admissible (bubble N)) (hm : mass u = mass (bubble N))
    (hl : localTerm u = localTerm (bubble N))
    {ε : ℝ} (he : 0 < ε) (hs : ε * mass u ≤ shortfall u (bubble N)) :
    separates u (bubble N) 1 (ε^2/(4*((N:ℝ)+2))) := by
  have hid : rescale 1 1 (bubble N) = bubble N := by ext x; simp [rescale]
  have h := separates_of_shortfall hN hu (a := 1) (b := 1) zero_lt_one zero_lt_one
    (by rwa [hid]) (by rwa [hid]) (positive_moments hu).1 (by rwa [hid]) he (by rwa [hid])
  rwa [hid] at h

end TfcOptimizer
