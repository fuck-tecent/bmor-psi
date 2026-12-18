import Conjectures.Goldbach.BuchstabFouradicExceptionalShellGrh.Analytic
import Conjectures.Goldbach.AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries.DigammaAndZetaBounds

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

def cp8 (x : ℝ) := 1 + 2*x^2 + 2/3*x^4 + 4/45*x^6 + 2/315*x^8
def sp7 (x : ℝ) := 2*x + 4/3*x^3 + 4/15*x^5 + 8/315*x^7

def majorPoly (x c : ℝ) :=
  ((1+c*x)^2 + (c*x)^2)*cp8 x*(1+c)^8 +
    2*(1+c*x)*(c*x)*sp7 x*(1+c)^8 -
  (1+c*x)^2*((1+c)^4 + 16/9*((1+c)^2-3/10)^2*x^2)^2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
lemma poly_hi (u c : ℝ) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    0 ≤ majorPoly (1+u) c := by
  unfold majorPoly cp8 sp7
  ring_nf
  positivity

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
lemma poly_lo (u c : ℝ) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    0 ≤ majorPoly (1/(1+u)) c := by
  unfold majorPoly cp8 sp7
  field_simp
  ring_nf
  positivity

theorem poly_all (x c : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c) : 0 ≤ majorPoly x c := by
  rcases le_total 1 x with h|h
  · simpa using poly_hi (x-1) c (by linarith) hc
  rcases hx.eq_or_lt with h0|h0
  · rw [← h0]
    unfold majorPoly cp8 sp7
    ring_nf
    exact le_rfl
  have hu : 0 ≤ x⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ h0 |>.mpr h)
  simpa using poly_lo _ c hu hc
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

lemma sin_cubic_half {y : ℝ} (hy : 0 ≤ y) (h1 : y ≤ 1) :
    sin (2*y) ≤ 2*y - (2*y)^3/8 := by
  have hs := (abs_le.mp (sin_bound (show |y| ≤ 1 by rwa [abs_of_nonneg hy]))).2
  have hc := (abs_le.mp (cos_bound (show |y| ≤ 1 by rwa [abs_of_nonneg hy]))).2
  rw [abs_of_nonneg hy] at hs hc
  have h3 := pow_le_pow_of_le_one hy h1 (by decide : 3 ≤ 5)
  have h4 := pow_le_pow_of_le_one hy h1 (by decide : 2 ≤ 4)
  have h5 := pow_le_pow_of_le_one hy h1 (by decide : 1 ≤ 3)
  rw [pow_one] at h5
  have hn : 0 ≤ y^3 := by positivity
  have hn' := sq_nonneg y
  have hx := mul_le_mul (show sin y ≤ y-15/100*y^3 by linarith)
    (show cos y ≤ 1-44/100*y^2 by linarith)
    (cos_pos_of_le_one (by rwa [abs_of_nonneg hy])).le (by linarith)
  rw [sin_two_mul]
  linarith only [hx,h3,show 0 ≤ y^3 by positivity]

lemma sinc_angle {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c) (he : (1+c)*d = π/2) :
    sin d*(1+c)^2 ≤ d*((1+c)^2-3/10) := by
  have h1 : d/2 ≤ 1 := by nlinarith [pi_lt_four]
  have h := sin_cubic_half (by positivity : 0 ≤ d/2) h1
  rw [show 2*(d/2) = d by ring] at h
  have hπ : (12/5:ℝ) ≤ ((1+c)*d)^2 := by
    rw [he]
    nlinarith [pi_gt_d2]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (1+c)),
    mul_le_mul_of_nonneg_left hπ hd.le]
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

lemma cp_lower {x : ℝ} (hx : 0 ≤ x) : cp8 x ≤ cosh (2*x) := by
  have h := (Real.hasSum_cosh (2*x)).summable.sum_le_tsum (range 5) (fun i _ => by positivity)
  rw [(Real.hasSum_cosh (2*x)).tsum_eq] at h
  norm_num [sum_range_succ,Nat.factorial] at h
  unfold cp8
  linarith only [h]

lemma sp_lower {x : ℝ} (hx : 0 ≤ x) : sp7 x ≤ sinh (2*x) := by
  have h := (Real.hasSum_sinh (2*x)).summable.sum_le_tsum (range 4) (fun i _ => by positivity)
  rw [(Real.hasSum_sinh (2*x)).tsum_eq] at h
  norm_num [sum_range_succ,Nat.factorial] at h
  unfold sp7
  linarith only [h]

lemma tanh_lower {y : ℝ} (_hy : 0 ≤ y) : y*cosh y ≤ (1+y)*sinh y := by
  have h := Real.add_one_le_exp (2*y)
  have h' := mul_le_mul_of_nonneg_right h (exp_pos (-y)).le
  rw [← exp_add, show 2*y + -y = y by ring] at h'
  rw [cosh_eq,sinh_eq]
  linarith only [h']

lemma cosh_compare {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((1+y)^2 + y^2)*cp8 x + 2*(1+y)*y*sp7 x ≤
      (1+y)^2 * cosh (2*(x+y)) / cosh y ^ 2 := by
  rw [le_div_iff₀ (pow_pos (cosh_pos y) 2),add_mul]
  have ht := tanh_lower hy
  have h1 := pow_le_pow_left₀ (mul_nonneg hy (cosh_pos _).le) ht 2
  have h2 := mul_le_mul_of_nonneg_left ht
    (mul_nonneg (by positivity : 0 ≤ 2*(1+y)) (cosh_pos y).le)
  rw [mul_add (2:ℝ) x y,cosh_add,cosh_two_mul y,sinh_two_mul y]
  apply le_trans (b := (1+y)^2*(cosh y^2+sinh y^2)*cosh (2*x) +
    (1+y)^2*(2*sinh y*cosh y)*sinh (2*x))
  · apply add_le_add
    · rw [mul_right_comm _ (cp8 x)]
      exact mul_le_mul (by linarith only [h1]) (cp_lower hx)
        (by unfold cp8; positivity) (by positivity)
    rw [mul_right_comm _ (sp7 x)]
    exact mul_le_mul (by linarith only [h2]) (sp_lower hx)
      (by unfold sp7; positivity)
      (by have := (cosh_pos y); have := sinh_nonneg_iff.mpr hy; positivity)
  exact le_of_eq (by ring)

lemma scaled_cosh {x c s : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (ht : s*(1+c)^2 ≤ x*((1+c)^2-3/10)) :
    (1+16/9*s^2)^2 * cosh (c*x)^2 ≤ cosh (2*(x+c*x)) := by
  have h := poly_all x c hx hc
  have he : ((1+16/9*s^2)*(1+c)^4)^2 ≤
      ((1+c)^4 + 16/9*((1+c)^2-3/10)^2*x^2)^2 :=
    pow_le_pow_left₀ (by positivity) (by
      linarith only [pow_le_pow_left₀ (by positivity) ht 2]) 2
  have hz := mul_le_mul_of_nonneg_left he (sq_nonneg (1+c*x))
  have hq := cosh_compare hx (mul_nonneg hc hx)
  rw [← le_div_iff₀ (pow_pos (cosh_pos _) 2)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+c*x)^2)
  rw [← mul_div_assoc]
  apply le_trans _ hq
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (1+c)^8)
  unfold majorPoly at h
  linarith only [hz,h]
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

/- The equality of orders uses the local argument of ExplicitFormulaBridge
   from AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries, Apache-2.0. -/
open Complex
open GBLinnikWeilRightDecomp
open Conjectures.Goldbach
variable {d : ℕ} [NeZero d]

def axis (t : ℝ) := ((1/2:ℝ):ℂ)+(t:ℂ)*I
def multC (χ : DirichletCharacter ℂ d) (t : ℝ) :=
  analyticOrderNatAt χ.completedLFunction (axis t)

def poisson (u t : ℝ) := u/(u^2+t^2)
def poleMass (χ : DirichletCharacter ℂ d) (u : ℝ) (A : Finset ℂ) :=
  ∑ ρ ∈ A, (analyticOrderNatAt χ.LFunction ρ:ℝ) * poisson u ρ.im

lemma mult_eq (χ : DirichletCharacter ℂ d) (hne : χ ≠ 1) (t : ℝ) :
    multC χ t = analyticOrderNatAt χ.LFunction (axis t) := by
  have hz : 0 < (axis t).re := by simp [axis]
  have ha := (χ.differentiable_LFunction hne).analyticAt (axis t)
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have heq : χ.completedLFunction =ᶠ[nhds (axis t)] fun w => χ.gammaFactor w * χ.LFunction w := by
    filter_upwards [ho.mem_nhds hz] with w hw
    have hw0 : w ≠ 0 := by intro h; rw [h, zero_re] at hw; linarith
    rw [χ.LFunction_eq_completed_div_gammaFactor w (Or.inl hw0),
      mul_div_cancel₀ _ (gamma_nonzero χ hw)]
  have hg : AnalyticAt ℂ χ.gammaFactor (axis t) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [ho.mem_nhds hz] with w hw
    exact gamma_differentiable χ hw
  unfold multC analyticOrderNatAt
  rw [analyticOrderAt_congr heq,analyticOrderAt_fun_mul hg ha,
    hg.analyticOrderAt_eq_zero.mpr (gamma_nonzero χ hz),zero_add]

def abscissa (u : ℝ) : ℂ := ((1/2+u:ℝ):ℂ)
def parityC (χ : DirichletCharacter ℂ d) := if χ (-1:ZMod d) = 1 then (0:ℂ) else 1
def arch (χ : DirichletCharacter ℂ d) (u : ℝ) := (abscissa u + parityC χ)/2

theorem pole_formula {u : ℝ} (hu : 0 < u) (hd : 3 ≤ d) (χ : DirichletCharacter ℂ d)
    (hp : χ.IsPrimitive) (A : Finset ℂ) (hA : ∀ ρ ∈ A, isZero χ ρ) :
    poleMass χ u A ≤
      (deriv χ.LFunction (abscissa u)/χ.LFunction (abscissa u)).re +
      Real.log ((d:ℝ)/Real.pi)/2 + (digamma (arch χ u)).re/2 := by
  have hne : χ ≠ 1 := by
    intro h
    rw [h,DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_one] at hp
    omega
  have h := (AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity Multiplicity.zeros_checked
    d hd χ hp u 0 hu).2.2
  simp only [ofReal_zero,zero_mul,add_zero,zero_sub,neg_sq] at h
  let f := fun t : ℝ => (multC χ t:ℝ)*u/(u^2+t^2)
  have hs : Summable f := h.1
  have ha : ∀ ρ ∈ A, axis ρ.im = ρ := by
    intro ρ hρ
    obtain ⟨h₁,h₂,h₃⟩ := hA ρ hρ
    apply Complex.ext
    · simp [axis,Multiplicity.zeros_checked d χ ρ h₁ h₂ h₃]
    simp [axis]
  have ht : poleMass χ u A = ∑ t ∈ A.image Complex.im, f t := by
    rw [sum_image]
    · apply sum_congr rfl
      intro ρ hρ
      simp only [f,mult_eq χ hne,ha ρ hρ,poisson,mul_div_assoc]
    intro x hx y hy e
    rw [← ha x hx,← ha y hy,e]
  rw [ht]
  apply (hs.sum_le_tsum _ (fun t _ => by unfold f; positivity)).trans
  exact h.2.le
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

theorem angle_profile {θ t : ℝ} (ha : |θ| < π/2) :
    (1+16/9*(cos θ*t)^2)^2 * cosh (θ*t)^2 ≤ cosh (π*t) := by
  let d := π/2 - |θ|
  let c := |θ|/d
  have hd : 0 < d := sub_pos.mpr ha
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c*d = |θ| := div_mul_cancel₀ _ hd.ne'
  have hf : (1+c)*d = π/2 := by rw [add_mul,he,one_mul]; unfold d; ring
  have hg : sin d = cos θ := by rw [show d = π/2 - |θ| by rfl,sin_pi_div_two_sub,cos_abs]
  have ht := sinc_angle hd hc hf
  rw [hg] at ht
  have hh : cos θ * |t| * (1+c)^2 ≤ d*|t| *((1+c)^2-3/10) := by
    linarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg t)]
  have hp : 0 < cos θ := cos_pos_of_mem_Ioo (abs_lt.mp ha)
  have hi := scaled_cosh (mul_nonneg hd.le (abs_nonneg t)) hc (mul_nonneg hp.le (abs_nonneg _)) hh
  rw [← mul_assoc c,he,show 2*(d*|t| + |θ| * |t|) = π*|t| by unfold d; ring,
    ← abs_mul,cosh_abs,show π*|t| = |π*t| by rw [abs_mul,abs_of_pos pi_pos],cosh_abs,
    mul_pow,sq_abs] at hi
  rwa [mul_pow (cos θ)]

def radiusF (Z b : ℝ) := Z*‖lap Z b‖
def center (Z b : ℝ) := 3/4*radiusF Z b
def peak (Z b : ℝ) := √π * ‖lap Z b‖ ^ (-(1/2):ℝ)

lemma cos_factor {Z : ℝ} (hz : 0 < Z) (b : ℝ) :
    cos (lap Z b).arg = (radiusF Z b)⁻¹ := by
  have hn : lap Z b ≠ 0 := by intro h; have := lap_re hz b; simp [h] at this
  rw [Complex.cos_arg hn,radiusF,mul_inv,div_eq_mul_inv]
  simp [lap]

lemma radius_pos {Z : ℝ} (hz : 0 < Z) (b : ℝ) : 0 < radiusF Z b := by
  have hn : lap Z b ≠ 0 := by intro h; have := lap_re hz b; simp [h] at this
  unfold radiusF
  positivity

theorem weight_major {Z : ℝ} (hz : 0 < Z) (b t : ℝ) :
    signWeight Z b t ≤ peak Z b * center Z b * poisson (center Z b) t := by
  have h := angle_profile (t:=t)
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (lap_re hz b)))
  rw [cos_factor hz] at h
  have hr := radius_pos hz b
  have hp : 0 < center Z b := by unfold center; positivity
  have ht : (1+16/9*((radiusF Z b)⁻¹*t)^2) * cosh ((lap Z b).arg*t) ≤ √(cosh (π*t)) := by
    rw [Real.le_sqrt (mul_nonneg (by positivity) (cosh_pos _).le) (cosh_pos _).le,mul_pow]
    exact h
  have hh : cosh ((lap Z b).arg*t)/√(cosh (π*t)) ≤ center Z b * poisson (center Z b) t := by
    unfold poisson
    rw [← mul_div_assoc,div_le_div_iff₀ (sqrt_pos.mpr (cosh_pos _)) (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (mul_pos hp hp).le)
    unfold center
    exact le_of_eq (by field_simp; ring)
  unfold signWeight peak
  rw [Real.sqrt_div pi_pos.le]
  convert mul_le_mul_of_nonneg_left hh
    (show 0 ≤ √π * ‖lap Z b‖ ^ (-(1/2):ℝ) by positivity) using 1 <;> ring
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real Conjectures.Goldbach.AlcSmoothedPrimeSeries
variable {d : ℕ} [NeZero d]

def tax (t : ℝ) := 1/t + (3/4)*t/(t+1)

omit [NeZero d] in
lemma arch_le (χ : DirichletCharacter ℂ d) {u : ℝ} (hu : 1/2 < u) :
    (Complex.digamma (arch χ u)).re ≤ log ((u+3/2)/2) := by
  have ha : 1/2 ≤ (arch χ u).re ∧ (arch χ u).re ≤ (u+3/2)/2 ∧ (arch χ u).im = 0 := by
    unfold arch abscissa parityC
    split <;> simp [Complex.div_ofNat_re,Complex.div_ofNat_im] <;> constructor <;> linarith
  apply (digamma_re_le ha.1).trans
  rw [ha.2.2,zero_pow (by decide : 2 ≠ 0),add_zero,log_pow]
  push_cast
  linarith only [log_le_log (by linarith [ha.1] : 0 < (arch χ u).re) ha.2.1]

lemma tax_le (χ : DirichletCharacter ℂ d) {u : ℝ} (hu : 1/2 < u) :
    (deriv χ.LFunction (abscissa u)/χ.LFunction (abscissa u)).re ≤ tax (u-1/2) := by
  have hs : 1 < 1/2 + u := by linarith
  have h := re_logDeriv_LFunction_le_U χ (t:=0) hs
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at h
  apply h.trans
  unfold tax
  rw [show 1/2+u-1 = u-1/2 by ring,show u-1/2+1 = 1/2+u by ring]
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (mul_pos (exp_pos _) (by linarith)) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_right exp_one_gt_d9.le
    (show 0 ≤ (u-1/2)*(1/2+u) by nlinarith),
    show 0 ≤ (u-1/2)*(1/2+u) by nlinarith]

theorem pole_price {u Z : ℝ} (hz : 0 < Z) (hu : 1/2 < u)
    (hcost : (d:ℝ)*(u+3/2) ≤ 2*π*√Z) (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive) (A : Finset ℂ)
    (hA : ∀ ρ ∈ A, isZero χ ρ) :
    poleMass χ u A ≤ log Z / 4 + tax (u-1/2) := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hu' : 0 < u := by linarith
  have hprod : (d:ℝ)/π*((u+3/2)/2) ≤ √Z := by
    field_simp
    linarith only [hcost]
  have he := Real.log_le_log (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt hz.le] at he
  linarith only [he,arch_le χ hu,tax_le χ hu,pole_formula hu' hd χ hp A hA]
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

def zoom (Z b : ℝ) := max 1 (23/10*√(Z*|b|))

lemma zoom_one (Z b : ℝ) : 1 ≤ zoom Z b := le_max_left _ _

lemma radius_sq {Z : ℝ} (hz : 0 < Z) (b : ℝ) :
    radiusF Z b ^ 2 = 1 + (2*π*Z*|b|)^2 := by
  rw [radiusF,mul_pow,Complex.sq_norm,Complex.normSq_apply]
  simp [lap]
  rw [mul_pow _ |b|,sq_abs]
  field_simp

lemma radius_one {Z : ℝ} (hz : 0 < Z) (b : ℝ) : 1 ≤ radiusF Z b := by
  apply le_of_sq_le_sq _ (radius_pos hz b).le
  rw [radius_sq hz]
  linarith [sq_nonneg (2*π*Z*|b|)]

lemma radius_zoom {Z : ℝ} (hz : 0 < Z) (b : ℝ) :
    √(radiusF Z b) ≤ 5/4*zoom Z b := by
  have ho := zoom_one Z b
  have h₁ := pow_le_pow_left₀ (by norm_num) ho 2
  have h₂ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 23/10*√(Z*|b|))
    (show 23/10*√(Z*|b|) ≤ zoom Z b from le_max_right ..) 2
  rw [mul_pow,sq_sqrt (by positivity)] at h₂
  have h₃ : 2*π*Z*|b| ≤ 6/5*zoom Z b^2 := by
    linarith only [mul_le_mul_of_nonneg_right pi_lt_d2.le (show 0 ≤ Z*|b| by positivity),
      h₂, sq_nonneg (zoom Z b)]
  rw [sqrt_le_iff]
  refine ⟨by linarith,le_of_sq_le_sq ?_ (sq_nonneg _)⟩
  rw [radius_sq hz]
  linarith only [pow_le_pow_left₀ (by positivity) h₃ 2, pow_le_pow_left₀ (by positivity) h₁ 2]

lemma radius_cost {Z b : ℝ} (hz : 0 < Z) {d : ℕ} (hd : (d:ℝ) ≤ cap Z)
    (hb : height Z d b ≤ √Z/(23/10)) :
    (d:ℝ)*(center Z b + 3/2) ≤ 2*π*√Z := by
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
  unfold cap at hd h₁
  unfold height at hb
  have h₂ : (d:ℝ)*(2*π*Z*|b|) ≤ 274/100*√Z := by
    linarith only [mul_le_mul_of_nonneg_right pi_lt_d2.le
      (show 0 ≤ (d:ℝ)*Z*|b| by positivity),hb,sqrt_nonneg Z]
  have h₃ : (d:ℝ)*radiusF Z b ≤ 36/10*√Z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,radius_sq hz]
    linarith only [h₁,pow_le_pow_left₀ (by positivity) h₂ 2,sq_nonneg (√Z)]
  unfold center
  linarith only [h₃,hd,mul_le_mul_of_nonneg_right pi_gt_d2.le (sqrt_nonneg Z),sqrt_nonneg Z]

theorem peak_id {Z : ℝ} (hz : 0 < Z) (b : ℝ) :
    peak Z b * center Z b = (3/4*√π)*√Z*√(radiusF Z b) := by
  have hn : lap Z b ≠ 0 := by intro h; have := lap_re hz b; simp [h] at this
  have he : ‖lap Z b‖ ^ (-(1/2):ℝ) = (√‖lap Z b‖)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg _),← Real.sqrt_eq_rpow]
  rw [peak,center,radiusF,he,sqrt_mul hz.le]
  have hm : 0 < ‖lap Z b‖ := norm_pos_iff.mpr hn
  field_simp
  simp only [sq_sqrt hz.le,sq_sqrt hm.le]
  ring
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real

lemma tax_pos {u : ℝ} (hu : 0 < u) : 0 ≤ tax u := by unfold tax; positivity

lemma tax_anti {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : tax y ≤ tax x := by
  have hy := hx.trans_le h
  unfold tax
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x*y + 4*x + 4*y + 4 by positivity)]

lemma truncated_tax {x u : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 5/4)
    (hu : 3/4*x^2 ≤ u) :
    x*(42/4+tax (u-1/2)) ≤ 37/100*42 := by
  have hx0 := zero_lt_one.trans_le hx
  let t := 3/4*x^2-1/2
  have ht : 0 < t := by unfold t; nlinarith
  have ht' : t ≤ 43/64 := by unfold t; nlinarith
  have hs : tax (u-1/2) ≤ 1/t+31/100 := by
    apply (tax_anti ht (by unfold t; linarith)).trans
    unfold tax
    apply add_le_add le_rfl
    rw [div_le_iff₀ (by positivity)]
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) hx0.le)
  field_simp
  have hr : 0 ≤ (x-1)*(5/4-x)*(3/4*(1081/100*(x+9/4)-37/100*42)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  unfold t
  linarith only [hr,hx,hx']

theorem price_total {R M L : ℝ} (hr : 1 ≤ R) (hm : 1 ≤ M)
    (hb : √R ≤ 5/4*M) (hl : 42 ≤ L) :
    √R*(L/4+tax (3/4*R-1/2)) ≤ 37/100*L*M := by
  let x := min (√R) (5/4)
  have hr' : 0 ≤ R := by linarith
  have hx : 1 ≤ x := le_min (by simpa using sqrt_le_sqrt hr) (by norm_num)
  have hx' : x ≤ 5/4 := min_le_right _ _
  have hq : x^2 ≤ R := by
    exact (pow_le_pow_left₀ (by linarith : 0 ≤ x) (min_le_left ..) 2).trans_eq (sq_sqrt hr')
  have ht := truncated_tax hx hx' (by linarith : 3/4*x^2 ≤ 3/4*R)
  have hv : √R ≤ x*M := by
    unfold x
    rw [min_mul_of_nonneg _ _ (by linarith : 0 ≤ M)]
    exact le_min (le_mul_of_one_le_right (sqrt_nonneg _) hm) hb
  have hn := tax_pos (by linarith : 0 < 3/4*R-1/2)
  apply (mul_le_mul_of_nonneg_right hv (by linarith)).trans
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  linarith only [ht,mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ 37/100-x/4)]
end
end PrimePairSieve.Shell

namespace PrimePairSieve.Shell
variable [PrimePairSieve.StripProof]
open Finset GoldbachDensity 
open scoped Classical
noncomputable section

open Real
variable {d : ℕ} [NeZero d]

def unitM (Z b : ℝ) := √Z*log Z*zoom Z b

lemma unitM_pos {Z : ℝ} (hz : Large Z) (b : ℝ) : 0 < unitM Z b :=
  mul_pos (mul_pos (sqrt_pos.mpr (zero_lt_one.trans_le (large_one hz)))
    (lt_of_lt_of_le (by norm_num) (base_log hz))) (zero_lt_one.trans_le (zoom_one Z b))

theorem zero_from_pole {Z : ℝ} (hz : Large Z) (b : ℝ)
    (χ : DirichletCharacter ℂ d) (A : Finset ℂ)
    (ha : √(radiusF Z b)*poleMass χ (center Z b) A ≤ 37/100*log Z*zoom Z b) :
    zeroMass χ Z b A ≤ 493/1000*unitM Z b := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have ht : zeroMass χ Z b A ≤ peak Z b * center Z b * poleMass χ (center Z b) A := by
    rw [zeroMass,poleMass,mul_sum]
    apply sum_le_sum
    intro ρ _
    apply (mul_le_mul_of_nonneg_left (weight_major hp b ρ.im) (Nat.cast_nonneg _)).trans_eq
    ring
  rw [peak_id hp] at ht
  apply ht.trans
  rw [mul_assoc _ (√(radiusF Z b))]
  have hπ : √π ≤ 1774/1000 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num,by linarith [pi_lt_d4]⟩
  apply (mul_le_mul_of_nonneg_left ha (by positivity)).trans
  have h := mul_le_mul_of_nonneg_right hπ (unitM_pos hz b).le
  have h' := unitM_pos hz b
  unfold unitM at *
  linarith only [h,h']

theorem nontrivial_mass {Z b : ℝ} (hz : Large Z) (hd : 3 ≤ d)
    (hcap : (d:ℝ) ≤ cap Z) (hb : height Z d b ≤ √Z/(23/10))
    (χ : DirichletCharacter ℂ d) (hχ : χ.IsPrimitive)
    (A : Finset ℂ) (hA : ∀ ρ ∈ A, isZero χ ρ) :
    zeroMass χ Z b A ≤ 493/1000*unitM Z b := by
  have hp := zero_lt_one.trans_le (large_one hz)
  have h1 := radius_one hp b
  have hu : 1/2 < center Z b := by unfold center; linarith
  apply zero_from_pole hz
  exact (mul_le_mul_of_nonneg_left (pole_price hp hu (radius_cost hp hcap hb) hd χ hχ A hA)
    (sqrt_nonneg _)).trans (price_total h1 (zoom_one _ _) (radius_zoom hp b) (base_log hz))
end
end PrimePairSieve.Shell
