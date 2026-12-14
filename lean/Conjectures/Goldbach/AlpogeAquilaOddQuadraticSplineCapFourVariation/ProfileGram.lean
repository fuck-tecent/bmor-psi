import Mathlib
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Primitives

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline

def hingePair (n : ℕ) (a b x : ℝ) : ℝ :=
  max (x-a) 0 ^ (n+1) * max (b-x) 0 ^ (n+1)

theorem hingePair_support (n : ℕ) (a b : ℝ) :
    Function.support (hingePair n a b) ⊆ Ioc a b := by
  intro x hx
  change hingePair n a b x ≠ 0 at hx
  constructor
  · by_contra! h
    exact hx (by simp [hingePair, max_eq_right (sub_nonpos.mpr h)])
  · by_contra! h
    exact hx (by simp [hingePair, max_eq_right (sub_nonpos.mpr h.le)])

theorem hingePair_integrable (n : ℕ) (a b : ℝ) : Integrable (hingePair n a b) := by
  have hc : Continuous (hingePair n a b) := by unfold hingePair; fun_prop
  exact hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((hingePair_support _ _ _).trans Ioc_subset_Icc_self))

theorem hingePair_to_interval (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x, hingePair n a b x) = ∫ x in a..b, (x-a)^(n+1)*(b-x)^(n+1) := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (μ := volume)
    (hingePair_support n a b)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  simp [hingePair, max_eq_left (sub_nonneg.mpr hx.1), max_eq_left (sub_nonneg.mpr hx.2)]

theorem hingePair_vanish (n : ℕ) {a b : ℝ} (h : b ≤ a) :
    (∫ x, hingePair n a b x) = 0 := by
  have h0 := hingePair_support n a b
  rw [Ioc_eq_empty h.not_gt, Set.subset_empty_iff, Function.support_eq_empty_iff] at h0
  simp [h0]

theorem affinePair_integral (a b : ℝ) :
    (∫ x, hingePair 0 a b x) = max (b-a) 0 ^ 3 / 6 := by
  rcases le_total a b with hab | hba
  · rw [hingePair_to_interval 0 hab, max_eq_left (sub_nonneg.mpr hab)]
    let P := fun x : ℝ ↦ (x-a)^2*(b-a)/2-(x-a)^3/3
    have hd (x : ℝ) : HasDerivAt P ((x-a)^(0+1)*(b-x)^(0+1)) x := by
      have h := (hasDerivAt_id' x).sub_const a
      convert ((((h.pow 2).mul_const (b-a)).div_const 2).sub ((h.pow 3).div_const 3)) using 1
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [P]
    ring
  · rw [hingePair_vanish 0 hba, max_eq_right (sub_nonpos.mpr hba)]
    norm_num

theorem quadraticPair_integral (a b : ℝ) :
    (∫ x, hingePair 1 a b x) = max (b-a) 0 ^ 5 / 30 := by
  rcases le_total a b with hab | hba
  · rw [hingePair_to_interval 1 hab, max_eq_left (sub_nonneg.mpr hab)]
    let P := fun x : ℝ ↦ (x-a)^3*(b-a)^2/3-(x-a)^4*(b-a)/2+(x-a)^5/5
    have hd (x : ℝ) : HasDerivAt P ((x-a)^(1+1)*(b-x)^(1+1)) x := by
      have h := (hasDerivAt_id' x).sub_const a
      convert (((((h.pow 3).mul_const ((b-a)^2)).div_const 3).sub
        (((h.pow 4).mul_const (b-a)).div_const 2)).add ((h.pow 5).div_const 5)) using 1
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [P]
    ring
  · rw [hingePair_vanish 1 hba, max_eq_right (sub_nonpos.mpr hba)]
    norm_num

def stepPair (a b x : ℝ) : ℝ := if a < x ∧ x ≤ b then 1 else 0

theorem stepPair_form (a b : ℝ) :
    stepPair a b = (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) := by
  funext x
  by_cases h : a < x ∧ x ≤ b
  · simp [stepPair,h]
  · simp [stepPair,h]

theorem stepPair_integrable (a b : ℝ) : Integrable (stepPair a b) := by
  rw [stepPair_form, integrable_indicator_iff measurableSet_Ioc]
  exact (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ))).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem stepPair_integral (a b : ℝ) : (∫ x, stepPair a b x) = max (b-a) 0 := by
  rw [stepPair_form, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
    mul_one, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal']

def corrReal (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, f x * f (x+t)

theorem bilinear_integral {ι τ : Type*} (s : Finset ι) (r : Finset τ)
    (u : ι → ℝ) (v : τ → ℝ) (L : ι → ℝ → ℝ) (R : τ → ℝ → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ r, Integrable (fun x ↦ L i x * R j x)) :
    (∫ x, (∑ i ∈ s, u i * L i x) * (∑ j ∈ r, v j * R j x)) =
      ∑ i ∈ s, ∑ j ∈ r, (u i * v j) * ∫ x, L i x * R j x := by
  have eqn (x : ℝ) :
      (∑ i ∈ s, u i * L i x) * (∑ j ∈ r, v j * R j x) =
        ∑ i ∈ s, ∑ j ∈ r, (u i*v j)*(L i x*R j x) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [eqn]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · exact fun j hj ↦ (h i hi j hj).const_mul _
  · exact fun i hi ↦ integrable_finsetSum r (fun j hj ↦ (h i hi j hj).const_mul _)

theorem hinge_corr {ι : Type*} (s : Finset ι) (k u v : ι → ℝ) (n : ℕ)
    (f : ℝ → ℝ)
    (hL : ∀ x, f x = ∑ i ∈ s, u i * max (x-k i) 0 ^ (n+1))
    (hR : ∀ x, f x = ∑ i ∈ s, v i * max (k i-x) 0 ^ (n+1)) (t : ℝ) :
    corrReal f t = ∑ i ∈ s, ∑ j ∈ s,
      (u i*v j) * ∫ x, hingePair n (k i) (k j-t) x := by
  unfold corrReal
  conv_lhs => enter [2,x]; rw [hL x,hR (x+t)]
  have eqn (j : ι) (x : ℝ) : k j-(x+t) = (k j-t)-x := by ring
  simp_rw [eqn]
  exact bilinear_integral s s u v _ _ (fun i _ j _ ↦ hingePair_integrable n (k i) (k j-t))

theorem quadratic_corr {ι : Type*} (s : Finset ι) (k u : ι → ℝ) (f : ℝ → ℝ)
    (hL : ∀ x, f x = ∑ i ∈ s, (u i/2) * max (x-k i) 0 ^ 2)
    (hR : ∀ x, f x = ∑ i ∈ s, (-u i/2) * max (k i-x) 0 ^ 2) (t : ℝ) :
    corrReal f t = ∑ i ∈ s, ∑ j ∈ s,
      -(u i*u j) * max (k j-k i-t) 0 ^ 5 / 120 := by
  rw [hinge_corr s k (fun i ↦ u i/2) (fun i ↦ -u i/2) 1 f hL hR t]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [quadraticPair_integral, show k j-t-k i = k j-k i-t by ring]
  ring

theorem affine_corr {ι : Type*} (s : Finset ι) (k u : ι → ℝ) (f : ℝ → ℝ)
    (hL : ∀ x, f x = ∑ i ∈ s, u i * max (x-k i) 0 ^ 1)
    (hR : ∀ x, f x = ∑ i ∈ s, u i * max (k i-x) 0 ^ 1) (t : ℝ) :
    corrReal f t = ∑ i ∈ s, ∑ j ∈ s,
      (u i*u j) * max (k j-k i-t) 0 ^ 3 / 6 := by
  rw [hinge_corr s k u u 0 f hL hR t]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [affinePair_integral, show k j-t-k i = k j-k i-t by ring]
  ring

theorem step_corr {ι : Type*} (s : Finset ι) (k u : ι → ℝ) (f : ℝ → ℝ)
    (hL : ∀ x, f x = ∑ i ∈ s, u i * (if k i < x then 1 else 0))
    (hR : ∀ x, f x = ∑ i ∈ s, -u i * (if x ≤ k i then 1 else 0)) (t : ℝ) :
    corrReal f t = ∑ i ∈ s, ∑ j ∈ s,
      -(u i*u j) * max (k j-k i-t) 0 := by
  have eqn (a b x : ℝ) : (if a < x then 1 else 0 : ℝ) * (if x ≤ b then 1 else 0) =
      stepPair a b x := by
    by_cases hl : a < x <;> by_cases hr : x ≤ b <;> simp [hl,hr,stepPair]
  have hf : (fun x ↦ f x * f (x+t)) = fun x ↦
        (∑ i ∈ s, u i*(if k i < x then 1 else 0)) *
        (∑ j ∈ s, -u j*(if x ≤ k j-t then 1 else 0)) := by
    funext x
    rw [hL x, hR (x+t)]
    simp_rw [le_sub_iff_add_le]
  unfold corrReal
  rw [hf]
  rw [bilinear_integral s s u (fun j ↦ -u j) (fun i x ↦ if k i < x then 1 else 0)
    (fun j x ↦ if x ≤ k j-t then 1 else 0)
    (fun i _ j _ ↦ by simp_rw [eqn]; exact stepPair_integrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [eqn, stepPair_integral]
  rw [show k j-t-k i = k j-k i-t by ring]
  ring

end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace SourceSpline

def squareHinge (a x : ℝ) : ℝ := max (x-a) 0 ^ 2

def hingeSlope (a x : ℝ) : ℝ := 2 * max (x-a) 0

def hingeField (a x : ℝ) : ℝ := if a < x then 2 else 0

theorem hingeField_bound (a : ℝ) : boundedField (hingeField a) := by
  refine ⟨?_, 2, ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const
  · intro x
    by_cases h : a < x <;> simp [hingeField, h]

theorem hingeSlope_continuous (a : ℝ) : Continuous (hingeSlope a) := by
  unfold hingeSlope
  fun_prop

theorem hingeSlope_integral (a x : ℝ) :
    (∫ t in a..x, hingeField a t) = hingeSlope a x := by
  rcases le_total a x with hx | hx
  · calc
      _ = ∫ _t in a..x, (2 : ℝ) := intervalIntegral.integral_congr_Ioo_of_le hx
        (fun t ht ↦ ite_eq_left ht.1)
      _ = _ := by simp [hingeSlope, max_eq_left (sub_nonneg.mpr hx), smul_eq_mul]; ring
  · rw [intervalIntegral.integral_symm x a]
    have hzero : (∫ t in x..a, hingeField a t) = ∫ _t in x..a, (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hx (fun t ht ↦ ite_eq_right (not_lt.mpr ht.2.le))
    rw [hzero]
    simp [hingeSlope, max_eq_right (sub_nonpos.mpr hx)]

theorem squareHinge_integral (a x : ℝ) : (∫ t in a..x, hingeSlope a t) = squareHinge a x := by
  rcases le_total a x with hx | hx
  · have hp (t : ℝ) : HasDerivAt (fun z : ℝ ↦ (z-a)^2) (2*(t-a)) t := by
      convert (((hasDerivAt_id t).sub_const a).pow 2) using 1 <;> first | rfl | simp
    calc
      _ = ∫ t in a..x, 2*(t-a) := intervalIntegral.integral_congr_Ioo_of_le hx
        (fun t ht ↦ by simp [hingeSlope, max_eq_left (sub_nonneg.mpr ht.1.le)])
      _ = (x-a)^2-(a-a)^2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hp t) (by apply Continuous.intervalIntegrable; fun_prop)
      _ = _ := by simp [squareHinge, max_eq_left (sub_nonneg.mpr hx)]
  · rw [intervalIntegral.integral_symm x a]
    have hzero : (∫ t in x..a, hingeSlope a t) = ∫ _t in x..a, (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hx (fun t ht ↦ by
        simp [hingeSlope, max_eq_right (sub_nonpos.mpr ht.2.le)])
    rw [hzero]
    simp [squareHinge, max_eq_right (sub_nonpos.mpr hx)]

theorem squareHinge_pair (a : ℝ) : primitivePair (squareHinge a) (hingeSlope a) (hingeField a) := by
  refine ⟨hingeField_bound a, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hc := hingeSlope_continuous a
    rw [show squareHinge a = (fun z ↦ ∫ t in a..z, hingeSlope a t) from
      funext (fun z ↦ (squareHinge_integral a z).symm)]
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  · rw [← hingeSlope_integral a x, ← hingeSlope_integral a y]
    exact intervalIntegral.integral_interval_sub_left ((hingeField_bound a).interval a y)
      ((hingeField_bound a).interval a x)

def cellQuadratic (f : ℝ → ℝ) : Prop :=
  ∀ j : ℤ, ∃ a b c : ℝ, ∀ x ∈ Icc ((j:ℝ)/10000) (((j:ℝ)+1)/10000),
    f x = a*x^2+b*x+c

structure Block where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  curvature : ℝ → ℝ
  regular : primitivePair value slope curvature
  continuousSlope : Continuous slope
  quadratic : cellQuadratic value

theorem Block.smooth (f : Block) : ContDiff ℝ 1 f.value := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x ↦ (f.regular.slope x).differentiableAt, ?_⟩
  rw [show deriv f.value = f.slope from funext fun x ↦ (f.regular.slope x).deriv]
  exact f.continuousSlope

def Block.add (f g : Block) : Block where
  value x := f.value x + g.value x
  slope x := f.slope x + g.slope x
  curvature x := f.curvature x + g.curvature x
  regular := by
    refine ⟨?_, fun x ↦ (f.regular.slope x).add (g.regular.slope x), fun x y ↦ ?_⟩
    · obtain ⟨hf, A, hA⟩ := f.regular.fieldBound
      obtain ⟨hg, B, hB⟩ := g.regular.fieldBound
      exact ⟨hf.add hg, A+B, fun x ↦ (abs_add_le _ _).trans (add_le_add (hA x) (hB x))⟩
    · rw [intervalIntegral.integral_add (f.regular.fieldBound.interval x y)
        (g.regular.fieldBound.interval x y), ← f.regular.slope_sub, ← g.regular.slope_sub]
      ring
  continuousSlope := f.continuousSlope.add g.continuousSlope
  quadratic := by
    intro j
    obtain ⟨a,b,c,h⟩ := f.quadratic j
    obtain ⟨a',b',c',h'⟩ := g.quadratic j
    exact ⟨a+a', b+b', c+c', fun x hx ↦ by dsimp only; rw [h x hx, h' x hx]; ring⟩

def Block.scale (s : ℝ) (f : Block) : Block where
  value x := s * f.value x
  slope x := s * f.slope x
  curvature x := s * f.curvature x
  regular := by
    refine ⟨?_, fun x ↦ (f.regular.slope x).const_mul s, fun x y ↦ ?_⟩
    · obtain ⟨hf, A, hA⟩ := f.regular.fieldBound
      exact ⟨measurable_const.mul hf, |s| * A, fun x ↦ by
        dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg s)⟩
    · rw [intervalIntegral.integral_const_mul, ← f.regular.slope_sub]
      ring
  continuousSlope := continuous_const.mul f.continuousSlope
  quadratic := by
    intro j
    obtain ⟨a,b,c,h⟩ := f.quadratic j
    exact ⟨s*a, s*b, s*c, fun x hx ↦ by dsimp only; rw [h x hx]; ring⟩

def Block.reflect (f : Block) : Block where
  value x := f.value (1-x)
  slope x := -f.slope (1-x)
  curvature x := f.curvature (1-x)
  regular := by
    refine ⟨?_, fun x ↦ ?_, fun x y ↦ ?_⟩
    · obtain ⟨hf, A, hA⟩ := f.regular.fieldBound
      exact ⟨hf.comp (measurable_const.sub measurable_id), A, fun x ↦ hA (1-x)⟩
    · convert (f.regular.slope (1-x)).comp x ((hasDerivAt_id x).const_sub 1) using 1 <;> first | rfl | simp
    · rw [intervalIntegral.integral_comp_sub_left, ← f.regular.slope_sub]
      ring
  continuousSlope := (f.continuousSlope.comp (continuous_const.sub continuous_id)).neg
  quadratic := by
    intro j
    obtain ⟨a,b,c,h⟩ := f.quadratic (9999-j)
    refine ⟨a, -2*a-b, a+b+c, fun x hx ↦ ?_⟩
    have hy : 1-x ∈ Icc (((9999-j:ℤ):ℝ)/10000) ((((9999-j:ℤ):ℝ)+1)/10000) := by
      push_cast
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    dsimp only
    rw [h (1-x) hy]
    ring

def Block.sub (f g : Block) : Block := f.add (Block.scale (-1) g)

theorem Block.sub_apply (f g : Block) (x : ℝ) : (f.sub g).value x = f.value x-g.value x := by
  change f.value x + (-1)*g.value x = _
  ring

def affine (s c : ℝ) : Block where
  value x := s*x+c
  slope _ := s
  curvature _ := 0
  regular := by
    refine ⟨⟨measurable_const, 0, fun _ ↦ by simp⟩, fun x ↦ ?_, fun x y ↦ by simp⟩
    simpa using (((hasDerivAt_id x).const_mul s).add_const c)
  continuousSlope := continuous_const
  quadratic := fun _ ↦ ⟨0,s,c,fun x _ ↦ by ring⟩

def onGrid (j : ℤ) : Block where
  value := squareHinge ((j:ℝ)/10000)
  slope := hingeSlope ((j:ℝ)/10000)
  curvature := hingeField ((j:ℝ)/10000)
  regular := squareHinge_pair _
  continuousSlope := hingeSlope_continuous _
  quadratic := by
    intro i
    by_cases hi : j ≤ i
    · have hji : (j:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi
      refine ⟨1, -2*((j:ℝ)/10000), ((j:ℝ)/10000)^2, fun x hx ↦ ?_⟩
      have hle : (j:ℝ)/10000 ≤ x := by linarith [hx.1]
      rw [squareHinge, max_eq_left (sub_nonneg.mpr hle)]
      ring
    · have hn : i+1 ≤ j := by omega
      have hji : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hn
      refine ⟨0,0,0,fun x hx ↦ ?_⟩
      have hle : x ≤ (j:ℝ)/10000 := by linarith [hx.2]
      simp [squareHinge, max_eq_right (sub_nonpos.mpr hle)]

def offset (j : ℤ) : ℝ := (5000+(j:ℝ))/10000

def oddBend (j : ℤ) : Block := (onGrid (5000+j)).sub (onGrid (5000+j)).reflect

theorem oddBend_apply (j : ℤ) (x : ℝ) :
    (oddBend j).value x = squareHinge (offset j) x - squareHinge (offset j) (1-x) := by
  rw [oddBend, Block.sub_apply]
  simp [onGrid, Block.reflect, offset]

end SourceSpline
end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory
open AquilaSpline.SourceSpline

namespace AquilaSpline
namespace Fit

structure Panel where
  lo : ℤ
  hi : ℤ
  curve : ℚ

def panels : List Panel :=
  [⟨2,3,7449/8192⟩, ⟨3,5,248371/425984⟩, ⟨5,8,2889/8192⟩,
   ⟨8,12,6223/32768⟩, ⟨12,20,145/2048⟩, ⟨20,28,497/32768⟩,
   ⟨28,40,-3/8192⟩, ⟨40,52,-111/16384⟩, ⟨52,60,-42555/1703936⟩,
   ⟨60,64,-2419/32768⟩]

def node (j : ℤ) : ℝ := j/4

def bend (j : ℤ) (t : ℝ) := squareHinge (node j) t - squareHinge (node j) (-t)

def ordinate : List Panel → ℝ → ℝ
  | [], _ => 0
  | p :: ps, t => p.curve/2 * (bend p.lo t - bend p.hi t) + ordinate ps t

def B (t : ℝ) := -t + ordinate panels t

def eps : ℝ := 1/5000

def profile (x : ℝ) := eps * B ((x-1/2)/eps)

def panelBlock : List Panel → Block
  | [] => affine 0 0
  | p::ps => (Block.scale ((p.curve:ℝ)/2)
      ((oddBend (2500*p.lo)).sub (oddBend (2500*p.hi)))).add (panelBlock ps)

def standardBlock := (affine (-1) (1/2)).add (panelBlock panels)

theorem bend_block (j : ℤ) (y : ℝ) : (oddBend (2500*j)).value (y+1/2) = bend j y := by
  rw [oddBend_apply, bend]
  simp only [squareHinge, offset, node, Int.cast_mul, Int.cast_ofNat]
  ring_nf

theorem panelBlock_value (ps : List Panel) (y : ℝ) : (panelBlock ps).value (y+1/2) = ordinate ps y := by
  induction ps with
  | nil => simp [panelBlock,affine,ordinate]
  | cons p ps ih =>
    change (p.curve:ℝ)/2 * ((oddBend (2500*p.lo)).sub (oddBend (2500*p.hi))).value (y+1/2) +
      (panelBlock ps).value (y+1/2) = _
    rw [Block.sub_apply, bend_block, bend_block, ih]
    rfl

theorem B_eq_block (y : ℝ) : B y = standardBlock.value (y+1/2) := by
  change -y + ordinate panels y = (-1)*(y+1/2)+1/2+(panelBlock panels).value (y+1/2)
  rw [panelBlock_value]
  ring

theorem profile_eq_block (x : ℝ) : profile x = eps * standardBlock.value (5000*x-4999/2) := by
  rw [profile, B_eq_block]
  congr 2
  unfold eps
  ring

theorem ordinate_odd (ps : List Panel) (y : ℝ) : ordinate ps (-y) = -ordinate ps y := by
  induction ps with
  | nil => simp [ordinate]
  | cons p ps ih => simp only [ordinate,ih,bend,neg_neg]; ring

theorem B_odd (y : ℝ) : B (-y) = -B y := by rw [B,B,ordinate_odd]; ring

theorem profile_odd (x : ℝ) : profile (1-x) = -profile x := by
  rw [profile,profile,show (1-x-1/2)/eps = -((x-1/2)/eps) by ring, B_odd]
  ring

def admissible (ps : List Panel) : Prop := ∀ p ∈ ps, 2 ≤ p.lo ∧ p.lo ≤ p.hi ∧ p.hi ≤ 64

theorem panels_admissible : admissible panels := by norm_num [admissible, panels]

theorem bend_center {j : ℤ} (hj : 2 ≤ j) {y : ℝ} (hy : |y| ≤ 1/2) : bend j y = 0 := by
  have hh : (2:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have h₁ : y-node j ≤ 0 := by unfold node; linarith
  have h₂ : -y-node j ≤ 0 := by unfold node; linarith
  simp [bend,squareHinge,max_eq_right h₁,max_eq_right h₂]

theorem ordinate_center (ps : List Panel) (hc : admissible ps) {y : ℝ} (hy : |y| ≤ 1/2) :
    ordinate ps y = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hl,hh,_⟩ := hc p (by simp)
    rw [ordinate, bend_center hl hy, bend_center (hl.trans hh) hy,
      ih (fun q hq ↦ hc q (List.mem_cons_of_mem _ hq))]
    ring

theorem profile_center (x : ℝ) (hx : |x-1/2| ≤ (1/10000 : ℝ)) : profile x = 1/2-x := by
  have hy : |(x-1/2)/eps| ≤ 1/2 := by rw [abs_div]; norm_num [eps]; linarith
  rw [profile, B, ordinate_center panels panels_admissible hy]
  unfold eps
  ring

def area : List Panel → ℚ
  | [] => 0
  | p::ps => p.curve*(p.hi-p.lo)/4 + area ps

def twiceMoment : List Panel → ℚ
  | [] => 0
  | p::ps => p.curve*((p.hi:ℚ)^2-(p.lo:ℚ)^2)/16 + twiceMoment ps

theorem area_panels : area panels = 1 := by norm_num [panels,area]

theorem moment_panels : twiceMoment panels = 0 := by norm_num [panels,twiceMoment]

theorem bend_right {j : ℤ} (hj : 2 ≤ j) (hk : j ≤ 64) {y : ℝ} (hy : 16 ≤ y) :
    bend j y = (y-node j)^2 := by
  have hl : (2:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hu : (j:ℝ) ≤ (64:ℝ) := by exact_mod_cast hk
  have h₁ : 0 ≤ y-node j := by unfold node; linarith
  have h₂ : -y-node j ≤ 0 := by unfold node; linarith
  simp [bend,squareHinge,max_eq_left h₁,max_eq_right h₂]

theorem ordinate_right (ps : List Panel) (hc : admissible ps) {y : ℝ} (hy : 16 ≤ y) :
    ordinate ps y = (area ps:ℝ)*y - (twiceMoment ps:ℝ)/2 := by
  induction ps with
  | nil => simp [ordinate,area,twiceMoment]
  | cons p ps ih =>
    obtain ⟨hl,hh,hu⟩ := hc p (by simp)
    rw [ordinate, bend_right hl (hh.trans hu) hy, bend_right (hl.trans hh) hu hy,
      ih (fun q hq ↦ hc q (List.mem_cons_of_mem _ hq))]
    simp only [area,twiceMoment,node]
    push_cast
    ring

theorem B_right {y : ℝ} (hy : 16 ≤ y) : B y = 0 := by
  rw [B, ordinate_right panels panels_admissible hy, area_panels, moment_panels]
  norm_num

theorem B_left {y : ℝ} (hy : y ≤ -16) : B y = 0 := by
  have h := B_right (y := -y) (by linarith)
  rwa [B_odd, neg_eq_zero] at h

theorem profile_support_tight :
    Function.support profile ⊆ Icc (1/2-16*eps) (1/2+16*eps) := by
  intro x hx
  change profile x ≠ 0 at hx
  constructor
  · by_contra! h
    have hy : (x-1/2)/eps ≤ -16 := by unfold eps at h ⊢; linarith
    exact hx (by rw [profile,B_left hy,mul_zero])
  · by_contra! h
    have hy : 16 ≤ (x-1/2)/eps := by unfold eps at h ⊢; linarith
    exact hx (by rw [profile,B_right hy,mul_zero])

theorem profile_support : Function.support profile ⊆ Icc (1/100:ℝ) (99/100:ℝ) :=
  profile_support_tight.trans (Icc_subset_Icc (by norm_num [eps]) (by norm_num [eps]))

theorem profile_contDiff : ContDiff ℝ 1 profile := by
  rw [show profile = fun x ↦ eps*standardBlock.value (5000*x-4999/2) from funext profile_eq_block]
  exact contDiff_const.mul (standardBlock.smooth.comp (by fun_prop))

theorem profile_knots : ∃ k : ℕ, 0 < k ∧ ∃ t : Fin (k+1) → ℝ, StrictMono t ∧
    t 0 = 0 ∧ t (Fin.last k) = 1 ∧ ∀ i : Fin k, ∃ a b c : ℝ, ∀ x ∈ Icc (t i.castSucc) (t i.succ),
      profile x = a*x^2+b*x+c := by
  refine ⟨50000000,by norm_num,fun i ↦ (i.val:ℝ)/50000000, ?_, by norm_num, by norm_num, ?_⟩
  · intro i j hij
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num)
  · intro i
    obtain ⟨a,b,c,h⟩ := standardBlock.quadratic ((i.val:ℤ)-24995000)
    refine ⟨eps*5000^2*a,eps*(5000*b-5000*4999*a),eps*(a*(4999/2)^2-b*(4999/2)+c),?_⟩
    intro x hx
    have hy : 5000*x-4999/2 ∈
        Icc ((((i.val:ℤ)-24995000:ℤ):ℝ)/10000) (((((i.val:ℤ)-24995000:ℤ):ℝ)+1)/10000) := by
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hx
      push_cast
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [profile_eq_block, h _ hy]
    ring

theorem profile_pair : primitivePair profile
    (fun x ↦ eps*5000*standardBlock.slope (5000*x-4999/2))
    (fun x ↦ eps*5000^2*standardBlock.curvature (5000*x-4999/2)) := by
  let p := standardBlock.regular
  obtain ⟨hm,C,hC⟩ := p.fieldBound
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨measurable_const.mul (hm.comp ((measurable_const.mul measurable_id).sub measurable_const)),
      |eps*5000^2| * C, fun x ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  · intro x
    rw [show profile = fun x ↦ eps*standardBlock.value (5000*x-4999/2) from funext profile_eq_block]
    have hh : HasDerivAt (fun y : ℝ ↦ 5000*y-4999/2) 5000 x := by
      simpa using (((hasDerivAt_id x).const_mul 5000).sub_const (4999/2))
    convert ((p.slope _).comp x hh).const_mul eps using 1 <;> first | rfl | ring
  · intro x y
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_sub _
      (by norm_num : (5000:ℝ) ≠ 0), ← p.slope_sub]
    simp only [smul_eq_mul]
    ring

end Fit
end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory
open AquilaSpline.SourceSpline

namespace AquilaSpline
namespace Fit

abbrev JumpIndex := Fin 11 × Bool

def placeNum : Fin 11 → ℤ := ![2,3,5,8,12,20,28,40,52,60,64]

def changeNum : Fin 11 → ℤ := ![1549392,-555908,-392572,-277316,-202956,-94796,
  -26468,-10920,-31011,-83233,125788]

def place (i : JumpIndex) : ℝ := if i.2 then node (placeNum i.1) else -node (placeNum i.1)

def change (i : JumpIndex) : ℝ := (changeNum i.1 : ℝ)/1703936

theorem mirror_square (y : ℝ) : max (-y) 0 ^ 2 = y^2-max y 0 ^ 2 := by
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy,max_eq_left (neg_nonneg.mpr hy)]
    ring
  · rw [max_eq_left hy,max_eq_right (neg_nonpos.mpr hy)]
    ring

theorem bend_rewrite (j : ℤ) (y : ℝ) : bend j y =
    max (y-node j) 0 ^ 2 + max (y+node j) 0 ^ 2-(y+node j)^2 := by
  rw [bend,squareHinge,squareHinge,show -y-node j = -(y+node j) by ring,mirror_square]
  ring

theorem B_hinges (y : ℝ) : B y = ∑ i : JumpIndex,
    (change i/2) * max (y-place i) 0 ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,place,B,ordinate,panels,change,bend_rewrite,node,Fin.sum_univ_succ]
  norm_num [changeNum,placeNum]
  ring

theorem B_hinges_rev (y : ℝ) : B y = ∑ i : JumpIndex,
    (-change i/2) * max (place i-y) 0 ^ 2 := by
  rw [← neg_neg (B y), ← B_odd, B_hinges]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,change,place,Bool.false_eq_true,ite_true,ite_false]
  rw [show -y - -node (placeNum i) = node (placeNum i)-y by ring,
    show -y-node (placeNum i) = -node (placeNum i)-y by ring]
  ring

theorem change_sum : ∑ i : JumpIndex, change i = 0 := by
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,change,changeNum,Fin.sum_univ_succ]

theorem change_place_sum : ∑ i : JumpIndex, change i * place i = 0 := by
  rw [Fintype.sum_prod_type]
  simp [change,place]

def B1 (x : ℝ) : ℝ := ∑ i : JumpIndex, change i * max (x-place i) 0

def B2 (x : ℝ) : ℝ := ∑ i : JumpIndex, change i * (if place i < x then 1 else 0)

theorem B1_rev (x : ℝ) : B1 x = ∑ i : JumpIndex, change i * max (place i-x) 0 := by
  have hl (a : ℝ) : max (x-a) 0 = max (a-x) 0 + (x-a) := by
    rcases le_total x a with h | h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
      ring
  unfold B1
  simp_rw [hl,mul_add,mul_sub]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,change_sum,change_place_sum]
  ring

theorem B2_rev (x : ℝ) : B2 x = ∑ i : JumpIndex, -change i * (if x ≤ place i then 1 else 0) := by
  have hl (a : ℝ) : (if a < x then 1 else 0 : ℝ) = 1 - (if x ≤ a then 1 else 0) := by
    rcases lt_or_ge a x with h | h
    · simp [h,h.not_ge]
    · simp [h,h.not_gt]
  unfold B2
  simp_rw [hl,mul_sub,mul_one,neg_mul]
  rw [Finset.sum_sub_distrib,change_sum,Finset.sum_neg_distrib,zero_sub]

theorem corr_B (t : ℝ) : corrReal B t = ∑ i : JumpIndex, ∑ j : JumpIndex,
    -(change i*change j) * max (place j-place i-t) 0 ^ 5 / 120 :=
  quadratic_corr _ place change B B_hinges B_hinges_rev t

theorem corr_B1 (t : ℝ) : corrReal B1 t = ∑ i : JumpIndex, ∑ j : JumpIndex,
    (change i*change j) * max (place j-place i-t) 0 ^ 3 / 6 :=
  affine_corr _ place change B1 (fun x ↦ by simp [B1]) (fun x ↦ by simpa using B1_rev x) t

theorem corr_B2 (t : ℝ) : corrReal B2 t = ∑ i : JumpIndex, ∑ j : JumpIndex,
    -(change i*change j) * max (place j-place i-t) 0 :=
  step_corr _ place change B2 (fun _ ↦ rfl) B2_rev t

end Fit
end AquilaSpline

end
end
