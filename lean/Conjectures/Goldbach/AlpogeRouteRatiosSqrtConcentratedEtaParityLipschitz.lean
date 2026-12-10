import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaNormalizedMomentLipschitz.Bounds

/-!
# A fixed-window Lipschitz bound for the parity energy

First polarize the difference of squares. The two product errors are
equal after reflecting the binomial index, so a single weighted sum
suffices. The tent density gives a probability measure on the interval.

The pointwise input is EtaMoment.bounds by fboostr (5da742999).
The interval-mass calculation is adapted from galanodelz,
RedBGouRatiosTruePrimePairFloor/ArithmeticAux1, triangle_integral
(b073bab28, Apache-2.0).
-/

open MeasureTheory Set
open scoped ComplexConjugate
namespace FixedParityLipschitz
noncomputable section


abbrev Family := ℕ → ℝ → ℂ

def pol (x y : ℂ) := ‖x+y‖^2 - ‖x-y‖^2

theorem pol_eq (x y : ℂ) : pol x y = 4 * (x * conj y).re := by
  rw [pol, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
  ring

theorem pol_bound (x y : ℂ) : |pol x y| ≤ 4 * (‖x‖ * ‖y‖) := by
  rw [pol_eq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  gcongr
  simpa only [norm_mul, Complex.norm_conj] using Complex.abs_re_le_norm (x * conj y)

theorem pol_diff (x y x' y' : ℂ) :
    |pol x y - pol x' y'| ≤ 4 * (‖x-x'‖ * ‖y‖ + ‖x'‖ * ‖y-y'‖) := by
  have h : pol x y - pol x' y' = pol (x-x') y + pol x' (y-y') := by
    simp only [pol_eq, map_sub, sub_mul, mul_sub, Complex.sub_re]
    ring
  rw [h, mul_add]
  exact (abs_add_le _ _).trans (add_le_add (pol_bound _ _) (pol_bound _ _))

def left (θ : ℝ) := Complex.exp (-((Real.pi*θ : ℝ) : ℂ)*Complex.I)
def right (θ : ℝ) := Complex.exp (((Real.pi*θ : ℝ) : ℂ)*Complex.I)
def block (F : Family) (θ : ℝ) :=
  ∑ j ∈ Finset.range 65, (Nat.choose 64 j : ℝ) *
    pol (left θ * F j θ) (right θ * F (64-j) (-θ))
def weight (B A : ℕ → ℝ) (j : ℕ) := (Nat.choose 64 j : ℝ)*B j*A (64-j)
def scale (c : ℝ) (F : Family) : Family := fun j θ => (c : ℂ) * F j θ

theorem left_unit (θ : ℝ) : ‖left θ‖ = 1 := by
  rw [left, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
theorem right_unit (θ : ℝ) : ‖right θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem scaled_pol (c : ℝ) (a b x y : ℂ) :
    pol (a * ((c : ℂ)*x)) (b * ((c : ℂ)*y)) = c^2 * pol (a*x) (b*y) := by
  rw [mul_left_comm a (c : ℂ), mul_left_comm b (c : ℂ), pol, pol, ← mul_add, ← mul_sub,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  ring

theorem scaled_block (c : ℝ) (F : Family) (θ : ℝ) :
    block (scale c F) θ = c^2 * block F θ := by
  rw [block, block, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [scale, scale, scaled_pol]
  ring

theorem block_bound {F : Family} {A : ℕ → ℝ} (hf : ∀ j θ, ‖F j θ‖ ≤ A j) (θ : ℝ) :
    |block F θ| ≤ 4 * ∑ j ∈ Finset.range 65, weight A A j := by
  rw [block, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (pol_bound _ _) (Nat.cast_nonneg _)).trans ?_
  rw [norm_mul, norm_mul, left_unit, right_unit, one_mul, one_mul, weight]
  have h := mul_le_mul (hf j θ) (hf (64-j) (-θ)) (norm_nonneg _)
    ((norm_nonneg _).trans (hf j θ))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
    (Nat.cast_nonneg _)).trans_eq (by ring)

theorem block_change {F G : Family} {A B : ℕ → ℝ} {d : ℝ}
    (hf : ∀ j θ, ‖F j θ‖ ≤ A j) (hg : ∀ j θ, ‖G j θ‖ ≤ A j)
    (hd : ∀ j θ, ‖F j θ - G j θ‖ ≤ B j*d) (θ : ℝ) :
    |block F θ - block G θ| ≤ 8*d * ∑ j ∈ Finset.range 65, weight B A j := by
  rw [block, block, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range 65, 4*d * (weight B A j + weight B A (64-j)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ 64 := by have := Finset.mem_range.mp hj; omega
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      refine (mul_le_mul_of_nonneg_left (pol_diff _ _ _ _) (Nat.cast_nonneg _)).trans ?_
      rw [← mul_sub, ← mul_sub]
      simp only [norm_mul, left_unit, right_unit, one_mul]
      have h₁ := mul_le_mul (hd j θ) (hf (64-j) (-θ)) (norm_nonneg _)
        ((norm_nonneg _).trans (hd j θ))
      have h₂ := mul_le_mul (hg j θ) (hd (64-j) (-θ)) (norm_nonneg _)
        ((norm_nonneg _).trans (hg j θ))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
        (by norm_num : (0:ℝ) ≤ 4)) (Nat.cast_nonneg _)).trans_eq ?_
      rw [weight, weight, Nat.choose_symm hj', Nat.sub_sub_self hj']
      ring
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have href : (∑ j ∈ Finset.range 65, weight B A (64-j)) =
          ∑ j ∈ Finset.range 65, weight B A j := Finset.sum_range_reflect (weight B A) 65
      rw [href]
      ring


variable {ι : Type*}

def form (s : Finset ι) (sign : ι → ℝ) (F : ι → Family) (θ : ℝ) :=
  (1-|θ|) * ∑ i ∈ s, sign i * block (F i) θ

theorem form_scale (s : Finset ι) (sign : ι → ℝ) (F : ι → Family) (c θ : ℝ) :
    form s sign (fun i => scale c (F i)) θ = c^2 * form s sign F θ := by
  unfold form
  rw [mul_left_comm (c^2)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [scaled_block, mul_left_comm]

theorem block_meas {F : Family} (hf : ∀ j, Measurable (F j)) :
    Measurable (block F) := by
  unfold block pol left right
  fun_prop

theorem form_int {s : Finset ι} {sign : ι → ℝ} {F : ι → Family} {A : ι → ℕ → ℝ}
    (hm : ∀ i ∈ s, ∀ j, Measurable (F i j))
    (hf : ∀ i ∈ s, ∀ j θ, ‖F i j θ‖ ≤ A i j) :
    IntegrableOn (form s sign F) (Icc (-1 : ℝ) 1) := by
  have hb : IntegrableOn (fun θ => ∑ i ∈ s, sign i * block (F i) θ)
      (Icc (-1 : ℝ) 1) := by
    refine integrable_finsetSum _ fun i hi => ?_
    apply Integrable.const_mul
    refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
      (block_meas (hm i hi)).aestronglyMeasurable
      (4 * ∑ j ∈ Finset.range 65, weight (A i) (A i) j) ?_
    exact Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact block_bound (hf i hi) θ
  apply hb.bdd_mul (c := 1) (show AEStronglyMeasurable (fun θ : ℝ => 1-|θ|)
    (volume.restrict (Icc (-1 : ℝ) 1)) by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (abs_le.mpr hθ))]
  exact sub_le_self _ (abs_nonneg _)

theorem triangle_integral : ∫ ξ in (-1 : ℝ)..1, (1 - |ξ|) = 1 := by
  have hc : Continuous fun ξ : ℝ => 1 - |ξ| := continuous_const.sub continuous_abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1)]
  have h1 : ∫ ξ in (-1 : ℝ)..0, (1 - |ξ|) = ∫ ξ in (-1 : ℝ)..0, (1 + ξ) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonpos hξ.2]
    ring
  have h2 : ∫ ξ in (0 : ℝ)..1, (1 - |ξ|) = ∫ ξ in (0 : ℝ)..1, (1 - ξ) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hξ
    simp only [abs_of_nonneg hξ.1]
  have h3 : ∫ ξ in (-1 : ℝ)..0, (1 + ξ) = 1 / 2 := by
    have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt (fun y : ℝ => y + y * y / 2) (1 + x) x := by
      intro x _
      have h := (hasDerivAt_id' x).add (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2)
      exact h.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add continuous_id).intervalIntegrable _ _)]
    norm_num
  have h4 : ∫ ξ in (0 : ℝ)..1, (1 - ξ) = 1 / 2 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => y - y * y / 2) (1 - x) x := by
      intro x _
      have h := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2)
      exact h.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  rw [h1, h2, h3, h4]
  norm_num



theorem integral_gap {s : Finset ι} {sign : ι → ℝ} {F G : ι → Family} {A B : ι → ℕ → ℝ}
    {d : ℝ} (hs : ∀ i ∈ s, |sign i| ≤ 1)
    (hm : ∀ i ∈ s, ∀ j, Measurable (F i j)) (hm' : ∀ i ∈ s, ∀ j, Measurable (G i j))
    (hf : ∀ i ∈ s, ∀ j θ, ‖F i j θ‖ ≤ A i j)
    (hg : ∀ i ∈ s, ∀ j θ, ‖G i j θ‖ ≤ A i j)
    (hfg : ∀ i ∈ s, ∀ j θ, ‖F i j θ - G i j θ‖ ≤ B i j*d) :
    |(∫ θ in Icc (-1 : ℝ) 1, form s sign F θ) -
      (∫ θ in Icc (-1 : ℝ) 1, form s sign G θ)| ≤
      8*d * ∑ i ∈ s, ∑ j ∈ Finset.range 65, weight (B i) (A i) j := by
  let C := 8*d * ∑ i ∈ s, ∑ j ∈ Finset.range 65, weight (B i) (A i) j
  have hi : IntegrableOn (fun θ : ℝ => (1 - |θ|) * C) (Icc (-1 : ℝ) 1) :=
    (show Continuous (fun θ : ℝ => (1 - |θ|) * C) by fun_prop).integrableOn_Icc
  rw [← integral_sub (form_int hm hf) (form_int hm' hg), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    dsimp only [form, C]
    have h₀ := sub_nonneg.mpr (abs_le.mpr hθ)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg h₀, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ h₀
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi'
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs i hi')).trans
      (block_change (hf i hi') (hg i hi') (hfg i hi') θ)
  · rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), triangle_integral, one_mul]


def waveSum (m : ℝ → ℕ) (u : ℝ) :=
  ∑' γ : ℝ, (m γ : ℂ) * ZeroLaplace.wave γ u

def count (m : ℝ → ℕ) := ∑' γ : ℝ, (m γ : ℝ)

/-- This step also covers the default value of the infinite sum outside
its domain of convergence. No zero-location hypothesis is necessary. -/
theorem wave_estimate (m : ℝ → ℕ) :
    Measurable (waveSum m) ∧ ∀ u, ‖waveSum m u‖ ≤ count m := by
  have hn (γ u : ℝ) : ‖(m γ : ℂ) * ZeroLaplace.wave γ u‖ = (m γ : ℝ) := by
    rw [norm_mul, Complex.norm_natCast, ZeroLaplace.wave_norm, mul_one]
  by_cases hm : Summable (fun γ : ℝ => (m γ : ℝ))
  · constructor
    · apply Continuous.measurable
      exact continuous_tsum (f := fun γ u => (m γ : ℂ) * ZeroLaplace.wave γ u)
        (fun γ => by unfold ZeroLaplace.wave; fun_prop) hm (fun γ u => (hn γ u).le)
    · intro u
      have hs : Summable (fun γ : ℝ => ‖(m γ : ℂ) * ZeroLaplace.wave γ u‖) := by
        simp only [hn]; exact hm
      exact (norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr fun γ => hn γ u)
  · have hz : waveSum m = fun _ => 0 := by
      funext u
      apply tsum_eq_zero_of_not_summable
      intro hs
      have h := hs.norm
      simp only [hn] at h
      exact hm h
    rw [hz, count, tsum_eq_zero_of_not_summable hm]
    simp

def raw (N a : ℝ) (m : ℝ → ℕ) (v : ℝ) : Family :=
  fun j θ => EtaMoment.J N j θ a v (waveSum m)

def amp (m : ℝ → ℕ) (j : ℕ) :=
  (count m+5/4)*(j.factorial : ℝ)/(84 : ℝ)^(j+1)
def slope (m : ℝ → ℕ) (j : ℕ) :=
  (((j+1:ℕ):ℝ)/(84*Real.exp 1))^(j+1)*(count m+2)/4

theorem raw_meas (N a : ℝ) (m : ℝ → ℕ) (v : ℝ) (j : ℕ) :
    Measurable (raw N a m v j) := by
  have hm := (wave_estimate m).1
  unfold raw EtaMoment.J
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry ZeroLaplace.gap ZeroLaplace.density EtaMoment.weight
    AnchoredDecay.X AnchoredDecay.c
  fun_prop

theorem raw_bounds {N a η ξ : ℝ} (m : ℝ → ℕ) (hN : 0 < N) (ha : 0 ≤ a)
    (he : 0 < η) (he' : η ≤ 1/16) (hx : 0 < ξ) (hx' : ξ ≤ 1/16) (j : ℕ) (θ : ℝ) :
    ‖scale (N^η) (raw N a m η) j θ‖ ≤ amp m j ∧
    ‖scale (N^η) (raw N a m η) j θ - scale (N^ξ) (raw N a m ξ) j θ‖ ≤
      slope m j * |η-ξ| :=
  EtaMoment.bounds (θ := θ) j hN ha he he' hx hx' (waveSum m)
    (wave_estimate m).1 (wave_estimate m).2


theorem scaled_integral {N : ℝ} (hN : 0 < N) (s : Finset ι) (sign : ι → ℝ)
    (F : ι → Family) (v : ℝ) :
    (∫ θ in Icc (-1 : ℝ) 1, form s sign (fun i => scale (N^v) (F i)) θ) =
      N^(2*v) * (∫ θ in Icc (-1 : ℝ) 1, form s sign F θ) := by
  simp_rw [form_scale]
  rw [integral_const_mul, two_mul, Real.rpow_add hN, sq]

theorem combine {N η ξ : ℝ} (hN : 0 < N) (s : Finset ι) (sign a : ι → ℝ)
    (m : ι → ℝ → ℕ) (hs : ∀ i ∈ s, |sign i| ≤ 1) (ha : ∀ i ∈ s, 0 ≤ a i)
    (he : 0 < η) (he' : η ≤ 1/16) (hx : 0 < ξ) (hx' : ξ ≤ 1/16) :
    |N^(2*η) * (∫ θ in Icc (-1 : ℝ) 1, form s sign (fun i => raw N (a i) (m i) η) θ) -
     N^(2*ξ) * (∫ θ in Icc (-1 : ℝ) 1, form s sign (fun i => raw N (a i) (m i) ξ) θ)| ≤
      8*|η-ξ| * ∑ i ∈ s, ∑ j ∈ Finset.range 65, weight (slope (m i)) (amp (m i)) j := by
  rw [← scaled_integral hN, ← scaled_integral hN]
  refine integral_gap (A := fun i => amp (m i)) (B := fun i => slope (m i)) hs ?_ ?_ ?_ ?_ ?_
  · exact fun i _ j => measurable_const.mul (raw_meas N (a i) (m i) η j)
  · exact fun i _ j => measurable_const.mul (raw_meas N (a i) (m i) ξ j)
  · exact fun i hi j θ => (raw_bounds (m i) hN (ha i hi) he he' hx hx' j θ).1
  · exact fun i hi j θ => (raw_bounds (m i) hN (ha i hi) hx hx' he he' j θ).1
  · exact fun i hi j θ => (raw_bounds (m i) hN (ha i hi) he he' hx hx' j θ).2


end
end FixedParityLipschitz

open FixedParityLipschitz

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaParityLipschitz : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let realForm := fun (q N : ℕ) [NeZero q] (R η θ : ℝ) =>
      (1-|θ|) * ∑ χ ∈ prim q, (χ (-1 : ZMod q)).re *
        ∑ j ∈ Finset.range 65,
          let x := Complex.exp (-((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ j R η θ
          let y := Complex.exp (((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ (64-j) R η (-θ)
          (Nat.choose 64 j : ℝ)*(‖x+y‖^2-‖x-y‖^2)
    let mass := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℝ)
    let amp := fun (j : ℕ) (k : ℝ) =>
      (k+5/4)*(j.factorial : ℝ)/(84 : ℝ)^(j+1)
    let slope := fun (j : ℕ) (k : ℝ) =>
      let p : ℕ := j+1
      ((p : ℝ)/(84*Real.exp 1))^p*(k+2)/4
    GRH → ∀ (q N : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (R η ξ : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 → 0 < ξ → ξ ≤ 1/16 →
        let S := fun u : ℝ => (N : ℝ)^(2*u)*
          (∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, realForm q N R u θ)
        abs (S η-S ξ) ≤
          8*abs (η-ξ)*(∑ χ ∈ prim q, ∑ j ∈ Finset.range 65,
            let k := mass q χ R
            (Nat.choose 64 j : ℝ)*slope j k*amp (64-j) k)) := by
  classical
  dsimp only
  intro _ q N _ _ hN R η ξ _ he he' hx hx'
  let s := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
  let sign := fun χ : DirichletCharacter ℂ q => (χ (-1 : ZMod q)).re
  let a := fun χ : DirichletCharacter ℂ q =>
    (if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1).re
  let m := fun (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
    let z : ℂ := ((1/2+(0:ℝ) : ℝ) : ℂ)+(γ : ℂ)*Complex.I
    if χ.completedLFunction z = 0 ∧ |γ| ≤ R then
      (analyticOrderAt χ.completedLFunction z).toNat else 0
  have hs : ∀ χ ∈ s, |sign χ| ≤ 1 := by
    intro χ _
    rcases χ.even_or_odd with h | h
    · change χ (-1) = 1 at h
      simp [sign,h]
    · change χ (-1) = -1 at h
      simp [sign,h]
  have ha : ∀ χ ∈ s, 0 ≤ a χ := by
    intro χ _
    unfold a
    split <;> simp
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h := combine hn s sign a m hs ha he he' hx hx'
  simp only [form, block, pol, left, right, raw, EtaMoment.J, EtaMoment.weight,
    ZeroLaplace.gap, ZeroLaplace.density, AnchoredDecay.X, AnchoredDecay.c,
    FixedParityLipschitz.weight, FixedParityLipschitz.slope, FixedParityLipschitz.amp,
    FixedParityLipschitz.count, waveSum, ZeroLaplace.wave, sign, a, m, s, mul_assoc] at h ⊢
  exact h
