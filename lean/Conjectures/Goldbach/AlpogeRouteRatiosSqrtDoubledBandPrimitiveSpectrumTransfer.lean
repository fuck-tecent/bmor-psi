import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtExpandedBandFiniteMomentTail
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicStretchedAngularSelector

/-!
# Transfer from truncated moments to the doubled-band primitive spectrum

Specialize the expanded-band estimate at K = 2
(`AlpogeRouteRatiosSqrtExpandedBandFiniteMomentTail`, c7def2a23).
The two linear errors have identical binomial sums by reflection.
Normalization follows from the stretched angular selector (19c6428f2)
at frequency zero. Dirichlet GRH is an explicit hypothesis.
-/

open MeasureTheory Set

namespace DoubledBandTransfer
noncomputable section

def weight (t : ℝ) := (1-|t|/2)/2

def phase (t : ℝ) := Complex.exp (-((2*Real.pi*t : ℝ) : ℂ)*Complex.I)

def row (F : ℕ → ℝ → ℂ) (t : ℝ) :=
  ∑ j ∈ Finset.range 65, (Nat.choose 64 j : ℂ)*F j t*star (F (64-j) (-t))

def cost (A δ : ℕ → ℝ) :=
  ∑ j ∈ Finset.range 65, (Nat.choose 64 j : ℝ)*(2*δ j*A (64-j)+δ j*δ (64-j))

lemma phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  rw [phase, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

lemma weight_nonneg {t : ℝ} (ht : t ∈ Icc (-2:ℝ) 2) : 0 ≤ weight t := by
  have h := abs_le.mpr ht
  unfold weight
  linarith

lemma weight_integral : ∫ t in Icc (-2:ℝ) 2, weight t = 1 := by
  have h := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicStretchedAngularSelector
    2 1 (by decide)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [weight] using h

lemma weight_int : IntegrableOn weight (Icc (-2:ℝ) 2) :=
  (show Continuous weight by unfold weight; fun_prop).integrableOn_Icc

lemma prod_diff {a b c d : ℂ} {x y u v : ℝ}
    (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) (he : ‖a-c‖ ≤ u) (hf : ‖b-d‖ ≤ v) :
    ‖a * star b - c * star d‖ ≤ u*y + v*x + u*v := by
  have hc : ‖c‖ ≤ x + u := by
    calc
      _ = ‖a - (a-c)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a-c‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add ha he
  have h₁ := mul_le_mul he hb (norm_nonneg _) ((norm_nonneg _).trans he)
  have h₂ := mul_le_mul hc hf (norm_nonneg _) ((norm_nonneg _).trans hc)
  rw [show a * star b - c * star d = (a-c) * star b + c * star (b-d) by
    rw [star_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_star, norm_star]
  linarith only [h₁, h₂]

lemma reflected (A δ : ℕ → ℝ) :
    (∑ j ∈ Finset.range 65, (Nat.choose 64 j : ℝ) *
      (δ j*A (64-j) + δ (64-j)*A j + δ j*δ (64-j))) = cost A δ := by
  let f := fun j : ℕ => (Nat.choose 64 j : ℝ) * (δ j * A (64-j))
  have hr : (∑ j ∈ Finset.range 65, (Nat.choose 64 j : ℝ)*(δ (64-j)*A j)) =
      ∑ j ∈ Finset.range 65, f j := by
    refine Eq.trans ?_ (Finset.sum_range_reflect f 65)
    apply Finset.sum_congr rfl
    intro j hj
    have h : j ≤ 64 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    change _ = (Nat.choose 64 (64-j):ℝ)*(δ (64-j)*A (64-(64-j)))
    rw [Nat.choose_symm h, Nat.sub_sub_self h]
  simp only [mul_add, Finset.sum_add_distrib, cost]
  rw [hr]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  ring

lemma row_diff (F G : ℕ → ℝ → ℂ) (A δ : ℕ → ℝ)
    (ha : ∀ j ≤ 64, ∀ t ∈ Icc (-2:ℝ) 2, ‖F j t‖ ≤ A j)
    (he : ∀ j ≤ 64, ∀ t ∈ Icc (-2:ℝ) 2, ‖F j t - G j t‖ ≤ δ j)
    {t : ℝ} (ht : t ∈ Icc (-2:ℝ) 2) :
    ‖row F t - row G t‖ ≤ cost A δ := by
  have ht' : -t ∈ Icc (-2:ℝ) 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [row, row, ← Finset.sum_sub_distrib, ← reflected]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  have h : j ≤ 64 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h' : 64-j ≤ 64 := Nat.sub_le _ _
  rw [mul_assoc, mul_assoc, ← mul_sub, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    (prod_diff (ha j h t ht) (ha _ h' _ ht') (he j h t ht) (he _ h' _ ht'))
    (Nat.cast_nonneg _)

section Spectrum
variable {q : ℕ}
variable (s : Finset (DirichletCharacter ℂ q))
variable (F G : DirichletCharacter ℂ q → ℕ → ℝ → ℂ)
variable (A D : DirichletCharacter ℂ q → ℕ → ℝ)

def density (t : ℝ) : ℝ :=
  weight t * (phase t * ∑ χ ∈ s, χ (-1 : ZMod q) * row (F χ) t).re

lemma density_diff
    (ha : ∀ χ ∈ s, ∀ j ≤ 64, ∀ t ∈ Icc (-2:ℝ) 2, ‖F χ j t‖ ≤ A χ j)
    (he : ∀ χ ∈ s, ∀ j ≤ 64, ∀ t ∈ Icc (-2:ℝ) 2, ‖F χ j t - G χ j t‖ ≤ D χ j)
    {t : ℝ} (ht : t ∈ Icc (-2:ℝ) 2) :
    ‖density s F t - density s G t‖ ≤ weight t * ∑ χ ∈ s, cost (A χ) (D χ) := by
  rw [density, density, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg ht),
    ← Complex.sub_re, ← mul_sub, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg ht)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, phase_norm, one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro χ hχ
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
    (row_diff (F χ) (G χ) (A χ) (D χ) (ha χ hχ) (he χ hχ) ht)

lemma density_meas (hm : ∀ χ ∈ s, ∀ j, Measurable (F χ j)) :
    Measurable (density s F) := by
  unfold density
  refine (show Continuous weight by unfold weight; fun_prop).measurable.mul ?_
  apply Complex.measurable_re.comp
  refine (show Continuous phase by unfold phase; fun_prop).measurable.mul ?_
  apply Finset.measurable_sum
  intro χ hχ
  apply Measurable.const_mul
  unfold row
  apply Finset.measurable_sum
  intro j _
  exact ((hm χ hχ j).const_mul _).mul
    (continuous_star.measurable.comp ((hm χ hχ (64-j)).comp measurable_id.neg))

lemma density_int (hm : ∀ χ ∈ s, ∀ j, Measurable (F χ j))
    (ha : ∀ χ ∈ s, ∀ j ≤ 64, ∀ t ∈ Icc (-2:ℝ) 2, ‖F χ j t‖ ≤ A χ j) :
    IntegrableOn (density s F) (Icc (-2:ℝ) 2) := by
  apply (weight_int.mul_const (∑ χ ∈ s, cost (A χ) (A χ))).mono'
    (density_meas s F hm).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (-2:ℝ)) (b := 2))]
    with t ht
  have h := density_diff s F (fun _ _ _ => 0) A A ha
    (fun χ hχ j hj θ hθ => by simpa using ha χ hχ j hj θ hθ) ht
  have hz : density s (fun _ _ _ => 0) t = 0 := by simp [density, row]
  rwa [hz, sub_zero] at h

lemma transfer (hm : ∀ χ ∈ s, ∀ j, Measurable (F χ j))
    (hn : ∀ χ ∈ s, ∀ j, Measurable (G χ j))
    (ha : ∀ χ ∈ s, ∀ j ≤ 64, ∀ t ∈ Icc (-2:ℝ) 2, ‖F χ j t‖ ≤ A χ j)
    (he : ∀ χ ∈ s, ∀ j ≤ 64, ∀ t ∈ Icc (-2:ℝ) 2, ‖F χ j t - G χ j t‖ ≤ D χ j) :
    |(∫ t in Icc (-2:ℝ) 2, density s F t) - (∫ t in Icc (-2:ℝ) 2, density s G t)| ≤
      ∑ χ ∈ s, cost (A χ) (D χ) := by
  have hg : ∀ χ ∈ s, ∀ j ≤ 64, ∀ t ∈ Icc (-2:ℝ) 2, ‖G χ j t‖ ≤ A χ j + D χ j := by
    intro χ hχ j hj t ht
    calc
      _ = ‖F χ j t - (F χ j t - G χ j t)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans
        (add_le_add (ha χ hχ j hj t ht) (he χ hχ j hj t ht))
  rw [← integral_sub (density_int s F A hm ha)
    (density_int s G (fun χ j => A χ j + D χ j) hn hg), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (weight_int.mul_const (∑ χ ∈ s, cost (A χ) (D χ))) ?_).trans_eq ?_
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      density_diff s F G A D ha he ht
  · rw [integral_mul_const, weight_integral, one_mul]

end Spectrum

-- The set of nonzero amplitudes does not depend on u.  Summability at
-- a single point gives a countable index set for every value of u.
lemma measurable_wave (m : ℝ → ℕ) :
    Measurable (fun u : ℝ =>
      ∑' γ : ℝ, (m γ:ℂ) * Complex.exp (((γ*u : ℝ) : ℂ) * Complex.I)) := by
  let f (γ u : ℝ) := (m γ:ℂ) * Complex.exp (((γ*u : ℝ) : ℂ) * Complex.I)
  change Measurable (fun u => ∑' γ, f γ u)
  by_cases h : ∃ u, Summable (fun γ => f γ u)
  · obtain ⟨a, ha⟩ := h
    let S := Function.support (fun γ => f γ a)
    have : Countable S := ha.countable_support.to_subtype
    have he (u : ℝ) : (∑' γ : S, f γ u) = ∑' γ, f γ u := by
      refine tsum_subtype_eq_of_support_subset (s := S) (f := fun γ => f γ u) ?_
      intro γ hγ
      simp only [S, Function.mem_support, f, ne_eq, mul_eq_zero, Complex.exp_ne_zero,
        or_false] at hγ ⊢
      exact hγ
    simp_rw [← he]
    exact Measurable.tsum (fun γ => (show Continuous (f γ) by unfold f; fun_prop).measurable)
  · push Not at h
    simp_rw [fun u => tsum_eq_zero_of_not_summable (h u)]
    exact measurable_const

lemma measurable_moment (B : ℝ → ℂ) (hB : Measurable B) (N j : ℕ) (η : ℝ) :
    Measurable (fun θ : ℝ =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B u * ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry
  dsimp only
  fun_prop

end
end DoubledBandTransfer
open DoubledBandTransfer


set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledBandPrimitiveSpectrumTransfer : (by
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
    let K := fun (N j : ℕ) (η θ y : ℝ) =>
      ∫ u : ℝ,
        let x := Real.exp u/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        ((x^(1+η+(j : ℝ)) : ℝ) : ℂ)*Complex.exp (-rate*(x : ℂ))*
          Complex.exp (((y*u : ℝ) : ℂ)*Complex.I)
    let actual := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) =>
      D q χ (point η y)-D q χ (point (5/2) y)
    let coeff := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (η θ : ℝ) (n : ℕ) =>
      if n = 0 then 0 else
        let x := (n : ℝ)/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        χ (n : ZMod q)*
          ((((ArithmeticFunction.vonMangoldt n)/(Real.sqrt (n : ℝ)))*
              (1-(n : ℝ)^(η-5/2))*x^(j+1) : ℝ) : ℂ)*
          Complex.exp (-rate*(x : ℂ))
    let gammaMoment := fun j : ℕ => (j.factorial : ℝ)/(84 : ℝ)^(j+1)
    let A := fun j : ℕ => (j : ℝ)+1+5/2
    let Q := fun (b : ℝ) (j : ℕ) =>
      (A j)^2*gammaMoment j+(2*A j+1)*b*gammaMoment (j+1)+b^2*gammaMoment (j+2)
    let tailConstant := fun (b : ℝ) (N j : ℕ) =>
      (5/2 : ℝ)*(1/(N : ℝ))^(j+1)*Real.exp (-84/(N : ℝ))+2*Q b j
    let error := fun (b : ℝ) (q N j : ℕ) (R : ℝ) =>
      tailConstant b N j*(2/R)*(4+Real.log ((q : ℝ)*(2+R))/2)
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let spectral := fun (q : ℕ) [NeZero q]
        (F : DirichletCharacter ℂ q → ℕ → ℝ → ℂ) =>
      ∫ θ : ℝ in Set.Icc (-2 : ℝ) 2,
        ((1-|θ|/2)/2)*(Complex.exp (-((2*Real.pi*θ : ℝ) : ℂ)*Complex.I)*
          (∑ χ ∈ prim q, χ (-1 : ZMod q)*∑ j ∈ Finset.range 65,
            (Nat.choose 64 j : ℂ)*F χ j θ*star (F χ (64-j) (-θ)))).re
    GRH → ∀ (q N : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (R η : ℝ), 2 ≤ R → 0 < η → η ≤ 1/16 →
        let finite := fun (χ : DirichletCharacter ℂ q) (j : ℕ) (θ : ℝ) =>
          (((N : ℝ)^η : ℝ) : ℂ)*J q N χ j R η θ
        let primeSide := fun (χ : DirichletCharacter ℂ q) (j : ℕ) (θ : ℝ) =>
          -(∑' n : ℕ, coeff q N j χ η θ n)
        let δ := fun j : ℕ => error 98 q N j R
        ∀ amp : DirichletCharacter ℂ q → ℕ → ℝ,
          (∀ χ ∈ prim q, ∀ j ≤ 64, ∀ θ ∈ Set.Icc (-2 : ℝ) 2, ‖finite χ j θ‖ ≤ amp χ j) →
          abs (spectral q finite-spectral q primeSide) ≤
            ∑ χ ∈ prim q, ∑ j ∈ Finset.range 65, (Nat.choose 64 j : ℝ)*
              (2*δ j*amp χ (64-j)+δ j*δ (64-j))) := by
  classical
  intro GRH point G P M D K₀ m Z B T sinc w W J K actual coeff gammaMoment A Q
    tailConstant error prim spectral hGRH q N hq₀ hq hN R η hR hη hη'
    finite primeSide δ amp hamp
  have hf (χ : DirichletCharacter ℂ q) (_ : χ ∈ prim q) (j : ℕ) :
      Measurable (finite χ j) := by
    have hZ : Measurable (Z q χ R) := measurable_wave (m q χ R)
    have hB : Measurable (B q χ R η) := by
      dsimp only [B]
      fun_prop
    exact (measurable_moment (B q χ R η) hB N j η).const_mul _
  have hp (χ : DirichletCharacter ℂ q) (_ : χ ∈ prim q) (j : ℕ) :
      Measurable (primeSide χ j) := by
    apply Measurable.neg
    refine Measurable.tsum (f := fun n θ => coeff q N j χ η θ n) ?_
    intro n
    dsimp only [coeff]
    by_cases hn : n = 0
    · simp only [ite_eq_left hn]
      exact measurable_const
    · simp only [ite_eq_right hn]
      fun_prop
  have hd (χ : DirichletCharacter ℂ q) (hχ : χ ∈ prim q) (j : ℕ) (_ : j ≤ 64)
      (θ : ℝ) (hθ : θ ∈ Icc (-2:ℝ) 2) :
      ‖finite χ j θ - primeSide χ j θ‖ ≤ δ j := by
    have hprim := (Finset.mem_filter.mp hχ).2
    have ht := Conjectures.Goldbach.AlpogeRouteRatiosSqrtExpandedBandFiniteMomentTail
      hGRH q N j hq hN χ hprim R η 2 θ hR hη hη' (by norm_num) (abs_le.mpr hθ)
    rw [show (84:ℝ)+7*2 = 98 by norm_num] at ht
    dsimp only [primeSide]
    rw [sub_neg_eq_add]
    exact ht
  exact transfer (prim q) finite primeSide amp (fun _ => δ) hf hp hamp hd
