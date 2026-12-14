import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
import Conjectures.Goldbach.AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries.DigammaAndZetaBounds
import Conjectures.Goldbach.AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries.PrimePowerTail

/-!
# Explicit Formula Bridge for the Smoothed von Mangoldt Series

Uses `GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic` applied to a 12-exponential
compactly supported approximation `hApprox L σ a R` on `[L, R]` (with `L = log x`, `σ > 3`),
then passes `R → ∞` by dominated convergence to establish the exact zero-sum representation
of `∑_{n > x} Λ(n) χ(n) (1 - (x/n)^a) n^{-σ}` for all real `σ > 3`.
-/

noncomputable section

namespace Conjectures.Goldbach.AlcSmoothedPrimeSeries

open Complex Real Filter Set MeasureTheory Finset DirichletCharacter GoldbachR581
open scoped Topology BigOperators

def ZeroLineProp : Prop :=
  ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

def critPt (γ : ℝ) : ℂ := ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I

def zeroMult {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (γ : ℝ) : ℕ :=
  (analyticOrderAt χ.completedLFunction (critPt γ)).toNat

def explicitKernel (x a : ℝ) (z s : ℂ) : ℂ :=
  Complex.exp ((z - s) * (Real.log x : ℂ)) * (a : ℂ) / ((s - z) * (s - z + (a : ℂ)))

def H_explicit {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (x a : ℝ) (s : ℂ) : ℂ :=
  -(∑' k : ℕ, explicitKernel x a (dirichletTrivialZero χ k) s) -
    ∑' γ : ℝ, (zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) s

def H_series {m : ℕ} (χ : DirichletCharacter ℂ m) (x a : ℝ) (σ : ℝ) : ℂ :=
  ∑' n : ℕ, if x < (n : ℝ) then
    (χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
      (((n : ℝ) ^ (-σ) * (1 - (x / (n : ℝ)) ^ a) : ℝ) : ℂ)
  else 0

lemma three_le_of_isPrimitive_ne_one {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) : 3 ≤ m := by
  have hm0 : m ≠ 0 := NeZero.ne m
  have hm1 : m ≠ 1 := by
    intro h; subst h; exact hne (Subsingleton.elim χ 1)
  have hm2 : m ≠ 2 := by
    intro h; subst h; apply hne; ext x
    have hx1 : x = 1 := Subsingleton.elim x 1
    subst hx1; simp
  omega

private lemma dirichletOrder_eq_zeroMult {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hne : χ ≠ 1) (γ : ℝ) :
    dirichletOrder χ (critPt γ) = (zeroMult χ γ : ℤ) := by
  have hz0 : 0 < (critPt γ).re := by simp [critPt]
  have hz1 : (critPt γ).re < 1 := by simp [critPt]; norm_num
  have ha : AnalyticAt ℂ χ.LFunction (critPt γ) :=
    (χ.differentiable_LFunction hne).analyticAt (critPt γ)
  have hm : meromorphicOrderAt χ.LFunction (critPt γ) ≠ ⊤ := by
    rw [← dirichletOrder_spec χ (critPt γ)]; exact WithTop.coe_ne_top
  rw [ha.meromorphicOrderAt_eq] at hm
  have hneTop : analyticOrderAt χ.LFunction (critPt γ) ≠ ⊤ := by
    intro ht; simp [ht] at hm
  have hord1 : dirichletOrder χ (critPt γ) = (analyticOrderNatAt χ.LFunction (critPt γ) : ℤ) := by
    apply WithTop.coe_injective
    rw [dirichletOrder_spec χ (critPt γ), ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hneTop]
    simp
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : χ.completedLFunction =ᶠ[nhds (critPt γ)] fun w => χ.gammaFactor w * χ.LFunction w := by
    filter_upwards [hopen.mem_nhds hz0] with w hw
    have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; linarith
    have hgnz : χ.gammaFactor w ≠ 0 := GBLinnikMajorAnalyticCompletedZeros.Primitive.gamma_nonzero χ hw
    rw [χ.LFunction_eq_completed_div_gammaFactor w (Or.inl hw0), mul_div_cancel₀ _ hgnz]
  have hg_an : AnalyticAt ℂ χ.gammaFactor (critPt γ) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hopen.mem_nhds hz0] with w hw
    exact GBLinnikWeilRightDecomp.gamma_differentiable χ hw
  have hg_nz : χ.gammaFactor (critPt γ) ≠ 0 :=
    GBLinnikMajorAnalyticCompletedZeros.Primitive.gamma_nonzero χ hz0
  have hord2 : analyticOrderAt χ.completedLFunction (critPt γ) = analyticOrderAt χ.LFunction (critPt γ) := by
    rw [analyticOrderAt_congr heq, analyticOrderAt_fun_mul hg_an ha,
      hg_an.analyticOrderAt_eq_zero.mpr hg_nz, zero_add]
  rw [hord1]; simp [analyticOrderNatAt, zeroMult, hord2]

lemma summable_zeroMult_div_one_add_sq (hZL : ZeroLineProp) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive) (hne : χ ≠ 1) :
    Summable (fun γ : ℝ => (zeroMult χ γ : ℝ) / (1 + γ ^ 2)) := by
  have hm3 : 3 ≤ m := three_le_of_isPrimitive_ne_one hprim hne
  have hHad := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    hZL m hm3 χ hprim 1 0 zero_lt_one
  dsimp only at hHad
  have hZ := hHad.2.2.1
  refine hZ.congr fun γ => ?_
  simp only [zeroMult, critPt, add_zero, zero_sub, neg_sq, one_pow, mul_one]

/-! ### Compactly supported 12-exponential approximant `hApprox L σ a R` -/

private def hApprox (L σ a R : ℝ) (u : ℝ) : ℝ :=
  if L ≤ u ∧ u ≤ R then
    Real.exp (-σ * u) * (1 - Real.exp (-a * (u - L))) *
      (1 - Real.exp (-R * (u - L))) * (1 - Real.exp (-(R - u))) ^ 2
  else 0

private def phiM (a M : ℝ) (w : ℂ) : ℂ :=
  (a : ℂ) / (w * (w + (a : ℂ))) - (a : ℂ) / ((w + (M : ℂ)) * (w + (M : ℂ) + (a : ℂ)))

private def rightTerm (w : ℂ) : ℂ := 2 / (w * (w - 1) * (w - 2))

private lemma continuous_hApprox {L σ a R : ℝ} (hLR : L ≤ R) : Continuous (hApprox L σ a R) := by
  let g : ℝ → ℝ := fun u =>
    Real.exp (-σ * u) * (1 - Real.exp (-a * (u - L))) *
      (1 - Real.exp (-R * (u - L))) * (1 - Real.exp (-(R - u))) ^ 2
  have hg : Continuous g := by unfold g; fun_prop
  have hgL : g L = 0 := by simp [g]
  have hgR : g R = 0 := by simp [g]
  have heq : hApprox L σ a R = fun u => if u ≤ L then 0 else if u ≤ R then g u else 0 := by
    funext u
    dsimp only [hApprox]
    by_cases h1 : u ≤ L
    · rcases eq_or_lt_of_le h1 with rfl | hlt
      · simp [hLR, hgL]
      · simp [not_le.mpr hlt, h1]
    · push Not at h1
      by_cases h2 : u ≤ R
      · simp [h1.le, h2, not_le.mpr h1, g]
      · simp [h2, not_le.mpr h1]
  rw [heq]
  have hinner : Continuous (fun u : ℝ => if u ≤ R then g u else 0) :=
    hg.if_le continuous_const continuous_id continuous_const (fun u hu => by rw [hu, hgR])
  exact continuous_const.if_le hinner continuous_id continuous_const
    (fun u hu => by rw [hu, if_pos hLR, hgL])

private lemma tsupport_hApprox_subset {L σ a R : ℝ} :
    tsupport (hApprox L σ a R) ⊆ Set.Icc L R := by
  refine closure_minimal ?_ isClosed_Icc
  intro u hu
  by_contra hnot
  have hnot' : ¬ (L ≤ u ∧ u ≤ R) := fun h => hnot h
  apply hu
  simp [hApprox, hnot']

private lemma integral_exp_Icc_eq {L R : ℝ} (hLR : L ≤ R) {w : ℂ} (hw : w ≠ 0) :
    ∫ u in L..R, Complex.exp (-w * (u : ℂ)) =
      (Complex.exp (-w * (L : ℂ)) - Complex.exp (-w * (R : ℂ))) / w := by
  let F : ℝ → ℂ := fun u => -Complex.exp (-w * (u : ℂ)) / w
  have hderiv : ∀ u ∈ Set.uIcc L R, HasDerivAt F (Complex.exp (-w * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -w * (t : ℂ)) (-w) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-w)
    have h2 : HasDerivAt (fun t : ℝ => -Complex.exp (-w * (t : ℂ)) / w)
        (-(Complex.exp (-w * (u : ℂ)) * (-w)) / w) u := (h1.cexp.neg).div_const w
    refine h2.congr_deriv ?_
    field_simp [hw]
  have hcont : Continuous (fun u : ℝ => Complex.exp (-w * (u : ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable L R)]
  dsimp only [F]; ring

private lemma integral_exp_right_sq {L R c : ℝ} (hLR : L ≤ R) {z : ℂ}
    (hw0 : (c : ℂ) - z ≠ 0) (hw1 : (c : ℂ) - z - 1 ≠ 0) (hw2 : (c : ℂ) - z - 2 ≠ 0) :
    let w : ℂ := (c : ℂ) - z
    ∫ u in L..R, Complex.exp ((z - (c : ℂ)) * (u : ℂ)) *
        (((1 - Real.exp (-(R - u))) ^ 2 : ℝ) : ℂ) =
      Complex.exp (-w * (L : ℂ)) *
        (1 / w - 2 * Complex.exp (-((R - L : ℝ) : ℂ)) / (w - 1) +
          Complex.exp (-((2 * (R - L) : ℝ) : ℂ)) / (w - 2)) -
      Complex.exp (-w * (R : ℂ)) * rightTerm w := by
  intro w
  have hfun : ∀ u : ℝ,
      Complex.exp ((z - (c : ℂ)) * (u : ℂ)) * (((1 - Real.exp (-(R - u))) ^ 2 : ℝ) : ℂ) =
      Complex.exp (-w * (u : ℂ)) -
        2 * Complex.exp (-(R : ℂ)) * Complex.exp (-(w - 1) * (u : ℂ)) +
        Complex.exp (-(2 * (R : ℂ))) * Complex.exp (-(w - 2) * (u : ℂ)) := by
    intro u
    have h1 : (((1 - Real.exp (-(R - u))) ^ 2 : ℝ) : ℂ) =
        1 - 2 * Complex.exp (-(R : ℂ) + (u : ℂ)) + Complex.exp (-(2 * (R : ℂ)) + 2 * (u : ℂ)) := by
      have hr : (1 - Real.exp (-(R - u))) ^ 2 =
          1 - 2 * Real.exp (-R + u) + Real.exp (-(2 * R) + 2 * u) := by
        have hsq : Real.exp (-(R - u)) ^ 2 = Real.exp (-(2 * R) + 2 * u) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hneg : -(R - u) = -R + u := by ring
        rw [sub_sq, one_pow, mul_one, hsq, hneg]
      rw [hr]; push_cast; ring
    rw [h1]
    have he1 : Complex.exp ((z - (c : ℂ)) * (u : ℂ)) = Complex.exp (-w * (u : ℂ)) := by
      congr 1; dsimp [w]; ring
    have he2 : Complex.exp (-w * (u : ℂ)) * Complex.exp (-(R : ℂ) + (u : ℂ)) =
        Complex.exp (-(R : ℂ)) * Complex.exp (-(w - 1) * (u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have he3 : Complex.exp (-w * (u : ℂ)) * Complex.exp (-(2 * (R : ℂ)) + 2 * (u : ℂ)) =
        Complex.exp (-(2 * (R : ℂ))) * Complex.exp (-(w - 2) * (u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [he1]
    linear_combination (-2 : ℂ) * he2 + he3
  simp_rw [hfun]
  have hi0 : IntervalIntegrable (fun u : ℝ => Complex.exp (-w * (u : ℂ))) volume L R :=
    (by fun_prop : Continuous _).intervalIntegrable L R
  have hi1 : IntervalIntegrable (fun u : ℝ => 2 * Complex.exp (-(R : ℂ)) * Complex.exp (-(w - 1) * (u : ℂ)))
      volume L R := (by fun_prop : Continuous _).intervalIntegrable L R
  have hi2 : IntervalIntegrable (fun u : ℝ => Complex.exp (-(2 * (R : ℂ))) * Complex.exp (-(w - 2) * (u : ℂ)))
      volume L R := (by fun_prop : Continuous _).intervalIntegrable L R
  have hw0' : w ≠ 0 := hw0
  have hw1' : w - 1 ≠ 0 := hw1
  have hw2' : w - 2 ≠ 0 := hw2
  rw [intervalIntegral.integral_add (hi0.sub hi1) hi2,
    intervalIntegral.integral_sub hi0 hi1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_Icc_eq hLR hw0', integral_exp_Icc_eq hLR hw1', integral_exp_Icc_eq hLR hw2']
  have heL1 : Complex.exp (-(R : ℂ)) * Complex.exp (-(w - 1) * (L : ℂ)) =
      Complex.exp (-w * (L : ℂ)) * Complex.exp (-((R - L : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have heR1 : Complex.exp (-(R : ℂ)) * Complex.exp (-(w - 1) * (R : ℂ)) =
      Complex.exp (-w * (R : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have heL2 : Complex.exp (-(2 * (R : ℂ))) * Complex.exp (-(w - 2) * (L : ℂ)) =
      Complex.exp (-w * (L : ℂ)) * Complex.exp (-((2 * (R - L) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have heR2 : Complex.exp (-(2 * (R : ℂ))) * Complex.exp (-(w - 2) * (R : ℂ)) =
      Complex.exp (-w * (R : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h1 : 2 * Complex.exp (-(R : ℂ)) *
      ((Complex.exp (-(w - 1) * (L : ℂ)) - Complex.exp (-(w - 1) * (R : ℂ))) / (w - 1)) =
      2 * (Complex.exp (-w * (L : ℂ)) * Complex.exp (-((R - L : ℝ) : ℂ)) -
        Complex.exp (-w * (R : ℂ))) / (w - 1) := by
    rw [mul_assoc, ← mul_div_assoc, mul_sub, heL1, heR1, mul_div_assoc]
  have h2 : Complex.exp (-(2 * (R : ℂ))) *
      ((Complex.exp (-(w - 2) * (L : ℂ)) - Complex.exp (-(w - 2) * (R : ℂ))) / (w - 2)) =
      (Complex.exp (-w * (L : ℂ)) * Complex.exp (-((2 * (R - L) : ℝ) : ℂ)) -
        Complex.exp (-w * (R : ℂ))) / (w - 2) := by
    rw [← mul_div_assoc, mul_sub, heL2, heR2]
  rw [h1, h2]
  unfold rightTerm
  field_simp [hw0', hw1', hw2']; ring

private lemma phiM_eq_four_terms {a M : ℝ} {w : ℂ}
    (h0 : w ≠ 0) (ha : w + (a : ℂ) ≠ 0) (hM : w + (M : ℂ) ≠ 0) (haM : w + (a : ℂ) + (M : ℂ) ≠ 0) :
    1 / w - 1 / (w + (a : ℂ)) - 1 / (w + (M : ℂ)) + 1 / (w + (a : ℂ) + (M : ℂ)) =
      phiM a M w := by
  unfold phiM
  have hMa : w + (M : ℂ) + (a : ℂ) = w + (a : ℂ) + (M : ℂ) := by ring
  rw [hMa]
  field_simp [h0, ha, hM, haM]; ring

private lemma phiM_cubic_id {a M : ℝ} {w : ℂ}
    (h0 : w ≠ 0) (ha : w + (a : ℂ) ≠ 0) (hM : w + (M : ℂ) ≠ 0) (haM : w + (a : ℂ) + (M : ℂ) ≠ 0) :
    phiM a M w = (a : ℂ) * (M : ℂ) *
      (1 / (w * (w + (a : ℂ)) * (w + (a : ℂ) + (M : ℂ))) +
       1 / (w * (w + (M : ℂ)) * (w + (a : ℂ) + (M : ℂ)))) := by
  unfold phiM
  have hMa : w + (M : ℂ) + (a : ℂ) = w + (a : ℂ) + (M : ℂ) := by ring
  rw [hMa]
  field_simp [h0, ha, hM, haM]; ring

private lemma shift_ne_zero {σ d : ℝ} {z : ℂ} (hd : -2 ≤ d)
    (hz : z.im ≠ 0 ∨ z.re < σ - 2) : (σ : ℂ) - z + (d : ℂ) ≠ 0 := by
  intro h
  rcases hz with him | hre
  · have := congrArg Complex.im h
    simp at this
    exact him this
  · have := congrArg Complex.re h
    simp at this
    linarith

private lemma laplaceTransform_hApprox_eq {L σ a R : ℝ} (hLR : L ≤ R) (ha : 0 < a) (hR0 : 0 ≤ R)
    {z : ℂ} (hz : z.im ≠ 0 ∨ z.re < σ - 2) :
    let w : ℂ := (σ : ℂ) - z
    laplaceTransform (hApprox L σ a R) z =
      Complex.exp (-w * (L : ℂ)) *
        (phiM a R w -
         2 * Complex.exp (-((R - L : ℝ) : ℂ)) * phiM a R (w - 1) +
         Complex.exp (-((2 * (R - L) : ℝ) : ℂ)) * phiM a R (w - 2)) -
      Complex.exp (-w * (R : ℂ)) *
        (rightTerm w -
         Complex.exp (-((a * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ)) -
         Complex.exp (-((R * (R - L) : ℝ) : ℂ)) * rightTerm (w + (R : ℂ)) +
         Complex.exp (-(((a + R) * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ) + (R : ℂ))) := by
  intro w
  have hzero : ∀ u : ℝ, u ∉ Set.Icc L R →
      (hApprox L σ a R u : ℂ) * Complex.exp (z * (u : ℂ)) = 0 := by
    intro u hu; simp [hApprox, Set.mem_Icc.not.mp hu]
  unfold laplaceTransform
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLR]
  let T : ℝ → ℂ := fun c =>
    ∫ u in L..R, Complex.exp ((z - (c : ℂ)) * (u : ℂ)) * (((1 - Real.exp (-(R - u))) ^ 2 : ℝ) : ℂ)
  have hsplit_int :
      ∫ u in L..R, (hApprox L σ a R u : ℂ) * Complex.exp (z * (u : ℂ)) =
        T σ - Complex.exp ((a * L : ℝ) : ℂ) * T (σ + a) -
        Complex.exp ((R * L : ℝ) : ℂ) * T (σ + R) +
        Complex.exp (((a + R) * L : ℝ) : ℂ) * T (σ + a + R) := by
    have hcongr : Set.EqOn
        (fun u : ℝ => (hApprox L σ a R u : ℂ) * Complex.exp (z * (u : ℂ)))
        (fun u : ℝ =>
          Complex.exp ((z - (σ : ℂ)) * (u : ℂ)) * (((1 - Real.exp (-(R - u))) ^ 2 : ℝ) : ℂ) -
          Complex.exp ((a * L : ℝ) : ℂ) *
            (Complex.exp ((z - ((σ + a : ℝ) : ℂ)) * (u : ℂ)) * (((1 - Real.exp (-(R - u))) ^ 2 : ℝ) : ℂ)) -
          Complex.exp ((R * L : ℝ) : ℂ) *
            (Complex.exp ((z - ((σ + R : ℝ) : ℂ)) * (u : ℂ)) * (((1 - Real.exp (-(R - u))) ^ 2 : ℝ) : ℂ)) +
          Complex.exp (((a + R) * L : ℝ) : ℂ) *
            (Complex.exp ((z - ((σ + a + R : ℝ) : ℂ)) * (u : ℂ)) * (((1 - Real.exp (-(R - u))) ^ 2 : ℝ) : ℂ)))
        (Set.uIcc L R) := by
      intro u hu
      rw [Set.uIcc_of_le hLR] at hu
      simp only [hApprox, hu.1, hu.2, and_self, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg]
      have hA : Complex.exp (-(σ : ℂ) * (u : ℂ)) * Complex.exp (z * (u : ℂ)) =
          Complex.exp ((z - (σ : ℂ)) * (u : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
      have hB : Complex.exp (-(σ : ℂ) * (u : ℂ)) * Complex.exp (-(a : ℂ) * ((u : ℂ) - (L : ℂ))) *
          Complex.exp (z * (u : ℂ)) =
          Complex.exp ((a * L : ℝ) : ℂ) * Complex.exp ((z - ((σ + a : ℝ) : ℂ)) * (u : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have hC : Complex.exp (-(σ : ℂ) * (u : ℂ)) * Complex.exp (-(R : ℂ) * ((u : ℂ) - (L : ℂ))) *
          Complex.exp (z * (u : ℂ)) =
          Complex.exp ((R * L : ℝ) : ℂ) * Complex.exp ((z - ((σ + R : ℝ) : ℂ)) * (u : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have hD : Complex.exp (-(σ : ℂ) * (u : ℂ)) * Complex.exp (-(a : ℂ) * ((u : ℂ) - (L : ℂ))) *
          Complex.exp (-(R : ℂ) * ((u : ℂ) - (L : ℂ))) * Complex.exp (z * (u : ℂ)) =
          Complex.exp (((a + R) * L : ℝ) : ℂ) * Complex.exp ((z - ((σ + a + R : ℝ) : ℂ)) * (u : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      set E2 : ℂ := (((1 - Real.exp (-(R - u))) ^ 2 : ℝ) : ℂ)
      simp only [Complex.ofReal_mul] at hB hC hD
      linear_combination E2 * hA - E2 * hB - E2 * hC + E2 * hD
    rw [intervalIntegral.integral_congr hcongr]
    have hc : ∀ c : ℝ, IntervalIntegrable
        (fun u : ℝ => Complex.exp ((z - (c : ℂ)) * (u : ℂ)) * (((1 - Real.exp (-(R - u))) ^ 2 : ℝ) : ℂ))
        volume L R := fun c => (by fun_prop : Continuous _).intervalIntegrable L R
    rw [intervalIntegral.integral_add (((hc σ).sub ((hc (σ + a)).const_mul _)).sub ((hc (σ + R)).const_mul _))
        ((hc (σ + a + R)).const_mul _),
      intervalIntegral.integral_sub ((hc σ).sub ((hc (σ + a)).const_mul _)) ((hc (σ + R)).const_mul _),
      intervalIntegral.integral_sub (hc σ) ((hc (σ + a)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hsplit_int]
  have hne : ∀ d : ℝ, -2 ≤ d → w + (d : ℂ) ≠ 0 := fun d hd => shift_ne_zero hd hz
  have hT0 := integral_exp_right_sq hLR (c := σ) (z := z)
    (by simpa [w] using hne 0 (by norm_num))
    (by simpa [w, sub_eq_add_neg] using hne (-1) (by norm_num))
    (by simpa [w, sub_eq_add_neg] using hne (-2) (by norm_num))
  have hTa := integral_exp_right_sq hLR (c := σ + a) (z := z)
    (by convert hne a (by linarith) using 1; dsimp [w]; push_cast; ring)
    (by convert hne (a - 1) (by linarith) using 1; dsimp [w]; push_cast; ring)
    (by convert hne (a - 2) (by linarith) using 1; dsimp [w]; push_cast; ring)
  have hTR := integral_exp_right_sq hLR (c := σ + R) (z := z)
    (by convert hne R (by linarith) using 1; dsimp [w]; push_cast; ring)
    (by convert hne (R - 1) (by linarith) using 1; dsimp [w]; push_cast; ring)
    (by convert hne (R - 2) (by linarith) using 1; dsimp [w]; push_cast; ring)
  have hTaR := integral_exp_right_sq hLR (c := σ + a + R) (z := z)
    (by convert hne (a + R) (by linarith) using 1; dsimp [w]; push_cast; ring)
    (by convert hne (a + R - 1) (by linarith) using 1; dsimp [w]; push_cast; ring)
    (by convert hne (a + R - 2) (by linarith) using 1; dsimp [w]; push_cast; ring)
  dsimp only [T] at hT0 hTa hTR hTaR ⊢
  rw [hT0, hTa, hTR, hTaR]
  have hwa : ((σ + a : ℝ) : ℂ) - z = w + (a : ℂ) := by dsimp [w]; push_cast; ring
  have hwR : ((σ + R : ℝ) : ℂ) - z = w + (R : ℂ) := by dsimp [w]; push_cast; ring
  have hwaR : ((σ + a + R : ℝ) : ℂ) - z = w + (a : ℂ) + (R : ℂ) := by dsimp [w]; push_cast; ring
  rw [hwa, hwR, hwaR]
  have heLa : Complex.exp ((a * L : ℝ) : ℂ) * Complex.exp (-(w + (a : ℂ)) * (L : ℂ)) =
      Complex.exp (-w * (L : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  have heLR : Complex.exp ((R * L : ℝ) : ℂ) * Complex.exp (-(w + (R : ℂ)) * (L : ℂ)) =
      Complex.exp (-w * (L : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  have heLaR : Complex.exp (((a + R) * L : ℝ) : ℂ) * Complex.exp (-(w + (a : ℂ) + (R : ℂ)) * (L : ℂ)) =
      Complex.exp (-w * (L : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  have heRa : Complex.exp ((a * L : ℝ) : ℂ) * Complex.exp (-(w + (a : ℂ)) * (R : ℂ)) =
      Complex.exp (-w * (R : ℂ)) * Complex.exp (-((a * (R - L) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have heRR : Complex.exp ((R * L : ℝ) : ℂ) * Complex.exp (-(w + (R : ℂ)) * (R : ℂ)) =
      Complex.exp (-w * (R : ℂ)) * Complex.exp (-((R * (R - L) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have heRaR : Complex.exp (((a + R) * L : ℝ) : ℂ) * Complex.exp (-(w + (a : ℂ) + (R : ℂ)) * (R : ℂ)) =
      Complex.exp (-w * (R : ℂ)) * Complex.exp (-(((a + R) * (R - L) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hp0 := phiM_eq_four_terms (a := a) (M := R) (w := w)
    (by simpa using hne 0 (by norm_num))
    (hne a (by linarith)) (hne R (by linarith))
    (by convert hne (a + R) (by linarith) using 1; push_cast; ring)
  have hp1 := phiM_eq_four_terms (a := a) (M := R) (w := w - 1)
    (by convert hne (-1) (by norm_num) using 1; push_cast; ring)
    (by convert hne (a - 1) (by linarith) using 1; push_cast; ring)
    (by convert hne (R - 1) (by linarith) using 1; push_cast; ring)
    (by convert hne (a + R - 1) (by linarith) using 1; push_cast; ring)
  have hp2 := phiM_eq_four_terms (a := a) (M := R) (w := w - 2)
    (by convert hne (-2) (by norm_num) using 1; push_cast; ring)
    (by convert hne (a - 2) (by linarith) using 1; push_cast; ring)
    (by convert hne (R - 2) (by linarith) using 1; push_cast; ring)
    (by convert hne (a + R - 2) (by linarith) using 1; push_cast; ring)
  have h1s : ∀ c : ℂ, w + c - 1 = w - 1 + c := fun c => by ring
  have h2s : ∀ c : ℂ, w + c - 2 = w - 2 + c := fun c => by ring
  have h1s2 : w + (a : ℂ) + (R : ℂ) - 1 = w - 1 + (a : ℂ) + (R : ℂ) := by ring
  have h2s2 : w + (a : ℂ) + (R : ℂ) - 2 = w - 2 + (a : ℂ) + (R : ℂ) := by ring
  simp only [mul_sub, ← mul_assoc, heLa, heLR, heLaR, heRa, heRR, heRaR, h1s, h2s, h1s2, h2s2]
  rw [← hp0, ← hp1, ← hp2]
  ring

private lemma hasLaplaceCubicDecay_hApprox {L σ a R : ℝ}
    (hL : 0 < L) (hLR : L ≤ R) (ha : 0 < a) (hσ : 0 < σ) (hR1 : 1 ≤ R) :
    HasLaplaceCubicDecay (hApprox L σ a R) L R := by
  let C : ℝ := max (2 * (R - L)) (16 * a * R + 16)
  refine ⟨C, by dsimp [C]; positivity, fun z => ?_⟩
  by_cases him : |z.im| < 1
  · -- Direct integral bound when |z.im| < 1
    have hzero : ∀ u : ℝ, u ∉ Set.Icc L R →
        (hApprox L σ a R u : ℂ) * Complex.exp (z * (u : ℂ)) = 0 := by
      intro u hu; simp [hApprox, Set.mem_Icc.not.mp hu]
    unfold laplaceTransform
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLR]
    have hbd : ∀ u ∈ Set.uIoc L R,
        ‖(hApprox L σ a R u : ℂ) * Complex.exp (z * (u : ℂ))‖ ≤
          Real.exp (max (z.re * L) (z.re * R)) := by
      intro u hu
      rw [Set.uIoc_of_le hLR] at hu
      have hLu : L ≤ u := hu.1.le
      have huR : u ≤ R := hu.2
      have h1 : 0 ≤ hApprox L σ a R u := by
        rw [hApprox, if_pos ⟨hLu, huR⟩]
        have he1 : Real.exp (-a * (u - L)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have he2 : Real.exp (-R * (u - L)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (by linarith)) (sq_nonneg _)
      have h2 : hApprox L σ a R u ≤ 1 := by
        rw [hApprox, if_pos ⟨hLu, huR⟩]
        have he0 : Real.exp (-σ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have he1 : 1 - Real.exp (-a * (u - L)) ≤ 1 := by linarith [Real.exp_pos (-a * (u - L))]
        have he1' : 0 ≤ 1 - Real.exp (-a * (u - L)) := by
          linarith [Real.exp_le_one_iff.mpr (show -a * (u - L) ≤ 0 by nlinarith)]
        have he2 : 1 - Real.exp (-R * (u - L)) ≤ 1 := by linarith [Real.exp_pos (-R * (u - L))]
        have he2' : 0 ≤ 1 - Real.exp (-R * (u - L)) := by
          linarith [Real.exp_le_one_iff.mpr (show -R * (u - L) ≤ 0 by nlinarith)]
        have he3 : (1 - Real.exp (-(R - u))) ^ 2 ≤ 1 := by
          have ha1 : 0 ≤ 1 - Real.exp (-(R - u)) := by
            linarith [Real.exp_le_one_iff.mpr (show -(R - u) ≤ 0 by linarith)]
          have ha2 : 1 - Real.exp (-(R - u)) ≤ 1 := by linarith [Real.exp_pos (-(R - u))]
          nlinarith only [ha1, ha2]
        exact (mul_le_of_le_one_right (by positivity) he3).trans
          ((mul_le_of_le_one_right (by positivity) he2).trans
            ((mul_le_of_le_one_right (Real.exp_pos _).le he1).trans he0))
      have h3 : z.re * u ≤ max (z.re * L) (z.re * R) := by
        rcases le_total 0 z.re with hzr | hzr
        · exact (mul_le_mul_of_nonneg_left huR hzr).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left hLu hzr).trans (le_max_left _ _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1, Complex.norm_exp,
        show (z * (u : ℂ)).re = z.re * u by simp]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le h2).trans (Real.exp_le_exp.mpr h3)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [abs_of_nonneg (sub_nonneg.mpr hLR)] at hint
    have hden : 1 + |z.im| ^ 3 ≤ 2 := by
      have : |z.im| ^ 3 ≤ 1 := by nlinarith [abs_nonneg z.im, sq_nonneg |z.im|]
      linarith
    have hCge : 2 * (R - L) ≤ C := le_max_left _ _
    refine hint.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hexp_nn : 0 ≤ Real.exp (max (z.re * L) (z.re * R)) := (Real.exp_pos _).le
    have hRL_nn : 0 ≤ R - L := sub_nonneg.mpr hLR
    calc Real.exp (max (z.re * L) (z.re * R)) * (R - L) * (1 + |z.im| ^ 3)
        ≤ Real.exp (max (z.re * L) (z.re * R)) * (R - L) * 2 := by gcongr
      _ = (2 * (R - L)) * Real.exp (max (z.re * L) (z.re * R)) := by ring
      _ ≤ C * Real.exp (max (z.re * L) (z.re * R)) := by gcongr
  · -- Cubic decay from exact closed form when 1 ≤ |z.im|
    push Not at him
    have him_ne : z.im ≠ 0 := by intro h; rw [h, abs_zero] at him; linarith
    have hform := laplaceTransform_hApprox_eq (σ := σ) hLR ha (by linarith) (Or.inl him_ne)
    dsimp only at hform
    rw [hform]
    set w : ℂ := (σ : ℂ) - z
    have hnorm_ge : ∀ d : ℝ, |z.im| ≤ ‖w + (d : ℂ)‖ := fun d => by
      have him_eq : (w + (d : ℂ)).im = -z.im := by simp [w]
      have h1 := Complex.abs_im_le_norm (w + (d : ℂ))
      rwa [him_eq, abs_neg] at h1
    have hne_any : ∀ d : ℝ, w + (d : ℂ) ≠ 0 := fun d h => by
      have := hnorm_ge d; rw [h, norm_zero] at this; linarith
    have hphi_bd : ∀ j : ℝ, ‖phiM a R (w - (j : ℂ))‖ ≤ 2 * a * R / |z.im| ^ 3 := fun j => by
      have hid := phiM_cubic_id (a := a) (M := R) (w := w - (j : ℂ))
        (by convert hne_any (-j) using 1; push_cast; ring)
        (by convert hne_any (a - j) using 1; push_cast; ring)
        (by convert hne_any (R - j) using 1; push_cast; ring)
        (by convert hne_any (a + R - j) using 1; push_cast; ring)
      rw [hid, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (by linarith)]
      have h1 : |z.im| ≤ ‖w - (j : ℂ)‖ := by convert hnorm_ge (-j) using 2; push_cast; ring
      have h2 : |z.im| ≤ ‖w - (j : ℂ) + (a : ℂ)‖ := by convert hnorm_ge (a - j) using 2; push_cast; ring
      have h3 : |z.im| ≤ ‖w - (j : ℂ) + (R : ℂ)‖ := by convert hnorm_ge (R - j) using 2; push_cast; ring
      have h4 : |z.im| ≤ ‖w - (j : ℂ) + (a : ℂ) + (R : ℂ)‖ := by
        convert hnorm_ge (a + R - j) using 2; push_cast; ring
      have ht1 : ‖1 / ((w - (j : ℂ)) * (w - (j : ℂ) + (a : ℂ)) * (w - (j : ℂ) + (a : ℂ) + (R : ℂ)))‖ ≤
          1 / |z.im| ^ 3 := by
        rw [norm_div, norm_one, norm_mul, norm_mul]
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        have h12 := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
        have h123 := mul_le_mul h12 h4 (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        linarith only [h123, show |z.im| * |z.im| * |z.im| = |z.im| ^ 3 by ring]
      have ht2 : ‖1 / ((w - (j : ℂ)) * (w - (j : ℂ) + (R : ℂ)) * (w - (j : ℂ) + (a : ℂ) + (R : ℂ)))‖ ≤
          1 / |z.im| ^ 3 := by
        rw [norm_div, norm_one, norm_mul, norm_mul]
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        have h13 := mul_le_mul h1 h3 (by positivity) (norm_nonneg _)
        have h134 := mul_le_mul h13 h4 (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        linarith only [h134, show |z.im| * |z.im| * |z.im| = |z.im| ^ 3 by ring]
      have htri := (norm_add_le _ _).trans (add_le_add ht1 ht2)
      calc a * R * ‖1 / ((w - (j : ℂ)) * (w - (j : ℂ) + (a : ℂ)) * (w - (j : ℂ) + (a : ℂ) + (R : ℂ))) +
              1 / ((w - (j : ℂ)) * (w - (j : ℂ) + (R : ℂ)) * (w - (j : ℂ) + (a : ℂ) + (R : ℂ)))‖
          ≤ a * R * (1 / |z.im| ^ 3 + 1 / |z.im| ^ 3) := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = 2 * a * R / |z.im| ^ 3 := by ring
    have hrt_bd : ∀ d : ℝ, ‖rightTerm (w + (d : ℂ))‖ ≤ 2 / |z.im| ^ 3 := fun d => by
      unfold rightTerm
      rw [norm_div, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have h0 := hnorm_ge d
      have h1 : |z.im| ≤ ‖w + (d : ℂ) - 1‖ := by convert hnorm_ge (d - 1) using 2; push_cast; ring
      have h2 : |z.im| ≤ ‖w + (d : ℂ) - 2‖ := by convert hnorm_ge (d - 2) using 2; push_cast; ring
      have h01 := mul_le_mul h0 h1 (by positivity) (norm_nonneg _)
      have h012 := mul_le_mul h01 h2 (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      linarith only [h012, show |z.im| * |z.im| * |z.im| = |z.im| ^ 3 by ring]
    have hexpL : ‖Complex.exp (-w * (L : ℂ))‖ ≤ Real.exp (max (z.re * L) (z.re * R)) := by
      rw [Complex.norm_exp, show (-w * (L : ℂ)).re = (z.re - σ) * L by simp [w]]
      exact Real.exp_le_exp.mpr ((by nlinarith : (z.re - σ) * L ≤ z.re * L).trans (le_max_left _ _))
    have hexpR : ‖Complex.exp (-w * (R : ℂ))‖ ≤ Real.exp (max (z.re * L) (z.re * R)) := by
      rw [Complex.norm_exp, show (-w * (R : ℂ)).re = (z.re - σ) * R by simp [w]]
      exact Real.exp_le_exp.mpr ((by nlinarith : (z.re - σ) * R ≤ z.re * R).trans (le_max_right _ _))
    have hexp_le1 : ∀ c : ℝ, 0 ≤ c → ‖Complex.exp (-((c * (R - L) : ℝ) : ℂ))‖ ≤ 1 := fun c hc => by
      rw [Complex.norm_exp]; simp only [Complex.neg_re, Complex.ofReal_re]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hLpart : ‖phiM a R w -
        2 * Complex.exp (-((R - L : ℝ) : ℂ)) * phiM a R (w - 1) +
        Complex.exp (-((2 * (R - L) : ℝ) : ℂ)) * phiM a R (w - 2)‖ ≤ 8 * a * R / |z.im| ^ 3 := by
      have hp0 : ‖phiM a R w‖ ≤ 2 * a * R / |z.im| ^ 3 := by simpa using hphi_bd 0
      have hp1 : ‖phiM a R (w - 1)‖ ≤ 2 * a * R / |z.im| ^ 3 := by simpa using hphi_bd 1
      have hp2 : ‖phiM a R (w - 2)‖ ≤ 2 * a * R / |z.im| ^ 3 := by simpa using hphi_bd 2
      have he1 : ‖Complex.exp (-((R - L : ℝ) : ℂ))‖ ≤ 1 := by simpa using hexp_le1 1 zero_le_one
      have he2 : ‖Complex.exp (-((2 * (R - L) : ℝ) : ℂ))‖ ≤ 1 := hexp_le1 2 (by norm_num)
      have hb1 : ‖2 * Complex.exp (-((R - L : ℝ) : ℂ)) * phiM a R (w - 1)‖ ≤ 2 * (2 * a * R / |z.im| ^ 3) := by
        rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have h' := mul_le_mul he1 hp1 (norm_nonneg _) zero_le_one
        linarith
      have hb2 : ‖Complex.exp (-((2 * (R - L) : ℝ) : ℂ)) * phiM a R (w - 2)‖ ≤ 2 * a * R / |z.im| ^ 3 := by
        rw [norm_mul]; exact (mul_le_mul he2 hp2 (norm_nonneg _) zero_le_one).trans (by linarith)
      exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans
        (((add_le_add (add_le_add hp0 hb1) hb2)).trans_eq (by ring)))
    have hRpart : ‖rightTerm w -
        Complex.exp (-((a * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ)) -
        Complex.exp (-((R * (R - L) : ℝ) : ℂ)) * rightTerm (w + (R : ℂ)) +
        Complex.exp (-(((a + R) * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ) + (R : ℂ))‖ ≤
        8 / |z.im| ^ 3 := by
      have hr0 : ‖rightTerm w‖ ≤ 2 / |z.im| ^ 3 := by simpa using hrt_bd 0
      have hra : ‖rightTerm (w + (a : ℂ))‖ ≤ 2 / |z.im| ^ 3 := hrt_bd a
      have hrR : ‖rightTerm (w + (R : ℂ))‖ ≤ 2 / |z.im| ^ 3 := hrt_bd R
      have hraR : ‖rightTerm (w + (a : ℂ) + (R : ℂ))‖ ≤ 2 / |z.im| ^ 3 := by
        convert hrt_bd (a + R) using 2; push_cast; ring
      have h1 : ‖Complex.exp (-((a * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ))‖ ≤ 2 / |z.im| ^ 3 := by
        rw [norm_mul]; exact (mul_le_mul (hexp_le1 a ha.le) hra (norm_nonneg _) zero_le_one).trans (by linarith)
      have h2 : ‖Complex.exp (-((R * (R - L) : ℝ) : ℂ)) * rightTerm (w + (R : ℂ))‖ ≤ 2 / |z.im| ^ 3 := by
        rw [norm_mul]; exact (mul_le_mul (hexp_le1 R (by linarith)) hrR (norm_nonneg _) zero_le_one).trans (by linarith)
      have h3 : ‖Complex.exp (-(((a + R) * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ) + (R : ℂ))‖ ≤
          2 / |z.im| ^ 3 := by
        rw [norm_mul]; exact (mul_le_mul (hexp_le1 (a + R) (by linarith)) hraR (norm_nonneg _) zero_le_one).trans (by linarith)
      exact (norm_add_le _ _).trans
        ((add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans
          ((add_le_add (add_le_add (add_le_add hr0 h1) h2) h3).trans_eq (by ring)))
    have hcomb : ‖Complex.exp (-w * (L : ℂ)) *
          (phiM a R w -
           2 * Complex.exp (-((R - L : ℝ) : ℂ)) * phiM a R (w - 1) +
           Complex.exp (-((2 * (R - L) : ℝ) : ℂ)) * phiM a R (w - 2)) -
        Complex.exp (-w * (R : ℂ)) *
          (rightTerm w -
           Complex.exp (-((a * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ)) -
           Complex.exp (-((R * (R - L) : ℝ) : ℂ)) * rightTerm (w + (R : ℂ)) +
           Complex.exp (-(((a + R) * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ) + (R : ℂ)))‖ ≤
        (8 * a * R + 8) * Real.exp (max (z.re * L) (z.re * R)) / |z.im| ^ 3 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have hm1 := mul_le_mul hexpL hLpart (norm_nonneg _) (Real.exp_pos _).le
      have hm2 := mul_le_mul hexpR hRpart (norm_nonneg _) (Real.exp_pos _).le
      linarith only [hm1, hm2,
        show Real.exp (max (z.re * L) (z.re * R)) * (8 * a * R / |z.im| ^ 3) +
            Real.exp (max (z.re * L) (z.re * R)) * (8 / |z.im| ^ 3) =
          (8 * a * R + 8) * Real.exp (max (z.re * L) (z.re * R)) / |z.im| ^ 3 by ring]
    refine hcomb.trans ?_
    have h1cube : 1 ≤ |z.im| ^ 3 := one_le_pow₀ him
    have hden : 1 + |z.im| ^ 3 ≤ 2 * |z.im| ^ 3 := by linarith
    have hCge : 16 * a * R + 16 ≤ C := le_max_right _ _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hexp_nn : 0 ≤ Real.exp (max (z.re * L) (z.re * R)) := (Real.exp_pos _).le
    calc (8 * a * R + 8) * Real.exp (max (z.re * L) (z.re * R)) * (1 + |z.im| ^ 3)
        ≤ (8 * a * R + 8) * Real.exp (max (z.re * L) (z.re * R)) * (2 * |z.im| ^ 3) := by gcongr
      _ = (16 * a * R + 16) * Real.exp (max (z.re * L) (z.re * R)) * |z.im| ^ 3 := by ring
      _ ≤ C * Real.exp (max (z.re * L) (z.re * R)) * |z.im| ^ 3 := by gcongr

/-! ### Uniform domination and `R → ∞` convergence on `{z | z.re ≤ 1/2}` -/

private lemma norm_sq_ge_quarter_one_add_im_sq {v : ℂ} (hv : 1 / 2 ≤ v.re) :
    (1 / 4 : ℝ) * (1 + v.im ^ 2) ≤ ‖v‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith only [hv, sq_nonneg v.im]

private lemma norm_mul_ge_quarter {v : ℂ} {a : ℝ} (hv : 1 / 2 ≤ v.re) (ha : 0 < a) :
    (1 / 4 : ℝ) * (1 + v.im ^ 2) ≤ ‖v * (v + (a : ℂ))‖ := by
  have h1 : ‖v‖ ≤ ‖v + (a : ℂ)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith only [hv, ha]
  rw [norm_mul]
  exact (norm_sq_ge_quarter_one_add_im_sq hv).trans (by nlinarith only [h1, norm_nonneg v])

private lemma laplaceTransform_hApprox_dom {L σ a R : ℝ}
    (hL : 0 < L) (hLR : L + 1 ≤ R) (ha : 0 < a) (hσ : 3 < σ) (hR1 : 1 ≤ R)
    {z : ℂ} (hz : z.re ≤ 1 / 2) :
    ‖laplaceTransform (hApprox L σ a R) z‖ ≤
      (32 * a + 32) * Real.exp ((z.re - σ) * L) / (1 + z.im ^ 2) := by
  have hform := laplaceTransform_hApprox_eq (σ := σ) (z := z) (by linarith : L ≤ R) ha (by linarith)
    (Or.inr (by linarith))
  dsimp only at hform
  rw [hform]
  set w : ℂ := (σ : ℂ) - z
  have hwre : 5 / 2 ≤ w.re := by simp [w]; linarith
  have hwim : w.im = -z.im := by simp [w]
  have hphi_dom : ∀ j : ℝ, j ≤ 2 → ‖phiM a R (w - (j : ℂ))‖ ≤ 8 * a / (1 + z.im ^ 2) := fun j hj => by
    unfold phiM
    have hre1 : 1 / 2 ≤ (w - (j : ℂ)).re := by simp [w]; linarith
    have hre2 : 1 / 2 ≤ (w - (j : ℂ) + (R : ℂ)).re := by simp [w]; linarith
    have him1 : (w - (j : ℂ)).im ^ 2 = z.im ^ 2 := by simp [w]
    have him2 : (w - (j : ℂ) + (R : ℂ)).im ^ 2 = z.im ^ 2 := by simp [w]
    have hb1 : ‖(a : ℂ) / ((w - (j : ℂ)) * (w - (j : ℂ) + (a : ℂ)))‖ ≤ 4 * a / (1 + z.im ^ 2) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
      have hd := norm_mul_ge_quarter hre1 ha
      rw [him1] at hd
      calc a / ‖(w - (j : ℂ)) * (w - (j : ℂ) + (a : ℂ))‖
          ≤ a / ((1 / 4 : ℝ) * (1 + z.im ^ 2)) := div_le_div_of_nonneg_left ha.le (by positivity) hd
        _ = 4 * a / (1 + z.im ^ 2) := by field_simp
    have hb2 : ‖(a : ℂ) / ((w - (j : ℂ) + (R : ℂ)) * (w - (j : ℂ) + (R : ℂ) + (a : ℂ)))‖ ≤
        4 * a / (1 + z.im ^ 2) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
      have hd := norm_mul_ge_quarter hre2 ha
      rw [him2] at hd
      calc a / ‖(w - (j : ℂ) + (R : ℂ)) * (w - (j : ℂ) + (R : ℂ) + (a : ℂ))‖
          ≤ a / ((1 / 4 : ℝ) * (1 + z.im ^ 2)) := div_le_div_of_nonneg_left ha.le (by positivity) hd
        _ = 4 * a / (1 + z.im ^ 2) := by field_simp
    exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
  have hrt_dom : ∀ d : ℝ, 0 ≤ d → ‖rightTerm (w + (d : ℂ))‖ ≤ 8 / (1 + z.im ^ 2) := fun d hd => by
    unfold rightTerm
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_mul, norm_mul]
    have hre2 : 1 / 2 ≤ (w + (d : ℂ) - 2).re := by simp [w]; linarith
    have him2 : (w + (d : ℂ) - 2).im ^ 2 = z.im ^ 2 := by simp [w]
    have hge1 : (1 : ℝ) ≤ ‖w + (d : ℂ)‖ := by
      have : (5 / 2 : ℝ) ≤ (w + (d : ℂ)).re := by simp [w]; linarith
      exact le_trans (by norm_num) (this.trans (Complex.re_le_norm _))
    have hpair : (1 / 4 : ℝ) * (1 + z.im ^ 2) ≤ ‖w + (d : ℂ) - 1‖ * ‖w + (d : ℂ) - 2‖ := by
      have hp := norm_mul_ge_quarter (v := w + (d : ℂ) - 2) (a := 1) hre2 zero_lt_one
      rw [him2, Complex.ofReal_one, show w + (d : ℂ) - 2 + 1 = w + (d : ℂ) - 1 by ring, norm_mul] at hp
      exact hp.trans_eq (mul_comm _ _)
    have h3 : (1 / 4 : ℝ) * (1 + z.im ^ 2) ≤ ‖w + (d : ℂ)‖ * ‖w + (d : ℂ) - 1‖ * ‖w + (d : ℂ) - 2‖ := by
      rw [mul_assoc]
      exact hpair.trans (le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hge1)
    calc 2 / (‖w + (d : ℂ)‖ * ‖w + (d : ℂ) - 1‖ * ‖w + (d : ℂ) - 2‖)
        ≤ 2 / ((1 / 4 : ℝ) * (1 + z.im ^ 2)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
      _ = 8 / (1 + z.im ^ 2) := by rw [div_mul_eq_div_div, show (2 : ℝ) / (1 / 4) = 8 by norm_num]
  have hexpL : ‖Complex.exp (-w * (L : ℂ))‖ = Real.exp ((z.re - σ) * L) := by
    rw [Complex.norm_exp, show (-w * (L : ℂ)).re = (z.re - σ) * L by simp [w]]
  have hexpR : ‖Complex.exp (-w * (R : ℂ))‖ ≤ Real.exp ((z.re - σ) * L) := by
    rw [Complex.norm_exp, show (-w * (R : ℂ)).re = (z.re - σ) * R by simp [w]]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp_le1 : ∀ c : ℝ, 0 ≤ c → ‖Complex.exp (-((c * (R - L) : ℝ) : ℂ))‖ ≤ 1 := fun c hc => by
    rw [Complex.norm_exp]; simp only [Complex.neg_re, Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hLpart : ‖phiM a R w -
      2 * Complex.exp (-((R - L : ℝ) : ℂ)) * phiM a R (w - 1) +
      Complex.exp (-((2 * (R - L) : ℝ) : ℂ)) * phiM a R (w - 2)‖ ≤ 32 * a / (1 + z.im ^ 2) := by
    have hp0 : ‖phiM a R w‖ ≤ 8 * a / (1 + z.im ^ 2) := by simpa using hphi_dom 0 (by norm_num)
    have hp1 : ‖phiM a R (w - 1)‖ ≤ 8 * a / (1 + z.im ^ 2) := by simpa using hphi_dom 1 (by norm_num)
    have hp2 : ‖phiM a R (w - 2)‖ ≤ 8 * a / (1 + z.im ^ 2) := by simpa using hphi_dom 2 le_rfl
    have he1 : ‖Complex.exp (-((R - L : ℝ) : ℂ))‖ ≤ 1 := by simpa using hexp_le1 1 zero_le_one
    have he2 : ‖Complex.exp (-((2 * (R - L) : ℝ) : ℂ))‖ ≤ 1 := hexp_le1 2 (by norm_num)
    have hb1 : ‖2 * Complex.exp (-((R - L : ℝ) : ℂ)) * phiM a R (w - 1)‖ ≤ 2 * (8 * a / (1 + z.im ^ 2)) := by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith [mul_le_mul he1 hp1 (norm_nonneg _) zero_le_one]
    have hb2 : ‖Complex.exp (-((2 * (R - L) : ℝ) : ℂ)) * phiM a R (w - 2)‖ ≤ 8 * a / (1 + z.im ^ 2) := by
      rw [norm_mul]; exact (mul_le_mul he2 hp2 (norm_nonneg _) zero_le_one).trans (by linarith)
    exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans
      ((add_le_add (add_le_add hp0 hb1) hb2).trans_eq (by ring)))
  have hRpart : ‖rightTerm w -
      Complex.exp (-((a * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ)) -
      Complex.exp (-((R * (R - L) : ℝ) : ℂ)) * rightTerm (w + (R : ℂ)) +
      Complex.exp (-(((a + R) * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ) + (R : ℂ))‖ ≤
      32 / (1 + z.im ^ 2) := by
    have hr0 : ‖rightTerm w‖ ≤ 8 / (1 + z.im ^ 2) := by simpa using hrt_dom 0 le_rfl
    have hra : ‖rightTerm (w + (a : ℂ))‖ ≤ 8 / (1 + z.im ^ 2) := hrt_dom a ha.le
    have hrR : ‖rightTerm (w + (R : ℂ))‖ ≤ 8 / (1 + z.im ^ 2) := hrt_dom R (by linarith)
    have hraR : ‖rightTerm (w + (a : ℂ) + (R : ℂ))‖ ≤ 8 / (1 + z.im ^ 2) := by
      convert hrt_dom (a + R) (by linarith) using 2; push_cast; ring
    have h1 : ‖Complex.exp (-((a * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ))‖ ≤ 8 / (1 + z.im ^ 2) := by
      rw [norm_mul]; exact (mul_le_mul (hexp_le1 a ha.le) hra (norm_nonneg _) zero_le_one).trans (by linarith)
    have h2 : ‖Complex.exp (-((R * (R - L) : ℝ) : ℂ)) * rightTerm (w + (R : ℂ))‖ ≤ 8 / (1 + z.im ^ 2) := by
      rw [norm_mul]; exact (mul_le_mul (hexp_le1 R (by linarith)) hrR (norm_nonneg _) zero_le_one).trans (by linarith)
    have h3 : ‖Complex.exp (-(((a + R) * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ) + (R : ℂ))‖ ≤
        8 / (1 + z.im ^ 2) := by
      rw [norm_mul]; exact (mul_le_mul (hexp_le1 (a + R) (by linarith)) hraR (norm_nonneg _) zero_le_one).trans (by linarith)
    exact (norm_add_le _ _).trans
      ((add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans
        ((add_le_add (add_le_add (add_le_add hr0 h1) h2) h3).trans_eq (by ring)))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hexpL]
  have hm1 := mul_le_mul_of_nonneg_left hLpart (Real.exp_pos ((z.re - σ) * L)).le
  have hm2 := mul_le_mul hexpR hRpart (norm_nonneg _) (Real.exp_pos ((z.re - σ) * L)).le
  linarith only [hm1, hm2,
    show Real.exp ((z.re - σ) * L) * (32 * a / (1 + z.im ^ 2)) +
        Real.exp ((z.re - σ) * L) * (32 / (1 + z.im ^ 2)) =
      (32 * a + 32) * Real.exp ((z.re - σ) * L) / (1 + z.im ^ 2) by ring]

private lemma tendsto_laplaceTransform_hApprox {x a σ : ℝ}
    (hx : 4 ≤ x) (ha : 0 < a) (hσ : 3 < σ) {z : ℂ} (hz : z.re ≤ 1 / 2) :
    Tendsto (fun R : ℝ => laplaceTransform (hApprox (Real.log x) σ a R) z)
      atTop (𝓝 (explicitKernel x a z (σ : ℂ))) := by
  let L : ℝ := Real.log x
  have hL : 0 < L := Real.log_pos (by linarith)
  set w : ℂ := (σ : ℂ) - z
  have hwre : 5 / 2 ≤ w.re := by simp [w]; linarith
  have hphi_tend : Tendsto (fun R : ℝ => phiM a R w) atTop (𝓝 ((a : ℂ) / (w * (w + (a : ℂ))))) := by
    have hrem : Tendsto (fun R : ℝ => (a : ℂ) / ((w + (R : ℂ)) * (w + (R : ℂ) + (a : ℂ))))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun R : ℝ => a / R ^ 2) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_div, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg ha.le]
        have h1 : R ≤ ‖w + (R : ℂ)‖ := (by simp [w]; linarith : R ≤ (w + (R : ℂ)).re).trans (Complex.re_le_norm _)
        have h2 : R ≤ ‖w + (R : ℂ) + (a : ℂ)‖ :=
          (by simp [w]; linarith : R ≤ (w + (R : ℂ) + (a : ℂ)).re).trans (Complex.re_le_norm _)
        refine div_le_div_of_nonneg_left ha.le (by positivity) ?_
        have := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
        linarith only [this, show R * R = R ^ 2 by ring]
      · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_mul a
    simpa [phiM, sub_zero] using tendsto_const_nhds.sub hrem
  have ht_exp_neg : ∀ c : ℝ, 0 < c → Tendsto (fun R : ℝ => Real.exp (-c * (R - L))) atTop (𝓝 0) := fun c hc => by
    have h1 : Tendsto (fun R : ℝ => -c * (R - L)) atTop atBot := by
      have hsub : Tendsto (fun R : ℝ => R - L) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
      exact Tendsto.const_mul_atTop_of_neg (by linarith) hsub
    exact Real.tendsto_exp_atBot.comp h1
  have ht_L1 : Tendsto (fun R : ℝ => 2 * Complex.exp (-((R - L : ℝ) : ℂ)) * phiM a R (w - 1))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun R : ℝ => (16 * a) * Real.exp (-1 * (R - L))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max (L + 1) 1)] with R hR
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_mul,
        show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_exp]
      simp only [Complex.neg_re, Complex.ofReal_re]
      have hphi1 : ‖phiM a R (w - 1)‖ ≤ 8 * a := by
        unfold phiM
        have hb1 : ‖(a : ℂ) / ((w - 1) * (w - 1 + (a : ℂ)))‖ ≤ 4 * a := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
          have hd := norm_mul_ge_quarter (v := w - 1) (by simp [w]; linarith) ha
          refine (div_le_div_of_nonneg_left ha.le (by positivity) hd).trans ?_
          have : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * (1 + (w - 1).im ^ 2) := by nlinarith [sq_nonneg (w - 1).im]
          exact (div_le_div_of_nonneg_left ha.le (by norm_num) this).trans_eq (by ring)
        have hb2 : ‖(a : ℂ) / ((w - 1 + (R : ℂ)) * (w - 1 + (R : ℂ) + (a : ℂ)))‖ ≤ 4 * a := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
          have hd := norm_mul_ge_quarter (v := w - 1 + (R : ℂ)) (by simp [w]; linarith [le_max_right (L + 1) 1]) ha
          refine (div_le_div_of_nonneg_left ha.le (by positivity) hd).trans ?_
          have : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * (1 + (w - 1 + (R : ℂ)).im ^ 2) := by
            nlinarith [sq_nonneg (w - 1 + (R : ℂ)).im]
          exact (div_le_div_of_nonneg_left ha.le (by norm_num) this).trans_eq (by ring)
        exact (norm_sub_le _ _).trans (by linarith)
      rw [show -(R - L) = -1 * (R - L) by ring]
      nlinarith [Real.exp_pos (-1 * (R - L))]
    · simpa using (ht_exp_neg 1 zero_lt_one).const_mul (16 * a)
  have ht_L2 : Tendsto (fun R : ℝ => Complex.exp (-((2 * (R - L) : ℝ) : ℂ)) * phiM a R (w - 2))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun R : ℝ => (8 * a) * Real.exp (-2 * (R - L))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max (L + 1) 1)] with R hR
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_exp]
      simp only [Complex.neg_re, Complex.ofReal_re]
      have hphi2 : ‖phiM a R (w - 2)‖ ≤ 8 * a := by
        unfold phiM
        have hb1 : ‖(a : ℂ) / ((w - 2) * (w - 2 + (a : ℂ)))‖ ≤ 4 * a := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
          have hd := norm_mul_ge_quarter (v := w - 2) (by simp [w]; linarith) ha
          refine (div_le_div_of_nonneg_left ha.le (by positivity) hd).trans ?_
          have : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * (1 + (w - 2).im ^ 2) := by nlinarith [sq_nonneg (w - 2).im]
          exact (div_le_div_of_nonneg_left ha.le (by norm_num) this).trans_eq (by ring)
        have hb2 : ‖(a : ℂ) / ((w - 2 + (R : ℂ)) * (w - 2 + (R : ℂ) + (a : ℂ)))‖ ≤ 4 * a := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
          have hd := norm_mul_ge_quarter (v := w - 2 + (R : ℂ)) (by simp [w]; linarith [le_max_right (L + 1) 1]) ha
          refine (div_le_div_of_nonneg_left ha.le (by positivity) hd).trans ?_
          have : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * (1 + (w - 2 + (R : ℂ)).im ^ 2) := by
            nlinarith [sq_nonneg (w - 2 + (R : ℂ)).im]
          exact (div_le_div_of_nonneg_left ha.le (by norm_num) this).trans_eq (by ring)
        exact (norm_sub_le _ _).trans (by linarith)
      rw [show -(2 * (R - L)) = -2 * (R - L) by ring]
      nlinarith [Real.exp_pos (-2 * (R - L))]
    · simpa using (ht_exp_neg 2 (by norm_num)).const_mul (8 * a)
  have ht_R : Tendsto (fun R : ℝ =>
      Complex.exp (-w * (R : ℂ)) *
        (rightTerm w -
         Complex.exp (-((a * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ)) -
         Complex.exp (-((R * (R - L) : ℝ) : ℂ)) * rightTerm (w + (R : ℂ)) +
         Complex.exp (-(((a + R) * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ) + (R : ℂ))))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun R : ℝ => 32 * Real.exp ((z.re - σ) * R)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max (L + 1) 1)] with R hR
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_exp,
        show (-w * (R : ℂ)).re = (z.re - σ) * R by simp [w]]
      have hrt : ∀ d : ℝ, 0 ≤ d → ‖rightTerm (w + (d : ℂ))‖ ≤ 8 := fun d hd => by
        unfold rightTerm
        rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_mul, norm_mul]
        have hge1 : (1 : ℝ) ≤ ‖w + (d : ℂ)‖ := (by simp [w]; linarith : (1 : ℝ) ≤ (w + (d : ℂ)).re).trans (Complex.re_le_norm _)
        have hge2 : (1 / 2 : ℝ) ≤ ‖w + (d : ℂ) - 1‖ := (by simp [w]; linarith : (1 / 2 : ℝ) ≤ (w + (d : ℂ) - 1).re).trans (Complex.re_le_norm _)
        have hge3 : (1 / 2 : ℝ) ≤ ‖w + (d : ℂ) - 2‖ := (by simp [w]; linarith : (1 / 2 : ℝ) ≤ (w + (d : ℂ) - 2).re).trans (Complex.re_le_norm _)
        have hprod : (1 / 4 : ℝ) ≤ ‖w + (d : ℂ)‖ * ‖w + (d : ℂ) - 1‖ * ‖w + (d : ℂ) - 2‖ := by
          have := mul_le_mul hge1 hge2 (by norm_num) (norm_nonneg _)
          have := mul_le_mul this hge3 (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          linarith
        exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hprod).trans_eq (by norm_num)
      have he1 : ∀ c : ℝ, 0 ≤ c → ‖Complex.exp (-((c * (R - L) : ℝ) : ℂ))‖ ≤ 1 := fun c hc => by
        rw [Complex.norm_exp]; simp only [Complex.neg_re, Complex.ofReal_re]
        exact Real.exp_le_one_iff.mpr (by nlinarith [le_max_left (L + 1) 1])
      have hRpos : 0 ≤ R := by linarith [le_max_right (L + 1) 1]
      have hsum : ‖rightTerm w -
          Complex.exp (-((a * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ)) -
          Complex.exp (-((R * (R - L) : ℝ) : ℂ)) * rightTerm (w + (R : ℂ)) +
          Complex.exp (-(((a + R) * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ) + (R : ℂ))‖ ≤ 32 := by
        have r0 : ‖rightTerm w‖ ≤ 8 := by simpa using hrt 0 le_rfl
        have r1 : ‖Complex.exp (-((a * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ))‖ ≤ 8 := by
          rw [norm_mul]; exact (mul_le_mul (he1 a ha.le) (hrt a ha.le) (norm_nonneg _) zero_le_one).trans (by norm_num)
        have r2 : ‖Complex.exp (-((R * (R - L) : ℝ) : ℂ)) * rightTerm (w + (R : ℂ))‖ ≤ 8 := by
          rw [norm_mul]; exact (mul_le_mul (he1 R hRpos) (hrt R hRpos) (norm_nonneg _) zero_le_one).trans (by norm_num)
        have r3 : ‖Complex.exp (-(((a + R) * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ) + (R : ℂ))‖ ≤ 8 := by
          rw [norm_mul]
          have := hrt (a + R) (by linarith)
          rw [Complex.ofReal_add, ← add_assoc] at this
          exact (mul_le_mul (he1 (a + R) (by linarith)) this (norm_nonneg _) zero_le_one).trans (by norm_num)
        exact (norm_add_le _ _).trans
          ((add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans
            (by linarith only [r0, r1, r2, r3]))
      nlinarith [Real.exp_pos ((z.re - σ) * R)]
    · have hbot : Tendsto (fun R : ℝ => (z.re - σ) * R) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul 32
  have hmain : Tendsto (fun R : ℝ =>
      Complex.exp (-w * (L : ℂ)) *
        (phiM a R w -
         2 * Complex.exp (-((R - L : ℝ) : ℂ)) * phiM a R (w - 1) +
         Complex.exp (-((2 * (R - L) : ℝ) : ℂ)) * phiM a R (w - 2)) -
      Complex.exp (-w * (R : ℂ)) *
        (rightTerm w -
         Complex.exp (-((a * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ)) -
         Complex.exp (-((R * (R - L) : ℝ) : ℂ)) * rightTerm (w + (R : ℂ)) +
         Complex.exp (-(((a + R) * (R - L) : ℝ) : ℂ)) * rightTerm (w + (a : ℂ) + (R : ℂ))))
      atTop (𝓝 (explicitKernel x a z (σ : ℂ))) := by
    have hEq : explicitKernel x a z (σ : ℂ) =
        Complex.exp (-w * (L : ℂ)) * ((a : ℂ) / (w * (w + (a : ℂ))) - 0 + 0) - 0 := by
      unfold explicitKernel; dsimp only [w, L]
      rw [sub_zero, add_zero, sub_zero, mul_div_assoc]; congr 2; ring
    rw [hEq]
    exact (((hphi_tend.sub ht_L1).add ht_L2).const_mul _).sub ht_R
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (max (L + 1) 1)] with R hR
  exact (laplaceTransform_hApprox_eq (by linarith [le_max_left (L + 1) 1]) ha
    (by linarith [le_max_right (L + 1) 1]) (Or.inr (by linarith))).symm

theorem H_series_eq_H_explicit (hZL : ZeroLineProp) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    {x a σ : ℝ} (hx : 4 ≤ x) (ha : 0 < a) (hσ : 3 < σ) :
    H_series χ x a σ = H_explicit χ x a (σ : ℂ) := by
  let L : ℝ := Real.log x
  have hL : 0 < L := Real.log_pos (by linarith)
  have hm3 : 3 ≤ m := three_le_of_isPrimitive_ne_one hprim hne
  have hm_ne1 : m ≠ 1 := by omega
  -- For every R ≥ max (L + 1) 1, explicit formula holds for hApprox L σ a R
  have hexpl_R : ∀ R : ℝ, max (L + 1) 1 ≤ R →
      mangoldtSum χ (hApprox L σ a R) =
        -(∑' k : ℕ, laplaceTransform (hApprox L σ a R) (dirichletTrivialZero χ k)) -
        ∑' γ : ℝ, (zeroMult χ γ : ℂ) * laplaceTransform (hApprox L σ a R) (critPt γ) := by
    intro R hR
    have hLR : L ≤ R := by linarith [le_max_left (L + 1) 1]
    have hR1 : 1 ≤ R := (le_max_right (L + 1) 1).trans hR
    have hraw := mangoldtSum_eq_full_zero_sums_of_cubic hprim (continuous_hApprox (σ := σ) hLR)
      tsupport_hApprox_subset hLR (hasLaplaceCubicDecay_hApprox hL hLR ha (by linarith) hR1) hL
    rw [if_neg hm_ne1, zero_sub] at hraw
    have hcrit_rew :
        ∑' z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform (hApprox L σ a R)) z =
        ∑' γ : ℝ, (zeroMult χ γ : ℂ) * laplaceTransform (hApprox L σ a R) (critPt γ) := by
      have hpt_inj : Function.Injective critPt := fun x y h => by
        simpa [critPt] using congrArg Complex.im h
      have hsupp : Function.support
          (fun z : ℂ => dirichletCriticalZeroTerm χ (laplaceTransform (hApprox L σ a R)) z) ⊆
          Set.range critPt := by
        intro z hz
        by_contra hnot
        apply hz
        dsimp only [dirichletCriticalZeroTerm]
        split_ifs with hs
        · by_cases hL0 : χ.LFunction z = 0
          · have hre : z.re = 1 / 2 := hZL m χ z hs.1 hs.2 hL0
            exfalso; apply hnot; exact ⟨z.im, Complex.ext (by simp [critPt, hre]) (by simp [critPt])⟩
          · have han : AnalyticAt ℂ χ.LFunction z := (χ.differentiable_LFunction hne).analyticAt z
            have hm : meromorphicOrderAt χ.LFunction z ≠ ⊤ := by
              rw [← dirichletOrder_spec χ z]; exact WithTop.coe_ne_top
            rw [han.meromorphicOrderAt_eq] at hm
            have h0 : dirichletOrder χ z = 0 := by
              apply WithTop.coe_injective
              rw [dirichletOrder_spec χ z, han.meromorphicOrderAt_eq,
                han.analyticOrderAt_eq_zero.mpr hL0]; rfl
            simp [h0]
        · rfl
      rw [(hpt_inj.tsum_eq hsupp).symm]
      refine tsum_congr fun γ => ?_
      have hmem : (critPt γ).re ∈ Set.Ioo (0 : ℝ) 1 := by simp [critPt]; norm_num
      unfold dirichletCriticalZeroTerm
      rw [if_pos hmem, dirichletOrder_eq_zeroMult χ hne γ]
      simp
    rw [hraw, hcrit_rew]
  -- Pass R → ∞ on LHS (mangoldtSum)
  have ht_lhs : Tendsto (fun R : ℝ => mangoldtSum χ (hApprox L σ a R)) atTop (𝓝 (H_series χ x a σ)) := by
    obtain ⟨hsum_vm, _⟩ := tsum_vonMangoldt_div_rpow_le (show 1 < σ by linarith)
    refine tendsto_tsum_of_dominated_convergence hsum_vm (fun n => ?_) ?_
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [H_series]
      · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        by_cases hlt : x < (n : ℝ)
        · rw [if_pos hlt]
          have hLlt : L < Real.log (n : ℝ) := Real.log_lt_log (by linarith) hlt
          have h1 : Tendsto (fun R : ℝ => hApprox L σ a R (Real.log (n : ℝ))) atTop
              (𝓝 ((n : ℝ) ^ (-σ) * (1 - (x / (n : ℝ)) ^ a))) := by
            have he1 : Real.exp (-σ * Real.log (n : ℝ)) = (n : ℝ) ^ (-σ) := by
              rw [Real.rpow_def_of_pos hnpos]; congr 1; ring
            have he2 : Real.exp (-a * (Real.log (n : ℝ) - L)) = (x / (n : ℝ)) ^ a := by
              rw [Real.rpow_def_of_pos (div_pos (by linarith) hnpos),
                Real.log_div (by linarith) hnpos.ne']
              congr 1; dsimp [L]; ring
            have ht1 : Tendsto (fun R : ℝ => 1 - Real.exp (-R * (Real.log (n : ℝ) - L))) atTop (𝓝 1) := by
              have hbot : Tendsto (fun R : ℝ => -R * (Real.log (n : ℝ) - L)) atTop atBot := by
                have hneg : Tendsto (fun R : ℝ => -(Real.log (n : ℝ) - L) * R) atTop atBot :=
                  Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
                exact hneg.congr fun R => by ring
              simpa [sub_zero] using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hbot)
            have ht2 : Tendsto (fun R : ℝ => (1 - Real.exp (-(R - Real.log (n : ℝ)))) ^ 2) atTop (𝓝 1) := by
              have hbot : Tendsto (fun R : ℝ => -(R - Real.log (n : ℝ))) atTop atBot := by
                have h1' : Tendsto (fun R : ℝ => R - Real.log (n : ℝ)) atTop atTop :=
                  tendsto_id.atTop_add tendsto_const_nhds
                simpa using Tendsto.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0) h1'
              simpa [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp hbot)).pow 2
            have hprod := ((tendsto_const_nhds (x := (n : ℝ) ^ (-σ) * (1 - (x / (n : ℝ)) ^ a))).mul ht1).mul ht2
            simp only [mul_one] at hprod
            refine hprod.congr' ?_
            filter_upwards [eventually_ge_atTop (Real.log (n : ℝ))] with R hR
            rw [hApprox, if_pos ⟨hLlt.le, hR⟩, he1, he2]
          exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).const_mul _
        · rw [if_neg hlt]
          have hle : Real.log (n : ℝ) ≤ L := Real.log_le_log hnpos (not_lt.mp hlt)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (L + 1)] with R hR
          have h0 : hApprox L σ a R (Real.log (n : ℝ)) = 0 := by
            unfold hApprox
            split_ifs with hcond
            · have heq : Real.log (n : ℝ) = L := le_antisymm hle hcond.1
              simp [heq]
            · rfl
          simp [h0]
    · filter_upwards [eventually_ge_atTop (max (L + 1) 1)] with R hR n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hch := norm_char_le_one χ n
        have hh : ‖hApprox L σ a R (Real.log (n : ℝ))‖ ≤ 1 / (n : ℝ) ^ σ := by
          unfold hApprox
          split_ifs with hc
          · have hR0 : 0 ≤ R := by linarith [le_max_right (L + 1) 1]
            have he1 : 0 ≤ 1 - Real.exp (-a * (Real.log (n : ℝ) - L)) := by
              linarith [Real.exp_le_one_iff.mpr (show -a * (Real.log (n : ℝ) - L) ≤ 0 by nlinarith)]
            have he1' : 1 - Real.exp (-a * (Real.log (n : ℝ) - L)) ≤ 1 := by
              linarith [Real.exp_pos (-a * (Real.log (n : ℝ) - L))]
            have he2 : 0 ≤ 1 - Real.exp (-R * (Real.log (n : ℝ) - L)) := by
              linarith [Real.exp_le_one_iff.mpr (show -R * (Real.log (n : ℝ) - L) ≤ 0 by nlinarith)]
            have he2' : 1 - Real.exp (-R * (Real.log (n : ℝ) - L)) ≤ 1 := by
              linarith [Real.exp_pos (-R * (Real.log (n : ℝ) - L))]
            have he3 : (1 - Real.exp (-(R - Real.log (n : ℝ)))) ^ 2 ≤ 1 := by
              have ha1 : 0 ≤ 1 - Real.exp (-(R - Real.log (n : ℝ))) := by
                linarith [Real.exp_le_one_iff.mpr (show -(R - Real.log (n : ℝ)) ≤ 0 by linarith)]
              have ha2 : 1 - Real.exp (-(R - Real.log (n : ℝ))) ≤ 1 := by
                linarith [Real.exp_pos (-(R - Real.log (n : ℝ)))]
              nlinarith only [ha1, ha2]
            have hnn : 0 ≤ Real.exp (-σ * Real.log (n : ℝ)) * (1 - Real.exp (-a * (Real.log (n : ℝ) - L))) *
                (1 - Real.exp (-R * (Real.log (n : ℝ) - L))) * (1 - Real.exp (-(R - Real.log (n : ℝ)))) ^ 2 := by
              positivity
            rw [Real.norm_of_nonneg hnn]
            have hle1 : Real.exp (-σ * Real.log (n : ℝ)) * (1 - Real.exp (-a * (Real.log (n : ℝ) - L))) *
                (1 - Real.exp (-R * (Real.log (n : ℝ) - L))) * (1 - Real.exp (-(R - Real.log (n : ℝ)))) ^ 2 ≤
                Real.exp (-σ * Real.log (n : ℝ)) :=
              (mul_le_of_le_one_right (by positivity) he3).trans
                ((mul_le_of_le_one_right (by positivity) he2').trans
                  (mul_le_of_le_one_right (Real.exp_pos _).le he1'))
            refine hle1.trans_eq ?_
            rw [show -σ * Real.log (n : ℝ) = Real.log (n : ℝ) * (-σ) by ring, ← Real.rpow_def_of_pos hnpos,
              Real.rpow_neg hnpos.le, one_div]
          · rw [norm_zero]; positivity
        have h1 : ‖χ (n : ZMod m)‖ * ArithmeticFunction.vonMangoldt n ≤ ArithmeticFunction.vonMangoldt n :=
          mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg hch
        calc ‖χ (n : ZMod m)‖ * ArithmeticFunction.vonMangoldt n * ‖hApprox L σ a R (Real.log (n : ℝ))‖
            ≤ ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) ^ σ) :=
              mul_le_mul h1 hh (norm_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
          _ = ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by ring
  -- Pass R → ∞ on trivial zeros
  have ht_triv : Tendsto
      (fun R : ℝ => ∑' k : ℕ, laplaceTransform (hApprox L σ a R) (dirichletTrivialZero χ k))
      atTop (𝓝 (∑' k : ℕ, explicitKernel x a (dirichletTrivialZero χ k) (σ : ℂ))) := by
    have htriv_re : ∀ k : ℕ, (dirichletTrivialZero χ k).re ≤ -(2 * (k : ℝ)) := fun k => by
      unfold dirichletTrivialZero; split_ifs <;> simp
    have htriv_im : ∀ k : ℕ, (dirichletTrivialZero χ k).im = 0 := fun k => by
      unfold dirichletTrivialZero; split_ifs <;> simp
    have hdom_sum : Summable (fun k : ℕ => (32 * a + 32) * Real.exp (-σ * L) * (Real.exp (-2 * L)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
    refine tendsto_tsum_of_dominated_convergence hdom_sum (fun k => ?_) ?_
    · exact tendsto_laplaceTransform_hApprox hx ha hσ
        ((htriv_re k).trans (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    · filter_upwards [eventually_ge_atTop (max (L + 1) 1)] with R hR k
      have hre : (dirichletTrivialZero χ k).re ≤ 1 / 2 :=
        (htriv_re k).trans (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h1 := laplaceTransform_hApprox_dom hL (le_max_left (L + 1) 1 |>.trans hR) ha hσ
        (le_max_right (L + 1) 1 |>.trans hR) hre
      rw [htriv_im k] at h1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one] at h1
      refine h1.trans ?_
      have heq : Real.exp (-σ * L) * (Real.exp (-2 * L)) ^ k =
          Real.exp ((-(2 * (k : ℝ)) - σ) * L) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [mul_assoc, heq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [htriv_re k])) (by positivity)
  -- Pass R → ∞ on critical zeros
  have ht_crit : Tendsto
      (fun R : ℝ => ∑' γ : ℝ, (zeroMult χ γ : ℂ) * laplaceTransform (hApprox L σ a R) (critPt γ))
      atTop (𝓝 (∑' γ : ℝ, (zeroMult χ γ : ℂ) * explicitKernel x a (critPt γ) (σ : ℂ))) := by
    have hsum_crit : Summable (fun γ : ℝ =>
        ((32 * a + 32) * Real.exp ((1 / 2 - σ) * L)) * ((zeroMult χ γ : ℝ) / (1 + γ ^ 2))) :=
      (summable_zeroMult_div_one_add_sq hZL χ hprim hne).mul_left _
    refine tendsto_tsum_of_dominated_convergence hsum_crit (fun γ => ?_) ?_
    · exact (tendsto_laplaceTransform_hApprox hx ha hσ (by simp [critPt])).const_mul _
    · filter_upwards [eventually_ge_atTop (max (L + 1) 1)] with R hR γ
      rw [norm_mul, Complex.norm_natCast]
      have h1 := laplaceTransform_hApprox_dom hL (le_max_left (L + 1) 1 |>.trans hR) ha hσ
        (le_max_right (L + 1) 1 |>.trans hR) (z := critPt γ) (by simp [critPt])
      simp only [critPt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
        Complex.mul_im] at h1
      refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq ?_
      ring
  have ht_rhs : Tendsto (fun R : ℝ => mangoldtSum χ (hApprox L σ a R)) atTop
      (𝓝 (H_explicit χ x a (σ : ℂ))) := by
    refine (ht_triv.neg.sub ht_crit).congr' ?_
    filter_upwards [eventually_ge_atTop (max (L + 1) 1)] with R hR
    exact (hexpl_R R hR).symm
  exact tendsto_nhds_unique ht_lhs ht_rhs

end Conjectures.Goldbach.AlcSmoothedPrimeSeries
