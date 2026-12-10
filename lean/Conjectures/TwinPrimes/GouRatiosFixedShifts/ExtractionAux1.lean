import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Defs

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.ExtractionAux1 in Goldbach-Proofs, revision a072e191a. -/

/-!
Holomorphy of the parametric integrals appearing in the ratios hypothesis:
differentiation under the integral sign in the two numerator shifts.
-/

namespace GouLegendre

open Complex MeasureTheory Metric

noncomputable section

/-- Differentiation under the integral sign for an integrand of the form `g (φ x + u) * c x`,
where `g` is holomorphic on an open set containing all the points `φ x + u`. -/
theorem paramIntegral_hasDerivAt {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) {φ c : ℝ → ℂ} (hφ : Continuous φ) (hc : Continuous c)
    (hmem : ∀ u ∈ V, ∀ x : ℝ, φ x + u ∈ U) (a b : ℝ) {u₀ : ℂ} (hu₀ : u₀ ∈ V) :
    HasDerivAt (fun u => ∫ x in a..b, g (φ x + u) * c x)
      (∫ x in a..b, deriv g (φ x + u₀) * c x) u₀ := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hV u₀ hu₀
  have hK : closedBall u₀ (ρ / 2) ⊆ V :=
    (closedBall_subset_ball (by linarith : ρ / 2 < ρ)).trans hsub
  have hg' : ContinuousOn (deriv g) U := (hg.deriv hU).continuousOn
  have hFc : ∀ u ∈ V, Continuous (fun x : ℝ => g (φ x + u) * c x) := by
    intro u hu
    exact (hg.continuousOn.comp_continuous (hφ.add continuous_const)
      (fun x => hmem u hu x)).mul hc
  have hF'c : ContinuousOn (fun w : ℂ × ℝ => deriv g (φ w.2 + w.1) * c w.2)
      (V ×ˢ (Set.univ : Set ℝ)) := by
    refine ContinuousOn.mul ?_ (hc.comp continuous_snd).continuousOn
    exact hg'.comp (f := fun w : ℂ × ℝ => φ w.2 + w.1)
      ((hφ.comp continuous_snd).add continuous_fst).continuousOn
      (fun w hw => hmem w.1 hw.1 w.2)
  have hcp : IsCompact (closedBall u₀ (ρ / 2) ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall u₀ (ρ / 2)).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hcp.exists_bound_of_continuousOn
    (f := fun w : ℂ × ℝ => deriv g (φ w.2 + w.1) * c w.2)
    (hF'c.mono (Set.prod_mono hK (Set.subset_univ _)))
  have hF'x : Continuous (fun x : ℝ => deriv g (φ x + u₀) * c x) :=
    (hg'.comp_continuous (hφ.add continuous_const) (fun x => hmem u₀ hu₀ x)).mul hc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun u x => g (φ x + u) * c x)
    (F' := fun u x => deriv g (φ x + u) * c x) (bound := fun _ => C)
    (closedBall_mem_nhds u₀ (by linarith : 0 < ρ / 2))
    (Filter.mem_of_superset (hV.mem_nhds hu₀)
      (fun u hu => (hFc u hu).aestronglyMeasurable))
    ((hFc u₀ hu₀).intervalIntegrable a b) hF'x.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ht u hu => hC (u, t) ⟨hu, Set.uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ u hu => ?_)).2
  have hd : HasDerivAt g (deriv g (φ t + u)) (φ t + u) :=
    ((hg _ (hmem u (hK hu) t)).differentiableAt (hU.mem_nhds (hmem u (hK hu) t))).hasDerivAt
  have h1 : HasDerivAt (fun w : ℂ => φ t + w) 1 u := by
    simpa using (hasDerivAt_id u).const_add (φ t)
  have h2 := (hd.comp u h1).mul_const (c t)
  simpa [Function.comp_def] using h2

/-- The open strip on which all the functions below are holomorphic. -/
def strip : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ s.re < 1}

theorem strip_isOpen : IsOpen strip := by
  unfold strip
  exact (isOpen_lt continuous_const Complex.continuous_re).and
    (isOpen_lt Complex.continuous_re continuous_const)

theorem zeta_differentiableOn_strip : DifferentiableOn ℂ riemannZeta strip := by
  intro s hs
  refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
  rintro rfl
  have h := hs.2
  simp at h

theorem chi_differentiableOn_strip : DifferentiableOn ℂ chi strip := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  have hs1 : 1 / 2 < s.re := hs.1
  have hs2 : s.re < 1 := hs.2
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s - 1 / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop)
      (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma ((1 - s) / 2)) s := by
    have hG : DifferentiableAt ℂ Complex.Gamma ((1 - s) / 2) := by
      apply Complex.differentiableAt_Gamma
      intro m h
      have hre := congrArg Complex.re h
      rw [Complex.div_ofNat_re, Complex.sub_re, Complex.one_re, Complex.neg_re,
        Complex.natCast_re] at hre
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact hG.comp s (by fun_prop)
  have h3 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) s := by
    have hG : DifferentiableAt ℂ Complex.Gamma (s / 2) := by
      apply Complex.differentiableAt_Gamma
      intro m h
      have hre := congrArg Complex.re h
      rw [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact hG.comp s (by fun_prop)
  have h4 : Complex.Gamma (s / 2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [Complex.div_ofNat_re]
    linarith
  exact (h1.mul h2).div h3 h4

theorem mem_strip {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) {w u : ℂ}
    (hw : w.re = 1 / 2 + η + u.re) (hu : ‖u‖ < 3 * η / 4) : w ∈ strip := by
  have h2 := abs_le.mp (Complex.abs_re_le_norm u)
  show 1 / 2 < w.re ∧ w.re < 1
  rw [hw]
  constructor
  · linarith [h2.1]
  · linarith [h2.2]

/-- The ratio integral appearing in the ratios hypothesis. -/
def Jint (Q : ℝ) (a b u v : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..Q,
    riemannZeta (1 / 2 + (a + u) + (x : ℂ) * I) *
        riemannZeta (1 / 2 + (b + v) + ((-x : ℝ) : ℂ) * I) /
      (riemannZeta (1 / 2 + a + (x : ℂ) * I) *
        riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * I))

/-- The derivative of `Jint` in the first shift at the origin. -/
def J1int (Q : ℝ) (a b v : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..Q,
    riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * I + v) *
      (deriv riemannZeta (1 / 2 + a + (x : ℂ) * I) /
        (riemannZeta (1 / 2 + a + (x : ℂ) * I) *
          riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * I)))

/-- The integral of the functional-equation factors in the ratios hypothesis. -/
def Gint (Q : ℝ) (a b u v : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..Q, chi (1 / 2 + a + u + (x : ℂ) * I) * chi (1 / 2 + b + v - (x : ℂ) * I)

section lines

variable {η : ℝ} {a b : ℂ}

theorem lineA_mem (hη : 0 < η) (hη' : η ≤ 1 / 50) (ha : a.re = η) {u : ℂ}
    (hu : ‖u‖ < 3 * η / 4) (x : ℝ) : 1 / 2 + a + (x : ℂ) * I + u ∈ strip :=
  mem_strip hη hη' (by simp [ha]) hu

theorem lineB_mem (hη : 0 < η) (hη' : η ≤ 1 / 50) (hb : b.re = η) {v : ℂ}
    (hv : ‖v‖ < 3 * η / 4) (x : ℝ) : 1 / 2 + b + ((-x : ℝ) : ℂ) * I + v ∈ strip :=
  mem_strip hη hη' (by simp [hb]) hv

theorem lineC_mem (hη : 0 < η) (hη' : η ≤ 1 / 50) (hb : b.re = η) {v : ℂ}
    (hv : ‖v‖ < 3 * η / 4) (x : ℝ) : 1 / 2 + b - (x : ℂ) * I + v ∈ strip :=
  mem_strip hη hη' (by simp [hb]) hv

theorem lineA_mem0 (hη : 0 < η) (hη' : η ≤ 1 / 50) (ha : a.re = η) (x : ℝ) :
    1 / 2 + a + (x : ℂ) * I ∈ strip := by
  have h := lineA_mem hη hη' ha (u := 0) (by rw [norm_zero]; positivity) x
  rwa [add_zero] at h

theorem lineB_mem0 (hη : 0 < η) (hη' : η ≤ 1 / 50) (hb : b.re = η) (x : ℝ) :
    1 / 2 + b + ((-x : ℝ) : ℂ) * I ∈ strip := by
  have h := lineB_mem hη hη' hb (v := 0) (by rw [norm_zero]; positivity) x
  rwa [add_zero] at h

theorem Jint_hasDerivAt (hne : ∀ s ∈ strip, riemannZeta s ≠ 0) (hη : 0 < η)
    (hη' : η ≤ 1 / 50) (ha : a.re = η) (hb : b.re = η) (Q : ℝ) {v : ℂ}
    (hv : ‖v‖ < 3 * η / 4) {u₀ : ℂ} (hu₀ : ‖u₀‖ < 3 * η / 4) :
    HasDerivAt (fun u => Jint Q a b u v)
      (∫ x in (0 : ℝ)..Q, deriv riemannZeta (1 / 2 + a + (x : ℂ) * I + u₀) *
        (riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * I + v) /
          (riemannZeta (1 / 2 + a + (x : ℂ) * I) *
            riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * I)))) u₀ := by
  have hφ : Continuous (fun x : ℝ => 1 / 2 + a + (x : ℂ) * I) := by fun_prop
  have hψ : Continuous (fun x : ℝ => 1 / 2 + b + ((-x : ℝ) : ℂ) * I) := by fun_prop
  have hzc := zeta_differentiableOn_strip.continuousOn
  have hc : Continuous (fun x : ℝ => riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * I + v) /
      (riemannZeta (1 / 2 + a + (x : ℂ) * I) *
        riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * I))) := by
    refine Continuous.div₀ ?_ (Continuous.fun_mul ?_ ?_) ?_
    · exact hzc.comp_continuous (hψ.add continuous_const)
        (fun x => lineB_mem hη hη' hb hv x)
    · exact hzc.comp_continuous hφ (fun x => lineA_mem0 hη hη' ha x)
    · exact hzc.comp_continuous hψ (fun x => lineB_mem0 hη hη' hb x)
    · intro x
      exact mul_ne_zero (hne _ (lineA_mem0 hη hη' ha x)) (hne _ (lineB_mem0 hη hη' hb x))
  have h := paramIntegral_hasDerivAt strip_isOpen
    (isOpen_ball (x := (0 : ℂ)) (ε := 3 * η / 4))
    zeta_differentiableOn_strip hφ hc
    (fun u hu x => lineA_mem hη hη' ha (mem_ball_zero_iff.mp hu) x) 0 Q
    (u₀ := u₀) (mem_ball_zero_iff.mpr hu₀)
  have key : (fun u => Jint Q a b u v) = fun u => ∫ x in (0 : ℝ)..Q,
      riemannZeta (1 / 2 + a + (x : ℂ) * I + u) *
        (riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * I + v) /
          (riemannZeta (1 / 2 + a + (x : ℂ) * I) *
            riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * I))) := by
    funext u
    unfold Jint
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [show (1 / 2 + (a + u) + (x : ℂ) * I) = 1 / 2 + a + (x : ℂ) * I + u by ring,
      show (1 / 2 + (b + v) + ((-x : ℝ) : ℂ) * I) = 1 / 2 + b + ((-x : ℝ) : ℂ) * I + v by ring,
      mul_div_assoc]
  rw [key]
  exact h

theorem Jint_differentiableOn (hne : ∀ s ∈ strip, riemannZeta s ≠ 0) (hη : 0 < η)
    (hη' : η ≤ 1 / 50) (ha : a.re = η) (hb : b.re = η) (Q : ℝ) {v : ℂ}
    (hv : ‖v‖ < 3 * η / 4) :
    DifferentiableOn ℂ (fun u => Jint Q a b u v) (ball (0 : ℂ) (3 * η / 4)) :=
  fun _ hu => (Jint_hasDerivAt hne hη hη' ha hb Q hv
    (mem_ball_zero_iff.mp hu)).differentiableAt.differentiableWithinAt

theorem Jint_deriv_zero (hne : ∀ s ∈ strip, riemannZeta s ≠ 0) (hη : 0 < η)
    (hη' : η ≤ 1 / 50) (ha : a.re = η) (hb : b.re = η) (Q : ℝ) {v : ℂ}
    (hv : ‖v‖ < 3 * η / 4) :
    deriv (fun u => Jint Q a b u v) 0 = J1int Q a b v := by
  rw [(Jint_hasDerivAt hne hη hη' ha hb Q hv (u₀ := 0)
    (by rw [norm_zero]; positivity)).deriv]
  unfold J1int
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  rw [add_zero]
  ring

theorem J1int_hasDerivAt (hne : ∀ s ∈ strip, riemannZeta s ≠ 0) (hη : 0 < η)
    (hη' : η ≤ 1 / 50) (ha : a.re = η) (hb : b.re = η) (Q : ℝ) {v₀ : ℂ}
    (hv₀ : ‖v₀‖ < 3 * η / 4) :
    HasDerivAt (fun v => J1int Q a b v)
      (∫ x in (0 : ℝ)..Q, deriv riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * I + v₀) *
        (deriv riemannZeta (1 / 2 + a + (x : ℂ) * I) /
          (riemannZeta (1 / 2 + a + (x : ℂ) * I) *
            riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * I)))) v₀ := by
  have hφ : Continuous (fun x : ℝ => 1 / 2 + a + (x : ℂ) * I) := by fun_prop
  have hψ : Continuous (fun x : ℝ => 1 / 2 + b + ((-x : ℝ) : ℂ) * I) := by fun_prop
  have hzc := zeta_differentiableOn_strip.continuousOn
  have hzd := (zeta_differentiableOn_strip.deriv strip_isOpen).continuousOn
  have hc : Continuous (fun x : ℝ => deriv riemannZeta (1 / 2 + a + (x : ℂ) * I) /
      (riemannZeta (1 / 2 + a + (x : ℂ) * I) *
        riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * I))) := by
    refine Continuous.div₀ ?_ (Continuous.fun_mul ?_ ?_) ?_
    · exact hzd.comp_continuous hφ (fun x => lineA_mem0 hη hη' ha x)
    · exact hzc.comp_continuous hφ (fun x => lineA_mem0 hη hη' ha x)
    · exact hzc.comp_continuous hψ (fun x => lineB_mem0 hη hη' hb x)
    · intro x
      exact mul_ne_zero (hne _ (lineA_mem0 hη hη' ha x)) (hne _ (lineB_mem0 hη hη' hb x))
  have h := paramIntegral_hasDerivAt strip_isOpen
    (isOpen_ball (x := (0 : ℂ)) (ε := 3 * η / 4))
    zeta_differentiableOn_strip hψ hc
    (fun v hv x => lineB_mem hη hη' hb (mem_ball_zero_iff.mp hv) x) 0 Q
    (u₀ := v₀) (mem_ball_zero_iff.mpr hv₀)
  exact h

theorem J1int_differentiableOn (hne : ∀ s ∈ strip, riemannZeta s ≠ 0) (hη : 0 < η)
    (hη' : η ≤ 1 / 50) (ha : a.re = η) (hb : b.re = η) (Q : ℝ) :
    DifferentiableOn ℂ (fun v => J1int Q a b v) (ball (0 : ℂ) (3 * η / 4)) :=
  fun _ hv => (J1int_hasDerivAt hne hη hη' ha hb Q
    (mem_ball_zero_iff.mp hv)).differentiableAt.differentiableWithinAt

theorem J1int_deriv_zero (hne : ∀ s ∈ strip, riemannZeta s ≠ 0) (hη : 0 < η)
    (hη' : η ≤ 1 / 50) (ha : a.re = η) (hb : b.re = η) (Q : ℝ) :
    deriv (fun v => J1int Q a b v) 0 =
      ∫ x in (0 : ℝ)..Q, Zl (1 / 2 + a + (x : ℂ) * I) *
        Zl (1 / 2 + b + ((-x : ℝ) : ℂ) * I) := by
  rw [(J1int_hasDerivAt hne hη hη' ha hb Q (v₀ := 0)
    (by rw [norm_zero]; positivity)).deriv]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  rw [add_zero]
  unfold Zl
  ring

theorem Gint_differentiableOn_left (hη : 0 < η) (hη' : η ≤ 1 / 50) (ha : a.re = η)
    (hb : b.re = η) (Q : ℝ) {v : ℂ} (hv : ‖v‖ < 3 * η / 4) :
    DifferentiableOn ℂ (fun u => Gint Q a b u v) (ball (0 : ℂ) (3 * η / 4)) := by
  have hφ : Continuous (fun x : ℝ => 1 / 2 + a + (x : ℂ) * I) := by fun_prop
  have hcc := chi_differentiableOn_strip.continuousOn
  have hc : Continuous (fun x : ℝ => chi (1 / 2 + b + v - (x : ℂ) * I)) :=
    hcc.comp_continuous (by fun_prop) (fun x => mem_strip hη hη' (by simp [hb]) hv)
  have key : (fun u => Gint Q a b u v) = fun u => ∫ x in (0 : ℝ)..Q,
      chi (1 / 2 + a + (x : ℂ) * I + u) * chi (1 / 2 + b + v - (x : ℂ) * I) := by
    funext u
    unfold Gint
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [show (1 / 2 + a + u + (x : ℂ) * I) = 1 / 2 + a + (x : ℂ) * I + u by ring]
  rw [key]
  intro u hu
  exact (paramIntegral_hasDerivAt strip_isOpen
    (isOpen_ball (x := (0 : ℂ)) (ε := 3 * η / 4))
    chi_differentiableOn_strip hφ hc
    (fun u hu x => lineA_mem hη hη' ha (mem_ball_zero_iff.mp hu) x) 0 Q
    hu).differentiableAt.differentiableWithinAt

theorem Gint_differentiableOn_right (hη : 0 < η) (hη' : η ≤ 1 / 50) (ha : a.re = η)
    (hb : b.re = η) (Q : ℝ) :
    DifferentiableOn ℂ (fun v => Gint Q a b 0 v) (ball (0 : ℂ) (3 * η / 4)) := by
  have hψ : Continuous (fun x : ℝ => 1 / 2 + b - (x : ℂ) * I) := by fun_prop
  have hcc := chi_differentiableOn_strip.continuousOn
  have hc : Continuous (fun x : ℝ => chi (1 / 2 + a + (x : ℂ) * I)) :=
    hcc.comp_continuous (by fun_prop) (fun x => lineA_mem0 hη hη' ha x)
  have key : (fun v => Gint Q a b 0 v) = fun v => ∫ x in (0 : ℝ)..Q,
      chi (1 / 2 + b - (x : ℂ) * I + v) * chi (1 / 2 + a + (x : ℂ) * I) := by
    funext v
    unfold Gint
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [show (1 / 2 + a + 0 + (x : ℂ) * I) = 1 / 2 + a + (x : ℂ) * I by ring,
      show (1 / 2 + b + v - (x : ℂ) * I) = 1 / 2 + b - (x : ℂ) * I + v by ring, mul_comm]
  rw [key]
  intro v hv
  exact (paramIntegral_hasDerivAt strip_isOpen
    (isOpen_ball (x := (0 : ℂ)) (ε := 3 * η / 4))
    chi_differentiableOn_strip hψ hc
    (fun v hv x => lineC_mem hη hη' hb (mem_ball_zero_iff.mp hv) x) 0 Q
    hv).differentiableAt.differentiableWithinAt

end lines

end

end GouLegendre
