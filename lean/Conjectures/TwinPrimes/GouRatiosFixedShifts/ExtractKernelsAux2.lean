import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.ZetaBounds
import Conjectures.TwinPrimes.GouRatiosFixedShifts.ExtractKernelsAux1

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.ExtractKernelsAux2 in Goldbach-Proofs, revision a072e191a. -/

/-!
Zeta factor bookkeeping for the extraction of the ratios kernels: normal forms of `Yker`
on the two tori, one-variable holomorphy and the derivative computations.
-/

namespace GouLegendre

open Complex MeasureTheory Metric

noncomputable section

theorem ek_ne_one_of_one_lt_re {s : ℂ} (h : 1 < s.re) : s ≠ 1 := by
  rintro rfl
  simp at h

theorem ek_ne_one_of_re_lt_one {s : ℂ} (h : s.re < 1) : s ≠ 1 := by
  rintro rfl
  simp at h

theorem ek_re_bounds_of_mem_ball {ρ' : ℝ} {u : ℂ} (hu : u ∈ ball (0 : ℂ) ρ') :
    -ρ' < u.re ∧ u.re < ρ' := by
  have h1 : ‖u‖ < ρ' := mem_ball_zero_iff.mp hu
  have h2 := abs_le.mp (Complex.abs_re_le_norm u)
  constructor <;> linarith [h2.1, h2.2]

theorem ek_diffAt_comp (f g : ℂ → ℂ) {u : ℂ} (hf : DifferentiableAt ℂ f (g u))
    (hg : DifferentiableAt ℂ g u) : DifferentiableAt ℂ (fun w => f (g w)) u :=
  hf.comp u hg

theorem ek_hasDerivAt_comp_shift {f : ℂ → ℂ} {c : ℂ} (hf : DifferentiableAt ℂ f c) {g : ℂ → ℂ}
    (hg : ∀ u, g u = u + c) : HasDerivAt (fun u => f (g u)) (deriv f c) 0 := by
  have e : (fun u => f (g u)) = fun u => f (u + c) := by
    funext u
    rw [hg]
  have h : HasDerivAt f (deriv f c) (0 + c) := by
    rw [zero_add]
    exact hf.hasDerivAt
  rw [e]
  exact HasDerivAt.comp_add_const (0 : ℂ) c h

theorem ek_izf_of_ne_one {s : ℂ} (hs : s ≠ 1) : izf s = (riemannZeta s)⁻¹ := by
  simp [izf, hs]

theorem ek_izf_one_sub (t : ℂ) : izf (1 - t) = -t * (riemannZeta₁ (1 - t))⁻¹ := by
  by_cases ht : t = 0
  · subst ht
    simp [izf]
  · have h1 : (1 : ℂ) - t ≠ 1 := by
      intro h
      apply ht
      linear_combination (-1 : ℂ) * h
    rw [ek_izf_of_ne_one h1, inv_riemannZeta_eq_sub_mul_of_ne_one h1]
    ring

theorem ek_riemannZeta₁_one_sub_ne_zero (hRH : RiemannHypothesis) {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    riemannZeta₁ (1 - t) ≠ 0 := by
  by_cases h0 : t = 0
  · subst h0
    simp
  · have h1 : (1 : ℂ) - t ≠ 1 := by
      intro h
      apply h0
      linear_combination (-1 : ℂ) * h
    have h2 := abs_le.mp (Complex.abs_re_le_norm t)
    have hre : 1 / 2 < ((1 : ℂ) - t).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith [h2.2]
    have hz := zeta_ne_zero_of_RH hRH hre h1
    rw [riemannZeta_eq_inv_sub_mul h1] at hz
    exact right_ne_zero_of_mul hz

theorem ek_izf_one_sub_differentiableOn (hRH : RiemannHypothesis) {ρ' : ℝ} (hρ' : ρ' ≤ 1 / 2) :
    DifferentiableOn ℂ (fun t => izf (1 - t)) (ball (0 : ℂ) ρ') := by
  have e : (fun t => izf (1 - t)) = fun t => -t * (riemannZeta₁ (1 - t))⁻¹ := funext ek_izf_one_sub
  rw [e]
  intro t ht
  have ht' : ‖t‖ < 1 / 2 := lt_of_lt_of_le (mem_ball_zero_iff.mp ht) hρ'
  have hd : DifferentiableAt ℂ (fun t : ℂ => riemannZeta₁ (1 - t)) t :=
    ek_diffAt_comp riemannZeta₁ (fun t => 1 - t) differentiable_riemannZeta₁.differentiableAt
      (by fun_prop)
  have hm : DifferentiableAt ℂ (fun t : ℂ => -t * (riemannZeta₁ (1 - t))⁻¹) t :=
    DifferentiableAt.mul (by fun_prop) (hd.inv (ek_riemannZeta₁_one_sub_ne_zero hRH ht'))
  exact hm.differentiableWithinAt

theorem ek_izf_one_sub_zero : izf (1 - 0) = 0 := by simp [izf]

theorem ek_izf_one_sub_deriv : deriv (fun t => izf (1 - t)) 0 = -1 := by
  have e : (fun t => izf (1 - t)) = fun t => -t * (riemannZeta₁ (1 - t))⁻¹ := funext ek_izf_one_sub
  rw [e]
  have hd0 : DifferentiableAt ℂ (fun t : ℂ => riemannZeta₁ (1 - t)) 0 :=
    ek_diffAt_comp riemannZeta₁ (fun t => 1 - t) differentiable_riemannZeta₁.differentiableAt
      (by fun_prop)
  have hne : riemannZeta₁ (1 - 0) ≠ 0 := by simp
  have hd : HasDerivAt (fun t : ℂ => (riemannZeta₁ (1 - t))⁻¹)
      (deriv (fun t : ℂ => (riemannZeta₁ (1 - t))⁻¹) 0) 0 := (hd0.inv hne).hasDerivAt
  have h1 : HasDerivAt (fun t : ℂ => -t) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
  have h2 : HasDerivAt (fun t : ℂ => -t * (riemannZeta₁ (1 - t))⁻¹)
      (-1 * (riemannZeta₁ (1 - 0))⁻¹ +
        -0 * deriv (fun t : ℂ => (riemannZeta₁ (1 - t))⁻¹) 0) 0 := h1.mul hd
  rw [h2.deriv]
  simp

/-- The zeta part of the diagonal kernel. -/
def ek_Nf (z u v : ℂ) : ℂ :=
  riemannZeta (1 + z + u + v) * riemannZeta (1 + z) * (riemannZeta (1 + z + u))⁻¹ *
    (riemannZeta (1 + z + v))⁻¹

theorem ek_Nf_differentiableOn_left {ρ' : ℝ} {z v : ℂ} (hz : 2 * ρ' ≤ z.re)
    (hv : v ∈ ball (0 : ℂ) ρ') :
    DifferentiableOn ℂ (fun u => ek_Nf z u v) (ball (0 : ℂ) ρ') := by
  intro u hu
  have hu' := ek_re_bounds_of_mem_ball hu
  have hv' := ek_re_bounds_of_mem_ball hv
  have hρ : 0 < ρ' := pos_of_mem_ball hu
  have hre1 : 1 < (1 + z + u + v).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [hu'.1, hv'.1]
  have hre2 : 1 < (1 + z + u).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [hu'.1]
  have h1 : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (1 + z + u + v)) u :=
    ek_diffAt_comp riemannZeta (fun u => 1 + z + u + v)
      (differentiableAt_riemannZeta (ek_ne_one_of_one_lt_re hre1)) (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (1 + z + u)) u :=
    ek_diffAt_comp riemannZeta (fun u => 1 + z + u)
      (differentiableAt_riemannZeta (ek_ne_one_of_one_lt_re hre2)) (by fun_prop)
  have h2ne : riemannZeta (1 + z + u) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre2
  have h3 : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (1 + z + u + v) * riemannZeta (1 + z) *
      (riemannZeta (1 + z + u))⁻¹ * (riemannZeta (1 + z + v))⁻¹) u :=
    ((h1.mul_const _).mul (h2.inv h2ne)).mul_const _
  exact h3.differentiableWithinAt

theorem ek_Nf_differentiableOn_right {ρ' : ℝ} {z u : ℂ} (hz : 2 * ρ' ≤ z.re)
    (hu : u ∈ ball (0 : ℂ) ρ') :
    DifferentiableOn ℂ (fun v => ek_Nf z u v) (ball (0 : ℂ) ρ') := by
  intro v hv
  have hu' := ek_re_bounds_of_mem_ball hu
  have hv' := ek_re_bounds_of_mem_ball hv
  have hρ : 0 < ρ' := pos_of_mem_ball hu
  have hre1 : 1 < (1 + z + u + v).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [hu'.1, hv'.1]
  have hre2 : 1 < (1 + z + v).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [hv'.1]
  have h1 : DifferentiableAt ℂ (fun v : ℂ => riemannZeta (1 + z + u + v)) v :=
    ek_diffAt_comp riemannZeta (fun v => 1 + z + u + v)
      (differentiableAt_riemannZeta (ek_ne_one_of_one_lt_re hre1)) (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun v : ℂ => riemannZeta (1 + z + v)) v :=
    ek_diffAt_comp riemannZeta (fun v => 1 + z + v)
      (differentiableAt_riemannZeta (ek_ne_one_of_one_lt_re hre2)) (by fun_prop)
  have h2ne : riemannZeta (1 + z + v) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre2
  have h3 : DifferentiableAt ℂ (fun v : ℂ => riemannZeta (1 + z + u + v) * riemannZeta (1 + z) *
      (riemannZeta (1 + z + u))⁻¹ * (riemannZeta (1 + z + v))⁻¹) v :=
    ((h1.mul_const _).mul_const _).mul (h2.inv h2ne)
  exact h3.differentiableWithinAt

theorem ek_Nf_hasDerivAt {ρ' : ℝ} {z v : ℂ} (hz : 2 * ρ' ≤ z.re) (hv : v ∈ ball (0 : ℂ) ρ') :
    HasDerivAt (fun u => ek_Nf z u v) (Zl (1 + z + v) - Zl (1 + z)) 0 := by
  have hρ : 0 < ρ' := pos_of_mem_ball hv
  have hv' := ek_re_bounds_of_mem_ball hv
  have hre1 : 1 < (1 + z + v).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [hv'.1]
  have hre0 : 1 < (1 + z).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hne1 := riemannZeta_ne_zero_of_one_lt_re hre1
  have hne0 := riemannZeta_ne_zero_of_one_lt_re hre0
  have hA : HasDerivAt (fun u : ℂ => riemannZeta (1 + z + u + v))
      (deriv riemannZeta (1 + z + v)) 0 :=
    ek_hasDerivAt_comp_shift (differentiableAt_riemannZeta (ek_ne_one_of_one_lt_re hre1))
      (g := fun u => 1 + z + u + v) (fun u => by
        show 1 + z + u + v = u + (1 + z + v)
        ring)
  have hB : HasDerivAt (fun u : ℂ => riemannZeta (1 + z + u)) (deriv riemannZeta (1 + z)) 0 :=
    ek_hasDerivAt_comp_shift (differentiableAt_riemannZeta (ek_ne_one_of_one_lt_re hre0))
      (g := fun u => 1 + z + u) (fun u => by
        show 1 + z + u = u + (1 + z)
        ring)
  have hne0' : riemannZeta (1 + z + 0) ≠ 0 := by rwa [add_zero]
  have htot : HasDerivAt (fun u : ℂ => riemannZeta (1 + z + u + v) * riemannZeta (1 + z) *
      (riemannZeta (1 + z + u))⁻¹ * (riemannZeta (1 + z + v))⁻¹)
      ((deriv riemannZeta (1 + z + v) * riemannZeta (1 + z) * (riemannZeta (1 + z + 0))⁻¹ +
        riemannZeta (1 + z + 0 + v) * riemannZeta (1 + z) *
          (-deriv riemannZeta (1 + z) / riemannZeta (1 + z + 0) ^ 2)) *
        (riemannZeta (1 + z + v))⁻¹) 0 :=
    ((hA.mul_const _).mul (hB.inv hne0')).mul_const _
  have e : (deriv riemannZeta (1 + z + v) * riemannZeta (1 + z) * (riemannZeta (1 + z + 0))⁻¹ +
        riemannZeta (1 + z + 0 + v) * riemannZeta (1 + z) *
          (-deriv riemannZeta (1 + z) / riemannZeta (1 + z + 0) ^ 2)) *
        (riemannZeta (1 + z + v))⁻¹ = Zl (1 + z + v) - Zl (1 + z) := by
    simp only [add_zero]
    unfold Zl
    field_simp
    ring
  rw [e] at htot
  exact htot

theorem ek_Zl_differentiableAt_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : DifferentiableAt ℂ Zl s := by
  have hs1 : s ≠ 1 := ek_ne_one_of_one_lt_re hs
  have hopen : IsOpen {w : ℂ | w ≠ 1} := isOpen_ne
  have hd : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hd' : DifferentiableAt ℂ (deriv riemannZeta) s :=
    (hd.deriv hopen).differentiableAt (hopen.mem_nhds hs1)
  have h : DifferentiableAt ℂ (fun s => deriv riemannZeta s / riemannZeta s) s :=
    hd'.div (differentiableAt_riemannZeta hs1) (riemannZeta_ne_zero_of_one_lt_re hs)
  exact h

theorem ek_Zl_shift_differentiableOn {ρ' : ℝ} {z : ℂ} (hz : 2 * ρ' ≤ z.re) :
    DifferentiableOn ℂ (fun v => Zl (1 + z + v) - Zl (1 + z)) (ball (0 : ℂ) ρ') := by
  intro v hv
  have hρ : 0 < ρ' := pos_of_mem_ball hv
  have hv' := ek_re_bounds_of_mem_ball hv
  have hre1 : 1 < (1 + z + v).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [hv'.1]
  have h : DifferentiableAt ℂ (fun v : ℂ => Zl (1 + z + v)) v :=
    ek_diffAt_comp Zl (fun v => 1 + z + v) (ek_Zl_differentiableAt_of_one_lt_re hre1) (by fun_prop)
  exact (h.sub_const _).differentiableWithinAt

theorem ek_Zl_shift_deriv {z : ℂ} (hz : 0 < z.re) :
    deriv (fun v => Zl (1 + z + v) - Zl (1 + z)) 0 = deriv Zl (1 + z) := by
  have hre0 : 1 < (1 + z).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have h : HasDerivAt (fun v : ℂ => Zl (1 + z + v)) (deriv Zl (1 + z)) 0 :=
    ek_hasDerivAt_comp_shift (ek_Zl_differentiableAt_of_one_lt_re hre0)
      (g := fun v => 1 + z + v) (fun v => by
        show 1 + z + v = v + (1 + z)
        ring)
  exact (h.sub_const (Zl (1 + z))).deriv

theorem ek_Nf_bounded {ρ ρ' : ℝ} {z : ℂ} (hρ : ρ < ρ') (hz : 2 * ρ' ≤ z.re) :
    ∃ B : ℝ, ∀ u ∈ closedBall (0 : ℂ) ρ, ∀ v ∈ closedBall (0 : ℂ) ρ, ‖ek_Nf z u v‖ ≤ B := by
  have hK : IsCompact (closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : ℂ) ρ) :=
    (isCompact_closedBall 0 ρ).prod (isCompact_closedBall 0 ρ)
  have hcont : ContinuousOn (fun x : ℂ × ℂ => ek_Nf z x.1 x.2)
      (closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : ℂ) ρ) := by
    intro x hx
    have hu : x.1 ∈ ball (0 : ℂ) ρ' := closedBall_subset_ball hρ hx.1
    have hv : x.2 ∈ ball (0 : ℂ) ρ' := closedBall_subset_ball hρ hx.2
    have hu' := ek_re_bounds_of_mem_ball hu
    have hv' := ek_re_bounds_of_mem_ball hv
    have hρ0 : 0 < ρ' := pos_of_mem_ball hu
    have hre1 : 1 < (1 + z + x.1 + x.2).re := by
      simp only [Complex.add_re, Complex.one_re]
      linarith [hu'.1, hv'.1]
    have hre2 : 1 < (1 + z + x.1).re := by
      simp only [Complex.add_re, Complex.one_re]
      linarith [hu'.1]
    have hre3 : 1 < (1 + z + x.2).re := by
      simp only [Complex.add_re, Complex.one_re]
      linarith [hv'.1]
    have c1 : ContinuousAt (fun x : ℂ × ℂ => riemannZeta (1 + z + x.1 + x.2)) x :=
      ContinuousAt.comp (f := fun x : ℂ × ℂ => 1 + z + x.1 + x.2) (g := riemannZeta)
        (differentiableAt_riemannZeta (ek_ne_one_of_one_lt_re hre1)).continuousAt (by fun_prop)
    have c2 : ContinuousAt (fun x : ℂ × ℂ => riemannZeta (1 + z + x.1)) x :=
      ContinuousAt.comp (f := fun x : ℂ × ℂ => 1 + z + x.1) (g := riemannZeta)
        (differentiableAt_riemannZeta (ek_ne_one_of_one_lt_re hre2)).continuousAt (by fun_prop)
    have c3 : ContinuousAt (fun x : ℂ × ℂ => riemannZeta (1 + z + x.2)) x :=
      ContinuousAt.comp (f := fun x : ℂ × ℂ => 1 + z + x.2) (g := riemannZeta)
        (differentiableAt_riemannZeta (ek_ne_one_of_one_lt_re hre3)).continuousAt (by fun_prop)
    have c4 : ContinuousAt (fun x : ℂ × ℂ => riemannZeta (1 + z + x.1 + x.2) *
        riemannZeta (1 + z) * (riemannZeta (1 + z + x.1))⁻¹ * (riemannZeta (1 + z + x.2))⁻¹) x :=
      ((c1.mul continuousAt_const).mul (c2.inv₀ (riemannZeta_ne_zero_of_one_lt_re hre2))).mul
        (c3.inv₀ (riemannZeta_ne_zero_of_one_lt_re hre3))
    exact c4.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨B, fun u hu v hv => hB (u, v) ⟨hu, hv⟩⟩

theorem ek_Nf_zero_left {z v : ℂ} (h1 : riemannZeta (1 + z + v) ≠ 0)
    (h0 : riemannZeta (1 + z) ≠ 0) : ek_Nf z 0 v = 1 := by
  unfold ek_Nf
  rw [add_zero]
  field_simp

/-- Normal form of the diagonal kernel. -/
theorem ek_Yker_diag_eq {η r : ℝ} {z u v : ℂ} (hz : z = ((2 * η : ℝ) : ℂ) + (r : ℂ) * I)
    (hu : -(2 * η) < u.re) (hv : -(2 * η) < v.re) :
    Yker ((η : ℂ) + u) ((η : ℂ) + (r : ℂ) * I + v) (η : ℂ) ((η : ℂ) + (r : ℂ) * I) =
      ek_Nf z u v * ek_Eprod z (z + v) (z + u) := by
  have hzre : z.re = 2 * η := by
    rw [hz]
    simp
  have e1 : (1 : ℂ) + ((η : ℂ) + u) + ((η : ℂ) + (r : ℂ) * I + v) = 1 + z + u + v := by
    rw [hz]
    push_cast
    ring
  have e2 : (1 : ℂ) + (η : ℂ) + ((η : ℂ) + (r : ℂ) * I) = 1 + z := by
    rw [hz]
    push_cast
    ring
  have e3 : (1 : ℂ) + ((η : ℂ) + u) + ((η : ℂ) + (r : ℂ) * I) = 1 + z + u := by
    rw [hz]
    push_cast
    ring
  have e4 : (1 : ℂ) + ((η : ℂ) + (r : ℂ) * I + v) + (η : ℂ) = 1 + z + v := by
    rw [hz]
    push_cast
    ring
  have e5 : (η : ℂ) + ((η : ℂ) + (r : ℂ) * I) = z := by
    rw [hz]
    push_cast
    ring
  have e6 : (η : ℂ) + (r : ℂ) * I + v + (η : ℂ) = z + v := by
    rw [hz]
    push_cast
    ring
  have e7 : (η : ℂ) + u + ((η : ℂ) + (r : ℂ) * I) = z + u := by
    rw [hz]
    push_cast
    ring
  have h3 : (1 : ℂ) + z + u ≠ 1 := ek_ne_one_of_one_lt_re (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have h4 : (1 : ℂ) + z + v ≠ 1 := ek_ne_one_of_one_lt_re (by
    simp only [Complex.add_re, Complex.one_re]
    linarith)
  have hA1 : -(1 / 4) ≤ ((η : ℂ) + (r : ℂ) * I + v + (η : ℂ)).re := by
    rw [e6, Complex.add_re]
    linarith
  have hA2 : -(1 / 4) ≤ ((η : ℂ) + u + ((η : ℂ) + (r : ℂ) * I)).re := by
    rw [e7, Complex.add_re]
    linarith
  unfold Yker ek_Nf
  rw [ek_Aker_eq hA1 hA2, e1, e2, e3, e4, e5, e6, e7, ek_izf_of_ne_one h3, ek_izf_of_ne_one h4]

/-- Normal form of the swapped kernel. -/
theorem ek_Yker_swap_eq {η r : ℝ} {z u v : ℂ} (hz : z = ((2 * η : ℝ) : ℂ) + (r : ℂ) * I)
    (hu : u.re ≤ 1 / 4) (hv : v.re ≤ 1 / 4) :
    Yker (-((η : ℂ) + (r : ℂ) * I) - v) (-(η : ℂ) - u) (η : ℂ) ((η : ℂ) + (r : ℂ) * I) =
      izf (1 - u) * izf (1 - v) *
        (riemannZeta (1 - z - u - v) * riemannZeta (1 + z) * ek_Eprod z (-u) (-v)) := by
  have e1 : (1 : ℂ) + (-((η : ℂ) + (r : ℂ) * I) - v) + (-(η : ℂ) - u) = 1 - z - u - v := by
    rw [hz]
    push_cast
    ring
  have e2 : (1 : ℂ) + (η : ℂ) + ((η : ℂ) + (r : ℂ) * I) = 1 + z := by
    rw [hz]
    push_cast
    ring
  have e3 : (1 : ℂ) + (-((η : ℂ) + (r : ℂ) * I) - v) + ((η : ℂ) + (r : ℂ) * I) = 1 - v := by
    ring
  have e4 : (1 : ℂ) + (-(η : ℂ) - u) + (η : ℂ) = 1 - u := by ring
  have e5 : (η : ℂ) + ((η : ℂ) + (r : ℂ) * I) = z := by
    rw [hz]
    push_cast
    ring
  have e6 : -(η : ℂ) - u + (η : ℂ) = -u := by ring
  have e7 : -((η : ℂ) + (r : ℂ) * I) - v + ((η : ℂ) + (r : ℂ) * I) = -v := by ring
  have hA1 : -(1 / 4) ≤ (-(η : ℂ) - u + (η : ℂ)).re := by
    rw [e6, Complex.neg_re]
    linarith
  have hA2 : -(1 / 4) ≤ (-((η : ℂ) + (r : ℂ) * I) - v + ((η : ℂ) + (r : ℂ) * I)).re := by
    rw [e7, Complex.neg_re]
    linarith
  unfold Yker
  rw [ek_Aker_eq hA1 hA2, e1, e2, e3, e4, e5, e6, e7]
  ring

theorem ek_shift_mem_Om {ρ' : ℝ} {z t : ℂ} (hz : 2 * ρ' ≤ z.re) (ht : t ∈ ball (0 : ℂ) ρ') :
    z + t ∈ ek_Om := by
  have ht' := ek_re_bounds_of_mem_ball ht
  have hρ : 0 < ρ' := pos_of_mem_ball ht
  show -(1 / 4) < (z + t).re
  rw [Complex.add_re]
  linarith [ht'.1]

theorem ek_PN_differentiableOn_left {ρ' : ℝ} {z v : ℂ} (hz : 2 * ρ' ≤ z.re)
    (hv : v ∈ ball (0 : ℂ) ρ') (n : ℕ) :
    DifferentiableOn ℂ
      (fun u => ek_Nf z u v * ∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u)))
      (ball (0 : ℂ) ρ') := by
  have h1 : DifferentiableOn ℂ
      (fun u => ∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u))) (ball (0 : ℂ) ρ') := by
    refine DifferentiableOn.fun_finsetProd (fun p _ => ?_)
    have h : DifferentiableOn ℂ (fun u : ℂ => ek_efac p z (z + v) (z + u)) (ball (0 : ℂ) ρ') :=
      (ek_efac_differentiableOn_right p z (z + v)).comp (f := fun u : ℂ => z + u) (by fun_prop)
        (fun u hu => ek_shift_mem_Om hz hu)
    exact (differentiableOn_const _).add h
  exact (ek_Nf_differentiableOn_left hz hv).mul h1

theorem ek_PN_differentiableOn_right {ρ' : ℝ} {z u : ℂ} (hz : 2 * ρ' ≤ z.re)
    (hu : u ∈ ball (0 : ℂ) ρ') (n : ℕ) :
    DifferentiableOn ℂ
      (fun v => ek_Nf z u v * ∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u)))
      (ball (0 : ℂ) ρ') := by
  have h1 : DifferentiableOn ℂ
      (fun v => ∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u))) (ball (0 : ℂ) ρ') := by
    refine DifferentiableOn.fun_finsetProd (fun p _ => ?_)
    have h : DifferentiableOn ℂ (fun v : ℂ => ek_efac p z (z + v) (z + u)) (ball (0 : ℂ) ρ') :=
      (ek_efac_differentiableOn_left p z (z + u)).comp (f := fun v : ℂ => z + v) (by fun_prop)
        (fun v hv => ek_shift_mem_Om hz hv)
    exact (differentiableOn_const _).add h
  exact (ek_Nf_differentiableOn_right hz hu).mul h1

theorem ek_PN_zero {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ek_Nf z 0 0 * ∏ p ∈ Finset.range n, (1 + ek_efac p z (z + 0) (z + 0)) = 1 := by
  have hre0 : 1 < (1 + z).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hne0 := riemannZeta_ne_zero_of_one_lt_re hre0
  have h1 : ek_Nf z 0 0 = 1 := ek_Nf_zero_left (by rwa [add_zero]) hne0
  rw [h1, one_mul]
  refine Finset.prod_eq_one (fun p _ => ?_)
  rw [add_zero, ek_efac_self_left, add_zero]

/-- Uniform convergence on the torus of the finite stages of the diagonal kernel. -/
theorem ek_PN_uniform {ρ ρ' : ℝ} {z : ℂ} (hρ : 0 < ρ) (hρ' : ρ < ρ') (hz : 2 * ρ' ≤ z.re) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ u ∈ sphere (0 : ℂ) ρ, ∀ v ∈ sphere (0 : ℂ) ρ,
      ‖ek_Nf z u v * ∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u)) -
        ek_Nf z u v * ek_Eprod z (z + v) (z + u)‖ ≤ ε := by
  intro ε hε
  obtain ⟨B, hB⟩ := ek_Nf_bounded hρ' hz
  have hz0 : 0 ≤ z.re := by linarith
  have hK : IsCompact ((fun x : ℂ × ℂ => (z + x.2, z + x.1)) ''
      (closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : ℂ) ρ)) :=
    ((isCompact_closedBall 0 ρ).prod (isCompact_closedBall 0 ρ)).image (by fun_prop)
  have hKO : ∀ x ∈ ((fun x : ℂ × ℂ => (z + x.2, z + x.1)) ''
      (closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : ℂ) ρ)),
      -(1 / 4) < x.1.re ∧ -(1 / 4) < x.2.re := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨ek_shift_mem_Om hz (closedBall_subset_ball hρ' hy.2),
      ek_shift_mem_Om hz (closedBall_subset_ball hρ' hy.1)⟩
  have hunif := Metric.tendstoUniformlyOn_iff.mp (ek_Eprod_tendstoUniformlyOn hz0 hK hKO)
  have hB' : 0 < |B| + 1 := by positivity
  filter_upwards [hunif (ε / (|B| + 1)) (by positivity)] with n hn u hu v hv
  have hu' : u ∈ closedBall (0 : ℂ) ρ := sphere_subset_closedBall hu
  have hv' : v ∈ closedBall (0 : ℂ) ρ := sphere_subset_closedBall hv
  have hmem : (z + v, z + u) ∈ ((fun x : ℂ × ℂ => (z + x.2, z + x.1)) ''
      (closedBall (0 : ℂ) ρ ×ˢ closedBall (0 : ℂ) ρ)) := ⟨(u, v), ⟨hu', hv'⟩, rfl⟩
  have h1 : ‖(∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u))) -
      ek_Eprod z (z + v) (z + u)‖ < ε / (|B| + 1) := by
    have h := hn (z + v, z + u) hmem
    rw [dist_comm, dist_eq_norm] at h
    exact h
  have h2 : ‖ek_Nf z u v‖ ≤ |B| + 1 :=
    (hB u hu' v hv').trans ((le_abs_self B).trans (by linarith))
  rw [← mul_sub, norm_mul]
  calc ‖ek_Nf z u v‖ * ‖(∏ p ∈ Finset.range n, (1 + ek_efac p z (z + v) (z + u))) -
        ek_Eprod z (z + v) (z + u)‖
      ≤ (|B| + 1) * (ε / (|B| + 1)) := mul_le_mul h2 (le_of_lt h1) (norm_nonneg _) hB'.le
    _ = ε := by field_simp

theorem ek_swapK_differentiableOn_left {ρ' : ℝ} {z v : ℂ} (hz : 2 * ρ' ≤ z.re)
    (hρ'4 : ρ' ≤ 1 / 4) (hv : v ∈ ball (0 : ℂ) ρ') :
    DifferentiableOn ℂ
      (fun u => riemannZeta (1 - z - u - v) * riemannZeta (1 + z) * ek_Eprod z (-u) (-v))
      (ball (0 : ℂ) ρ') := by
  have hv' := ek_re_bounds_of_mem_ball hv
  have hρ : 0 < ρ' := pos_of_mem_ball hv
  have hz0 : 0 ≤ z.re := by linarith
  have h1 : DifferentiableOn ℂ (fun u : ℂ => riemannZeta (1 - z - u - v))
      (ball (0 : ℂ) ρ') := by
    intro u hu
    have hu' := ek_re_bounds_of_mem_ball hu
    have hre : (1 - z - u - v).re < 1 := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith [hu'.1, hv'.1]
    exact (ek_diffAt_comp riemannZeta (fun u => 1 - z - u - v)
      (differentiableAt_riemannZeta (ek_ne_one_of_re_lt_one hre)) (by fun_prop)).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (fun u : ℂ => ek_Eprod z (-u) (-v)) (ball (0 : ℂ) ρ') := by
    have hE := ek_Eprod_differentiableOn_left hz0 (s₂ := -v) (by
      rw [Complex.neg_re]
      linarith [hv'.2])
    exact hE.comp (f := fun u : ℂ => -u) (by fun_prop) (fun u hu => by
      have hu' := ek_re_bounds_of_mem_ball hu
      show -(1 / 4) < (-u).re
      rw [Complex.neg_re]
      linarith [hu'.2])
  exact (h1.mul_const _).mul h2

theorem ek_swapK_differentiableOn_right {ρ' : ℝ} {z u : ℂ} (hz : 2 * ρ' ≤ z.re)
    (hρ'4 : ρ' ≤ 1 / 4) (hu : u ∈ ball (0 : ℂ) ρ') :
    DifferentiableOn ℂ
      (fun v => riemannZeta (1 - z - u - v) * riemannZeta (1 + z) * ek_Eprod z (-u) (-v))
      (ball (0 : ℂ) ρ') := by
  have hu' := ek_re_bounds_of_mem_ball hu
  have hρ : 0 < ρ' := pos_of_mem_ball hu
  have hz0 : 0 ≤ z.re := by linarith
  have h1 : DifferentiableOn ℂ (fun v : ℂ => riemannZeta (1 - z - u - v))
      (ball (0 : ℂ) ρ') := by
    intro v hv
    have hv' := ek_re_bounds_of_mem_ball hv
    have hre : (1 - z - u - v).re < 1 := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith [hu'.1, hv'.1]
    exact (ek_diffAt_comp riemannZeta (fun v => 1 - z - u - v)
      (differentiableAt_riemannZeta (ek_ne_one_of_re_lt_one hre)) (by fun_prop)).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (fun v : ℂ => ek_Eprod z (-u) (-v)) (ball (0 : ℂ) ρ') := by
    have hE := ek_Eprod_differentiableOn_right hz0 (s₁ := -u) (by
      rw [Complex.neg_re]
      linarith [hu'.2])
    exact hE.comp (f := fun v : ℂ => -v) (by fun_prop) (fun v hv => by
      have hv' := ek_re_bounds_of_mem_ball hv
      show -(1 / 4) < (-v).re
      rw [Complex.neg_re]
      linarith [hv'.2])
  exact (h1.mul_const _).mul h2

end

end GouLegendre
