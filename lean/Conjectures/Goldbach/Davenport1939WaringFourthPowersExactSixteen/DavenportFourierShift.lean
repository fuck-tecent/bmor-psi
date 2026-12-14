import Mathlib
open scoped BigOperators
namespace DavenportFourierShift
noncomputable section

def powerDiff {s : ℕ} (j : ℕ) (x y : Fin s → ℤ) : ℤ :=
  ∑ i, ((x i)^j-(y i)^j)

theorem shift1 {s : ℕ} (x y : Fin s → ℤ) (v : ℤ) :
    powerDiff 1 (fun i => x i-v) (fun i => y i-v) = powerDiff 1 x y := by
  unfold powerDiff
  congr 1
  ext i
  ring

theorem shift2 {s : ℕ} (x y : Fin s → ℤ) (v : ℤ) :
    powerDiff 2 (fun i => x i-v) (fun i => y i-v) = powerDiff 2 x y - 2*v*powerDiff 1 x y := by
  unfold powerDiff
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  ext i
  ring

theorem shift3 {s : ℕ} (x y : Fin s → ℤ) (v : ℤ) :
    powerDiff 3 (fun i => x i-v) (fun i => y i-v) =
      powerDiff 3 x y - 3*v*powerDiff 2 x y + 3*v^2*powerDiff 1 x y := by
  unfold powerDiff
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  ext i
  ring

theorem shift4 {s : ℕ} (x y : Fin s → ℤ) (v : ℤ) :
    powerDiff 4 (fun i => x i-v) (fun i => y i-v) =
      powerDiff 4 x y - 4*v*powerDiff 3 x y + 6*v^2*powerDiff 2 x y - 4*v^3*powerDiff 1 x y := by
  unfold powerDiff
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  ext i
  ring

/-- The two lower degree conditions survive shifting. On this locus the cubic
difference stays fixed and the quartic difference changes by -4 v h. -/
theorem shift_locus {s : ℕ} (x y : Fin s → ℤ) (v h : ℤ) :
    (powerDiff 1 (fun i => x i-v) (fun i => y i-v) = 0 ∧
     powerDiff 2 (fun i => x i-v) (fun i => y i-v) = 0 ∧
     powerDiff 3 (fun i => x i-v) (fun i => y i-v) = h) ↔
    (powerDiff 1 x y = 0 ∧ powerDiff 2 x y = 0 ∧ powerDiff 3 x y = h) := by
  rw [shift1, shift2, shift3]
  constructor
  · rintro ⟨h1,h2,h3⟩
    simp [h1] at h2
    simp [h1,h2] at h3
    exact ⟨h1,h2,h3⟩
  · rintro ⟨h1,h2,h3⟩
    simp [h1,h2,h3]

theorem shift_quartic_on_locus {s : ℕ} (x y : Fin s → ℤ) {v h : ℤ}
    (hl : powerDiff 1 x y = 0 ∧ powerDiff 2 x y = 0 ∧ powerDiff 3 x y = h) :
    powerDiff 4 (fun i => x i-v) (fun i => y i-v) = powerDiff 4 x y - 4*v*h := by
  rw [shift4, hl.1, hl.2.1, hl.2.2]
  ring

def phase (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)

theorem phase_add (a b : ℝ) : phase (a+b)=phase a*phase b := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def correction {s : ℕ} (v : ℤ) (γ δ : Fin s → ℝ) : ℝ :=
  -(v:ℝ)*(∑ i, (γ i-δ i))

theorem lower_linear_shift {s : ℕ} (x y : Fin s → ℤ) (v : ℤ) (γ δ : Fin s → ℝ) :
    ∑ i, (γ i*((x i-v:ℤ):ℝ)-δ i*((y i-v:ℤ):ℝ)) =
      (∑ i, (γ i*(x i:ℝ)-δ i*(y i:ℝ))) + correction v γ δ := by
  rw [correction, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

/-- Exact phase decomposition in the corrected Wooley shift, on the
vanishing first/second moment locus and cubic-difference h. -/
theorem corrected_phase_shift {s : ℕ} (x y : Fin s → ℤ)
    {v h : ℤ} (θ : ℝ) (γ δ : Fin s → ℝ)
    (hl : powerDiff 1 x y = 0 ∧ powerDiff 2 x y = 0 ∧ powerDiff 3 x y = h) :
    phase (θ * (powerDiff 4 (fun i => x i-v) (fun i => y i-v):ℝ) +
      ∑ i, (γ i*((x i-v:ℤ):ℝ)-δ i*((y i-v:ℤ):ℝ))) =
    (phase (θ*(powerDiff 4 x y:ℝ) + ∑ i, (γ i*(x i:ℝ)-δ i*(y i:ℝ))) *
      phase (-(4:ℝ)*(h:ℝ)*(v:ℝ)*θ)) * phase (correction v γ δ) := by
  rw [shift_quartic_on_locus x y hl, lower_linear_shift, ← phase_add, ← phase_add]
  congr 1
  push_cast
  ring

theorem phase_continuous : Continuous phase := by
  unfold phase
  fun_prop

theorem phase_int_period (k : ℤ) :
    (∫ t : ℝ in (0 : ℝ)..1, phase ((k:ℝ)*t)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk, phase]
  · have hc : ((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hk)
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have he (t : ℝ) : phase ((k:ℝ)*t) =
        Complex.exp (((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I))*(t:ℂ)) := by
      unfold phase
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    simp [Complex.exp_int_mul_two_pi_mul_I, hk]

/-- A finite two-coefficient Fourier projection, before integrating in the quartic coordinate. -/
theorem two_coefficient_projection {I : Type*} (S : Finset I) (c : I → ℂ)
    (k₁ k₂ : I → ℤ) (h₁ h₂ : ℤ) :
    (∫ u : ℝ in (0 : ℝ)..1, ∫ v : ℝ in (0 : ℝ)..1,
      ∑ j ∈ S, c j * phase (((k₁ j-h₁:ℤ):ℝ)*u + ((k₂ j-h₂:ℤ):ℝ)*v)) =
      ∑ j ∈ S, if k₁ j = h₁ ∧ k₂ j = h₂ then c j else 0 := by
  have hFour (u : ℝ) :
      (∫ v : ℝ in (0 : ℝ)..1,
        ∑ j ∈ S, c j * phase (((k₁ j-h₁:ℤ):ℝ)*u + ((k₂ j-h₂:ℤ):ℝ)*v)) =
        ∑ j ∈ S, (c j * phase (((k₁ j-h₁:ℤ):ℝ)*u)) *
          (if k₂ j-h₂ = 0 then 1 else 0) := by
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      simp_rw [phase_add, ← mul_assoc, intervalIntegral.integral_const_mul, phase_int_period]
    · intro j _
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (phase_continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))
  simp_rw [hFour]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, phase_int_period]
    by_cases h₁' : k₁ j = h₁ <;> by_cases h₂' : k₂ j = h₂ <;> simp [sub_eq_zero, h₁', h₂']
  · intro j _
    apply Continuous.intervalIntegrable
    exact (continuous_const.mul (phase_continuous.comp (continuous_const.mul continuous_id))).mul continuous_const

/-- Summing all admitted low-frequency projections recovers the unweighted sum. -/
theorem sum_two_coefficient_projection {I : Type*} (S : Finset I) (c : I → ℂ)
    (k₁ k₂ : I → ℤ) (H₁ H₂ : Finset ℤ)
    (h₁ : ∀ j ∈ S, k₁ j ∈ H₁) (h₂ : ∀ j ∈ S, k₂ j ∈ H₂) :
    (∑ a ∈ H₁, ∑ b ∈ H₂, ∫ u : ℝ in (0 : ℝ)..1, ∫ v : ℝ in (0 : ℝ)..1,
      ∑ j ∈ S, c j * phase (((k₁ j-a:ℤ):ℝ)*u + ((k₂ j-b:ℤ):ℝ)*v)) =
      ∑ j ∈ S, c j := by
  simp_rw [two_coefficient_projection]
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have e (a : ℤ) :
      (∑ b ∈ H₂, if k₁ j = a ∧ k₂ j = b then c j else 0) =
        if k₁ j = a then c j else 0 := by
    by_cases ha : k₁ j = a
    · simp [ha, Finset.sum_ite_eq, h₂ j hj]
    · simp [ha]
  simp_rw [e]
  simp [Finset.sum_ite_eq, h₁ j hj]

/-- Interval Fourier completion in the corrected variables of Wooley (2.6).
The phase of the shift is applied to x-v, rather than silently replacing it by x. -/
theorem corrected_window_completion (P v : ℕ) (hv : v ≤ P) (φ : ℤ → ℝ) :
    (∫ γ : ℝ in (0 : ℝ)..1,
      (∑ x ∈ Finset.Icc 1 (2*P), phase (φ ((x:ℤ)-v)+γ*(((x:ℤ)-v:ℤ):ℝ))) *
      (∑ z ∈ Finset.Icc 1 P, phase (-γ*(z:ℝ)))) =
      ∑ z ∈ Finset.Icc 1 P, phase (φ (z:ℤ)) := by
  have hterm (x z : ℕ) (γ : ℝ) :
      phase (φ ((x:ℤ)-v)+γ*(((x:ℤ)-v:ℤ):ℝ)) * phase (-γ*(z:ℝ)) =
      phase (φ ((x:ℤ)-v)) * phase ((((x:ℤ)-v-(z:ℤ):ℤ):ℝ)*γ) := by
    rw [← phase_add, ← phase_add]
    congr 1
    push_cast
    ring
  have hcont (x z : ℕ) :
      Continuous (fun γ : ℝ => phase (φ ((x:ℤ)-v)) * phase ((((x:ℤ)-v-(z:ℤ):ℤ):ℝ)*γ)) :=
    continuous_const.mul (phase_continuous.comp (continuous_const.mul continuous_id))
  simp_rw [Finset.sum_mul, Finset.mul_sum, hterm]
  rw [intervalIntegral.integral_finsetSum]
  · have hint (x : ℕ) :
        (∫ γ : ℝ in (0 : ℝ)..1, ∑ z ∈ Finset.Icc 1 P,
          phase (φ ((x:ℤ)-v)) * phase ((((x:ℤ)-v-(z:ℤ):ℤ):ℝ)*γ)) =
          ∑ z ∈ Finset.Icc 1 P, ∫ γ : ℝ in (0 : ℝ)..1,
          phase (φ ((x:ℤ)-v)) * phase ((((x:ℤ)-v-(z:ℤ):ℤ):ℝ)*γ) :=
        intervalIntegral.integral_finsetSum (fun z _ => (hcont x z).intervalIntegrable _ _)
    simp_rw [hint, intervalIntegral.integral_const_mul, phase_int_period]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z hz
    have hmem : z+v ∈ Finset.Icc 1 (2*P) := by
      have hz' := Finset.mem_Icc.mp hz
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hit (x : ℕ) : (x:ℤ)-v-z = 0 ↔ x=z+v := by omega
    simp_rw [hit, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [hmem, ite_true]
    congr 2
    push_cast
    ring
  · intro x _
    exact (continuous_finsetSum _ (fun z _ => hcont x z)).intervalIntegrable _ _

/-- Product-interval completion for any moment order, with one independent
integration variable per occurrence of the Weyl sum. -/
theorem corrected_window_product {s : ℕ} (P v : ℕ) (hv : v ≤ P)
    (φ : Fin s → ℤ → ℝ) :
    (∫ γ : Fin s → ℝ,
      (∏ i : Fin s,
        ((∑ x ∈ Finset.Icc 1 (2*P),
          phase (φ i ((x:ℤ)-v) + γ i * (((x:ℤ)-v:ℤ):ℝ))) *
         (∑ z ∈ Finset.Icc 1 P, phase (-(γ i)*(z:ℝ)))))
      ∂(MeasureTheory.Measure.pi (fun _ : Fin s =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioc (0:ℝ) 1)))) =
      ∏ i : Fin s, ∑ z ∈ Finset.Icc 1 P, phase (φ i (z:ℤ)) := by
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod
    (μ := fun _ : Fin s => (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioc (0:ℝ) 1))
    (fun (i : Fin s) (γ : ℝ) =>
      (∑ x ∈ Finset.Icc 1 (2*P), phase (φ i ((x:ℤ)-v) + γ * (((x:ℤ)-v:ℤ):ℝ))) *
      (∑ z ∈ Finset.Icc 1 P, phase (-γ*(z:ℝ))))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact corrected_window_completion P v hv (φ i)

theorem completion_kernel_L1_product {s : ℕ} (K : ℝ → ℂ) :
    (∫ γ : Fin s → ℝ, ‖∏ i : Fin s, K (γ i)‖
      ∂(MeasureTheory.Measure.pi (fun _ : Fin s =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioc (0:ℝ) 1)))) =
      (∫ t : ℝ in (0:ℝ)..1, ‖K t‖)^s := by
  simp_rw [norm_prod]
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod
    (μ := fun _ : Fin s => (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioc (0:ℝ) 1))
    (fun (_ : Fin s) (t : ℝ) => ‖K t‖)]
  simp [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

end
end DavenportFourierShift

