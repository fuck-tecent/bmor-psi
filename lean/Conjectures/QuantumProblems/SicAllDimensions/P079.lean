import Conjectures.QuantumProblems.SicAllDimensions.P028
import Conjectures.QuantumProblems.SicAllDimensions.P074
import Conjectures.QuantumProblems.SicAllDimensions.P078

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter Topology MeasureTheory
open scoped MatrixGroups
namespace SIC
def principalFiveTermBracket (d : ℕ) (p : ℤ) (y : ℝ) (m : ℤ) (z : ℂ) : ℂ :=
  (1 - Complex.exp (2 * Real.pi * I * (z / (principalRoot d : ℂ) ^ 3))) *
      (1 - Complex.exp (2 * Real.pi * I * (z + y + (m + p) * (principalRoot d : ℂ)))) /
    ((1 - Complex.exp (2 * Real.pi * I * (z + m * (principalRoot d : ℂ)))) *
      (1 - Complex.exp (2 * Real.pi * I * ((z + y) / (principalRoot d : ℂ) ^ 3))))
def principalFiveTermDifferenceKernel (d : ℕ) (ℓ p : ℤ) (w y : ℝ) (m : ℤ) (z : ℂ) : ℂ :=
  (1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ)))) *
    (principalFaddeev d (m + 1) 0 z / principalFaddeev d (m + p) 1 (z + y)) *
      Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m z)
def principalFiveTermResidueSum (d : ℕ) (ℓ p : ℤ) (w y : ℝ) (z : ℂ) : ℂ :=
  ∑ m : FiveTermIndex (principalA d),
    principalFiveTermResidueKernel d ℓ p w y ((m : ℕ) : ℤ)
      (z - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ))
def principalFiveTermDifferenceSum (d : ℕ) (ℓ p : ℤ) (w y : ℝ) (z : ℂ) : ℂ :=
  ∑ m : FiveTermIndex (principalA d),
    principalFiveTermDifferenceKernel d ℓ p w y ((m : ℕ) : ℤ)
      (z - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ))
set_option maxHeartbeats 600000 in
private lemma eventually_principalFiveTermBracket_den_ne
    (d : ℕ) (hd : 3 < d) (m : ℤ) (y : ℝ) (z : ℂ) :
    ∀ᶠ ζ in 𝓝[≠] z,
      (1 - Complex.exp (2 * Real.pi * I *
        (ζ + m * (principalRoot d : ℂ))) ≠ 0) ∧
      (1 - Complex.exp (2 * Real.pi * I *
        ((ζ + y) / (principalRoot d : ℂ) ^ 3)) ≠ 0) := by
  let ε : ℂ := (principalRoot d : ℂ) ^ 3
  have hε : ε ≠ 0 := pow_ne_zero 3 (ofReal_principalRoot_ne_zero d hd)
  have hB := eventually_exp_two_pi_I_affine_ne_one_nhdsNE 1
    (m * (principalRoot d : ℂ)) z one_ne_zero
  have hF := eventually_exp_two_pi_I_affine_ne_one_nhdsNE ((1 : ℂ) / ε)
    ((y : ℂ) / ε) z (div_ne_zero one_ne_zero hε)
  filter_upwards [hB, hF] with ζ hBζ hFζ
  constructor
  · exact sub_ne_zero.mpr (by simpa only [one_mul] using hBζ.symm)
  · apply sub_ne_zero.mpr
    convert hFζ.symm using 2; ring
set_option maxHeartbeats 600000 in
private lemma eventually_principalFiveTermPoleFactor_ne_zero
    (d : ℕ) (hd : 3 < d) (m : ℤ) (z : ℂ) :
    ∀ᶠ ζ in 𝓝[≠] z, principalFiveTermPoleFactor d m ζ ≠ 0 := by
  let ε : ℂ := (principalRoot d : ℂ) ^ 3
  have hε0 : ε ≠ 0 := pow_ne_zero 3 (ofReal_principalRoot_ne_zero d hd)
  have hε1 : ε ≠ 1 := by
    dsimp [ε]
    exact_mod_cast (ne_of_gt (one_lt_principalRoot_pow_three d hd))
  have hA : (1 : ℂ) / ε - 1 ≠ 0 := by
    intro h
    exact hε1 (((div_eq_one_iff_eq hε0).mp (sub_eq_zero.mp h)).symm)
  have h := eventually_exp_two_pi_I_affine_ne_one_nhdsNE ((1 : ℂ) / ε - 1)
    (-(m : ℂ) * (principalRoot d : ℂ)) z hA
  filter_upwards [h] with ζ hζ
  intro hz
  apply hζ
  have hexp : Complex.exp (2 * Real.pi * I *
      (((1 : ℂ) / ε - 1) * ζ + -(m : ℂ) * (principalRoot d : ℂ))) =
      Complex.exp (2 * Real.pi * I * (ζ / ε)) /
        Complex.exp (2 * Real.pi * I * (ζ + m * (principalRoot d : ℂ))) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  rw [hexp]
  have heq : Complex.exp (2 * Real.pi * I * (ζ / ε)) =
      Complex.exp (2 * Real.pi * I * (ζ + m * (principalRoot d : ℂ))) :=
    sub_eq_zero.mp hz
  rw [heq, div_self (Complex.exp_ne_zero _)]
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_exp_product_left (d : ℕ) (m p : ℤ) (y : ℝ) (z : ℂ) :
    Complex.exp (2 * Real.pi * I * (z + y + (m + p) * (principalRoot d : ℂ))) =
      Complex.exp (2 * Real.pi * I * (z + m * (principalRoot d : ℂ))) *
        Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ))) := by
  rw [← Complex.exp_add]
  congr 1
  ring
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_exp_product_right (d : ℕ) (p : ℤ) (y : ℝ) (z : ℂ)
    (hy : Complex.exp (2 * Real.pi * I * ((y : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ)))) :
    Complex.exp (2 * Real.pi * I * ((z + y) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * (z / (principalRoot d : ℂ) ^ 3)) *
        Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ))) := by
  rw [← hy, ← Complex.exp_add]
  congr 1
  ring
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_shift_matrix_data (d : ℕ) (hd : 3 < d) :
    let ρ : ℂ := principalRoot d
    let ε : ℂ := ρ ^ 3
    let a : ℂ := (principalA d) 0 0
    let b : ℂ := (principalA d) 0 1
    let c : ℂ := (principalA d) 1 0
    let e : ℂ := (principalA d) 1 1
    ε = c * ρ + e ∧ a * ρ + b = ρ * ε ∧ a * e - b * c = 1 := by
  dsimp
  constructor
  · exact_mod_cast (by simpa [coe_principalA] using (principalRoot_pow_three_eq d hd))
  constructor
  · exact_mod_cast principalA_numerator_principalRoot d hd
  · exact_mod_cast (by simpa only [Matrix.det_fin_two] using det_principalA d)
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_shift_inverse (d : ℕ) (hd : 3 < d) :
    ((principalA d) 0 0 : ℂ) -
        ((principalA d) 1 0 : ℂ) * (principalRoot d : ℂ) =
      1 / (principalRoot d : ℂ) ^ 3 := by
  let ρ : ℂ := principalRoot d
  let ε : ℂ := ρ ^ 3
  let a : ℂ := (principalA d) 0 0
  let b : ℂ := (principalA d) 0 1
  let c : ℂ := (principalA d) 1 0
  let e : ℂ := (principalA d) 1 1
  have hε0 : ε ≠ 0 := pow_ne_zero 3 (ofReal_principalRoot_ne_zero d hd)
  obtain ⟨hε, hfix, hdet⟩ := principalFiveTerm_shift_matrix_data d hd
  change ε = c * ρ + e at hε
  change a * ρ + b = ρ * ε at hfix
  change a * e - b * c = 1 at hdet
  have hunit : (a - c * ρ) * ε = 1 := by
    calc
      (a - c * ρ) * ε = a * ε - c * (ρ * ε) := by ring
      _ = a * (c * ρ + e) - c * (a * ρ + b) := by rw [← hfix, hε]
      _ = a * e - b * c := by ring
      _ = 1 := hdet
  exact (eq_div_iff hε0).2 hunit
set_option maxHeartbeats 600000 in
private lemma principalFiveTermProduct_add_shift_eventuallyEq
    (d : ℕ) (hd : 3 < d) (r M : ℤ) (z : ℂ) :
    (fun ζ => principalFaddeev d r 0
      (ζ + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
        ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3)) =ᶠ[𝓝[≠] z]
      (fun ζ => principalFaddeev d
        (r + (principalA d) 0 0 - M * (principalA d) 1 0) 1 ζ) := by
  obtain ⟨hε, -, -⟩ := principalFiveTerm_shift_matrix_data d hd
  have hidx : (0 : ℤ) + ((principalA d) 0 0 - M * (principalA d) 1 0) *
      (1 - (d : ℤ)) - (d : ℤ) * ((d : ℤ) - 2) *
        ((principalA d) 0 1 + M * ((d : ℤ) - 1)) = 1 := by
    simp [coe_principalA]
    ring
  have h := principalFaddeev_add_lattice_eventuallyEq d hd r 0
    ((principalA d) 0 0 - M * (principalA d) 1 0)
    ((principalA d) 0 1 + M * ((d : ℤ) - 1)) z
  filter_upwards [h] with ζ hζ
  have hshift :
      ζ + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
        ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3 =
      ζ + ((((principalA d) 0 0 - M * (principalA d) 1 0 : ℤ) : ℂ) *
        (principalRoot d : ℂ) +
        (((principalA d) 0 1 + M * ((d : ℤ) - 1) : ℤ) : ℂ)) := by
    push_cast
    have he : ((principalA d) 1 1 : ℂ) = 1 - (d : ℂ) := by simp [coe_principalA]
    rw [hε, he]
    ring
  rw [hshift, hζ, hidx]
  congr 1
  ring
set_option maxHeartbeats 600000 in
private lemma principalFiveTermShift_div_argument (d : ℕ) (hd : 3 < d) (M : ℤ) (z : ℂ) :
    (z + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
        ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3) /
      (principalRoot d : ℂ) ^ 3 -
      (z / (principalRoot d : ℂ) ^ 3 + (principalRoot d : ℂ)) = -(M : ℂ) := by
  obtain ⟨-, hfix, -⟩ := principalFiveTerm_shift_matrix_data d hd
  have hS : (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
      ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3 =
      ((principalRoot d : ℂ) - M) * (principalRoot d : ℂ) ^ 3 := by
    rw [hfix]
    ring
  rw [show z + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
    ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3 =
      z + ((((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
        ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3) by ring, hS]
  field_simp [ofReal_principalRoot_ne_zero d hd]
  ring
set_option maxHeartbeats 600000 in
private lemma principalFiveTermShift_add_argument (d : ℕ) (hd : 3 < d) (m m' M : ℤ)
    (hm : m + (principalA d) 0 0 - M * (principalA d) 1 0 = m' + 1) (z : ℂ) :
    (z + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
      ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3 +
        m * (principalRoot d : ℂ)) -
      (z + (m' + 1) * (principalRoot d : ℂ)) =
        (((principalA d) 0 1 + M * ((d : ℤ) - 1) : ℤ) : ℂ) := by
  obtain ⟨hε, -, -⟩ := principalFiveTerm_shift_matrix_data d hd
  have hε' : (principalRoot d : ℂ) ^ 3 =
      ((principalA d) 1 0 : ℂ) * (principalRoot d : ℂ) + 1 - (d : ℂ) := by
    simpa [coe_principalA, sub_eq_add_neg, add_assoc] using hε
  have hmC : (m : ℂ) + ((principalA d) 0 0 : ℂ) -
      M * ((principalA d) 1 0 : ℂ) = (m' : ℂ) + 1 := by exact_mod_cast hm
  push_cast
  linear_combination (principalRoot d : ℂ) * hmC - (M : ℂ) * hε'
set_option maxHeartbeats 600000 in
private lemma principalFiveTermShift_phase_coefficient (d : ℕ) (hd : 3 < d) (m m' M : ℤ)
    (hm : m + (principalA d) 0 0 - M * (principalA d) 1 0 = m' + 1) :
    ((principalA d) 1 0 : ℂ) *
      ((((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
        ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3) /
      (principalRoot d : ℂ) ^ 3 + (m : ℂ) - m' =
      1 - 1 / (principalRoot d : ℂ) ^ 3 := by
  let ρ : ℂ := principalRoot d
  let ε : ℂ := ρ ^ 3
  let a : ℂ := (principalA d) 0 0
  let b : ℂ := (principalA d) 0 1
  let c : ℂ := (principalA d) 1 0
  let S : ℂ := a * ρ + b - M * ε
  have hε0 : ε ≠ 0 := pow_ne_zero 3 (ofReal_principalRoot_ne_zero d hd)
  obtain ⟨-, hfix, -⟩ := principalFiveTerm_shift_matrix_data d hd
  change a * ρ + b = ρ * ε at hfix
  have hac : a - c * ρ = 1 / ε := principalFiveTerm_shift_inverse d hd
  have hS : S = (ρ - M) * ε := by dsimp [S]; rw [hfix]; ring
  have hmC : (m : ℂ) + a - M * c = (m' : ℂ) + 1 := by
    dsimp [a, c]
    exact_mod_cast hm
  change c * S / ε + (m : ℂ) - m' = 1 - 1 / ε
  calc
    c * S / ε + (m : ℂ) - m' = c * (ρ - M) + (m : ℂ) - m' := by
      rw [hS, show c * ((ρ - M) * ε) = (c * (ρ - M)) * ε by ring,
        mul_div_cancel_right₀ _ hε0]
    _ = 1 - (a - c * ρ) := by linear_combination hmC
    _ = 1 - 1 / ε := by rw [hac]
set_option maxHeartbeats 600000 in
private lemma principalFiveTermShift_phase_sum (d : ℕ) (hd : 3 < d) (m m' M : ℤ)
    (hm : m + (principalA d) 0 0 - M * (principalA d) 1 0 = m' + 1) :
    ((((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
      ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3) +
        ((m : ℂ) - m') * (principalRoot d : ℂ) =
      (principalRoot d : ℂ) +
        (((principalA d) 0 1 + M * ((d : ℤ) - 1) : ℤ) : ℂ) := by
  have h := principalFiveTermShift_add_argument d hd m m' M hm 0
  linear_combination h
set_option maxHeartbeats 600000 in
private lemma principalFiveTermPhase_shift_linear (d : ℕ) (hd : 3 < d)
    (ℓ m m' : ℤ) (w : ℝ) (S z : ℂ) :
    principalFiveTermPhase d ℓ w m (z + S) -
      principalFiveTermPhase d ℓ w m' z =
      (((principalA d) 1 0 : ℂ) * S / (principalRoot d : ℂ) ^ 3 +
        ((m : ℂ) - m')) * w +
        ℓ * (S + ((m : ℂ) - m') * (principalRoot d : ℂ)) := by
  have hε0 : (principalRoot d : ℂ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (ofReal_principalRoot_ne_zero d hd)
  have hc : ((principalA d) 1 0 : ℂ) =
      (d : ℂ) * ((d : ℂ) - 2) := by simp [coe_principalA]
  rw [hc]
  simp only [principalFiveTermPhase]
  field_simp [hε0, ofReal_principalRoot_ne_zero d hd]
  ring
set_option maxHeartbeats 600000 in
private lemma principalFiveTermPhase_add_shift_argument (d : ℕ) (hd : 3 < d)
    (ℓ m m' M : ℤ) (w : ℝ)
    (hm : m + (principalA d) 0 0 - M * (principalA d) 1 0 = m' + 1)
    (z : ℂ) :
    principalFiveTermPhase d ℓ w m
      (z + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
        ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3) -
        principalFiveTermPhase d ℓ w m' z =
      (w : ℂ) - (w : ℂ) / (principalRoot d : ℂ) ^ 3 +
        ℓ * ((principalRoot d : ℂ) +
          (((principalA d) 0 1 + M * ((d : ℤ) - 1) : ℤ) : ℂ)) := by
  let ρ : ℂ := principalRoot d
  let ε : ℂ := ρ ^ 3
  let c : ℂ := (principalA d) 1 0
  let S : ℂ := ((principalA d) 0 0 : ℂ) * ρ +
    ((principalA d) 0 1 : ℂ) - M * ε
  have hcoeff : c * S / ε + ((m : ℂ) - m') = 1 - 1 / ε := by
    simpa only [← add_sub_assoc] using
      (principalFiveTermShift_phase_coefficient d hd m m' M hm)
  have hsum : S + ((m : ℂ) - m') * ρ =
      ρ + ((principalA d) 0 1 : ℂ) + M * ((d : ℂ) - 1) := by
    convert principalFiveTermShift_phase_sum d hd m m' M hm using 1
    push_cast
    ring
  have hphase := principalFiveTermPhase_shift_linear d hd ℓ m m' w S z
  rw [show z + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
      ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3 = z + S by
    dsimp [S, ρ, ε]; ring]
  rw [hphase, hcoeff, hsum]
  push_cast
  ring
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_phase_exp_base (ρ ε : ℂ) (w : ℝ) (ℓ : ℤ)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / ε)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * ρ))) :
    Complex.exp (2 * Real.pi * I * ((w : ℂ) - (w : ℂ) / ε + ℓ * ρ)) =
      Complex.exp (2 * Real.pi * I * ρ) := by
  have h₁ : Complex.exp (2 * Real.pi * I *
      ((w : ℂ) - (w : ℂ) / ε + ℓ * ρ)) *
        Complex.exp (2 * Real.pi * I * ((w : ℂ) / ε)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + ℓ * ρ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h₂ : Complex.exp (2 * Real.pi * I * ρ) *
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * ρ)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + ℓ * ρ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hw] at h₁
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h₁.trans h₂.symm)
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_phase_exp_integer (ρ ε : ℂ) (w : ℝ) (ℓ k : ℤ)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / ε)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * ρ))) :
    Complex.exp (2 * Real.pi * I * ((w : ℂ) - (w : ℂ) / ε + ℓ * (ρ + k))) =
      Complex.exp (2 * Real.pi * I * ρ) := by
  have h := exp_two_pi_I_eq_of_sub_intCast
    ((w : ℂ) - (w : ℂ) / ε + ℓ * (ρ + k))
    ((w : ℂ) - (w : ℂ) / ε + ℓ * ρ) (ℓ * k) (by push_cast; ring)
  exact h.trans (principalFiveTerm_phase_exp_base ρ ε w ℓ hw)
set_option maxHeartbeats 600000 in
private lemma principalFiveTermPhase_exp_add_shift (d : ℕ) (hd : 3 < d)
    (ℓ m m' M : ℤ) (w : ℝ)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (principalRoot d : ℂ))))
    (hm : m + (principalA d) 0 0 - M * (principalA d) 1 0 = m' + 1)
    (z : ℂ) :
    Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m
      (z + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
        ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * (principalRoot d : ℂ)) *
        Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m' z) := by
  let ρ : ℂ := principalRoot d
  let ε : ℂ := ρ ^ 3
  let k : ℤ := (principalA d) 0 1 + M * ((d : ℤ) - 1)
  let T : ℂ := z + (((principalA d) 0 0 : ℂ) * ρ +
    ((principalA d) 0 1 : ℂ)) - M * ε
  have harg := principalFiveTermPhase_add_shift_argument d hd ℓ m m' M w hm z
  have hphase : principalFiveTermPhase d ℓ w m T =
      principalFiveTermPhase d ℓ w m' z +
        ((w : ℂ) - (w : ℂ) / ε + ℓ * (ρ + k)) := by
    linear_combination harg
  have hexp := principalFiveTerm_phase_exp_integer ρ ε w ℓ k hw
  change Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m T) =
    Complex.exp (2 * Real.pi * I * ρ) *
      Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m' z)
  rw [hphase, show 2 * Real.pi * I *
      (principalFiveTermPhase d ℓ w m' z +
        ((w : ℂ) - (w : ℂ) / ε + ℓ * (ρ + k))) =
      2 * Real.pi * I * principalFiveTermPhase d ℓ w m' z +
        2 * Real.pi * I * ((w : ℂ) - (w : ℂ) / ε + ℓ * (ρ + k)) by ring,
    Complex.exp_add, hexp]
  ring
set_option maxHeartbeats 600000 in
private lemma principalFiveTermPoleFactor_add_shift (d : ℕ) (hd : 3 < d)
    (m m' M : ℤ)
    (hm : m + (principalA d) 0 0 - M * (principalA d) 1 0 = m' + 1) (z : ℂ) :
    principalFiveTermPoleFactor d m
      (z + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
        ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3) =
      Complex.exp (2 * Real.pi * I * (principalRoot d : ℂ)) *
        principalFiveTermPoleFactor d m' z := by
  let ρ : ℂ := principalRoot d
  let ε : ℂ := ρ ^ 3
  let T : ℂ := z + (((principalA d) 0 0 : ℂ) * ρ + ((principalA d) 0 1 : ℂ)) - M * ε
  have he1 : Complex.exp (2 * Real.pi * I * (T / ε)) =
      Complex.exp (2 * Real.pi * I * (z / ε + ρ)) :=
    exp_two_pi_I_eq_of_sub_intCast _ _ (-M)
      (by simpa [T, ε, ρ] using principalFiveTermShift_div_argument d hd M z)
  have he2 : Complex.exp (2 * Real.pi * I * (T + m * ρ)) =
      Complex.exp (2 * Real.pi * I * (z + (m' + 1) * ρ)) :=
    exp_two_pi_I_eq_of_sub_intCast _ _
      ((principalA d) 0 1 + M * ((d : ℤ) - 1))
      (by simpa [T, ε, ρ] using principalFiveTermShift_add_argument d hd m m' M hm z)
  have hmul1 : Complex.exp (2 * Real.pi * I * (z / ε + ρ)) =
      Complex.exp (2 * Real.pi * I * ρ) *
        Complex.exp (2 * Real.pi * I * (z / ε)) := by
    rw [show 2 * Real.pi * I * (z / ε + ρ) =
      2 * Real.pi * I * ρ + 2 * Real.pi * I * (z / ε) by ring, Complex.exp_add]
  have hmul2 : Complex.exp (2 * Real.pi * I * (z + (m' + 1) * ρ)) =
      Complex.exp (2 * Real.pi * I * ρ) *
        Complex.exp (2 * Real.pi * I * (z + m' * ρ)) := by
    rw [show 2 * Real.pi * I * (z + (m' + 1) * ρ) =
      2 * Real.pi * I * ρ + 2 * Real.pi * I * (z + m' * ρ) by ring,
      Complex.exp_add]
  change principalFiveTermPoleFactor d m T =
    Complex.exp (2 * Real.pi * I * ρ) * principalFiveTermPoleFactor d m' z
  simp only [principalFiveTermPoleFactor]
  rw [he1, he2, hmul1, hmul2]
  ring
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_shifted_arguments (d : ℕ) (M : ℤ) (ζ y : ℂ) :
    let S : ℂ := (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
      ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3
    (ζ + S = ζ + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
      ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3) ∧
    ((ζ + y) + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
      ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3 = (ζ + S) + y) := by
  dsimp
  constructor <;> ring
set_option maxHeartbeats 600000 in
private lemma residueKernel_shift_eventuallyEq_factor
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (principalRoot d : ℂ))))
    (m m' M : ℤ) (hm : m + (principalA d) 0 0 - M * (principalA d) 1 0 = m' + 1)
    (z : ℂ) :
    (fun ζ => principalFiveTermResidueKernel d ℓ p w y m
      (ζ + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
        ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3)) =ᶠ[𝓝[≠] z]
      (fun ζ => principalFaddeev d (m' + 1) 1 ζ /
        principalFaddeev d (m' + p + 1) 1 (ζ + y) *
          (Complex.exp (2 * Real.pi * I * (principalRoot d : ℂ)) *
            Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m' ζ)) /
            (Complex.exp (2 * Real.pi * I * (principalRoot d : ℂ)) *
              principalFiveTermPoleFactor d m' ζ)) := by
  let S : ℂ := (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
    ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3
  have htS := tendsto_add_const_nhdsNE S z
  have htY := tendsto_add_const_nhdsNE (y : ℂ) z
  have hK := (principalFiveTermResidueKernel_eventuallyEq d hd ℓ p w y m (z + S))
    |>.comp_tendsto htS
  have hN := principalFiveTermProduct_add_shift_eventuallyEq d hd m M z
  have hD := (principalFiveTermProduct_add_shift_eventuallyEq d hd (m + p) M (z + y))
    |>.comp_tendsto htY
  filter_upwards [hK, hN, hD] with ζ hKζ hNζ hDζ
  obtain ⟨harg, hargY⟩ := principalFiveTerm_shifted_arguments d M ζ (y : ℂ)
  change ζ + S = _ at harg
  simp only [Function.comp_def] at hKζ hDζ
  rw [← harg, hm] at hNζ
  rw [hargY, show m + p + (principalA d) 0 0 - M * (principalA d) 1 0 =
    m' + p + 1 by omega] at hDζ
  have hpole : principalFiveTermPoleFactor d m (ζ + S) =
      Complex.exp (2 * Real.pi * I * (principalRoot d : ℂ)) *
        principalFiveTermPoleFactor d m' ζ := by
    simpa only [harg] using principalFiveTermPoleFactor_add_shift d hd m m' M hm ζ
  have hphase : Complex.exp (2 * Real.pi * I *
      principalFiveTermPhase d ℓ w m (ζ + S)) =
      Complex.exp (2 * Real.pi * I * (principalRoot d : ℂ)) *
        Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m' ζ) := by
    simpa only [harg] using principalFiveTermPhase_exp_add_shift d hd ℓ m m' M w hw hm ζ
  rw [← harg]
  change principalFiveTermResidueKernel d ℓ p w y m (ζ + S) = _
  rw [hKζ, hNζ, hDζ, hpole, hphase]
set_option maxHeartbeats 600000 in
private lemma principalFiveTerm_shifted_factor_pointwise
    (d : ℕ) (ℓ p : ℤ) (w y : ℝ) (m : ℤ) (ζ : ℂ)
    (hK : principalFiveTermResidueKernel d ℓ p w y m ζ =
      principalFaddeev d m 0 ζ /
        principalFaddeev d (m + p) 0 (ζ + y) *
          Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m ζ) /
            principalFiveTermPoleFactor d m ζ)
    (hU : principalFaddeev d m 0 ζ =
      principalFaddeev d (m + 1) 0 ζ *
        (1 - Complex.exp (2 * Real.pi * I * (ζ + m * (principalRoot d : ℂ)))))
    (hV : principalFaddeev d (m + p) 0 (ζ + y) =
      principalFaddeev d (m + p + 1) 0 (ζ + y) *
        (1 - Complex.exp (2 * Real.pi * I *
          (ζ + y + (m + p) * (principalRoot d : ℂ)))))
    (hU11 : principalFaddeev d (m + 1) 1 ζ =
      (1 - Complex.exp (2 * Real.pi * I *
        (ζ / (principalRoot d : ℂ) ^ 3))) * principalFaddeev d (m + 1) 0 ζ)
    (hV11 : principalFaddeev d (m + p + 1) 1 (ζ + y) =
      (1 - Complex.exp (2 * Real.pi * I *
        ((ζ + y) / (principalRoot d : ℂ) ^ 3))) *
          principalFaddeev d (m + p + 1) 0 (ζ + y))
    (hVne : principalFaddeev d (m + p) 0 (ζ + y) ≠ 0)
    (hAB : principalFiveTermPoleFactor d m ζ ≠ 0)
    (hden : (1 - Complex.exp (2 * Real.pi * I *
        (ζ + m * (principalRoot d : ℂ))) ≠ 0) ∧
      (1 - Complex.exp (2 * Real.pi * I *
        ((ζ + y) / (principalRoot d : ℂ) ^ 3)) ≠ 0)) :
    principalFaddeev d (m + 1) 1 ζ /
      principalFaddeev d (m + p + 1) 1 (ζ + y) *
        (Complex.exp (2 * Real.pi * I * (principalRoot d : ℂ)) *
          Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m ζ)) /
          (Complex.exp (2 * Real.pi * I * (principalRoot d : ℂ)) *
            principalFiveTermPoleFactor d m ζ) =
      principalFiveTermResidueKernel d ℓ p w y m ζ *
        principalFiveTermBracket d p y m ζ := by
  let ε : ℂ := (principalRoot d : ℂ) ^ 3
  let A := Complex.exp (2 * Real.pi * I * (ζ / ε))
  let B := Complex.exp (2 * Real.pi * I * (ζ + m * (principalRoot d : ℂ)))
  let D := Complex.exp (2 * Real.pi * I * (ζ + y + (m + p) * (principalRoot d : ℂ)))
  let F := Complex.exp (2 * Real.pi * I * ((ζ + y) / ε))
  let Q := Complex.exp (2 * Real.pi * I * (principalRoot d : ℂ))
  let U := principalFaddeev d m 0 ζ
  let V := principalFaddeev d (m + p) 0 (ζ + y)
  let U1 := principalFaddeev d (m + 1) 0 ζ
  let V1 := principalFaddeev d (m + p + 1) 0 (ζ + y)
  let U11 := principalFaddeev d (m + 1) 1 ζ
  let V11 := principalFaddeev d (m + p + 1) 1 (ζ + y)
  let E := Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m ζ)
  have halg := FiniteFiveTerm.shift_algebra A B D F Q U V U1 V1 U11 V11 E
    (Complex.exp_ne_zero _) hAB hden.1 hden.2 hVne hU hV hU11 hV11
  change U11 / V11 * (Q * E) / (Q * (A - B)) =
    principalFiveTermResidueKernel d ℓ p w y m ζ *
      principalFiveTermBracket d p y m ζ
  rw [hK]
  exact halg
set_option maxHeartbeats 600000 in
private lemma shiftedFactor_eventuallyEq_mul_bracket
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ) (m : ℤ) (z : ℂ) :
    (fun ζ => principalFaddeev d (m + 1) 1 ζ /
      principalFaddeev d (m + p + 1) 1 (ζ + y) *
        (Complex.exp (2 * Real.pi * I * (principalRoot d : ℂ)) *
          Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m ζ)) /
          (Complex.exp (2 * Real.pi * I * (principalRoot d : ℂ)) *
            principalFiveTermPoleFactor d m ζ)) =ᶠ[𝓝[≠] z]
      (fun ζ => principalFiveTermResidueKernel d ℓ p w y m ζ *
        principalFiveTermBracket d p y m ζ) := by
  have ht := tendsto_add_const_nhdsNE (y : ℂ) z
  have hK := principalFiveTermResidueKernel_eventuallyEq d hd ℓ p w y m z
  have hU := principalFaddeev_index_add_one_left_eventuallyEq d hd m 0 z
  have hV := (principalFaddeev_index_add_one_left_eventuallyEq
    d hd (m + p) 0 (z + y)).comp_tendsto ht
  have hU1 := principalFaddeev_index_add_one_right_eventuallyEq d hd (m + 1) 0 z
  have hV1 := (principalFaddeev_index_add_one_right_eventuallyEq
    d hd (m + p + 1) 0 (z + y)).comp_tendsto ht
  have hVne := ht.eventually
    (eventually_principalFaddeev_ne_zero d hd (m + p) 0 (z + y))
  have hAB := eventually_principalFiveTermPoleFactor_ne_zero d hd m z
  have hden := eventually_principalFiveTermBracket_den_ne d hd m y z
  filter_upwards [hK, hU, hV, hU1, hV1, hVne, hAB, hden]
    with ζ hKζ hUζ hVζ hU1ζ hV1ζ hVneζ hABζ hdenζ
  exact principalFiveTerm_shifted_factor_pointwise d ℓ p w y m ζ
    hKζ hUζ.symm
    (by simpa only [Function.comp_def, Int.cast_add] using hVζ.symm)
    (by simpa only [principalJacobiFactor_eq_principalRoot_pow_three d hd,
      Complex.ofReal_pow, Int.cast_zero, zero_mul, add_zero, zero_add] using hU1ζ)
    (by simpa only [Function.comp_def, principalJacobiFactor_eq_principalRoot_pow_three d hd,
      Complex.ofReal_pow, Int.cast_zero, zero_mul, add_zero, zero_add] using hV1ζ)
    hVneζ hABζ hdenζ
set_option maxHeartbeats 600000 in
theorem principalFiveTermResidueKernel_mul_one_sub_bracket
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ)
    (hy : Complex.exp (2 * Real.pi * I * ((y : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ))))
    (m : ℤ) (z : ℂ) :
    (fun ζ => principalFiveTermResidueKernel d ℓ p w y m ζ *
        (1 - principalFiveTermBracket d p y m ζ)) =ᶠ[𝓝[≠] z]
      principalFiveTermDifferenceKernel d ℓ p w y m := by
  let ε : ℂ := (principalRoot d : ℂ) ^ 3
  have ht := tendsto_add_const_nhdsNE (y : ℂ) z
  have hV := ht.eventually
    (eventually_principalFaddeev_ne_zero d hd (m + p) 0 (z + y))
  have hW := (principalFaddeev_index_add_one_right_eventuallyEq
    d hd (m + p) 0 (z + y)).comp_tendsto ht
  have hAB := eventually_principalFiveTermPoleFactor_ne_zero d hd m z
  have hden := eventually_principalFiveTermBracket_den_ne d hd m y z
  filter_upwards [hV, hW, hAB, hden] with ζ hVζ hWζ hABζ hdenζ
  let A := Complex.exp (2 * Real.pi * I * (ζ / ε))
  let B := Complex.exp (2 * Real.pi * I * (ζ + m * (principalRoot d : ℂ)))
  let C := Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ)))
  let D := Complex.exp (2 * Real.pi * I * (ζ + y + (m + p) * (principalRoot d : ℂ)))
  let F := Complex.exp (2 * Real.pi * I * ((ζ + y) / ε))
  let U := principalFaddeev d (m + 1) 0 ζ
  let V := principalFaddeev d (m + p) 0 (ζ + y)
  let W := principalFaddeev d (m + p) 1 (ζ + y)
  let E := Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m ζ)
  change ((U / V * E) * (1 - B) / (A - B)) *
    (1 - ((1 - A) * (1 - D) / ((1 - B) * (1 - F)))) = (1 - C) * (U / W) * E
  exact FiniteFiveTerm.bracket_algebra A B C D F U V W E hABζ hdenζ.1 hdenζ.2
    hVζ (by simpa only [principalJacobiFactor_eq_principalRoot_pow_three d hd,
      Complex.ofReal_pow, Int.cast_zero, zero_mul, add_zero, zero_add,
      Function.comp_def] using hWζ)
    (principalFiveTerm_exp_product_left d m p y ζ)
    (principalFiveTerm_exp_product_right d p y ζ hy)
set_option maxHeartbeats 600000 in
theorem principalFiveTermResidueKernel_shift_eventuallyEq
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (principalRoot d : ℂ))))
    (m m' M : ℤ) (hm : m + (principalA d) 0 0 - M * (principalA d) 1 0 = m' + 1) (z : ℂ) :
    (fun ζ => principalFiveTermResidueKernel d ℓ p w y m
        (ζ + (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) + ((principalA d) 0 1 : ℂ)) -
          M * (principalRoot d : ℂ) ^ 3)) =ᶠ[𝓝[≠] z]
      (fun ζ => principalFiveTermResidueKernel d ℓ p w y m' ζ *
        principalFiveTermBracket d p y m' ζ) := by
  exact (residueKernel_shift_eventuallyEq_factor
    d hd ℓ p w y hw m m' M hm z).trans
      (shiftedFactor_eventuallyEq_mul_bracket d hd ℓ p w y m' z)
def principalFiveTermReindex (d : ℕ) (hd : 3 < d) :
    FiveTermIndex (principalA d) ≃ FiveTermIndex (principalA d) :=
  letI : NeZero ((principalA d) 1 0).toNat :=
    ⟨by have := principalA_lowerLeft_pos d hd; omega⟩
  Equiv.addRight ⟨((principalA d) 0 0 - 1).toNat % ((principalA d) 1 0).toNat,
    Nat.mod_lt _ (by have := principalA_lowerLeft_pos d hd; omega)⟩
set_option maxHeartbeats 600000 in
private lemma principalA_upperLeft_ge_one (d : ℕ) (hd : 3 < d) :
    1 ≤ (principalA d) 0 0 := by
  have hd4 : (4 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  simp [coe_principalA]
  nlinarith [sq_nonneg ((d : ℤ) - 3)]
set_option maxHeartbeats 600000 in
lemma principalFiveTermReindex_exists_quotient (d : ℕ) (hd : 3 < d)
    (m : FiveTermIndex (principalA d)) :
    ∃ M : ℤ, ((m : ℕ) : ℤ) + (principalA d) 0 0 -
        M * (principalA d) 1 0 =
      (((principalFiveTermReindex d hd m :
        FiveTermIndex (principalA d)) : ℕ) : ℤ) + 1 := by
  let c : ℕ := ((principalA d) 1 0).toNat
  let a : ℕ := ((principalA d) 0 0 - 1).toNat
  have hcpos : 0 < (principalA d) 1 0 := principalA_lowerLeft_pos d hd
  have hapos : 0 ≤ (principalA d) 0 0 - 1 := by
    have h := principalA_upperLeft_ge_one d hd
    omega
  have hc : (c : ℤ) = (principalA d) 1 0 := by exact Int.toNat_of_nonneg hcpos.le
  have ha : (a : ℤ) = (principalA d) 0 0 - 1 := by
    exact Int.toNat_of_nonneg hapos
  have hval : (principalFiveTermReindex d hd m).val = (m.val + a % c) % c := rfl
  have hmod : (principalFiveTermReindex d hd m).val = (m.val + a) % c := by
    rw [hval, Nat.add_mod]
    simp
  refine ⟨((m.val + a) / c : ℕ), ?_⟩
  have hdiv := Nat.mod_add_div (m.val + a) c
  have hdivZ : (((m.val + a) % c : ℕ) : ℤ) +
      (c : ℤ) * (((m.val + a) / c : ℕ) : ℤ) = ((m.val + a : ℕ) : ℤ) := by
    exact_mod_cast hdiv
  have hA : (principalA d) 0 0 = (a : ℤ) + 1 := by omega
  have hmodZ : (((principalFiveTermReindex d hd m).val : ℕ) : ℤ) =
      (((m.val + a) % c : ℕ) : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) hmod
  simp only [Nat.cast_add] at hdivZ
  linear_combination hA + (((m.val + a) / c : ℕ) : ℤ) * hc - hdivZ - hmodZ
set_option maxHeartbeats 600000 in
lemma principalFiveTermShift_coordinate (d : ℕ) (hd : 3 < d) (m m' M : ℤ)
    (hm : m + (principalA d) 0 0 - M * (principalA d) 1 0 = m' + 1)
    (z : ℂ) :
    z + ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ) -
        (m : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ) =
      (z - (m' : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ)) +
        (((principalA d) 0 0 : ℂ) * (principalRoot d : ℂ) +
          ((principalA d) 0 1 : ℂ)) - M * (principalRoot d : ℂ) ^ 3 := by
  let ρ : ℂ := principalRoot d
  let ε : ℂ := ρ ^ 3
  let a : ℂ := (principalA d) 0 0
  let b : ℂ := (principalA d) 0 1
  let c : ℂ := (principalA d) 1 0
  let e : ℂ := (principalA d) 1 1
  have hc0 : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (ne_of_gt (principalA_lowerLeft_pos d hd))
  obtain ⟨hε, -, hdet⟩ := principalFiveTerm_shift_matrix_data d hd
  change ε = c * ρ + e at hε
  change a * e - b * c = 1 at hdet
  have hroot : c * (a * ρ + b) = a * ε - 1 := by
    calc
      c * (a * ρ + b) = a * (c * ρ + e) - (a * e - b * c) := by ring
      _ = a * ε - 1 := by rw [← hε, hdet]
  have hmC : (m : ℂ) + a - M * c = (m' : ℂ) + 1 := by
    dsimp [a, c]
    exact_mod_cast hm
  change z + (ε - 1) / c - m * ε / c =
    (z - m' * ε / c) + (a * ρ + b) - M * ε
  field_simp [hc0]
  linear_combination -hroot - ε * hmC
set_option maxHeartbeats 600000 in
private lemma residueSum_shift_summand_eventuallyEq
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (principalRoot d : ℂ))))
    (m : FiveTermIndex (principalA d)) (z : ℂ) :
    (fun ζ => principalFiveTermResidueKernel d ℓ p w y ((m : ℕ) : ℤ)
      (ζ + ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ) -
        ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ)))
      =ᶠ[𝓝[≠] z]
    (fun ζ => principalFiveTermResidueKernel d ℓ p w y
      (((principalFiveTermReindex d hd m : FiveTermIndex (principalA d)) : ℕ) : ℤ)
      (ζ - (((principalFiveTermReindex d hd m :
        FiveTermIndex (principalA d)) : ℕ) : ℂ) *
          (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ)) *
      principalFiveTermBracket d p y
        (((principalFiveTermReindex d hd m : FiveTermIndex (principalA d)) : ℕ) : ℤ)
        (ζ - (((principalFiveTermReindex d hd m :
          FiveTermIndex (principalA d)) : ℕ) : ℂ) *
            (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ))) := by
  obtain ⟨M, hm⟩ := principalFiveTermReindex_exists_quotient d hd m
  let m' := principalFiveTermReindex d hd m
  let v : ℂ := ((m' : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
    ((principalA d) 1 0 : ℂ)
  have ht : Tendsto (fun ζ : ℂ => ζ - v) (𝓝[≠] z) (𝓝[≠] (z - v)) := by
    simpa only [sub_eq_add_neg] using tendsto_add_const_nhdsNE (-v) z
  have h := (principalFiveTermResidueKernel_shift_eventuallyEq
    d hd ℓ p w y hw ((m : ℕ) : ℤ) ((m' : ℕ) : ℤ) M hm (z - v)).comp_tendsto ht
  filter_upwards [h] with ζ hζ
  have hcoord := principalFiveTermShift_coordinate d hd
    ((m : ℕ) : ℤ) ((m' : ℕ) : ℤ) M hm ζ
  simp only [Int.cast_natCast] at hcoord
  simp only [Function.comp_def] at hζ
  change _ = principalFiveTermResidueKernel d ℓ p w y ((m' : ℕ) : ℤ) (ζ - v) *
    principalFiveTermBracket d p y ((m' : ℕ) : ℤ) (ζ - v)
  rw [hcoord]
  exact hζ
set_option maxHeartbeats 600000 in
private lemma residueSum_bracket_summand_eventuallyEq
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ)
    (hy : Complex.exp (2 * Real.pi * I * ((y : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ))))
    (m : FiveTermIndex (principalA d)) (z : ℂ) :
    (fun ζ => principalFiveTermResidueKernel d ℓ p w y ((m : ℕ) : ℤ)
      (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ)) *
        (1 - principalFiveTermBracket d p y ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ)))) =ᶠ[𝓝[≠] z]
      (fun ζ => principalFiveTermDifferenceKernel d ℓ p w y ((m : ℕ) : ℤ)
        (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ))) := by
  let v : ℂ := ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
    ((principalA d) 1 0 : ℂ)
  have ht : Tendsto (fun ζ : ℂ => ζ - v) (𝓝[≠] z) (𝓝[≠] (z - v)) := by
    simpa only [sub_eq_add_neg] using tendsto_add_const_nhdsNE (-v) z
  simpa only [Function.comp_def] using
    (principalFiveTermResidueKernel_mul_one_sub_bracket
      d hd ℓ p w y hy ((m : ℕ) : ℤ) (z - v)).comp_tendsto ht
set_option maxHeartbeats 600000 in
theorem principalFiveTermResidueSum_sub_shift_eventuallyEq
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (principalRoot d : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I * ((y : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ))))
    (z : ℂ) :
    (fun ζ => principalFiveTermResidueSum d ℓ p w y ζ -
        principalFiveTermResidueSum d ℓ p w y
          (ζ + ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ))) =ᶠ[𝓝[≠] z]
      principalFiveTermDifferenceSum d ℓ p w y := by
  let e := principalFiveTermReindex d hd
  have hs := Filter.eventually_all.mpr (fun m : FiveTermIndex (principalA d) =>
    residueSum_shift_summand_eventuallyEq d hd ℓ p w y hw m z)
  have hb := Filter.eventually_all.mpr (fun m : FiveTermIndex (principalA d) =>
    residueSum_bracket_summand_eventuallyEq d hd ℓ p w y hy m z)
  filter_upwards [hs, hb] with ζ hsζ hbζ
  let f : FiveTermIndex (principalA d) → ℂ := fun m =>
    principalFiveTermResidueKernel d ℓ p w y ((m : ℕ) : ℤ)
      (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ))
  let b : FiveTermIndex (principalA d) → ℂ := fun m =>
    principalFiveTermBracket d p y ((m : ℕ) : ℤ)
      (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ))
  let g : FiveTermIndex (principalA d) → ℂ := fun m =>
    principalFiveTermDifferenceKernel d ℓ p w y ((m : ℕ) : ℤ)
      (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ))
  have hsum : (∑ m : FiveTermIndex (principalA d),
      principalFiveTermResidueKernel d ℓ p w y ((m : ℕ) : ℤ)
        (ζ + ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ) -
          ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ))) =
      ∑ m, f (e m) * b (e m) := by
    exact Finset.sum_congr rfl (fun m hm => hsζ m)
  change (∑ m, f m) - (∑ m : FiveTermIndex (principalA d),
    principalFiveTermResidueKernel d ℓ p w y ((m : ℕ) : ℤ)
      (ζ + ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ) -
        ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ))) =
    ∑ m, g m
  rw [hsum]
  exact FiniteFiveTerm.finite_telescope e f b g (fun m => hbζ m)
set_option maxHeartbeats 600000 in
theorem ae_principalFiveTermResidueSum_sub_shift_eq
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (principalRoot d : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I * ((y : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (principalRoot d : ℂ))))
    (x : ℝ) :
    ∀ᵐ t : ℝ,
      principalFiveTermResidueSum d ℓ p w y ((x : ℂ) + t * I) -
        principalFiveTermResidueSum d ℓ p w y
          ((x : ℂ) + t * I + ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ)) =
      principalFiveTermDifferenceSum d ℓ p w y ((x : ℂ) + t * I) := by
  have h := ae_eq_comp_affine_of_forall_eventuallyEq_nhdsNE
    (fun z => principalFiveTermResidueSum_sub_shift_eventuallyEq d hd ℓ p w y hw hy z)
    I (x : ℂ) Complex.I_ne_zero
  simpa only [mul_comm I, add_comm] using h
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
set_option maxHeartbeats 600000 in
private lemma norm_principalFiveTermPoleFactor_slow_term (d : ℕ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * I * (z / (principalRoot d : ℂ) ^ 3))‖ =
      Real.exp (-2 * Real.pi * z.im / principalRoot d ^ 3) := by
  rw [norm_exp_two_pi_I_mul, ← Complex.ofReal_pow, Complex.div_ofReal_im]
  congr 1
  ring
set_option maxHeartbeats 600000 in
private lemma norm_principalFiveTermPoleFactor_fast_term (d : ℕ) (m : ℤ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * I * (z + m * (principalRoot d : ℂ)))‖ =
      Real.exp (-2 * Real.pi * z.im) := by
  rw [norm_exp_two_pi_I_mul]
  simp [Complex.add_im, Complex.mul_im]
set_option maxHeartbeats 600000 in
theorem exists_norm_div_principalFiveTermPoleFactor_upper (d : ℕ) (hd : 3 < d)
    (m : ℤ) :
    ∃ T : ℝ, ∀ z : ℂ, T ≤ z.im →
      ‖(1 - Complex.exp (2 * Real.pi * I * (z + m * (principalRoot d : ℂ)))) /
          principalFiveTermPoleFactor d m z‖ ≤
        4 * Real.exp (2 * Real.pi * z.im / principalRoot d ^ 3) := by
  let r := principalRoot d ^ 3
  let T := max 0 (Real.log 2 / (2 * Real.pi * (r - 1) / r))
  have hr : 1 < r := one_lt_principalRoot_pow_three d hd
  refine ⟨T, fun z hz => ?_⟩
  let a := Complex.exp (2 * Real.pi * I * (z / (principalRoot d : ℂ) ^ 3))
  let b := Complex.exp (2 * Real.pi * I * (z + m * (principalRoot d : ℂ)))
  have ha : ‖a‖ = Real.exp (-2 * Real.pi * z.im / r) := by
    simpa only [a, r] using norm_principalFiveTermPoleFactor_slow_term d z
  have hb : ‖b‖ = Real.exp (-2 * Real.pi * z.im) := by
    simpa only [b] using norm_principalFiveTermPoleFactor_fast_term d m z
  have hba : ‖b‖ ≤ ‖a‖ / 2 := by
    rw [ha, hb]
    exact exp_neg_two_pi_le_half_exp_div r z.im hr ((le_max_right _ _).trans hz)
  have hb1 : ‖b‖ ≤ 1 := by
    rw [hb, Real.exp_le_one_iff]
    have ht : 0 ≤ z.im := (le_max_left _ _).trans hz
    nlinarith [Real.pi_pos]
  have h := norm_one_sub_div_le_four_div_of_first_dominates a b (by rw [ha]; positivity) hb1 hba
  rw [ha] at h
  have hright : 4 / Real.exp (-2 * Real.pi * z.im / r) =
      4 * Real.exp (2 * Real.pi * z.im / r) := by
    rw [div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    ring_nf
  rw [hright] at h
  simpa only [principalFiveTermPoleFactor, a, b, r, ← Complex.ofReal_pow] using h
set_option maxHeartbeats 600000 in
theorem exists_norm_div_principalFiveTermPoleFactor_lower (d : ℕ) (hd : 3 < d)
    (m : ℤ) :
    ∃ T : ℝ, ∀ z : ℂ, z.im ≤ -T →
      ‖(1 - Complex.exp (2 * Real.pi * I * (z + m * (principalRoot d : ℂ)))) /
          principalFiveTermPoleFactor d m z‖ ≤ 4 := by
  let r := principalRoot d ^ 3
  let T := max 0 (Real.log 2 / (2 * Real.pi * (r - 1) / r))
  have hr : 1 < r := one_lt_principalRoot_pow_three d hd
  refine ⟨T, fun z hz => ?_⟩
  let a := Complex.exp (2 * Real.pi * I * (z / (principalRoot d : ℂ) ^ 3))
  let b := Complex.exp (2 * Real.pi * I * (z + m * (principalRoot d : ℂ)))
  have ha : ‖a‖ = Real.exp (-2 * Real.pi * z.im / r) := by
    simpa only [a, r] using norm_principalFiveTermPoleFactor_slow_term d z
  have hb : ‖b‖ = Real.exp (-2 * Real.pi * z.im) := by
    simpa only [b] using norm_principalFiveTermPoleFactor_fast_term d m z
  have hab : ‖a‖ ≤ ‖b‖ / 2 := by
    rw [ha, hb]
    have hT : Real.log 2 / (2 * Real.pi * (r - 1) / r) ≤ T := le_max_right _ _
    exact exp_div_le_half_exp_neg_two_pi r z.im hr (by linarith)
  have hb1 : 1 ≤ ‖b‖ := by
    rw [hb, Real.one_le_exp_iff]
    have hT : 0 ≤ T := le_max_left _ _
    have ht : z.im ≤ 0 := by linarith
    nlinarith [Real.pi_pos]
  simpa only [principalFiveTermPoleFactor, a, b] using
    norm_one_sub_div_le_four_of_second_dominates a b hb1 hab
set_option maxHeartbeats 600000 in
private lemma exists_norm_principalFaddeev_div_upper
    (d : ℕ) (hd : 3 < d) (p m : ℤ) (y K : ℝ) :
    ∃ R : ℝ, ∀ z : ℂ, |z.re| ≤ K * z.im → R ≤ z.im →
      ‖principalFaddeev d (m + 1) 0 z /
        principalFaddeev d (m + p) 0 (z + y)‖ ≤ 3 := by
  let K' := max K 0 + |y|
  obtain ⟨C₁, κ₁, R₁, _, hκ₁, _, h₁⟩ :=
    exists_norm_principalFaddeev_sub_one_le d hd (m + 1) 0 K'
  obtain ⟨C₂, κ₂, R₂, _, hκ₂, _, h₂⟩ :=
    exists_norm_principalFaddeev_sub_one_le d hd (m + p) 0 K'
  let R := max 1 (max R₁ (max R₂ (max (2 * C₁ / κ₁) (2 * C₂ / κ₂))))
  refine ⟨R, fun z hz ht => ?_⟩
  have hs : 1 ≤ z.im := (le_max_left _ _).trans ht
  have hle (a : ℝ) (ha : a ≤ R) : a ≤ z.im := ha.trans ht
  have h₁' := h₁ z (abs_re_le_widened_sector z y K z.im (zero_le_one.trans hs) hz)
    (hle R₁ (by simp [R]))
  have h₂' := h₂ (z + y) (by
      simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using
        abs_re_add_ofReal_le_widened_sector z y K z.im hs hz)
    (by simpa using hle R₂ (by simp [R]))
  have hC₁ : 2 * C₁ ≤ κ₁ * z.im := by
    have h := (div_le_iff₀ hκ₁).mp (hle (2 * C₁ / κ₁) (by simp [R]))
    nlinarith
  have hC₂ : 2 * C₂ ≤ κ₂ * z.im := by
    have h := (div_le_iff₀ hκ₂).mp (hle (2 * C₂ / κ₂) (by simp [R]))
    nlinarith
  apply norm_div_le_three_of_exponential_bounds _ _ hC₁ hC₂
  · exact h₁'
  · simpa using h₂'
set_option maxHeartbeats 600000 in
private lemma exists_norm_principalFaddeev_div_lower
    (d : ℕ) (hd : 3 < d) (p m : ℤ) (y K : ℝ) :
    ∃ R : ℝ, ∀ z : ℂ, |z.re| ≤ K * -z.im → R ≤ -z.im →
      ‖(principalFaddeev d (m + 1) 0 z /
          Complex.exp (principalFaddeevLowerExponentComplex d (m + 1) 0 z
            (principalRoot d))) /
        (principalFaddeev d (m + p) 0 (z + y) /
          Complex.exp (principalFaddeevLowerExponentComplex d (m + p) 0 (z + y)
            (principalRoot d)))‖ ≤ 3 := by
  let K' := max K 0 + |y|
  obtain ⟨C₁, κ₁, R₁, _, hκ₁, _, h₁⟩ :=
    exists_norm_principalFaddeev_div_exp_sub_one_le d hd (m + 1) 0 K'
  obtain ⟨C₂, κ₂, R₂, _, hκ₂, _, h₂⟩ :=
    exists_norm_principalFaddeev_div_exp_sub_one_le d hd (m + p) 0 K'
  let R := max 1 (max R₁ (max R₂ (max (2 * C₁ / κ₁) (2 * C₂ / κ₂))))
  refine ⟨R, fun z hz ht => ?_⟩
  have hs : 1 ≤ -z.im := (le_max_left _ _).trans ht
  have hle (a : ℝ) (ha : a ≤ R) : a ≤ -z.im := ha.trans ht
  have h₁' := h₁ z (abs_re_le_widened_sector z y K (-z.im) (zero_le_one.trans hs) hz)
    (hle R₁ (by simp [R]))
  have h₂' := h₂ (z + y) (by
      simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using
        abs_re_add_ofReal_le_widened_sector z y K (-z.im) hs hz)
    (by simpa using hle R₂ (by simp [R]))
  have hC₁ : 2 * C₁ ≤ κ₁ * -z.im := by
    have h := (div_le_iff₀ hκ₁).mp (hle (2 * C₁ / κ₁) (by simp [R]))
    nlinarith
  have hC₂ : 2 * C₂ ≤ κ₂ * -z.im := by
    have h := (div_le_iff₀ hκ₂).mp (hle (2 * C₂ / κ₂) (by simp [R]))
    nlinarith
  apply norm_div_le_three_of_exponential_bounds _ _ hC₁ hC₂
  · exact h₁'
  · simpa using h₂'
set_option maxHeartbeats 600000 in
private lemma norm_principalFiveTermReflectedPhase_exp_sector (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y : ℝ) (z : ℂ) :
    ‖Complex.exp (principalFiveTermReflectedPhaseComplex d ℓ p m w y z
      (principalRoot d))‖ =
      ‖Complex.exp (principalFiveTermReflectedPhaseComplex d ℓ p m w y 0
        (principalRoot d))‖ *
        Real.exp ((-2 * Real.pi * principalFiveTermLowerRate d ℓ p w y) * z.im) := by
  have hρ : (principalRoot d : ℂ) ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hfix : flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ) =
      (principalRoot d : ℂ) := flt_principalU_principalRoot_complex d hd
  have hτ₁ : flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ) ≠ 0 := by
    simpa only [hfix] using hρ
  have hτ₂ : flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
      (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ)) ≠ 0 := by
    simpa only [hfix] using hρ
  rw [principalFiveTermReflectedPhaseComplex_eq_affine d ℓ p m w y z
    (principalRoot d) hρ hτ₁ hτ₂,
    principalFiveTermReflectedPhaseCoeffComplex_principalRoot d hd ℓ p w y,
    Complex.exp_add, norm_mul, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * I * (principalFiveTermLowerRate d ℓ p w y : ℂ) * z).re =
      (-2 * Real.pi * principalFiveTermLowerRate d ℓ p w y) * z.im := by
    simp [Complex.mul_re]
  rw [hre]
  ring
set_option maxHeartbeats 600000 in
theorem exists_norm_principalFiveTermResidueKernel_upper (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y : ℝ) (K : ℝ)
    (hRate : (principalRoot d ^ 3)⁻¹ < principalFiveTermUpperRate d ℓ w) :
    ∃ C κ R : ℝ, 0 < κ ∧ ∀ z : ℂ, |z.re| ≤ K * z.im → R ≤ z.im →
      ‖principalFiveTermResidueKernel d ℓ p w y m z‖ ≤ C * Real.exp (-κ * z.im) := by
  obtain ⟨R₁, hratio⟩ :=
    exists_norm_principalFaddeev_div_upper d hd p m y K
  obtain ⟨R₂, hpole⟩ :=
    exists_norm_div_principalFiveTermPoleFactor_upper d hd m
  let κ := 2 * Real.pi *
    (principalFiveTermUpperRate d ℓ w - (principalRoot d ^ 3)⁻¹)
  have hκ : 0 < κ := mul_pos (by positivity) (sub_pos.mpr hRate)
  refine ⟨12, κ, max R₁ R₂, hκ, fun z hz ht => ?_⟩
  have hratio' := hratio z hz ((le_max_left _ _).trans ht)
  have hpole' := hpole z ((le_max_right _ _).trans ht)
  have hphase := norm_exp_principalFiveTermPhase d ℓ m w z
  have hk : ‖principalFiveTermKernel d ℓ p w y m z‖ ≤
      3 * Real.exp ((-2 * Real.pi * principalFiveTermUpperRate d ℓ w) * z.im) := by
    rw [principalFiveTermKernel, norm_mul, hphase]
    exact mul_le_mul_of_nonneg_right hratio' (Real.exp_pos _).le
  rw [principalFiveTermResidueKernel, mul_div_assoc, norm_mul]
  calc
    _ ≤ (3 * Real.exp ((-2 * Real.pi * principalFiveTermUpperRate d ℓ w) * z.im)) *
        (4 * Real.exp (2 * Real.pi * z.im / principalRoot d ^ 3)) :=
      mul_le_mul hk hpole' (norm_nonneg _) (by positivity)
    _ = 12 * Real.exp (-κ * z.im) := by
      rw [mul_mul_mul_comm, ← Real.exp_add]
      congr 1
      · norm_num
      · congr 1
        dsimp [κ]
        rw [inv_eq_one_div]
        ring
set_option maxHeartbeats 600000 in
theorem exists_norm_principalFiveTermResidueKernel_lower (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y : ℝ) (K : ℝ)
    (hRate : principalFiveTermLowerRate d ℓ p w y < 0) :
    ∃ C κ R : ℝ, 0 < κ ∧ ∀ z : ℂ, |z.re| ≤ K * -z.im → R ≤ -z.im →
      ‖principalFiveTermResidueKernel d ℓ p w y m z‖ ≤ C * Real.exp (-κ * -z.im) := by
  obtain ⟨R₁, hratio⟩ :=
    exists_norm_principalFaddeev_div_lower d hd p m y K
  obtain ⟨R₂, hpole⟩ :=
    exists_norm_div_principalFiveTermPoleFactor_lower d hd m
  let A := ‖Complex.exp (principalFiveTermReflectedPhaseComplex d ℓ p m w y 0
    (principalRoot d))‖
  let κ := -2 * Real.pi * principalFiveTermLowerRate d ℓ p w y
  have hκ : 0 < κ := by
    dsimp [κ]
    nlinarith [mul_pos Real.pi_pos (neg_pos.mpr hRate)]
  refine ⟨12 * A, κ, max R₁ R₂, hκ, fun z hz ht => ?_⟩
  have hratio' := hratio z hz ((le_max_left _ _).trans ht)
  have hpole' := hpole z (by linarith [le_max_right R₁ R₂])
  have hk : ‖principalFiveTermKernel d ℓ p w y m z‖ ≤
      3 * (A * Real.exp (κ * z.im)) := by
    rw [← principalFiveTermKernelComplex_principalRoot d hd ℓ p m w y z,
      principalFiveTermKernelComplex_eq_lower_normalized,
      principalFaddeevComplex_principalRoot d hd,
      principalFaddeevComplex_principalRoot d hd, norm_mul,
      norm_principalFiveTermReflectedPhase_exp_sector d hd ℓ p m w y z]
    exact mul_le_mul_of_nonneg_right hratio' (by positivity)
  rw [principalFiveTermResidueKernel, mul_div_assoc, norm_mul]
  calc
    _ ≤ (3 * (A * Real.exp (κ * z.im))) * 4 :=
      mul_le_mul hk hpole' (norm_nonneg _) (by positivity)
    _ = 12 * A * Real.exp (-κ * -z.im) := by ring_nf
structure IsPrincipalFiveTermResidueCrossing (d : ℕ) (m : ℤ) (y x : ℝ) : Prop where
  lattice : IsRegularPeriodLatticeCrossing (principalRoot d) y x
  pole : ∀ k : ℤ, x ≠ principalFiveTermLatticeArgument d m k
set_option maxHeartbeats 600000 in
private lemma principalFiveTermPoleFactor_vertical_ne_zero (d : ℕ) (hd : 3 < d)
    (m : ℤ) (y x t : ℝ) (hx : IsPrincipalFiveTermResidueCrossing d m y x) :
    principalFiveTermPoleFactor d m ((x : ℂ) + t * I) ≠ 0 := by
  intro hzero
  obtain ⟨k, hk⟩ := (principalFiveTermPoleFactor_eq_zero_iff d hd m _).mp hzero
  have him : t = 0 := by
    have h := congrArg Complex.im hk
    simpa using h
  have hreal : x = principalFiveTermLatticeArgument d m k := by
    have h := congrArg Complex.re hk
    simpa [him] using h
  exact hx.pole k hreal
set_option maxHeartbeats 600000 in
theorem continuous_principalFiveTermResidueKernel_vertical (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y x : ℝ) (hx : IsPrincipalFiveTermResidueCrossing d m y x) :
    Continuous (fun t : ℝ => principalFiveTermResidueKernel d ℓ p w y m ((x : ℂ) + t * I)) := by
  have hk := continuous_principalFiveTermKernel_vertical
    d hd ℓ p m w y x hx.lattice.base hx.lattice.shifted
  have hnum : Continuous (fun t : ℝ =>
      (1 : ℂ) - Complex.exp (2 * Real.pi * I *
        (((x : ℂ) + t * I) + m * (principalRoot d : ℂ)))) := by fun_prop
  have hden : Continuous (fun t : ℝ =>
      principalFiveTermPoleFactor d m ((x : ℂ) + t * I)) := by
    unfold principalFiveTermPoleFactor
    fun_prop
  have hdiv := hnum.div hden (fun t =>
    principalFiveTermPoleFactor_vertical_ne_zero d hd m y x t hx)
  have hres : Continuous (fun t : ℝ =>
      principalFiveTermKernel d ℓ p w y m ((x : ℂ) + t * I) *
        ((1 - Complex.exp (2 * Real.pi * I *
          (((x : ℂ) + t * I) + m * (principalRoot d : ℂ)))) /
          principalFiveTermPoleFactor d m ((x : ℂ) + t * I))) := by
    convert hk.mul hdiv using 1
  simpa only [principalFiveTermResidueKernel, mul_div_assoc] using hres
set_option maxHeartbeats 600000 in
private lemma integrableOn_principalFiveTermResidueKernel_upper
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : IsPrincipalFiveTermResidueCrossing d m y x)
    (hupper : (principalRoot d ^ 3)⁻¹ < principalFiveTermUpperRate d ℓ w) :
    ∃ T : ℝ, IntegrableOn
      (fun t : ℝ => principalFiveTermResidueKernel d ℓ p w y m ((x : ℂ) + t * I))
      (Ioi T) := by
  obtain ⟨C, κ, R, hκ, hbound⟩ :=
    exists_norm_principalFiveTermResidueKernel_upper d hd ℓ p m w y 1 hupper
  let T := max R |x|
  have hf := continuous_principalFiveTermResidueKernel_vertical d hd ℓ p m w y x hx
  refine ⟨T, ?_⟩
  apply Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hκ) T).const_mul C)
    hf.aestronglyMeasurable
  apply (ae_restrict_mem measurableSet_Ioi).mono
  intro t ht
  have hsector : |(((x : ℂ) + t * I).re)| ≤ (1 : ℝ) * (((x : ℂ) + t * I).im) := by
    simpa using (le_max_right R |x|).trans ht.le
  have hR : R ≤ (((x : ℂ) + t * I).im) := by
    simpa using (le_max_left R |x|).trans ht.le
  simpa using hbound _ hsector hR
set_option maxHeartbeats 600000 in
private lemma integrableOn_principalFiveTermResidueKernel_lower
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : IsPrincipalFiveTermResidueCrossing d m y x)
    (hlower : principalFiveTermLowerRate d ℓ p w y < 0) :
    ∃ T : ℝ, IntegrableOn
      (fun t : ℝ => principalFiveTermResidueKernel d ℓ p w y m ((x : ℂ) + t * I))
      (Iio (-T)) := by
  obtain ⟨C, κ, R, hκ, hbound⟩ :=
    exists_norm_principalFiveTermResidueKernel_lower d hd ℓ p m w y 1 hlower
  let T := max R |x|
  have hf := continuous_principalFiveTermResidueKernel_vertical d hd ℓ p m w y x hx
  refine ⟨T, ?_⟩
  have hi : IntegrableOn (fun t : ℝ => C * Real.exp (κ * t)) (Iic (-T)) :=
    (integrableOn_exp_mul_Iic hκ (-T)).const_mul C
  apply Integrable.mono' (hi.mono_set Iio_subset_Iic_self) hf.aestronglyMeasurable
  apply (ae_restrict_mem measurableSet_Iio).mono
  intro t ht
  have hheight : T ≤ -t := by
    change t < -T at ht
    linarith
  have hsector : |(((x : ℂ) + t * I).re)| ≤
      (1 : ℝ) * -(((x : ℂ) + t * I).im) := by
    simpa using (le_max_right R |x|).trans hheight
  have hR : R ≤ -(((x : ℂ) + t * I).im) := by
    simpa using (le_max_left R |x|).trans hheight
  simpa using hbound _ hsector hR
set_option maxHeartbeats 600000 in
theorem integrable_principalFiveTermResidueKernel (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y x : ℝ) (hx : IsPrincipalFiveTermResidueCrossing d m y x)
    (hupper : (principalRoot d ^ 3)⁻¹ < principalFiveTermUpperRate d ℓ w)
    (hlower : principalFiveTermLowerRate d ℓ p w y < 0) :
    Integrable (fun t : ℝ => principalFiveTermResidueKernel d ℓ p w y m ((x : ℂ) + t * I)) := by
  let f : ℝ → ℂ := fun t =>
    principalFiveTermResidueKernel d ℓ p w y m ((x : ℂ) + t * I)
  obtain ⟨T₁, hupperT⟩ :=
    integrableOn_principalFiveTermResidueKernel_upper d hd ℓ p m w y x hx hupper
  obtain ⟨T₂, hlowerT⟩ :=
    integrableOn_principalFiveTermResidueKernel_lower d hd ℓ p m w y x hx hlower
  let a := min (-T₂) T₁
  let b := max (-T₂) T₁
  have ha : IntegrableOn f (Iio a) :=
    hlowerT.mono_set (Iio_subset_Iio (min_le_left _ _))
  have hb : IntegrableOn f (Ioi b) :=
    hupperT.mono_set (Ioi_subset_Ioi (le_max_right _ _))
  have hm : IntegrableOn f (Icc a b) :=
    (continuous_principalFiveTermResidueKernel_vertical d hd ℓ p m w y x hx).continuousOn
      |>.integrableOn_Icc
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  change Integrable f
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := b),
    ← Set.Iio_union_Icc_eq_Iic hab]
  exact (ha.union hm).union hb
set_option maxHeartbeats 600000 in
theorem integrable_principalFiveTermResidueSum (d : ℕ) (hd : 3 < d)
    (ℓ p : ℤ) (w y x : ℝ)
    (hx : ∀ m : FiveTermIndex (principalA d),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ) y
        (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)))
    (hupper : (principalRoot d ^ 3)⁻¹ < principalFiveTermUpperRate d ℓ w)
    (hlower : principalFiveTermLowerRate d ℓ p w y < 0) :
    Integrable (fun t : ℝ => principalFiveTermResidueSum d ℓ p w y ((x : ℂ) + t * I)) := by
  let f : FiveTermIndex (principalA d) → ℝ → ℂ := fun m t =>
    principalFiveTermResidueKernel d ℓ p w y ((m : ℕ) : ℤ)
      (((x : ℂ) + t * I) -
        ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 / ((principalA d) 1 0 : ℂ))
  have hterm : ∀ m : FiveTermIndex (principalA d), Integrable (f m) := by
    intro m
    have h := integrable_principalFiveTermResidueKernel d hd ℓ p ((m : ℕ) : ℤ)
      w y (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
      (hx m) hupper hlower
    convert h using 1
    funext t
    dsimp [f]
    congr 1
    push_cast
    ring
  simpa only [principalFiveTermResidueSum, f] using
    (integrable_finsetSum Finset.univ (fun m _ => hterm m))
end SIC
end
end

section
noncomputable section
namespace SIC
set_option maxHeartbeats 600000 in
private theorem principalFiveTermCoord_zero_iff (d : ℕ) (hd : 3 < d) (z : ℤ) :
    ((-(d : ℤ) * z : ℤ) : ZMod (principalDilogOrder d)) = 0 ↔
      principalFiveTermUpperIndexBound d ∣ z := by
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hN : (principalDilogOrder d : ℤ) =
      (d : ℤ) * principalFiveTermUpperIndexBound d := by
    simp [principalDilogOrder, principalFiveTermUpperIndexBound,
      Nat.cast_sub (by omega : 3 ≤ d)]
    ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hN]
  simpa only [neg_mul, dvd_neg] using
    (mul_dvd_mul_iff_left hd0 :
      (d : ℤ) * principalFiveTermUpperIndexBound d ∣ (d : ℤ) * z ↔
        principalFiveTermUpperIndexBound d ∣ z)
set_option maxHeartbeats 600000 in
theorem principalFiveTermCharacteristicResidue_eq_zero_iff
    (d : ℕ) (hd : 3 < d) (m k : ℤ) :
    principalFiveTermCharacteristicResidue d m k = 0 ↔
      principalFiveTermUpperIndexBound d ∣ k + ((d : ℤ) - 2) * m ∧
      principalFiveTermUpperIndexBound d ∣
        ((d : ℤ) - 2) * k + ((d : ℤ) ^ 2 - 3 * d + 1) * m := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.zero_apply, principalFiveTermCharacteristicResidue,
      principalDilogOfLattice_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    constructor
    · apply (principalFiveTermCoord_zero_iff d hd _).mp
      convert h0 using 1; push_cast; ring
    · apply (principalFiveTermCoord_zero_iff d hd _).mp
      convert h1 using 1; push_cast; ring
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · simp only [Pi.zero_apply, principalFiveTermCharacteristicResidue,
        principalDilogOfLattice_apply, Matrix.cons_val_zero]
      convert (principalFiveTermCoord_zero_iff d hd _).mpr h0 using 1
      push_cast
      ring
    · simp only [Pi.zero_apply, principalFiveTermCharacteristicResidue,
        principalDilogOfLattice_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      convert (principalFiveTermCoord_zero_iff d hd _).mpr h1 using 1
      push_cast
      ring
set_option maxHeartbeats 600000 in
theorem principalFiveTermCharacteristicResidue_mul_neg_mul
    (d : ℕ) (hd : 3 < d) (t : ℤ) :
    principalFiveTermCharacteristicResidue d
      (((d : ℤ) * ((d : ℤ) - 2)) * t) (-(d : ℤ) * t) = 0 := by
  apply (principalFiveTermCharacteristicResidue_eq_zero_iff d hd _ _).2
  constructor
  · refine ⟨((d : ℤ) - 1) * t, ?_⟩
    simp only [principalFiveTermUpperIndexBound]
    ring
  · refine ⟨((d : ℤ) * ((d : ℤ) - 2)) * t, ?_⟩
    simp only [principalFiveTermUpperIndexBound]
    ring
set_option maxHeartbeats 600000 in
theorem dvd_of_residue_eq_zero (d : ℕ) (hd : 3 < d) (m k : ℤ)
    (h : principalFiveTermCharacteristicResidue d m k = 0) : (d : ℤ) ∣ m := by
  obtain ⟨h0, h1⟩ := (principalFiveTermCharacteristicResidue_eq_zero_iff d hd m k).1 h
  have hcomb : principalFiveTermUpperIndexBound d ∣ ((d : ℤ) - 3) * m := by
    convert h1.sub (h0.mul_left ((d : ℤ) - 2)) using 1
    ring
  have h3 : ((d : ℤ) - 3) ≠ 0 := by
    have hdI : (3 : ℤ) < d := by exact_mod_cast hd
    omega
  apply (mul_dvd_mul_iff_left h3).mp
  simpa only [principalFiveTermUpperIndexBound, mul_comm] using hcomb
set_option maxHeartbeats 600000 in
theorem principalFiveTermUpperIndexBound_dvd_latticeIndex (d : ℕ) (hd : 3 < d) (m k : ℤ)
    (h : principalFiveTermCharacteristicResidue d m k = 0) :
    principalFiveTermUpperIndexBound d ∣ principalFiveTermLatticeIndex d m k := by
  have h0 := (principalFiveTermCharacteristicResidue_eq_zero_iff d hd m k).1 h |>.1
  obtain ⟨t, ht⟩ := dvd_of_residue_eq_zero d hd m k h
  have hterm : principalFiveTermUpperIndexBound d ∣
      ((d : ℤ) - 1) * ((d : ℤ) - 3) * m := by
    refine ⟨((d : ℤ) - 1) * t, ?_⟩
    rw [ht]
    simp only [principalFiveTermUpperIndexBound]
    ring
  convert (h0.mul_left ((d : ℤ) - 2)).sub hterm using 1
  simp only [principalFiveTermLatticeIndex]
  ring
set_option maxHeartbeats 600000 in
theorem eq_mul_lowerLeft_of_residue_eq_zero (d : ℕ) (hd : 3 < d) (m k : ℤ)
    (h : principalFiveTermCharacteristicResidue d m k = 0)
    (hS : principalFiveTermLatticeIndex d m k = 0) :
    ∃ t : ℤ, m = t * ((d : ℤ) * ((d : ℤ) - 2)) ∧ k = -(t * (d : ℤ)) := by
  have h0 := (principalFiveTermCharacteristicResidue_eq_zero_iff d hd m k).1 h |>.1
  have hm : m = -((d : ℤ) - 2) * k := by
    dsimp [principalFiveTermLatticeIndex] at hS
    linear_combination hS
  have h1 : principalFiveTermUpperIndexBound d ∣
      -(((d : ℤ) - 3) * (((d : ℤ) - 1) * k)) := by
    convert h0 using 1
    rw [hm]
    ring
  have h3 : ((d : ℤ) - 3) ≠ 0 := by
    have hdI : (3 : ℤ) < d := by exact_mod_cast hd
    omega
  have hdk1 : (d : ℤ) ∣ ((d : ℤ) - 1) * k :=
    (mul_dvd_mul_iff_left h3).mp (by
      simpa only [principalFiveTermUpperIndexBound, mul_comm, dvd_neg] using h1)
  have hdk : (d : ℤ) ∣ k := by
    have hdk' : (d : ℤ) ∣ (d : ℤ) * k - ((d : ℤ) - 1) * k :=
      (dvd_mul_right (d : ℤ) k).sub hdk1
    convert hdk' using 1
    ring
  obtain ⟨t, ht⟩ := hdk
  refine ⟨-t, ?_, ?_⟩
  · rw [hm, ht]
    ring
  · rw [ht]
    ring
def principalFiveTermWindow (d : ℕ) (a : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Ico (0 : ℤ) ((d : ℤ) * ((d : ℤ) - 2))) ×ˢ
      (Finset.Icc (-(|a| + (d : ℤ) * ((d : ℤ) - 2) + principalFiveTermUpperIndexBound d))
        (|a| + (d : ℤ) * ((d : ℤ) - 2) + principalFiveTermUpperIndexBound d))).filter
    (fun x => a ≤ principalFiveTermLatticeIndex d x.1 x.2 ∧
      principalFiveTermLatticeIndex d x.1 x.2 < a + principalFiveTermUpperIndexBound d)
set_option maxHeartbeats 600000 in
private theorem principalFiveTermWindow_second_bounds (d : ℕ) (hd : 3 < d) (a : ℤ)
    (x : ℤ × ℤ) (hm0 : 0 ≤ x.1) (hmc : x.1 < (d : ℤ) * ((d : ℤ) - 2))
    (hlo : a ≤ principalFiveTermLatticeIndex d x.1 x.2)
    (hhi : principalFiveTermLatticeIndex d x.1 x.2 < a + principalFiveTermUpperIndexBound d) :
    -(|a| + (d : ℤ) * ((d : ℤ) - 2) + principalFiveTermUpperIndexBound d) ≤ x.2 ∧
      x.2 ≤ |a| + (d : ℤ) * ((d : ℤ) - 2) + principalFiveTermUpperIndexBound d := by
  have hdI : (3 : ℤ) < d := by exact_mod_cast hd
  have ha₁ : a ≤ |a| := le_abs_self a
  have ha₂ : -|a| ≤ a := neg_abs_le a
  change a ≤ x.1 + ((d : ℤ) - 2) * x.2 at hlo
  change x.1 + ((d : ℤ) - 2) * x.2 < a + principalFiveTermUpperIndexBound d at hhi
  have hc0 : 0 ≤ (d : ℤ) * ((d : ℤ) - 2) := mul_nonneg (by omega) (by omega)
  have hH0 : 0 ≤ principalFiveTermUpperIndexBound d := by
    dsimp [principalFiveTermUpperIndexBound]
    exact mul_nonneg (by omega) (by omega)
  constructor
  · by_cases hk : x.2 ≤ 0
    · have hmul : ((d : ℤ) - 2) * x.2 ≤ x.2 := by
        nlinarith [mul_nonneg (show 0 ≤ (d : ℤ) - 3 by omega)
          (show 0 ≤ -x.2 by omega)]
      omega
    · omega
  · by_cases hk : 0 ≤ x.2
    · have hmul : x.2 ≤ ((d : ℤ) - 2) * x.2 := by
        nlinarith [mul_nonneg (show 0 ≤ (d : ℤ) - 3 by omega) hk]
      omega
    · omega
set_option maxHeartbeats 600000 in
theorem mem_principalFiveTermWindow (d : ℕ) (hd : 3 < d) (a : ℤ) (x : ℤ × ℤ) :
    x ∈ principalFiveTermWindow d a ↔
      0 ≤ x.1 ∧ x.1 < (d : ℤ) * ((d : ℤ) - 2) ∧
        a ≤ principalFiveTermLatticeIndex d x.1 x.2 ∧
          principalFiveTermLatticeIndex d x.1 x.2 < a + principalFiveTermUpperIndexBound d := by
  simp only [principalFiveTermWindow, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hm0, hmc⟩, _⟩, hlo, hhi⟩
    exact ⟨hm0, hmc, hlo, hhi⟩
  · rintro ⟨hm0, hmc, hlo, hhi⟩
    obtain ⟨hlow, hupp⟩ :=
      principalFiveTermWindow_second_bounds d hd a x hm0 hmc hlo hhi
    exact ⟨⟨⟨hm0, hmc⟩, ⟨hlow, hupp⟩⟩, hlo, hhi⟩
set_option maxHeartbeats 600000 in
private theorem eq_zero_of_dvd_of_mem_open_interval (H s : ℤ)
    (hdvd : H ∣ s) (hlo : -H < s) (hhi : s < H) : s = 0 := by
  by_cases hs : 0 ≤ s
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hs hhi hdvd
  · have hneg : -s = 0 :=
      Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) (dvd_neg.mpr hdvd)
    omega
set_option maxHeartbeats 600000 in
theorem principalFiveTermCharacteristicResidue_injOn (d : ℕ) (hd : 3 < d) (a : ℤ) :
    Set.InjOn (fun x : ℤ × ℤ => principalFiveTermCharacteristicResidue d x.1 x.2)
      (principalFiveTermWindow d a : Set (ℤ × ℤ)) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hxc, hxlo, hxhi⟩ := (mem_principalFiveTermWindow d hd a x).1 hx
  obtain ⟨hy0, hyc, hylo, hyhi⟩ := (mem_principalFiveTermWindow d hd a y).1 hy
  change principalFiveTermCharacteristicResidue d x.1 x.2 =
    principalFiveTermCharacteristicResidue d y.1 y.2 at hxy
  have hzero : principalFiveTermCharacteristicResidue d (x.1 - y.1) (x.2 - y.2) =
      0 := by rw [principalFiveTermCharacteristicResidue_sub, hxy, sub_self]
  have hindex : principalFiveTermLatticeIndex d (x.1 - y.1) (x.2 - y.2) =
      principalFiveTermLatticeIndex d x.1 x.2 -
        principalFiveTermLatticeIndex d y.1 y.2 := by
    simp only [principalFiveTermLatticeIndex]
    ring
  have hS : principalFiveTermLatticeIndex d (x.1 - y.1) (x.2 - y.2) = 0 := by
    apply eq_zero_of_dvd_of_mem_open_interval (principalFiveTermUpperIndexBound d)
      _ (principalFiveTermUpperIndexBound_dvd_latticeIndex d hd _ _ hzero)
    all_goals rw [hindex]; omega
  obtain ⟨t, hfirst, hsecond⟩ :=
    eq_mul_lowerLeft_of_residue_eq_zero d hd _ _ hzero hS
  have hc : 0 < (d : ℤ) * ((d : ℤ) - 2) := by
    have hdI : (3 : ℤ) < d := by exact_mod_cast hd
    nlinarith
  have hdiff : x.1 - y.1 = 0 := by
    apply eq_zero_of_dvd_of_mem_open_interval _ _ ⟨t, by rw [mul_comm]; exact hfirst⟩
    all_goals omega
  have ht : t = 0 := by nlinarith [hfirst]
  simp only [ht, zero_mul, neg_zero] at hsecond
  apply Prod.ext
  · omega
  · omega
set_option maxHeartbeats 600000 in
private theorem principalFiveTermWindow_of_index_interval (d : ℕ) (hd : 3 < d)
    (a m k : ℤ) (hlo : a ≤ principalFiveTermLatticeIndex d m k)
    (hhi : principalFiveTermLatticeIndex d m k < a + principalFiveTermUpperIndexBound d) :
    ∃ x ∈ principalFiveTermWindow d a,
      principalFiveTermLatticeIndex d x.1 x.2 = principalFiveTermLatticeIndex d m k ∧
      principalFiveTermCharacteristicResidue d x.1 x.2 =
        principalFiveTermCharacteristicResidue d m k := by
  let c : ℤ := (d : ℤ) * ((d : ℤ) - 2)
  have hc : 0 < c := by
    have hdI : (3 : ℤ) < d := by exact_mod_cast hd
    dsimp [c]
    nlinarith
  let t := m / c
  have hm : m - c * t = m % c := by
    have := Int.emod_add_mul_ediv m c
    dsimp [t]
    omega
  have hS : principalFiveTermLatticeIndex d (m - c * t) (k + (d : ℤ) * t) =
      principalFiveTermLatticeIndex d m k := by
    dsimp [principalFiveTermLatticeIndex, c]
    ring
  refine ⟨(m - c * t, k + (d : ℤ) * t), ?_, hS, ?_⟩
  · apply (mem_principalFiveTermWindow d hd a _).2
    rw [hS, hm]
    exact ⟨Int.emod_nonneg _ hc.ne', Int.emod_lt_of_pos _ hc, hlo, hhi⟩
  · change principalFiveTermCharacteristicResidue d (m - c * t) (k + (d : ℤ) * t) = _
    calc
      _ = principalFiveTermCharacteristicResidue d m k -
          principalFiveTermCharacteristicResidue d (c * t) (-(d : ℤ) * t) := by
            simpa only [neg_mul, sub_neg_eq_add] using
              (principalFiveTermCharacteristicResidue_sub d m k (c * t) (-(d : ℤ) * t))
      _ = _ := by rw [show principalFiveTermCharacteristicResidue d (c * t)
        (-(d : ℤ) * t) = 0 from principalFiveTermCharacteristicResidue_mul_neg_mul d hd t,
        sub_zero]
set_option maxHeartbeats 600000 in
private theorem principalFiveTermLatticeIndex_normalize (d : ℕ) (m k a q : ℤ)
    (hq : q = -((principalFiveTermLatticeIndex d m k - a) /
      principalFiveTermUpperIndexBound d)) :
    principalFiveTermLatticeIndex d (m - (d : ℤ) * q) (k + (d : ℤ) * q) =
      (principalFiveTermLatticeIndex d m k - a) % principalFiveTermUpperIndexBound d + a := by
  rw [principalFiveTermLatticeIndex_transport, hq]
  calc
    principalFiveTermLatticeIndex d m k + principalFiveTermUpperIndexBound d *
        -((principalFiveTermLatticeIndex d m k - a) / principalFiveTermUpperIndexBound d) =
        principalFiveTermLatticeIndex d m k - principalFiveTermUpperIndexBound d *
          ((principalFiveTermLatticeIndex d m k - a) / principalFiveTermUpperIndexBound d) := by
            ring
    _ = _ := by
      have := Int.emod_add_mul_ediv (principalFiveTermLatticeIndex d m k - a)
        (principalFiveTermUpperIndexBound d)
      omega
set_option maxHeartbeats 600000 in
theorem exists_mem_principalFiveTermWindow_residue_eq (d : ℕ) (hd : 3 < d) (a : ℤ)
    {g : Fin 2 → ZMod (principalDilogOrder d)} (hg : g ∈ principalDilogGroup d) :
    ∃ x ∈ principalFiveTermWindow d a,
      principalFiveTermCharacteristicResidue d x.1 x.2 = g := by
  obtain ⟨m, k, hr⟩ := exists_characteristicResidue_eq d hd hg
  let H := principalFiveTermUpperIndexBound d
  have hH : 0 < H := by
    have hdI : (3 : ℤ) < d := by exact_mod_cast hd
    dsimp [H, principalFiveTermUpperIndexBound]
    nlinarith
  let q := -((principalFiveTermLatticeIndex d m k - a) / H)
  let m' := m - (d : ℤ) * q
  let k' := k + (d : ℤ) * q
  have hr' : principalFiveTermCharacteristicResidue d m' k' = g :=
    (principalFiveTermCharacteristicResidue_transport d hd m k q).trans hr
  have hS' : principalFiveTermLatticeIndex d m' k' =
      (principalFiveTermLatticeIndex d m k - a) % H + a := by
    exact principalFiveTermLatticeIndex_normalize d m k a q rfl
  have hlo : a ≤ principalFiveTermLatticeIndex d m' k' := by
    rw [hS']
    have := Int.emod_nonneg (principalFiveTermLatticeIndex d m k - a) hH.ne'
    omega
  have hhi : principalFiveTermLatticeIndex d m' k' < a + H := by
    rw [hS']
    have := Int.emod_lt_of_pos (principalFiveTermLatticeIndex d m k - a) hH
    omega
  obtain ⟨x, hx, _, hres⟩ := principalFiveTermWindow_of_index_interval d hd a m' k' hlo hhi
  exact ⟨x, hx, hres.trans hr'⟩
set_option maxHeartbeats 600000 in
theorem sum_principalFiveTermWindow (d : ℕ) (hd : 3 < d) [NeZero (principalDilogOrder d)]
    (a : ℤ) (f : (Fin 2 → ZMod (principalDilogOrder d)) → ℂ) :
    (∑ x ∈ principalFiveTermWindow d a, f (principalFiveTermCharacteristicResidue d x.1 x.2)) =
      ∑ g : principalDilogGroup d, f g := by
  let F : ℤ × ℤ → principalDilogGroup d := fun x =>
    ⟨principalFiveTermCharacteristicResidue d x.1 x.2,
      principalFiveTermCharacteristicResidue_mem d hd x.1 x.2⟩
  change (∑ x ∈ principalFiveTermWindow d a, f (F x).1) =
    ∑ g ∈ (Finset.univ : Finset (principalDilogGroup d)), f g.1
  apply Finset.sum_bij (fun x _ => F x)
  · intro x hx
    exact Finset.mem_univ _
  · intro x hx y hy hxy
    apply principalFiveTermCharacteristicResidue_injOn d hd a hx hy
    exact congrArg Subtype.val hxy
  · intro g _
    obtain ⟨x, hx, hres⟩ := exists_mem_principalFiveTermWindow_residue_eq d hd a g.2
    exact ⟨x, hx, Subtype.ext hres⟩
  · intro x hx
    rfl
set_option maxHeartbeats 600000 in
private theorem principalFiveTermWindow_index_transport (d : ℕ) (hd : 3 < d)
    (m k s q : ℤ) (hS : principalFiveTermLatticeIndex d m k = s) :
    ∃ x ∈ principalFiveTermWindow d (s + principalFiveTermUpperIndexBound d * q),
      principalFiveTermLatticeIndex d x.1 x.2 =
        s + principalFiveTermUpperIndexBound d * q ∧
      principalFiveTermCharacteristicResidue d x.1 x.2 =
        principalFiveTermCharacteristicResidue d m k := by
  let m' := m - (d : ℤ) * q
  let k' := k + (d : ℤ) * q
  have hS' : principalFiveTermLatticeIndex d m' k' =
      s + principalFiveTermUpperIndexBound d * q := by
    simpa only [m', k', hS] using principalFiveTermLatticeIndex_transport d m k q
  obtain ⟨x, hx, hxS, hxR⟩ := principalFiveTermWindow_of_index_interval d hd
    (s + principalFiveTermUpperIndexBound d * q) m' k' (by omega) (by
      have hH := principalFiveTermUpperIndexBound_pos d hd
      omega)
  exact ⟨x, hx, hxS.trans hS',
    hxR.trans (principalFiveTermCharacteristicResidue_transport d hd m k q)⟩
set_option maxHeartbeats 600000 in
private theorem principalFiveTermWindow_index_fiber_transport (d : ℕ) (hd : 3 < d)
    (a q : ℤ) (x : ℤ × ℤ)
    (hx : x ∈ (principalFiveTermWindow d a).filter
      (fun y => principalFiveTermLatticeIndex d y.1 y.2 = a)) :
    ∃ y ∈ (principalFiveTermWindow d (a + principalFiveTermUpperIndexBound d * q)).filter
        (fun z => principalFiveTermLatticeIndex d z.1 z.2 =
          a + principalFiveTermUpperIndexBound d * q),
      principalFiveTermCharacteristicResidue d y.1 y.2 =
        principalFiveTermCharacteristicResidue d x.1 x.2 := by
  obtain ⟨_, hxS⟩ := Finset.mem_filter.mp hx
  obtain ⟨y, hy, hyS, hyR⟩ :=
    principalFiveTermWindow_index_transport d hd x.1 x.2 a q hxS
  exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyS⟩, hyR⟩
set_option maxHeartbeats 600000 in
theorem sum_principalFiveTermWindow_index_sub_bound (d : ℕ) (hd : 3 < d)
    (s : ℤ) (f : (Fin 2 → ZMod (principalDilogOrder d)) → ℂ) :
    (∑ x ∈ principalFiveTermWindow d s with
        principalFiveTermLatticeIndex d x.1 x.2 = s,
      f (principalFiveTermCharacteristicResidue d x.1 x.2)) =
    ∑ x ∈ principalFiveTermWindow d (s - principalFiveTermUpperIndexBound d) with
        principalFiveTermLatticeIndex d x.1 x.2 = s - principalFiveTermUpperIndexBound d,
      f (principalFiveTermCharacteristicResidue d x.1 x.2) := by
  let R : ℤ × ℤ → Fin 2 → ZMod (principalDilogOrder d) :=
    fun x => principalFiveTermCharacteristicResidue d x.1 x.2
  let A := (principalFiveTermWindow d s).filter
    (fun x => principalFiveTermLatticeIndex d x.1 x.2 = s)
  let B := (principalFiveTermWindow d (s - principalFiveTermUpperIndexBound d)).filter
    (fun x => principalFiveTermLatticeIndex d x.1 x.2 =
      s - principalFiveTermUpperIndexBound d)
  have hforward : ∀ x ∈ A, ∃ y ∈ B, R y = R x := by
    intro x hx
    simpa only [A, B, R, mul_neg_one, sub_eq_add_neg] using
      principalFiveTermWindow_index_fiber_transport d hd s (-1) x hx
  have hback : ∀ y ∈ B, ∃ x ∈ A, R x = R y := by
    intro y hy
    simpa only [A, B, R, mul_one, sub_add_cancel] using
      principalFiveTermWindow_index_fiber_transport d hd
        (s - principalFiveTermUpperIndexBound d) 1 y hy
  have himage : A.image R = B.image R := by
    ext r
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hR⟩ := hforward x hx
      exact ⟨y, hy, hR⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hR⟩ := hback y hy
      exact ⟨x, hx, hR⟩
  change (∑ x ∈ A, f (R x)) = ∑ x ∈ B, f (R x)
  calc
    _ = ∑ r ∈ A.image R, f r := (Finset.sum_image (by
      intro x hx y hy hxy
      exact principalFiveTermCharacteristicResidue_injOn d hd s
        (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy)).symm
    _ = ∑ r ∈ B.image R, f r := by rw [himage]
    _ = _ := Finset.sum_image (by
      intro x hx y hy hxy
      exact principalFiveTermCharacteristicResidue_injOn d hd
        (s - principalFiveTermUpperIndexBound d)
        (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy)
set_option maxHeartbeats 600000 in
private theorem principalFiveTermLatticeIndex_source_sum (d : ℕ) :
    principalFiveTermLatticeIndex d ((principalA d) 0 0 - 1) ((principalA d) 0 1) =
      principalFiveTermUpperIndexBound d := by
  simp [principalFiveTermLatticeIndex, principalFiveTermUpperIndexBound, coe_principalA]
  ring
set_option maxHeartbeats 600000 in
private theorem characteristicResidue_source_sum_eq_zero (d : ℕ) (hd : 3 < d) :
    principalFiveTermCharacteristicResidue d ((principalA d) 0 0 - 1)
      ((principalA d) 0 1) = 0 := by
  apply (principalFiveTermCharacteristicResidue_eq_zero_iff d hd _ _).2
  constructor
  · refine ⟨(d : ℤ) * ((d : ℤ) - 2), ?_⟩
    simp [principalFiveTermUpperIndexBound, coe_principalA]
    ring
  · refine ⟨((d : ℤ) - 1) * ((d : ℤ) ^ 2 - 2 * d - 1), ?_⟩
    simp [principalFiveTermUpperIndexBound, coe_principalA]
    ring
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_source_sum_sub (d : ℕ) (hd : 3 < d) (v₁ v₂ : ℤ) :
    principalFiveTermCharacteristicResidue d ((principalA d) 0 0 - 1 - v₁)
        ((principalA d) 0 1 - v₂) = -principalFiveTermCharacteristicResidue d v₁ v₂ ∧
      principalFiveTermLatticeIndex d ((principalA d) 0 0 - 1 - v₁)
        ((principalA d) 0 1 - v₂) = principalFiveTermUpperIndexBound d -
          principalFiveTermLatticeIndex d v₁ v₂ := by
  constructor
  · rw [principalFiveTermCharacteristicResidue_sub,
      characteristicResidue_source_sum_eq_zero d hd, zero_sub]
  · have hsub : principalFiveTermLatticeIndex d ((principalA d) 0 0 - 1 - v₁)
        ((principalA d) 0 1 - v₂) =
          principalFiveTermLatticeIndex d ((principalA d) 0 0 - 1) ((principalA d) 0 1) -
            principalFiveTermLatticeIndex d v₁ v₂ := by
      simp only [principalFiveTermLatticeIndex]
      ring
    simpa only [principalFiveTermLatticeIndex_source_sum] using hsub
set_option maxHeartbeats 600000 in
theorem exists_principalFiveTerm_positive_representatives
    (d : ℕ) (hd : 3 < d)
    {u v : Fin 2 → ZMod (principalDilogOrder d)}
    (hu : u ∈ principalDilogGroup d) (hv : v ∈ principalDilogGroup d) (hv0 : v ≠ 0) :
    ∃ u₁ u₂ v₁ v₂ : ℤ,
      principalFiveTermCharacteristicResidue d u₁ u₂ = u ∧
      principalFiveTermCharacteristicResidue d v₁ v₂ = v ∧
      (0 ≤ principalFiveTermLatticeIndex d u₁ u₂ ∧
        principalFiveTermLatticeIndex d u₁ u₂ < principalFiveTermUpperIndexBound d) ∧
      (1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
        principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d) ∧
      (u = 0 → u₁ = 0 ∧ u₂ = 0) ∧
      (u + v = 0 → u₁ + v₁ = (principalA d) 0 0 - 1 ∧
        u₂ + v₂ = (principalA d) 0 1) := by
  obtain ⟨⟨v₁, v₂⟩, hvWindow, hvRes⟩ :=
    exists_mem_principalFiveTermWindow_residue_eq d hd 1 hv
  obtain ⟨_, _, hvLo, hvHi⟩ :=
    (mem_principalFiveTermWindow d hd 1 (v₁, v₂)).1 hvWindow
  simp only at hvLo hvHi
  have hH := principalFiveTermUpperIndexBound_pos d hd
  have hvBound : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d := by
    omega
  by_cases hu0 : u = 0
  · refine ⟨0, 0, v₁, v₂, ?_, hvRes, ?_, hvBound, ?_, ?_⟩
    · simpa [hu0] using
        (principalFiveTermCharacteristicResidue_eq_zero_iff d hd 0 0).2 (by simp)
    · simp only [principalFiveTermLatticeIndex, zero_add, mul_zero]
      exact ⟨le_refl 0, hH⟩
    · exact fun _ => ⟨rfl, rfl⟩
    · intro huv0
      exact (hv0 (by simpa [hu0] using huv0)).elim
  · by_cases huv0 : u + v = 0
    · let a : ℤ := (principalA d) 0 0 - 1
      let b : ℤ := (principalA d) 0 1
      obtain ⟨hResComp, hIndex⟩ := principalFiveTerm_source_sum_sub d hd v₁ v₂
      refine ⟨a - v₁, b - v₂, v₁, v₂, ?_, hvRes, ?_, hvBound, ?_, ?_⟩
      · rw [hResComp, hvRes]
        simpa only [zero_sub] using (eq_neg_of_add_eq_zero_left huv0).symm
      · rw [hIndex]
        constructor <;> omega
      · exact fun h => (hu0 h).elim
      · intro _
        dsimp [a, b]
        constructor <;> omega
    · obtain ⟨⟨u₁, u₂⟩, huWindow, huRes⟩ :=
        exists_mem_principalFiveTermWindow_residue_eq d hd 0 hu
      obtain ⟨_, _, huLo, huHi⟩ :=
        (mem_principalFiveTermWindow d hd 0 (u₁, u₂)).1 huWindow
      simp only at huLo huHi
      refine ⟨u₁, u₂, v₁, v₂, huRes, hvRes, ?_, hvBound, ?_, ?_⟩
      · constructor <;> omega
      · exact fun h => (hu0 h).elim
      · exact fun h => (huv0 h).elim
end SIC
end
end
