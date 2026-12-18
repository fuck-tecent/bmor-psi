import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Conjectures.QuantumProblems.SicAllDimensions.P001
import Conjectures.QuantumProblems.SicAllDimensions.P002
import Conjectures.QuantumProblems.SicAllDimensions.P007
import Conjectures.QuantumProblems.SicAllDimensions.P009

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open scoped MatrixGroups
open Complex Real
namespace SIC
def etaMultiplierExponent (M : SL(2, ℤ)) : ℚ :=
  if M 1 0 = 0 then
    rademacherInvariant M / 12 + ((Int.sign (M 1 1) : ℚ) - 1) / 4
  else
    (rademacherInvariant M + 3 * (Int.sign (M 1 0 * (M 0 0 + M 1 1)) : ℚ) -
      3 * (Int.sign (M 1 0) : ℚ)) / 12
theorem etaMultiplierExponent_eq_of_trace_pos {M : SL(2, ℤ)}
    (htr : 0 < M 0 0 + M 1 1) :
    etaMultiplierExponent M = rademacherInvariant M / 12 := by
  unfold etaMultiplierExponent
  split_ifs with hc
  · have hdet := M.2
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have hd : M 1 1 = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with h | h <;> omega
    simp [hd]
  · rw [Int.sign_mul, Int.sign_eq_one_of_pos htr, mul_one]
    ring
def etaMultiplierSq (M : SL(2, ℤ)) : ℂ :=
  Complex.exp (2 * π * I * (etaMultiplierExponent M : ℂ))
theorem etaMultiplierSq_eq_of_trace_pos {M : SL(2, ℤ)} (htr : 0 < M 0 0 + M 1 1) :
    etaMultiplierSq M = Complex.exp (2 * π * I * ((rademacherInvariant M / 12 : ℚ) : ℂ)) := by
  rw [etaMultiplierSq, etaMultiplierExponent_eq_of_trace_pos htr]
theorem norm_map_etaMultiplierSq (g : ComplexGaloisAutomorphism) (M : SL(2, ℤ)) :
    ‖g (etaMultiplierSq M)‖ = 1 :=
  norm_map_exp_two_pi_I_ratCast g _
theorem etaMultiplierSq_pow_den (M : SL(2, ℤ)) :
    etaMultiplierSq M ^ (etaMultiplierExponent M).den = 1 :=
  exp_two_pi_I_ratCast_pow_den _
theorem etaMultiplierSq_ne_zero (M : SL(2, ℤ)) : etaMultiplierSq M ≠ 0 :=
  Complex.exp_ne_zero _
def etaMultiplier (M : SL(2, ℤ)) : ℂ :=
  Complex.exp (π * I / 12 * ((rademacherInvariant M : ℚ) : ℂ))
theorem etaMultiplier_sq_of_trace_pos {M : SL(2, ℤ)} (htr : 0 < M 0 0 + M 1 1) :
    etaMultiplier M ^ 2 = etaMultiplierSq M := by
  rw [etaMultiplierSq_eq_of_trace_pos htr]
  unfold etaMultiplier
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem etaMultiplier_ne_zero (M : SL(2, ℤ)) : etaMultiplier M ≠ 0 :=
  Complex.exp_ne_zero _
theorem starRingEnd_etaMultiplier (M : SL(2, ℤ)) :
    starRingEnd ℂ (etaMultiplier M) = (etaMultiplier M)⁻¹ := by
  rw [etaMultiplier, ← Complex.exp_conj, ← Complex.exp_neg]
  simp only [map_mul, map_div₀, map_ofNat, conj_ofReal, conj_I, map_ratCast]
  ring_nf
def thetaCharacterExponent (r : Fin 2 → ℚ) (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℚ :=
  (((M 1 0 : ℚ) - M 1 1 + 1) * r 0 + (-(M 0 0 : ℚ) + M 0 1 + 1) * r 1
      - (M 1 0 : ℚ) * M 1 1 * r 0 ^ 2 + 2 * ((M 0 0 : ℚ) - 1) * M 1 1 * r 0 * r 1
      - ((M 0 0 : ℚ) - 2) * M 0 1 * r 1 ^ 2) / 2
def thetaCharacter (r : Fin 2 → ℚ) (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ :=
  Complex.exp (2 * π * I * (thetaCharacterExponent r M : ℂ))
theorem norm_map_thetaCharacter (g : ComplexGaloisAutomorphism) (r : Fin 2 → ℚ)
    (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ‖g (thetaCharacter r M)‖ = 1 :=
  norm_map_exp_two_pi_I_ratCast g _
theorem thetaCharacter_ne_zero (r : Fin 2 → ℚ) (M : (Matrix (Fin 2) (Fin 2) ℤ)) :
    thetaCharacter r M ≠ 0 :=
  Complex.exp_ne_zero _
private theorem thetaCharacterNumerator_even (a b c d k₁ k₂ : ℤ)
    (hdet : a * d - b * c = 1) :
    Even (c * d * k₁ ^ 2 - 2 * b * c * k₁ * k₂ + a * b * k₂ ^ 2
      - (d - 1 - c) * k₁ - (a - 1 - b) * k₂) := by
  rw [even_iff_two_dvd]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have hdetmod : (a : ZMod 2) * d - b * c = 1 := by
    rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, hdet]
    norm_num
  have hmod : ∀ a b c d k₁ k₂ : ZMod 2, a * d - b * c = 1 →
      c * d * k₁ ^ 2 - 2 * b * c * k₁ * k₂ + a * b * k₂ ^ 2 -
        (d - 1 - c) * k₁ - (a - 1 - b) * k₂ = 0 := by decide
  push_cast
  exact hmod _ _ _ _ _ _ hdetmod
private theorem thetaCharacterExponent_eq_sub_correction {r : Fin 2 → ℚ}
    {M : (Matrix (Fin 2) (Fin 2) ℤ)} {k₁ k₂ : ℤ}
    (hdet : (M 0 0 : ℚ) * M 1 1 - M 0 1 * M 1 0 = 1)
    (hk₁ : ((M 0 0 : ℚ) - 1) * r 0 + (M 0 1 : ℚ) * r 1 = k₁)
    (hk₂ : (M 1 0 : ℚ) * r 0 + ((M 1 1 : ℚ) - 1) * r 1 = k₂) :
    thetaCharacterExponent r M =
      ((k₁ : ℚ) + k₂ + k₁ * k₂ + k₁ * r 1 - k₂ * r 0) / 2 -
        ((M 1 0 * M 1 1 * k₁ ^ 2 - 2 * M 0 1 * M 1 0 * k₁ * k₂
          + M 0 0 * M 0 1 * k₂ ^ 2 - (M 1 1 - 1 - M 1 0) * k₁
          - (M 0 0 - 1 - M 0 1) * k₂ : ℤ) : ℚ) / 2 := by
  unfold thetaCharacterExponent
  push_cast
  linear_combination
    -(-M 0 1 * k₂ * r 1 + M 0 1 * r 1 ^ 2 - M 1 0 * k₁ * r 0
      + M 1 0 * r 0 ^ 2 - r 0 * r 1 + r 0 + r 1) / 2 * hdet +
    -(M 0 1 * M 1 0 ^ 2 * r 0 + M 0 1 * M 1 0 * M 1 1 * r 1
      - 2 * M 0 1 * M 1 0 * k₂ + M 1 0 * M 1 1 * k₁
      - M 1 0 * M 1 1 * r 0 + M 1 0 * r 0 + M 1 0 - M 1 1 - k₂ - r 1) / 2 * hk₁ +
    (M 0 0 * M 0 1 * M 1 0 * r 0 - M 0 0 * M 0 1 * k₂
      + M 0 0 * M 0 1 * r 1 + M 0 0 * r 0 + M 0 0
      + M 0 1 ^ 2 * M 1 0 * r 1 - 2 * M 0 1 * M 1 0 * r 0
      - M 0 1 - 2 * r 0) / 2 * hk₂
theorem thetaCharacterExponent_eq_add_intCast {r : Fin 2 → ℚ} (M : SL(2, ℤ)) {k₁ k₂ : ℤ}
    (hk₁ : ((M 0 0 : ℚ) - 1) * r 0 + (M 0 1 : ℚ) * r 1 = k₁)
    (hk₂ : (M 1 0 : ℚ) * r 0 + ((M 1 1 : ℚ) - 1) * r 1 = k₂) :
    ∃ j : ℤ, thetaCharacterExponent r M =
      ((k₁ : ℚ) + k₂ + k₁ * k₂ + k₁ * r 1 - k₂ * r 0) / 2 + j := by
  have hdetInt := det_fin_two_cast_eq_one (R := ℤ) M
  have hdet' := det_fin_two_cast_eq_one (R := ℚ) M
  let N : ℤ := M 1 0 * M 1 1 * k₁ ^ 2 - 2 * M 0 1 * M 1 0 * k₁ * k₂
    + M 0 0 * M 0 1 * k₂ ^ 2 - (M 1 1 - 1 - M 1 0) * k₁
    - (M 0 0 - 1 - M 0 1) * k₂
  have hEven : Even N := thetaCharacterNumerator_even _ _ _ _ _ _ hdetInt
  obtain ⟨n, hn⟩ := hEven
  have hN : N = 2 * n := by linear_combination hn
  refine ⟨-n, ?_⟩
  have hpoly : thetaCharacterExponent r M =
      ((k₁ : ℚ) + k₂ + k₁ * k₂ + k₁ * r 1 - k₂ * r 0) / 2 - (N : ℚ) / 2 := by
    simpa only [N] using thetaCharacterExponent_eq_sub_correction hdet' hk₁ hk₂
  rw [hpoly, hN]
  push_cast
  ring
theorem thetaCharacter_eq_exp {r : Fin 2 → ℚ} (M : SL(2, ℤ)) {k₁ k₂ : ℤ}
    (hk₁ : ((M 0 0 : ℚ) - 1) * r 0 + (M 0 1 : ℚ) * r 1 = k₁)
    (hk₂ : (M 1 0 : ℚ) * r 0 + ((M 1 1 : ℚ) - 1) * r 1 = k₂) :
    thetaCharacter r M =
      Complex.exp (2 * π * I *
        ((((k₁ : ℚ) + k₂ + k₁ * k₂ + k₁ * r 1 - k₂ * r 0) / 2 : ℚ) : ℂ)) := by
  obtain ⟨j, hj⟩ := thetaCharacterExponent_eq_add_intCast M hk₁ hk₂
  unfold thetaCharacter
  rw [hj]
  apply exp_two_pi_I_eq_of_sub_intCast _ _ j
  push_cast
  ring
theorem exists_thetaCharacter_witnesses {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) :
    ∃ k₁ k₂ : ℤ,
      ((M 0 0 : ℚ) - 1) * r 0 + (M 0 1 : ℚ) * r 1 = k₁ ∧
      (M 1 0 : ℚ) * r 0 + ((M 1 1 : ℚ) - 1) * r 1 = k₂ := by
  obtain ⟨k₁, h₁⟩ := ratVecAction_sub_intVec_of_mem_gammaSubgroup hM 0
  obtain ⟨k₂, h₂⟩ := ratVecAction_sub_intVec_of_mem_gammaSubgroup hM 1
  refine ⟨k₁, k₂, ?_, ?_⟩ <;>
    simp only [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply] at h₁ h₂ <;>
    linarith
private theorem thetaPhase_add_int (q : ℚ) (n : ℤ) :
    Complex.exp (2 * π * I * (((q + n : ℚ) : ℂ))) =
      Complex.exp (2 * π * I * (q : ℂ)) := by
  exact exp_two_pi_I_eq_of_sub_intCast _ _ n (by push_cast; ring)
private theorem thetaPhase_even {n : ℤ} (hn : Even n) :
    Complex.exp (2 * π * I * (((n : ℚ) / 2 : ℚ) : ℂ)) = 1 := by
  obtain ⟨j, rfl⟩ := hn
  calc
    _ = Complex.exp (2 * π * I * (0 : ℂ)) :=
      exp_two_pi_I_eq_of_sub_intCast _ _ j (by push_cast; ring)
    _ = 1 := by simp
private theorem thetaPhase_add (q t : ℚ) :
    Complex.exp (2 * π * I * (((q + t : ℚ) : ℂ))) =
      Complex.exp (2 * π * I * (q : ℂ)) *
        Complex.exp (2 * π * I * (t : ℂ)) := by
  rw [show 2 * (π : ℂ) * I * (((q + t : ℚ) : ℂ)) =
      2 * π * I * (q : ℂ) + 2 * π * I * (t : ℂ) by push_cast; ring,
    Complex.exp_add]
private theorem thetaCharacter_cross_term {r s : Fin 2 → ℚ} (M : SL(2, ℤ))
    {k₁ k₂ l₁ l₂ : ℤ}
    (hk₁ : ((M 0 0 : ℚ) - 1) * r 0 + (M 0 1 : ℚ) * r 1 = k₁)
    (hk₂ : (M 1 0 : ℚ) * r 0 + ((M 1 1 : ℚ) - 1) * r 1 = k₂)
    (hl₁ : ((M 0 0 : ℚ) - 1) * s 0 + (M 0 1 : ℚ) * s 1 = l₁)
    (hl₂ : (M 1 0 : ℚ) * s 0 + ((M 1 1 : ℚ) - 1) * s 1 = l₂) :
    (l₁ : ℚ) * r 1 - l₂ * r 0 - k₁ * s 1 + k₂ * s 0 =
      (k₁ : ℚ) * l₂ - k₂ * l₁ := by
  have hdet := det_fin_two_cast_eq_one (R := ℚ) M
  rw [← hk₁, ← hk₂, ← hl₁, ← hl₂]
  linear_combination -(r 0 * s 1 - r 1 * s 0) * hdet
private theorem thetaCharacter_add_exponent {r s : Fin 2 → ℚ} (M : SL(2, ℤ))
    {k₁ k₂ l₁ l₂ : ℤ}
    (hk₁ : ((M 0 0 : ℚ) - 1) * r 0 + (M 0 1 : ℚ) * r 1 = k₁)
    (hk₂ : (M 1 0 : ℚ) * r 0 + ((M 1 1 : ℚ) - 1) * r 1 = k₂)
    (hl₁ : ((M 0 0 : ℚ) - 1) * s 0 + (M 0 1 : ℚ) * s 1 = l₁)
    (hl₂ : (M 1 0 : ℚ) * s 0 + ((M 1 1 : ℚ) - 1) * s 1 = l₂) :
    (((k₁ + l₁ : ℤ) : ℚ) + (k₂ + l₂ : ℤ) +
      (k₁ + l₁ : ℤ) * (k₂ + l₂ : ℤ) + (k₁ + l₁ : ℤ) * (r + s) 1 -
      (k₂ + l₂ : ℤ) * (r + s) 0) / 2 =
      ((k₁ : ℚ) + k₂ + k₁ * k₂ + k₁ * r 1 - k₂ * r 0) / 2 +
      ((l₁ : ℚ) + l₂ + l₁ * l₂ + l₁ * s 1 - l₂ * s 0) / 2 +
      ((k₁ : ℚ) * s 1 - k₂ * s 0) + (k₁ * l₂ : ℤ) := by
  have hcross := thetaCharacter_cross_term M hk₁ hk₂ hl₁ hl₂
  simp only [Pi.add_apply]
  push_cast
  linear_combination hcross / 2
private theorem thetaCharacter_integral_numerator_even (a b c d m n k₁ k₂ : ℤ)
    (hdet : a * d - b * c = 1)
    (hk₁ : (a - 1) * m + b * n = k₁)
    (hk₂ : c * m + (d - 1) * n = k₂) :
    Even (k₁ + k₂ + k₁ * k₂ + k₁ * n - k₂ * m) := by
  rw [← hk₁, ← hk₂]
  rw [even_iff_two_dvd]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have hdetmod : (a : ZMod 2) * d - b * c = 1 := by
    rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, hdet]
    norm_num
  have hmod : ∀ a b c d m n : ZMod 2, a * d - b * c = 1 →
      ((a - 1) * m + b * n) + (c * m + (d - 1) * n) +
        ((a - 1) * m + b * n) * (c * m + (d - 1) * n) +
        ((a - 1) * m + b * n) * n - (c * m + (d - 1) * n) * m = 0 := by decide
  push_cast
  exact hmod _ _ _ _ _ _ hdetmod
theorem thetaCharacter_of_isIntegralIndex {r : Fin 2 → ℚ} (M : SL(2, ℤ))
    (hr : IsIntegralIndex r) : thetaCharacter r (M : (Matrix (Fin 2) (Fin 2) ℤ)) = 1 := by
  obtain ⟨m, hm⟩ := hr 0
  obtain ⟨n, hn⟩ := hr 1
  let k₁ : ℤ := (M 0 0 - 1) * m + M 0 1 * n
  let k₂ : ℤ := M 1 0 * m + (M 1 1 - 1) * n
  have hk₁ : ((M 0 0 : ℚ) - 1) * r 0 + (M 0 1 : ℚ) * r 1 = k₁ := by
    rw [hm, hn]
    dsimp [k₁]
    push_cast
    ring
  have hk₂ : (M 1 0 : ℚ) * r 0 + ((M 1 1 : ℚ) - 1) * r 1 = k₂ := by
    rw [hm, hn]
    dsimp [k₂]
    push_cast
    ring
  have hdet := det_fin_two_cast_eq_one (R := ℤ) M
  have hz : Even (k₁ + k₂ + k₁ * k₂ + k₁ * n - k₂ * m) :=
    thetaCharacter_integral_numerator_even _ _ _ _ _ _ _ _ hdet rfl rfl
  rw [thetaCharacter_eq_exp M hk₁ hk₂]
  have hexp : (((k₁ : ℚ) + k₂ + k₁ * k₂ + k₁ * r 1 - k₂ * r 0) / 2 : ℚ) =
      (((k₁ + k₂ + k₁ * k₂ + k₁ * n - k₂ * m : ℤ) : ℚ) / 2) := by
    rw [hm, hn]
    push_cast
    ring
  rw [hexp]
  exact thetaPhase_even hz
theorem thetaCharacter_add {r s : Fin 2 → ℚ} (M : SL(2, ℤ)) {k₁ k₂ : ℤ}
    (hk₁ : ((M 0 0 : ℚ) - 1) * r 0 + (M 0 1 : ℚ) * r 1 = k₁)
    (hk₂ : (M 1 0 : ℚ) * r 0 + ((M 1 1 : ℚ) - 1) * r 1 = k₂)
    (hs : M ∈ gammaSubgroup s) :
    thetaCharacter (r + s) (M : (Matrix (Fin 2) (Fin 2) ℤ)) =
      thetaCharacter r (M : (Matrix (Fin 2) (Fin 2) ℤ)) * thetaCharacter s (M : (Matrix (Fin 2) (Fin 2) ℤ)) *
        Complex.exp (2 * π * I * (((k₁ : ℚ) * s 1 - (k₂ : ℚ) * s 0 : ℚ) : ℂ)) := by
  obtain ⟨l₁, l₂, hl₁, hl₂⟩ := exists_thetaCharacter_witnesses hs
  have hsum₁ : ((M 0 0 : ℚ) - 1) * (r + s) 0 + (M 0 1 : ℚ) * (r + s) 1 =
      (k₁ + l₁ : ℤ) := by
    simp only [Pi.add_apply]
    push_cast
    linear_combination hk₁ + hl₁
  have hsum₂ : (M 1 0 : ℚ) * (r + s) 0 + ((M 1 1 : ℚ) - 1) * (r + s) 1 =
      (k₂ + l₂ : ℤ) := by
    simp only [Pi.add_apply]
    push_cast
    linear_combination hk₂ + hl₂
  rw [thetaCharacter_eq_exp M hsum₁ hsum₂, thetaCharacter_eq_exp M hk₁ hk₂,
    thetaCharacter_eq_exp M hl₁ hl₂]
  rw [thetaCharacter_add_exponent M hk₁ hk₂ hl₁ hl₂]
  rw [thetaPhase_add_int, thetaPhase_add, thetaPhase_add]
theorem thetaCharacter_add_of_isIntegralIndex {r e : Fin 2 → ℚ} (M : SL(2, ℤ))
    (hM : M ∈ gammaSubgroup r) (he : IsIntegralIndex e) :
    thetaCharacter (r + e) (M : (Matrix (Fin 2) (Fin 2) ℤ)) = thetaCharacter r (M : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  obtain ⟨k₁, k₂, hk₁, hk₂⟩ := exists_thetaCharacter_witnesses hM
  obtain ⟨m, hm⟩ := he 0
  obtain ⟨n, hn⟩ := he 1
  have heM : M ∈ gammaSubgroup e :=
    mem_gammaSubgroup_of_isIntegralIndex
      (isIntegralIndex_sub (isIntegralIndex_ratVecAction M he) he)
  have hphase : Complex.exp (2 * π * I *
      (((k₁ : ℚ) * e 1 - (k₂ : ℚ) * e 0 : ℚ) : ℂ)) = 1 := by
    rw [hm, hn]
    calc
      _ = Complex.exp (2 * π * I * (0 : ℂ)) :=
        exp_two_pi_I_eq_of_sub_intCast _ _ (k₁ * n - k₂ * m) (by push_cast; ring)
      _ = 1 := by simp
  rw [thetaCharacter_add M hk₁ hk₂ heM, thetaCharacter_of_isIntegralIndex M he,
    mul_one, hphase, mul_one]
theorem thetaCharacter_neg {r : Fin 2 → ℚ} (M : SL(2, ℤ)) (hr : M ∈ gammaSubgroup r) :
    thetaCharacter (-r) (M : (Matrix (Fin 2) (Fin 2) ℤ)) = thetaCharacter r (M : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  obtain ⟨k₁, k₂, hk₁, hk₂⟩ := exists_thetaCharacter_witnesses hr
  have hn₁ : ((M 0 0 : ℚ) - 1) * (-r) 0 + (M 0 1 : ℚ) * (-r) 1 = (-k₁ : ℤ) := by
    simp only [Pi.neg_apply, Int.cast_neg]
    linear_combination -hk₁
  have hn₂ : (M 1 0 : ℚ) * (-r) 0 + ((M 1 1 : ℚ) - 1) * (-r) 1 = (-k₂ : ℤ) := by
    simp only [Pi.neg_apply, Int.cast_neg]
    linear_combination -hk₂
  rw [thetaCharacter_eq_exp M hn₁ hn₂, thetaCharacter_eq_exp M hk₁ hk₂]
  have hq : ((((-k₁ : ℤ) : ℚ) + (-k₂ : ℤ) + (-k₁ : ℤ) * (-k₂ : ℤ) +
      (-k₁ : ℤ) * (-r) 1 - (-k₂ : ℤ) * (-r) 0) / 2 : ℚ) =
      (((k₁ : ℚ) + k₂ + k₁ * k₂ + k₁ * r 1 - k₂ * r 0) / 2 : ℚ) +
        (-(k₁ + k₂) : ℤ) := by
    simp only [Pi.neg_apply]
    push_cast
    ring
  rw [hq, thetaPhase_add_int]
def thetaBicharacter (r s : Fin 2 → ℚ) (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ :=
  thetaCharacter (r + s) M / (thetaCharacter r M * thetaCharacter s M)
theorem thetaBicharacter_eq_exp {r s : Fin 2 → ℚ} (M : SL(2, ℤ)) {k₁ k₂ : ℤ}
    (hk₁ : ((M 0 0 : ℚ) - 1) * r 0 + (M 0 1 : ℚ) * r 1 = k₁)
    (hk₂ : (M 1 0 : ℚ) * r 0 + ((M 1 1 : ℚ) - 1) * r 1 = k₂)
    (hs : M ∈ gammaSubgroup s) :
    thetaBicharacter r s (M : (Matrix (Fin 2) (Fin 2) ℤ)) =
      Complex.exp (2 * π * I * (((k₁ : ℚ) * s 1 - (k₂ : ℚ) * s 0 : ℚ) : ℂ)) := by
  rw [thetaBicharacter, thetaCharacter_add M hk₁ hk₂ hs]
  exact mul_div_cancel_left₀ _
    (mul_ne_zero (thetaCharacter_ne_zero _ _) (thetaCharacter_ne_zero _ _))
theorem thetaBicharacter_comm (r s : Fin 2 → ℚ) (M : (Matrix (Fin 2) (Fin 2) ℤ)) :
    thetaBicharacter r s M = thetaBicharacter s r M := by
  simp only [thetaBicharacter, add_comm r s, mul_comm]
theorem thetaBicharacter_zero_left (s : Fin 2 → ℚ) (M : SL(2, ℤ)) :
    thetaBicharacter 0 s (M : (Matrix (Fin 2) (Fin 2) ℤ)) = 1 := by
  simp [thetaBicharacter, thetaCharacter_of_isIntegralIndex M
    (show IsIntegralIndex (0 : Fin 2 → ℚ) from by
      intro i
      exact ⟨0, by simp⟩), thetaCharacter_ne_zero]
theorem thetaBicharacter_add_left {r r' s : Fin 2 → ℚ} (M : SL(2, ℤ))
    (hr : M ∈ gammaSubgroup r) (hr' : M ∈ gammaSubgroup r') (hs : M ∈ gammaSubgroup s) :
    thetaBicharacter (r + r') s (M : (Matrix (Fin 2) (Fin 2) ℤ)) =
      thetaBicharacter r s (M : (Matrix (Fin 2) (Fin 2) ℤ)) * thetaBicharacter r' s (M : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  obtain ⟨k₁, k₂, hk₁, hk₂⟩ := exists_thetaCharacter_witnesses hr
  obtain ⟨l₁, l₂, hl₁, hl₂⟩ := exists_thetaCharacter_witnesses hr'
  have hsum₁ : ((M 0 0 : ℚ) - 1) * (r + r') 0 + (M 0 1 : ℚ) * (r + r') 1 =
      (k₁ + l₁ : ℤ) := by
    simp only [Pi.add_apply]
    push_cast
    linear_combination hk₁ + hl₁
  have hsum₂ : (M 1 0 : ℚ) * (r + r') 0 + ((M 1 1 : ℚ) - 1) * (r + r') 1 =
      (k₂ + l₂ : ℤ) := by
    simp only [Pi.add_apply]
    push_cast
    linear_combination hk₂ + hl₂
  rw [thetaBicharacter_eq_exp M hsum₁ hsum₂ hs,
    thetaBicharacter_eq_exp M hk₁ hk₂ hs,
    thetaBicharacter_eq_exp M hl₁ hl₂ hs]
  have hq : ((k₁ + l₁ : ℤ) : ℚ) * s 1 - ((k₂ + l₂ : ℤ) : ℚ) * s 0 =
      ((k₁ : ℚ) * s 1 - k₂ * s 0) + ((l₁ : ℚ) * s 1 - l₂ * s 0) := by
    push_cast
    ring
  rw [hq, thetaPhase_add]
theorem thetaBicharacter_add_of_isIntegralIndex_left {r e s : Fin 2 → ℚ} (M : SL(2, ℤ))
    (hr : M ∈ gammaSubgroup r) (hs : M ∈ gammaSubgroup s) (he : IsIntegralIndex e) :
    thetaBicharacter (r + e) s (M : (Matrix (Fin 2) (Fin 2) ℤ)) = thetaBicharacter r s (M : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  have heM : M ∈ gammaSubgroup e :=
    mem_gammaSubgroup_of_isIntegralIndex
      (isIntegralIndex_sub (isIntegralIndex_ratVecAction M he) he)
  have hzero : thetaBicharacter e s (M : (Matrix (Fin 2) (Fin 2) ℤ)) = 1 := by
    unfold thetaBicharacter
    rw [show e + s = s + e by abel, thetaCharacter_add_of_isIntegralIndex M hs he,
      thetaCharacter_of_isIntegralIndex M he, one_mul]
    exact div_self (thetaCharacter_ne_zero s M)
  rw [thetaBicharacter_add_left M hr heM hs, hzero, mul_one]
private theorem thetaBicharacter_eq_exp_diff {r s : Fin 2 → ℚ} (M : SL(2, ℤ))
    (hr : M ∈ gammaSubgroup r) (hs : M ∈ gammaSubgroup s) :
    thetaBicharacter r s M =
      Complex.exp (2 * Real.pi * I *
        ((((ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r - r) 0) * s 1 -
          ((ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r - r) 1) * s 0 : ℚ) : ℂ)) := by
  obtain ⟨k₀, k₁, hk₀, hk₁⟩ := exists_thetaCharacter_witnesses hr
  rw [thetaBicharacter_eq_exp M hk₀ hk₁ hs]
  have h₀ : (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r - r) 0 = (k₀ : ℚ) := by
    simp only [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Pi.sub_apply]
    linear_combination hk₀
  have h₁ : (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r - r) 1 = (k₁ : ℚ) := by
    simp only [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Pi.sub_apply]
    linear_combination hk₁
  rw [h₀, h₁]
private theorem symplectic_ratVecAction (R : SL(2, ℤ)) (k s : Fin 2 → ℚ) :
    (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) k) 0 * (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) s) 1 -
      (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) k) 1 * (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) s) 0 =
        k 0 * s 1 - k 1 * s 0 := by
  have hdet := det_fin_two_cast_eq_one (R := ℚ) R
  simp only [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.map_apply]
  linear_combination (k 0 * s 1 - k 1 * s 0) * hdet
theorem thetaBicharacter_conj {r s : Fin 2 → ℚ} (A R : SL(2, ℤ))
    (hr : A ∈ gammaSubgroup r) (hs : A ∈ gammaSubgroup s) :
    thetaBicharacter (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r)
      (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) s) (R * A * R⁻¹ : SL(2, ℤ)) =
        thetaBicharacter r s A := by
  let B : SL(2, ℤ) := R * A * R⁻¹
  have hconj : (B : (Matrix (Fin 2) (Fin 2) ℤ)) * (R : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (R : (Matrix (Fin 2) (Fin 2) ℤ)) * (A : (Matrix (Fin 2) (Fin 2) ℤ)) := by
    exact congrArg (fun M : SL(2, ℤ) => (M : (Matrix (Fin 2) (Fin 2) ℤ)))
      (show B * R = R * A by simp [B, mul_assoc])
  have hrB : B ∈ gammaSubgroup (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) :=
    mem_gammaSubgroup_ratVecAction_of_mul_eq hr hconj
  have hsB : B ∈ gammaSubgroup (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) s) :=
    mem_gammaSubgroup_ratVecAction_of_mul_eq hs hconj
  rw [thetaBicharacter_eq_exp_diff B hrB hsB,
    thetaBicharacter_eq_exp_diff A hr hs]
  have hk : ratVecAction (B : (Matrix (Fin 2) (Fin 2) ℤ)) (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) -
      ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r =
        ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) (ratVecAction (A : (Matrix (Fin 2) (Fin 2) ℤ)) r - r) := by
    calc
      _ = ratVecAction ((B : (Matrix (Fin 2) (Fin 2) ℤ)) * (R : (Matrix (Fin 2) (Fin 2) ℤ))) r -
          ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r := by rw [ratVecAction_mul]
      _ = ratVecAction ((R : (Matrix (Fin 2) (Fin 2) ℤ)) * (A : (Matrix (Fin 2) (Fin 2) ℤ))) r -
          ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r := by rw [hconj]
      _ = _ := by rw [ratVecAction_mul, ratVecAction_sub]
  rw [hk, symplectic_ratVecAction]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def zmodCharacteristic (N : ℕ) (m : Fin 2 → ZMod N) : Fin 2 → ℚ :=
  fun i => ((m i).val : ℚ) / N
@[simp]
theorem zmodCharacteristic_zero (N : ℕ) : zmodCharacteristic N 0 = 0 := by
  ext i
  simp [zmodCharacteristic]
theorem exists_div_sub_div_eq_intCast_iff (N : ℕ) [NeZero N] (a b : ℤ) :
    (∃ t : ℤ, (a : ℚ) / N - (b : ℚ) / N = t) ↔
      (a : ZMod N) = (b : ZMod N) := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]
  simp_rw [← sub_div, div_eq_iff hn, dvd_iff_exists_eq_mul_left]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by exact_mod_cast ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by exact_mod_cast ht⟩
theorem isIntegralIndex_zmodCharacteristic_add_sub (N : ℕ) [NeZero N] (m m' : Fin 2 → ZMod N) :
    IsIntegralIndex
      (zmodCharacteristic N (m + m') - (zmodCharacteristic N m + zmodCharacteristic N m')) := by
  intro i
  have hc : (((m + m') i).val : ZMod N) =
      ((m i).val : ZMod N) + ((m' i).val : ZMod N) := by
    simp only [Pi.add_apply, ZMod.natCast_zmod_val]
  obtain ⟨t, ht⟩ := (exists_div_sub_div_eq_intCast_iff N
    (((m + m') i).val : ℤ) (((m i).val : ℤ) + (m' i).val)).mpr (by
      simpa only [Int.cast_add, Int.cast_natCast] using hc)
  exact ⟨t, by simpa [zmodCharacteristic, Pi.sub_apply, Pi.add_apply,
    Int.cast_add, Nat.cast_add, add_div] using ht⟩
theorem isIntegralIndex_zmodCharacteristic_neg_add (N : ℕ) [NeZero N] (m : Fin 2 → ZMod N) :
    IsIntegralIndex (zmodCharacteristic N (-m) + zmodCharacteristic N m) := by
  intro i
  have hc : (((-m) i).val : ZMod N) = -((m i).val : ZMod N) := by
    simp only [Pi.neg_apply, ZMod.natCast_zmod_val]
  obtain ⟨t, ht⟩ := (exists_div_sub_div_eq_intCast_iff N
    (((-m) i).val : ℤ) (-((m i).val : ℤ))).mpr (by
      simpa only [Int.cast_neg, Int.cast_natCast] using hc)
  exact ⟨t, by simpa [zmodCharacteristic, Pi.add_apply, neg_div, sub_neg_eq_add] using ht⟩
theorem isIntegralIndex_zmodCharacteristic_intCast_sub (N : ℕ) [NeZero N] (k : Fin 2 → ℤ) :
    IsIntegralIndex
      (zmodCharacteristic N (fun i => (k i : ZMod N)) - fun i => (k i : ℚ) / N) := by
  intro i
  have hc : (((k i : ZMod N).val : ℤ) : ZMod N) = (k i : ZMod N) := by
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨t, ht⟩ := (exists_div_sub_div_eq_intCast_iff N
    (((k i : ZMod N).val : ℤ)) (k i)).mpr hc
  exact ⟨t, by simpa [zmodCharacteristic, Pi.sub_apply] using ht⟩
theorem eq_of_isIntegralIndex_zmodCharacteristic_sub (N : ℕ) [NeZero N] {m m' : Fin 2 → ZMod N}
    (h : IsIntegralIndex (zmodCharacteristic N m' - zmodCharacteristic N m)) : m' = m := by
  funext i
  obtain ⟨t, ht⟩ := h i
  have hc := (exists_div_sub_div_eq_intCast_iff N
    (((m' i).val : ℤ)) (((m i).val : ℤ))).mp (by
      exact ⟨t, by simpa [zmodCharacteristic, Pi.sub_apply] using ht⟩)
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hc
theorem isIntegralIndex_zmodCharacteristic_iff (N : ℕ) [NeZero N] (m : Fin 2 → ZMod N) :
    IsIntegralIndex (zmodCharacteristic N m) ↔ m = 0 := by
  constructor
  · intro h
    apply eq_of_isIntegralIndex_zmodCharacteristic_sub N
    simpa using h
  · intro h
    rw [h, zmodCharacteristic_zero]
    intro i
    exact ⟨0, rfl⟩
private theorem mulVec_residue_lift (A : (Matrix (Fin 2) (Fin 2) ℤ)) (N : ℕ) [NeZero N]
    (m : Fin 2 → ZMod N) (i : Fin 2) :
    ((A i 0 * (m 0).val + A i 1 * (m 1).val : ℤ) : ZMod N) =
        (A.map (Int.castRingHom (ZMod N))).mulVec m i ∧
      ((A i 0 * (m 0).val + A i 1 * (m 1).val : ℤ) : ℚ) / N =
        ∑ j, (A i j : ℚ) * zmodCharacteristic N m j := by
  constructor
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  · simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Fin.sum_univ_two, zmodCharacteristic]
    ring
theorem isIntegralIndex_zmodCharacteristic_mulVec_sub (N : ℕ) [NeZero N] (M : (Matrix (Fin 2) (Fin 2) ℤ))
    (m : Fin 2 → ZMod N) :
    IsIntegralIndex
      (zmodCharacteristic N ((M.map (Int.castRingHom (ZMod N))).mulVec m) -
        ratVecAction M (zmodCharacteristic N m)) := by
  intro i
  let a : ℤ := M i 0 * (m 0).val + M i 1 * (m 1).val
  obtain ⟨hc, hq'⟩ := mulVec_residue_lift M N m i
  have hq : (a : ℚ) / N = ratVecAction M (zmodCharacteristic N m) i := by
    simpa only [a, ratVecAction, Matrix.mulVec, dotProduct, Matrix.map_apply] using hq'
  obtain ⟨t, ht⟩ := (exists_div_sub_div_eq_intCast_iff N
    (((Matrix.mulVec (M.map (Int.castRingHom (ZMod N))) m i).val : ℤ)) a).mpr (by
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hc.symm)
  exact ⟨t, by simpa [zmodCharacteristic, Pi.sub_apply, hq] using ht⟩
def fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) (N : ℕ) : AddSubgroup (Fin 2 → ZMod N) :=
  (LinearMap.ker (Matrix.mulVecLin ((M - 1).map (Int.castRingHom (ZMod N))))).toAddSubgroup
theorem mem_fixedCharacteristics_iff_mulVec (M : (Matrix (Fin 2) (Fin 2) ℤ)) (N : ℕ) (m : Fin 2 → ZMod N) :
    m ∈ fixedCharacteristics M N ↔
      Matrix.mulVec ((M - 1).map (Int.castRingHom (ZMod N))) m = 0 := by
  simp only [fixedCharacteristics, Submodule.mem_toAddSubgroup, LinearMap.mem_ker,
    Matrix.mulVecLin_apply]
def fixedCharacteristics_congrModulus (M : (Matrix (Fin 2) (Fin 2) ℤ)) {N N' : ℕ} (h : N = N') :
    fixedCharacteristics M N ≃+ fixedCharacteristics M N' := by
  cases h
  exact AddEquiv.refl _
theorem fixedCharacteristics_congrModulus_apply (M : (Matrix (Fin 2) (Fin 2) ℤ)) {N N' : ℕ}
    (h : N = N') (x : fixedCharacteristics M N) :
    ((fixedCharacteristics_congrModulus M h x : fixedCharacteristics M N') : Fin 2 → ZMod N') =
      fun i => ZMod.ringEquivCongr h ((x : Fin 2 → ZMod N) i) := by
  cases h
  simp [fixedCharacteristics_congrModulus]
theorem mulVec_row_eq_zero_iff_integral (A : (Matrix (Fin 2) (Fin 2) ℤ)) (N : ℕ) [NeZero N]
    (m : Fin 2 → ZMod N) (i : Fin 2) :
    Matrix.mulVec (A.map (Int.castRingHom (ZMod N))) m i = 0 ↔
      ∃ t : ℤ, ∑ j, (A i j : ℚ) * zmodCharacteristic N m j = (t : ℚ) := by
  let a : ℤ := A i 0 * (m 0).val + A i 1 * (m 1).val
  obtain ⟨hc, hq⟩ := mulVec_residue_lift A N m i
  rw [← hc, ← hq]
  constructor
  · intro h
    change ((a : ℤ) : ZMod N) = 0 at h
    obtain ⟨t, ht⟩ := (exists_div_sub_div_eq_intCast_iff N a 0).mpr
      (by simpa only [Int.cast_zero] using h)
    exact ⟨t, by simpa only [Int.cast_zero, Nat.cast_zero, zero_div, sub_zero] using ht⟩
  · rintro ⟨t, ht⟩
    change ((a : ℤ) : ZMod N) = 0
    simpa only [Int.cast_zero] using (exists_div_sub_div_eq_intCast_iff N a 0).mp
      ⟨t, by simpa only [Int.cast_zero, Nat.cast_zero, zero_div, sub_zero] using ht⟩
theorem mem_fixedCharacteristics_iff (M : SL(2, ℤ)) (N : ℕ) [NeZero N] (m : Fin 2 → ZMod N) :
    m ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N ↔ M ∈ gammaSubgroup (zmodCharacteristic N m) := by
  rw [mem_fixedCharacteristics_iff_mulVec]
  constructor
  · intro h i
    have hi := congrFun h i
    obtain ⟨t, ht⟩ :=
      (mulVec_row_eq_zero_iff_integral ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1) N m i).mp hi
    refine ⟨t, ?_⟩
    simpa [Matrix.sub_apply, Matrix.one_apply] using ht
  · intro h
    funext i
    obtain ⟨t, ht⟩ := h i
    apply (mulVec_row_eq_zero_iff_integral ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1) N m i).mpr
    exact ⟨t, by simpa [Matrix.sub_apply, Matrix.one_apply] using ht⟩
noncomputable instance fixedCharacteristics.instFintype (M : (Matrix (Fin 2) (Fin 2) ℤ)) (N : ℕ) [NeZero N] :
    Fintype (fixedCharacteristics M N) :=
  Fintype.ofFinite _
def fixedGaussian (M : SL(2, ℤ)) (N : ℕ) (x : Fin 2 → ZMod N) : ℂ :=
  thetaCharacter (zmodCharacteristic N x) M
def fixedBicharacter (M : SL(2, ℤ)) (N : ℕ) (x y : Fin 2 → ZMod N) : ℂ :=
  thetaBicharacter (zmodCharacteristic N x) (zmodCharacteristic N y) M
@[simp]
theorem fixedGaussian_zero (M : SL(2, ℤ)) (N : ℕ) : fixedGaussian M N 0 = 1 := by
  simp only [fixedGaussian, zmodCharacteristic_zero]
  exact thetaCharacter_of_isIntegralIndex M (by
    intro i
    exact ⟨0, by simp⟩)
theorem fixedGaussian_ne_zero (M : SL(2, ℤ)) (N : ℕ) (x : Fin 2 → ZMod N) :
    fixedGaussian M N x ≠ 0 :=
  thetaCharacter_ne_zero _ _
private theorem fixedCharacteristics_lift_add (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    {x y : Fin 2 → ZMod N}
    (hx : x ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N)
    (hy : y ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) :
    M ∈ gammaSubgroup (zmodCharacteristic N x + zmodCharacteristic N y) ∧
      IsIntegralIndex (zmodCharacteristic N (x + y) -
        (zmodCharacteristic N x + zmodCharacteristic N y)) := by
  have ht := (mem_fixedCharacteristics_iff M N _).mp (AddSubgroup.add_mem _ hx hy)
  have he := isIntegralIndex_zmodCharacteristic_add_sub N x y
  have hrev : IsIntegralIndex
      (zmodCharacteristic N x + zmodCharacteristic N y - zmodCharacteristic N (x + y)) := by
    simpa only [neg_sub] using (isIntegralIndex_neg_iff _).mpr he
  exact ⟨mem_gammaSubgroup_of_isIntegralIndex_sub hrev ht, he⟩
theorem fixedGaussian_add (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    {x y : Fin 2 → ZMod N}
    (hx : x ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N)
    (hy : y ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) :
    fixedGaussian M N (x + y) =
      fixedGaussian M N x * fixedGaussian M N y * fixedBicharacter M N x y := by
  let r := zmodCharacteristic N x
  let s := zmodCharacteristic N y
  let t := zmodCharacteristic N (x + y)
  obtain ⟨hrs, he⟩ := fixedCharacteristics_lift_add M N hx hy
  have hindex : (r + s) + (t - (r + s)) = t := by abel
  have hperiod := thetaCharacter_add_of_isIntegralIndex M hrs he
  rw [hindex] at hperiod
  change thetaCharacter t _ = thetaCharacter r _ * thetaCharacter s _ *
    thetaBicharacter r s _
  rw [hperiod]
  simp only [thetaBicharacter]
  exact (mul_div_cancel₀ _
    (mul_ne_zero (thetaCharacter_ne_zero _ _) (thetaCharacter_ne_zero _ _))).symm
theorem fixedGaussian_neg (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    {x : Fin 2 → ZMod N} (hx : x ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) :
    fixedGaussian M N (-x) = fixedGaussian M N x := by
  let r := zmodCharacteristic N x
  let s := zmodCharacteristic N (-x)
  have hr : M ∈ gammaSubgroup r := (mem_fixedCharacteristics_iff M N x).mp hx
  have he : IsIntegralIndex (s + r) := isIntegralIndex_zmodCharacteristic_neg_add N x
  have he' : IsIntegralIndex (s - -r) := by simpa only [sub_neg_eq_add] using he
  have hindex : -r + (s - -r) = s := by abel
  change thetaCharacter s _ = thetaCharacter r _
  rw [← hindex, thetaCharacter_add_of_isIntegralIndex M (neg_mem_gammaSubgroup hr) he',
    thetaCharacter_neg M hr]
theorem fixedBicharacter_comm (M : SL(2, ℤ)) (N : ℕ)
    (x y : Fin 2 → ZMod N) :
    fixedBicharacter M N x y = fixedBicharacter M N y x :=
  thetaBicharacter_comm _ _ _
@[simp]
theorem fixedBicharacter_zero_left (M : SL(2, ℤ)) (N : ℕ)
    (y : Fin 2 → ZMod N) : fixedBicharacter M N 0 y = 1 := by
  simp only [fixedBicharacter, zmodCharacteristic_zero]
  exact thetaBicharacter_zero_left _ M
theorem fixedBicharacter_add_left (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    {x x' y : Fin 2 → ZMod N}
    (hx : x ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N)
    (hx' : x' ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N)
    (hy : y ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) :
    fixedBicharacter M N (x + x') y =
      fixedBicharacter M N x y * fixedBicharacter M N x' y := by
  let r := zmodCharacteristic N x
  let r' := zmodCharacteristic N x'
  let s := zmodCharacteristic N y
  let t := zmodCharacteristic N (x + x')
  have hr : M ∈ gammaSubgroup r := (mem_fixedCharacteristics_iff M N _).mp hx
  have hr' : M ∈ gammaSubgroup r' := (mem_fixedCharacteristics_iff M N _).mp hx'
  have hs : M ∈ gammaSubgroup s := (mem_fixedCharacteristics_iff M N _).mp hy
  obtain ⟨hrr', he⟩ := fixedCharacteristics_lift_add M N hx hx'
  have hindex : (r + r') + (t - (r + r')) = t := by abel
  have hperiod := thetaBicharacter_add_of_isIntegralIndex_left M hrr' hs he
  rw [hindex] at hperiod
  change thetaBicharacter t s _ = thetaBicharacter r s _ * thetaBicharacter r' s _
  rw [hperiod]
  exact thetaBicharacter_add_left M hr hr' hs
theorem fixedBicharacter_add_right (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    {x u v : Fin 2 → ZMod N}
    (hx : x ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N)
    (hu : u ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N)
    (hv : v ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) :
    fixedBicharacter M N x (u + v) =
      fixedBicharacter M N x u * fixedBicharacter M N x v := by
  rw [fixedBicharacter_comm M N x (u + v),
    fixedBicharacter_add_left M N hu hv hx,
    fixedBicharacter_comm M N u x, fixedBicharacter_comm M N v x]
theorem fixedBicharacter_nsmul_left (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    {x y : Fin 2 → ZMod N}
    (hx : x ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N)
    (hy : y ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) (n : ℕ) :
    fixedBicharacter M N (n • x) y = fixedBicharacter M N x y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [succ_nsmul, fixedBicharacter_add_left M N
        (AddSubgroup.nsmul_mem _ hx n) hx hy, ih, pow_succ]
def residueMulVec (R : SL(2, ℤ)) (N : ℕ) (x : Fin 2 → ZMod N) : Fin 2 → ZMod N :=
  ((R : (Matrix (Fin 2) (Fin 2) ℤ)).map (Int.castRingHom (ZMod N))).mulVec x
theorem residueMulVec_add (R : SL(2, ℤ)) (N : ℕ) (x y : Fin 2 → ZMod N) :
    residueMulVec R N (x + y) = residueMulVec R N x + residueMulVec R N y :=
  Matrix.mulVec_add _ x y
private theorem residueMulVec_mul (R S : SL(2, ℤ)) (N : ℕ) (x : Fin 2 → ZMod N) :
    residueMulVec (R * S) N x = residueMulVec R N (residueMulVec S N x) := by
  unfold residueMulVec
  rw [Matrix.SpecialLinearGroup.coe_mul]
  have hmap : (((R : (Matrix (Fin 2) (Fin 2) ℤ)) * (S : (Matrix (Fin 2) (Fin 2) ℤ))).map
      (Int.castRingHom (ZMod N))) =
        (R : (Matrix (Fin 2) (Fin 2) ℤ)).map (Int.castRingHom (ZMod N)) *
          (S : (Matrix (Fin 2) (Fin 2) ℤ)).map (Int.castRingHom (ZMod N)) := by
    exact Matrix.map_mul
  rw [hmap]
  exact (Matrix.mulVec_mulVec x _ _).symm
theorem residueMulVec_nsmul (R : SL(2, ℤ)) (N : ℕ) (n : ℕ) (x : Fin 2 → ZMod N) :
    residueMulVec R N (n • x) = n • residueMulVec R N x :=
  Matrix.mulVec_smul _ n x
theorem residueMulVec_eq_zero_iff (R : SL(2, ℤ)) (N : ℕ) (x : Fin 2 → ZMod N) :
    residueMulVec R N x = 0 ↔ x = 0 := by
  let f := Int.castRingHom (ZMod N)
  have hinv : ((R⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)).map f) * ((R : (Matrix (Fin 2) (Fin 2) ℤ)).map f) = 1 := by
    rw [← Matrix.map_mul]
    simp
  constructor
  · intro h
    have h' := congrArg (fun v => ((R⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)).map f).mulVec v) h
    simp only [residueMulVec, Matrix.mulVec_zero] at h'
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h'
    exact h'
  · rintro rfl
    simp [residueMulVec]
theorem isIntegralIndex_residueMulVec_sub
    (R : SL(2, ℤ)) (N : ℕ) [NeZero N] (x : Fin 2 → ZMod N) :
    IsIntegralIndex (zmodCharacteristic N (residueMulVec R N x) -
      ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) (zmodCharacteristic N x)) :=
  isIntegralIndex_zmodCharacteristic_mulVec_sub N R x
private theorem residueMulVec_mem_fixedCharacteristics_conj (R M : SL(2, ℤ)) (N : ℕ)
    {x : Fin 2 → ZMod N} (hx : x ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) :
    residueMulVec R N x ∈ fixedCharacteristics ((R * M * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) N := by
  let f := Int.castRingHom (ZMod N)
  have hRM : (R * M * R⁻¹) * R = R * M := by simp [mul_assoc]
  have hcoe : ((R * M * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) * (R : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (R : (Matrix (Fin 2) (Fin 2) ℤ)) * (M : (Matrix (Fin 2) (Fin 2) ℤ)) := by
    exact congrArg (fun A : SL(2, ℤ) => (A : (Matrix (Fin 2) (Fin 2) ℤ))) hRM
  have hmatrixInt :
      ((((R * M * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) - 1) * (R : (Matrix (Fin 2) (Fin 2) ℤ))) =
        (R : (Matrix (Fin 2) (Fin 2) ℤ)) * ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hcoe]
  have hmatrix :
      (((R * M * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).map f * (R : (Matrix (Fin 2) (Fin 2) ℤ)).map f =
        (R : (Matrix (Fin 2) (Fin 2) ℤ)).map f * ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).map f := by
    simpa only [Matrix.map_mul] using
      congrArg (fun A : (Matrix (Fin 2) (Fin 2) ℤ) => A.map f) hmatrixInt
  rw [mem_fixedCharacteristics_iff_mulVec] at hx ⊢
  change ((((R * M * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).map f).mulVec
    (((R : (Matrix (Fin 2) (Fin 2) ℤ)).map f).mulVec x) = 0
  rw [Matrix.mulVec_mulVec, hmatrix, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
theorem residueMulVec_mem_fixedCharacteristics (R M : SL(2, ℤ)) (N : ℕ)
    (hcomm : R * M * R⁻¹ = M) {x : Fin 2 → ZMod N}
    (hx : x ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) :
    residueMulVec R N x ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N := by
  simpa only [hcomm] using residueMulVec_mem_fixedCharacteristics_conj R M N hx
def fixedCharacteristics_conjAddEquiv (M R : SL(2, ℤ)) (N : ℕ) :
    fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N ≃+
      fixedCharacteristics ((R * M * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) N where
  toFun x := ⟨residueMulVec R N x,
    residueMulVec_mem_fixedCharacteristics_conj R M N x.property⟩
  invFun y := ⟨residueMulVec R⁻¹ N y, by
    have hy := residueMulVec_mem_fixedCharacteristics_conj R⁻¹ (R * M * R⁻¹) N y.property
    have hc : R⁻¹ * (R * M * R⁻¹) * (R⁻¹)⁻¹ = M := by group
    simpa only [hc] using hy⟩
  left_inv x := by
    apply Subtype.ext
    change residueMulVec R⁻¹ N (residueMulVec R N x) = x
    rw [← residueMulVec_mul, inv_mul_cancel]
    simp [residueMulVec]
  right_inv y := by
    apply Subtype.ext
    change residueMulVec R N (residueMulVec R⁻¹ N y) = y
    rw [← residueMulVec_mul, mul_inv_cancel]
    simp [residueMulVec]
  map_add' x y := by
    apply Subtype.ext
    exact residueMulVec_add R N x y
theorem fixedBicharacter_conj (M R : SL(2, ℤ)) (N : ℕ) [NeZero N]
    {x y : Fin 2 → ZMod N}
    (hx : x ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N)
    (hy : y ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) :
    fixedBicharacter (R * M * R⁻¹) N (residueMulVec R N x) (residueMulVec R N y) =
      fixedBicharacter M N x y := by
  let B := R * M * R⁻¹
  let r := zmodCharacteristic N x
  let s := zmodCharacteristic N y
  let r' := zmodCharacteristic N (residueMulVec R N x)
  let s' := zmodCharacteristic N (residueMulVec R N y)
  have hconj : (B : (Matrix (Fin 2) (Fin 2) ℤ)) * (R : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (R : (Matrix (Fin 2) (Fin 2) ℤ)) * (M : (Matrix (Fin 2) (Fin 2) ℤ)) := by
    exact congrArg (fun T : SL(2, ℤ) => (T : (Matrix (Fin 2) (Fin 2) ℤ)))
      (show B * R = R * M by simp [B, mul_assoc])
  have hr : M ∈ gammaSubgroup r := (mem_fixedCharacteristics_iff M N x).mp hx
  have hs : M ∈ gammaSubgroup s := (mem_fixedCharacteristics_iff M N y).mp hy
  have hrB : B ∈ gammaSubgroup (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) :=
    mem_gammaSubgroup_ratVecAction_of_mul_eq hr hconj
  have hsB : B ∈ gammaSubgroup (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) s) :=
    mem_gammaSubgroup_ratVecAction_of_mul_eq hs hconj
  have hdr : IsIntegralIndex (r' - ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) :=
    isIntegralIndex_residueMulVec_sub R N x
  have hds : IsIntegralIndex (s' - ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) s) :=
    isIntegralIndex_residueMulVec_sub R N y
  have hsB' : B ∈ gammaSubgroup s' :=
    mem_gammaSubgroup_of_isIntegralIndex_sub hds hsB
  have hleft : thetaBicharacter r' s' B =
      thetaBicharacter (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) s' B := by
    have ht := thetaBicharacter_add_of_isIntegralIndex_left B hrB hsB' hdr
    have heq : ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r +
        (r' - ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) = r' := by abel
    rwa [heq] at ht
  have hright : thetaBicharacter (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r) s' B =
      thetaBicharacter (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r)
        (ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) s) B := by
    have ht := thetaBicharacter_add_of_isIntegralIndex_left B hsB hrB hds
    have heq : ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) s +
        (s' - ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) s) = s' := by abel
    rw [heq] at ht
    exact (thetaBicharacter_comm _ _ _).trans
      (ht.trans (thetaBicharacter_comm _ _ _))
  exact hleft.trans (hright.trans (thetaBicharacter_conj M R hr hs))
def latticeCharacteristic (M : SL(2, ℤ)) (N : ℕ) (k : Fin 2 → ℤ) : Fin 2 → ZMod N :=
  fun i => (((-((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).adjugate).mulVec k) i : ZMod N)
theorem latticeCharacteristic_mem (M : SL(2, ℤ)) (N : ℕ) (k : Fin 2 → ℤ)
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ)) :
    latticeCharacteristic M N k ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N := by
  let A : (Matrix (Fin 2) (Fin 2) ℤ) := (M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1
  have hA : A * (-A.adjugate) = (N : ℤ) • (1 : (Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [mul_neg, Matrix.mul_adjugate, hdet]
    simp
  have hvec : A.mulVec ((-A.adjugate).mulVec k) = (N : ℤ) • k := by
    rw [Matrix.mulVec_mulVec, hA, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [mem_fixedCharacteristics_iff_mulVec]
  funext i
  change ((A.map (Int.castRingHom (ZMod N))).mulVec
    (fun j => (((-A.adjugate).mulVec k) j : ZMod N))) i = 0
  calc
    _ = ((Int.castRingHom (ZMod N)) (A.mulVec ((-A.adjugate).mulVec k) i)) := by
      simpa only [Function.comp_def, Int.coe_castRingHom] using
        (RingHom.map_mulVec (Int.castRingHom (ZMod N)) A ((-A.adjugate).mulVec k) i).symm
    _ = 0 := by rw [hvec]; simp [Pi.smul_apply]
theorem thetaBicharacter_div_natCast (M : SL(2, ℤ)) (d : ℕ) [NeZero d]
    {r : Fin 2 → ℚ} {k : Fin 2 → ℤ}
    (hk : ∀ i, ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r i - r i = (k i : ℚ))
    (p : Fin 2 → ℤ)
    (hp : M ∈ gammaSubgroup (fun i => (p i : ℚ) / d)) :
    thetaBicharacter r (fun i => (p i : ℚ) / d) M =
      Complex.exp (2 * Real.pi * Complex.I *
        ((((p 1 * k 0 - p 0 * k 1 : ℤ) : ℚ) / d : ℚ) : ℂ)) := by
  have hk₁ : ((M 0 0 : ℚ) - 1) * r 0 + (M 0 1 : ℚ) * r 1 = (k 0 : ℚ) := by
    have h := hk 0
    simp [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢
    linear_combination h
  have hk₂ : (M 1 0 : ℚ) * r 0 + ((M 1 1 : ℚ) - 1) * r 1 = (k 1 : ℚ) := by
    have h := hk 1
    simp [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢
    linear_combination h
  rw [thetaBicharacter_eq_exp M hk₁ hk₂ hp]
  congr 1
  push_cast
  ring
theorem thetaCharacter_div_natCast_congr (M : SL(2, ℤ)) (d : ℕ) [NeZero d]
    {p p' : Fin 2 → ℤ}
    (hp : M ∈ gammaSubgroup (fun i => (p i : ℚ) / d))
    (h : ∀ i, (p' i : ZMod d) = (p i : ZMod d)) :
    thetaCharacter (fun i => (p' i : ℚ) / d) M =
      thetaCharacter (fun i => (p i : ℚ) / d) M := by
  have he : IsIntegralIndex
      ((fun i => (p' i : ℚ) / d) - (fun i => (p i : ℚ) / d)) := by
    intro i
    obtain ⟨t, ht⟩ := (exists_div_sub_div_eq_intCast_iff d (p' i) (p i)).mpr (h i)
    exact ⟨t, by simpa only [Pi.sub_apply] using ht⟩
  calc
    thetaCharacter (fun i => (p' i : ℚ) / d) M =
        thetaCharacter ((fun i => (p i : ℚ) / d) +
          ((fun i => (p' i : ℚ) / d) - (fun i => (p i : ℚ) / d))) M := by
            congr 1
            abel
    _ = thetaCharacter (fun i => (p i : ℚ) / d) M :=
      thetaCharacter_add_of_isIntegralIndex M hp he
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def latticeCharacteristicLift (M : SL(2, ℤ)) (N : ℕ) (k : Fin 2 → ℤ) : Fin 2 → ℚ :=
  fun i => (((-((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).adjugate).mulVec k) i : ℚ) / N
theorem ratVecAction_latticeCharacteristicLift_sub (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ)) (k : Fin 2 → ℤ) :
    ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) (latticeCharacteristicLift M N k) -
      latticeCharacteristicLift M N k = fun i => (k i : ℚ) := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  rw [Matrix.det_fin_two] at hdet
  have hdetQ :
      (((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1) 0 0 : ℚ) * (((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1) 1 1 : ℚ) -
        (((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1) 0 1 : ℚ) * (((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1) 1 0 : ℚ) =
          -(N : ℚ) := by exact_mod_cast hdet
  simp [Matrix.sub_apply] at hdetQ
  funext i
  fin_cases i <;>
    simp [ratVecAction, latticeCharacteristicLift, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.adjugate_fin_two] <;>
    field_simp
  · linear_combination -(k 0 : ℚ) * hdetQ
  · linear_combination -(k 1 : ℚ) * hdetQ
theorem isIntegralIndex_latticeCharacteristic_sub_lift
    (M : SL(2, ℤ)) (N : ℕ) [NeZero N] (k : Fin 2 → ℤ) :
    IsIntegralIndex (zmodCharacteristic N (latticeCharacteristic M N k) -
      latticeCharacteristicLift M N k) := by
  change IsIntegralIndex
    (zmodCharacteristic N (fun i =>
      (((-((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).adjugate).mulVec k) i : ZMod N)) -
        fun i => (((-((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).adjugate).mulVec k) i : ℚ) / N)
  exact isIntegralIndex_zmodCharacteristic_intCast_sub N
    ((-((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).adjugate).mulVec k)
private theorem latticeCharacteristicLift_eq_of_action (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ)) {r : Fin 2 → ℚ}
    {k : Fin 2 → ℤ}
    (hk : ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r - r = fun i => (k i : ℚ)) :
    latticeCharacteristicLift M N k = r := by
  let A := (((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).map (Int.castRingHom ℚ))
  have hA : A.det ≠ 0 := by
    dsimp only [A]
    have hmap : (((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).map (Int.castRingHom ℚ)).det =
        ((((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det : ℤ) : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1)).symm
    rw [hmap, hdet]
    have hnQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    exact neg_ne_zero.mpr hnQ
  apply Matrix.mulVec_injective_of_det_ne_zero hA
  have hAeq : A = (M : (Matrix (Fin 2) (Fin 2) ℤ)).map (Int.castRingHom ℚ) - 1 := by
    ext i j
    simp [A, Matrix.sub_apply, Matrix.one_apply]
  rw [hAeq]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
  simpa only [ratVecAction, Int.coe_castRingHom] using
    (ratVecAction_latticeCharacteristicLift_sub M N hdet k).trans hk.symm
theorem exists_latticeCharacteristic_eq (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ))
    {x : Fin 2 → ZMod N} (hx : x ∈ fixedCharacteristics M N) :
    ∃ k : Fin 2 → ℤ, latticeCharacteristic M N k = x := by
  have hgamma := (mem_fixedCharacteristics_iff M N x).mp hx
  choose k hk using ratVecAction_sub_intVec_of_mem_gammaSubgroup hgamma
  have hk' : ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) (zmodCharacteristic N x) -
      zmodCharacteristic N x = fun i => (k i : ℚ) := by
    funext i
    exact hk i
  refine ⟨k, eq_of_isIntegralIndex_zmodCharacteristic_sub N ?_⟩
  have hint := isIntegralIndex_latticeCharacteristic_sub_lift M N k
  rw [latticeCharacteristicLift_eq_of_action M N hdet hk'] at hint
  exact hint
theorem fixedBicharacter_latticeCharacteristic_left (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ)) (k : Fin 2 → ℤ)
    {x : Fin 2 → ZMod N} (hx : x ∈ fixedCharacteristics M N) :
    fixedBicharacter M N (latticeCharacteristic M N k) x =
      Complex.exp (2 * Real.pi * Complex.I *
        (((k 0 : ℚ) * zmodCharacteristic N x 1 -
          (k 1 : ℚ) * zmodCharacteristic N x 0 : ℚ) : ℂ)) := by
  let r := latticeCharacteristicLift M N k
  let s := zmodCharacteristic N x
  have ha := ratVecAction_latticeCharacteristicLift_sub M N hdet k
  have hr : M ∈ gammaSubgroup r := mem_gammaSubgroup_of_isIntegralIndex (by
    rw [ha]
    intro i
    exact ⟨k i, rfl⟩)
  have hs : M ∈ gammaSubgroup s := (mem_fixedCharacteristics_iff M N x).mp hx
  have he := isIntegralIndex_latticeCharacteristic_sub_lift M N k
  have hp := thetaBicharacter_add_of_isIntegralIndex_left M hr hs he
  rw [show r + (zmodCharacteristic N (latticeCharacteristic M N k) - r) =
    zmodCharacteristic N (latticeCharacteristic M N k) by abel] at hp
  unfold fixedBicharacter
  rw [hp]
  let p : Fin 2 → ℤ := fun i => (x i).val
  have hs_eq : zmodCharacteristic N x = fun i => (p i : ℚ) / N := by
    ext i
    simp [p, zmodCharacteristic]
  have hdiv := thetaBicharacter_div_natCast M N
    (fun i => congrFun ha i) p (hs_eq ▸ hs)
  dsimp only [r, s]
  rw [hs_eq, hdiv]
  congr 1
  push_cast
  simp only [p]
  ring
theorem fixedBicharacter_eq_one_forall_iff (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ))
    {x : Fin 2 → ZMod N} (hx : x ∈ fixedCharacteristics M N) :
    (∀ y : fixedCharacteristics M N, fixedBicharacter M N y x = 1) ↔ x = 0 := by
  constructor
  · intro h
    have h0 := h ⟨latticeCharacteristic M N ![0, -1],
      latticeCharacteristic_mem M N ![0, -1] hdet⟩
    have h1 := h ⟨latticeCharacteristic M N ![1, 0],
      latticeCharacteristic_mem M N ![1, 0] hdet⟩
    rw [fixedBicharacter_latticeCharacteristic_left M N hdet ![0, -1] hx] at h0
    rw [fixedBicharacter_latticeCharacteristic_left M N hdet ![1, 0] hx] at h1
    have h0' : Complex.exp (2 * Real.pi * Complex.I *
        ((zmodCharacteristic N x 0 : ℚ) : ℂ)) = 1 := by simpa using h0
    have h1' : Complex.exp (2 * Real.pi * Complex.I *
        ((zmodCharacteristic N x 1 : ℚ) : ℂ)) = 1 := by simpa using h1
    obtain ⟨n0, hn0⟩ := (exp_two_pi_I_ratCast_eq_one_iff _).mp h0'
    obtain ⟨n1, hn1⟩ := (exp_two_pi_I_ratCast_eq_one_iff _).mp h1'
    apply (isIntegralIndex_zmodCharacteristic_iff N x).mp
    intro i
    fin_cases i
    · exact ⟨n0, hn0⟩
    · exact ⟨n1, hn1⟩
  · rintro rfl y
    rw [fixedBicharacter_comm]
    exact fixedBicharacter_zero_left M N y
private def latticeCharacteristicHom (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ)) :
    (Fin 2 → ℤ) →+ fixedCharacteristics M N where
  toFun k := ⟨latticeCharacteristic M N k, latticeCharacteristic_mem M N k hdet⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    simp [latticeCharacteristic]
  map_add' k l := by
    apply Subtype.ext
    funext i
    simp [latticeCharacteristic, Matrix.mulVec_add]
private theorem latticeCharacteristicHom_ker (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ)) :
    (latticeCharacteristicHom M N hdet).ker =
      (Matrix.toLin' ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1)).range.toAddSubgroup := by
  let A : (Matrix (Fin 2) (Fin 2) ℤ) := (M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1
  have hn : (N : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hmul : A * (-A.adjugate) = (N : ℤ) • (1 : (Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [mul_neg, Matrix.mul_adjugate, hdet]
    simp
  have hmul' : (-A.adjugate) * A = (N : ℤ) • (1 : (Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [neg_mul, Matrix.adjugate_mul, hdet]
    simp
  ext k
  simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
    Subtype.ext_iff, Matrix.toLin'_apply]
  change latticeCharacteristic M N k = 0 ↔ ∃ t : Fin 2 → ℤ, A.mulVec t = k
  constructor
  · intro hk
    have hk' : ∀ i, (((-A.adjugate).mulVec k) i : ZMod N) = 0 := by
      intro i
      simpa [latticeCharacteristic, A] using congrFun hk i
    have hdiv : ∀ i, ∃ t : ℤ, ((-A.adjugate).mulVec k) i = (N : ℤ) * t := by
      intro i
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (hk' i)
      exact ⟨t, by simpa [mul_comm] using ht⟩
    choose t ht using hdiv
    refine ⟨t, ?_⟩
    have hv : (-A.adjugate).mulVec k = (N : ℤ) • t := by
      funext i
      simpa [Pi.smul_apply] using ht i
    have haction : A.mulVec ((-A.adjugate).mulVec k) = (N : ℤ) • k := by
      rw [Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hscaled : (N : ℤ) • A.mulVec t = (N : ℤ) • k := by
      calc
        (N : ℤ) • A.mulVec t = A.mulVec ((N : ℤ) • t) :=
          (Matrix.mulVec_smul A (N : ℤ) t).symm
        _ = A.mulVec ((-A.adjugate).mulVec k) := by rw [hv]
        _ = (N : ℤ) • k := haction
    funext i
    exact mul_left_cancel₀ hn (by simpa [Pi.smul_apply] using congrFun hscaled i)
  · rintro ⟨t, rfl⟩
    have haction : (-A.adjugate).mulVec (A.mulVec t) = (N : ℤ) • t := by
      rw [Matrix.mulVec_mulVec, hmul', Matrix.smul_mulVec, Matrix.one_mulVec]
    change (fun i => (((-A.adjugate).mulVec (A.mulVec t)) i : ZMod N)) = 0
    rw [haction]
    funext i
    simp [Pi.smul_apply]
theorem latticeCharacteristic_eq_zero_iff (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ)) (k : Fin 2 → ℤ) :
    latticeCharacteristic M N k = 0 ↔
      ∃ t : Fin 2 → ℤ, (((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).mulVec t) = k := by
  have hker := latticeCharacteristicHom_ker M N hdet
  constructor
  · intro hk
    have hmem : k ∈ (latticeCharacteristicHom M N hdet).ker := by
      apply Subtype.ext
      exact hk
    rw [hker] at hmem
    simpa only [Submodule.mem_toAddSubgroup, LinearMap.mem_range,
      Matrix.toLin'_apply] using hmem
  · rintro ⟨t, ht⟩
    have hmem : k ∈ (Matrix.toLin' ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1)).range.toAddSubgroup := by
      exact ⟨t, ht⟩
    rw [← hker] at hmem
    exact congrArg Subtype.val hmem
theorem sourcePair_mem_rowLattice_iff (M : SL(2, ℤ)) (u₁ u₂ : ℤ) :
    (∃ v : Fin 2 → ℤ, (((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).mulVec v) = ![-u₂, u₁]) ↔
      ∃ s t : ℤ, u₁ = s * (M 0 0 - 1) + t * M 1 0 ∧
        u₂ = s * M 0 1 + t * (M 1 1 - 1) := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = (1 : ℤ) := by
    simpa only [Matrix.det_fin_two] using Matrix.SpecialLinearGroup.det_coe M
  constructor
  · rintro ⟨v, hv⟩
    have hv0 : (M 0 0 - 1) * v 0 + M 0 1 * v 1 = -u₂ := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply] using congrFun hv 0
    have hv1 : M 1 0 * v 0 + (M 1 1 - 1) * v 1 = u₁ := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply] using congrFun hv 1
    refine ⟨-M 1 0 * v 0 - M 1 1 * v 1,
      M 0 0 * v 0 + M 0 1 * v 1, ?_, ?_⟩
    · linear_combination -hv1 + v 1 * hdet
    · linear_combination hv0 - v 0 * hdet
  · rintro ⟨s, t, hu1, hu2⟩
    refine ⟨![M 0 1 * s + M 1 1 * t, -M 0 0 * s - M 1 0 * t], ?_⟩
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply]
      linear_combination hu2 + t * hdet
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply]
      linear_combination -hu1 - s * hdet
theorem card_fixedCharacteristics (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ)) :
    Fintype.card (fixedCharacteristics M N) = N := by
  let A : (Matrix (Fin 2) (Fin 2) ℤ) := (M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1
  have hA : A.det ≠ 0 := by
    rw [hdet]
    exact neg_ne_zero.mpr (by exact_mod_cast (NeZero.ne N))
  have hcols : LinearIndependent ℤ A.col :=
    Matrix.mulVec_injective_iff.mp (Matrix.mulVec_injective_of_det_ne_zero hA)
  let B : Submodule ℤ (Fin 2 → ℤ) := Submodule.span ℤ (Set.range A.col)
  let bB : Module.Basis (Fin 2) ℤ B := Module.Basis.span hcols
  have hbdet : (Pi.basisFun ℤ (Fin 2)).det (fun i => (bB i : Fin 2 → ℤ)) = A.det := by
    rw [Module.Basis.det_apply]
    congr 1
    ext i j
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    simp [bB, B]
  have hsurj : Function.Surjective (latticeCharacteristicHom M N hdet) := by
    intro x
    obtain ⟨k, hk⟩ := exists_latticeCharacteristic_eq M N hdet x.property
    exact ⟨k, Subtype.ext hk⟩
  calc
    Fintype.card (fixedCharacteristics M N) = Nat.card (fixedCharacteristics M N) :=
      Nat.card_eq_fintype_card.symm
    _ = Nat.card (latticeCharacteristicHom M N hdet).range := by
      rw [(AddMonoidHom.range_eq_top).mpr hsurj, AddSubgroup.card_top]
    _ = (latticeCharacteristicHom M N hdet).ker.index :=
      (AddSubgroup.index_ker _).symm
    _ = ((Matrix.toLin' A).range.toAddSubgroup).index := by
      rw [latticeCharacteristicHom_ker]
    _ = B.toAddSubgroup.index := by rw [Matrix.range_toLin' A]
    _ = ((Pi.basisFun ℤ (Fin 2)).det (fun i => (bB i : Fin 2 → ℤ))).natAbs :=
      AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin 2)) B.toAddSubgroup bB
    _ = N := by rw [hbdet, hdet, Int.natAbs_neg, Int.natAbs_natCast]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
private lemma conj_T_entries (M : SL(2, ℤ)) :
    (ModularGroup.T * M * ModularGroup.T⁻¹) 0 0 = M 0 0 + M 1 0 ∧
    (ModularGroup.T * M * ModularGroup.T⁻¹) 0 1 = M 0 1 + M 1 1 - M 0 0 - M 1 0 ∧
    (ModularGroup.T * M * ModularGroup.T⁻¹) 1 0 = M 1 0 ∧
    (ModularGroup.T * M * ModularGroup.T⁻¹) 1 1 = M 1 1 - M 1 0 := by
  have h (i j : Fin 2) :
      (ModularGroup.T * M * ModularGroup.T⁻¹) i j =
        ((ModularGroup.T : (Matrix (Fin 2) (Fin 2) ℤ)) *
          (M : (Matrix (Fin 2) (Fin 2) ℤ)) *
          ((ModularGroup.T⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))) i j := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [h]
    simp [ModularGroup.coe_T, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]
  all_goals ring
private lemma conj_S_entries (M : SL(2, ℤ)) :
    (ModularGroup.S * M * ModularGroup.S⁻¹) 0 0 = M 1 1 ∧
    (ModularGroup.S * M * ModularGroup.S⁻¹) 0 1 = -M 1 0 ∧
    (ModularGroup.S * M * ModularGroup.S⁻¹) 1 0 = -M 0 1 ∧
    (ModularGroup.S * M * ModularGroup.S⁻¹) 1 1 = M 0 0 := by
  have h (i j : Fin 2) :
      (ModularGroup.S * M * ModularGroup.S⁻¹) i j =
        ((ModularGroup.S : (Matrix (Fin 2) (Fin 2) ℤ)) *
          (M : (Matrix (Fin 2) (Fin 2) ℤ)) *
          ((ModularGroup.S⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))) i j := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [h, Matrix.mul_apply]
    simp [ModularGroup.coe_S, Matrix.SpecialLinearGroup.SL2_inv_expl,
      Matrix.mul_apply, Fin.sum_univ_two]
theorem rademacherInvariant_conj_T (M : SL(2, ℤ)) :
    rademacherInvariant (ModularGroup.T * M * ModularGroup.T⁻¹) = rademacherInvariant M := by
  obtain ⟨h00, h01, h10, h11⟩ := conj_T_entries M
  by_cases hc : M 1 0 = 0
  · have hdet : M 0 0 * M 1 1 = 1 := by
      have h := M.2
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at h
      exact h
    have hdiag : M 0 0 = M 1 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with h | h <;> omega
    have hmat : ModularGroup.T * M * ModularGroup.T⁻¹ = M := by
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [hc] using h00
      · simpa [hc, hdiag] using h01
      · simpa using h10
      · simpa [hc] using h11
    rw [hmat]
  · have hconj : (ModularGroup.T * M * ModularGroup.T⁻¹) 1 0 ≠ 0 := by
      rwa [h10]
    rw [rademacherInvariant_of_lowerLeft_ne_zero _ hconj,
      rademacherInvariant_of_lowerLeft_ne_zero M hc, h00, h10, h11]
    have hs : dedekindSum (M 0 0 + M 1 0) (M 1 0) =
        dedekindSum (M 0 0) (M 1 0) := by
      simpa using dedekindSum_add_mul_right (M 0 0) (M 1 0) 1
    rw [hs]
    have htr : M 0 0 + M 1 0 + (M 1 1 - M 1 0) = M 0 0 + M 1 1 := by ring
    rw [htr]
private lemma conj_S_sign_identity {a b c d : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hdet : a * d - b * c = 1) :
    Int.sign (c * (a + d)) + Int.sign (b * (a + d)) =
      Int.sign (a * c) + Int.sign (a * b) := by
  simp only [Int.sign_mul]
  by_cases hbc : 0 < b * c
  · have had : 0 < a * d := by omega
    have htr : Int.sign (a + d) = Int.sign a := by
      by_cases ha : 0 < a
      · have hd : 0 < d := by
          by_contra h
          have hz : a * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt h)
          omega
        rw [Int.sign_eq_one_of_pos ha, Int.sign_eq_one_of_pos (by omega)]
      · have ha' : a < 0 := by
          by_contra h
          have : a = 0 := by omega
          simp [this] at had
        have hd : d < 0 := by
          by_contra h
          have hz : a * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha'.le (le_of_not_gt h)
          omega
        rw [Int.sign_eq_neg_one_of_neg ha', Int.sign_eq_neg_one_of_neg (by omega)]
    rw [htr]
    ring
  · have hsum : Int.sign b + Int.sign c = 0 := by
      rcases lt_or_gt_of_ne hb with hb | hb
      · have hc' : 0 < c := by
          by_contra h
          have hcn : c < 0 := by omega
          exact (not_lt_of_ge (le_of_not_gt hbc)) (mul_pos_of_neg_of_neg hb hcn)
        rw [Int.sign_eq_neg_one_of_neg hb, Int.sign_eq_one_of_pos hc']
        ring
      · have hc' : c < 0 := by
          by_contra h
          have hcp : 0 < c := by omega
          exact (not_lt_of_ge (le_of_not_gt hbc)) (mul_pos hb hcp)
        rw [Int.sign_eq_one_of_pos hb, Int.sign_eq_neg_one_of_neg hc']
        ring
    calc
      Int.sign c * Int.sign (a + d) + Int.sign b * Int.sign (a + d) =
          (Int.sign b + Int.sign c) * Int.sign (a + d) := by ring
      _ = 0 := by rw [hsum]; ring
      _ = Int.sign a * Int.sign c + Int.sign a * Int.sign b := by
        calc
          0 = Int.sign a * (Int.sign b + Int.sign c) := by rw [hsum]; ring
          _ = _ := by ring
private lemma conj_S_arithmetic_of_topLeft_ne_zero {a b c d : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hdet : a * d - b * c = 1) :
    ((d + a : ℤ) : ℚ) / ((-b : ℤ) : ℚ) -
        3 * (Int.sign (-b * (d + a)) : ℚ) -
        12 * (Int.sign (-b) : ℚ) * dedekindSum d (-b) =
      ((a + d : ℤ) : ℚ) / (c : ℚ) -
        3 * (Int.sign (c * (a + d)) : ℚ) -
        12 * (Int.sign c : ℚ) * dedekindSum a c := by
  have hcopAC : IsCoprime a c := ⟨d, -b, by linear_combination hdet⟩
  have hcopAB : IsCoprime a b := ⟨d, -c, by linear_combination hdet⟩
  have hmodCB : c * (-b) ≡ 1 [ZMOD a] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨d, ?_⟩
    nlinarith [hdet]
  have hmodAD : a * d ≡ 1 [ZMOD b] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-c, ?_⟩
    nlinarith [hdet]
  have hcb : dedekindSum c a = -dedekindSum b a := by
    rw [← dedekindSum_neg_left]
    exact dedekindSum_eq_of_mul_modEq_one ha hmodCB
  have hda : dedekindSum d b = dedekindSum a b :=
    (dedekindSum_eq_of_mul_modEq_one hb hmodAD).symm
  have hrecC := dedekindSum_reciprocity_signed ha hc hcopAC
  have hrecB := dedekindSum_reciprocity_signed ha hb hcopAB
  rw [hcb] at hrecC
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hdetQ : (a : ℚ) * (d : ℚ) - (b : ℚ) * (c : ℚ) = 1 := by
    exact_mod_cast hdet
  have hdQ : (d : ℚ) = (1 + (b : ℚ) * (c : ℚ)) / (a : ℚ) := by
    apply (eq_div_iff haQ).2
    linear_combination hdetQ
  have hrat :
      (a : ℚ) / (c : ℚ) + (a : ℚ) / (b : ℚ) +
          (c : ℚ) / (a : ℚ) + (b : ℚ) / (a : ℚ) +
          1 / ((a : ℚ) * (c : ℚ)) + 1 / ((a : ℚ) * (b : ℚ)) =
        ((a + d : ℤ) : ℚ) / (c : ℚ) + ((a + d : ℤ) : ℚ) / (b : ℚ) := by
    rw [show ((a + d : ℤ) : ℚ) = (a : ℚ) + (d : ℚ) by push_cast; rfl, hdQ]
    field_simp
    ring
  have hsign := conj_S_sign_identity hb hc hdet
  have hsignQ :
      (Int.sign (c * (a + d)) : ℚ) + (Int.sign (b * (a + d)) : ℚ) =
        (Int.sign (a * c) : ℚ) + (Int.sign (a * b) : ℚ) := by
    exact_mod_cast hsign
  rw [dedekindSum_neg_right, hda, Int.sign_neg]
  rw [show -b * (d + a) = -(b * (a + d)) by ring, Int.sign_neg]
  push_cast at hrat ⊢
  linear_combination hrecC + hrecB + hrat + 3 * hsignQ
private lemma conj_S_arithmetic {a b c d : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hdet : a * d - b * c = 1) :
    ((d + a : ℤ) : ℚ) / ((-b : ℤ) : ℚ) -
        3 * (Int.sign (-b * (d + a)) : ℚ) -
        12 * (Int.sign (-b) : ℚ) * dedekindSum d (-b) =
      ((a + d : ℤ) : ℚ) / (c : ℚ) -
        3 * (Int.sign (c * (a + d)) : ℚ) -
        12 * (Int.sign c : ℚ) * dedekindSum a c := by
  by_cases ha : a = 0
  · subst a
    have h : (-b) * c = 1 := by nlinarith [hdet]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · have hb' : b = -1 := by omega
      subst b
      subst c
      norm_num [dedekindSum]
    · have hb' : b = 1 := by omega
      subst b
      subst c
      norm_num [dedekindSum]
  · exact conj_S_arithmetic_of_topLeft_ne_zero ha hb hc hdet
private lemma conj_S_lower_arithmetic {a c : ℤ} (ha2 : a * a = 1) (hc : c ≠ 0) :
    ((-c : ℤ) : ℚ) / (a : ℚ) =
      ((a + a : ℤ) : ℚ) / (c : ℚ) -
        3 * (Int.sign (c * (a + a)) : ℚ) -
        12 * (Int.sign c : ℚ) * dedekindSum a c := by
  have ha : a ≠ 0 := by nlinarith [ha2]
  have hcop : IsCoprime a c := ⟨a, 0, by nlinarith [ha2]⟩
  have hrec := dedekindSum_reciprocity_signed ha hc hcop
  have hs : dedekindSum c a = 0 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ha2 with h | h
    · rw [h.1]
      simp [dedekindSum]
    · rw [h.1]
      simp [dedekindSum]
  rw [hs] at hrec
  simp only [mul_zero, add_zero] at hrec
  have hsign : Int.sign (c * (a + a)) = Int.sign (a * c) := by
    rw [show c * (a + a) = 2 * (a * c) by ring, Int.sign_mul,
      Int.sign_eq_one_of_pos (by norm_num : (0 : ℤ) < 2), one_mul]
  rw [hsign]
  have ha2Q : (a : ℚ) * (a : ℚ) = 1 := by exact_mod_cast ha2
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hq : 1 / ((a : ℚ) * (c : ℚ)) = (a : ℚ) / (c : ℚ) := by
    field_simp
    nlinarith [ha2Q]
  push_cast
  linear_combination hrec + hq
private lemma rademacherInvariant_conj_S_of_topRight_zero (M : SL(2, ℤ))
    (hb : M 0 1 = 0) :
    rademacherInvariant (ModularGroup.S * M * ModularGroup.S⁻¹) =
      rademacherInvariant M := by
  obtain ⟨h00, h01, h10, h11⟩ := conj_S_entries M
  have hdet : M 0 0 * M 1 1 = 1 := by
    have h := M.2
    rw [Matrix.det_fin_two, hb, zero_mul, sub_zero] at h
    exact h
  have hdiag : M 0 0 = M 1 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with h | h <;> omega
  by_cases hc : M 1 0 = 0
  · have hmat : ModularGroup.S * M * ModularGroup.S⁻¹ = M := by
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [hdiag] using h00
      · simpa [hc, hb] using h01
      · simpa [hb, hc] using h10
      · simpa [hdiag] using h11
    rw [hmat]
  · have hconj : (ModularGroup.S * M * ModularGroup.S⁻¹) 1 0 = 0 := by
      rw [h10, hb, neg_zero]
    have ha2 : M 0 0 * M 0 0 = 1 := by rwa [← hdiag] at hdet
    rw [rademacherInvariant_of_lowerLeft_ne_zero M hc]
    unfold rademacherInvariant
    simp only [hconj, ne_eq, not_true_eq_false, ite_false, h01, h11]
    rw [← hdiag]
    exact conj_S_lower_arithmetic ha2 hc
private lemma conj_S_conj_S (M : SL(2, ℤ)) :
    ModularGroup.S * (ModularGroup.S * M * ModularGroup.S⁻¹) * ModularGroup.S⁻¹ = M := by
  obtain ⟨h00, h01, h10, h11⟩ := conj_S_entries M
  obtain ⟨hh00, hh01, hh10, hh11⟩ :=
    conj_S_entries (ModularGroup.S * M * ModularGroup.S⁻¹)
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [h11] using hh00
  · simpa [h10] using hh01
  · simpa [h01] using hh10
  · simpa [h00] using hh11
theorem rademacherInvariant_conj_S (M : SL(2, ℤ)) :
    rademacherInvariant (ModularGroup.S * M * ModularGroup.S⁻¹) = rademacherInvariant M := by
  by_cases hb : M 0 1 = 0
  · exact rademacherInvariant_conj_S_of_topRight_zero M hb
  by_cases hc : M 1 0 = 0
  · have hN01 : (ModularGroup.S * M * ModularGroup.S⁻¹) 0 1 = 0 := by
      rw [(conj_S_entries M).2.1, hc, neg_zero]
    have h := rademacherInvariant_conj_S_of_topRight_zero
      (ModularGroup.S * M * ModularGroup.S⁻¹) hN01
    rw [conj_S_conj_S] at h
    exact h.symm
  obtain ⟨h00, _, h10, h11⟩ := conj_S_entries M
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.2
    rwa [Matrix.det_fin_two] at h
  have hconj : (ModularGroup.S * M * ModularGroup.S⁻¹) 1 0 ≠ 0 := by
    rw [h10]
    exact neg_ne_zero.mpr hb
  rw [rademacherInvariant_of_lowerLeft_ne_zero _ hconj,
    rademacherInvariant_of_lowerLeft_ne_zero M hc, h00, h10, h11]
  exact conj_S_arithmetic hb hc hdet
theorem rademacherInvariant_conj (U M : SL(2, ℤ)) :
    rademacherInvariant (U * M * U⁻¹) = rademacherInvariant M := by
  have hU : U ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  suffices h : ∀ V : SL(2, ℤ), V ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} →
      ∀ N : SL(2, ℤ), rademacherInvariant (V * N * V⁻¹) = rademacherInvariant N from
    h U hU M
  intro V hV
  induction hV using Subgroup.closure_induction with
  | mem V hV =>
      rcases hV with rfl | rfl
      · exact rademacherInvariant_conj_S
      · exact rademacherInvariant_conj_T
  | one =>
      intro N
      simp
  | mul V W _ _ ihV ihW =>
      intro N
      calc
        rademacherInvariant ((V * W) * N * (V * W)⁻¹) =
            rademacherInvariant (V * (W * N * W⁻¹) * V⁻¹) := by congr 1; group
        _ = rademacherInvariant (W * N * W⁻¹) := ihV _
        _ = rademacherInvariant N := ihW _
  | inv V _ ihV =>
      intro N
      have h := ihV (V⁻¹ * N * V)
      simpa [mul_assoc] using h.symm
theorem etaMultiplier_conj (U M : SL(2, ℤ)) :
    etaMultiplier (U * M * U⁻¹) = etaMultiplier M := by
  unfold etaMultiplier
  rw [rademacherInvariant_conj]
end SIC
end
end
