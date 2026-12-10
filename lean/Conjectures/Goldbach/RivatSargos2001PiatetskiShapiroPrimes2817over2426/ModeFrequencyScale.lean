import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.DualRows

namespace RivatSargos2001
open Finset
noncomputable section

/-- All integer B modes on the true support have the same dyadic scale,
    including modes close to the endpoints of the summation interval. -/
theorem rs_stationary_frequency_range {γ u U M lo hi : ℝ} {ν : ℤ}
    (hg : 0 < γ) (hg1 : γ < 1) (hU : 0 < U) (hM : 0 < M)
    (hu : U ≤ u) (hu' : u ≤ 2*U) (hl : M ≤ lo) (hh : hi ≤ 2*M) (hlh : lo ≤ hi)
    (hn : ν ∈ stationaryModes γ u lo hi) :
    let F := U*M^(γ-1)
    γ*F/2 ≤ -(ν:ℝ) ∧ -(ν:ℝ) ≤ 2*F := by
  intro F
  have hη : γ-1 ≤ 0 := by linarith
  have hp := hU.trans_le hu
  have h₁ := Int.floor_lt.mp (mem_Ioo.mp hn).1
  have h₂ := Int.lt_ceil.mp (mem_Ioo.mp hn).2
  dsimp only [monomialSlope] at h₁ h₂
  have hlow := Real.rpow_le_rpow_of_nonpos (hM.trans_le (hl.trans hlh)) hh hη
  have hhigh := Real.rpow_le_rpow_of_nonpos hM hl hη
  have htwo : ((1:ℝ)/2) ≤ (2:ℝ)^(γ-1) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (show -(1:ℝ) ≤ γ-1 by linarith)
    calc
      (1:ℝ)/2 = (2:ℝ)^(-(1:ℝ)) := by norm_num
      _ ≤ _ := h
  rw [Real.mul_rpow (by norm_num) hM.le] at hlow
  have hlow' := (mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hM.le _)).trans hlow
  have hla := mul_le_mul hu hlow' (by positivity : 0 ≤ (1:ℝ)/2*M^(γ-1)) hp.le
  have hha := mul_le_mul hu' hhigh (Real.rpow_nonneg (hM.le.trans hl) _) (by positivity)
  have hhp := Real.rpow_nonneg hM.le (γ-1)
  dsimp only [F]
  constructor
  · nlinarith only [h₂,mul_le_mul_of_nonneg_right hla hg.le]
  · have hz := mul_le_mul_of_nonneg_right hg1.le (mul_nonneg hp.le (Real.rpow_nonneg (hM.le.trans hl) (γ-1)))
    nlinarith only [h₁,hha,hz]

/-- A negative stationary mode is counted without an additive endpoint error. -/
theorem rs_dual_modes_card {S : Finset (ℕ × ℕ)} {u : ℕ × ℕ → ℝ} {γ U M lo hi : ℝ}
    (hg : 0 < γ) (hg1 : γ < 1) (hU : 0 < U) (hM : 0 < M)
    (hu : ∀ p ∈ S, U ≤ u p ∧ u p ≤ 2*U) (hl : M ≤ lo) (hh : hi ≤ 2*M) (hlh : lo ≤ hi) :
    ((dualModes S u γ lo hi).card:ℝ) ≤ 2*(U*M^(γ-1)) := by
  let F := U*M^(γ-1)
  have hF : 0 < F := mul_pos hU (Real.rpow_pos_of_pos hM _)
  have hs : dualModes S u γ lo hi ⊆ Icc (-⌊2*F⌋) (-1:ℤ) := by
    intro ν hν
    obtain ⟨p,hp,hpν⟩ := mem_biUnion.mp hν
    obtain ⟨h₁,h₂⟩ := rs_stationary_frequency_range hg hg1 hU hM (hu p hp).1 (hu p hp).2 hl hh hlh hpν
    have h₃ : 0 < -(ν:ℝ) := lt_of_lt_of_le (by change 0 < γ*F/2; positivity) h₁
    have hn : ν < 0 := by exact_mod_cast (neg_pos.mp h₃)
    have hj : -ν ≤ ⌊2*F⌋ := Int.le_floor.mpr (by simpa only [Int.cast_neg] using h₂)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hcard := card_le_card hs
  have hfloor : 0 ≤ ⌊2*F⌋ := Int.floor_nonneg.mpr (by positivity)
  rw [Int.card_Icc] at hcard
  have hbound : ((dualModes S u γ lo hi).card:ℤ) ≤ ⌊2*F⌋ := by omega
  exact (show ((dualModes S u γ lo hi).card:ℝ) ≤ (⌊2*F⌋:ℤ) by exact_mod_cast hbound).trans (Int.floor_le _)

def rsModeSumConstant (γ : ℝ) : ℝ :=
  2*(γ^((2-γ)/(2*(1-γ))) / Real.sqrt (γ*(1-γ)))*(γ/2)^((γ-2)/(2*(1-γ)))

/-- Summing stationary amplitudes times the power of the gap costs the
    square root of the physical phase scale. -/
theorem rs_mode_amplitude_sum {S : Finset (ℕ × ℕ)} {u : ℕ × ℕ → ℝ} {γ U M lo hi : ℝ}
    (hg : 0 < γ) (hg1 : γ < 1) (hU : 0 < U) (hM : 0 < M)
    (hu : ∀ p ∈ S, U ≤ u p ∧ u p ≤ 2*U) (hl : M ≤ lo) (hh : hi ≤ 2*M) (hlh : lo ≤ hi) :
    (∑ ν ∈ dualModes S u γ lo hi, |modeFactor γ ν|)*U^dualExponent γ ≤
      rsModeSumConstant γ*(U*M^γ)^((1:ℝ)/2) := by
  let F := U*M^(γ-1)
  let e := (γ-2)/(2*(1-γ))
  let q := dualExponent γ
  let B := γ^((2-γ)/(2*(1-γ))) / Real.sqrt (γ*(1-γ))
  have hF : 0 < F := mul_pos hU (Real.rpow_pos_of_pos hM _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have he : e ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have ha (ν : ℤ) (hν : ν ∈ dualModes S u γ lo hi) : |modeFactor γ ν| ≤ B*(γ/2*F)^e := by
    obtain ⟨p,hp,hpν⟩ := mem_biUnion.mp hν
    obtain ⟨hn,_⟩ := rs_stationary_frequency_range hg hg1 hU hM (hu p hp).1 (hu p hp).2 hl hh hlh hpν
    have hf0 : 0 < γ/2*F := by positivity
    have hnf : γ/2*F ≤ -(ν:ℝ) := by change γ*F/2 ≤ _ at hn; linarith only [hn]
    have hnp := hf0.trans_le hnf
    change |B*(-(ν:ℝ))^e| ≤ _
    rw [abs_of_nonneg (mul_nonneg hB (Real.rpow_nonneg hnp.le _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hf0 hnf he) hB
  have hsum := sum_le_sum ha
  rw [sum_const,nsmul_eq_mul] at hsum
  have hc := rs_dual_modes_card hg hg1 hU hM hu hl hh hlh
  have hk := mul_le_mul_of_nonneg_right hc (mul_nonneg hB (Real.rpow_nonneg (by positivity : 0 ≤ γ/2*F) e))
  have h1 : 1+e+q=(1:ℝ)/2 := by dsimp [e,q,dualExponent]; field_simp [(sub_pos.mpr hg1).ne']; ring
  have h2 : (γ-1)*(1+e)=γ*((1:ℝ)/2) := by dsimp [e]; field_simp [(sub_pos.mpr hg1).ne']; ring
  have hs : F * F^e * U^q = (U*M^γ)^((1:ℝ)/2) := by
    rw [show F*F^e=F^(1+e) by rw [Real.rpow_add hF,Real.rpow_one]]
    dsimp only [F]
    rw [Real.mul_rpow hU.le (Real.rpow_nonneg hM.le _),← Real.rpow_mul hM.le,h2]
    calc
      _ = (U^(1+e)*U^q)*M^(γ*((1:ℝ)/2)) := by ring
      _ = _ := by rw [← Real.rpow_add hU,h1,Real.mul_rpow hU.le (Real.rpow_nonneg hM.le _),← Real.rpow_mul hM.le]
  calc
    _ ≤ (2*F*(B*(γ/2*F)^e))*U^q := mul_le_mul_of_nonneg_right (hsum.trans hk) (Real.rpow_nonneg hU.le _)
    _ = (2*B*(γ/2)^e)*(F*F^e*U^q) := by rw [Real.mul_rpow (by positivity : 0 ≤ γ/2) hF.le]; ring
    _ = _ := by rw [hs]; rfl

end
end RivatSargos2001


