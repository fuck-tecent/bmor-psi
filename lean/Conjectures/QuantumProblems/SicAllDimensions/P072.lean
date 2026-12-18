import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.QuantumProblems.SicAllDimensions.P016
import Conjectures.QuantumProblems.SicAllDimensions.P020
import Conjectures.QuantumProblems.SicAllDimensions.P027
import Conjectures.QuantumProblems.SicAllDimensions.P071

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Topology
namespace SIC
def principalFaddeev (d : ℕ) (m n : ℤ) (z : ℂ) : ℂ :=
  faddeevS (z / (principalRoot d : ℂ) ^ 2 - n) (principalRoot d) *
    faddeevS (z / (principalRoot d : ℂ)) (principalRoot d) *
    faddeevS (z + m * (principalRoot d : ℂ)) (principalRoot d)
structure PrincipalFaddeevGammaRegular (d : ℕ) (m n : ℤ) (z : ℂ) : Prop where
  first : barnesDoubleGammaInv ((principalRoot d : ℂ) -
    (z / (principalRoot d : ℂ) ^ 2 - n)) 1 (principalRoot d) ≠ 0
  middle : barnesDoubleGammaInv ((principalRoot d : ℂ) -
    z / (principalRoot d : ℂ)) 1 (principalRoot d) ≠ 0
  last : barnesDoubleGammaInv ((principalRoot d : ℂ) -
    (z + m * (principalRoot d : ℂ))) 1 (principalRoot d) ≠ 0
set_option maxHeartbeats 1000000 in
theorem principalFaddeevGammaRegular_zero (d : ℕ) (hd : 3 < d) :
    PrincipalFaddeevGammaRegular d 0 0 0 := by
  have hρpos := principalRoot_pos d hd
  have hρ := ofReal_principalRoot_mem_slitPlane d hd
  have hden : barnesDoubleGammaInv (principalRoot d) 1 (principalRoot d) ≠ 0 :=
    barnesDoubleGammaInv_ne_zero_of_re_pos _ _ hρ hρpos.le hρpos
  constructor <;> simpa using hden
set_option maxHeartbeats 1000000 in
theorem analyticAt_principalFaddeev (d : ℕ) (hd : 3 < d)
    (m n : ℤ) (z : ℂ) (hz : PrincipalFaddeevGammaRegular d m n z) :
    AnalyticAt ℂ (principalFaddeev d m n) z := by
  let ρ : ℂ := principalRoot d
  have hρ := ofReal_principalRoot_mem_slitPlane d hd
  exact ((analyticAt_faddeevS _ ρ hρ hz.first).comp
    (f := fun w : ℂ => w / ρ ^ 2 - n) (by fun_prop)).mul
    ((analyticAt_faddeevS _ ρ hρ hz.middle).comp
      (f := fun w : ℂ => w / ρ) (by fun_prop)) |>.mul
    ((analyticAt_faddeevS _ ρ hρ hz.last).comp
      (f := fun w : ℂ => w + m * ρ) (by fun_prop))
set_option maxHeartbeats 1000000 in
theorem meromorphicAt_principalFaddeev (d : ℕ) (hd : 3 < d)
    (m n : ℤ) (z : ℂ) : MeromorphicAt (principalFaddeev d m n) z := by
  let ρ : ℂ := principalRoot d
  have hρ : ρ ∈ Complex.slitPlane := ofReal_principalRoot_mem_slitPlane d hd
  have h₂ : MeromorphicAt (fun w : ℂ => faddeevS (w / ρ ^ 2 - n) ρ) z := by
    have ha : AnalyticAt ℂ (fun w : ℂ => w / ρ ^ 2 - n) z :=
      (analyticAt_id.div_const).sub analyticAt_const
    exact (meromorphicAt_faddeevS (z / ρ ^ 2 - n) ρ hρ).comp_analyticAt
      (g := fun w : ℂ => w / ρ ^ 2 - n) ha
  have h₁ : MeromorphicAt (fun w : ℂ => faddeevS (w / ρ) ρ) z := by
    have ha : AnalyticAt ℂ (fun w : ℂ => w / ρ) z := analyticAt_id.div_const
    exact (meromorphicAt_faddeevS (z / ρ) ρ hρ).comp_analyticAt
      (g := fun w : ℂ => w / ρ) ha
  have h₀ : MeromorphicAt (fun w : ℂ => faddeevS (w + m * ρ) ρ) z := by
    have ha : AnalyticAt ℂ (fun w : ℂ => w + m * ρ) z :=
      analyticAt_id.add analyticAt_const
    exact (meromorphicAt_faddeevS (z + m * ρ) ρ hρ).comp_analyticAt
      (g := fun w : ℂ => w + m * ρ) ha
  exact (h₂.mul h₁).mul h₀
set_option maxHeartbeats 1000000 in
private lemma principalFaddeev_right_phase (d : ℕ) (hd : 3 < d)
    (n : ℤ) (z : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I *
        ((z / (principalRoot d : ℂ) ^ 2 - n) / (principalRoot d : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I *
        (z / (principalJacobiFactor d : ℂ) + n * (principalRoot d : ℂ))) := by
  let ρ : ℂ := principalRoot d
  have hρ : ρ ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hsum : ρ + ρ⁻¹ = (d : ℂ) - 1 := ofReal_principalRoot_add_inv d hd
  have hj : (principalJacobiFactor d : ℂ) = ρ ^ 3 := by
    dsimp only [ρ]
    exact_mod_cast principalJacobiFactor_eq_principalRoot_pow_three d hd
  apply exp_two_pi_I_eq_of_sub_intCast _ _ (-n * ((d : ℤ) - 1))
  rw [hj]
  calc
    (z / ρ ^ 2 - (n : ℂ)) / ρ - (z / ρ ^ 3 + (n : ℂ) * ρ) =
        -(n : ℂ) * (ρ + ρ⁻¹) := by field_simp [hρ]; ring
    _ = ((-n * ((d : ℤ) - 1) : ℤ) : ℂ) := by rw [hsum]; push_cast; ring
set_option maxHeartbeats 1000000 in
private lemma principalFaddeev_den_ne_zero (d : ℕ) (hd : 3 < d)
    (w : ℂ) (hw : w.im ≠ 0) (a b : ℤ) :
    barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (w + a * (principalRoot d : ℂ) + b))
      1 (principalRoot d) ≠ 0 := by
  have hρpos := principalRoot_pos d hd
  apply faddeevS_denominator_ne_zero_of_im_ne_zero _ _ hρpos
  simpa [Complex.mul_im] using hw
set_option maxHeartbeats 1000000 in
private lemma principalFaddeev_div_im_ne_zero (d : ℕ) (hd : 3 < d)
    (z : ℂ) (hz : z.im ≠ 0) (k : ℕ) :
    (z / (principalRoot d : ℂ) ^ k).im ≠ 0 := by
  simpa only [← Complex.ofReal_pow, Complex.div_ofReal_im] using
    div_ne_zero hz (pow_ne_zero k (ne_of_gt (principalRoot_pos d hd)))
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_index_add_one_left (d : ℕ) (hd : 3 < d)
    (m n : ℤ) (z : ℂ)
    (hzτ : barnesDoubleGammaInv
      (-(z + m * (principalRoot d : ℂ))) 1 (principalRoot d) ≠ 0) :
    principalFaddeev d (m + 1) n z *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (z + m * (principalRoot d : ℂ)))) =
      principalFaddeev d m n z := by
  let ρ : ℂ := principalRoot d
  have hρ : ρ ∈ Complex.slitPlane := ofReal_principalRoot_mem_slitPlane d hd
  have hshift := faddeevS_add_tau (z + m * ρ) ρ hρ hzτ
  simp only [principalFaddeev, Int.cast_add, Int.cast_one]
  rw [show z + ((m : ℂ) + 1) * ρ = (z + m * ρ) + ρ by ring]
  calc
    (faddeevS (z / ρ ^ 2 - n) ρ * faddeevS (z / ρ) ρ *
        faddeevS ((z + m * ρ) + ρ) ρ) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (z + m * ρ))) =
      (faddeevS (z / ρ ^ 2 - n) ρ * faddeevS (z / ρ) ρ) *
        (faddeevS ((z + m * ρ) + ρ) ρ *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (z + m * ρ)))) := by ring
    _ = _ := by rw [hshift]
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_index_add_one_right (d : ℕ) (hd : 3 < d)
    (m n : ℤ) (z : ℂ)
    (hz : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (z / (principalRoot d : ℂ) ^ 2 - n))
      1 (principalRoot d) ≠ 0) :
    principalFaddeev d m (n + 1) z =
      (1 - Complex.exp (2 * Real.pi * Complex.I *
        (z / (principalJacobiFactor d : ℂ) + n * (principalRoot d : ℂ)))) *
          principalFaddeev d m n z := by
  let ρ : ℂ := principalRoot d
  have hρ : ρ ∈ Complex.slitPlane := ofReal_principalRoot_mem_slitPlane d hd
  have hden : barnesDoubleGammaInv
      (ρ - (z / ρ ^ 2 - (n + 1 : ℤ)) - 1) 1 ρ ≠ 0 := by
    change barnesDoubleGammaInv (ρ - (z / ρ ^ 2 - n)) 1 ρ ≠ 0 at hz
    simpa only [show ρ - (z / ρ ^ 2 - (n + 1 : ℤ)) - 1 =
        ρ - (z / ρ ^ 2 - n) by push_cast; ring] using hz
  have hshift := faddeevS_add_one (z / ρ ^ 2 - (n + 1 : ℤ)) ρ hρ hden
  have hn : z / ρ ^ 2 - (n + 1 : ℤ) + 1 = z / ρ ^ 2 - n := by push_cast; ring
  rw [hn, principalFaddeev_right_phase d hd n z] at hshift
  simp only [principalFaddeev]
  rw [← hshift]
  ring
section PrincipalFaddeevPaths
variable (d : ℕ)

set_option maxHeartbeats 1000000 in
private lemma principalFaddeev_transfer_pair (hd : 3 < d)
    (u v : ℂ) (k r : ℤ)
    (huv : u - v / (principalRoot d : ℂ) = k)
    (hu : barnesDoubleGammaInv ((principalRoot d : ℂ) - (u + (max r 0 : ℤ) * (principalRoot d : ℂ))) 1 (principalRoot d : ℂ) ≠ 0)
    (hv : barnesDoubleGammaInv ((principalRoot d : ℂ) - (v - (min r 0 : ℤ))) 1 (principalRoot d : ℂ) ≠ 0) :
    faddeevS (u + r * (principalRoot d : ℂ)) (principalRoot d : ℂ) * faddeevS (v - r) (principalRoot d : ℂ) =
      faddeevS u (principalRoot d : ℂ) * faddeevS v (principalRoot d : ℂ) := by
  have hρ : (principalRoot d : ℂ) ∈ Complex.slitPlane := ofReal_principalRoot_mem_slitPlane d hd
  have hsum : (principalRoot d : ℂ) + (principalRoot d : ℂ)⁻¹ = (d : ℂ) - 1 := ofReal_principalRoot_add_inv d hd
  exact faddeevS_transfer_int u v (principalRoot d : ℂ) (principalRoot d : ℂ) k
    ((d : ℤ) - 1) r hρ hρ
    (by simpa only [one_div, Int.cast_sub, Int.cast_natCast, Int.cast_one] using hsum)
    huv hu hv
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_eq_indices (hd : 3 < d)
    (m n m₁ m₂ : ℤ) (z : ℂ)
    (h₂ : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (z / (principalRoot d : ℂ) ^ 2 + (max m₁ 0 : ℤ) * (principalRoot d : ℂ) - n)) 1 (principalRoot d : ℂ) ≠ 0)
    (h₁ : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (z / (principalRoot d : ℂ) - (min m₁ 0 : ℤ))) 1 (principalRoot d : ℂ) ≠ 0)
    (h₁' : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (z / (principalRoot d : ℂ) + (max m₂ 0 : ℤ) * (principalRoot d : ℂ) - m₁)) 1 (principalRoot d : ℂ) ≠ 0)
    (h₀ : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (z + m * (principalRoot d : ℂ) - (min m₂ 0 : ℤ))) 1 (principalRoot d : ℂ) ≠ 0) :
    principalFaddeev d m n z =
      faddeevS (z / (principalRoot d : ℂ) ^ 2 + m₁ * (principalRoot d : ℂ) - n) (principalRoot d : ℂ) *
        faddeevS (z / (principalRoot d : ℂ) + m₂ * (principalRoot d : ℂ) - m₁) (principalRoot d : ℂ) *
        faddeevS (z + m * (principalRoot d : ℂ) - m₂) (principalRoot d : ℂ) := by
  have hρ0 : (principalRoot d : ℂ) ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hphase₁ : (z / (principalRoot d : ℂ) ^ 2 - (n : ℂ)) - (z / (principalRoot d : ℂ)) / (principalRoot d : ℂ) = ((-n : ℤ) : ℂ) := by
    simp only [Int.cast_neg]; field_simp [hρ0]; ring
  have hphase₂ : (z / (principalRoot d : ℂ) - (m₁ : ℂ)) - (z + m * (principalRoot d : ℂ)) / (principalRoot d : ℂ) = ((-m₁-m : ℤ) : ℂ) := by
    simp only [Int.cast_sub, Int.cast_neg]; field_simp [hρ0]; ring
  have h₂' : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - ((z / (principalRoot d : ℂ) ^ 2 - n) + (max m₁ 0 : ℤ) * (principalRoot d : ℂ))) 1 (principalRoot d : ℂ) ≠ 0 := by
    convert h₂ using 1; ring_nf
  have h₁'' : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - ((z / (principalRoot d : ℂ) - m₁) + (max m₂ 0 : ℤ) * (principalRoot d : ℂ))) 1 (principalRoot d : ℂ) ≠ 0 := by
    convert h₁' using 1; ring_nf
  have hfirst := principalFaddeev_transfer_pair d hd
    (z / (principalRoot d : ℂ) ^ 2 - n) (z / (principalRoot d : ℂ)) (-n) m₁ hphase₁ h₂' h₁
  have hsecond := principalFaddeev_transfer_pair d hd
    (z / (principalRoot d : ℂ) - m₁) (z + m * (principalRoot d : ℂ)) (-m₁-m) m₂ hphase₂ h₁'' h₀
  simp only [principalFaddeev]
  calc
    _ = (faddeevS (z / (principalRoot d : ℂ) ^ 2 - n + m₁ * (principalRoot d : ℂ)) (principalRoot d : ℂ) * faddeevS (z / (principalRoot d : ℂ) - m₁) (principalRoot d : ℂ)) *
        faddeevS (z + m * (principalRoot d : ℂ)) (principalRoot d : ℂ) := by rw [hfirst]
    _ = faddeevS (z / (principalRoot d : ℂ) ^ 2 - n + m₁ * (principalRoot d : ℂ)) (principalRoot d : ℂ) *
        (faddeevS (z / (principalRoot d : ℂ) - m₁ + m₂ * (principalRoot d : ℂ)) (principalRoot d : ℂ) *
          faddeevS (z + m * (principalRoot d : ℂ) - m₂) (principalRoot d : ℂ)) := by rw [mul_assoc, hsecond]
    _ = _ := by
      rw [show z / (principalRoot d : ℂ) ^ 2 - (n : ℂ) + m₁ * (principalRoot d : ℂ) = z / (principalRoot d : ℂ) ^ 2 + m₁ * (principalRoot d : ℂ) - n by ring,
          show z / (principalRoot d : ℂ) - (m₁ : ℂ) + m₂ * (principalRoot d : ℂ) = z / (principalRoot d : ℂ) + m₂ * (principalRoot d : ℂ) - m₁ by ring,
          ← mul_assoc]
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_indices_add (hd : 3 < d)
    (m n k : ℤ) (z : ℂ)
    (hphase : Complex.exp (2 * Real.pi * Complex.I * (z + m * (principalRoot d : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I *
        (z / (principalJacobiFactor d : ℂ) + n * (principalRoot d : ℂ))))
    (h₀ : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (z + (m + max k 0 : ℤ) * (principalRoot d : ℂ))) 1 (principalRoot d : ℂ) ≠ 0)
    (h₂ : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (z / (principalRoot d : ℂ) ^ 2 - (n + min k 0 : ℤ))) 1 (principalRoot d : ℂ) ≠ 0) :
    principalFaddeev d (m + k) (n + k) z =
      principalFaddeev d m n z := by
  let u : ℂ := z + m * (principalRoot d : ℂ)
  let v : ℂ := z / (principalRoot d : ℂ) ^ 2 - n
  have hphase' : Complex.exp (2 * Real.pi * Complex.I * u) =
      Complex.exp (2 * Real.pi * Complex.I * (v / (principalRoot d : ℂ))) := by
    exact hphase.trans (principalFaddeev_right_phase d hd n z).symm
  obtain ⟨a, ha⟩ := Complex.exp_eq_exp_iff_exists_int.mp hphase'
  have hfactor : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hgap : u - v / (principalRoot d : ℂ) = (a : ℂ) := by
    apply mul_left_cancel₀ hfactor
    linear_combination ha
  have h₀' : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (u + (max k 0 : ℤ) * (principalRoot d : ℂ))) 1 (principalRoot d : ℂ) ≠ 0 := by
    convert h₀ using 1; dsimp [u]; push_cast; ring_nf
  have h₂' : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (v - (min k 0 : ℤ))) 1 (principalRoot d : ℂ) ≠ 0 := by
    convert h₂ using 1; dsimp [v]; push_cast; ring_nf
  have htransfer := principalFaddeev_transfer_pair d hd u v a k hgap h₀' h₂'
  calc
    _ = (faddeevS (u + k * (principalRoot d : ℂ)) (principalRoot d : ℂ) * faddeevS (v - k) (principalRoot d : ℂ)) *
        faddeevS (z / (principalRoot d : ℂ)) (principalRoot d : ℂ) := by dsimp [principalFaddeev, u, v]; push_cast; ring_nf
    _ = principalFaddeev d m n z := by
      rw [htransfer]
      dsimp [principalFaddeev, u, v]
      ring
set_option maxHeartbeats 1000000 in
private lemma principalFaddeev_unit_root_identity (hd : 3 < d) :
    (1 - (d : ℂ)) * (principalRoot d : ℂ) + (d : ℂ) * ((d : ℂ) - 2) = 1 / (principalRoot d : ℂ) ^ 2 := by
  have hρ : (principalRoot d : ℂ) ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hsum : (principalRoot d : ℂ) + (principalRoot d : ℂ)⁻¹ = (d : ℂ) - 1 := ofReal_principalRoot_add_inv d hd
  have hd' : (d : ℂ) = (principalRoot d : ℂ) + (principalRoot d : ℂ)⁻¹ + 1 := by linear_combination -hsum
  rw [hd']
  field_simp [hρ]
  ring
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_add_one (hd : 3 < d)
    (m n : ℤ) (z : ℂ)
    (h₂ : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (z / (principalRoot d : ℂ) ^ 2 + (max (1 - (d : ℤ)) 0 : ℤ) * (principalRoot d : ℂ) -
        (n - (d : ℤ) * ((d : ℤ) - 2) : ℤ))) 1 (principalRoot d : ℂ) ≠ 0)
    (h₁ : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (z / (principalRoot d : ℂ) - (min (1 - (d : ℤ)) 0 : ℤ))) 1 (principalRoot d : ℂ) ≠ 0)
    (h₁' : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (z / (principalRoot d : ℂ) + (max (-1 : ℤ) 0 : ℤ) * (principalRoot d : ℂ) - (1 - (d : ℤ) : ℤ))) 1 (principalRoot d : ℂ) ≠ 0)
    (h₀ : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (z + m * (principalRoot d : ℂ) - (min (-1 : ℤ) 0 : ℤ))) 1 (principalRoot d : ℂ) ≠ 0) :
    principalFaddeev d m n (z + 1) =
      principalFaddeev d m (n - (d : ℤ) * ((d : ℤ) - 2)) z := by
  have hsum : (principalRoot d : ℂ) + (principalRoot d : ℂ)⁻¹ = (d : ℂ) - 1 := ofReal_principalRoot_add_inv d hd
  have hunit₂ : (1 - (d : ℂ)) * (principalRoot d : ℂ) + (d : ℂ) * ((d : ℂ) - 2) = 1 / (principalRoot d : ℂ) ^ 2 :=
    principalFaddeev_unit_root_identity d hd
  have hunit₁ : -(principalRoot d : ℂ) - (1 - (d : ℂ)) = 1 / (principalRoot d : ℂ) := by
    rw [one_div]
    linear_combination -hsum
  have harg₂ : z / (principalRoot d : ℂ) ^ 2 + (1 - (d : ℤ) : ℤ) * (principalRoot d : ℂ) -
      (n - (d : ℤ) * ((d : ℤ) - 2) : ℤ) = (z + 1) / (principalRoot d : ℂ) ^ 2 - n := by
    push_cast
    rw [add_div]
    linear_combination hunit₂
  have harg₁ : z / (principalRoot d : ℂ) + (-1 : ℤ) * (principalRoot d : ℂ) - (1 - (d : ℤ) : ℤ) =
      (z + 1) / (principalRoot d : ℂ) := by
    push_cast
    rw [add_div]
    linear_combination hunit₁
  have hindices := principalFaddeev_eq_indices d hd m
    (n - (d : ℤ) * ((d : ℤ) - 2)) (1 - (d : ℤ)) (-1) z h₂ h₁ h₁' h₀
  rw [hindices]
  simp only [principalFaddeev]
  rw [← harg₂, ← harg₁]
  congr 2
  norm_num
  ring
set_option maxHeartbeats 1000000 in
private lemma principalFaddeev_period_first_argument (hd : 3 < d)
    (n : ℤ) (z : ℂ) :
    z / (principalRoot d : ℂ) ^ 2 - (n + 1 - (d : ℤ) : ℤ) + (-1 : ℤ) * (principalRoot d : ℂ) =
      (z + (principalRoot d : ℂ)) / (principalRoot d : ℂ) ^ 2 - n := by
  have hρ : (principalRoot d : ℂ) ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hsum : (principalRoot d : ℂ) + (principalRoot d : ℂ)⁻¹ = (d : ℂ) - 1 := ofReal_principalRoot_add_inv d hd
  have hρdiv : (principalRoot d : ℂ) / (principalRoot d : ℂ) ^ 2 = (principalRoot d : ℂ)⁻¹ := by field_simp [hρ]
  push_cast
  rw [add_div, hρdiv]
  linear_combination -hsum
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_add_principalRoot (hd : 3 < d)
    (m n : ℤ) (z : ℂ)
    (h₂ : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (z / (principalRoot d : ℂ) ^ 2 + (max (-1 : ℤ) 0 : ℤ) * (principalRoot d : ℂ) -
        (n + 1 - (d : ℤ) : ℤ))) 1 (principalRoot d : ℂ) ≠ 0)
    (h₁ : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - (z / (principalRoot d : ℂ) - (min (-1 : ℤ) 0 : ℤ))) 1 (principalRoot d : ℂ) ≠ 0) :
    principalFaddeev d m n (z + (principalRoot d : ℂ)) =
      principalFaddeev d (m + 1) (n + 1 - (d : ℤ)) z := by
  have hρ : (principalRoot d : ℂ) ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hphase : (z / (principalRoot d : ℂ) ^ 2 - (n + 1 - (d : ℤ) : ℤ)) - (z / (principalRoot d : ℂ)) / (principalRoot d : ℂ) =
      ((-(n + 1 - (d : ℤ)) : ℤ) : ℂ) := by
    push_cast
    field_simp [hρ]
    ring
  have h₂' : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - ((z / (principalRoot d : ℂ) ^ 2 - (n + 1 - (d : ℤ) : ℤ)) +
        (max (-1 : ℤ) 0 : ℤ) * (principalRoot d : ℂ))) 1 (principalRoot d : ℂ) ≠ 0 := by
    convert h₂ using 1; ring_nf
  have htransfer := principalFaddeev_transfer_pair d hd
    (z / (principalRoot d : ℂ) ^ 2 - (n + 1 - (d : ℤ) : ℤ)) (z / (principalRoot d : ℂ))
    (-(n + 1 - (d : ℤ))) (-1) hphase h₂' h₁
  have harg₂ : z / (principalRoot d : ℂ) ^ 2 - (n + 1 - (d : ℤ) : ℤ) + (-1 : ℤ) * (principalRoot d : ℂ) =
      (z + (principalRoot d : ℂ)) / (principalRoot d : ℂ) ^ 2 - n := principalFaddeev_period_first_argument d hd n z
  have harg₁ : z / (principalRoot d : ℂ) - (-1 : ℤ) = (z + (principalRoot d : ℂ)) / (principalRoot d : ℂ) := by
    push_cast
    field_simp [hρ]
    ring
  simp only [principalFaddeev, Int.cast_add, Int.cast_one]
  rw [← harg₂, ← harg₁, ← htransfer]
  congr 2
  ring
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_add_one_of_im_ne_zero (hd : 3 < d)
    (m n : ℤ) (z : ℂ) (hz : z.im ≠ 0) :
    principalFaddeev d m n (z + 1) =
      principalFaddeev d m (n - (d : ℤ) * ((d : ℤ) - 2)) z := by
  have hz₂ := principalFaddeev_div_im_ne_zero d hd z hz 2
  have hz₁ := principalFaddeev_div_im_ne_zero d hd z hz 1
  apply principalFaddeev_add_one d hd m n z
  · convert principalFaddeev_den_ne_zero d hd (z / (principalRoot d : ℂ) ^ 2) hz₂
      (max (1 - (d : ℤ)) 0) (-(n - (d : ℤ) * ((d : ℤ) - 2))) using 1;
      push_cast; ring_nf
  · convert principalFaddeev_den_ne_zero d hd (z / (principalRoot d : ℂ)) (by simpa using hz₁)
      0 (-(min (1 - (d : ℤ)) 0)) using 1; push_cast; ring_nf
  · convert principalFaddeev_den_ne_zero d hd (z / (principalRoot d : ℂ)) (by simpa using hz₁)
      (max (-1 : ℤ) 0) (-(1 - (d : ℤ))) using 1; push_cast; ring_nf
  · convert principalFaddeev_den_ne_zero d hd z hz m (-(min (-1 : ℤ) 0))
      using 1; push_cast; ring_nf
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_add_principalRoot_of_im_ne_zero (hd : 3 < d)
    (m n : ℤ) (z : ℂ) (hz : z.im ≠ 0) :
    principalFaddeev d m n (z + (principalRoot d : ℂ)) =
      principalFaddeev d (m + 1) (n + 1 - (d : ℤ)) z := by
  have hz₂ := principalFaddeev_div_im_ne_zero d hd z hz 2
  have hz₁ := principalFaddeev_div_im_ne_zero d hd z hz 1
  apply principalFaddeev_add_principalRoot d hd m n z
  · convert principalFaddeev_den_ne_zero d hd (z / (principalRoot d : ℂ) ^ 2) hz₂
      (max (-1 : ℤ) 0) (-(n + 1 - (d : ℤ))) using 1; push_cast; ring_nf
  · convert principalFaddeev_den_ne_zero d hd (z / (principalRoot d : ℂ)) (by simpa using hz₁)
      0 (-(min (-1 : ℤ) 0)) using 1; push_cast; ring_nf
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_index_add_one_left_of_im_ne_zero (hd : 3 < d)
    (m n : ℤ) (z : ℂ) (hz : z.im ≠ 0) :
    principalFaddeev d (m + 1) n z *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (z + m * (principalRoot d : ℂ)))) =
      principalFaddeev d m n z := by
  apply principalFaddeev_index_add_one_left d hd m n z
  convert principalFaddeev_den_ne_zero d hd z hz (m + 1) 0 using 1;
    push_cast; ring_nf
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_index_add_one_right_of_im_ne_zero (hd : 3 < d)
    (m n : ℤ) (z : ℂ) (hz : z.im ≠ 0) :
    principalFaddeev d m (n + 1) z =
      (1 - Complex.exp (2 * Real.pi * Complex.I *
        (z / (principalJacobiFactor d : ℂ) + n * (principalRoot d : ℂ)))) *
          principalFaddeev d m n z := by
  have hz₂ := principalFaddeev_div_im_ne_zero d hd z hz 2
  apply principalFaddeev_index_add_one_right d hd m n z
  convert principalFaddeev_den_ne_zero d hd (z / (principalRoot d : ℂ) ^ 2) hz₂ 0 (-n)
    using 1; push_cast; ring_nf
end PrincipalFaddeevPaths
set_option maxHeartbeats 1000000 in
private lemma principalFaddeev_im_ne_zero_eventually :
    ∀ᶠ w in 𝓝[≠] (Complex.I : ℂ), w.im ≠ 0 := by
  have hi : Complex.I.im ≠ 0 := by simp
  exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (Complex.continuous_im.continuousAt.eventually_ne hi)
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_add_one_eventuallyEq (d : ℕ) (hd : 3 < d)
    (m n : ℤ) (z : ℂ) :
    (fun w => principalFaddeev d m n (w + 1)) =ᶠ[𝓝[≠] z]
      (fun w => principalFaddeev d m (n - (d : ℤ) * ((d : ℤ) - 2)) w) := by
  refine MeromorphicOn.eventuallyEq_nhdsNE_of_isPreconnected
    (U := Set.univ) (x := Complex.I) (y := z) ?_ ?_ isPreconnected_univ
    (Set.mem_univ _) (Set.mem_univ _) ?_
  · intro w _
    exact (meromorphicAt_principalFaddeev d hd m n (w + 1)).comp_analyticAt
      (g := fun u : ℂ => u + 1) (by fun_prop)
  · intro w _
    exact meromorphicAt_principalFaddeev d hd m
      (n - (d : ℤ) * ((d : ℤ) - 2)) w
  · filter_upwards [principalFaddeev_im_ne_zero_eventually] with w hw
    exact principalFaddeev_add_one_of_im_ne_zero d hd m n w hw
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_add_principalRoot_eventuallyEq
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ) :
    (fun w => principalFaddeev d m n (w + principalRoot d)) =ᶠ[𝓝[≠] z]
      (fun w => principalFaddeev d (m + 1) (n + 1 - (d : ℤ)) w) := by
  refine MeromorphicOn.eventuallyEq_nhdsNE_of_isPreconnected
    (U := Set.univ) (x := Complex.I) (y := z) ?_ ?_ isPreconnected_univ
    (Set.mem_univ _) (Set.mem_univ _) ?_
  · intro w _
    exact (meromorphicAt_principalFaddeev d hd m n
      (w + principalRoot d)).comp_analyticAt
        (g := fun u : ℂ => u + principalRoot d) (by fun_prop)
  · intro w _
    exact meromorphicAt_principalFaddeev d hd (m + 1)
      (n + 1 - (d : ℤ)) w
  · filter_upwards [principalFaddeev_im_ne_zero_eventually] with w hw
    exact principalFaddeev_add_principalRoot_of_im_ne_zero d hd m n w hw
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_index_add_one_left_eventuallyEq
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ) :
    (fun w => principalFaddeev d (m + 1) n w *
      (1 - Complex.exp (2 * Real.pi * Complex.I *
        (w + m * (principalRoot d : ℂ))))) =ᶠ[𝓝[≠] z]
      (fun w => principalFaddeev d m n w) := by
  refine MeromorphicOn.eventuallyEq_nhdsNE_of_isPreconnected
    (U := Set.univ) (x := Complex.I) (y := z) ?_ ?_ isPreconnected_univ
    (Set.mem_univ _) (Set.mem_univ _) ?_
  · intro w _
    have hf : AnalyticAt ℂ (fun u : ℂ => 1 - Complex.exp
        (2 * Real.pi * Complex.I * (u + m * (principalRoot d : ℂ)))) w := by fun_prop
    exact (meromorphicAt_principalFaddeev d hd (m + 1) n w).mul
      hf.meromorphicAt
  · intro w _
    exact meromorphicAt_principalFaddeev d hd m n w
  · filter_upwards [principalFaddeev_im_ne_zero_eventually] with w hw
    exact principalFaddeev_index_add_one_left_of_im_ne_zero d hd m n w hw
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_index_add_one_right_eventuallyEq
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ) :
    (fun w => principalFaddeev d m (n + 1) w) =ᶠ[𝓝[≠] z]
      (fun w => (1 - Complex.exp (2 * Real.pi * Complex.I *
        (w / (principalJacobiFactor d : ℂ) + n * (principalRoot d : ℂ)))) *
          principalFaddeev d m n w) := by
  refine MeromorphicOn.eventuallyEq_nhdsNE_of_isPreconnected
    (U := Set.univ) (x := Complex.I) (y := z) ?_ ?_ isPreconnected_univ
    (Set.mem_univ _) (Set.mem_univ _) ?_
  · intro w _
    exact meromorphicAt_principalFaddeev d hd m (n + 1) w
  · intro w _
    have hf : AnalyticAt ℂ (fun u : ℂ => 1 - Complex.exp
        (2 * Real.pi * Complex.I *
          (u / (principalJacobiFactor d : ℂ) + n * (principalRoot d : ℂ)))) w := by
      fun_prop
    exact hf.meromorphicAt.mul (meromorphicAt_principalFaddeev d hd m n w)
  · filter_upwards [principalFaddeev_im_ne_zero_eventually] with w hw
    exact principalFaddeev_index_add_one_right_of_im_ne_zero d hd m n w hw
end SIC
end
end

section
noncomputable section
open Filter
open scoped Topology
namespace SIC
set_option maxHeartbeats 1000000 in
private lemma principal_div_coordinates (d : ℕ) (hd : 3 < d) (k l : ℤ) :
    (((k : ℂ) * (principalRoot d : ℂ) + l) / (principalRoot d : ℂ)) =
      ((-l : ℤ) : ℂ) * (principalRoot d : ℂ) +
        ((k + ((d : ℤ) - 1) * l : ℤ) : ℂ) := by
  let ρ : ℂ := principalRoot d
  have hinv : ρ⁻¹ = (d : ℂ) - 1 - ρ := ofReal_principalRoot_inv d hd
  change ((k : ℂ) * ρ + l) / ρ =
    ((-l : ℤ) : ℂ) * ρ + ((k + ((d : ℤ) - 1) * l : ℤ) : ℂ)
  have hquad : ρ ^ 2 - ((d : ℂ) - 1) * ρ + 1 = 0 :=
    ofReal_principalRoot_quadratic d hd
  rw [div_eq_mul_inv, hinv]
  push_cast
  linear_combination -(k : ℂ) * hquad
set_option maxHeartbeats 1000000 in
private lemma principal_div_sq_coordinates (d : ℕ) (hd : 3 < d) (k l : ℤ) :
    (((k : ℂ) * (principalRoot d : ℂ) + l) / (principalRoot d : ℂ) ^ 2) =
      ((-k - ((d : ℤ) - 1) * l : ℤ) : ℂ) * (principalRoot d : ℂ) +
        (((d : ℤ) - 1) * k + (((d : ℤ) - 1) ^ 2 - 1) * l : ℤ) := by
  let ρ : ℂ := principalRoot d
  calc
    ((k : ℂ) * ρ + l) / ρ ^ 2 = (((k : ℂ) * ρ + l) / ρ) / ρ := by
      rw [pow_two, div_mul_eq_div_div]
    _ = (((-l : ℤ) : ℂ) * ρ +
        ((k + ((d : ℤ) - 1) * l : ℤ) : ℂ)) / ρ := by
      rw [principal_div_coordinates d hd]
    _ = ((-(k + ((d : ℤ) - 1) * l) : ℤ) : ℂ) * ρ +
        ((-l + ((d : ℤ) - 1) * (k + ((d : ℤ) - 1) * l) : ℤ) : ℂ) := by
      exact principal_div_coordinates d hd (-l) (k + ((d : ℤ) - 1) * l)
    _ = _ := by push_cast; ring
set_option maxHeartbeats 1000000 in
private lemma principal_order_sum (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ) :
    meromorphicOrderAt (principalFaddeev d m n) z =
      meromorphicOrderAt (fun w : ℂ => faddeevS w (principalRoot d))
        (z / (principalRoot d : ℂ) ^ 2 - n) +
      meromorphicOrderAt (fun w : ℂ => faddeevS w (principalRoot d))
        (z / (principalRoot d : ℂ)) +
      meromorphicOrderAt (fun w : ℂ => faddeevS w (principalRoot d))
        (z + m * (principalRoot d : ℂ)) := by
  let ρ : ℂ := principalRoot d
  have hρ : ρ ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hslit : ρ ∈ Complex.slitPlane := ofReal_principalRoot_mem_slitPlane d hd
  have h₂ := meromorphicAt_faddeevS_div_add ρ hslit (ρ ^ 2) (-n) z
  have h₁ := meromorphicAt_faddeevS_div_add ρ hslit ρ 0 z
  have h₀ := meromorphicAt_faddeevS_div_add ρ hslit 1 (m * ρ) z
  unfold principalFaddeev
  simp only [sub_eq_add_neg]
  change meromorphicOrderAt
    ((fun w : ℂ => faddeevS (w / ρ ^ 2 + -n) ρ) *
     (fun w : ℂ => faddeevS (w / ρ) ρ) *
     (fun w : ℂ => faddeevS (w + m * ρ) ρ)) z = _
  rw [meromorphicOrderAt_mul (h₂.mul (by simpa only [add_zero] using h₁))
      (by simpa only [div_one] using h₀),
    meromorphicOrderAt_mul h₂ (by simpa only [add_zero] using h₁)]
  rw [meromorphicOrderAt_faddeevS_div_add ρ (ρ ^ 2) (-n) z (pow_ne_zero _ hρ),
    show meromorphicOrderAt (fun w : ℂ => faddeevS (w / ρ) ρ) z =
      meromorphicOrderAt (fun w : ℂ => faddeevS w ρ) (z / ρ) by
      simpa only [add_zero] using meromorphicOrderAt_faddeevS_div_add ρ ρ 0 z hρ,
    show meromorphicOrderAt (fun w : ℂ => faddeevS (w + m * ρ) ρ) z =
      meromorphicOrderAt (fun w : ℂ => faddeevS w ρ) (z + m * ρ) by
      simpa only [div_one] using meromorphicOrderAt_faddeevS_div_add ρ 1 (m * ρ) z one_ne_zero]
set_option maxHeartbeats 1000000 in
private lemma principal_indicator_cancellation (d : ℕ) (m n k l : ℤ) :
    ((if -k - ((d : ℤ) - 1) * l ≤ 0 then (1 : ℤ) else 0) -
       (if 0 ≤ ((d : ℤ) - 1) * k + (((d : ℤ) - 1) ^ 2 - 1) * l - n
        then 1 else 0)) +
      ((if -l ≤ 0 then (1 : ℤ) else 0) -
        (if 0 ≤ k + ((d : ℤ) - 1) * l then 1 else 0)) +
      ((if k + m ≤ 0 then (1 : ℤ) else 0) -
        (if 0 ≤ l then 1 else 0)) =
      ((if k + m ≤ 0 then (1 : ℤ) else 0) -
        (if (1 - (d : ℤ)) * k - (d : ℤ) * ((d : ℤ) - 2) * l + n ≤ 0
          then 1 else 0)) := by
  have h₁ : (-k - ((d : ℤ) - 1) * l ≤ 0) ↔
      (0 ≤ k + ((d : ℤ) - 1) * l) := by omega
  have h₂ : (-l ≤ 0) ↔ (0 ≤ l) := by omega
  have h₃ : (0 ≤ ((d : ℤ) - 1) * k + (((d : ℤ) - 1) ^ 2 - 1) * l - n) ↔
      ((1 - (d : ℤ)) * k - (d : ℤ) * ((d : ℤ) - 2) * l + n ≤ 0) := by
    constructor <;> intro h <;> nlinarith [h]
  simp only [h₁, h₂, h₃]
  ring
set_option maxHeartbeats 1000000 in
theorem meromorphicOrderAt_principalFaddeev_real_lattice (d : ℕ) (hd : 3 < d)
    (m n k l : ℤ) :
    meromorphicOrderAt (principalFaddeev d m n)
        ((k : ℂ) * (principalRoot d : ℂ) + l) =
      (((if k + m ≤ 0 then (1 : ℤ) else 0) -
        (if (1 - (d : ℤ)) * k - (d : ℤ) * ((d : ℤ) - 2) * l + n ≤ 0
          then 1 else 0) : ℤ) : WithTop ℤ) := by
  let ρ : ℂ := principalRoot d
  have hfirst : ((k : ℂ) * ρ + l) / ρ ^ 2 - n =
      ((-k - ((d : ℤ) - 1) * l : ℤ) : ℂ) * ρ +
        ((((d : ℤ) - 1) * k + (((d : ℤ) - 1) ^ 2 - 1) * l - n : ℤ) : ℂ) := by
    rw [principal_div_sq_coordinates d hd k l]
    push_cast
    ring
  have hmid := principal_div_coordinates d hd k l
  have hlast : (k : ℂ) * ρ + l + m * ρ = ((k + m : ℤ) : ℂ) * ρ + l := by
    push_cast
    ring
  rw [principal_order_sum d hd m n, hfirst, hmid, hlast]
  rw [meromorphicOrderAt_faddeevS_real_lattice (principalRoot d)
        (principalRoot_pos d hd) (principalRoot_irrational d hd)
        (-k - ((d : ℤ) - 1) * l)
        (((d : ℤ) - 1) * k + (((d : ℤ) - 1) ^ 2 - 1) * l - n),
      meromorphicOrderAt_faddeevS_real_lattice (principalRoot d)
        (principalRoot_pos d hd) (principalRoot_irrational d hd)
        (-l) (k + ((d : ℤ) - 1) * l),
      meromorphicOrderAt_faddeevS_real_lattice (principalRoot d)
        (principalRoot_pos d hd) (principalRoot_irrational d hd)
        (k + m) l]
  exact_mod_cast principal_indicator_cancellation d m n k l
set_option maxHeartbeats 1000000 in
theorem meromorphicOrderAt_principalFaddeev_pos_iff (d : ℕ) (hd : 3 < d)
    (m n k l : ℤ) :
    0 < meromorphicOrderAt (principalFaddeev d m n)
        ((k : ℂ) * (principalRoot d : ℂ) + l) ↔
      k + m ≤ 0 ∧
        0 < (1 - (d : ℤ)) * k - (d : ℤ) * ((d : ℤ) - 2) * l + n := by
  rw [meromorphicOrderAt_principalFaddeev_real_lattice d hd]
  norm_cast
  split_ifs <;> simp_all [Int.subNatNat, not_le]
set_option maxHeartbeats 1000000 in
theorem meromorphicOrderAt_principalFaddeev_neg_iff (d : ℕ) (hd : 3 < d)
    (m n k l : ℤ) :
    meromorphicOrderAt (principalFaddeev d m n)
        ((k : ℂ) * (principalRoot d : ℂ) + l) < 0 ↔
      0 < k + m ∧
        (1 - (d : ℤ)) * k - (d : ℤ) * ((d : ℤ) - 2) * l + n ≤ 0 := by
  rw [meromorphicOrderAt_principalFaddeev_real_lattice d hd]
  norm_cast
  split_ifs <;> simp_all [Int.subNatNat, not_le]
set_option maxHeartbeats 1000000 in
private lemma principal_not_mem_lattice_div (d : ℕ) (hd : 3 < d) (z : ℂ)
    (hz : ¬ IsPeriodLatticePoint (principalRoot d) z) :
    ¬ IsPeriodLatticePoint (principalRoot d) (z / (principalRoot d : ℂ)) := by
  have hden : fltDenominator (principalU d : Matrix (Fin 2) (Fin 2) ℤ)
      (principalRoot d : ℂ) = principalRoot d := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast fltDenominator_principalU_principalRoot d
  have hfix : flt (principalU d : Matrix (Fin 2) (Fin 2) ℤ) (principalRoot d : ℂ) =
      principalRoot d := flt_principalU_principalRoot_complex d hd
  have htransport := isPeriodLatticePoint_div_fltDenominator_iff (principalU d)
    (by rw [hden]; exact ofReal_principalRoot_ne_zero d hd) z
  simpa only [hden, hfix] using htransport.not.mpr hz
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_arguments_notMem_lattice (d : ℕ) (hd : 3 < d)
    (m n : ℤ) (z : ℂ) (hz : ¬ IsPeriodLatticePoint (principalRoot d) z) :
    ¬ IsPeriodLatticePoint (principalRoot d) (z / (principalRoot d : ℂ) ^ 2 - n) ∧
      ¬ IsPeriodLatticePoint (principalRoot d) (z / (principalRoot d : ℂ)) ∧
      ¬ IsPeriodLatticePoint (principalRoot d) (z + m * (principalRoot d : ℂ)) := by
  have hzmid := principal_not_mem_lattice_div d hd z hz
  have hzsq : ¬ IsPeriodLatticePoint (principalRoot d)
      (z / (principalRoot d : ℂ) ^ 2) := by
    simpa only [pow_two, div_mul_eq_div_div] using
      principal_not_mem_lattice_div d hd (z / (principalRoot d : ℂ)) hzmid
  have hzfirst : ¬ IsPeriodLatticePoint (principalRoot d)
      (z / (principalRoot d : ℂ) ^ 2 - n) := by
    simpa only [Int.cast_zero, zero_mul, add_zero, Int.cast_neg,
      sub_eq_add_neg] using
      (isPeriodLatticePoint_add_int_mul_add_int_iff
        (principalRoot d) (z / (principalRoot d : ℂ) ^ 2) 0 (-n)).not.mpr hzsq
  have hzlast : ¬ IsPeriodLatticePoint (principalRoot d)
      (z + m * (principalRoot d : ℂ)) := by
    simpa only [Int.cast_zero, add_zero] using
      (isPeriodLatticePoint_add_int_mul_add_int_iff
        (principalRoot d) z m 0).not.mpr hz
  exact ⟨hzfirst, hzmid, hzlast⟩
set_option maxHeartbeats 1000000 in
theorem principalFaddeevGammaRegular_of_notMem (d : ℕ) (hd : 3 < d)
    (m n : ℤ) (z : ℂ) (hz : ¬ IsPeriodLatticePoint (principalRoot d) z) :
    PrincipalFaddeevGammaRegular d m n z := by
  obtain ⟨hzfirst, hzmid, hzlast⟩ :=
    principalFaddeev_arguments_notMem_lattice d hd m n z hz
  have hslit : (principalRoot d : ℂ) ∈ Complex.slitPlane :=
    ofReal_principalRoot_mem_slitPlane d hd
  exact ⟨faddeevS_denominator_ne_zero_of_not_mem_lattice _ _ hslit hzfirst,
    faddeevS_denominator_ne_zero_of_not_mem_lattice _ _ hslit hzmid,
    faddeevS_denominator_ne_zero_of_not_mem_lattice _ _ hslit hzlast⟩
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_ne_zero_of_notMem (d : ℕ) (hd : 3 < d)
    (m n : ℤ) (z : ℂ) (hz : ¬ IsPeriodLatticePoint (principalRoot d) z) :
    principalFaddeev d m n z ≠ 0 := by
  obtain ⟨hzfirst, hzmid, hzlast⟩ :=
    principalFaddeev_arguments_notMem_lattice d hd m n z hz
  have hslit : (principalRoot d : ℂ) ∈ Complex.slitPlane :=
    ofReal_principalRoot_mem_slitPlane d hd
  unfold principalFaddeev
  exact mul_ne_zero
    (mul_ne_zero
      (faddeevS_ne_zero_of_not_mem_lattice _ _ hslit hzfirst)
      (faddeevS_ne_zero_of_not_mem_lattice _ _ hslit hzmid))
    (faddeevS_ne_zero_of_not_mem_lattice _ _ hslit hzlast)
set_option maxHeartbeats 1000000 in
theorem meromorphicOrderAt_principalFaddeev_eq_zero
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ)
    (hz : ¬ IsPeriodLatticePoint (principalRoot d) z) :
    meromorphicOrderAt (principalFaddeev d m n) z = 0 := by
  obtain ⟨hzfirst, hzmid, hzlast⟩ :=
    principalFaddeev_arguments_notMem_lattice d hd m n z hz
  rw [principal_order_sum d hd m n z,
    meromorphicOrderAt_faddeevS_eq_zero
      _ (principalRoot d) (principalRoot_pos d hd) hzfirst,
    meromorphicOrderAt_faddeevS_eq_zero
      _ (principalRoot d) (principalRoot_pos d hd) hzmid,
    meromorphicOrderAt_faddeevS_eq_zero
      _ (principalRoot d) (principalRoot_pos d hd) hzlast]
  simp
set_option maxHeartbeats 1000000 in
theorem meromorphicOrderAt_principalFaddeev_ne_top
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ) :
    meromorphicOrderAt (principalFaddeev d m n) z ≠ ⊤ := by
  by_cases hz : IsPeriodLatticePoint (principalRoot d) z
  · obtain ⟨L, K, hpoint⟩ := hz
    rw [hpoint]
    rw [show (L : ℂ) + (K : ℂ) * (principalRoot d : ℂ) =
      (K : ℂ) * (principalRoot d : ℂ) + L by ring,
      meromorphicOrderAt_principalFaddeev_real_lattice d hd m n K L]
    exact WithTop.coe_ne_top
  · rw [meromorphicOrderAt_principalFaddeev_eq_zero
      d hd m n z hz]
    exact WithTop.coe_ne_top
set_option maxHeartbeats 1000000 in
theorem meromorphicOrderAt_principalFaddeev_ge_neg_one (d : ℕ) (hd : 3 < d)
    (m n : ℤ) (z : ℂ) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (principalFaddeev d m n) z := by
  by_cases hlat : IsPeriodLatticePoint (principalRoot d : ℂ) z
  · rcases hlat with ⟨l, k, rfl⟩
    rw [show (l : ℂ) + (k : ℂ) * principalRoot d =
      (k : ℂ) * principalRoot d + l by ring,
      meromorphicOrderAt_principalFaddeev_real_lattice d hd m n k l]
    split_ifs <;> decide
  · rw [meromorphicOrderAt_principalFaddeev_eq_zero
      d hd m n z hlat]
    decide
set_option maxHeartbeats 1000000 in
theorem eventually_principalFaddeev_ne_zero
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ) :
    ∀ᶠ ζ in 𝓝[≠] z, principalFaddeev d m n ζ ≠ 0 := by
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (meromorphicAt_principalFaddeev d hd m n z)).mp
      (meromorphicOrderAt_principalFaddeev_ne_top d hd m n z)
end SIC
end
end

section
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
def principalFaddeevContinued (d : ℕ) (m n : ℤ) (z : ℂ) : ℂ :=
  toMeromorphicNFAt (principalFaddeev d m n) z z
set_option maxHeartbeats 1000000 in
private lemma meromorphicOn_principalFaddeev (d : ℕ) (hd : 3 < d)
    (m n : ℤ) : MeromorphicOn (principalFaddeev d m n) Set.univ :=
  fun z _ => meromorphicAt_principalFaddeev d hd m n z
set_option maxHeartbeats 1000000 in
theorem principalFaddeevContinued_eq_toMeromorphicNFOn
    (d : ℕ) (hd : 3 < d) (m n : ℤ) :
    principalFaddeevContinued d m n =
      toMeromorphicNFOn (principalFaddeev d m n) Set.univ := by
  funext z
  rw [principalFaddeevContinued,
    toMeromorphicNFOn_eq_toMeromorphicNFAt
      (meromorphicOn_principalFaddeev d hd m n) (Set.mem_univ z)]
set_option maxHeartbeats 1000000 in
theorem principalFaddeevContinued_meromorphicNFAt
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ) :
    MeromorphicNFAt (principalFaddeevContinued d m n) z := by
  rw [principalFaddeevContinued_eq_toMeromorphicNFOn d hd m n]
  exact meromorphicNFOn_toMeromorphicNFOn _ _ (Set.mem_univ z)
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_eventuallyEq_continued
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ) :
    principalFaddeev d m n =ᶠ[𝓝[≠] z]
      principalFaddeevContinued d m n := by
  rw [principalFaddeevContinued_eq_toMeromorphicNFOn d hd m n]
  exact (meromorphicOn_principalFaddeev d hd m n
    |>.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)).symm
set_option maxHeartbeats 1000000 in
theorem meromorphicOrderAt_principalFaddeevContinued
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ) :
    meromorphicOrderAt (principalFaddeevContinued d m n) z =
      meromorphicOrderAt (principalFaddeev d m n) z := by
  rw [principalFaddeevContinued_eq_toMeromorphicNFOn d hd m n,
    meromorphicOrderAt_toMeromorphicNFOn
      (meromorphicOn_principalFaddeev d hd m n) (Set.mem_univ z)]
set_option maxHeartbeats 1000000 in
private lemma nQPInt_principalA_of_integral_coordinates (d : ℕ) {r : Fin 2 → ℚ}
    (k l : ℤ)
    (hr₀ : r 0 = ((-l : ℤ) : ℚ)) (hr₁ : r 1 = (k : ℚ)) :
    nQPInt r (principalA d) =
      (d : ℤ) * k + (d : ℤ) * ((d : ℤ) - 2) * l := by
  have hq : nQP r (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (((d : ℤ) * k + (d : ℤ) * ((d : ℤ) - 2) * l : ℤ) : ℚ) := by
    simp [nQP, coe_principalA, hr₀, hr₁]
    ring
  rw [nQPInt, hq, Rat.num_intCast]
set_option maxHeartbeats 1000000 in
theorem meromorphicOrderAt_principalFaddeev_characteristic
    (d : ℕ) (hd : 3 < d) (r : Fin 2 → ℚ) (j : ℤ) :
    meromorphicOrderAt
        (principalFaddeev d (-nQPInt r (principalA d) + j) j)
        (fracSymplecticFormRat r (principalRoot d) : ℂ) = 0 := by
  by_cases hr : IsIntegralIndex r
  · obtain ⟨r₀, hr₀⟩ := hr 0
    obtain ⟨r₁, hr₁⟩ := hr 1
    let k : ℤ := r₁
    let l : ℤ := -r₀
    have hz : (fracSymplecticFormRat r (principalRoot d) : ℂ) =
        (k : ℂ) * (principalRoot d : ℂ) + l := by
      rw [fracSymplecticFormRat, hr₀, hr₁]
      simp only [k, l, Int.cast_neg]
      push_cast
      ring
    have hN := nQPInt_principalA_of_integral_coordinates d k l
      (by simpa only [l, neg_neg] using hr₀) (by simpa only [k] using hr₁)
    have hthreshold : k + (-nQPInt r (principalA d) + j) =
        (1 - (d : ℤ)) * k - (d : ℤ) * ((d : ℤ) - 2) * l + j := by
      rw [hN]
      ring
    rw [hz, meromorphicOrderAt_principalFaddeev_real_lattice d hd, hthreshold]
    simp
  · have hoff := (isPeriodLatticePoint_fracSymplecticFormRat_iff
      (principalRoot_irrational d hd) r).not.mpr hr
    exact meromorphicOrderAt_principalFaddeev_eq_zero
      d hd _ _ _ hoff
set_option maxHeartbeats 1000000 in
theorem principalFaddeevContinued_characteristic_ne_zero
    (d : ℕ) (hd : 3 < d) (r : Fin 2 → ℚ) (j : ℤ) :
    principalFaddeevContinued d (-nQPInt r (principalA d) + j) j
      (fracSymplecticFormRat r (principalRoot d) : ℂ) ≠ 0 := by
  apply (principalFaddeevContinued_meromorphicNFAt d hd _ _ _
    |>.meromorphicOrderAt_eq_zero_iff).mp
  rw [meromorphicOrderAt_principalFaddeevContinued d hd,
    meromorphicOrderAt_principalFaddeev_characteristic d hd r j]
set_option maxHeartbeats 1000000 in
theorem analyticAt_principalFaddeevContinued_characteristic
    (d : ℕ) (hd : 3 < d) (r : Fin 2 → ℚ) (j : ℤ) :
    AnalyticAt ℂ
      (principalFaddeevContinued d (-nQPInt r (principalA d) + j) j)
      (fracSymplecticFormRat r (principalRoot d) : ℂ) := by
  apply (principalFaddeevContinued_meromorphicNFAt d hd _ _ _
    |>.meromorphicOrderAt_nonneg_iff_analyticAt).mp
  rw [meromorphicOrderAt_principalFaddeevContinued d hd,
    meromorphicOrderAt_principalFaddeev_characteristic d hd r j]
set_option maxHeartbeats 1000000 in
theorem tendsto_principalFaddeev_continued_characteristic
    (d : ℕ) (hd : 3 < d) (r : Fin 2 → ℚ) (j : ℤ) :
    Tendsto (principalFaddeev d (-nQPInt r (principalA d) + j) j)
      (𝓝[≠] (fracSymplecticFormRat r (principalRoot d) : ℂ))
      (𝓝 (principalFaddeevContinued d (-nQPInt r (principalA d) + j) j
        (fracSymplecticFormRat r (principalRoot d) : ℂ))) := by
  exact (analyticAt_principalFaddeevContinued_characteristic d hd r j)
    |>.continuousAt.tendsto |>.mono_left nhdsWithin_le_nhds |>.congr'
      (principalFaddeev_eventuallyEq_continued d hd _ _ _).symm
set_option maxHeartbeats 1000000 in
theorem principalFaddeevContinued_eq_of_gammaRegular
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ)
    (hz : PrincipalFaddeevGammaRegular d m n z) :
    principalFaddeevContinued d m n z = principalFaddeev d m n z := by
  unfold principalFaddeevContinued
  rw [toMeromorphicNFAt_eq_self.mpr
    (analyticAt_principalFaddeev d hd m n z hz).meromorphicNFAt]
set_option maxHeartbeats 1000000 in
theorem principalFaddeevContinued_eq_of_notMem
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ)
    (hz : ¬ IsPeriodLatticePoint (principalRoot d) z) :
    principalFaddeevContinued d m n z = principalFaddeev d m n z := by
  exact principalFaddeevContinued_eq_of_gammaRegular d hd m n z
    (principalFaddeevGammaRegular_of_notMem d hd m n z hz)
end SIC
end
end

section
noncomputable section
namespace SIC
def principalFaddeevReflectionExponent (d : ℕ) (m n : ℤ) (z : ℂ) : ℂ :=
  -(1 / 2 : ℂ) *
    ((d : ℂ) * ((d : ℂ) - 2) * z ^ 2 / (principalRoot d : ℂ) ^ 3 +
      (2 * (m : ℂ) + 1 - (2 * (n : ℂ) + 1) / (principalRoot d : ℂ) ^ 3) * z +
      ((m : ℂ) ^ 2 + m - (n : ℂ) ^ 2 - n) * (principalRoot d : ℂ))
section PrincipalReflection
variable (d : ℕ)

private def principalFaddeevReflectionTerm (d : ℕ) (w : ℂ) : ℂ :=
  w ^ 2 / (principalRoot d : ℂ) +
    (1 - (principalRoot d : ℂ)⁻¹) * w +
    ((principalRoot d : ℂ) + (principalRoot d : ℂ)⁻¹) / 6 - 1 / 2
set_option maxHeartbeats 1000000 in
private lemma principalFaddeevReflectionTerm_sum (hd : 3 < d) (m n : ℤ) (z : ℂ) :
    principalFaddeevReflectionTerm d (z / (principalRoot d : ℂ) ^ 2 - n) +
      principalFaddeevReflectionTerm d (z / (principalRoot d : ℂ)) +
      principalFaddeevReflectionTerm d (z + m * (principalRoot d : ℂ)) =
    -2 * principalFaddeevReflectionExponent d m n z +
      ((n : ℂ) ^ 2 + n) * ((d : ℂ) - 1) - m - n + (d : ℂ) / 2 - 2 := by
  dsimp only [principalFaddeevReflectionTerm, principalFaddeevReflectionExponent]
  set ρ' : ℂ := (principalRoot d : ℂ) with hρdef
  have hρ : ρ' ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hsum : ρ' + ρ'⁻¹ = (d : ℂ) - 1 := by
    dsimp only [ρ']
    exact ofReal_principalRoot_add_inv d hd
  have hdval : (d : ℂ) = ρ' + ρ'⁻¹ + 1 := by linear_combination -hsum
  rw [hdval]
  field_simp [hρ]
  ring_nf
set_option maxHeartbeats 1000000 in
private lemma principalFaddeevReflection_exp (hd : 3 < d) (m n : ℤ) (z : ℂ) :
    Complex.exp (-Real.pi * Complex.I *
      (principalFaddeevReflectionTerm d (z / (principalRoot d : ℂ) ^ 2 - n) +
        principalFaddeevReflectionTerm d (z / (principalRoot d : ℂ)) +
        principalFaddeevReflectionTerm d (z + m * (principalRoot d : ℂ)))) =
    (-1 : ℂ) ^ (m + n) * Complex.exp (-Real.pi * Complex.I * (d : ℂ) / 2) *
      Complex.exp (2 * Real.pi * Complex.I * principalFaddeevReflectionExponent d m n z) := by
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  have hkC : (n : ℂ) ^ 2 + n = (k : ℂ) + k := by
    calc
      _ = (n : ℂ) * (n + 1) := by ring_nf
      _ = (k : ℂ) + k := by exact_mod_cast hk
  let F : ℂ := principalFaddeevReflectionTerm d (z / (principalRoot d : ℂ) ^ 2 - n) +
    principalFaddeevReflectionTerm d (z / (principalRoot d : ℂ)) +
    principalFaddeevReflectionTerm d (z + m * (principalRoot d : ℂ))
  let Q : ℂ := principalFaddeevReflectionExponent d m n z
  have hF : F = -2 * Q + ((n : ℂ) ^ 2 + n) * ((d : ℂ) - 1) - m - n +
      (d : ℂ) / 2 - 2 := principalFaddeevReflectionTerm_sum d hd m n z
  have hshift : -F / 2 - (Q - (d : ℂ) / 4 + ((m + n : ℤ) : ℂ) / 2) =
      ((1 - k * ((d : ℤ) - 1) : ℤ) : ℂ) := by
    rw [hF, hkC]; push_cast; ring_nf
  have hperiod := exp_two_pi_I_eq_of_sub_intCast
    (-F / 2) (Q - (d : ℂ) / 4 + ((m + n : ℤ) : ℂ) / 2)
    (1 - k * ((d : ℤ) - 1)) hshift
  have hsign : Complex.exp (((m + n : ℤ) : ℂ) * (Real.pi * Complex.I)) =
      (-1 : ℂ) ^ (m + n) := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  change Complex.exp (-Real.pi * Complex.I * F) = _
  calc
    _ = Complex.exp (2 * Real.pi * Complex.I * (-F / 2)) := by congr 1; ring_nf
    _ = Complex.exp (2 * Real.pi * Complex.I *
      (Q - (d : ℂ) / 4 + ((m + n : ℤ) : ℂ) / 2)) := hperiod
    _ = Complex.exp ((((m + n : ℤ) : ℂ) * (Real.pi * Complex.I) +
        (-Real.pi * Complex.I * (d : ℂ) / 2)) +
        2 * Real.pi * Complex.I * Q) := by congr 1; ring_nf
    _ = _ := by rw [Complex.exp_add, Complex.exp_add, hsign]
set_option maxHeartbeats 1000000 in
private lemma principalFaddeevReflection_generator (hd : 3 < d) (w : ℂ)
    (hfirst : barnesDoubleGammaInv (1 - w) 1 (principalRoot d : ℂ) ≠ 0)
    (hsecond : barnesDoubleGammaInv ((principalRoot d : ℂ) + w) 1 (principalRoot d : ℂ) ≠ 0) :
    faddeevS (w + (principalRoot d : ℂ) - 1) (principalRoot d : ℂ) * faddeevS (-w) (principalRoot d : ℂ) =
      Complex.exp (-Real.pi * Complex.I * principalFaddeevReflectionTerm d w) := by
  have hρ : (principalRoot d : ℂ) ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hsecond' : barnesDoubleGammaInv (w + (principalRoot d : ℂ)) 1 (principalRoot d : ℂ) ≠ 0 := by
    convert hsecond using 1; ring_nf
  simpa only [principalFaddeevReflectionTerm] using
    faddeevS_mul_neg w (principalRoot d : ℂ) hρ hfirst hsecond'
set_option maxHeartbeats 1000000 in
private lemma principalFaddeevReflection_factor_pairs (hd : 3 < d) (m n : ℤ) (z : ℂ)
    (h₂ : FaddeevSRegularPath (principalRoot d : ℂ) 1
      (fun j => z / (principalRoot d : ℂ) ^ 2 + j * (principalRoot d : ℂ) - (n + 1 : ℤ)))
    (h₁ : FaddeevSRegularPath (principalRoot d : ℂ) 1 (fun j => z / (principalRoot d : ℂ) - j))
    (h₁' : FaddeevSRegularPath (principalRoot d : ℂ) 1 (fun j => z / (principalRoot d : ℂ) + j * (principalRoot d : ℂ) - 1))
    (h₀ : FaddeevSRegularPath (principalRoot d : ℂ) 1 (fun j => z + (m + 1 : ℤ) * (principalRoot d : ℂ) - j)) :
    principalFaddeev d (m + 1) (n + 1) z *
        principalFaddeev d (-m) (-n) (-z) =
      (faddeevS (z / (principalRoot d : ℂ) ^ 2 - n + (principalRoot d : ℂ) - 1) (principalRoot d : ℂ) * faddeevS (-(z / (principalRoot d : ℂ) ^ 2 - n)) (principalRoot d : ℂ)) *
        (faddeevS (z / (principalRoot d : ℂ) + (principalRoot d : ℂ) - 1) (principalRoot d : ℂ) * faddeevS (-(z / (principalRoot d : ℂ))) (principalRoot d : ℂ)) *
        (faddeevS (z + m * (principalRoot d : ℂ) + (principalRoot d : ℂ) - 1) (principalRoot d : ℂ) * faddeevS (-(z + m * (principalRoot d : ℂ))) (principalRoot d : ℂ)) := by
  have hpos : principalFaddeev d (m + 1) (n + 1) z =
      faddeevS (z / (principalRoot d : ℂ) ^ 2 - n + (principalRoot d : ℂ) - 1) (principalRoot d : ℂ) *
        faddeevS (z / (principalRoot d : ℂ) + (principalRoot d : ℂ) - 1) (principalRoot d : ℂ) *
        faddeevS (z + m * (principalRoot d : ℂ) + (principalRoot d : ℂ) - 1) (principalRoot d : ℂ) := by
    have hstart : (0 : ℤ) ∈ Set.uIcc (0 : ℤ) 1 := by simp
    have hend : (1 : ℤ) ∈ Set.uIcc (0 : ℤ) 1 := by simp
    rw [principalFaddeev_eq_indices d hd (m + 1) (n + 1) 1 1 z
      (by simpa using h₂.denominator_ne_zero 1 hend)
      (by simpa using h₁.denominator_ne_zero 0 hstart)
      (by simpa using h₁'.denominator_ne_zero 1 hend)
      (by simpa using h₀.denominator_ne_zero 0 hstart)]
    refine congrArg₂ (fun a b : ℂ => a * b)
      (congrArg₂ (fun a b : ℂ => a * b) ?_ ?_) ?_
    all_goals
      apply congrArg (fun w : ℂ => faddeevS w (principalRoot d : ℂ))
      push_cast
      ring
  have hneg : principalFaddeev d (-m) (-n) (-z) =
      faddeevS (-(z / (principalRoot d : ℂ) ^ 2 - n)) (principalRoot d : ℂ) * faddeevS (-(z / (principalRoot d : ℂ))) (principalRoot d : ℂ) *
        faddeevS (-(z + m * (principalRoot d : ℂ))) (principalRoot d : ℂ) := by
    simp only [principalFaddeev]
    refine congrArg₂ (fun a b : ℂ => a * b)
      (congrArg₂ (fun a b : ℂ => a * b) ?_ ?_) ?_
    all_goals
      apply congrArg (fun w : ℂ => faddeevS w (principalRoot d : ℂ))
      push_cast
      ring
  rw [hpos, hneg]
  ring
set_option maxHeartbeats 1000000 in
private theorem principalFaddeev_mul_neg_of_paths (hd : 3 < d) (m n : ℤ) (z : ℂ)
    (h₂ : FaddeevSRegularPath (principalRoot d : ℂ) 1
      (fun j => z / (principalRoot d : ℂ) ^ 2 + j * (principalRoot d : ℂ) - (n + 1 : ℤ)))
    (h₁ : FaddeevSRegularPath (principalRoot d : ℂ) 1 (fun j => z / (principalRoot d : ℂ) - j))
    (h₁' : FaddeevSRegularPath (principalRoot d : ℂ) 1 (fun j => z / (principalRoot d : ℂ) + j * (principalRoot d : ℂ) - 1))
    (h₀ : FaddeevSRegularPath (principalRoot d : ℂ) 1 (fun j => z + (m + 1 : ℤ) * (principalRoot d : ℂ) - j))
    (hneg₂ : barnesDoubleGammaInv ((principalRoot d : ℂ) + (z / (principalRoot d : ℂ) ^ 2 - n)) 1 (principalRoot d : ℂ) ≠ 0)
    (hneg₁ : barnesDoubleGammaInv ((principalRoot d : ℂ) + z / (principalRoot d : ℂ)) 1 (principalRoot d : ℂ) ≠ 0)
    (hneg₀ : barnesDoubleGammaInv ((principalRoot d : ℂ) + (z + m * (principalRoot d : ℂ))) 1 (principalRoot d : ℂ) ≠ 0) :
    principalFaddeev d (m + 1) (n + 1) z *
        principalFaddeev d (-m) (-n) (-z) =
      (-1 : ℂ) ^ (m + n) * Complex.exp (-Real.pi * Complex.I * (d : ℂ) / 2) *
        Complex.exp (2 * Real.pi * Complex.I * principalFaddeevReflectionExponent d m n z) := by
  have hend : (1 : ℤ) ∈ Set.uIcc (0 : ℤ) 1 := by simp
  have hfirst₂ : barnesDoubleGammaInv (1 - (z / (principalRoot d : ℂ) ^ 2 - n)) 1 (principalRoot d : ℂ) ≠ 0 := by
    convert h₂.denominator_ne_zero 1 hend using 1; push_cast; ring_nf
  have hfirst₁ : barnesDoubleGammaInv (1 - z / (principalRoot d : ℂ)) 1 (principalRoot d : ℂ) ≠ 0 := by
    convert h₁'.denominator_ne_zero 1 hend using 1; push_cast; ring_nf
  have hfirst₀ : barnesDoubleGammaInv (1 - (z + m * (principalRoot d : ℂ))) 1 (principalRoot d : ℂ) ≠ 0 := by
    convert h₀.denominator_ne_zero 1 hend using 1; push_cast; ring_nf
  have hpair₂ := principalFaddeevReflection_generator d hd (z / (principalRoot d : ℂ) ^ 2 - n) hfirst₂ hneg₂
  have hpair₁ := principalFaddeevReflection_generator d hd (z / (principalRoot d : ℂ)) hfirst₁ hneg₁
  have hpair₀ := principalFaddeevReflection_generator d hd (z + m * (principalRoot d : ℂ)) hfirst₀ hneg₀
  rw [principalFaddeevReflection_factor_pairs d hd m n z h₂ h₁ h₁' h₀]
  calc
    _ = Complex.exp (-Real.pi * Complex.I *
          principalFaddeevReflectionTerm d (z / (principalRoot d : ℂ) ^ 2 - n)) *
        Complex.exp (-Real.pi * Complex.I *
          principalFaddeevReflectionTerm d (z / (principalRoot d : ℂ))) *
        Complex.exp (-Real.pi * Complex.I *
          principalFaddeevReflectionTerm d (z + m * (principalRoot d : ℂ))) := by
          rw [hpair₂, hpair₁, hpair₀]
    _ = Complex.exp (-Real.pi * Complex.I *
          (principalFaddeevReflectionTerm d (z / (principalRoot d : ℂ) ^ 2 - n) +
            principalFaddeevReflectionTerm d (z / (principalRoot d : ℂ)) +
            principalFaddeevReflectionTerm d (z + m * (principalRoot d : ℂ)))) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring_nf
    _ = _ := principalFaddeevReflection_exp d hd m n z
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_mul_neg_of_im_ne_zero (hd : 3 < d)
    (m n : ℤ) (z : ℂ) (hz : z.im ≠ 0) :
    principalFaddeev d (m + 1) (n + 1) z *
        principalFaddeev d (-m) (-n) (-z) =
      (-1 : ℂ) ^ (m + n) * Complex.exp (-Real.pi * Complex.I * (d : ℂ) / 2) *
        Complex.exp (2 * Real.pi * Complex.I * principalFaddeevReflectionExponent d m n z) := by
  have hρpos : 0 < principalRoot d := principalRoot_pos d hd
  have hz₂ : (z / (principalRoot d : ℂ) ^ 2).im ≠ 0 := by
    simpa only [← Complex.ofReal_pow, Complex.div_ofReal_im] using
      div_ne_zero hz (pow_ne_zero 2 (ne_of_gt hρpos))
  have hz₁ : (z / (principalRoot d : ℂ)).im ≠ 0 := by
    simpa only [Complex.div_ofReal_im] using div_ne_zero hz (ne_of_gt hρpos)
  refine principalFaddeev_mul_neg_of_paths d hd m n z ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact FaddeevSRegularPath.of_im_ne_zero hρpos (fun j hj => by
      simpa [Complex.mul_im] using hz₂)
  · exact FaddeevSRegularPath.of_im_ne_zero hρpos (fun j hj => by
      simpa using hz₁)
  · exact FaddeevSRegularPath.of_im_ne_zero hρpos (fun j hj => by
      simpa [Complex.mul_im] using hz₁)
  · exact FaddeevSRegularPath.of_im_ne_zero hρpos (fun j hj => by
      simpa [Complex.mul_im] using hz)
  · convert faddeevS_denominator_ne_zero_of_im_ne_zero
      (-(z / (principalRoot d : ℂ) ^ 2 - n)) (principalRoot d) hρpos (by simpa using hz₂) using 1; ring_nf
  · convert faddeevS_denominator_ne_zero_of_im_ne_zero
      (-(z / (principalRoot d : ℂ))) (principalRoot d) hρpos (by simpa using hz₁) using 1; ring_nf
  · convert faddeevS_denominator_ne_zero_of_im_ne_zero
      (-(z + m * (principalRoot d : ℂ))) (principalRoot d) hρpos
      (by simpa [Complex.mul_im] using hz) using 1; ring_nf
end PrincipalReflection
end SIC
end
end

section
noncomputable section
open Complex Filter
open scoped Topology
namespace SIC
set_option maxHeartbeats 1000000 in
private lemma tendsto_faddeevS_principal_first_argument (d : ℕ) (hd : 3 < d) (n : ℤ)
    {α : Type*} {l : Filter α} (z : α → ℂ) (K : ℝ)
    (hz : Tendsto (fun a => (z a).im) l atTop)
    (hre : ∀ᶠ a in l, |(z a).re| ≤ K * (z a).im) :
    Tendsto (fun a => faddeevS (z a / (principalRoot d : ℂ) ^ 2 - n)
      (principalRoot d)) l (𝓝 1) := by
  let ρ : ℝ := principalRoot d
  have hρ : 0 < ρ := principalRoot_pos d hd
  let w : α → ℂ := fun a => z a / (ρ : ℂ) ^ 2 - n
  have hwim (a : α) : (w a).im = (1 / ρ ^ 2) * (z a).im := by
    simp [w, ← Complex.ofReal_pow, Complex.div_ofReal_im]
    ring
  have hwre (a : α) : (w a).re = (1 / ρ ^ 2) * (z a).re + (-(n : ℝ)) := by
    simp [w, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    ring
  obtain ⟨him, hre'⟩ := upperSector_affine z w (c := 1 / ρ ^ 2) (-(n : ℝ)) K
    (one_div_pos.mpr (pow_pos hρ _)) hwim hwre hz hre
  simpa [w, ρ] using tendsto_faddeevS_of_abs_re_le w ρ hρ (K + 1) him hre'
set_option maxHeartbeats 1000000 in
theorem tendsto_principalFaddeev_of_abs_re_le (d : ℕ) (hd : 3 < d) (m n : ℤ)
    {α : Type*} {l : Filter α} (z : α → ℂ) (K : ℝ)
    (hz : Tendsto (fun a => (z a).im) l atTop)
    (hre : ∀ᶠ a in l, |(z a).re| ≤ K * (z a).im) :
    Tendsto (fun a => principalFaddeev d m n (z a)) l (𝓝 1) := by
  let ρ : ℝ := principalRoot d
  have hρ : 0 < ρ := principalRoot_pos d hd
  let w₁ : α → ℂ := fun a => z a / (ρ : ℂ)
  let w₀ : α → ℂ := fun a => z a + m * (ρ : ℂ)
  have hw₁im (a : α) : (w₁ a).im = (1 / ρ) * (z a).im := by
    simp [w₁, Complex.div_ofReal_im]
    ring
  have hw₁re (a : α) : (w₁ a).re = (1 / ρ) * (z a).re + 0 := by
    simp [w₁, Complex.div_ofReal_re]
    ring
  have hw₀im (a : α) : (w₀ a).im = 1 * (z a).im := by simp [w₀]
  have hw₀re (a : α) : (w₀ a).re = 1 * (z a).re + (m : ℝ) * ρ := by
    simp [w₀, Complex.mul_re]
  obtain ⟨h₁im, h₁re⟩ := upperSector_affine z w₁ (c := 1 / ρ) 0 K
    (one_div_pos.mpr hρ) hw₁im hw₁re hz hre
  obtain ⟨h₀im, h₀re⟩ := upperSector_affine z w₀ (c := 1) ((m : ℝ) * ρ) K
    (by norm_num) hw₀im hw₀re hz hre
  have h₂ := tendsto_faddeevS_principal_first_argument d hd n z K hz hre
  have h₁ := tendsto_faddeevS_of_abs_re_le w₁ ρ hρ (K + 1) h₁im h₁re
  have h₀ := tendsto_faddeevS_of_abs_re_le w₀ ρ hρ (K + 1) h₀im h₀re
  simpa [principalFaddeev, w₁, w₀, ρ] using (h₂.mul h₁).mul h₀
set_option maxHeartbeats 1000000 in
private lemma principalFaddeev_div_exp_eq_inv (d : ℕ) (hd : 3 < d)
    (m n : ℤ) (z : ℂ) (hz : z.im ≠ 0)
    (hP : principalFaddeev d (1 - m) (1 - n) (-z) ≠ 0) :
    principalFaddeev d m n z /
        Complex.exp (2 * Real.pi * I * principalFaddeevReflectionExponent d (-m) (-n) (-z)) =
      ((-1 : ℂ) ^ (m + n) * Complex.exp (-Real.pi * I * (d : ℂ) / 2)) /
        principalFaddeev d (1 - m) (1 - n) (-z) := by
  have hreflection := principalFaddeev_mul_neg_of_im_ne_zero d hd (-m) (-n) (-z)
    (by simpa using hz)
  have hpow : (-1 : ℂ) ^ ((-m) + (-n)) = (-1 : ℂ) ^ (m + n) := by
    rw [← neg_add, zpow_neg, ← inv_zpow]
    norm_num
  rw [hpow] at hreflection
  have he : Complex.exp (2 * Real.pi * I *
      principalFaddeevReflectionExponent d (-m) (-n) (-z)) ≠ 0 :=
    Complex.exp_ne_zero _
  apply (div_eq_div_iff he hP).2
  simpa [sub_eq_add_neg, add_comm, mul_comm] using hreflection
set_option maxHeartbeats 1000000 in
theorem tendsto_principalFaddeev_div_exp_of_abs_re_le (d : ℕ) (hd : 3 < d) (m n : ℤ)
    {α : Type*} {l : Filter α} (z : α → ℂ) (K : ℝ)
    (hz : Tendsto (fun a => (z a).im) l atBot)
    (hre : ∀ᶠ a in l, |(z a).re| ≤ K * -(z a).im) :
    Tendsto (fun a => principalFaddeev d m n (z a) /
        Complex.exp (2 * Real.pi * I * principalFaddeevReflectionExponent d (-m) (-n) (-(z a))))
      l (𝓝 ((-1 : ℂ) ^ (m + n) * Complex.exp (-Real.pi * I * (d : ℂ) / 2))) := by
  let w : α → ℂ := fun a => -(z a)
  have hwim : Tendsto (fun a => (w a).im) l atTop := by
    convert Filter.tendsto_neg_atBot_atTop.comp hz using 1
    funext a
    simp [w]
  have hwre : ∀ᶠ a in l, |(w a).re| ≤ K * (w a).im :=
    hre.mono fun a ha => by simpa [w] using ha
  have hP := tendsto_principalFaddeev_of_abs_re_le d hd (1 - m) (1 - n)
    w K hwim hwre
  have hPne : ∀ᶠ a in l, principalFaddeev d (1 - m) (1 - n) (w a) ≠ 0 :=
    hP.eventually (eventually_ne_nhds (by norm_num : (1 : ℂ) ≠ 0))
  have hznonzero : ∀ᶠ a in l, (z a).im ≠ 0 :=
    (hz.eventually (eventually_lt_atBot 0)).mono fun a ha => ne_of_lt ha
  have heq : (fun a => principalFaddeev d m n (z a) /
        Complex.exp (2 * Real.pi * I *
          principalFaddeevReflectionExponent d (-m) (-n) (-(z a)))) =ᶠ[l]
      (fun a => ((-1 : ℂ) ^ (m + n) * Complex.exp (-Real.pi * I * (d : ℂ) / 2)) /
        principalFaddeev d (1 - m) (1 - n) (w a)) := by
    filter_upwards [hznonzero, hPne] with a ha hb
    exact principalFaddeev_div_exp_eq_inv d hd m n (z a) ha hb
  have hlim : Tendsto (fun a =>
      ((-1 : ℂ) ^ (m + n) * Complex.exp (-Real.pi * I * (d : ℂ) / 2)) /
        principalFaddeev d (1 - m) (1 - n) (w a)) l
      (𝓝 ((-1 : ℂ) ^ (m + n) * Complex.exp (-Real.pi * I * (d : ℂ) / 2))) := by
    convert (tendsto_const_nhds.div hP (by norm_num : (1 : ℂ) ≠ 0)) using 1
    simp
  exact hlim.congr' heq.symm
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
def principalFiveTermPhase (d : ℕ) (ℓ : ℤ) (w : ℝ) (m : ℤ) (z : ℂ) : ℂ :=
  (((d : ℂ) * ((d : ℂ) - 2) * z + (principalRoot d : ℂ) ^ 3 * m) * w) /
    (principalRoot d : ℂ) ^ 3 + ℓ * (z + m * (principalRoot d : ℂ))
def principalFiveTermKernel (d : ℕ) (ℓ p : ℤ) (w y : ℝ) (m : ℤ)
    (z : ℂ) : ℂ :=
  principalFaddeev d (m + 1) 0 z /
    principalFaddeev d (m + p) 0 (z + y) *
      Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m z)
set_option maxHeartbeats 1000000 in
theorem meromorphicAt_principalFiveTermKernel
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y : ℝ) (z : ℂ) :
    MeromorphicAt (principalFiveTermKernel d ℓ p w y m) z := by
  have hnum := meromorphicAt_principalFaddeev d hd (m + 1) 0 z
  have hden := (meromorphicAt_principalFaddeev d hd (m + p) 0 (z + y)).comp_analyticAt
    (g := fun ζ : ℂ => ζ + (y : ℂ))
    (show AnalyticAt ℂ (fun ζ : ℂ => ζ + (y : ℂ)) z by fun_prop)
  have hexp : MeromorphicAt (fun ζ : ℂ =>
      Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m ζ)) z := by
    apply AnalyticAt.meromorphicAt
    dsimp [principalFiveTermPhase]
    fun_prop
  exact (hnum.div hden).mul hexp
set_option maxHeartbeats 1000000 in
theorem meromorphicOrderAt_principalFiveTermKernel
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y : ℝ) (z : ℂ) :
    meromorphicOrderAt (principalFiveTermKernel d ℓ p w y m) z =
      meromorphicOrderAt (principalFaddeev d (m + 1) 0) z -
        meromorphicOrderAt (fun ζ : ℂ =>
          principalFaddeev d (m + p) 0 (ζ + y)) z := by
  let N : ℂ → ℂ := principalFaddeev d (m + 1) 0
  let D : ℂ → ℂ := fun ζ => principalFaddeev d (m + p) 0 (ζ + y)
  let E : ℂ → ℂ := fun ζ =>
    Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m ζ)
  have hN : MeromorphicAt N z := meromorphicAt_principalFaddeev d hd _ _ _
  have hD : MeromorphicAt D z := by
    have h := (meromorphicAt_principalFaddeev d hd (m + p) 0 (z + y)).comp_analyticAt
      (g := fun ζ : ℂ => ζ + (y : ℂ))
      (show AnalyticAt ℂ (fun ζ : ℂ => ζ + (y : ℂ)) z by fun_prop)
    simpa only [D, Function.comp_def] using h
  have hE : AnalyticAt ℂ E z := by dsimp [E, principalFiveTermPhase]; fun_prop
  have hEord : meromorphicOrderAt E z = 0 := by
    simp [hE.meromorphicOrderAt_eq,
      (hE.analyticOrderAt_eq_zero).mpr (Complex.exp_ne_zero _)]
  change meromorphicOrderAt ((N / D) * E) z = _
  rw [meromorphicOrderAt_mul (hN.div hD) hE.meromorphicAt,
    meromorphicOrderAt_div hN hD, hEord]
  simp only [add_zero, N, D]
def principalFiveTermIntegralSum (d : ℕ) (ℓ p : ℤ) (w y : ℝ)
    (x : Fin ((principalA d) 1 0).toNat → ℝ) : ℂ :=
  ∑ m : Fin ((principalA d) 1 0).toNat,
    I * (∫ t : ℝ, principalFiveTermKernel d ℓ p w y ((m : ℕ) : ℤ)
      ((x m : ℂ) + t * I))
set_option maxHeartbeats 1000000 in
theorem principalFiveTermIntegralSum_def (d : ℕ) (ℓ p : ℤ) (w y : ℝ)
    (x : Fin ((principalA d) 1 0).toNat → ℝ) :
    principalFiveTermIntegralSum d ℓ p w y x =
      ∑ m : Fin ((principalA d) 1 0).toNat,
        I * (∫ t : ℝ, principalFiveTermKernel d ℓ p w y ((m : ℕ) : ℤ)
          ((x m : ℂ) + t * I)) := rfl
def principalFiveTermUpperRate (d : ℕ) (ℓ : ℤ) (w : ℝ) : ℝ :=
  (d : ℝ) * ((d : ℝ) - 2) * w / (principalRoot d) ^ 3 + ℓ
set_option maxHeartbeats 1000000 in
theorem principalFiveTermPhase_im (d : ℕ) (ℓ m : ℤ) (w : ℝ) (z : ℂ) :
    (principalFiveTermPhase d ℓ w m z).im =
      principalFiveTermUpperRate d ℓ w * z.im := by
  simp [principalFiveTermPhase, principalFiveTermUpperRate, Complex.div_ofReal_im,
    Complex.mul_im, ← Complex.ofReal_pow]
  ring
set_option maxHeartbeats 1000000 in
theorem norm_exp_principalFiveTermPhase (d : ℕ) (ℓ m : ℤ) (w : ℝ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m z)‖ =
      Real.exp ((-2 * Real.pi * principalFiveTermUpperRate d ℓ w) * z.im) := by
  rw [norm_exp_two_pi_I_mul, principalFiveTermPhase_im]
  congr 1
  ring
def principalFiveTermLowerRate (d : ℕ) (ℓ p : ℤ) (w y : ℝ) : ℝ :=
  (d : ℝ) * ((d : ℝ) - 2) * (w + y) / (principalRoot d) ^ 3 + ℓ + p - 1
private def principalFiveTermReflectedPhase (d : ℕ) (ℓ p m : ℤ) (w y : ℝ)
    (z : ℂ) : ℂ :=
  principalFaddeevReflectionExponent d (-(m + 1)) 0 (-z) -
    principalFaddeevReflectionExponent d (-(m + p)) 0 (-(z + y)) +
      principalFiveTermPhase d ℓ w m z
set_option maxHeartbeats 1000000 in
private lemma principalFiveTermReflectedPhase_eq (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y : ℝ) (z : ℂ) :
    principalFiveTermReflectedPhase d ℓ p m w y z =
      (principalFiveTermLowerRate d ℓ p w y : ℂ) * z +
        principalFiveTermReflectedPhase d ℓ p m w y 0 := by
  have hρ : (principalRoot d : ℂ) ≠ 0 := ofReal_principalRoot_ne_zero d hd
  simp only [principalFiveTermReflectedPhase, principalFaddeevReflectionExponent,
    principalFiveTermPhase, principalFiveTermLowerRate]
  push_cast
  field_simp [hρ]
  ring
set_option maxHeartbeats 1000000 in
private lemma principalFiveTermReflectedPhase_vertical_im (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y x t : ℝ) :
    (principalFiveTermReflectedPhase d ℓ p m w y ((x : ℂ) + t * I)).im =
      principalFiveTermLowerRate d ℓ p w y * t := by
  rw [principalFiveTermReflectedPhase_eq d hd]
  have hconst : (principalFiveTermReflectedPhase d ℓ p m w y 0).im = 0 := by
    simp [principalFiveTermReflectedPhase, principalFaddeevReflectionExponent,
      principalFiveTermPhase, Complex.div_ofReal_im, Complex.mul_im,
      pow_two, ← Complex.ofReal_pow]
  simp [hconst, Complex.mul_im]
set_option maxHeartbeats 1000000 in
private lemma norm_principalFiveTermReflectedPhase_exp (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y x t : ℝ) :
    ‖Complex.exp (2 * Real.pi * I *
      principalFiveTermReflectedPhase d ℓ p m w y ((x : ℂ) + t * I))‖ =
      Real.exp ((-2 * Real.pi * principalFiveTermLowerRate d ℓ p w y) * t) := by
  rw [norm_exp_two_pi_I_mul, principalFiveTermReflectedPhase_vertical_im d hd]
  congr 1
  ring
set_option maxHeartbeats 1000000 in
theorem exists_norm_principalFiveTermKernel_upper (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y x : ℝ) :
    ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
      ‖principalFiveTermKernel d ℓ p w y m ((x : ℂ) + t * I)‖ ≤
        C * Real.exp ((-2 * Real.pi * principalFiveTermUpperRate d ℓ w) * t) := by
  let z : ℝ → ℂ := fun t => (x : ℂ) + t * I
  let z' : ℝ → ℂ := fun t => ((x + y : ℝ) : ℂ) + t * I
  obtain ⟨huIm, huRe⟩ := upperVerticalLine_sector x
  obtain ⟨hdIm, hdRe⟩ := upperVerticalLine_sector (x + y)
  have hu := tendsto_principalFaddeev_of_abs_re_le d hd (m + 1) 0 z 1 huIm huRe
  have hv := tendsto_principalFaddeev_of_abs_re_le d hd (m + p) 0 z' 1 hdIm hdRe
  have hratio : Tendsto (fun t => principalFaddeev d (m + 1) 0 (z t) /
      principalFaddeev d (m + p) 0 (z' t)) atTop (𝓝 (1 : ℂ)) := by
    convert hu.div hv (by norm_num : (1 : ℂ) ≠ 0) using 1
    simp
  obtain ⟨C, hC⟩ := (hratio.isBigO_one ℂ).bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp hC
  refine ⟨C, T, ?_⟩
  intro t ht
  have hz : z' t = z t + y := by simp [z, z']; ring
  have hbound : ‖principalFaddeev d (m + 1) 0 (z t) /
      principalFaddeev d (m + p) 0 (z' t)‖ ≤ C := by
    simpa using hT t ht
  simpa [principalFiveTermKernel, z, ← hz,
    norm_mul, norm_exp_principalFiveTermPhase] using
    mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
private def principalFiveTermNormalizedProduct (d : ℕ) (m : ℤ) (z : ℂ) : ℂ :=
  principalFaddeev d m 0 z /
    Complex.exp (2 * Real.pi * I *
      principalFaddeevReflectionExponent d (-m) 0 (-z))
set_option maxHeartbeats 1000000 in
private lemma tendsto_normalizedProduct_div_lower (d : ℕ) (hd : 3 < d)
    (p m : ℤ) (x y : ℝ) :
    Tendsto (fun t : ℝ =>
      principalFiveTermNormalizedProduct d (m + 1) ((x : ℂ) + t * I) /
        principalFiveTermNormalizedProduct d (m + p) (((x + y : ℝ) : ℂ) + t * I))
      atBot (𝓝 (((-1 : ℂ) ^ (m + 1) * Complex.exp (-Real.pi * I * (d : ℂ) / 2)) /
        ((-1 : ℂ) ^ (m + p) * Complex.exp (-Real.pi * I * (d : ℂ) / 2)))) := by
  let z : ℝ → ℂ := fun t => (x : ℂ) + t * I
  let z' : ℝ → ℂ := fun t => ((x + y : ℝ) : ℂ) + t * I
  obtain ⟨huIm, huRe⟩ := lowerVerticalLine_sector x
  obtain ⟨hdIm, hdRe⟩ := lowerVerticalLine_sector (x + y)
  have hu := tendsto_principalFaddeev_div_exp_of_abs_re_le
    d hd (m + 1) 0 z 1 huIm huRe
  have hv := tendsto_principalFaddeev_div_exp_of_abs_re_le
    d hd (m + p) 0 z' 1 hdIm hdRe
  have hne : (-1 : ℂ) ^ (m + p) *
      Complex.exp (-Real.pi * I * (d : ℂ) / 2) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero (m + p) (by norm_num)) (Complex.exp_ne_zero _)
  convert hu.div hv (by simpa using hne) using 1
  · funext t
    simp [principalFiveTermNormalizedProduct, z, z']
  · simp
set_option maxHeartbeats 1000000 in
private lemma principalFiveTermKernel_eq_normalized (d : ℕ) (ℓ p m : ℤ)
    (w y : ℝ) (z : ℂ) :
    principalFiveTermKernel d ℓ p w y m z =
      (principalFiveTermNormalizedProduct d (m + 1) z /
        principalFiveTermNormalizedProduct d (m + p) (z + y)) *
          Complex.exp (2 * Real.pi * I *
            principalFiveTermReflectedPhase d ℓ p m w y z) := by
  let N := principalFaddeev d (m + 1) 0 z
  let D := principalFaddeev d (m + p) 0 (z + y)
  let E₁ := Complex.exp (2 * Real.pi * I *
    principalFaddeevReflectionExponent d (-(m + 1)) 0 (-z))
  let E₂ := Complex.exp (2 * Real.pi * I *
    principalFaddeevReflectionExponent d (-(m + p)) 0 (-(z + y)))
  let P := Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m z)
  have hE₁ : E₁ ≠ 0 := Complex.exp_ne_zero _
  have hE₂ : E₂ ≠ 0 := Complex.exp_ne_zero _
  have hphase : Complex.exp (2 * Real.pi * I *
      principalFiveTermReflectedPhase d ℓ p m w y z) = E₁ / E₂ * P := by
    simp [principalFiveTermReflectedPhase, E₁, E₂, P, mul_add, mul_sub,
      Complex.exp_add, Complex.exp_sub]
  change N / D * P = (N / E₁ / (D / E₂)) * _
  rw [hphase]
  by_cases hD : D = 0
  · simp [hD]
  · field_simp
set_option maxHeartbeats 1000000 in
theorem exists_norm_principalFiveTermKernel_lower (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y x : ℝ) :
    ∃ C T : ℝ, ∀ t : ℝ, t ≤ -T →
      ‖principalFiveTermKernel d ℓ p w y m ((x : ℂ) + t * I)‖ ≤
        C * Real.exp ((-2 * Real.pi * principalFiveTermLowerRate d ℓ p w y) * t) := by
  have hlim := tendsto_normalizedProduct_div_lower d hd p m x y
  obtain ⟨C, hC⟩ := (hlim.isBigO_one ℂ).bound
  obtain ⟨T₀, hT⟩ := eventually_atBot.mp hC
  refine ⟨C, -T₀, ?_⟩
  intro t ht
  have hz : ((x + y : ℝ) : ℂ) + t * I = ((x : ℂ) + t * I) + y := by
    push_cast
    ring
  have hbound : ‖principalFiveTermNormalizedProduct d (m + 1) ((x : ℂ) + t * I) /
      principalFiveTermNormalizedProduct d (m + p) (((x + y : ℝ) : ℂ) + t * I)‖ ≤ C := by
    simpa using hT t (by linarith)
  rw [principalFiveTermKernel_eq_normalized, ← hz, norm_mul,
    norm_principalFiveTermReflectedPhase_exp d hd]
  exact mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
set_option maxHeartbeats 1000000 in
private lemma measurable_principalFiveTermKernel (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y : ℝ) :
    Measurable (principalFiveTermKernel d ℓ p w y m) := by
  have hN : Meromorphic (principalFaddeev d (m + 1) 0) :=
    fun z => meromorphicAt_principalFaddeev d hd (m + 1) 0 z
  have hD : Meromorphic (principalFaddeev d (m + p) 0) :=
    fun z => meromorphicAt_principalFaddeev d hd (m + p) 0 z
  have hP : Measurable (fun z : ℂ => Complex.exp
      (2 * Real.pi * I * principalFiveTermPhase d ℓ w m z)) := by
    unfold principalFiveTermPhase
    fun_prop
  exact (hN.measurable.div (hD.measurable.comp (by fun_prop))).mul hP
set_option maxHeartbeats 1000000 in
theorem integrableOn_principalFiveTermKernel_upper (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y x : ℝ) (hRate : 0 < principalFiveTermUpperRate d ℓ w) :
    ∃ T : ℝ, IntegrableOn
      (fun t : ℝ => principalFiveTermKernel d ℓ p w y m ((x : ℂ) + t * I))
      (Ioi T) := by
  obtain ⟨C, T, hbound⟩ :=
    exists_norm_principalFiveTermKernel_upper d hd ℓ p m w y x
  have ha : -2 * Real.pi * principalFiveTermUpperRate d ℓ w < 0 := by
    nlinarith [Real.pi_pos]
  have hf : Measurable (fun t : ℝ =>
      principalFiveTermKernel d ℓ p w y m ((x : ℂ) + t * I)) :=
    (measurable_principalFiveTermKernel d hd ℓ p m w y).comp (by fun_prop)
  refine ⟨T, ?_⟩
  apply Integrable.mono' ((integrableOn_exp_mul_Ioi ha T).const_mul C)
    hf.aestronglyMeasurable
  exact (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hbound t ht.le)
set_option maxHeartbeats 1000000 in
theorem integrableOn_principalFiveTermKernel_lower (d : ℕ) (hd : 3 < d)
    (ℓ p m : ℤ) (w y x : ℝ) (hμ : principalFiveTermLowerRate d ℓ p w y < 0) :
    ∃ T : ℝ, IntegrableOn
      (fun t : ℝ => principalFiveTermKernel d ℓ p w y m ((x : ℂ) + t * I))
      (Iio (-T)) := by
  obtain ⟨C, T, hbound⟩ :=
    exists_norm_principalFiveTermKernel_lower d hd ℓ p m w y x
  have ha : 0 < -2 * Real.pi * principalFiveTermLowerRate d ℓ p w y := by
    nlinarith [Real.pi_pos]
  have hf : Measurable (fun t : ℝ =>
      principalFiveTermKernel d ℓ p w y m ((x : ℂ) + t * I)) :=
    (measurable_principalFiveTermKernel d hd ℓ p m w y).comp (by fun_prop)
  refine ⟨T, ?_⟩
  have hi : IntegrableOn (fun t : ℝ =>
      C * Real.exp ((-2 * Real.pi * principalFiveTermLowerRate d ℓ p w y) * t))
      (Iic (-T)) := (integrableOn_exp_mul_Iic ha (-T)).const_mul C
  have hg : IntegrableOn (fun t : ℝ =>
      C * Real.exp ((-2 * Real.pi * principalFiveTermLowerRate d ℓ p w y) * t))
      (Iio (-T)) := hi.mono_set Iio_subset_Iic_self
  apply Integrable.mono' hg hf.aestronglyMeasurable
  exact (ae_restrict_mem measurableSet_Iio).mono (fun t ht => hbound t ht.le)
end SIC
end
end
