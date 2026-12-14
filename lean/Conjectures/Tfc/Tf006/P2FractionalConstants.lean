import Conjectures.Tfc.Tf000.KernelIntegrability
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Exact Gamma constants for the original fractional extension

F044 / TF006, CGHMV (2.1)--(2.5) and Cabre--Sire Remark 3.11.
The source Riesz constant is identified with the frozen original one.
The conormal-to-dual-Poisson coefficient is derived rather than assumed.
Poisson kernel unit mass and fractional inversion are separate unpaid proofs.
-/

noncomputable section

namespace TfcTf000.P2Fractional

def sourceRieszConstant (N : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma ((N : ℝ) / 2 - s) /
    (Real.pi ^ ((N : ℝ) / 2) * (4 : ℝ) ^ s * Real.Gamma s)

def extensionConstant (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * s - 1) * Real.Gamma s / Real.Gamma (1 - s)

def poissonConstant (N : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma ((N : ℝ) / 2 + s) /
    (Real.pi ^ ((N : ℝ) / 2) * Real.Gamma s)

theorem four_rpow_eq_two_twice (s : ℝ) : (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
  calc
    (4 : ℝ) ^ s = ((2 : ℝ) ^ (2 : ℝ)) ^ s := by norm_num
    _ = (2 : ℝ) ^ (2 * s) := (Real.rpow_mul (by norm_num) 2 s).symm

theorem sourceRieszConstant_eq_original (N : ℕ) (s : ℝ) :
    sourceRieszConstant N s = rieszConstant N (2 * s) := by
  have hnum : (N : ℝ) / 2 - s = ((N : ℝ) - 2 * s) / 2 := by ring
  have hden : 2 * s / 2 = s := by ring
  unfold sourceRieszConstant rieszConstant
  rw [four_rpow_eq_two_twice, hnum, hden]

theorem extensionConstant_pos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    0 < extensionConstant s := by
  unfold extensionConstant
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
      (Real.Gamma_pos_of_pos hs))
    (Real.Gamma_pos_of_pos (sub_pos.mpr hs1))

theorem poissonConstant_pos {N : ℕ} {s : ℝ} (hs : 0 < s) :
    0 < poissonConstant N s := by
  unfold poissonConstant
  apply div_pos
  · exact Real.Gamma_pos_of_pos (by positivity)
  · exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hs)

/-- Differentiating the ACTUAL extended original Riesz kernel produces
exactly the normalized dual Poisson coefficient after multiplication by d_s. -/
theorem riesz_extension_dual_coefficient {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) :
    extensionConstant s * rieszConstant N (2 * s) * ((N : ℝ) - 2 * s) =
      poissonConstant N (1 - s) := by
  have harg : 0 < (N : ℝ) / 2 - s := by linarith
  have hg : Real.Gamma ((N : ℝ) / 2 + (1 - s)) =
      ((N : ℝ) / 2 - s) * Real.Gamma ((N : ℝ) / 2 - s) := by
    have heq : (N : ℝ) / 2 + (1 - s) = ((N : ℝ) / 2 - s) + 1 := by ring
    rw [heq, Real.Gamma_add_one harg.ne']
  have hpow : (2 : ℝ) ^ (2 * s - 1) = (2 : ℝ) ^ (2 * s) / 2 := by
    rw [Real.rpow_sub (by norm_num)]
    norm_num
  have hpi : Real.pi ^ ((N : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have htwo : (2 : ℝ) ^ (2 * s) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  have hgs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hg1s : Real.Gamma (1 - s) ≠ 0 :=
    (Real.Gamma_pos_of_pos (sub_pos.mpr hs1)).ne'
  rw [← sourceRieszConstant_eq_original]
  unfold extensionConstant sourceRieszConstant poissonConstant
  rw [four_rpow_eq_two_twice, hg, hpow]
  field_simp [hpi, htwo, hgs, hg1s]

end TfcTf000.P2Fractional
