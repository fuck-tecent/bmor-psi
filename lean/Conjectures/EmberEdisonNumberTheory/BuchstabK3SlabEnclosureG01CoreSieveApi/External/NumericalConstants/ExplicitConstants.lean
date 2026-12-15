import Conjectures.EmberEdisonNumberTheory.BuchstabK3SlabCertSoundness
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace BuchstabSwitching.External

structure CertifiedConstants : Type where
  
  gamma : ℝ
  
  eGamma : ℝ
  
  eNegGamma : ℝ
  
  M0 : ℝ
  
  C2_twin : ℝ
  
  U_c : ℝ
  
  H0 : ℝ
  
  li2 : ℝ
  
  alpha0 : ℝ
  
  C_f0 : ℝ
  
  H_sigma : ℝ
  
  C_J : ℝ
  
  H_tilde : ℝ
  
  eGamma_eq : eGamma = Real.exp gamma
  eNegGamma_eq : eNegGamma = Real.exp (-gamma)
  U_c_eq : U_c = 2 * C2_twin
  H0_eq : H0 = 2 / U_c
  alpha0_eq : alpha0 = (gamma + Real.log 2) / 2
  C_f0_eq : C_f0 = (0.78 : ℝ)
  C_J_eq : C_J = (alpha0 + C_f0) * H_sigma
  
  gamma_bounds : (0.577215664901532 : ℝ) ≤ gamma ∧ gamma ≤ (0.577215664901533 : ℝ)
  eGamma_bounds : (1.781072417990197 : ℝ) ≤ eGamma ∧ eGamma ≤ (1.781072417990198 : ℝ)
  eNegGamma_bounds : (0.561459483566885 : ℝ) ≤ eNegGamma ∧ eNegGamma ≤ (0.561459483566886 : ℝ)
  M0_bounds : (0.261496246734501 : ℝ) ≤ M0 ∧ M0 ≤ (0.261497246735500 : ℝ)
  C2_twin_bounds : (0.660161530508911 : ℝ) ≤ C2_twin ∧ C2_twin ≤ (0.660161860589840 : ℝ)
  U_c_bounds : (1.320323061017821 : ℝ) ≤ U_c ∧ U_c ≤ (1.320323721179681 : ℝ)
  H0_bounds : (1.514780025472119 : ℝ) ≤ H0 ∧ H0 ≤ (1.514780782862509 : ℝ)
  li2_bounds : (1.045163780117492 : ℝ) ≤ li2 ∧ li2 ≤ (1.045163780117493 : ℝ)
  alpha0_bounds : (0.635181422730739 : ℝ) ≤ alpha0 ∧ alpha0 ≤ (0.635181422730740 : ℝ)
  H_sigma_bounds : (5.360998310866784 : ℝ) ≤ H_sigma ∧ H_sigma ≤ (5.360998310866785 : ℝ)
  C_J_bounds : (7.586785216829545 : ℝ) ≤ C_J ∧ C_J ≤ (7.586785216829546 : ℝ)
  H_tilde_bounds : (1.295731517927647 : ℝ) ≤ H_tilde ∧ H_tilde ≤ (1.295731517927648 : ℝ)
  ln2_bounds : (0.693147180559945 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (0.693147180559946 : ℝ)
  e2_bounds : (7.389056098930650 : ℝ) ≤ Real.exp 2 ∧ Real.exp 2 ≤ (7.389056098930651 : ℝ)

namespace CertifiedConstants

theorem C2_twin_pos (c : CertifiedConstants) : 0 < c.C2_twin := by
  linarith [c.C2_twin_bounds.1]

theorem U_c_pos (c : CertifiedConstants) : 0 < c.U_c := by
  linarith [c.U_c_bounds.1]

theorem H0_pos (c : CertifiedConstants) : 0 < c.H0 := by
  linarith [c.H0_bounds.1]

theorem H0_mul_U_c (c : CertifiedConstants) : c.H0 * c.U_c = 2 := by
  rw [c.H0_eq, div_mul_cancel₀ _ c.U_c_pos.ne']

theorem eGamma_pos (c : CertifiedConstants) : 0 < c.eGamma := by
  rw [c.eGamma_eq]
  exact Real.exp_pos _

theorem eNegGamma_pos (c : CertifiedConstants) : 0 < c.eNegGamma := by
  rw [c.eNegGamma_eq]
  exact Real.exp_pos _

theorem eGamma_mul_eNegGamma (c : CertifiedConstants) : c.eGamma * c.eNegGamma = 1 := by
  rw [c.eGamma_eq, c.eNegGamma_eq, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem li2_pos (c : CertifiedConstants) : 0 < c.li2 := by
  linarith [c.li2_bounds.1]

theorem H_tilde_pos (c : CertifiedConstants) : 0 < c.H_tilde := by
  linarith [c.H_tilde_bounds.1]

theorem C_J_pos (c : CertifiedConstants) : 0 < c.C_J := by
  linarith [c.C_J_bounds.1]

end CertifiedConstants

noncomputable def cPi (consts : CertifiedConstants) (X : ℝ) : ℝ :=
  3 / (8 * Real.pi) + (6 + 1 / Real.pi) / (4 * Real.log X) +
    6 / (Real.log X) ^ 2 + consts.li2 / (Real.sqrt X * Real.log X)

noncomputable def epdNorm (consts : CertifiedConstants) (X : ℝ) : ℝ :=
  (cPi consts X + 1 / (16 * Real.pi)) * (Real.log X) ^ 2 / Real.sqrt X +
    (1.3841 : ℝ) * (Real.log X) ^ 2 / (X * Real.log (Real.log X))

noncomputable def liRatioUb (X : ℝ) : ℝ :=
  (1 - (Real.sqrt X * (Real.log X) ^ 2 / (8 * Real.pi) +
    (1.3841 : ℝ) * (Real.log X) ^ 2 / Real.log (Real.log X)) / X)⁻¹

noncomputable def vFullLb (consts : CertifiedConstants) (z : ℕ) : ℝ :=
  let eta_z : ℝ :=
    if 10 ^ 12 < z then (6.836e-6 : ℝ) / Real.log z
    else 2 / (Real.sqrt z * Real.log z)
  (consts.U_c * consts.eNegGamma / Real.log z) * Real.exp (-eta_z - 1 / ((z : ℝ) - 2))

def shiftedCoprimeCount (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)).card

noncomputable def vProd (N z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Ico 3 z).filter (fun p => p.Prime ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))

noncomputable def switchingBalanceReal (N z y : ℕ) : ℝ :=
  (((Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧
      ∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N - p)).card : ℝ) -
    (1 / 2 : ℝ) * ∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
      ((((Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧
          (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N - p) ∧ q ∣ N - p)).card : ℝ) +
       (((Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N ∧ q ^ 2 ∣ N - p)).card : ℝ))

end BuchstabSwitching.External
