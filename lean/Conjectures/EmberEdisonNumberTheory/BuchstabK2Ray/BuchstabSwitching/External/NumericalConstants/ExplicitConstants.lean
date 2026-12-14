import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitching.Certificates.Data
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitching/External/NumericalConstants/ExplicitConstants.lean
Directory layout and source formatting adapted for Goldbach Proofs.
-/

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

noncomputable def mertensBefore (M0 : ℝ) (q : ℕ) : ℝ :=
  (∑ r ∈ (Finset.range q).filter Nat.Prime, (1 : ℝ) / r) - Real.log (Real.log q) - M0

noncomputable def mertensAfter (M0 : ℝ) (p : ℕ) : ℝ :=
  (∑ r ∈ (Finset.range (p + 1)).filter Nat.Prime, (1 : ℝ) / r) - Real.log (Real.log p) - M0

noncomputable def logTailCoeff (u : ℝ) : ℝ :=
  (-Real.log (1 - 1 / u) - 1 / u) / (1 / u) ^ 2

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

def TwoVarMertensExcursion (consts : CertifiedConstants) (p_star : ℕ) (eps_ub : ℝ) : Prop :=
  ∃ D_max twin_tail s2_tail : ℝ,
    (∀ q ∈ (Finset.Icc p_star 25000).filter Nat.Prime,
      ∀ p ∈ (Finset.Icc p_star 25000).filter Nat.Prime, q ≤ p →
        mertensAfter consts.M0 p - mertensBefore consts.M0 q ≤ D_max) ∧
    (∀ q ∈ (Finset.Icc p_star 25000).filter Nat.Prime,
      2 / (Real.exp (5.05 : ℝ) * (10.1 : ℝ)) -
        min (mertensBefore consts.M0 q) (-(2.964e-6 : ℝ) / Real.log p_star) ≤ D_max) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p_star ≤ p) →
      (∏ p ∈ S, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ twin_tail) ∧
    (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p_star ≤ p) →
      (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ s2_tail) ∧
    twin_tail * Real.exp (D_max + logTailCoeff p_star * s2_tail) - 1 ≤ eps_ub

def FiniteMertensExcursionPremise : Prop :=
  ∀ consts : CertifiedConstants,
    TwoVarMertensExcursion consts 251 (0.0100583 : ℝ) ∧
    TwoVarMertensExcursion consts 131 (0.0151218 : ℝ) ∧
    TwoVarMertensExcursion consts 29 (0.0620804 : ℝ)

theorem eps_251_bound_le_inv_99 : (0.0100583 : ℝ) ≤ (1 : ℝ) / 99 := by
  norm_num

def SlabNumericCertPremise (c : SlabCert) : Prop :=
  ∀ consts : CertifiedConstants,
    ∀ N : ℕ, Even N → c.X_lo ≤ N → N < c.X_hi →
      ∃ scale main_norm err_norm : ℝ,
        0 < scale ∧
        (if c.X_hi ≤ 10 ^ 84 then scale = (shiftedCoprimeCount N : ℝ)
         else scale = (shiftedCoprimeCount N : ℝ) * vProd N c.z) ∧
        (c.main_lb : ℝ) ≤ main_norm ∧
        err_norm ≤ (c.err_ub : ℝ) ∧
        0 ≤ epdNorm consts c.X_lo ∧
        0 < liRatioUb c.X_lo ∧
        (10 ^ 84 ≤ c.X_lo → vFullLb consts c.z ≤ vProd N c.z) ∧
        (main_norm - err_norm) * scale ≤ switchingBalanceReal N c.z c.y

noncomputable def rayErrorSum (consts : CertifiedConstants) (X_LS : ℝ) : ℝ :=
  let m : ℝ := 16
  let b_a : ℝ := 5 / 2
  let b_q : ℝ := 11 / 2
  let beta : ℝ := (1 - 1 / m) / 3 + (1e-9 : ℝ)
  let log_x : ℝ := Real.log X_LS
  let z0 : ℝ := Real.exp (log_x / m)
  let sqrt_x : ℝ := Real.exp ((1 / 2 : ℝ) * log_x)
  let c_pt : ℝ :=
    cPi consts X_LS + 1 / (16 * Real.pi) + (1.3841 : ℝ) / (sqrt_x * Real.log log_x)
  let odd_sf : ℝ := 4 / Real.pi ^ 2 + 1 / Real.exp ((0.1 : ℝ) * log_x)
  let c4g : ℝ := odd_sf * c_pt
  let mert_coeff : ℝ := (6.836e-6 : ℝ) + (2.964e-6 : ℝ)
  let sum_q_inv : ℝ := Real.log (beta * m) + mert_coeff / ((1 / m) * log_x)
  let err_r1 : ℝ := c4g / (m * consts.U_c * Real.rpow log_x (b_a - 2))
  let err_aq1 : ℝ :=
    ((0.0625 : ℝ) * c_pt * sum_q_inv / (m * consts.U_c)) *
      ((0.5 : ℝ) * log_x + 6) ^ 2 / Real.rpow log_x (b_q - 3)
  let y_over_n : ℝ := Real.exp ((beta - (0.5 : ℝ)) * log_x)
  let g_phi_n05 : ℝ := consts.H_tilde * ((0.25 : ℝ) * log_x + consts.alpha0 + consts.C_f0)
  let err_aq2 : ℝ :=
    (0.5 : ℝ) * c4g * y_over_n * log_x ^ 3 * (1 + g_phi_n05 ^ 3) / (m * consts.U_c)
  let err_q2 : ℝ := log_x ^ 2 / (2 * m * consts.U_c * (z0 - 1))
  let err_one : ℝ := log_x ^ 2 / (m * consts.U_c * X_LS)
  err_r1 + err_aq1 + err_aq2 + err_q2 + err_one

def RayNumericCertPremise (r : RayCert) : Prop :=
  ∀ consts : CertifiedConstants,
    ∀ N : ℕ, Even N → r.X_LS ≤ N →
      ∃ (z y : ℕ) (scale main_coeff : ℝ),
        2 ≤ z ∧ z ≤ y ∧ N ≤ y ^ 4 ∧ N ≤ z * y ^ 3 ∧ 0 < scale ∧
        scale = (shiftedCoprimeCount N : ℝ) * vProd N z ∧
        (r.main_lb : ℝ) ≤ main_coeff ∧
        rayErrorSum consts (r.X_LS : ℝ) ≤ (r.err_ub : ℝ) ∧
        (main_coeff - rayErrorSum consts (r.X_LS : ℝ)) * scale ≤ switchingBalanceReal N z y

end BuchstabSwitching.External
