import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case2ASplit
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case2BNz

/-!
Layer 2D Part 5C-1 (`BfiS1Case2BSplit`):
Exact 4-way shifted-Poisson decomposition `case2BIn2_eq_four_parts` for Case 2B
(`X^(49/100) ≤ K₁ ≤ 16 X^(1/2)`), reusing the `(g₁, g₂)` gcd-fibering `case2G1Set`, `case2G2Set`,
`case2QOf`, `case2_sum_Sblk_sq_eq_gcd_Q` from `BfiS1Case2ASplit` together with
`s1InvPhaseBfi_case2_mul_conj` and `s1_shifted_b_poisson_kloosterman`!
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section

/-- Case 2B inner smoothed square for FIXED `f_odd`, keeping `k₂ ≡ k₁ (mod f_odd)` inside! -/
def case2BIn2 (K₁ v_f f_odd : ℕ) (a_eff : ℤ) (B : ℝ)
    (S_blk : Finset (ℕ × ℕ)) (γ_u : ℕ × ℕ → ℂ) (W_h : ℝ → ℂ) : ℝ :=
  ∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
    if f_odd.Coprime k₁ then
      ∑ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
        ((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) *
        dispPhi ((k₂ : ℝ) / (K₁ : ℝ)) *
        ‖∑ x ∈ S_blk,
          if x.2.Coprime f_odd then
            γ_u x * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              W_h (h : ℝ) * s1InvPhaseBfi (k₁ * x.2) (x.1 * k₂)
                (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
          else 0‖ ^ 2
    else 0

/-- Exact reduced numerator `a_eff * 2^{v_f} * ((u₂ v₂) h₁ - (u₁ v₁) h₂)` (with `f_odd` factored out!). -/
def case2BNInt (v_f : ℕ) (a_eff : ℤ) (q : (ℕ × ℕ) × (ℕ × ℕ)) (h₁ h₂ : ℕ) : ℤ :=
  a_eff * ((2 : ℕ) ^ v_f : ℤ) *
    (((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) - ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ))

/-- Diagonal (`(u₂ v₂) h₁ = (u₁ v₁) h₂`) part of `case2BIn2`. -/
def case2BIn2Diag (R₁ g d₀ K₁ f_odd : ℕ) (B : ℝ)
    (S_blk : Finset (ℕ × ℕ)) (γ_u : ℕ × ℕ → ℂ) (W_h : ℝ → ℂ) : ℂ :=
  ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
    ∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
      ∑ q ∈ case2QOf S_blk g₁ g₂,
        if f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) then
          (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
          ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ = q.1.1 * q.2.1 * h₂ then
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              ∑ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
                dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂) 0
            else 0
        else 0

/-- Zero-frequency (`j = 0`) off-diagonal part of `case2BIn2`. -/
def case2BIn2Zero (R₁ g d₀ K₁ v_f f_odd : ℕ) (a_eff : ℤ) (B : ℝ)
    (S_blk : Finset (ℕ × ℕ)) (γ_u : ℕ × ℕ → ℂ) (W_h : ℝ → ℂ) : ℂ :=
  ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
    ∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
      ∑ q ∈ case2QOf S_blk g₁ g₂,
        if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
          letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
          (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
          ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
          (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
          (𝓕 (dispPhiS : ℝ → ℂ) 0 * s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) 0) *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2)) 0
                (((case2BNInt v_f a_eff q h₁ h₂ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                  (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
            else 0
        else 0

/-- Shifted smooth-dyadic Poisson tail (`|j| > 2^{L_J g₂}`) part of `case2BIn2`. -/
def case2BIn2Tail (R₁ g d₀ K₁ v_f f_odd : ℕ) (L_J : ℕ → ℕ) (a_eff : ℤ) (B : ℝ)
    (S_blk : Finset (ℕ × ℕ)) (γ_u : ℕ × ℕ → ℂ) (W_h : ℝ → ℂ) : ℂ :=
  ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
    ∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
      ∑ q ∈ case2QOf S_blk g₁ g₂,
        if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
          letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
          (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
          ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
          (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              let M := k₁ * (g₂ * q.2.1 * q.2.2)
              let N' : ZMod M := ((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
              let F_j : ℤ → ℂ := fun j =>
                𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd M (j * (k₁ : ℤ)) *
                kloostermanSum M (j : ZMod M) N'
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ((∑' j : ℤ, F_j j) - F_j 0 -
                  ∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                    dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
            else 0
        else 0

/-- Nonzero smooth-dyadic shells (`k_j ≤ L_J g₂`, `s_j ∈ {±1}`, `sign ∈ {+, -}`) of `case2BIn2`. -/
def case2BIn2Nz (R₁ g d₀ K₁ v_a v_f f_odd a_odd : ℕ) (L_J : ℕ → ℕ) (s_a : ℤ) (B : ℝ)
    (S_blk : Finset (ℕ × ℕ)) (γ_u : ℕ × ℕ → ℂ) (W_h : ℝ → ℂ) : ℂ :=
  ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
    ∑ k_j ∈ Finset.range (L_J g₂ + 1),
      ∑ s_j ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
        ((∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
          ∑ q ∈ case2QOf S_blk g₁ g₂,
            if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0) +
        (∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
          ∑ q ∈ case2QOf S_blk g₁ g₂,
            if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                    starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0))

set_option maxHeartbeats 1200000 in
/-- Exact algebraic 4-way shifted-Poisson decomposition of `case2BIn2` via `(g₁, g₂)` gcd-fibering
+ `s1InvPhaseBfi_case2_mul_conj` + `s1_shifted_b_poisson_kloosterman`! -/
theorem case2BIn2_eq_four_parts {R₁ g d₀ K₁ v_a v_f f_odd a_odd : ℕ} {L_J : ℕ → ℕ} {a_eff s_a : ℤ} {A₁ A₂ B : ℝ}
    {S_blk : Finset (ℕ × ℕ)} {γ_u : ℕ × ℕ → ℂ} {W_h : ℝ → ℂ}
    (hK₁ : 1 ≤ K₁) (hfodd1 : 1 ≤ f_odd) (haodd1 : 1 ≤ a_odd)
    (haeff_eq : a_eff = s_a * ((2 : ℕ) ^ v_a * a_odd : ℤ))
    (hS_odd : ∀ x ∈ S_blk, Odd x.1 ∧ Odd x.2)
    (hS_box : ∀ x ∈ S_blk,
      A₁ ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) ≤ (3 / 2 : ℝ) * A₁ ∧
      A₂ ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) ≤ (3 / 2 : ℝ) * A₂)
    (hS_rng : ∀ x ∈ S_blk, (x.1 : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) ∧ (x.2 : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)))
    (hS_cross : ∀ x ∈ S_blk, ∀ y ∈ S_blk, x.1.Coprime y.2) :
    ((case2BIn2 K₁ v_f f_odd a_eff B S_blk γ_u W_h : ℝ) : ℂ) =
      case2BIn2Diag R₁ g d₀ K₁ f_odd B S_blk γ_u W_h +
      case2BIn2Zero R₁ g d₀ K₁ v_f f_odd a_eff B S_blk γ_u W_h +
      case2BIn2Tail R₁ g d₀ K₁ v_f f_odd L_J a_eff B S_blk γ_u W_h +
      case2BIn2Nz R₁ g d₀ K₁ v_a v_f f_odd a_odd L_J s_a B S_blk γ_u W_h := by
  -- Step 1: Expand `‖...‖²`, fiber by `(g₁, g₂)`, apply `s1InvPhaseBfi_case2_mul_conj`, and pull `∑ k₂` inside!
  have hstep1 :
      ((case2BIn2 K₁ v_f f_odd a_eff B S_blk γ_u W_h : ℝ) : ℂ) =
      ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
        ∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
          ∑ q ∈ case2QOf S_blk g₁ g₂,
            if f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) then
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ∑ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
                  dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                  s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂)
                    ((f_odd : ℤ) * case2BNInt v_f a_eff q h₁ h₂)
            else 0 := by
    unfold case2BIn2
    rw [Complex.ofReal_sum]
    have hper_k1 : ∀ k₁ ∈ Finset.Icc 1 (3 * K₁),
        (((if f_odd.Coprime k₁ then
            ∑ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
              ((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) *
              dispPhi ((k₂ : ℝ) / (K₁ : ℝ)) *
              ‖∑ x ∈ S_blk,
                if x.2.Coprime f_odd then
                  γ_u x * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    W_h (h : ℝ) * s1InvPhaseBfi (k₁ * x.2) (x.1 * k₂)
                      (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
                else 0‖ ^ 2
          else 0 : ℝ) : ℂ)) =
        ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀, ∑ q ∈ case2QOf S_blk g₁ g₂,
          if f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) then
            (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
            ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              ∑ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
                dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂)
                  ((f_odd : ℤ) * case2BNInt v_f a_eff q h₁ h₂)
          else 0 := by
      intro k₁ hk₁
      have hk1_pos : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
      by_cases hfk1 : f_odd.Coprime k₁
      · rw [ite_eq_left hfk1, Complex.ofReal_sum]
        have hexp_k2 : ∀ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
            ((((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) *
              dispPhi ((k₂ : ℝ) / (K₁ : ℝ)) *
              ‖∑ x ∈ S_blk,
                if x.2.Coprime f_odd then
                  γ_u x * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    W_h (h : ℝ) * s1InvPhaseBfi (k₁ * x.2) (x.1 * k₂)
                      (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
                else 0‖ ^ 2 : ℝ) : ℂ) =
            ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀, ∑ q ∈ case2QOf S_blk g₁ g₂,
              if f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) then
                (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
                ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  (dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                    s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂)
                      ((f_odd : ℤ) * case2BNInt v_f a_eff q h₁ h₂))
              else 0 := by
          intro k₂ _
          have hnorm :
              ((‖∑ x ∈ S_blk,
                  if x.2.Coprime f_odd then
                    γ_u x * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      W_h (h : ℝ) * s1InvPhaseBfi (k₁ * x.2) (x.1 * k₂)
                        (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))
                  else 0‖ ^ 2 : ℝ) : ℂ) =
              ∑ x₁ ∈ S_blk, ∑ x₂ ∈ S_blk,
                if x₁.2.Coprime f_odd ∧ x₂.2.Coprime f_odd then
                  (γ_u x₁ * starRingEnd ℂ (γ_u x₂)) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    (s1InvPhaseBfi (k₁ * x₁.2) (x₁.1 * k₂) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h₁ : ℤ)) *
                      starRingEnd ℂ (s1InvPhaseBfi (k₁ * x₂.2) (x₂.1 * k₂)
                        (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h₂ : ℤ))))
                else 0 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
            simp only [map_sum]
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ => ?_
            by_cases h1 : x₁.2.Coprime f_odd <;> by_cases h2 : x₂.2.Coprime f_odd
            · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, map_mul, map_sum]
              calc (γ_u x₁ * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                      s1InvPhaseBfi (k₁ * x₁.2) (x₁.1 * k₂) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))) *
                    (starRingEnd ℂ (γ_u x₂) * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, starRingEnd ℂ (W_h (h : ℝ) *
                      s1InvPhaseBfi (k₁ * x₂.2) (x₂.1 * k₂) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h : ℤ))))
                  = (γ_u x₁ * starRingEnd ℂ (γ_u x₂)) *
                    ((∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h₁ : ℝ) *
                      s1InvPhaseBfi (k₁ * x₁.2) (x₁.1 * k₂) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h₁ : ℤ))) *
                    (∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, starRingEnd ℂ (W_h (h₂ : ℝ) *
                      s1InvPhaseBfi (k₁ * x₂.2) (x₂.1 * k₂) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h₂ : ℤ))))) := by ring
                _ = _ := by
                    congr 1
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun h₁ _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => by rw [map_mul]; ring
            · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2), (starRingEnd ℂ).map_zero, mul_zero]
            · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1)]
            · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1)]
          rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, hnorm]
          change (((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
              dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) * _ = _
          rw [case2_sum_Sblk_sq_eq_gcd_Q hS_odd hS_rng]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => Finset.sum_congr rfl fun q hq => ?_
          have hqp := case2QOf_props (R₁ := R₁) (g := g) (d₀ := d₀) hS_odd hS_box hS_cross hq
          have hcross := hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hf_iff : ((g₂ * q.2.1).Coprime f_odd ∧ (g₂ * q.2.2).Coprime f_odd) ↔ f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) := by
            constructor
            · rintro ⟨hc1, hc2⟩
              exact hfk1.mul_right (hc1.symm.mul_right ((Nat.coprime_mul_iff_left.mp hc2).2.symm))
            · intro hcf
              have hc_s : f_odd.Coprime (g₂ * q.2.1 * q.2.2) := (Nat.coprime_mul_iff_right.mp hcf).2
              exact ⟨(hc_s.coprime_dvd_right (dvd_mul_right (g₂ * q.2.1) q.2.2)).symm,
                (hc_s.coprime_dvd_right ⟨q.2.1, by ring⟩).symm⟩
          have hr_iff : (g₁ * q.1.1 * q.1.2).Coprime k₁ ↔ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) :=
            ⟨fun h => h.mul_right hcross, fun h => (Nat.coprime_mul_iff_right.mp h).1⟩
          by_cases hcf : (g₂ * q.2.1).Coprime f_odd ∧ (g₂ * q.2.2).Coprime f_odd
          · rw [ite_eq_left hcf]
            have hcf' : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) := hf_iff.mp hcf
            by_cases hrk : (g₁ * q.1.1 * q.1.2).Coprime k₁
            · rw [ite_eq_left ⟨hcf', hr_iff.mp hrk⟩]
              have hph : ∀ h₁ h₂ : ℕ,
                  s1InvPhaseBfi (k₁ * (g₂ * q.2.1)) ((g₁ * q.1.1) * k₂) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h₁ : ℤ)) *
                    starRingEnd ℂ (s1InvPhaseBfi (k₁ * (g₂ * q.2.2)) ((g₁ * q.1.2) * k₂)
                      (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h₂ : ℤ))) =
                  s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂)
                    ((f_odd : ℤ) * case2BNInt v_f a_eff q h₁ h₂) := fun h₁ h₂ => by
                have := s1InvPhaseBfi_case2_mul_conj (k₂ := k₂) hk1_pos hqp.2.2.1 hqp.2.2.2.2.2.2.2.2.1
                  hqp.2.2.2.2.2.2.2.2.2.1 hcross (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ)) (h₁ : ℤ) (h₂ : ℤ)
                rw [ite_eq_left hrk] at this
                rw [this]; congr 1; unfold case2BNInt; push_cast; ring
              simp_rw [hph, Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => by ring
            · rw [ite_eq_right (fun h => hrk (hr_iff.mpr h.2))]
              have hph0 : ∀ h₁ h₂ : ℕ,
                  s1InvPhaseBfi (k₁ * (g₂ * q.2.1)) ((g₁ * q.1.1) * k₂) (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h₁ : ℤ)) *
                    starRingEnd ℂ (s1InvPhaseBfi (k₁ * (g₂ * q.2.2)) ((g₁ * q.1.2) * k₂)
                      (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ) * (h₂ : ℤ))) = 0 := fun h₁ h₂ => by
                have := s1InvPhaseBfi_case2_mul_conj (k₂ := k₂) hk1_pos hqp.2.2.1 hqp.2.2.2.2.2.2.2.2.1
                  hqp.2.2.2.2.2.2.2.2.2.1 hcross (a_eff * (((2 : ℕ) ^ v_f * f_odd : ℕ) : ℤ)) (h₁ : ℤ) (h₂ : ℤ)
                rw [ite_eq_right hrk] at this; exact this
              simp_rw [hph0, mul_zero, Finset.sum_const_zero, mul_zero]
          · rw [ite_eq_right hcf, mul_zero, ite_eq_right (fun h => hcf (hf_iff.mpr h.1))]
        rw [Finset.sum_congr rfl hexp_k2]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g₂ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hc : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2))
        · simp_rw [ite_eq_left hc, ← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => by rw [← Finset.mul_sum]
        · simp_rw [ite_eq_right hc, Finset.sum_const_zero]
      · rw [ite_eq_right hfk1, Complex.ofReal_zero]
        symm; refine Finset.sum_eq_zero fun g₁ _ => Finset.sum_eq_zero fun g₂ _ => Finset.sum_eq_zero fun q _ => ?_
        exact ite_eq_right fun h => hfk1 (Nat.coprime_mul_iff_right.mp h.1).1
    rw [Finset.sum_congr rfl hper_k1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_comm
  -- Step 2: Split each `(g₁, g₂, k₁, q)` into Diagonal + Off-diagonal, then apply `s1_shifted_b_poisson_kloosterman`!
  rw [hstep1]
  unfold case2BIn2Diag case2BIn2Zero case2BIn2Tail case2BIn2Nz
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g₁ _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g₂ _ => ?_
  have hnz_pull :
      (∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ s_j ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
        ((∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂,
            if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0) +
         (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂,
            if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                    starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0))) =
      ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂,
        if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
          letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
          (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
          ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
          (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              let M := k₁ * (g₂ * q.2.1 * q.2.2)
              let N' : ZMod M := ((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
              let F_j : ℤ → ℂ := fun j =>
                𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd M (j * (k₁ : ℤ)) *
                kloostermanSum M (j : ZMod M) N'
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                (∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
            else 0
        else 0 := by
    have hsw_sj : ∀ k_j,
        (∑ s_j ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
          ((∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂,
              if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                  (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                  k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
                letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
                (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
                ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                  s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                      W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                      kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                        ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                        ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                            ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                              ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                          (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                    else 0
              else 0) +
           (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂,
              if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                  (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                  k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
                letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
                (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
                ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                  s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                      starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                      kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                        ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                        ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                            ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                              ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                          (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                    else 0
              else 0))) =
        ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂,
          if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
              (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
              k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
            letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
            (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
            ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
            (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                let M := k₁ * (g₂ * q.2.1 * q.2.2)
                let N' : ZMod M := ((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                  (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
                let F_j : ℤ → ℂ := fun j =>
                  𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                  s1InvPhaseBfi f_odd M (j * (k₁ : ℤ)) *
                  kloostermanSum M (j : ZMod M) N'
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                    dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ)))
              else 0
          else 0 := by
      intro k_j
      conv_lhs =>
        arg 2; ext s_j
        rw [← Finset.sum_add_distrib]
        arg 2; ext k₁
        rw [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ (-1 : ℤ))]
      by_cases hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
          (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
          k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0
      · simp_rw [dite_eq_left hcop]
        have : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
        set M := k₁ * (g₂ * q.2.1 * q.2.2)
        set pref : ℂ := (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
          ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
          (((K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ) : ℝ) : ℂ)
        have hpos_eq : ∀ (s_j : ℤ) (j : ℕ) (h₁ h₂ : ℕ), a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ →
            kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
              ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                  ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)) =
            kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
              (((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)) := by
          intro s_j j h₁ h₂ hgt
          congr 2; congr 1
          have hZ : s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
              ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) =
              case2BNInt v_f a_eff q h₁ h₂ := by
            unfold case2BNInt
            rw [Nat.cast_sub hgt.le, haeff_eq, pow_add]; push_cast; ring
          rw [hZ]
        have hneg_eq : ∀ (s_j : ℤ) (j : ℕ) (h₁ h₂ : ℕ), a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ →
            kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
              ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                  ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)) =
            kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
              (((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)) := by
          intro s_j j h₁ h₂ hgt
          congr 2; congr 1
          have hZ : -s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
              ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) =
              case2BNInt v_f a_eff q h₁ h₂ := by
            unfold case2BNInt
            rw [Nat.cast_sub hgt.le, haeff_eq, pow_add]; push_cast; ring
          rw [hZ]
        have hcomb (s_j : ℤ) :
            (pref * ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd M ((s_j * (j : ℤ)) * (k₁ : ℤ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) : ZMod M)) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))
                  else 0) +
            (pref * ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd M ((s_j * (j : ℤ)) * (k₁ : ℤ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                    starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                    kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
                      ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) : ZMod M)) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))
                  else 0) =
            pref * ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  dyadPart k_j (j : ℝ) *
                  (𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                    s1InvPhaseBfi f_odd M ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                    kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
                      (((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)))
              else 0 := by
          rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
          have h1 : ∀ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
              (𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd M ((s_j * (j : ℤ)) * (k₁ : ℤ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) : ZMod M)) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))
                  else 0) +
              (𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd M ((s_j * (j : ℤ)) * (k₁ : ℤ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                    starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                    kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
                      ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) : ZMod M)) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))
                  else 0) =
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  (dyadPart k_j (j : ℝ) *
                    (𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                      s1InvPhaseBfi f_odd M ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                      kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
                        (((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                          (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))))
                else 0 := by
            intro j _
            rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h₁ _ => ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h₂ _ => ?_
            rcases lt_trichotomy (q.1.2 * q.2.2 * h₁) (q.1.1 * q.2.1 * h₂) with hlt | heq | hgt
            · have ha_lt : a_odd * (q.1.2 * q.2.2) * h₁ < a_odd * (q.1.1 * q.2.1) * h₂ := by
                rw [mul_assoc a_odd, mul_assoc a_odd]; exact Nat.mul_lt_mul_of_pos_left hlt haodd1
              rw [ite_eq_right (not_lt.mpr ha_lt.le), ite_eq_left ha_lt, ite_eq_left hlt.ne, zero_add,
                hneg_eq s_j j h₁ h₂ ha_lt]; ring
            · have ha_eq : a_odd * (q.1.2 * q.2.2) * h₁ = a_odd * (q.1.1 * q.2.1) * h₂ := by
                rw [mul_assoc a_odd, mul_assoc a_odd, heq]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (not_not.mpr heq), add_zero, mul_zero]
            · have ha_gt : a_odd * (q.1.1 * q.2.1) * h₂ < a_odd * (q.1.2 * q.2.2) * h₁ := by
                rw [mul_assoc a_odd, mul_assoc a_odd]; exact Nat.mul_lt_mul_of_pos_left hgt haodd1
              rw [ite_eq_left ha_gt, ite_eq_right (not_lt.mpr ha_gt.le), ite_eq_left hgt.ne', add_zero,
                hpos_eq s_j j h₁ h₂ ha_gt]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => ?_
          by_cases hne : q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂
          · simp_rw [ite_eq_left hne, ← Finset.mul_sum]
          · simp_rw [ite_eq_right hne, Finset.sum_const_zero]
        rw [hcomb 1, hcomb (-1), ← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h₂ _ => ?_
        by_cases hne : q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂
        · rw [ite_eq_left hne, ite_eq_left hne, ite_eq_left hne, ← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Int.cast_natCast]; ring
        · rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hne, add_zero]
      · simp_rw [dite_eq_right hcop, add_zero]
    rw [Finset.sum_congr rfl fun k_j _ => hsw_sj k_j]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
        (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
        k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0
    · simp_rw [dite_eq_left hcop, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => ?_
      by_cases hne : q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂
      · simp_rw [ite_eq_left hne, ← Finset.mul_sum]
      · simp_rw [ite_eq_right hne, Finset.sum_const_zero]
    · simp_rw [dite_eq_right hcop, Finset.sum_const_zero]
  rw [hnz_pull, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hk1_pos : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
  have hqp := case2QOf_props (R₁ := R₁) (g := g) (d₀ := d₀) hS_odd hS_box hS_cross hq
  have hM_pos : 1 ≤ k₁ * (g₂ * q.2.1 * q.2.2) :=
    Nat.mul_pos hk1_pos (Nat.mul_pos (Nat.mul_pos hqp.2.2.1 hqp.2.2.2.2.2.2.2.2.1) hqp.2.2.2.2.2.2.2.2.2.1)
  have hM_ne : k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 := by omega
  by_cases hc : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2))
  · have hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
        (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 := ⟨hc.1, hc.2, hM_ne⟩
    rw [ite_eq_left hc, ite_eq_left hc, dite_eq_left hcop, dite_eq_left hcop, dite_eq_left hcop]
    have : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hM_ne⟩
    set M := k₁ * (g₂ * q.2.1 * q.2.2)
    set pref0 : ℂ := (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
      ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)))
    have hRHS_eq :
        pref0 * (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if q.1.2 * q.2.2 * h₁ = q.1.1 * q.2.1 * h₂ then
            W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
            ∑ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
              dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) * s1InvPhaseBfi M ((g₁ * q.1.1 * q.1.2) * k₂) 0
          else 0) +
        pref0 * (((K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ) : ℝ) : ℂ) *
          (𝓕 (dispPhiS : ℝ → ℂ) 0 * s1InvPhaseBfi f_odd M 0) *
          (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              kloostermanSum M 0 (((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))
            else 0) +
        pref0 * (((K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ) : ℝ) : ℂ) *
          (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              let N' : ZMod M := ((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
              let F_j : ℤ → ℂ := fun j =>
                𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd M (j * (k₁ : ℤ)) *
                kloostermanSum M (j : ZMod M) N'
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ((∑' j : ℤ, F_j j) - F_j 0 -
                  ∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                    dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
            else 0) +
        pref0 * (((K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ) : ℝ) : ℂ) *
          (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              let N' : ZMod M := ((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
              let F_j : ℤ → ℂ := fun j =>
                𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd M (j * (k₁ : ℤ)) *
                kloostermanSum M (j : ZMod M) N'
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                (∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
            else 0) =
        pref0 * ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
          ∑ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
            dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
            s1InvPhaseBfi M ((g₁ * q.1.1 * q.1.2) * k₂) ((f_odd : ℤ) * case2BNInt v_f a_eff q h₁ h₂) := by
      have h3_comb :
          pref0 * (((K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ) : ℝ) : ℂ) *
            (𝓕 (dispPhiS : ℝ → ℂ) 0 * s1InvPhaseBfi f_odd M 0) *
            (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                kloostermanSum M 0 (((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                  (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))
              else 0) +
          pref0 * (((K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ) : ℝ) : ℂ) *
            (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                let N' : ZMod M := ((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                  (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
                let F_j : ℤ → ℂ := fun j =>
                  𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                  s1InvPhaseBfi f_odd M (j * (k₁ : ℤ)) *
                  kloostermanSum M (j : ZMod M) N'
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  ((∑' j : ℤ, F_j j) - F_j 0 -
                    ∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                      dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
              else 0) +
          pref0 * (((K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ) : ℝ) : ℂ) *
            (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                let N' : ZMod M := ((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                  (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
                let F_j : ℤ → ℂ := fun j =>
                  𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                  s1InvPhaseBfi f_odd M (j * (k₁ : ℤ)) *
                  kloostermanSum M (j : ZMod M) N'
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  (∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                    dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
              else 0) =
          pref0 * ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              ∑ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
                dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                s1InvPhaseBfi M ((g₁ * q.1.1 * q.1.2) * k₂) ((f_odd : ℤ) * case2BNInt v_f a_eff q h₁ h₂)
            else 0 := by
        rw [mul_assoc (pref0 * (((K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ) : ℝ) : ℂ)), ← mul_add, ← mul_add, mul_assoc pref0]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        by_cases hne : q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂
        · rw [ite_eq_left hne, ite_eq_left hne, ite_eq_left hne, ite_eq_left hne]
          have hpois := s1_shifted_b_poisson_kloosterman hK₁ hM_pos hfodd1 hcop.2.1 hcop.1
            (k₁ := k₁) (case2BNInt v_f a_eff q h₁ h₂)
          rw [hpois]; push_cast; simp only [Int.cast_zero, zero_mul, zero_div]; ring
        · rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hne, ite_eq_right hne]; ring
      rw [add_assoc, add_assoc, ← add_assoc (pref0 * _ * _ * _), h3_comb, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h₂ _ => ?_
      by_cases heq : q.1.2 * q.2.2 * h₁ = q.1.1 * q.2.1 * h₂
      · rw [ite_eq_left heq, ite_eq_right (not_not.mpr heq), add_zero]
        have hN0 : (f_odd : ℤ) * case2BNInt v_f a_eff q h₁ h₂ = 0 := by
          unfold case2BNInt
          have hsub : ((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) - ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ) = 0 := by
            have : ((q.1.2 * q.2.2 * h₁ : ℕ) : ℤ) = ((q.1.1 * q.2.1 * h₂ : ℕ) : ℤ) := by exact_mod_cast heq
            push_cast; push_cast at this; linarith only [this]
          rw [hsub, mul_zero, mul_zero]
        rw [hN0]
      · rw [ite_eq_right heq, ite_eq_left heq, zero_add]
    exact hRHS_eq.symm
  · have hnc : ¬ (f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
        (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0) :=
      fun h => hc ⟨h.1, h.2.1⟩
    rw [ite_eq_right hc, ite_eq_right hc, dite_eq_right hnc, dite_eq_right hnc, dite_eq_right hnc]; ring

end
end Bfi47
