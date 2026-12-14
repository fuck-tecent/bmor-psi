import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S3Core

/-!
`Part1Type2S3Vne0`: Shared Stage-3 absolute Kloosterman sum `type2S3AbsSum` and the
`V ≠ 0` bound (`type2_s3_Vne0_bound`) via Weil + `(d, g)` swap + `(k₁, h₂)` Ramanujan bound.
-/

namespace MaynardPascadi.Part1Type2S3

open Finset Filter MeasureTheory Set Real Complex
open scoped ContDiff SchwartzMap FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core
open MaynardPascadi.Part1Type2S1
open MaynardPascadi.Part1Type2S2

noncomputable section

/-! ### 1. Shared Stage-3 absolute Kloosterman sum and `gcd` invariance under units -/

/-- Multiplying `(E : ZMod W)` by a unit `u : (ZMod W)ˣ` preserves `gcd(·.val, W)`. -/
lemma gcd_unit_mul_intCast_zmod {W : ℕ} (hW : 1 ≤ W) [NeZero W] (u : (ZMod W)ˣ) (E : ℤ) :
    Nat.gcd (((u : ZMod W) * (E : ZMod W)).val) W = Nat.gcd E.natAbs W := by
  have hcop_u : (u : ZMod W).val.Coprime W := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using u.isUnit)
  have hmod : (W : ℤ) ∣ (((u : ZMod W).val : ℤ) * E - ((((u : ZMod W) * (E : ZMod W)).val : ℕ) : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    simp only [ZMod.natCast_zmod_val, sub_self]
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    set g := Nat.gcd (((u : ZMod W) * (E : ZMod W)).val) W
    have hgW : g ∣ W := Nat.gcd_dvd_right _ _
    have hgx : g ∣ ((u : ZMod W) * (E : ZMod W)).val := Nat.gcd_dvd_left _ _
    have hg_uE : (g : ℤ) ∣ ((u : ZMod W).val : ℤ) * E := by
      have h1 : (g : ℤ) ∣ (((u : ZMod W).val : ℤ) * E - ((((u : ZMod W) * (E : ZMod W)).val : ℕ) : ℤ)) :=
        dvd_trans (by exact_mod_cast hgW) hmod
      have h2 : (g : ℤ) ∣ ((((u : ZMod W) * (E : ZMod W)).val : ℕ) : ℤ) := by exact_mod_cast hgx
      have h3 := dvd_add h1 h2
      simpa using h3
    have hcop_gu : g.Coprime (u : ZMod W).val := (hcop_u.coprime_dvd_right hgW).symm
    have hgN : g ∣ (u : ZMod W).val * E.natAbs := by
      have h1 : g ∣ (((u : ZMod W).val : ℤ) * E).natAbs := Int.natCast_dvd.mp hg_uE
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact h1
    exact hcop_gu.dvd_of_dvd_mul_left hgN
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    set g := Nat.gcd E.natAbs W
    have hgW : g ∣ W := Nat.gcd_dvd_right _ _
    have hgE : (g : ℤ) ∣ E := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have h1 : (g : ℤ) ∣ (((u : ZMod W).val : ℤ) * E - ((((u : ZMod W) * (E : ZMod W)).val : ℕ) : ℤ)) :=
      dvd_trans (by exact_mod_cast hgW) hmod
    have h2 : (g : ℤ) ∣ ((u : ZMod W).val : ℤ) * E := dvd_mul_of_dvd_right hgE _
    have h3 : (g : ℤ) ∣ ((((u : ZMod W) * (E : ZMod W)).val : ℕ) : ℤ) := by
      have := dvd_sub h2 h1
      simpa using this
    exact Int.natCast_dvd_natCast.mp h3

/-- Stage-3 absolute Kloosterman sum over `(d, g, r₁, r₁', r₂, r₂', h, h', h₂, h₂', ℓ, ℓ₂, k₁, k₂)`
filtered by `P V` where `V = s₂'(h s₁' - h' s₁) - s₂(h₂ s₁' - h₂' s₁)`. -/
def type2S3AbsSum (D_set : Finset ℕ) (R_set : ℕ → Finset ℕ) (a : ℕ → ℕ → ℤ)
    (G H_G L_G : ℕ) (P : ℤ → Prop) [DecidablePred P] : ℝ :=
  ∑ d ∈ D_set,
    ∑ g ∈ Finset.Ico G (2 * G),
      ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
        ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'),
          ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
            ∑ r₂' ∈ (R_set d).filter (fun r₂' : ℕ => Nat.gcd r₁ r₂' = g ∧ Nat.gcd r₁' r₂' = g),
              let s₁ := r₁ / g; let s₁' := r₁' / g; let s₂ := r₂ / g; let s₂' := r₂' / g
              (1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * (s₂ : ℝ) * (s₂' : ℝ))) *
                ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    ∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                      ∑ h₂' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        if P ((s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) -
                              (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ))) then
                          if hcop : 1 ≤ d * g ∧ 1 ≤ s₁ ∧ 1 ≤ s₁' ∧ 1 ≤ s₂ ∧ 1 ≤ s₂' ∧
                              (d * g).Coprime s₁ ∧ (d * g).Coprime s₁' ∧
                              (d * g).Coprime s₂ ∧ (d * g).Coprime s₂' ∧
                              s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ s₁.Coprime s₂' ∧ s₁'.Coprime s₂' ∧
                              (a d r₁).natAbs.Coprime (d * g) ∧ (a d r₁').natAbs.Coprime (d * g) then
                            let : NeZero (d * g) := ⟨by omega⟩
                            let : NeZero s₁ := ⟨by omega⟩
                            let : NeZero s₁' := ⟨by omega⟩
                            let : NeZero s₂ := ⟨by omega⟩
                            let : NeZero s₂' := ⟨by omega⟩
                            let y_dg : ZMod (d * g) :=
                              (a d r₁ : ZMod (d * g)) *
                                ((↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
                                  ((h : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                                   (h' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) -
                                 (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
                                  ((h₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                                   (h₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))))
                            let B_s2 : ZMod s₂ :=
                              ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂) -
                               (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) *
                              (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)
                            let B_s2' : ZMod s₂' :=
                              ((h₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂') -
                               (h₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) *
                              (a d r₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')
                            let B_s1 : ZMod s₁ :=
                              (a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
                                ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
                                 (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))
                            let B_s1' : ZMod s₁' :=
                              (a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
                                ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
                                 (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))
                            ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                              ∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                                ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                                  ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                                    let x_dg : ZMod (d * g) :=
                                      ((ℓ : ZMod (d * g)) * (a d r₂ : ZMod (d * g)) *
                                          (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                                       (ℓ₂ : ZMod (d * g)) * (a d r₂' : ZMod (d * g)) *
                                          (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                      (a d r₁ : ZMod (d * g))⁻¹
                                    let U_dg : ZMod (d * g) :=
                                      x_dg + (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) +
                                        ((a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) * (k₂ : ZMod (d * g)) *
                                          (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))
                                    ‖kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) B_s2‖ *
                                      ‖kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) B_s2'‖ *
                                      ‖kloostermanSum (d * g) U_dg y_dg‖ *
                                      ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁)) B_s1‖ *
                                      ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁')) B_s1'‖
                          else 0
                        else 0

/-! ### 2. Helper bounds on `k`-sums and `ℓ`-sums -/

/-- Sum over `1 ≤ |ℓ| ≤ L_G` of `‖K(s; ℓ * u, B)‖` via Weil + `sum_sqrt_gcd_Icc_le`. -/
lemma sum_weil_nonzero_Icc_le {s L_G : ℕ} (hs : 1 ≤ s) (hLG : 1 ≤ L_G) [NeZero s]
    (u : (ZMod s)ˣ) (B : ZMod s) :
    (∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
      ‖kloostermanSum s ((ℓ : ZMod s) * (u : ZMod s)) B‖) ≤
    2 * (L_G : ℝ) * (s.divisors.card : ℝ) ^ 2 * Real.sqrt (s : ℝ) := by
  have hpt : ∀ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
      ‖kloostermanSum s ((ℓ : ZMod s) * (u : ZMod s)) B‖ ≤
      ((s.divisors.card : ℝ) * Real.sqrt (s : ℝ)) * Real.sqrt ((ℓ.natAbs.gcd s : ℕ) : ℝ) := by
    intro ℓ _
    refine (Smooth.norm_kloostermanSum_le_weil _ _).trans ?_
    have hgcd_le : ((((ℓ : ZMod s) * (u : ZMod s)).val.gcd B.val).gcd s) ≤ ℓ.natAbs.gcd s := by
      have hdvd : ((((ℓ : ZMod s) * (u : ZMod s)).val.gcd B.val).gcd s) ∣
          ((ℓ : ZMod s) * (u : ZMod s)).val.gcd s :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
      have heq : ((ℓ : ZMod s) * (u : ZMod s)).val.gcd s = ℓ.natAbs.gcd s := by
        rw [mul_comm]; exact gcd_unit_mul_intCast_zmod hs u ℓ
      rw [heq] at hdvd
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hs) hdvd
    have hsqrt : Real.sqrt (((((ℓ : ZMod s) * (u : ZMod s)).val.gcd B.val).gcd s : ℕ) : ℝ) ≤
        Real.sqrt ((ℓ.natAbs.gcd s : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hgcd_le)
    calc (s.divisors.card : ℝ) * Real.sqrt (((((ℓ : ZMod s) * (u : ZMod s)).val.gcd B.val).gcd s : ℕ) : ℝ) * Real.sqrt (s : ℝ)
        = ((s.divisors.card : ℝ) * Real.sqrt (s : ℝ)) *
            Real.sqrt (((((ℓ : ZMod s) * (u : ZMod s)).val.gcd B.val).gcd s : ℕ) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
  calc _ ≤ ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
          ((s.divisors.card : ℝ) * Real.sqrt (s : ℝ)) * Real.sqrt ((ℓ.natAbs.gcd s : ℕ) : ℝ) :=
        Finset.sum_le_sum hpt
    _ = ((s.divisors.card : ℝ) * Real.sqrt (s : ℝ)) *
          ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0), Real.sqrt ((ℓ.natAbs.gcd s : ℕ) : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((s.divisors.card : ℝ) * Real.sqrt (s : ℝ)) * (2 * (L_G : ℝ) * (s.divisors.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_sqrt_gcd_Icc_le hLG hs) (by positivity)
    _ = 2 * (L_G : ℝ) * (s.divisors.card : ℝ) ^ 2 * Real.sqrt (s : ℝ) := by ring

/-- Combined `(h₂, k₁)` bound for `V ≠ 0`: sums `‖K(s₁; k₁ * u, v * (c - s₂ * h₂))‖` over
`k₁ ∈ [-L_G, L_G]` and `h₂ ∈ [-H_G, H_G] \ {0}` using Weil for `k₁ ≠ 0` and Ramanujan +
`card_int_Icc_linear_dvd_le` for `k₁ = 0`. -/
lemma sum_h2_k1_Vne0_le {s₁ s₂ H_G L_G : ℕ} (hs1 : 1 ≤ s₁) (hs2 : 1 ≤ s₂) (hHG : 1 ≤ H_G) (hLG : 1 ≤ L_G)
    (hcop : s₁.Coprime s₂) [NeZero s₁]
    (u v : (ZMod s₁)ˣ) (c_lin : ℤ) :
    (∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
      ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
        ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (u : ZMod s₁))
          ((v : ZMod s₁) * ((c_lin - (s₂ : ℤ) * h₂ : ℤ) : ZMod s₁))‖) ≤
    4 * (s₁.divisors.card : ℝ) ^ 2 * ((H_G : ℝ) * (L_G : ℝ) * Real.sqrt (s₁ : ℝ) + (H_G : ℝ) + (s₁ : ℝ)) := by
  have hsplit_k : ∀ h₂ : ℤ,
      (∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
        ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (u : ZMod s₁))
          ((v : ZMod s₁) * ((c_lin - (s₂ : ℤ) * h₂ : ℤ) : ZMod s₁))‖) =
      ‖kloostermanSum s₁ 0 ((c_lin - (s₂ : ℤ) * h₂ : ℤ) : ZMod s₁)‖ +
        ∑ k₁ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
          ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (u : ZMod s₁))
            ((v : ZMod s₁) * ((c_lin - (s₂ : ℤ) * h₂ : ℤ) : ZMod s₁))‖ := fun h₂ => by
    have herase : (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0) =
        (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).erase 0 := by
      ext k; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
    rw [herase, ← Finset.add_sum_erase (a := (0 : ℤ)) _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    simp only [Int.cast_zero, zero_mul, kloostermanSum_zero_mul_unit]
  simp_rw [hsplit_k, Finset.sum_add_distrib]
  -- Part 1 (`k₁ = 0`): Ramanujan + `card_int_Icc_linear_dvd_le`!
  have hk0_bd : (∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
        ‖kloostermanSum s₁ 0 ((c_lin - (s₂ : ℤ) * h₂ : ℤ) : ZMod s₁)‖) ≤
      (s₁.divisors.card : ℝ) * (2 * (H_G : ℝ) + (s₁ : ℝ)) := by
    calc _ ≤ ∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
            ∑ e ∈ s₁.divisors, if (e : ℤ) ∣ (c_lin - (s₂ : ℤ) * h₂) then (e : ℝ) else 0 :=
          Finset.sum_le_sum fun h₂ _ => norm_kloostermanSum_zero_le_divisors _
      _ = ∑ e ∈ s₁.divisors, (e : ℝ) *
            ((((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter
              (fun h₂ : ℤ => (e : ℤ) ∣ (c_lin - (s₂ : ℤ) * h₂))).card : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ s₁.divisors, (2 * (H_G : ℝ) + (s₁ : ℝ)) := by
          refine Finset.sum_le_sum fun e he => ?_
          have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
          have he_dvd : e ∣ s₁ := Nat.dvd_of_mem_divisors he
          have he_le : (e : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast Nat.le_of_dvd hs1 he_dvd
          have hcop_es2 : IsCoprime (s₂ : ℤ) (e : ℤ) :=
            Int.isCoprime_iff_nat_coprime.mpr (by simpa using (hcop.coprime_dvd_left he_dvd).symm)
          have hcard_e : ((((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter
                (fun h₂ : ℤ => (e : ℤ) ∣ (c_lin - (s₂ : ℤ) * h₂))).card : ℝ) ≤
              2 * (H_G : ℝ) / (e : ℝ) + 1 := by
            have hsub : ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter
                  (fun h₂ : ℤ => (e : ℤ) ∣ (c_lin - (s₂ : ℤ) * h₂)) ⊆
                (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (fun h₂ : ℤ => (e : ℤ) ∣ (c_lin - (s₂ : ℤ) * h₂)) :=
              fun h hh => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩
            exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans
              (card_int_Icc_linear_dvd_le hHG he1 c_lin (s₂ : ℤ) hcop_es2)
          have hepos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
          calc (e : ℝ) * _ ≤ (e : ℝ) * (2 * (H_G : ℝ) / (e : ℝ) + 1) := mul_le_mul_of_nonneg_left hcard_e hepos.le
            _ = 2 * (H_G : ℝ) + (e : ℝ) := by field_simp [hepos.ne']
            _ ≤ 2 * (H_G : ℝ) + (s₁ : ℝ) := by linarith only [he_le]
      _ = (s₁.divisors.card : ℝ) * (2 * (H_G : ℝ) + (s₁ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Part 2 (`k₁ ≠ 0`): `sum_weil_nonzero_Icc_le`!
  have hHcard : (((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).card : ℝ) ≤ 2 * (H_G : ℝ) := by
    have hsub : (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0) ⊆
        (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).erase 0 := fun h hh =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
    have hc : ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).card ≤ 2 * H_G := by
      calc _ ≤ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).erase 0).card := Finset.card_le_card hsub
        _ = (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).card - 1 :=
            Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        _ = 2 * H_G := by rw [Int.card_Icc]; omega
    exact_mod_cast hc
  have hkne_bd : (∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
        ∑ k₁ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
          ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (u : ZMod s₁))
            ((v : ZMod s₁) * ((c_lin - (s₂ : ℤ) * h₂ : ℤ) : ZMod s₁))‖) ≤
      4 * (H_G : ℝ) * (L_G : ℝ) * (s₁.divisors.card : ℝ) ^ 2 * Real.sqrt (s₁ : ℝ) := by
    calc _ ≤ ∑ _h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
            (2 * (L_G : ℝ) * (s₁.divisors.card : ℝ) ^ 2 * Real.sqrt (s₁ : ℝ)) :=
          Finset.sum_le_sum fun h₂ _ => sum_weil_nonzero_Icc_le hs1 hLG u _
      _ = (((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).card : ℝ) *
            (2 * (L_G : ℝ) * (s₁.divisors.card : ℝ) ^ 2 * Real.sqrt (s₁ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (H_G : ℝ)) * (2 * (L_G : ℝ) * (s₁.divisors.card : ℝ) ^ 2 * Real.sqrt (s₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hHcard (by positivity)
      _ = 4 * (H_G : ℝ) * (L_G : ℝ) * (s₁.divisors.card : ℝ) ^ 2 * Real.sqrt (s₁ : ℝ) := by ring
  have hτ_ge1 : (1 : ℝ) ≤ (s₁.divisors.card : ℝ) := by
    have : 1 ≤ s₁.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.ne_of_gt hs1)⟩
    exact_mod_cast this
  have hτ12 : (s₁.divisors.card : ℝ) ≤ (s₁.divisors.card : ℝ) ^ 2 := by nlinarith
  have hk0' : (s₁.divisors.card : ℝ) * (2 * (H_G : ℝ) + (s₁ : ℝ)) ≤
      4 * (s₁.divisors.card : ℝ) ^ 2 * ((H_G : ℝ) + (s₁ : ℝ)) := by
    have h1 : 2 * (H_G : ℝ) + (s₁ : ℝ) ≤ 4 * ((H_G : ℝ) + (s₁ : ℝ)) := by
      linarith only [(Nat.cast_nonneg H_G : (0 : ℝ) ≤ (H_G : ℝ)), (Nat.cast_nonneg s₁ : (0 : ℝ) ≤ (s₁ : ℝ))]
    calc _ ≤ (s₁.divisors.card : ℝ) ^ 2 * (4 * ((H_G : ℝ) + (s₁ : ℝ))) :=
          mul_le_mul hτ12 h1 (by positivity) (by positivity)
      _ = _ := by ring
  have hcomb : 4 * (s₁.divisors.card : ℝ) ^ 2 * ((H_G : ℝ) + (s₁ : ℝ)) +
      4 * (H_G : ℝ) * (L_G : ℝ) * (s₁.divisors.card : ℝ) ^ 2 * Real.sqrt (s₁ : ℝ) =
      4 * (s₁.divisors.card : ℝ) ^ 2 * ((H_G : ℝ) * (L_G : ℝ) * Real.sqrt (s₁ : ℝ) + (H_G : ℝ) + (s₁ : ℝ)) := by ring
  linarith only [hk0_bd, hkne_bd, hk0', hcomb]

/-! ### 3. Main `V ≠ 0` Stage-3 bound -/

private lemma sum4_factor_le {α β γ δ : Type*} {s₁ : Finset α} {s₂ : Finset β} {s₃ : Finset γ} {s₄ : Finset δ}
    {C : ℝ} {f₁ : α → ℝ} {f₂ : β → ℝ} {f₃ : γ → ℝ} {f₄ : δ → ℝ} {g : α → β → γ → δ → ℝ}
    (hf₁ : ∀ a ∈ s₁, 0 ≤ f₁ a) (hf₂ : ∀ b ∈ s₂, 0 ≤ f₂ b)
    (hf₃ : ∀ c ∈ s₃, 0 ≤ f₃ c) (hf₄ : ∀ d ∈ s₄, 0 ≤ f₄ d)
    (hg : ∀ a ∈ s₁, ∀ b ∈ s₂, ∀ c ∈ s₃, ∀ d ∈ s₄, g a b c d ≤ C) :
    (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, f₁ a * f₂ b * g a b c d * f₃ c * f₄ d) ≤
      C * (∑ a ∈ s₁, f₁ a) * (∑ b ∈ s₂, f₂ b) * (∑ c ∈ s₃, f₃ c) * (∑ d ∈ s₄, f₄ d) := by
  have h1 : ∀ a ∈ s₁, ∀ b ∈ s₂, ∀ c ∈ s₃, ∀ d ∈ s₄,
      f₁ a * f₂ b * g a b c d * f₃ c * f₄ d ≤ f₁ a * f₂ b * C * f₃ c * f₄ d := fun a ha b hb c hc d hd => by
    have hmul : f₁ a * f₂ b * g a b c d * f₃ c * f₄ d = g a b c d * (f₁ a * f₂ b * f₃ c * f₄ d) := by ring
    have hmul2 : f₁ a * f₂ b * C * f₃ c * f₄ d = C * (f₁ a * f₂ b * f₃ c * f₄ d) := by ring
    rw [hmul, hmul2]
    exact mul_le_mul_of_nonneg_right (hg a ha b hb c hc d hd)
      (mul_nonneg (mul_nonneg (mul_nonneg (hf₁ a ha) (hf₂ b hb)) (hf₃ c hc)) (hf₄ d hd))
  refine (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
    Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun d hd => h1 a ha b hb c hc d hd).trans_eq ?_
  calc ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, f₁ a * f₂ b * C * f₃ c * f₄ d
      = ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, (f₁ a * f₂ b * C * f₃ c) * ∑ d ∈ s₄, f₄ d := by
          simp_rw [← Finset.mul_sum]
    _ = (∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, f₁ a * f₂ b * C * f₃ c) * ∑ d ∈ s₄, f₄ d := by
          simp_rw [← Finset.sum_mul]
    _ = ((∑ a ∈ s₁, ∑ b ∈ s₂, f₁ a * f₂ b * C) * ∑ c ∈ s₃, f₃ c) * ∑ d ∈ s₄, f₄ d := by
          congr 1
          calc ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, f₁ a * f₂ b * C * f₃ c
              = ∑ a ∈ s₁, ∑ b ∈ s₂, (f₁ a * f₂ b * C) * ∑ c ∈ s₃, f₃ c := by simp_rw [← Finset.mul_sum]
            _ = _ := by simp_rw [← Finset.sum_mul]
    _ = (((∑ a ∈ s₁, f₁ a * C) * ∑ b ∈ s₂, f₂ b) * ∑ c ∈ s₃, f₃ c) * ∑ d ∈ s₄, f₄ d := by
          congr 2
          calc ∑ a ∈ s₁, ∑ b ∈ s₂, f₁ a * f₂ b * C
              = ∑ a ∈ s₁, ∑ b ∈ s₂, (f₁ a * C) * f₂ b := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
            _ = ∑ a ∈ s₁, (f₁ a * C) * ∑ b ∈ s₂, f₂ b := by simp_rw [← Finset.mul_sum]
            _ = _ := by simp_rw [← Finset.sum_mul]
    _ = _ := by
          congr 3
          calc ∑ a ∈ s₁, f₁ a * C = ∑ a ∈ s₁, C * f₁ a := Finset.sum_congr rfl fun _ _ => by ring
            _ = C * ∑ a ∈ s₁, f₁ a := (Finset.mul_sum _ _ _).symm

private lemma type2_s3_Vne0_pt_dg {R G L_G : ℕ} {D_q : ℝ}
    {D_set : Finset ℕ} {R_set : ℕ → Finset ℕ} {a : ℕ → ℕ → ℤ} {Hset : Finset ℤ}
    (hR : 1 ≤ R) (hLG : 1 ≤ L_G) (hDq : 1 ≤ D_q)
    (hRsub : ∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r))
    (hτD : ∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ D_q)
    (hτR : ∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ D_q)
    (hac : ∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r)) :
    ∀ d ∈ D_set, ∀ g ∈ Finset.Ico G (2 * G),
      ∀ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
      ∀ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'),
      ∀ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
      ∀ r₂' ∈ (R_set d).filter (fun r₂' : ℕ => Nat.gcd r₁ r₂' = g ∧ Nat.gcd r₁' r₂' = g),
      ∀ h ∈ Hset, ∀ h' ∈ Hset, ∀ h₂ ∈ Hset, ∀ h₂' ∈ Hset,
      let s₁ := r₁ / g; let s₁' := r₁' / g; let s₂ := r₂ / g; let s₂' := r₂' / g
      let V : ℤ := (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ))
      (1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * (s₂ : ℝ) * (s₂' : ℝ))) *
        (if V ≠ 0 then
          if hcop : 1 ≤ d * g ∧ 1 ≤ s₁ ∧ 1 ≤ s₁' ∧ 1 ≤ s₂ ∧ 1 ≤ s₂' ∧
              (d * g).Coprime s₁ ∧ (d * g).Coprime s₁' ∧
              (d * g).Coprime s₂ ∧ (d * g).Coprime s₂' ∧
              s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ s₁.Coprime s₂' ∧ s₁'.Coprime s₂' ∧
              (a d r₁).natAbs.Coprime (d * g) ∧ (a d r₁').natAbs.Coprime (d * g) then
            let : NeZero (d * g) := ⟨by omega⟩
            let : NeZero s₁ := ⟨by omega⟩
            let : NeZero s₁' := ⟨by omega⟩
            let : NeZero s₂ := ⟨by omega⟩
            let : NeZero s₂' := ⟨by omega⟩
            let y_dg : ZMod (d * g) :=
              (a d r₁ : ZMod (d * g)) *
                ((↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
                  ((h : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                   (h' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) -
                 (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
                  ((h₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                   (h₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))))
            let B_s2 : ZMod s₂ :=
              ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂) -
               (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) *
              (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)
            let B_s2' : ZMod s₂' :=
              ((h₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂') -
               (h₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) *
              (a d r₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')
            let B_s1 : ZMod s₁ :=
              (a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
                ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
                 (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))
            let B_s1' : ZMod s₁' :=
              (a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
                ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
                 (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))
            ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
              ∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                  ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                    let x_dg : ZMod (d * g) :=
                      ((ℓ : ZMod (d * g)) * (a d r₂ : ZMod (d * g)) *
                          (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                       (ℓ₂ : ZMod (d * g)) * (a d r₂' : ZMod (d * g)) *
                          (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                      (a d r₁ : ZMod (d * g))⁻¹
                    let U_dg : ZMod (d * g) :=
                      x_dg + (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) +
                        ((a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) * (k₂ : ZMod (d * g)) *
                          (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))
                    ‖kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) B_s2‖ *
                      ‖kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) B_s2'‖ *
                      ‖kloostermanSum (d * g) U_dg y_dg‖ *
                      ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁)) B_s1‖ *
                      ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁')) B_s1'‖
          else 0
        else 0) ≤
      (if V ≠ 0 then
        (4 * (L_G : ℝ) ^ 2 * D_q ^ 6) *
        (Real.sqrt ((Nat.gcd V.natAbs (d * g) : ℕ) : ℝ) / (((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ))) *
        (1 / ((s₁ : ℝ) * (s₁' : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ))) *
        (if h1 : 1 ≤ s₁ ∧ s₁.Coprime s₂ ∧ s₁.Coprime s₂' then
          let : NeZero s₁ := ⟨by omega⟩
          2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁ : ℝ) +
            ‖kloostermanSum s₁ 0 (((h * (s₂' : ℤ) - h₂ * (s₂ : ℤ)) : ℤ) : ZMod s₁)‖
        else 0) *
        (if h2 : 1 ≤ s₁' ∧ s₁'.Coprime s₂ ∧ s₁'.Coprime s₂' then
          let : NeZero s₁' := ⟨by omega⟩
          2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁' : ℝ) +
            ‖kloostermanSum s₁' 0 (((h₂' * (s₂ : ℤ) - h' * (s₂' : ℤ)) : ℤ) : ZMod s₁')‖
        else 0)
      else 0) := by
  intro d hd g hg r₁ hr₁ r₁' hr₁' r₂ hr₂ r₂' hr₂' h _ h' _ h₂ _ h₂' _
  dsimp only
  set s₁ := r₁ / g; set s₁' := r₁' / g; set s₂ := r₂ / g; set s₂' := r₂' / g
  set V : ℤ := (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ))
  by_cases hV : V ≠ 0
  · rw [ite_eq_left hV, ite_eq_left hV]
    by_cases hcop : 1 ≤ d * g ∧ 1 ≤ s₁ ∧ 1 ≤ s₁' ∧ 1 ≤ s₂ ∧ 1 ≤ s₂' ∧
        (d * g).Coprime s₁ ∧ (d * g).Coprime s₁' ∧
        (d * g).Coprime s₂ ∧ (d * g).Coprime s₂' ∧
        s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ s₁.Coprime s₂' ∧ s₁'.Coprime s₂' ∧
        (a d r₁).natAbs.Coprime (d * g) ∧ (a d r₁').natAbs.Coprime (d * g)
    · rw [dite_eq_left hcop]
      have hh1 : 1 ≤ s₁ ∧ s₁.Coprime s₂ ∧ s₁.Coprime s₂' :=
        ⟨hcop.2.1, hcop.2.2.2.2.2.2.2.2.2.1, hcop.2.2.2.2.2.2.2.2.2.2.2.1⟩
      have hh2 : 1 ≤ s₁' ∧ s₁'.Coprime s₂ ∧ s₁'.Coprime s₂' :=
        ⟨hcop.2.2.1, hcop.2.2.2.2.2.2.2.2.2.2.1, hcop.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      rw [dite_eq_left hh1, dite_eq_left hh2]
      let : NeZero (d * g) := ⟨by omega⟩
      let : NeZero s₁ := ⟨by omega⟩
      let : NeZero s₁' := ⟨by omega⟩
      let : NeZero s₂ := ⟨by omega⟩
      let : NeZero s₂' := ⟨by omega⟩
      obtain ⟨hr1m, hgr1⟩ := Finset.mem_filter.mp hr₁
      obtain ⟨hr1'm, hgr1'⟩ := Finset.mem_filter.mp hr₁'
      obtain ⟨hr2m, hgcd12, _⟩ := Finset.mem_filter.mp hr₂
      obtain ⟨hr2'm, hgcd12', _⟩ := Finset.mem_filter.mp hr₂'
      have hgr2 : g ∣ r₂ := hgcd12 ▸ Nat.gcd_dvd_right r₁ r₂
      have hgr2' : g ∣ r₂' := hgcd12' ▸ Nat.gcd_dvd_right r₁ r₂'
      have hr1_pos : 1 ≤ r₁ := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr1m)).1).1; omega
      have hr1'_pos : 1 ≤ r₁' := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr1'm)).1).1; omega
      have hr2_pos : 1 ≤ r₂ := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr2m)).1).1; omega
      have hr2'_pos : 1 ≤ r₂' := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr2'm)).1).1; omega
      have hτdg : ((d * g).divisors.card : ℝ) ≤ D_q ^ 2 := by
        have h1 : (d * g).divisors.card ≤ d.divisors.card * r₁.divisors.card :=
          (card_divisors_mul_le d g).trans (Nat.mul_le_mul_left _
            (Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr1_pos) hgr1)))
        calc ((d * g).divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * (r₁.divisors.card : ℝ) := by exact_mod_cast h1
          _ ≤ D_q * D_q := mul_le_mul (hτD d hd) (hτR d hd r₁ hr1m) (Nat.cast_nonneg _) (by positivity)
          _ = D_q ^ 2 := by ring
      have hτs1 : (s₁.divisors.card : ℝ) ≤ D_q :=
        (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr1_pos) (Nat.div_dvd_of_dvd hgr1)) :
          _ ≤ (r₁.divisors.card : ℝ)).trans (hτR d hd r₁ hr1m)
      have hτs1' : (s₁'.divisors.card : ℝ) ≤ D_q :=
        (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr1'_pos) (Nat.div_dvd_of_dvd hgr1')) :
          _ ≤ (r₁'.divisors.card : ℝ)).trans (hτR d hd r₁' hr1'm)
      have hτs2 : (s₂.divisors.card : ℝ) ≤ D_q :=
        (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr2_pos) (Nat.div_dvd_of_dvd hgr2)) :
          _ ≤ (r₂.divisors.card : ℝ)).trans (hτR d hd r₂ hr2m)
      have hτs2' : (s₂'.divisors.card : ℝ) ≤ D_q :=
        (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr2'_pos) (Nat.div_dvd_of_dvd hgr2')) :
          _ ≤ (r₂'.divisors.card : ℝ)).trans (hτR d hd r₂' hr2'm)
      -- Bound `‖K(d * g; U_dg, y_dg)‖ ≤ D_q ^ 2 * √(gcd(|V|, d * g)) * √(d * g)`!
      set y_dg : ZMod (d * g) :=
        (a d r₁ : ZMod (d * g)) *
          ((↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            ((h : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
             (h' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) -
           (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            ((h₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
             (h₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))))
      have hy_dg_eq : ∃ u_V : (ZMod (d * g))ˣ, y_dg = (u_V : ZMod (d * g)) * (V : ZMod (d * g)) := by
        have ha1U : IsUnit (a d r₁ : ZMod (d * g)) := isUnit_intCast_zmod_of_coprime hcop.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
        set u_V : (ZMod (d * g))ˣ := ha1U.unit *
          (ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ *
          (ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ *
          (ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ *
          (ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹
        refine ⟨u_V, ?_⟩
        have hu1 : (s₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) = 1 := by
          simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm))
        have hu1' : (s₁' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) = 1 := by
          simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm))
        have hu2 : (s₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) = 1 := by
          simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm))
        have hu2' : (s₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) = 1 := by
          simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm))
        dsimp only [y_dg, u_V, V]
        simp only [Units.val_mul, IsUnit.unit_spec]
        push_cast
        linear_combination
          -(a d r₁ : ZMod (d * g)) * (h : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            (hu1' * (s₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) + hu2') +
          (a d r₁ : ZMod (d * g)) * (h' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            (hu1 * (s₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) + hu2') +
          (a d r₁ : ZMod (d * g)) * (h₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            (hu1' * (s₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) + hu2) -
          (a d r₁ : ZMod (d * g)) * (h₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
            (hu1 * (s₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) + hu2)
      have hK_dg : ∀ U_dg : ZMod (d * g),
          ‖kloostermanSum (d * g) U_dg y_dg‖ ≤
            D_q ^ 2 * Real.sqrt ((Nat.gcd V.natAbs (d * g) : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ) := fun U_dg => by
        refine (Smooth.norm_kloostermanSum_le_weil U_dg y_dg).trans ?_
        obtain ⟨u_V, huV⟩ := hy_dg_eq
        have hgcd_le : (U_dg.val.gcd y_dg.val).gcd (d * g) ≤ V.natAbs.gcd (d * g) := by
          have hdvd : (U_dg.val.gcd y_dg.val).gcd (d * g) ∣ y_dg.val.gcd (d * g) :=
            Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _)
          have heq_y : y_dg.val.gcd (d * g) = V.natAbs.gcd (d * g) := by
            rw [huV]; exact gcd_unit_mul_intCast_zmod hcop.1 u_V V
          rw [heq_y] at hdvd
          exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hcop.1) hdvd
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hτdg (Real.sqrt_le_sqrt (by exact_mod_cast hgcd_le)) (Real.sqrt_nonneg _) (by positivity))
          (Real.sqrt_nonneg _)
      -- Bound `∑_{k₁} ‖K(s₁; k₁ * dg⁻¹, B_s1)‖` and `∑_{k₂} ‖K(s₁'; k₂ * dg⁻¹, B_s1')‖`!
      have hBs1_unit : ∃ v₁ : (ZMod s₁)ˣ,
          ((a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
            ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
             (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))) =
          (v₁ : ZMod s₁) * (((h * (s₂' : ℤ) - h₂ * (s₂ : ℤ)) : ℤ) : ZMod s₁) := by
        have ha1s1 : (a d r₁).natAbs.Coprime s₁ :=
          (hac d hd r₁ hr1m).coprime_dvd_right ⟨d * g, by
            dsimp only [s₁]
            calc d * r₁ = d * (g * (r₁ / g)) := by rw [Nat.mul_div_cancel' hgr1]
              _ = (r₁ / g) * (d * g) := by ring⟩
        set v₁ : (ZMod s₁)ˣ := (isUnit_intCast_zmod_of_coprime ha1s1.symm).unit *
          (ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ *
          (ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ *
          (ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹
        refine ⟨v₁, ?_⟩
        have hu2 : (s₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) = 1 := by
          simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm))
        have hu2' : (s₂' : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) = 1 := by
          simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm))
        dsimp only [v₁]; simp only [Units.val_mul, IsUnit.unit_spec]; push_cast
        linear_combination
          -(a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
            (h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) * hu2' +
          (a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
            (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) * hu2
      have hBs1'_unit : ∃ v₁' : (ZMod s₁')ˣ,
          ((a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
            ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
             (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))) =
          (v₁' : ZMod s₁') * (((h₂' * (s₂ : ℤ) - h' * (s₂' : ℤ)) : ℤ) : ZMod s₁') := by
        have ha1's1' : (a d r₁').natAbs.Coprime s₁' :=
          (hac d hd r₁' hr1'm).coprime_dvd_right ⟨d * g, by
            dsimp only [s₁']
            calc d * r₁' = d * (g * (r₁' / g)) := by rw [Nat.mul_div_cancel' hgr1']
              _ = (r₁' / g) * (d * g) := by ring⟩
        set v₁' : (ZMod s₁')ˣ := (isUnit_intCast_zmod_of_coprime ha1's1'.symm).unit *
          (ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ *
          (ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ *
          (ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹
        refine ⟨v₁', ?_⟩
        have hu2 : (s₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') = 1 := by
          simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm))
        have hu2' : (s₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') = 1 := by
          simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm))
        dsimp only [v₁']; simp only [Units.val_mul, IsUnit.unit_spec]; push_cast
        linear_combination
          -(a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
            (h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') * hu2 +
          (a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
            (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') * hu2'
      have hk1_sum : (∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
            ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁))
              ((a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
                ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
                 (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁)))‖) ≤
          2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁ : ℝ) +
            ‖kloostermanSum s₁ 0 (((h * (s₂' : ℤ) - h₂ * (s₂ : ℤ)) : ℤ) : ZMod s₁)‖ := by
        obtain ⟨v₁, hv₁⟩ := hBs1_unit
        have herase : (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0) =
            (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).erase 0 := by ext k; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
        rw [← Finset.add_sum_erase (a := (0 : ℤ)) _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ← herase, add_comm]
        refine add_le_add ?_ (le_of_eq ?_)
        · refine (sum_weil_nonzero_Icc_le hcop.2.1 hLG (ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ _).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hτs1 2) (by positivity)) (Real.sqrt_nonneg _)
        · rw [Int.cast_zero, zero_mul, hv₁, kloostermanSum_zero_mul_unit]
      have hk2_sum : (∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
            ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁'))
              ((a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
                ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
                 (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁')))‖) ≤
          2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁' : ℝ) +
            ‖kloostermanSum s₁' 0 (((h₂' * (s₂ : ℤ) - h' * (s₂' : ℤ)) : ℤ) : ZMod s₁')‖ := by
        obtain ⟨v₁', hv₁'⟩ := hBs1'_unit
        have herase : (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0) =
            (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).erase 0 := by ext k; simp [Finset.mem_filter, Finset.mem_erase, and_comm]
        rw [← Finset.add_sum_erase (a := (0 : ℤ)) _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ← herase, add_comm]
        refine add_le_add ?_ (le_of_eq ?_)
        · refine (sum_weil_nonzero_Icc_le hcop.2.2.1 hLG (ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ _).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hτs1' 2) (by positivity)) (Real.sqrt_nonneg _)
        · rw [Int.cast_zero, zero_mul, hv₁', kloostermanSum_zero_mul_unit]
      set B_s2 : ZMod s₂ :=
        ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂) -
         (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) *
        (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)
      set B_s2' : ZMod s₂' :=
        ((h₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂') -
         (h₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) *
        (a d r₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')
      set B_s1 : ZMod s₁ :=
        (a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
          ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
           (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))
      set B_s1' : ZMod s₁' :=
        (a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
          ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
           (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))
      have hℓ_sum : (∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
            ‖kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) B_s2‖) ≤
          2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₂ : ℝ) :=
        (sum_weil_nonzero_Icc_le hcop.2.2.2.1 hLG (ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ B_s2).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hτs2 2) (by positivity)) (Real.sqrt_nonneg _))
      have hℓ2_sum : (∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
            ‖kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) B_s2'‖) ≤
          2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₂' : ℝ) :=
        (sum_weil_nonzero_Icc_le hcop.2.2.2.2.1 hLG (ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ B_s2').trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hτs2' 2) (by positivity)) (Real.sqrt_nonneg _))
      -- Factor the 4-fold sum `(ℓ, ℓ₂, k₁, k₂)` after replacing `‖K(d * g; U_dg, y_dg)‖` by its `U_dg`-independent bound!
      have hsum4 : (∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
            ∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
              ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                  let x_dg : ZMod (d * g) :=
                    ((ℓ : ZMod (d * g)) * (a d r₂ : ZMod (d * g)) *
                        (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                     (ℓ₂ : ZMod (d * g)) * (a d r₂' : ZMod (d * g)) *
                        (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                    (a d r₁ : ZMod (d * g))⁻¹
                  let U_dg : ZMod (d * g) :=
                    x_dg + (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) +
                      ((a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) * (k₂ : ZMod (d * g)) *
                        (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))
                  ‖kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) B_s2‖ *
                    ‖kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) B_s2'‖ *
                    ‖kloostermanSum (d * g) U_dg y_dg‖ *
                    ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁)) B_s1‖ *
                    ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁')) B_s1'‖) ≤
          (D_q ^ 2 * Real.sqrt ((Nat.gcd V.natAbs (d * g) : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ)) *
            (2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₂ : ℝ)) *
            (2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₂' : ℝ)) *
            (2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁ : ℝ) +
              ‖kloostermanSum s₁ 0 (((h * (s₂' : ℤ) - h₂ * (s₂ : ℤ)) : ℤ) : ZMod s₁)‖) *
            (2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁' : ℝ) +
              ‖kloostermanSum s₁' 0 (((h₂' * (s₂ : ℤ) - h' * (s₂' : ℤ)) : ℤ) : ZMod s₁')‖) := by
        calc _ ≤ (D_q ^ 2 * Real.sqrt ((Nat.gcd V.natAbs (d * g) : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ)) *
              (∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                ‖kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) B_s2‖) *
              (∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                ‖kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) B_s2'‖) *
              (∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁)) B_s1‖) *
              (∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁')) B_s1'‖) :=
              sum4_factor_le (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
                (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (fun _ _ _ _ _ _ _ _ => hK_dg _)
          _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hℓ_sum (by positivity))
              hℓ2_sum (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
              hk1_sum (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
              hk2_sum (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      have hdg_pos : (0 : ℝ) < ((d * g : ℕ) : ℝ) := Nat.cast_pos.mpr hcop.1
      have hs2_pos : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hcop.2.2.2.1
      have hs2'_pos : (0 : ℝ) < (s₂' : ℝ) := Nat.cast_pos.mpr hcop.2.2.2.2.1
      refine (mul_le_mul_of_nonneg_left hsum4 (by positivity)).trans_eq ?_
      rw [← mul_assoc, ← mul_assoc]
      congr 1; congr 1
      have hsq_dg : Real.sqrt ((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ) = ((d * g : ℕ) : ℝ) :=
        Real.mul_self_sqrt hdg_pos.le
      have hsq_s2 : Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂ : ℝ) = (s₂ : ℝ) := Real.mul_self_sqrt hs2_pos.le
      have hsq_s2' : Real.sqrt (s₂' : ℝ) * Real.sqrt (s₂' : ℝ) = (s₂' : ℝ) := Real.mul_self_sqrt hs2'_pos.le
      have hdg_sq_ne : Real.sqrt ((d * g : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdg_pos).ne'
      have hs2_sq_ne : Real.sqrt (s₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs2_pos).ne'
      have hs2'_sq_ne : Real.sqrt (s₂' : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs2'_pos).ne'
      have hs1_pos : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr hcop.2.1
      have hs1'_pos : (0 : ℝ) < (s₁' : ℝ) := Nat.cast_pos.mpr hcop.2.2.1
      rw [← hsq_dg, ← hsq_s2, ← hsq_s2']
      simp only [Real.sqrt_mul_self (Real.sqrt_nonneg _)]
      field_simp [hdg_sq_ne, hs1_pos.ne', hs1'_pos.ne', hs2_sq_ne, hs2'_sq_ne]
      ring
    · rw [dite_eq_right hcop, mul_zero]
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)) ?_) ?_ <;>
        (split_ifs; positivity; exact le_rfl)
  · rw [ite_eq_right hV, ite_eq_right hV, mul_zero]

private def K_sVne0 (L_G : ℕ) (D_q : ℝ) (s₁ s₁' s₂ s₂' : ℕ) (h h' h₂ h₂' : ℤ) : ℝ :=
  (1 / ((s₁ : ℝ) * (s₁' : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ))) *
  (if h1 : 1 ≤ s₁ ∧ s₁.Coprime s₂ ∧ s₁.Coprime s₂' then
    let : NeZero s₁ := ⟨by omega⟩
    2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁ : ℝ) +
      ‖kloostermanSum s₁ 0 (((h * (s₂' : ℤ) - h₂ * (s₂ : ℤ)) : ℤ) : ZMod s₁)‖
  else 0) *
  (if h2 : 1 ≤ s₁' ∧ s₁'.Coprime s₂ ∧ s₁'.Coprime s₂' then
    let : NeZero s₁' := ⟨by omega⟩
    2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁' : ℝ) +
      ‖kloostermanSum s₁' 0 (((h₂' * (s₂ : ℤ) - h' * (s₂' : ℤ)) : ℤ) : ZMod s₁')‖
  else 0)

private lemma K_sVne0_nonneg (L_G : ℕ) (D_q : ℝ) (s₁ s₁' s₂ s₂' : ℕ) (h h' h₂ h₂' : ℤ) :
    0 ≤ K_sVne0 L_G D_q s₁ s₁' s₂ s₂' h h' h₂ h₂' := by
  unfold K_sVne0
  refine mul_nonneg (mul_nonneg (by positivity) ?_) ?_ <;> (split_ifs; positivity; exact le_rfl)

private lemma type2_s3_Vne0_reindex {D R G H_G L_G : ℕ} {D_q : ℝ}
    {D_set : Finset ℕ} {R_set : ℕ → Finset ℕ} {a : ℕ → ℕ → ℤ}
    (hR : 1 ≤ R) (hG : 1 ≤ G) (hLG : 1 ≤ L_G) (hDq : 1 ≤ D_q)
    (hDsub : D_set ⊆ Finset.Icc D (2 * D))
    (hRsub : ∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r))
    (hτD : ∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ D_q)
    (hτR : ∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ D_q)
    (hac : ∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r)) :
    let Sset : Finset ℕ := (Finset.Icc (R / (2 * G)) (2 * R / G)).filter (fun s : ℕ => (s.divisors.card : ℝ) ≤ D_q)
    let Hset : Finset ℤ := (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)
    type2S3AbsSum D_set R_set a G H_G L_G (· ≠ 0) ≤
      (4 * (L_G : ℝ) ^ 2 * D_q ^ 6) *
      ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset,
        ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
          let V : ℤ := (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ))
          if V ≠ 0 then
            (∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G),
              Real.sqrt ((Nat.gcd V.natAbs (d * g) : ℕ) : ℝ) / (((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ))) *
              K_sVne0 L_G D_q s₁ s₁' s₂ s₂' h h' h₂ h₂'
          else 0 := by
  intro Sset Hset
  set S_min : ℕ := R / (2 * G)
  set S_max : ℕ := 2 * R / G
  have hpt_dg := type2_s3_Vne0_pt_dg (G := G) (Hset := Hset) hR hLG hDq hRsub hτD hτR hac
  have hK_nn := K_sVne0_nonneg L_G D_q
  have hstep1 : type2S3AbsSum D_set R_set a G H_G L_G (· ≠ 0) ≤
      ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G),
        ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset,
          ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
            let V : ℤ := (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ))
            if V ≠ 0 then
              (4 * (L_G : ℝ) ^ 2 * D_q ^ 6) *
                (Real.sqrt ((Nat.gcd V.natAbs (d * g) : ℕ) : ℝ) / (((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ))) *
                K_sVne0 L_G D_q s₁ s₁' s₂ s₂' h h' h₂ h₂'
            else 0 := by
    unfold type2S3AbsSum
    refine (Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun g hg => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hDsub fun _ _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
              dsimp only; split_ifs; exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hK_nn _ _ _ _ _ _ _ _); exact le_rfl)
    have hgI := Finset.mem_Ico.mp hg
    have hg1 : 1 ≤ g := by omega
    have hdiv_mem : ∀ r ∈ (R_set d).filter (fun r => g ∣ r), r / g ∈ Sset := fun r hr => by
      obtain ⟨hrm, hgr⟩ := Finset.mem_filter.mp hr
      have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hrm)).1
      have hgs : g * (r / g) = r := Nat.mul_div_cancel' hgr
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.div_le_of_le_mul (by nlinarith [hgI.2, hrI.1])
      · exact (Nat.le_div_iff_mul_le hG).mpr (by nlinarith [hgI.1, hrI.2])
      · have h1 : (r / g).divisors.card ≤ r.divisors.card :=
          Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (Nat.div_dvd_of_dvd hgr))
        exact (by exact_mod_cast h1 : _ ≤ (r.divisors.card : ℝ)).trans (hτR d hd r hrm)
    have hdiv_inj : Set.InjOn (fun r => r / g) ((R_set d).filter (fun r => g ∣ r)) := by
      intro x hx y hy hxy
      dsimp only at hxy
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2, hxy]
    have hlift : ∀ (sub : Finset ℕ), sub ⊆ (R_set d).filter (fun r => g ∣ r) →
        ∀ (F : ℕ → ℝ), (∀ s ∈ Sset, 0 ≤ F s) → (∑ r ∈ sub, F (r / g)) ≤ ∑ s ∈ Sset, F s := fun sub hsub F hFnn => by
      have hinj : Set.InjOn (fun r => r / g) sub := hdiv_inj.mono hsub
      have himg : sub.image (fun r => r / g) ⊆ Sset := fun s hs => by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs; exact hdiv_mem r (hsub hr)
      rw [← Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg fun s hs _ => hFnn s hs
    have hF4_nn : ∀ s₁ s₁' s₂ s₂' : ℕ, 0 ≤ ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
        let V : ℤ := (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ))
        if V ≠ 0 then
          (4 * (L_G : ℝ) ^ 2 * D_q ^ 6) *
            (Real.sqrt ((Nat.gcd V.natAbs (d * g) : ℕ) : ℝ) / (((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ))) *
            K_sVne0 L_G D_q s₁ s₁' s₂ s₂' h h' h₂ h₂'
        else 0 := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        dsimp only; split_ifs; exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hK_nn _ _ _ _ _ _ _ _); exact le_rfl
    have hpt_r : (∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
        ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'),
          ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
            ∑ r₂' ∈ (R_set d).filter (fun r₂' : ℕ => Nat.gcd r₁ r₂' = g ∧ Nat.gcd r₁' r₂' = g),
              let s₁ := r₁ / g; let s₁' := r₁' / g; let s₂ := r₂ / g; let s₂' := r₂' / g
              1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * (s₂ : ℝ) * (s₂' : ℝ)) *
                ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
                  if (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ)) ≠ 0 then
                    if hcop : 1 ≤ d * g ∧ 1 ≤ s₁ ∧ 1 ≤ s₁' ∧ 1 ≤ s₂ ∧ 1 ≤ s₂' ∧
                        (d * g).Coprime s₁ ∧ (d * g).Coprime s₁' ∧
                        (d * g).Coprime s₂ ∧ (d * g).Coprime s₂' ∧
                        s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ s₁.Coprime s₂' ∧ s₁'.Coprime s₂' ∧
                        (a d r₁).natAbs.Coprime (d * g) ∧ (a d r₁').natAbs.Coprime (d * g) then
                      let : NeZero (d * g) := ⟨by omega⟩
                      let : NeZero s₁ := ⟨by omega⟩
                      let : NeZero s₁' := ⟨by omega⟩
                      let : NeZero s₂ := ⟨by omega⟩
                      let : NeZero s₂' := ⟨by omega⟩
                      let y_dg : ZMod (d * g) :=
                        (a d r₁ : ZMod (d * g)) *
                          ((↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
                            ((h : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                             (h' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) -
                           (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
                            ((h₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                             (h₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))))
                      let B_s2 : ZMod s₂ :=
                        ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂) -
                         (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) *
                        (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)
                      let B_s2' : ZMod s₂' :=
                        ((h₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂') -
                         (h₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) *
                        (a d r₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')
                      let B_s1 : ZMod s₁ :=
                        (a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
                          ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
                           (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))
                      let B_s1' : ZMod s₁' :=
                        (a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
                          ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
                           (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))
                      ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                        ∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                          ∑ k₁ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                            ∑ k₂ ∈ Finset.Icc (-(L_G : ℤ)) (L_G : ℤ),
                              let x_dg : ZMod (d * g) :=
                                ((ℓ : ZMod (d * g)) * (a d r₂ : ZMod (d * g)) *
                                    (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                                 (ℓ₂ : ZMod (d * g)) * (a d r₂' : ZMod (d * g)) *
                                    (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                (a d r₁ : ZMod (d * g))⁻¹
                              let U_dg : ZMod (d * g) :=
                                x_dg + (k₁ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) +
                                  ((a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) * (k₂ : ZMod (d * g)) *
                                    (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))
                              ‖kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) B_s2‖ *
                                ‖kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) B_s2'‖ *
                                ‖kloostermanSum (d * g) U_dg y_dg‖ *
                                ‖kloostermanSum s₁ ((k₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁)) B_s1‖ *
                                ‖kloostermanSum s₁' ((k₂ : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁')) B_s1'‖
                    else 0
                  else 0) ≤
        ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
          ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'),
            ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
              ∑ r₂' ∈ (R_set d).filter (fun r₂' : ℕ => Nat.gcd r₁ r₂' = g ∧ Nat.gcd r₁' r₂' = g),
                ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
                  let s₁ := r₁ / g; let s₁' := r₁' / g; let s₂ := r₂ / g; let s₂' := r₂' / g
                  let V : ℤ := (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ))
                  if V ≠ 0 then
                    (4 * (L_G : ℝ) ^ 2 * D_q ^ 6) *
                      (Real.sqrt ((Nat.gcd V.natAbs (d * g) : ℕ) : ℝ) / (((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ))) *
                      K_sVne0 L_G D_q s₁ s₁' s₂ s₂' h h' h₂ h₂'
                  else 0 := by
      refine Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₁' hr₁' =>
        Finset.sum_le_sum fun r₂ hr₂ => Finset.sum_le_sum fun r₂' hr₂' => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun h' hh' =>
        Finset.sum_le_sum fun h₂ hh₂ => Finset.sum_le_sum fun h₂' hh₂' => ?_
      have h1 := hpt_dg d hd g hg r₁ hr₁ r₁' hr₁' r₂ hr₂ r₂' hr₂' h hh h' hh' h₂ hh₂ h₂' hh₂'
      simpa only [K_sVne0, mul_assoc] using h1
    have hsub2 : ∀ r₁ r₁' : ℕ,
        (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g) ⊆
          (R_set d).filter (fun r => g ∣ r) := fun r₁ r₁' r₂ hr₂ =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr₂).1,
        (Finset.mem_filter.mp hr₂).2.1 ▸ Nat.gcd_dvd_right r₁ r₂⟩
    refine hpt_r.trans ?_
    refine (Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₁' _ => Finset.sum_le_sum fun r₂ _ =>
      hlift _ (hsub2 r₁ r₁') _ (fun s₂' _ => hF4_nn _ _ _ s₂')).trans ?_
    refine (Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₁' _ =>
      hlift _ (hsub2 r₁ r₁') _ (fun s₂ _ =>
        Finset.sum_nonneg fun s₂' _ => hF4_nn _ _ s₂ s₂')).trans ?_
    refine (Finset.sum_le_sum fun r₁ _ =>
      hlift _ (Finset.Subset.refl _) _ (fun s₁' _ => Finset.sum_nonneg fun s₂ _ =>
        Finset.sum_nonneg fun s₂' _ => hF4_nn _ s₁' s₂ s₂')).trans ?_
    exact hlift _ (Finset.Subset.refl _) _ (fun s₁ _ => Finset.sum_nonneg fun s₁' _ =>
      Finset.sum_nonneg fun s₂ _ => Finset.sum_nonneg fun s₂' _ => hF4_nn s₁ s₁' s₂ s₂')
  refine hstep1.trans_eq ?_
  rw [Finset.mul_sum]
  calc ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset,
          ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset, ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset, _
      = ∑ d ∈ Finset.Icc D (2 * D), ∑ s₁ ∈ Sset, ∑ g ∈ Finset.Ico G (2 * G), ∑ s₁' ∈ Sset,
          ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset, ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s₁ ∈ Sset, ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), ∑ s₁' ∈ Sset,
          ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset, ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset, _ := Finset.sum_comm
    _ = ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset, ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
          ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), _ := by
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        calc _ = ∑ d ∈ Finset.Icc D (2 * D), ∑ s₁' ∈ Sset, ∑ g ∈ Finset.Ico G (2 * G), _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ s₁' ∈ Sset, ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), _ := Finset.sum_comm
          _ = ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset, ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
                ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), _ := by
              refine Finset.sum_congr rfl fun s₁' _ => ?_
              calc _ = ∑ d ∈ Finset.Icc D (2 * D), ∑ s₂ ∈ Sset, ∑ g ∈ Finset.Ico G (2 * G), _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ s₂ ∈ Sset, ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), _ := Finset.sum_comm
                _ = ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset, ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
                      ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), _ := by
                    refine Finset.sum_congr rfl fun s₂ _ => ?_
                    calc _ = ∑ d ∈ Finset.Icc D (2 * D), ∑ s₂' ∈ Sset, ∑ g ∈ Finset.Ico G (2 * G), _ :=
                          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                      _ = ∑ s₂' ∈ Sset, ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), _ := Finset.sum_comm
                      _ = ∑ s₂' ∈ Sset, ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
                            ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), _ := by
                          refine Finset.sum_congr rfl fun s₂' _ => ?_
                          calc _ = ∑ d ∈ Finset.Icc D (2 * D), ∑ h ∈ Hset, ∑ g ∈ Finset.Ico G (2 * G), _ :=
                                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                            _ = ∑ h ∈ Hset, ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), _ := Finset.sum_comm
                            _ = ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
                                  ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), _ := by
                                refine Finset.sum_congr rfl fun h _ => ?_
                                calc _ = ∑ d ∈ Finset.Icc D (2 * D), ∑ h' ∈ Hset, ∑ g ∈ Finset.Ico G (2 * G), _ :=
                                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                                  _ = ∑ h' ∈ Hset, ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), _ := Finset.sum_comm
                                  _ = ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
                                        ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), _ := by
                                      refine Finset.sum_congr rfl fun h' _ => ?_
                                      calc _ = ∑ d ∈ Finset.Icc D (2 * D), ∑ h₂ ∈ Hset, ∑ g ∈ Finset.Ico G (2 * G), _ :=
                                            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                                        _ = ∑ h₂ ∈ Hset, ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), _ := Finset.sum_comm
                                        _ = ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset, ∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G), _ := by
                                            refine Finset.sum_congr rfl fun h₂ _ => ?_
                                            calc _ = ∑ d ∈ Finset.Icc D (2 * D), ∑ h₂' ∈ Hset, ∑ g ∈ Finset.Ico G (2 * G), _ :=
                                                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                                              _ = _ := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun s₁ _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₁' _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₂ _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₂' _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h' _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₂ _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₂' _ => ?_
        dsimp only
        set V : ℤ := (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ))
        by_cases hV : V ≠ 0
        · simp only [ite_eq_left hV]
          have hrew : ∀ d g : ℕ,
              (4 * (L_G : ℝ) ^ 2 * D_q ^ 6) *
                (Real.sqrt ((Nat.gcd V.natAbs (d * g) : ℕ) : ℝ) / (((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ))) *
                K_sVne0 L_G D_q s₁ s₁' s₂ s₂' h h' h₂ h₂' =
              (4 * (L_G : ℝ) ^ 2 * D_q ^ 6) *
                ((Real.sqrt ((Nat.gcd V.natAbs (d * g) : ℕ) : ℝ) / (((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ))) *
                  K_sVne0 L_G D_q s₁ s₁' s₂ s₂' h h' h₂ h₂') := fun _ _ => by ring
          simp_rw [hrew, ← Finset.mul_sum]
          simp_rw [← Finset.sum_mul]
        · simp only [ite_eq_right hV]; simp

private lemma type2_s3_Vne0_bound_inner {D R G H_G L_G : ℕ} {D_q D_V : ℝ}
    (hD : 1 ≤ D) (hG : 1 ≤ G) (hDq : 1 ≤ D_q) (hDV : 1 ≤ D_V)
    (hτ_V : ∀ m : ℕ, 1 ≤ m → m ≤ 16 * (2 * R / G) ^ 2 * H_G → (m.divisors.card : ℝ) ≤ D_V) :
    let Sset : Finset ℕ := (Finset.Icc (R / (2 * G)) (2 * R / G)).filter (fun s : ℕ => (s.divisors.card : ℝ) ≤ D_q)
    let Hset : Finset ℤ := (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)
    (∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset,
      ∑ h ∈ Hset, ∑ h' ∈ Hset, ∑ h₂ ∈ Hset, ∑ h₂' ∈ Hset,
        let V : ℤ := (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ))
        if V ≠ 0 then
          (∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G),
            Real.sqrt ((Nat.gcd V.natAbs (d * g) : ℕ) : ℝ) / (((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ))) *
            K_sVne0 L_G D_q s₁ s₁' s₂ s₂' h h' h₂ h₂'
        else 0) ≤
    (4 * D_V ^ 2 / Real.sqrt ((D : ℝ) * (G : ℝ))) *
      ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset,
        (1 / ((s₁ : ℝ) * (s₁' : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ))) *
          ∑ h ∈ Hset, ∑ h' ∈ Hset,
            (∑ h₂ ∈ Hset, if h1 : 1 ≤ s₁ ∧ s₁.Coprime s₂ ∧ s₁.Coprime s₂' then
              let : NeZero s₁ := ⟨by omega⟩
              2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁ : ℝ) +
                ‖kloostermanSum s₁ 0 (((h * (s₂' : ℤ) - h₂ * (s₂ : ℤ)) : ℤ) : ZMod s₁)‖
            else 0) *
            (∑ h₂' ∈ Hset, if h2 : 1 ≤ s₁' ∧ s₁'.Coprime s₂ ∧ s₁'.Coprime s₂' then
              let : NeZero s₁' := ⟨by omega⟩
              2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁' : ℝ) +
                ‖kloostermanSum s₁' 0 (((h₂' * (s₂ : ℤ) - h' * (s₂' : ℤ)) : ℤ) : ZMod s₁')‖
            else 0) := by
  intro Sset Hset
  set S_max : ℕ := 2 * R / G
  let K_s := K_sVne0 L_G D_q
  have hK_nn := K_sVne0_nonneg L_G D_q
  have hstep : ∀ s₁ ∈ Sset, ∀ s₁' ∈ Sset, ∀ s₂ ∈ Sset, ∀ s₂' ∈ Sset,
      ∀ h ∈ Hset, ∀ h' ∈ Hset, ∀ h₂ ∈ Hset, ∀ h₂' ∈ Hset,
      let V : ℤ := (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ))
      (if V ≠ 0 then
        (∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G),
          Real.sqrt ((Nat.gcd V.natAbs (d * g) : ℕ) : ℝ) / (((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ))) *
          K_s s₁ s₁' s₂ s₂' h h' h₂ h₂'
      else 0) ≤
      (4 * D_V ^ 2 / Real.sqrt ((D : ℝ) * (G : ℝ))) * K_s s₁ s₁' s₂ s₂' h h' h₂ h₂' := by
    intro s₁ hs₁ s₁' hs₁' s₂ hs₂ s₂' hs₂' h hh h' hh' h₂ hh₂ h₂' hh₂'
    dsimp only
    set V : ℤ := (s₂' : ℤ) * (h * (s₁' : ℤ) - h' * (s₁ : ℤ)) - (s₂ : ℤ) * (h₂ * (s₁' : ℤ) - h₂' * (s₁ : ℤ))
    by_cases hV : V ≠ 0
    · rw [ite_eq_left hV]
      have hVpos : 1 ≤ V.natAbs := Int.natAbs_pos.mpr hV
      have hVle : V.natAbs ≤ 16 * S_max ^ 2 * H_G := by
        have hs1I := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs₁).1).2
        have hs1'I := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs₁').1).2
        have hs2I := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs₂).1).2
        have hs2'I := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs₂').1).2
        have hhI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
        have hh'I := Finset.mem_Icc.mp (Finset.mem_filter.mp hh').1
        have hh2I := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₂).1
        have hh2'I := Finset.mem_Icc.mp (Finset.mem_filter.mp hh₂').1
        have hb : ∀ (a b : ℕ) (k : ℤ), a ≤ S_max → b ≤ S_max → -(H_G : ℤ) ≤ k → k ≤ (H_G : ℤ) →
            ((a : ℤ) * (k * (b : ℤ))).natAbs ≤ S_max ^ 2 * H_G := fun a b k ha hb' hk1 hk2 => by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
          have hkn : k.natAbs ≤ H_G := by omega
          calc a * (k.natAbs * b) = a * b * k.natAbs := by ring
            _ ≤ (S_max * S_max) * H_G := Nat.mul_le_mul (Nat.mul_le_mul ha hb') hkn
            _ = S_max ^ 2 * H_G := by ring
        have h1 := hb s₂' s₁' h hs2'I hs1'I hhI.1 hhI.2
        have h2 := hb s₂' s₁ h' hs2'I hs1I hh'I.1 hh'I.2
        have h3 := hb s₂ s₁' h₂ hs2I hs1'I hh2I.1 hh2I.2
        have h4 := hb s₂ s₁ h₂' hs2I hs1I hh2'I.1 hh2'I.2
        have hV_exp : V = ((s₂' : ℤ) * (h * (s₁' : ℤ)) - (s₂' : ℤ) * (h' * (s₁ : ℤ))) -
            ((s₂ : ℤ) * (h₂ * (s₁' : ℤ)) - (s₂ : ℤ) * (h₂' * (s₁ : ℤ))) := by dsimp only [V]; ring
        have hna : V.natAbs ≤ 4 * (S_max ^ 2 * H_G) := by
          rw [hV_exp]
          calc (((s₂' : ℤ) * (h * (s₁' : ℤ)) - (s₂' : ℤ) * (h' * (s₁ : ℤ))) -
                ((s₂ : ℤ) * (h₂ * (s₁' : ℤ)) - (s₂ : ℤ) * (h₂' * (s₁ : ℤ)))).natAbs
              ≤ ((s₂' : ℤ) * (h * (s₁' : ℤ)) - (s₂' : ℤ) * (h' * (s₁ : ℤ))).natAbs +
                ((s₂ : ℤ) * (h₂ * (s₁' : ℤ)) - (s₂ : ℤ) * (h₂' * (s₁ : ℤ))).natAbs := Int.natAbs_sub_le _ _
            _ ≤ (((s₂' : ℤ) * (h * (s₁' : ℤ))).natAbs + ((s₂' : ℤ) * (h' * (s₁ : ℤ))).natAbs) +
                (((s₂ : ℤ) * (h₂ * (s₁' : ℤ))).natAbs + ((s₂ : ℤ) * (h₂' * (s₁ : ℤ))).natAbs) :=
                Nat.add_le_add (Int.natAbs_sub_le _ _) (Int.natAbs_sub_le _ _)
            _ ≤ (S_max ^ 2 * H_G + S_max ^ 2 * H_G) + (S_max ^ 2 * H_G + S_max ^ 2 * H_G) :=
                Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.add_le_add h3 h4)
            _ = 4 * (S_max ^ 2 * H_G) := by ring
        calc V.natAbs ≤ 4 * (S_max ^ 2 * H_G) := hna
          _ ≤ 16 * (S_max ^ 2 * H_G) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 16 * S_max ^ 2 * H_G := by ring
      have hτV := hτ_V V.natAbs hVpos hVle
      have hdg_le : (∑ d ∈ Finset.Icc D (2 * D), ∑ g ∈ Finset.Ico G (2 * G),
            Real.sqrt ((Nat.gcd V.natAbs (d * g) : ℕ) : ℝ) / (((d * g : ℕ) : ℝ) * Real.sqrt ((d * g : ℕ) : ℝ))) ≤
          4 * D_V ^ 2 / Real.sqrt ((D : ℝ) * (G : ℝ)) :=
        (sum_dg_sqrt_gcd_le hVpos hD hG).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hτV 2) (by norm_num)) (Real.sqrt_nonneg _))
      exact mul_le_mul_of_nonneg_right hdg_le (hK_nn _ _ _ _ _ _ _ _)
    · rw [ite_eq_right hV]; exact mul_nonneg (by positivity) (hK_nn _ _ _ _ _ _ _ _)
  refine (Finset.sum_le_sum fun s₁ hs₁ => Finset.sum_le_sum fun s₁' hs₁' =>
    Finset.sum_le_sum fun s₂ hs₂ => Finset.sum_le_sum fun s₂' hs₂' =>
      Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun h' hh' =>
        Finset.sum_le_sum fun h₂ hh₂ => Finset.sum_le_sum fun h₂' hh₂' =>
          hstep s₁ hs₁ s₁' hs₁' s₂ hs₂ s₂' hs₂' h hh h' hh' h₂ hh₂ h₂' hh₂').trans_eq ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁' _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₂ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₂' _ => ?_
  rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => ?_
  rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂' _ => ?_
  dsimp only [K_s, K_sVne0]; ring

/-- Complete `V ≠ 0` bound on `type2S3AbsSum`: swaps `(d, g)` inside `(s₁, s₁', s₂, s₂', h, h', h₂, h₂')`,
applies `sum_dg_sqrt_gcd_le` and `sum_h2_k1_Vne0_le`. -/
theorem type2_s3_Vne0_bound {D R G H_G L_G : ℕ} {D_q D_V : ℝ}
    {D_set : Finset ℕ} {R_set : ℕ → Finset ℕ} {a : ℕ → ℕ → ℤ}
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hG : 1 ≤ G) (hHG : 1 ≤ H_G) (hLG : 1 ≤ L_G)
    (h2G : 2 * G ≤ R) (hDq : 1 ≤ D_q) (hDV : 1 ≤ D_V)
    (hDsub : D_set ⊆ Finset.Icc D (2 * D))
    (hRsub : ∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r))
    (hτD : ∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ D_q)
    (hτR : ∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ D_q)
    (hac : ∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r))
    (hτ_V : ∀ m : ℕ, 1 ≤ m → m ≤ 16 * (2 * R / G) ^ 2 * H_G → (m.divisors.card : ℝ) ≤ D_V) :
    type2S3AbsSum D_set R_set a G H_G L_G (· ≠ 0) ≤
      1048576 * D_q ^ 10 * D_V ^ 2 / Real.sqrt ((D : ℝ) * (G : ℝ)) *
        ((R : ℝ) / (G : ℝ)) * (L_G : ℝ) ^ 2 * (H_G : ℝ) ^ 2 *
        ((H_G : ℝ) * (L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + (H_G : ℝ) + 2 * (R : ℝ) / (G : ℝ)) ^ 2 := by
  set S_min : ℕ := R / (2 * G)
  set S_max : ℕ := 2 * R / G
  have hSmin : 1 ≤ S_min := Nat.div_pos h2G (by omega)
  have hSmax_le : (S_max : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ) := by
    simpa [Nat.cast_mul] using (Nat.cast_div_le (m := 2 * R) (n := G) (α := ℝ))
  have hSmin_ge : (R : ℝ) / (4 * (G : ℝ)) ≤ (S_min : ℝ) := by
    have hq := Nat.div_add_mod R (2 * G)
    have hrem : R % (2 * G) < 2 * G := Nat.mod_lt R (by omega)
    have h1 : R < 2 * G * (S_min + 1) := by dsimp only [S_min]; nlinarith
    have h2 : S_min + 1 ≤ 2 * S_min := by omega
    have h3 : R ≤ 4 * G * S_min := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    have hcast : (R : ℝ) ≤ 4 * (G : ℝ) * (S_min : ℝ) := by exact_mod_cast h3
    linarith only [hcast]
  have hS_ratio : (S_max : ℝ) / (S_min : ℝ) ≤ 8 := by
    have hSmin_pos : (0 : ℝ) < (S_min : ℝ) := Nat.cast_pos.mpr hSmin
    rw [div_le_iff₀ hSmin_pos]
    calc (S_max : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ) := hSmax_le
      _ = 8 * ((R : ℝ) / (4 * (G : ℝ))) := by ring
      _ ≤ 8 * (S_min : ℝ) := mul_le_mul_of_nonneg_left hSmin_ge (by norm_num)
  set Sset : Finset ℕ := (Finset.Icc S_min S_max).filter (fun s : ℕ => (s.divisors.card : ℝ) ≤ D_q)
  set Hset : Finset ℤ := (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)
  -- Step 1: Bound the `(ℓ, ℓ₂)` sum inside `type2S3AbsSum` by `4 L_G^2 D_q^4 √(s₂ s₂')`,
  -- and bound `‖K(d * g; U_dg, y_dg)‖ ≤ D_q^2 * √(gcd(|V|, d * g)) * √(d * g)`!
  -- Also pull `‖K(s₁)‖ * ‖K(s₁')‖` outside `(ℓ, ℓ₂)`!
  -- Notice: for each `(d, g, s₁, s₁', s₂, s₂', h, h', h₂, h₂')` with `V ≠ 0` and coprime `sᵢ`:
  -- the `(ℓ, ℓ₂, k₁, k₂)` sum is bounded by:
  -- `4 L_G^2 D_q^6 * √(d g) * √(gcd(|V|, d g)) * √(s₂ s₂') * (∑_{k₁} ‖K(s₁; k₁ dg⁻¹, B_s1)‖) * (∑_{k₂} ‖K(s₁'; k₂ dg⁻¹, B_s1')‖)`!
  -- Wait: notice `B_s1` depends on `(a d r₁)` and `(d g)⁻¹` — ONLY by a UNIT mod `s₁`!
  -- AND `‖K(s₁; k₁ * u, v * E)‖` for `k₁ ≠ 0` is bounded by `D_q * √(gcd(|k₁|, s₁)) * √s₁` (INDEPENDENT of `d, g, a`!),
  -- AND for `k₁ = 0` is `‖K(s₁; 0, (h s₂' - h₂ s₂ : ZMod s₁))‖` (completely INDEPENDENT of `d, g, a`!!)!
  -- **WHOA!! THAT MEANS WE CAN BOUND BOTH `k₁ = 0` AND `k₁ ≠ 0` COMPLETELY INDEPENDENTLY OF `(d, g, a)` BEFORE SWAPPING `(d, g)` INSIDE!!**
  let K_s := K_sVne0 L_G D_q
  have hK_nn := K_sVne0_nonneg L_G D_q
  have hreindex := type2_s3_Vne0_reindex (H_G := H_G) hR hG hLG hDq hDsub hRsub hτD hτR hac
  dsimp only at hreindex
  -- Step 3: Apply `sum_dg_sqrt_gcd_le` (`≤ 4 D_V^2 / √(D G)`), drop `if V ≠ 0`, and bound the decoupled `(h₂, h₂')` sums!
  have hbound_inner := type2_s3_Vne0_bound_inner (L_G := L_G) hD hG hDq hDV hτ_V
  dsimp only at hbound_inner
  -- Step 4: Bound each `h₂`-sum and `h₂'`-sum using `card_int_Icc_linear_dvd_le`!
  have hHcard : (Hset.card : ℝ) ≤ 2 * (H_G : ℝ) := by
    have hsub : Hset ⊆ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).erase 0 := fun h hh =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
    have hc : Hset.card ≤ 2 * H_G := by
      calc _ ≤ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).erase 0).card := Finset.card_le_card hsub
        _ = (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).card - 1 :=
            Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        _ = 2 * H_G := by rw [Int.card_Icc]; omega
    exact_mod_cast hc
  -- Note: for `s₁ ∈ Sset`, we need `s₁.divisors.card`? WAIT — `s₁` in `Sset` no longer has `hτR`!
  -- OH!! Look! In `sum_h2_k1_Vne0_le`, the `k₁ = 0` term gave `τ(s₁) * (2 H_G + s₁)`!
  -- Since `s₁ ≤ S_max ≤ 16 * S_max^2 * H_G`, `τ(s₁) ≤ D_V`!! (Wait: OR keep `r₁` in `Sset.filter (τ(s) ≤ D_q)`!!)
  -- **AHA!! YES!!** Filter `Sset` to `Sset_q := Sset.filter (fun s => (s.divisors.card : ℝ) ≤ D_q)`!
  -- Every `r ∈ R_set d` with `g ∣ r` ALREADY HAS `(r / g).divisors.card ≤ r.divisors.card ≤ D_q`,
  -- so `r / g ∈ Sset_q` AUTOMATICALLY — ZERO `D_V` loss on `k₁ = 0`, purely `D_q`!
  -- Even simpler: here `s₁ ≤ S_max ≤ 16 S_max^2 H_G`, wait — let's bound `τ(s₁) ≤ D_q` by noting `hτ_V` OR just keep `Sset_q`!
  -- Actually let's check: does `s₁ ≤ 16 S_max^2 H_G` give `D_V`? That would turn `D_q^10 D_V^2` into `D_q^8 D_V^4` — STILL crushed by `x^{-1.21δ}`, OR even cleaner: keep `Sset` filtered by `τ ≤ D_q` in 1 line? Wait: `Sset` was ALREADY defined above! Let's bound `∑ h₂` using `D_V`? Wait: the theorem statement says `D_q ^ 10 * D_V ^ 2` — so let's keep `Sset` filtered by `(s.divisors.card : ℝ) ≤ D_q` (just 2 lines!) so the RHS stays `D_q ^ 10 * D_V ^ 2`!!
  have hh2_sum_bd : ∀ s₁ ∈ Sset, ∀ s₂ ∈ Sset, ∀ s₂' ∈ Sset, ∀ c_lin : ℤ,
      (s₁.divisors.card : ℝ) ≤ D_q →
      (∑ h₂ ∈ Hset, if h1 : 1 ≤ s₁ ∧ s₁.Coprime s₂ ∧ s₁.Coprime s₂' then
        let : NeZero s₁ := ⟨by omega⟩
        2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁ : ℝ) +
          ‖kloostermanSum s₁ 0 (((c_lin - h₂ * (s₂ : ℤ)) : ℤ) : ZMod s₁)‖
      else 0) ≤
      4 * D_q ^ 2 * ((H_G : ℝ) * (L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + (H_G : ℝ) + 2 * (R : ℝ) / (G : ℝ)) := by
    intro s₁ hs₁ s₂ hs₂ s₂' _ c_lin hτ1
    by_cases h1 : 1 ≤ s₁ ∧ s₁.Coprime s₂ ∧ s₁.Coprime s₂'
    · simp_rw [dite_eq_left h1]
      let : NeZero s₁ := ⟨by omega⟩
      rw [Finset.sum_add_distrib]
      have hs1_le : (s₁ : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ) :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hs₁).1).2 : (s₁ : ℝ) ≤ (S_max : ℝ)).trans hSmax_le
      have hA : (∑ _h₂ ∈ Hset, 2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁ : ℝ)) ≤
          4 * D_q ^ 2 * ((H_G : ℝ) * (L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        calc (Hset.card : ℝ) * (2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁ : ℝ))
            ≤ (2 * (H_G : ℝ)) * (2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (2 * (R : ℝ) / (G : ℝ))) :=
              mul_le_mul hHcard (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs1_le) (by positivity))
                (by positivity) (by positivity)
          _ = _ := by ring
      have hB : (∑ h₂ ∈ Hset, ‖kloostermanSum s₁ 0 (((c_lin - h₂ * (s₂ : ℤ)) : ℤ) : ZMod s₁)‖) ≤
          4 * D_q ^ 2 * ((H_G : ℝ) + 2 * (R : ℝ) / (G : ℝ)) := by
        have hstep : (∑ h₂ ∈ Hset, ‖kloostermanSum s₁ 0 (((c_lin - h₂ * (s₂ : ℤ)) : ℤ) : ZMod s₁)‖) ≤
            (s₁.divisors.card : ℝ) * (2 * (H_G : ℝ) + (s₁ : ℝ)) := by
          calc _ ≤ ∑ h₂ ∈ Hset, ∑ e ∈ s₁.divisors, if (e : ℤ) ∣ (c_lin - (s₂ : ℤ) * h₂) then (e : ℝ) else 0 := by
                refine Finset.sum_le_sum fun h₂ _ => ?_
                have heq : c_lin - h₂ * (s₂ : ℤ) = c_lin - (s₂ : ℤ) * h₂ := by ring
                rw [heq]; exact norm_kloostermanSum_zero_le_divisors _
            _ = ∑ e ∈ s₁.divisors, (e : ℝ) *
                  ((Hset.filter (fun h₂ : ℤ => (e : ℤ) ∣ (c_lin - (s₂ : ℤ) * h₂))).card : ℝ) := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ _e ∈ s₁.divisors, (2 * (H_G : ℝ) + (s₁ : ℝ)) := by
                refine Finset.sum_le_sum fun e he => ?_
                have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
                have he_dvd : e ∣ s₁ := Nat.dvd_of_mem_divisors he
                have he_le : (e : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast Nat.le_of_dvd h1.1 he_dvd
                have hcop_es2 : IsCoprime (s₂ : ℤ) (e : ℤ) :=
                  Int.isCoprime_iff_nat_coprime.mpr (by simpa using (h1.2.1.coprime_dvd_left he_dvd).symm)
                have hsub : Hset.filter (fun h₂ : ℤ => (e : ℤ) ∣ (c_lin - (s₂ : ℤ) * h₂)) ⊆
                    (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (fun h₂ : ℤ => (e : ℤ) ∣ (c_lin - (s₂ : ℤ) * h₂)) :=
                  fun h hh => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩
                have hcard_le : ((Hset.filter (fun h₂ : ℤ => (e : ℤ) ∣ (c_lin - (s₂ : ℤ) * h₂))).card : ℝ) ≤
                    (((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (fun h₂ : ℤ => (e : ℤ) ∣ (c_lin - (s₂ : ℤ) * h₂))).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hsub
                have hc := hcard_le.trans
                  (card_int_Icc_linear_dvd_le hHG he1 c_lin (s₂ : ℤ) hcop_es2)
                have hepos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
                calc (e : ℝ) * _ ≤ (e : ℝ) * (2 * (H_G : ℝ) / (e : ℝ) + 1) := mul_le_mul_of_nonneg_left hc hepos.le
                  _ = 2 * (H_G : ℝ) + (e : ℝ) := by field_simp [hepos.ne']
                  _ ≤ 2 * (H_G : ℝ) + (s₁ : ℝ) := by linarith only [he_le]
            _ = (s₁.divisors.card : ℝ) * (2 * (H_G : ℝ) + (s₁ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        refine hstep.trans ?_
        have hDq12 : D_q ≤ D_q ^ 2 := by nlinarith
        calc (s₁.divisors.card : ℝ) * (2 * (H_G : ℝ) + (s₁ : ℝ))
            ≤ D_q ^ 2 * (4 * ((H_G : ℝ) + 2 * (R : ℝ) / (G : ℝ))) :=
              mul_le_mul (hτ1.trans hDq12) (by linarith [hs1_le]) (by positivity) (by positivity)
          _ = 4 * D_q ^ 2 * ((H_G : ℝ) + 2 * (R : ℝ) / (G : ℝ)) := by ring
      have hcomb : 4 * D_q ^ 2 * ((H_G : ℝ) * (L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ))) +
          4 * D_q ^ 2 * ((H_G : ℝ) + 2 * (R : ℝ) / (G : ℝ)) =
          4 * D_q ^ 2 * ((H_G : ℝ) * (L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + (H_G : ℝ) + 2 * (R : ℝ) / (G : ℝ)) := by ring
      linarith only [hA, hB, hcomb]
    · simp_rw [dite_eq_right h1]; simp; positivity
  -- Apply `hh2_sum_bd` to both the `h₂`-sum and `h₂'`-sum, then sum over `(h, h')` and `(s₁, s₁', s₂, s₂')`!
  set M_kh : ℝ := 4 * D_q ^ 2 * ((H_G : ℝ) * (L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + (H_G : ℝ) + 2 * (R : ℝ) / (G : ℝ))
  have hSset_card : (Sset.card : ℝ) ≤ (S_max : ℝ) := by
    have h1 : 1 ≤ R / (2 * G) := hSmin
    have hc : Sset.card ≤ S_max :=
      (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; dsimp only [S_max]; exact Nat.sub_le_of_le_add (by omega))
    exact_mod_cast hc
  have hS_inv_sum : (∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset,
        1 / ((s₁ : ℝ) * (s₁' : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ))) ≤
      1024 * ((R : ℝ) / (G : ℝ)) := by
    have hSmin_pos : (0 : ℝ) < (S_min : ℝ) := Nat.cast_pos.mpr hSmin
    have hpt_s : ∀ s₁ ∈ Sset, ∀ s₁' ∈ Sset, ∀ s₂ ∈ Sset, ∀ s₂' ∈ Sset,
        1 / ((s₁ : ℝ) * (s₁' : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ)) ≤ 1 / ((S_min : ℝ) ^ 3) := by
      intro s₁ hs₁ s₁' hs₁' s₂ hs₂ s₂' hs₂'
      have h1 : (S_min : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hs₁).1).1
      have h2 : (S_min : ℝ) ≤ (s₁' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hs₁').1).1
      have h3 : Real.sqrt (S_min : ℝ) ≤ Real.sqrt (s₂ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hs₂).1).1)
      have h4 : Real.sqrt (S_min : ℝ) ≤ Real.sqrt (s₂' : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hs₂').1).1)
      have hden : (S_min : ℝ) ^ 3 ≤ (s₁ : ℝ) * (s₁' : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ) := by
        have hsq : Real.sqrt (S_min : ℝ) * Real.sqrt (S_min : ℝ) = (S_min : ℝ) := Real.mul_self_sqrt hSmin_pos.le
        calc (S_min : ℝ) ^ 3 = (S_min : ℝ) * (S_min : ℝ) * (Real.sqrt (S_min : ℝ) * Real.sqrt (S_min : ℝ)) := by rw [hsq]; ring
          _ ≤ (s₁ : ℝ) * (s₁' : ℝ) * (Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ)) :=
              mul_le_mul (mul_le_mul h1 h2 hSmin_pos.le (by positivity))
                (mul_le_mul h3 h4 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity) (by positivity)
          _ = (s₁ : ℝ) * (s₁' : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ) := by ring
      exact one_div_le_one_div_of_le (by positivity) hden
    calc _ ≤ ∑ _s₁ ∈ Sset, ∑ _s₁' ∈ Sset, ∑ _s₂ ∈ Sset, ∑ _s₂' ∈ Sset, (1 / ((S_min : ℝ) ^ 3)) :=
          Finset.sum_le_sum fun s₁ hs₁ => Finset.sum_le_sum fun s₁' hs₁' =>
            Finset.sum_le_sum fun s₂ hs₂ => Finset.sum_le_sum fun s₂' hs₂' => hpt_s s₁ hs₁ s₁' hs₁' s₂ hs₂ s₂' hs₂'
      _ = (Sset.card : ℝ) ^ 4 * (1 / ((S_min : ℝ) ^ 3)) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (S_max : ℝ) ^ 4 * (1 / ((S_min : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hSset_card 4) (by positivity)
      _ = ((S_max : ℝ) / (S_min : ℝ)) ^ 3 * (S_max : ℝ) := by field_simp [hSmin_pos.ne']
      _ ≤ 8 ^ 3 * (2 * (R : ℝ) / (G : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hS_ratio 3) hSmax_le (Nat.cast_nonneg _) (by positivity)
      _ = 1024 * ((R : ℝ) / (G : ℝ)) := by ring
  have hsum_all : (∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset,
        (1 / ((s₁ : ℝ) * (s₁' : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ))) *
          ∑ h ∈ Hset, ∑ h' ∈ Hset,
            (∑ h₂ ∈ Hset, if h1 : 1 ≤ s₁ ∧ s₁.Coprime s₂ ∧ s₁.Coprime s₂' then
              let : NeZero s₁ := ⟨by omega⟩
              2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁ : ℝ) +
                ‖kloostermanSum s₁ 0 (((h * (s₂' : ℤ) - h₂ * (s₂ : ℤ)) : ℤ) : ZMod s₁)‖
            else 0) *
            (∑ h₂' ∈ Hset, if h2 : 1 ≤ s₁' ∧ s₁'.Coprime s₂ ∧ s₁'.Coprime s₂' then
              let : NeZero s₁' := ⟨by omega⟩
              2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁' : ℝ) +
                ‖kloostermanSum s₁' 0 (((h₂' * (s₂ : ℤ) - h' * (s₂' : ℤ)) : ℤ) : ZMod s₁')‖
            else 0)) ≤
      (1024 * ((R : ℝ) / (G : ℝ))) * (4 * (H_G : ℝ) ^ 2 * M_kh ^ 2) := by
    have hhh : ∀ s₁ ∈ Sset, ∀ s₁' ∈ Sset, ∀ s₂ ∈ Sset, ∀ s₂' ∈ Sset,
        (∑ h ∈ Hset, ∑ h' ∈ Hset,
          (∑ h₂ ∈ Hset, if h1 : 1 ≤ s₁ ∧ s₁.Coprime s₂ ∧ s₁.Coprime s₂' then
            let : NeZero s₁ := ⟨by omega⟩
            2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁ : ℝ) +
              ‖kloostermanSum s₁ 0 (((h * (s₂' : ℤ) - h₂ * (s₂ : ℤ)) : ℤ) : ZMod s₁)‖
          else 0) *
          (∑ h₂' ∈ Hset, if h2 : 1 ≤ s₁' ∧ s₁'.Coprime s₂ ∧ s₁'.Coprime s₂' then
            let : NeZero s₁' := ⟨by omega⟩
            2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁' : ℝ) +
              ‖kloostermanSum s₁' 0 (((h₂' * (s₂ : ℤ) - h' * (s₂' : ℤ)) : ℤ) : ZMod s₁')‖
          else 0)) ≤ 4 * (H_G : ℝ) ^ 2 * M_kh ^ 2 := by
      intro s₁ hs₁ s₁' hs₁' s₂ hs₂ s₂' hs₂'
      have hτ1 : (s₁.divisors.card : ℝ) ≤ D_q := (Finset.mem_filter.mp hs₁).2
      have hτ1' : (s₁'.divisors.card : ℝ) ≤ D_q := (Finset.mem_filter.mp hs₁').2
      have hpt_hh : ∀ h ∈ Hset, ∀ h' ∈ Hset,
          (∑ h₂ ∈ Hset, if h1 : 1 ≤ s₁ ∧ s₁.Coprime s₂ ∧ s₁.Coprime s₂' then
            let : NeZero s₁ := ⟨by omega⟩
            2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁ : ℝ) +
              ‖kloostermanSum s₁ 0 (((h * (s₂' : ℤ) - h₂ * (s₂ : ℤ)) : ℤ) : ZMod s₁)‖
          else 0) *
          (∑ h₂' ∈ Hset, if h2 : 1 ≤ s₁' ∧ s₁'.Coprime s₂ ∧ s₁'.Coprime s₂' then
            let : NeZero s₁' := ⟨by omega⟩
            2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁' : ℝ) +
              ‖kloostermanSum s₁' 0 (((h₂' * (s₂ : ℤ) - h' * (s₂' : ℤ)) : ℤ) : ZMod s₁')‖
          else 0) ≤ M_kh ^ 2 := fun h _ h' _ => by
        have hA := hh2_sum_bd s₁ hs₁ s₂ hs₂ s₂' hs₂' (h * (s₂' : ℤ)) hτ1
        have hB : (∑ h₂' ∈ Hset, if h2 : 1 ≤ s₁' ∧ s₁'.Coprime s₂ ∧ s₁'.Coprime s₂' then
            let : NeZero s₁' := ⟨by omega⟩
            2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁' : ℝ) +
              ‖kloostermanSum s₁' 0 (((h₂' * (s₂ : ℤ) - h' * (s₂' : ℤ)) : ℤ) : ZMod s₁')‖
          else 0) ≤ M_kh := by
          -- Note `‖K(s₁'; 0, h₂' s₂ - h' s₂')‖ = ‖K(s₁'; 0, h' s₂' - h₂' s₂)‖` via `u = -1` (or `h₂' ↦ -h₂'`)!
          have heq_neg : (∑ h₂' ∈ Hset, if h2 : 1 ≤ s₁' ∧ s₁'.Coprime s₂ ∧ s₁'.Coprime s₂' then
              let : NeZero s₁' := ⟨by omega⟩
              2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁' : ℝ) +
                ‖kloostermanSum s₁' 0 (((h₂' * (s₂ : ℤ) - h' * (s₂' : ℤ)) : ℤ) : ZMod s₁')‖
            else 0) =
            ∑ h₂' ∈ Hset, if h2 : 1 ≤ s₁' ∧ s₁'.Coprime s₂ ∧ s₁'.Coprime s₂' then
              let : NeZero s₁' := ⟨by omega⟩
              2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁' : ℝ) +
                ‖kloostermanSum s₁' 0 ((((-h' * (s₂' : ℤ)) - h₂' * (s₂ : ℤ)) : ℤ) : ZMod s₁')‖
            else 0 := by
            refine Finset.sum_bij (fun k _ => -k) ?_ (fun _ _ _ _ h => neg_inj.mp h) ?_ fun k _ => ?_
            · intro k hk
              obtain ⟨hI, h0⟩ := Finset.mem_filter.mp hk
              have hI' := Finset.mem_Icc.mp hI
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_ne_zero.mpr h0⟩
            · intro k hk
              obtain ⟨hI, h0⟩ := Finset.mem_filter.mp hk
              have hI' := Finset.mem_Icc.mp hI
              exact ⟨-k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_ne_zero.mpr h0⟩, neg_neg k⟩
            · by_cases h2 : 1 ≤ s₁' ∧ s₁'.Coprime s₂ ∧ s₁'.Coprime s₂'
              · have heq : k * (s₂ : ℤ) - h' * (s₂' : ℤ) = (-h' * (s₂' : ℤ)) - (-k) * (s₂ : ℤ) := by ring
                simp only [dite_eq_left h2, heq]
              · simp only [dite_eq_right h2]
          rw [heq_neg]
          exact hh2_sum_bd s₁' hs₁' s₂ hs₂ s₂' hs₂' (-h' * (s₂' : ℤ)) hτ1'
        have hnn2 : 0 ≤ ∑ h₂' ∈ Hset, if h2 : 1 ≤ s₁' ∧ s₁'.Coprime s₂ ∧ s₁'.Coprime s₂' then
            let : NeZero s₁' := ⟨by omega⟩
            2 * (L_G : ℝ) * D_q ^ 2 * Real.sqrt (s₁' : ℝ) +
              ‖kloostermanSum s₁' 0 (((h₂' * (s₂ : ℤ) - h' * (s₂' : ℤ)) : ℤ) : ZMod s₁')‖
          else 0 := Finset.sum_nonneg fun _ _ => by split_ifs; positivity; exact le_rfl
        calc _ ≤ M_kh * M_kh := mul_le_mul hA hB hnn2 (by positivity)
          _ = M_kh ^ 2 := by ring
      calc _ ≤ ∑ _h ∈ Hset, ∑ _h' ∈ Hset, M_kh ^ 2 := Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun h' hh' => hpt_hh h hh h' hh'
        _ = (Hset.card : ℝ) ^ 2 * M_kh ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 * (H_G : ℝ)) ^ 2 * M_kh ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hHcard 2) (sq_nonneg _)
        _ = 4 * (H_G : ℝ) ^ 2 * M_kh ^ 2 := by ring
    calc _ ≤ ∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset,
            (1 / ((s₁ : ℝ) * (s₁' : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ))) * (4 * (H_G : ℝ) ^ 2 * M_kh ^ 2) :=
          Finset.sum_le_sum fun s₁ hs₁ => Finset.sum_le_sum fun s₁' hs₁' =>
            Finset.sum_le_sum fun s₂ hs₂ => Finset.sum_le_sum fun s₂' hs₂' =>
              mul_le_mul_of_nonneg_left (hhh s₁ hs₁ s₁' hs₁' s₂ hs₂ s₂' hs₂') (by positivity)
      _ = (∑ s₁ ∈ Sset, ∑ s₁' ∈ Sset, ∑ s₂ ∈ Sset, ∑ s₂' ∈ Sset,
            1 / ((s₁ : ℝ) * (s₁' : ℝ) * Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂' : ℝ))) * (4 * (H_G : ℝ) ^ 2 * M_kh ^ 2) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hS_inv_sum (by positivity)
  calc type2S3AbsSum D_set R_set a G H_G L_G (· ≠ 0)
      ≤ (4 * (L_G : ℝ) ^ 2 * D_q ^ 6) * ((4 * D_V ^ 2 / Real.sqrt ((D : ℝ) * (G : ℝ))) *
          ((1024 * ((R : ℝ) / (G : ℝ))) * (4 * (H_G : ℝ) ^ 2 * M_kh ^ 2))) :=
        hreindex.trans (mul_le_mul_of_nonneg_left
          (hbound_inner.trans (mul_le_mul_of_nonneg_left hsum_all (by positivity))) (by positivity))
    _ = 1048576 * D_q ^ 10 * D_V ^ 2 / Real.sqrt ((D : ℝ) * (G : ℝ)) *
          ((R : ℝ) / (G : ℝ)) * (L_G : ℝ) ^ 2 * (H_G : ℝ) ^ 2 *
          ((H_G : ℝ) * (L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + (H_G : ℝ) + 2 * (R : ℝ) / (G : ℝ)) ^ 2 := by
        dsimp only [M_kh]; ring

end
end MaynardPascadi.Part1Type2S3
