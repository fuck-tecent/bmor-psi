import Mathlib
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.TotientSums
import Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptotic.SqfreeSums
import Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptotic.FractionalHelpers

/-!
# Refined Main Term Asymptotic for Hooley (1975)

Establishes `Mdiv_sub_square_asymp`, giving the refined asymptotic expansion of the
divisor-weighted main term minus the squared-modulus main term on `(Q₁, Q]` with
power-saving error term `O(Q^{5/4} X^{3/4} + Q₁ X (1 + log(X/Q₁)) + X^2 (1 + log X) / Q₁)`.
-/

namespace Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptoticAux
noncomputable section

open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology
open Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux

/-! ### Section 1: Elementary Combinatorial, Logarithmic, and Power Helpers -/

private lemma sum_Icc_split (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 b, f d =
      (∑ d ∈ Finset.Icc 1 a, f d) + ∑ d ∈ Finset.Ioc a b, f d := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    have := (Finset.mem_Icc.mp h1).2
    have := (Finset.mem_Ioc.mp h2).1
    omega
  have hunion : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
    ext d
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hunion, Finset.sum_union hdisj]

private lemma sum_Ioc_eq_sub_Icc (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Ioc a b, f d =
      (∑ d ∈ Finset.Icc 1 b, f d) - (∑ d ∈ Finset.Icc 1 a, f d) := by
  linarith [sum_Icc_split a b hab f]

private lemma sum_Icc_div_swap (X U : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ q ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (X / q), f q d =
      ∑ d ∈ Finset.Icc 1 X, ∑ q ∈ Finset.Icc 1 (min U (X / d)), f q d := by
  calc ∑ q ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (X / q), f q d
      = ∑ p ∈ (Finset.Icc 1 U).sigma (fun q => Finset.Icc 1 (X / q)), f p.1 p.2 :=
        (Finset.sum_sigma (Finset.Icc 1 U) (fun q => Finset.Icc 1 (X / q)) (fun p => f p.1 p.2)).symm
    _ = ∑ p ∈ (Finset.Icc 1 X).sigma (fun d => Finset.Icc 1 (min U (X / d))), f p.2 p.1 := by
        refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨q, d⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
          obtain ⟨⟨hq1, hqU⟩, ⟨hd1, hdX⟩⟩ := hp
          have hmul : d * q ≤ X := (Nat.le_div_iff_mul_le hq1).mp hdX
          have hdleX : d ≤ X := le_trans (Nat.le_mul_of_pos_right d hq1) hmul
          have hqle : q ≤ X / d := (Nat.le_div_iff_mul_le hd1).mpr (by rwa [mul_comm])
          exact ⟨⟨hd1, hdleX⟩, ⟨hq1, le_min hqU hqle⟩⟩
        · rintro ⟨d, q⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
          obtain ⟨⟨hd1, _⟩, ⟨hq1, hqmin⟩⟩ := hp
          have hqU : q ≤ U := le_trans hqmin (min_le_left _ _)
          have hqXd : q ≤ X / d := le_trans hqmin (min_le_right _ _)
          have hmul : q * d ≤ X := (Nat.le_div_iff_mul_le hd1).mp hqXd
          have hdXq : d ≤ X / q := (Nat.le_div_iff_mul_le hq1).mpr (by rwa [mul_comm])
          exact ⟨⟨hq1, hqU⟩, ⟨hd1, hdXq⟩⟩
        · rintro ⟨q, d⟩ _; rfl
        · rintro ⟨d, q⟩ _; rfl
        · rintro ⟨q, d⟩ _; rfl
    _ = ∑ d ∈ Finset.Icc 1 X, ∑ q ∈ Finset.Icc 1 (min U (X / d)), f q d :=
        Finset.sum_sigma (Finset.Icc 1 X) (fun d => Finset.Icc 1 (min U (X / d))) (fun p => f p.2 p.1)

private lemma natFloor_div_mul (X k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    ⌊(X : ℝ) / ((k : ℝ) * (q : ℝ))⌋₊ = X / (k * q) := by
  have hkq : 0 < k * q := Nat.mul_pos hk hq
  have hkqR : (0 : ℝ) < ((k * q : ℕ) : ℝ) := by exact_mod_cast hkq
  rw [show (k : ℝ) * (q : ℝ) = ((k * q : ℕ) : ℝ) by push_cast; ring]
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg X) hkqR.le)]
  refine ⟨Nat.cast_div_le, ?_⟩
  have hdiv := Nat.div_add_mod X (k * q)
  have hmod : Nat.mod X (k * q) < k * q := Nat.mod_lt X hkq
  have hcast : ((k * q : ℕ) : ℝ) * ((X / (k * q) : ℕ) : ℝ) +
      ((Nat.mod X (k * q) : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast hdiv
  have hmodR : ((Nat.mod X (k * q) : ℕ) : ℝ) < ((k * q : ℕ) : ℝ) := by exact_mod_cast hmod
  rw [div_lt_iff₀ hkqR]
  linarith

private lemma div_cast_sub_le (a d : ℕ) (hd : 1 ≤ d) (hda : d ≤ a) :
    (a : ℝ) / (d : ℝ) ≤ 2 * ((a / d : ℕ) : ℝ) ∧
      1 / ((a / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (a : ℝ) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (le_trans hd hda)
  have hq1 : 1 ≤ a / d := Nat.div_pos hda hd
  have hq0 : (0 : ℝ) < ((a / d : ℕ) : ℝ) := by exact_mod_cast hq1
  have hdiv := Nat.div_add_mod a d
  have hmod : Nat.mod a d < d := Nat.mod_lt a hd
  have hcast : (d : ℝ) * ((a / d : ℕ) : ℝ) + ((Nat.mod a d : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast hdiv
  have hmodR : ((Nat.mod a d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hmod
  have hq1R : (1 : ℝ) ≤ ((a / d : ℕ) : ℝ) := by exact_mod_cast hq1
  have h1 : (a : ℝ) / (d : ℝ) ≤ 2 * ((a / d : ℕ) : ℝ) := by
    rw [div_le_iff₀ hd0]
    nlinarith only [hcast, hmodR, hq1R, hd0]
  refine ⟨h1, ?_⟩
  rw [div_le_div_iff₀ hq0 ha0]
  have h2 := (div_le_iff₀ hd0).mp h1
  linarith

private lemma log_div_sub_log_natDiv_bound (a d : ℕ) (hd : 1 ≤ d) (hda : d ≤ a) :
    0 ≤ Real.log ((a : ℝ) / (d : ℝ)) - Real.log ((a / d : ℕ) : ℝ) ∧
      Real.log ((a : ℝ) / (d : ℝ)) - Real.log ((a / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (a : ℝ) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (le_trans hd hda)
  have hq1 : 1 ≤ a / d := Nat.div_pos hda hd
  have hq0 : (0 : ℝ) < ((a / d : ℕ) : ℝ) := by exact_mod_cast hq1
  have hle : ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hge : (a : ℝ) / (d : ℝ) ≤ ((a / d : ℕ) : ℝ) + 1 := by
    have hdiv := Nat.div_add_mod a d
    have hmod : Nat.mod a d < d := Nat.mod_lt a hd
    have hcast : (d : ℝ) * ((a / d : ℕ) : ℝ) + ((Nat.mod a d : ℕ) : ℝ) = (a : ℝ) := by
      exact_mod_cast hdiv
    have hmodR : ((Nat.mod a d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hmod
    rw [div_le_iff₀ hd0]
    linarith
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hq0 hle)
  · rw [← Real.log_div (div_pos ha0 hd0).ne' hq0.ne']
    have h1 : Real.log (((a : ℝ) / (d : ℝ)) / ((a / d : ℕ) : ℝ)) ≤ 1 / ((a / d : ℕ) : ℝ) := by
      refine (Real.log_le_sub_one_of_pos (div_pos (div_pos ha0 hd0) hq0)).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ hq0]
      have hmul : (1 / ((a / d : ℕ) : ℝ) + 1) * ((a / d : ℕ) : ℝ) = ((a / d : ℕ) : ℝ) + 1 := by
        field_simp [hq0.ne']
        ring
      linarith
    exact h1.trans (div_cast_sub_le a d hd hda).2

private lemma harmonic_div_sub_log_bound (a d : ℕ) (hd : 1 ≤ d) (hda : d ≤ a) :
    |(harmonic (a / d) : ℝ) - (Real.log ((a : ℝ) / (d : ℝ)) + eulerGammaConst)| ≤
      4 * (d : ℝ) / (a : ℝ) := by
  have hq1 : 1 ≤ a / d := Nat.div_pos hda hd
  have h1 := harmonic_sub_log_asymp (a / d) hq1
  have hinv := (div_cast_sub_le a d hd hda).2
  have hlog := log_div_sub_log_natDiv_bound a d hd hda
  have hrew : (harmonic (a / d) : ℝ) - (Real.log ((a : ℝ) / (d : ℝ)) + eulerGammaConst) =
      ((harmonic (a / d) : ℝ) - (Real.log ((a / d : ℕ) : ℝ) + eulerGammaConst)) -
      (Real.log ((a : ℝ) / (d : ℝ)) - Real.log ((a / d : ℕ) : ℝ)) := by ring
  rw [hrew]
  have htri := abs_sub
    ((harmonic (a / d) : ℝ) - (Real.log ((a / d : ℕ) : ℝ) + eulerGammaConst))
    (Real.log ((a : ℝ) / (d : ℝ)) - Real.log ((a / d : ℕ) : ℝ))
  rw [abs_of_nonneg hlog.1] at htri
  have h4 : 2 * (d : ℝ) / (a : ℝ) + 2 * (d : ℝ) / (a : ℝ) = 4 * (d : ℝ) / (a : ℝ) := by ring
  linarith

private lemma rpow_four_thirds_le (X U : ℕ) (hU : 1 ≤ U) (hUX : U ≤ X) :
    (U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3) ≤
      (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (le_trans hU hUX)
  have hUXR : (U : ℝ) ≤ (X : ℝ) := by exact_mod_cast hUX
  have h12 : (U : ℝ) ^ ((1 : ℝ) / 12) ≤ (X : ℝ) ^ ((1 : ℝ) / 12) :=
    Real.rpow_le_rpow hU0.le hUXR (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left h12
    (mul_nonneg (Real.rpow_nonneg hU0.le ((5 : ℝ) / 4)) (Real.rpow_nonneg hX0.le ((2 : ℝ) / 3)))
  have hL : (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((2 : ℝ) / 3) * (U : ℝ) ^ ((1 : ℝ) / 12) =
      (U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3) := by
    calc (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((2 : ℝ) / 3) * (U : ℝ) ^ ((1 : ℝ) / 12)
        = ((U : ℝ) ^ ((5 : ℝ) / 4) * (U : ℝ) ^ ((1 : ℝ) / 12)) * (X : ℝ) ^ ((2 : ℝ) / 3) := by ring
      _ = (U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_add hU0]; norm_num
  have hR : (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 12) =
      (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [mul_assoc, ← Real.rpow_add hX0]; norm_num
  linarith

private lemma sq_le_rpow_five_fourths (X U : ℕ) (hU : 1 ≤ U) (hUX : U ≤ X) :
    (U : ℝ) ^ 2 ≤ (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have h34 : (U : ℝ) ^ ((3 : ℝ) / 4) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hU0.le (by exact_mod_cast hUX) (by norm_num)
  calc (U : ℝ) ^ 2 = (U : ℝ) ^ (2 : ℝ) := (Real.rpow_two (U : ℝ)).symm
    _ = (U : ℝ) ^ ((5 : ℝ) / 4) * (U : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hU0]; norm_num
    _ ≤ (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left h34 (Real.rpow_nonneg hU0.le _)

private lemma rpow_seven_fourths_le (X U : ℕ) (hU : 1 ≤ U) (hUX : U ≤ X) :
    (U : ℝ) ^ ((7 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) ≤
      (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (le_trans hU hUX)
  have h12 : (U : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow hU0.le (by exact_mod_cast hUX) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left h12
    (mul_nonneg (Real.rpow_nonneg hU0.le ((5 : ℝ) / 4)) (Real.rpow_nonneg hX0.le ((1 : ℝ) / 4)))
  have hL : (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) * (U : ℝ) ^ ((1 : ℝ) / 2) =
      (U : ℝ) ^ ((7 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
    calc (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) * (U : ℝ) ^ ((1 : ℝ) / 2)
        = ((U : ℝ) ^ ((5 : ℝ) / 4) * (U : ℝ) ^ ((1 : ℝ) / 2)) * (X : ℝ) ^ ((1 : ℝ) / 4) := by ring
      _ = (U : ℝ) ^ ((7 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hU0]; norm_num
  have hR : (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) =
      (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [mul_assoc, ← Real.rpow_add hX0]; norm_num
  linarith

private lemma sq_mul_inv_div_rpow_four_thirds_le (X U : ℕ) (hU : 1 ≤ U) (hUX : U ≤ X) :
    (X : ℝ) ^ 2 * ((X / U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3) *
        (1 + Real.log ((X : ℝ) / (U : ℝ))) ≤
      80 * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (le_trans hU hUX)
  have hlog : 0 ≤ 1 + Real.log ((X : ℝ) / (U : ℝ)) := by
    have := Real.log_nonneg ((one_le_div hU0).mpr (by exact_mod_cast hUX : (U : ℝ) ≤ (X : ℝ)))
    linarith
  have hMge : (X : ℝ) / (2 * (U : ℝ)) ≤ ((X / U : ℕ) : ℝ) := by
    have h1 := (div_cast_sub_le X U hU hUX).1
    rw [div_le_iff₀ (by positivity)]
    have h2 := (div_le_iff₀ hU0).mp h1
    linarith
  have hrpow_le : ((X / U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3) ≤
      4 * (U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ (-(4 : ℝ) / 3) := by
    have hstep1 : ((X / U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3) ≤
        ((X : ℝ) / (2 * (U : ℝ))) ^ (-(4 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hMge (by norm_num)
    have h2pow : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 4 := by
      have h1 : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_two] at h1
      linarith
    have hrew : ((X : ℝ) / (2 * (U : ℝ))) ^ (-(4 : ℝ) / 3) =
        (2 : ℝ) ^ ((4 : ℝ) / 3) * (U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ (-(4 : ℝ) / 3) := by
      rw [show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring, Real.rpow_neg (by positivity),
        Real.div_rpow hX0.le (by positivity), Real.mul_rpow (by norm_num) hU0.le, inv_div,
        div_eq_mul_inv, ← Real.rpow_neg hX0.le]
    rw [hrew] at hstep1
    have hnn : 0 ≤ (U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ (-(4 : ℝ) / 3) := by positivity
    calc ((X / U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3)
        ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) * ((U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ (-(4 : ℝ) / 3)) := by
          linarith
      _ ≤ 4 * ((U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ (-(4 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right h2pow hnn
      _ = 4 * (U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ (-(4 : ℝ) / 3) := by ring
  have hXpow : (X : ℝ) ^ 2 * (X : ℝ) ^ (-(4 : ℝ) / 3) = (X : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_two (X : ℝ), ← Real.rpow_add hX0]
    norm_num
  have h1 : (X : ℝ) ^ 2 * ((X / U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3) ≤
      4 * ((U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3)) := by
    calc (X : ℝ) ^ 2 * ((X / U : ℕ) : ℝ) ^ (-(4 : ℝ) / 3)
        ≤ (X : ℝ) ^ 2 * (4 * (U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ (-(4 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg _)
      _ = 4 * ((U : ℝ) ^ ((4 : ℝ) / 3) * ((X : ℝ) ^ 2 * (X : ℝ) ^ (-(4 : ℝ) / 3))) := by ring
      _ = 4 * ((U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3)) := by rw [hXpow]
  have h2 := rpow_four_thirds_log_le X U hU hUX
  have h3 := mul_le_mul_of_nonneg_right h1 hlog
  linarith

/-! ### Section 2: Exact Decomposition `F_main = T1 + T2 + T3` -/

private def F_main (X U : ℕ) : ℝ :=
  2 * (∑ q ∈ Finset.Icc 1 U, ∑ k ∈ Finset.Icc 1 (X / q),
        ((k : ℝ) / (k.totient : ℝ)) * ((X : ℝ) - (q : ℝ) * (k : ℝ))) -
  (X : ℝ) ^ 2 * (∑ q ∈ Finset.Icc 1 U, (1 : ℝ) / (q.totient : ℝ))

private def T1 (X U : ℕ) : ℝ :=
  (X : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 1 X,
    (sqfreeWeight d / (d : ℝ)) *
      ((harmonic (min U (X / d)) : ℝ) - (harmonic (U / d) : ℝ))

private def T2 (X U : ℕ) : ℝ :=
  -(X : ℝ) * ∑ q ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (X / q), sqfreeWeight d

private def T3 (X U : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 U, (q : ℝ) *
    ∑ d ∈ Finset.Icc 1 (X / q),
      (d : ℝ) * sqfreeWeight d *
        Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
        (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))))

private lemma F_main_eq_T1_add_T2_add_T3 (X U : ℕ) (hUX : U ≤ X) :
    F_main X U = T1 X U + T2 X U + T3 X U := by
  have hinner : ∀ q ∈ Finset.Icc 1 U,
      2 * (∑ k ∈ Finset.Icc 1 (X / q),
            ((k : ℝ) / (k.totient : ℝ)) * ((X : ℝ) - (q : ℝ) * (k : ℝ))) =
        (X : ℝ) ^ 2 * (∑ d ∈ Finset.Icc 1 (X / q), (sqfreeWeight d / (d : ℝ)) * (1 / (q : ℝ))) -
        (X : ℝ) * (∑ d ∈ Finset.Icc 1 (X / q), sqfreeWeight d) +
        (q : ℝ) * (∑ d ∈ Finset.Icc 1 (X / q),
          (d : ℝ) * sqfreeWeight d *
            Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
            (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))))) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hstep1 : ∑ k ∈ Finset.Icc 1 (X / q),
          ((k : ℝ) / (k.totient : ℝ)) * ((X : ℝ) - (q : ℝ) * (k : ℝ)) =
        ∑ k ∈ Finset.Icc 1 (X / q), ∑ d ∈ k.divisors,
          sqfreeWeight d * ((X : ℝ) - (q : ℝ) * ((d : ℝ) * ((k / d : ℕ) : ℝ))) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 0 < k := (Finset.mem_Icc.mp hk).1
      rw [← sum_divisors_sqfreeWeight k hk1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdk : (d : ℝ) * ((k / d : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      rw [hdk]
    rw [hstep1, sum_Icc_divisors_swap (X / q)
      (fun d m => sqfreeWeight d * ((X : ℝ) - (q : ℝ) * ((d : ℝ) * (m : ℝ)))),
      Finset.mul_sum]
    have hstep2 : ∑ d ∈ Finset.Icc 1 (X / q),
          2 * (∑ m ∈ Finset.Icc 1 ((X / q) / d),
            sqfreeWeight d * ((X : ℝ) - (q : ℝ) * ((d : ℝ) * (m : ℝ)))) =
        ∑ d ∈ Finset.Icc 1 (X / q),
          ((X : ℝ) ^ 2 * ((sqfreeWeight d / (d : ℝ)) * (1 / (q : ℝ))) -
           (X : ℝ) * sqfreeWeight d +
           (q : ℝ) * ((d : ℝ) * sqfreeWeight d *
             Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
             (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ)))))) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hfloor : (X / q) / d = ⌊((X : ℝ) / (d : ℝ)) / (q : ℝ)⌋₊ := by
        rw [div_div, natFloor_div_mul X d q hd1 hq1, Nat.div_div_eq_div_mul, mul_comm q d]
      have hfac : ∑ m ∈ Finset.Icc 1 ((X / q) / d),
            sqfreeWeight d * ((X : ℝ) - (q : ℝ) * ((d : ℝ) * (m : ℝ))) =
          (sqfreeWeight d * (d : ℝ)) *
            ∑ m ∈ Finset.Icc 1 ⌊((X : ℝ) / (d : ℝ)) / (q : ℝ)⌋₊,
              ((X : ℝ) / (d : ℝ) - (q : ℝ) * (m : ℝ)) := by
        rw [hfloor, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        field_simp [hd0.ne']
      rw [hfac, show 2 * (sqfreeWeight d * (d : ℝ) *
            ∑ m ∈ Finset.Icc 1 ⌊((X : ℝ) / (d : ℝ)) / (q : ℝ)⌋₊,
              ((X : ℝ) / (d : ℝ) - (q : ℝ) * (m : ℝ))) =
          sqfreeWeight d * (d : ℝ) *
            (2 * ∑ m ∈ Finset.Icc 1 ⌊((X : ℝ) / (d : ℝ)) / (q : ℝ)⌋₊,
              ((X : ℝ) / (d : ℝ) - (q : ℝ) * (m : ℝ))) by ring,
        two_mul_sum_sub_eq_frac ((X : ℝ) / (d : ℝ)) q hq1 (div_nonneg (Nat.cast_nonneg X) hd0.le),
        div_div]
      field_simp [hd0.ne', hq0.ne']
    rw [hstep2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have houter : 2 * (∑ q ∈ Finset.Icc 1 U, ∑ k ∈ Finset.Icc 1 (X / q),
        ((k : ℝ) / (k.totient : ℝ)) * ((X : ℝ) - (q : ℝ) * (k : ℝ))) =
      (X : ℝ) ^ 2 * (∑ q ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (X / q),
        (sqfreeWeight d / (d : ℝ)) * (1 / (q : ℝ))) +
      T2 X U + T3 X U := by
    rw [Finset.mul_sum]
    have hcongr := Finset.sum_congr rfl hinner
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold T2 T3
    ring
  have hswap : ∑ q ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (X / q),
        (sqfreeWeight d / (d : ℝ)) * (1 / (q : ℝ)) =
      ∑ d ∈ Finset.Icc 1 X, (sqfreeWeight d / (d : ℝ)) * (harmonic (min U (X / d)) : ℝ) := by
    rw [sum_Icc_div_swap X U (fun q d => (sqfreeWeight d / (d : ℝ)) * (1 / (q : ℝ)))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun q _ => by rw [one_div]
  have htot : ∑ q ∈ Finset.Icc 1 U, (1 : ℝ) / (q.totient : ℝ) =
      ∑ d ∈ Finset.Icc 1 X, (sqfreeWeight d / (d : ℝ)) * (harmonic (U / d) : ℝ) := by
    rw [sum_inv_totient_eq_harmonic U]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hUX) fun d hdX hdU => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdX).1
    have hUd : U < d := by
      by_contra hle
      exact hdU (Finset.mem_Icc.mpr ⟨hd1, by omega⟩)
    rw [Nat.div_eq_of_lt hUd]
    simp [harmonic]
  unfold F_main T1
  rw [houter, hswap, htot]
  have hdiff : ∑ d ∈ Finset.Icc 1 X,
        (sqfreeWeight d / (d : ℝ)) * ((harmonic (min U (X / d)) : ℝ) - (harmonic (U / d) : ℝ)) =
      (∑ d ∈ Finset.Icc 1 X, (sqfreeWeight d / (d : ℝ)) * (harmonic (min U (X / d)) : ℝ)) -
      (∑ d ∈ Finset.Icc 1 X, (sqfreeWeight d / (d : ℝ)) * (harmonic (U / d) : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hdiff]
  ring

/-! ### Section 3: Asymptotic for `T1` -/

private lemma T1_range1_err (X U : ℕ) (hU : 1 ≤ U) (hUX : U ≤ X) (hXU2 : (X : ℝ) ≤ (U : ℝ) ^ 2) :
    let M := X / U
    |(∑ d ∈ Finset.Icc 1 M, (sqfreeWeight d / (d : ℝ)) *
        ((harmonic (min U (X / d)) : ℝ) - (harmonic (U / d) : ℝ))) -
      (∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ))| ≤
      20 * (1 + Real.log (X : ℝ)) / (U : ℝ) := by
  intro M
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hM1 : 1 ≤ M := Nat.div_pos hUX hU
  have hMU : M ≤ U := by
    have hXle : X ≤ U * U := by
      have : (X : ℝ) ≤ ((U * U : ℕ) : ℝ) := by push_cast; linarith [sq (U : ℝ)]
      exact_mod_cast this
    exact Nat.div_le_of_le_mul hXle
  have hMX : M ≤ X := le_trans hMU hUX
  have hrew : (∑ d ∈ Finset.Icc 1 M, (sqfreeWeight d / (d : ℝ)) *
        ((harmonic (min U (X / d)) : ℝ) - (harmonic (U / d) : ℝ))) -
      (∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ)) =
      ∑ d ∈ Finset.Icc 1 M, (sqfreeWeight d / (d : ℝ)) *
        ((harmonic U : ℝ) - (harmonic (U / d) : ℝ) - Real.log (d : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
    have hmul : d * U ≤ X := (Nat.le_div_iff_mul_le hU).mp hdM
    have hUle : U ≤ X / d := (Nat.le_div_iff_mul_le hd1).mpr (by rwa [mul_comm])
    rw [min_eq_left hUle]
    ring
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ Finset.Icc 1 M,
        |(sqfreeWeight d / (d : ℝ)) *
          ((harmonic U : ℝ) - (harmonic (U / d) : ℝ) - Real.log (d : ℝ))|
      ≤ ∑ d ∈ Finset.Icc 1 M, (5 / (U : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hdU : d ≤ U := le_trans hdM hMU
        have h1 := harmonic_sub_log_asymp U hU
        have h2 := harmonic_div_sub_log_bound U d hd1 hdU
        have h1U : 1 / (U : ℝ) ≤ (d : ℝ) / (U : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hd1) hU0.le
        have hlog : Real.log ((U : ℝ) / (d : ℝ)) = Real.log (U : ℝ) - Real.log (d : ℝ) :=
          Real.log_div hU0.ne' hd0.ne'
        have hdiff : |(harmonic U : ℝ) - (harmonic (U / d) : ℝ) - Real.log (d : ℝ)| ≤
            5 * (d : ℝ) / (U : ℝ) := by
          have hid : (harmonic U : ℝ) - (harmonic (U / d) : ℝ) - Real.log (d : ℝ) =
              ((harmonic U : ℝ) - (Real.log (U : ℝ) + eulerGammaConst)) -
              ((harmonic (U / d) : ℝ) - (Real.log ((U : ℝ) / (d : ℝ)) + eulerGammaConst)) := by
            rw [hlog]; ring
          rw [hid]
          have htri := abs_sub
            ((harmonic U : ℝ) - (Real.log (U : ℝ) + eulerGammaConst))
            ((harmonic (U / d) : ℝ) - (Real.log ((U : ℝ) / (d : ℝ)) + eulerGammaConst))
          have h5 : (d : ℝ) / (U : ℝ) + 4 * (d : ℝ) / (U : ℝ) = 5 * (d : ℝ) / (U : ℝ) := by ring
          linarith
        rw [abs_mul, abs_of_nonneg (div_nonneg (sqfreeWeight_nonneg d) hd0.le)]
        calc (sqfreeWeight d / (d : ℝ)) *
              |(harmonic U : ℝ) - (harmonic (U / d) : ℝ) - Real.log (d : ℝ)|
            ≤ (sqfreeWeight d / (d : ℝ)) * (5 * (d : ℝ) / (U : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiff (div_nonneg (sqfreeWeight_nonneg d) hd0.le)
          _ = (5 / (U : ℝ)) * sqfreeWeight d := by field_simp [hd0.ne', hU0.ne']
          _ ≤ (5 / (U : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) :=
              mul_le_mul_of_nonneg_left (sqfreeWeight_le_inv_totient d) (by positivity)
    _ = (5 / (U : ℝ)) * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d.totient : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (5 / (U : ℝ)) * (4 * (1 + Real.log (M : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_inv_totient_le_four_log M hM1) (by positivity)
    _ ≤ (5 / (U : ℝ)) * (4 * (1 + Real.log (X : ℝ))) := by
        have hlogMX : Real.log (M : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast hM1) (by exact_mod_cast hMX)
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 20 * (1 + Real.log (X : ℝ)) / (U : ℝ) := by ring

private lemma T1_range2_err (X U : ℕ) (hU : 1 ≤ U) (hUX : U ≤ X) :
    let M := X / U
    |(∑ d ∈ Finset.Ioc M U, (sqfreeWeight d / (d : ℝ)) *
        ((harmonic (min U (X / d)) : ℝ) - (harmonic (U / d) : ℝ))) -
      Real.log ((X : ℝ) / (U : ℝ)) * (∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ))| ≤
      32 * (1 + Real.log (X : ℝ)) / (U : ℝ) := by
  intro M
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (le_trans hU hUX)
  have hrew : (∑ d ∈ Finset.Ioc M U, (sqfreeWeight d / (d : ℝ)) *
        ((harmonic (min U (X / d)) : ℝ) - (harmonic (U / d) : ℝ))) -
      Real.log ((X : ℝ) / (U : ℝ)) * (∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ)) =
      ∑ d ∈ Finset.Ioc M U, (sqfreeWeight d / (d : ℝ)) *
        ((harmonic (X / d) : ℝ) - (harmonic (U / d) : ℝ) - Real.log ((X : ℝ) / (U : ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hMd, _⟩ := Finset.mem_Ioc.mp hd
    have hd1 : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hMd)
    have hlt : X / d ≤ U := by
      by_contra hgt
      have hUle : U ≤ X / d := by omega
      have hmul : U * d ≤ X := (Nat.le_div_iff_mul_le hd1).mp hUle
      have hdleM : d ≤ M := (Nat.le_div_iff_mul_le hU).mpr (by rwa [mul_comm])
      omega
    rw [min_eq_right hlt]
    ring
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ Finset.Ioc M U,
        |(sqfreeWeight d / (d : ℝ)) *
          ((harmonic (X / d) : ℝ) - (harmonic (U / d) : ℝ) - Real.log ((X : ℝ) / (U : ℝ)))|
      ≤ ∑ d ∈ Finset.Ioc M U, (8 / (U : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        obtain ⟨hMd, hdU⟩ := Finset.mem_Ioc.mp hd
        have hd1 : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hMd)
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have h1 := harmonic_div_sub_log_bound X d hd1 (le_trans hdU hUX)
        have h2 := harmonic_div_sub_log_bound U d hd1 hdU
        have h1U : 4 * (d : ℝ) / (X : ℝ) ≤ 4 * (d : ℝ) / (U : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hU0 (by exact_mod_cast hUX)
        have hlog : Real.log ((X : ℝ) / (U : ℝ)) =
            Real.log ((X : ℝ) / (d : ℝ)) - Real.log ((U : ℝ) / (d : ℝ)) := by
          rw [Real.log_div hX0.ne' hU0.ne', Real.log_div hX0.ne' hd0.ne',
            Real.log_div hU0.ne' hd0.ne']
          ring
        have hdiff : |(harmonic (X / d) : ℝ) - (harmonic (U / d) : ℝ) -
            Real.log ((X : ℝ) / (U : ℝ))| ≤ 8 * (d : ℝ) / (U : ℝ) := by
          have hid : (harmonic (X / d) : ℝ) - (harmonic (U / d) : ℝ) -
              Real.log ((X : ℝ) / (U : ℝ)) =
              ((harmonic (X / d) : ℝ) - (Real.log ((X : ℝ) / (d : ℝ)) + eulerGammaConst)) -
              ((harmonic (U / d) : ℝ) - (Real.log ((U : ℝ) / (d : ℝ)) + eulerGammaConst)) := by
            rw [hlog]; ring
          rw [hid]
          have htri := abs_sub
            ((harmonic (X / d) : ℝ) - (Real.log ((X : ℝ) / (d : ℝ)) + eulerGammaConst))
            ((harmonic (U / d) : ℝ) - (Real.log ((U : ℝ) / (d : ℝ)) + eulerGammaConst))
          have h8 : 4 * (d : ℝ) / (U : ℝ) + 4 * (d : ℝ) / (U : ℝ) = 8 * (d : ℝ) / (U : ℝ) := by ring
          linarith
        rw [abs_mul, abs_of_nonneg (div_nonneg (sqfreeWeight_nonneg d) hd0.le)]
        calc (sqfreeWeight d / (d : ℝ)) *
              |(harmonic (X / d) : ℝ) - (harmonic (U / d) : ℝ) - Real.log ((X : ℝ) / (U : ℝ))|
            ≤ (sqfreeWeight d / (d : ℝ)) * (8 * (d : ℝ) / (U : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiff (div_nonneg (sqfreeWeight_nonneg d) hd0.le)
          _ = (8 / (U : ℝ)) * sqfreeWeight d := by field_simp [hd0.ne', hU0.ne']
          _ ≤ (8 / (U : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) :=
              mul_le_mul_of_nonneg_left (sqfreeWeight_le_inv_totient d) (by positivity)
    _ ≤ ∑ d ∈ Finset.Icc 1 U, (8 / (U : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro d hd
        obtain ⟨hMd, hdU⟩ := Finset.mem_Ioc.mp hd
        exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hMd), hdU⟩
    _ = (8 / (U : ℝ)) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d.totient : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (8 / (U : ℝ)) * (4 * (1 + Real.log (U : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_inv_totient_le_four_log U hU) (by positivity)
    _ ≤ (8 / (U : ℝ)) * (4 * (1 + Real.log (X : ℝ))) := by
        have hlogUX : Real.log (U : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log hU0 (by exact_mod_cast hUX)
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 32 * (1 + Real.log (X : ℝ)) / (U : ℝ) := by ring

private lemma T1_range3_err (X U : ℕ) (hU : 1 ≤ U) (hUX : U ≤ X) :
    |∑ d ∈ Finset.Ioc U X, (sqfreeWeight d / (d : ℝ)) *
        ((harmonic (min U (X / d)) : ℝ) - (harmonic (U / d) : ℝ))| ≤
      16 * (1 + Real.log (X : ℝ)) / (U : ℝ) := by
  have hlogX : 0 ≤ 1 + Real.log (X : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast (le_trans hU hUX) : (1 : ℝ) ≤ (X : ℝ))
    linarith
  have hterm : ∀ d ∈ Finset.Ioc U X,
      |(sqfreeWeight d / (d : ℝ)) *
        ((harmonic (min U (X / d)) : ℝ) - (harmonic (U / d) : ℝ))| ≤
      (sqfreeWeight d / (d : ℝ)) * (1 + Real.log (X : ℝ)) := by
    intro d hd
    have hUd : U < d := (Finset.mem_Ioc.mp hd).1
    rw [Nat.div_eq_of_lt hUd]
    simp only [harmonic_zero, Rat.cast_zero, sub_zero]
    rw [abs_mul, abs_of_nonneg (div_nonneg (sqfreeWeight_nonneg d) (Nat.cast_nonneg d)),
      abs_of_nonneg (real_harmonic_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sqfreeWeight_nonneg d) (Nat.cast_nonneg d))
    have hleX : min U (X / d) ≤ X := le_trans (min_le_left _ _) hUX
    exact (real_harmonic_mono hleX).trans (harmonic_le_one_add_log X)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ Finset.Ioc U X,
        |(sqfreeWeight d / (d : ℝ)) *
          ((harmonic (min U (X / d)) : ℝ) - (harmonic (U / d) : ℝ))|
      ≤ ∑ d ∈ Finset.Ioc U X, (sqfreeWeight d / (d : ℝ)) * (1 + Real.log (X : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (∑ d ∈ Finset.Ioc U X, sqfreeWeight d / (d : ℝ)) * (1 + Real.log (X : ℝ)) := by
        rw [← Finset.sum_mul]
    _ ≤ (16 / (U : ℝ)) * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_sqfreeWeight_div_tail U X hU) hlogX
    _ = 16 * (1 + Real.log (X : ℝ)) / (U : ℝ) := by ring

private lemma T1_main_diff_bound (X U : ℕ) (hU : 1 ≤ U) (hUX : U ≤ X) :
    let M := X / U
    |(X : ℝ) ^ 2 * (sqfreeLogConst - (Real.log (M : ℝ) + 1) / (M : ℝ)) +
      (X : ℝ) ^ 2 * Real.log ((X : ℝ) / (U : ℝ)) * (1 / (M : ℝ) - 1 / (U : ℝ)) -
      ((X : ℝ) ^ 2 * sqfreeLogConst - (U : ℝ) * (X : ℝ))| ≤
      6 * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) +
      (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (U : ℝ) := by
  intro M
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (le_trans hU hUX)
  have hM1 : 1 ≤ M := Nat.div_pos hUX hU
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hinvM : 1 / (M : ℝ) ≤ 2 * (U : ℝ) / (X : ℝ) := (div_cast_sub_le X U hU hUX).2
  have hsqU := sq_le_rpow_five_fourths X U hU hUX
  have hident : (X : ℝ) ^ 2 * (sqfreeLogConst - (Real.log (M : ℝ) + 1) / (M : ℝ)) +
      (X : ℝ) ^ 2 * Real.log ((X : ℝ) / (U : ℝ)) * (1 / (M : ℝ) - 1 / (U : ℝ)) -
      ((X : ℝ) ^ 2 * sqfreeLogConst - (U : ℝ) * (X : ℝ)) =
      ((U : ℝ) * (X : ℝ) - (X : ℝ) ^ 2 / (M : ℝ)) +
      (X : ℝ) ^ 2 * (Real.log ((X : ℝ) / (U : ℝ)) - Real.log (M : ℝ)) / (M : ℝ) -
      (X : ℝ) ^ 2 * Real.log ((X : ℝ) / (U : ℝ)) / (U : ℝ) := by ring
  rw [hident]
  have hp1 : |(U : ℝ) * (X : ℝ) - (X : ℝ) ^ 2 / (M : ℝ)| ≤ 2 * (U : ℝ) ^ 2 := by
    have hdiv := Nat.div_add_mod X U
    have hmod : Nat.mod X U < U := Nat.mod_lt X hU
    have hcast : (U : ℝ) * (M : ℝ) + ((Nat.mod X U : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast hdiv
    have hmodR : ((Nat.mod X U : ℕ) : ℝ) < (U : ℝ) := by exact_mod_cast hmod
    have hrew : (U : ℝ) * (X : ℝ) - (X : ℝ) ^ 2 / (M : ℝ) =
        -((X : ℝ) * ((Nat.mod X U : ℕ) : ℝ) * (1 / (M : ℝ))) := by
      field_simp [hM0.ne']
      nlinarith only [hcast]
    rw [hrew, abs_neg, abs_of_nonneg (by positivity)]
    calc (X : ℝ) * ((Nat.mod X U : ℕ) : ℝ) * (1 / (M : ℝ))
        ≤ (X : ℝ) * (U : ℝ) * (2 * (U : ℝ) / (X : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmodR.le hX0.le) hinvM (by positivity) (by positivity)
      _ = 2 * (U : ℝ) ^ 2 := by field_simp [hX0.ne']
  have hp2 : |(X : ℝ) ^ 2 * (Real.log ((X : ℝ) / (U : ℝ)) - Real.log (M : ℝ)) / (M : ℝ)| ≤
      4 * (U : ℝ) ^ 2 := by
    have hlog := log_div_sub_log_natDiv_bound X U hU hUX
    rw [abs_of_nonneg (by have := hlog.1; positivity)]
    calc (X : ℝ) ^ 2 * (Real.log ((X : ℝ) / (U : ℝ)) - Real.log (M : ℝ)) / (M : ℝ)
        = (X : ℝ) ^ 2 * (Real.log ((X : ℝ) / (U : ℝ)) - Real.log (M : ℝ)) * (1 / (M : ℝ)) := by ring
      _ ≤ (X : ℝ) ^ 2 * (2 * (U : ℝ) / (X : ℝ)) * (2 * (U : ℝ) / (X : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog.2 (sq_nonneg _)) hinvM
            (by positivity) (by positivity)
      _ = 4 * (U : ℝ) ^ 2 := by field_simp [hX0.ne']; ring
  have hp3 : |(X : ℝ) ^ 2 * Real.log ((X : ℝ) / (U : ℝ)) / (U : ℝ)| ≤
      (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (U : ℝ) := by
    have hlog1 : 0 ≤ Real.log ((X : ℝ) / (U : ℝ)) :=
      Real.log_nonneg ((one_le_div hU0).mpr (by exact_mod_cast hUX))
    have hlog2 : Real.log ((X : ℝ) / (U : ℝ)) ≤ 1 + Real.log (X : ℝ) := by
      have hdiv_le : (X : ℝ) / (U : ℝ) ≤ (X : ℝ) := div_le_self hX0.le (by exact_mod_cast hU)
      have := Real.log_le_log (div_pos hX0 hU0) hdiv_le
      linarith
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2 (sq_nonneg _)) hU0.le
  have htr1 := abs_sub
    (((U : ℝ) * (X : ℝ) - (X : ℝ) ^ 2 / (M : ℝ)) +
      (X : ℝ) ^ 2 * (Real.log ((X : ℝ) / (U : ℝ)) - Real.log (M : ℝ)) / (M : ℝ))
    ((X : ℝ) ^ 2 * Real.log ((X : ℝ) / (U : ℝ)) / (U : ℝ))
  have htr2 := abs_add_le
    ((U : ℝ) * (X : ℝ) - (X : ℝ) ^ 2 / (M : ℝ))
    ((X : ℝ) ^ 2 * (Real.log ((X : ℝ) / (U : ℝ)) - Real.log (M : ℝ)) / (M : ℝ))
  linarith

private theorem T1_asymp :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (X U : ℕ), 4 ≤ X → (X : ℝ) ≤ (U : ℝ) ^ 2 → U ≤ X →
        |T1 X U - ((X : ℝ) ^ 2 * sqfreeLogConst - (U : ℝ) * (X : ℝ))| ≤
          C₁ * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) +
                (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (U : ℝ)) := by
  obtain ⟨C_log, hC_log_pos, hC_log⟩ := sum_sqfreeWeight_log_div_asymp
  obtain ⟨C_tail, hC_tail_pos, hC_tail⟩ := sum_sqfreeWeight_div_tail_asymp
  refine ⟨80 * C_log + 80 * C_tail + 75, by linarith, fun X U hX4 hXU2 hUX => ?_⟩
  have hU1 : 1 ≤ U := by
    by_contra hU0
    have hUe : U = 0 := by omega
    subst hUe
    have hX4R : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    norm_num at hXU2
    linarith
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU1
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (le_trans hU1 hUX)
  set M : ℕ := X / U
  have hM1 : 1 ≤ M := Nat.div_pos hUX hU1
  have hMU : M ≤ U := by
    have hXle : X ≤ U * U := by
      have : (X : ℝ) ≤ ((U * U : ℕ) : ℝ) := by push_cast; linarith [sq (U : ℝ)]
      exact_mod_cast this
    exact Nat.div_le_of_le_mul hXle
  let g : ℕ → ℝ := fun d =>
    (sqfreeWeight d / (d : ℝ)) * ((harmonic (min U (X / d)) : ℝ) - (harmonic (U / d) : ℝ))
  have hsplit : T1 X U =
      (X : ℝ) ^ 2 * (∑ d ∈ Finset.Icc 1 M, g d) +
      (X : ℝ) ^ 2 * (∑ d ∈ Finset.Ioc M U, g d) +
      (X : ℝ) ^ 2 * (∑ d ∈ Finset.Ioc U X, g d) := by
    unfold T1
    rw [sum_Icc_split U X hUX g, sum_Icc_split M U hMU g]
    ring
  have h1a := T1_range1_err X U hU1 hUX hXU2
  have h1b := hC_log M hM1
  have h2a := T1_range2_err X U hU1 hUX
  have h2b := hC_tail M U hM1 hMU
  have h3 := T1_range3_err X U hU1 hUX
  have hmain := T1_main_diff_bound X U hU1 hUX
  have hlogM_le : 1 + Real.log (M : ℝ) ≤ 1 + Real.log ((X : ℝ) / (U : ℝ)) := by
    have hle : (M : ℝ) ≤ (X : ℝ) / (U : ℝ) := Nat.cast_div_le
    linarith [Real.log_le_log (by exact_mod_cast hM1) hle]
  have hlogXU_nonneg : 0 ≤ Real.log ((X : ℝ) / (U : ℝ)) :=
    Real.log_nonneg ((one_le_div hU0).mpr (by exact_mod_cast hUX))
  have hrpow := sq_mul_inv_div_rpow_four_thirds_le X U hU1 hUX
  have hE1b : (X : ℝ) ^ 2 * (C_log * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ))) ≤
      80 * C_log * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
    have hnn : 0 ≤ C_log * ((X : ℝ) ^ 2 * (M : ℝ) ^ (-(4 : ℝ) / 3)) := by positivity
    calc (X : ℝ) ^ 2 * (C_log * (M : ℝ) ^ (-(4 : ℝ) / 3) * (1 + Real.log (M : ℝ)))
        = C_log * ((X : ℝ) ^ 2 * (M : ℝ) ^ (-(4 : ℝ) / 3)) * (1 + Real.log (M : ℝ)) := by ring
      _ ≤ C_log * ((X : ℝ) ^ 2 * (M : ℝ) ^ (-(4 : ℝ) / 3)) *
            (1 + Real.log ((X : ℝ) / (U : ℝ))) := mul_le_mul_of_nonneg_left hlogM_le hnn
      _ = C_log * ((X : ℝ) ^ 2 * (M : ℝ) ^ (-(4 : ℝ) / 3) *
            (1 + Real.log ((X : ℝ) / (U : ℝ)))) := by ring
      _ ≤ C_log * (80 * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left hrpow hC_log_pos.le
      _ = 80 * C_log * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by ring
  have hE2b : (X : ℝ) ^ 2 * (Real.log ((X : ℝ) / (U : ℝ)) * (C_tail * (M : ℝ) ^ (-(4 : ℝ) / 3))) ≤
      80 * C_tail * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
    have hnn : 0 ≤ C_tail * ((X : ℝ) ^ 2 * (M : ℝ) ^ (-(4 : ℝ) / 3)) := by positivity
    calc (X : ℝ) ^ 2 * (Real.log ((X : ℝ) / (U : ℝ)) * (C_tail * (M : ℝ) ^ (-(4 : ℝ) / 3)))
        = C_tail * ((X : ℝ) ^ 2 * (M : ℝ) ^ (-(4 : ℝ) / 3)) *
            Real.log ((X : ℝ) / (U : ℝ)) := by ring
      _ ≤ C_tail * ((X : ℝ) ^ 2 * (M : ℝ) ^ (-(4 : ℝ) / 3)) *
            (1 + Real.log ((X : ℝ) / (U : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = C_tail * ((X : ℝ) ^ 2 * (M : ℝ) ^ (-(4 : ℝ) / 3) *
            (1 + Real.log ((X : ℝ) / (U : ℝ)))) := by ring
      _ ≤ C_tail * (80 * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left hrpow hC_tail_pos.le
      _ = 80 * C_tail * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by ring
  have hdecomp : T1 X U - ((X : ℝ) ^ 2 * sqfreeLogConst - (U : ℝ) * (X : ℝ)) =
      (X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, g d) -
        (∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ))) +
      (X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ)) -
        (sqfreeLogConst - (Real.log (M : ℝ) + 1) / (M : ℝ))) +
      (X : ℝ) ^ 2 * ((∑ d ∈ Finset.Ioc M U, g d) -
        Real.log ((X : ℝ) / (U : ℝ)) * (∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ))) +
      (X : ℝ) ^ 2 * (Real.log ((X : ℝ) / (U : ℝ)) *
        ((∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ)) - (1 / (M : ℝ) - 1 / (U : ℝ)))) +
      (X : ℝ) ^ 2 * (∑ d ∈ Finset.Ioc U X, g d) +
      ((X : ℝ) ^ 2 * (sqfreeLogConst - (Real.log (M : ℝ) + 1) / (M : ℝ)) +
        (X : ℝ) ^ 2 * Real.log ((X : ℝ) / (U : ℝ)) * (1 / (M : ℝ) - 1 / (U : ℝ)) -
        ((X : ℝ) ^ 2 * sqfreeLogConst - (U : ℝ) * (X : ℝ))) := by
    rw [hsplit]; ring
  rw [hdecomp]
  have h1a' : |(X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, g d) -
        (∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ)))| ≤
      20 * ((X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (U : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (X : ℝ) ^ 2 * |(∑ d ∈ Finset.Icc 1 M, g d) -
          (∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ))|
        ≤ (X : ℝ) ^ 2 * (20 * (1 + Real.log (X : ℝ)) / (U : ℝ)) :=
          mul_le_mul_of_nonneg_left h1a (sq_nonneg _)
      _ = 20 * ((X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (U : ℝ)) := by ring
  have h1b' : |(X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ)) -
        (sqfreeLogConst - (Real.log (M : ℝ) + 1) / (M : ℝ)))| ≤
      80 * C_log * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left h1b (sq_nonneg _)).trans hE1b
  have h2a' : |(X : ℝ) ^ 2 * ((∑ d ∈ Finset.Ioc M U, g d) -
        Real.log ((X : ℝ) / (U : ℝ)) * (∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ)))| ≤
      32 * ((X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (U : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (X : ℝ) ^ 2 * |(∑ d ∈ Finset.Ioc M U, g d) -
          Real.log ((X : ℝ) / (U : ℝ)) * (∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ))|
        ≤ (X : ℝ) ^ 2 * (32 * (1 + Real.log (X : ℝ)) / (U : ℝ)) :=
          mul_le_mul_of_nonneg_left h2a (sq_nonneg _)
      _ = 32 * ((X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (U : ℝ)) := by ring
  have h2b' : |(X : ℝ) ^ 2 * (Real.log ((X : ℝ) / (U : ℝ)) *
        ((∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ)) - (1 / (M : ℝ) - 1 / (U : ℝ))))| ≤
      80 * C_tail * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg hlogXU_nonneg]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2b hlogXU_nonneg) (sq_nonneg _)).trans hE2b
  have h3' : |(X : ℝ) ^ 2 * (∑ d ∈ Finset.Ioc U X, g d)| ≤
      16 * ((X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (U : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (X : ℝ) ^ 2 * |∑ d ∈ Finset.Ioc U X, g d|
        ≤ (X : ℝ) ^ 2 * (16 * (1 + Real.log (X : ℝ)) / (U : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = 16 * ((X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (U : ℝ)) := by ring
  have ht1 := abs_add_le
    ((X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, g d) -
      (∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ))) +
    (X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ)) -
      (sqfreeLogConst - (Real.log (M : ℝ) + 1) / (M : ℝ))) +
    (X : ℝ) ^ 2 * ((∑ d ∈ Finset.Ioc M U, g d) -
      Real.log ((X : ℝ) / (U : ℝ)) * (∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ))) +
    (X : ℝ) ^ 2 * (Real.log ((X : ℝ) / (U : ℝ)) *
      ((∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ)) - (1 / (M : ℝ) - 1 / (U : ℝ)))) +
    (X : ℝ) ^ 2 * (∑ d ∈ Finset.Ioc U X, g d))
    ((X : ℝ) ^ 2 * (sqfreeLogConst - (Real.log (M : ℝ) + 1) / (M : ℝ)) +
      (X : ℝ) ^ 2 * Real.log ((X : ℝ) / (U : ℝ)) * (1 / (M : ℝ) - 1 / (U : ℝ)) -
      ((X : ℝ) ^ 2 * sqfreeLogConst - (U : ℝ) * (X : ℝ)))
  have ht2 := abs_add_le
    ((X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, g d) -
      (∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ))) +
    (X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ)) -
      (sqfreeLogConst - (Real.log (M : ℝ) + 1) / (M : ℝ))) +
    (X : ℝ) ^ 2 * ((∑ d ∈ Finset.Ioc M U, g d) -
      Real.log ((X : ℝ) / (U : ℝ)) * (∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ))) +
    (X : ℝ) ^ 2 * (Real.log ((X : ℝ) / (U : ℝ)) *
      ((∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ)) - (1 / (M : ℝ) - 1 / (U : ℝ)))))
    ((X : ℝ) ^ 2 * (∑ d ∈ Finset.Ioc U X, g d))
  have ht3 := abs_add_le
    ((X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, g d) -
      (∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ))) +
    (X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ)) -
      (sqfreeLogConst - (Real.log (M : ℝ) + 1) / (M : ℝ))) +
    (X : ℝ) ^ 2 * ((∑ d ∈ Finset.Ioc M U, g d) -
      Real.log ((X : ℝ) / (U : ℝ)) * (∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ))))
    ((X : ℝ) ^ 2 * (Real.log ((X : ℝ) / (U : ℝ)) *
      ((∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ)) - (1 / (M : ℝ) - 1 / (U : ℝ)))))
  have ht4 := abs_add_le
    ((X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, g d) -
      (∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ))) +
    (X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ)) -
      (sqfreeLogConst - (Real.log (M : ℝ) + 1) / (M : ℝ))))
    ((X : ℝ) ^ 2 * ((∑ d ∈ Finset.Ioc M U, g d) -
      Real.log ((X : ℝ) / (U : ℝ)) * (∑ d ∈ Finset.Ioc M U, sqfreeWeight d / (d : ℝ))))
  have ht5 := abs_add_le
    ((X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, g d) -
      (∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ))))
    ((X : ℝ) ^ 2 * ((∑ d ∈ Finset.Icc 1 M, sqfreeWeight d * Real.log (d : ℝ) / (d : ℝ)) -
      (sqfreeLogConst - (Real.log (M : ℝ) + 1) / (M : ℝ))))
  have hlogX_nn : 0 ≤ (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (U : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast (le_trans hU1 hUX) : (1 : ℝ) ≤ (X : ℝ))
    positivity
  have hUX_nn : 0 ≤ (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  nlinarith

/-! ### Section 4: Asymptotic for `T2` -/

private theorem T2_asymp :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (X U : ℕ), 4 ≤ X → 1 ≤ U → U ≤ X →
        |T2 X U - (-(U : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (U : ℝ)) -
          (1 + sqfreeConst) * (U : ℝ) * (X : ℝ))| ≤
          C₂ * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) +
                (X : ℝ) * (1 + Real.log (X : ℝ))) := by
  obtain ⟨C_s, hC_s_pos, hC_s⟩ := sum_sqfreeWeight_asymp
  refine ⟨2 * C_s + 3, by linarith, fun X U _hX4 hU hUX => ?_⟩
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (le_trans hU hUX)
  have hlogX_nn : 0 ≤ 1 + Real.log (X : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast (le_trans hU hUX) : (1 : ℝ) ≤ (X : ℝ))
    linarith
  have hmain_rew : ∑ m ∈ Finset.Icc 1 U, (Real.log ((X : ℝ) / (m : ℝ)) + sqfreeConst) =
      (U : ℝ) * Real.log ((X : ℝ) / (U : ℝ)) + (U : ℝ) * sqfreeConst +
      ∑ m ∈ Finset.Icc 1 U, Real.log ((U : ℝ) / (m : ℝ)) := by
    have hcongr : ∑ m ∈ Finset.Icc 1 U, (Real.log ((X : ℝ) / (m : ℝ)) + sqfreeConst) =
        ∑ m ∈ Finset.Icc 1 U,
          ((Real.log ((X : ℝ) / (U : ℝ)) + sqfreeConst) + Real.log ((U : ℝ) / (m : ℝ))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [Real.log_div hX0.ne' hm0.ne', Real.log_div hX0.ne' hU0.ne', Real.log_div hU0.ne' hm0.ne']
      ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    ring
  let Ea : ℝ := ∑ m ∈ Finset.Icc 1 U,
    ((∑ d ∈ Finset.Icc 1 (X / m), sqfreeWeight d) -
      (Real.log ((X / m : ℕ) : ℝ) + sqfreeConst))
  let Eb : ℝ := ∑ m ∈ Finset.Icc 1 U,
    (Real.log ((X / m : ℕ) : ℝ) - Real.log ((X : ℝ) / (m : ℝ)))
  let Ec : ℝ := (∑ m ∈ Finset.Icc 1 U, Real.log ((U : ℝ) / (m : ℝ))) - (U : ℝ)
  have hdecomp : T2 X U - (-(U : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (U : ℝ)) -
        (1 + sqfreeConst) * (U : ℝ) * (X : ℝ)) =
      -(X : ℝ) * (Ea + Eb + Ec) := by
    unfold T2
    dsimp only [Ea, Eb, Ec]
    have hsum_ab : (∑ m ∈ Finset.Icc 1 U,
        ((∑ d ∈ Finset.Icc 1 (X / m), sqfreeWeight d) -
          (Real.log ((X / m : ℕ) : ℝ) + sqfreeConst))) +
      (∑ m ∈ Finset.Icc 1 U, (Real.log ((X / m : ℕ) : ℝ) - Real.log ((X : ℝ) / (m : ℝ)))) =
      (∑ m ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (X / m), sqfreeWeight d) -
      (∑ m ∈ Finset.Icc 1 U, (Real.log ((X : ℝ) / (m : ℝ)) + sqfreeConst)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hS : ∑ q ∈ Finset.Icc 1 U, ∑ d ∈ Finset.Icc 1 (X / q), sqfreeWeight d =
        Ea + Eb + Ec + (U : ℝ) * Real.log ((X : ℝ) / (U : ℝ)) + (1 + sqfreeConst) * (U : ℝ) := by
      dsimp only [Ea, Eb, Ec]
      linarith [hsum_ab, hmain_rew]
    rw [hS]
    ring
  have hEa : |Ea| ≤ 2 * C_s * (X : ℝ) ^ (-(1 : ℝ) / 3) * (U : ℝ) ^ ((4 : ℝ) / 3) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.Icc 1 U,
          |(∑ d ∈ Finset.Icc 1 (X / m), sqfreeWeight d) -
            (Real.log ((X / m : ℕ) : ℝ) + sqfreeConst)|
        ≤ ∑ m ∈ Finset.Icc 1 U,
            2 * C_s * (X : ℝ) ^ (-(1 : ℝ) / 3) * (m : ℝ) ^ ((1 : ℝ) / 3) := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨hm1, hmU⟩ := Finset.mem_Icc.mp hm
          have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hXm1 : 1 ≤ X / m := Nat.div_pos (le_trans hmU hUX) hm1
          refine (hC_s (X / m) hXm1).trans ?_
          have hge : (X : ℝ) / (2 * (m : ℝ)) ≤ ((X / m : ℕ) : ℝ) := by
            have h1 := (div_cast_sub_le X m hm1 (le_trans hmU hUX)).1
            rw [div_le_iff₀ (by positivity)]
            have h2 := (div_le_iff₀ hm0).mp h1
            linarith
          have hrpow1 : ((X / m : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) ≤
              ((X : ℝ) / (2 * (m : ℝ))) ^ (-(1 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hge (by norm_num)
          have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
            have h1 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            rwa [Real.rpow_one] at h1
          have hrew : ((X : ℝ) / (2 * (m : ℝ))) ^ (-(1 : ℝ) / 3) =
              (2 : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ (-(1 : ℝ) / 3) * (m : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (by positivity),
              Real.div_rpow hX0.le (by positivity), Real.mul_rpow (by norm_num) hm0.le, inv_div,
              div_eq_mul_inv, ← Real.rpow_neg hX0.le]
            ring
          rw [hrew] at hrpow1
          have hnn : 0 ≤ (X : ℝ) ^ (-(1 : ℝ) / 3) * (m : ℝ) ^ ((1 : ℝ) / 3) := by positivity
          have hrpow2 : ((X / m : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) ≤
              2 * ((X : ℝ) ^ (-(1 : ℝ) / 3) * (m : ℝ) ^ ((1 : ℝ) / 3)) :=
            hrpow1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h2pow hnn)
          have hmul := mul_le_mul_of_nonneg_left hrpow2 hC_s_pos.le
          linarith
      _ = 2 * C_s * (X : ℝ) ^ (-(1 : ℝ) / 3) * ∑ m ∈ Finset.Icc 1 U, (m : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * C_s * (X : ℝ) ^ (-(1 : ℝ) / 3) * (U : ℝ) ^ ((4 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left (sum_rpow_one_third_le U) (by positivity)
  have hEb : |Eb| ≤ 2 * (U : ℝ) ^ 2 / (X : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.Icc 1 U, |Real.log ((X / m : ℕ) : ℝ) - Real.log ((X : ℝ) / (m : ℝ))|
        ≤ ∑ m ∈ Finset.Icc 1 U, (2 / (X : ℝ)) * (m : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨hm1, hmU⟩ := Finset.mem_Icc.mp hm
          have hlog := log_div_sub_log_natDiv_bound X m hm1 (le_trans hmU hUX)
          rw [abs_sub_comm, abs_of_nonneg hlog.1]
          linarith [show 2 * (m : ℝ) / (X : ℝ) = (2 / (X : ℝ)) * (m : ℝ) by ring]
      _ = (2 / (X : ℝ)) * ∑ m ∈ Finset.Icc 1 U, (m : ℝ) := by rw [← Finset.mul_sum]
      _ = (U : ℝ) * ((U : ℝ) + 1) / (X : ℝ) := by
          rw [sum_Icc_nat_real]; field_simp [hX0.ne']
      _ ≤ 2 * (U : ℝ) ^ 2 / (X : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hX0.le
          have hU1R : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
          nlinarith
  have hEc : |Ec| ≤ 1 + Real.log (X : ℝ) := by
    have hlogUX : Real.log (U : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log hU0 (by exact_mod_cast hUX)
    exact (sum_log_div_asymp U hU).trans (by linarith)
  have hXEa : (X : ℝ) * |Ea| ≤
      2 * C_s * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
    have hXpow : (X : ℝ) * (X : ℝ) ^ (-(1 : ℝ) / 3) = (X : ℝ) ^ ((2 : ℝ) / 3) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hX0]; norm_num
    calc (X : ℝ) * |Ea|
        ≤ (X : ℝ) * (2 * C_s * (X : ℝ) ^ (-(1 : ℝ) / 3) * (U : ℝ) ^ ((4 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hEa hX0.le
      _ = 2 * C_s * ((U : ℝ) ^ ((4 : ℝ) / 3) * ((X : ℝ) * (X : ℝ) ^ (-(1 : ℝ) / 3))) := by ring
      _ = 2 * C_s * ((U : ℝ) ^ ((4 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3)) := by rw [hXpow]
      _ ≤ 2 * C_s * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (rpow_four_thirds_le X U hU hUX) (by positivity)
  have hXEb : (X : ℝ) * |Eb| ≤
      2 * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
    calc (X : ℝ) * |Eb| ≤ (X : ℝ) * (2 * (U : ℝ) ^ 2 / (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hEb hX0.le
      _ = 2 * (U : ℝ) ^ 2 := by field_simp [hX0.ne']
      _ ≤ 2 * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (sq_le_rpow_five_fourths X U hU hUX) (by norm_num)
  have hXEc : (X : ℝ) * |Ec| ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) :=
    mul_le_mul_of_nonneg_left hEc hX0.le
  rw [hdecomp, abs_mul, abs_neg, abs_of_pos hX0]
  have htr1 := abs_add_le (Ea + Eb) Ec
  have htr2 := abs_add_le Ea Eb
  have hsum_abs : (X : ℝ) * |Ea + Eb + Ec| ≤ (X : ℝ) * |Ea| + (X : ℝ) * |Eb| + (X : ℝ) * |Ec| := by
    nlinarith
  have hUX_nn : 0 ≤ (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  have hXlog_nn : 0 ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) := mul_nonneg hX0.le hlogX_nn
  nlinarith

/-! ### Section 5: Asymptotic for `T3` -/

private lemma sum_Icc_antitone_blocks (M : ℕ) (b : ℕ → ℕ)
    (hb : ∀ m, 1 ≤ m → b (m + 1) ≤ b m) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 (b 1), f d =
      (∑ d ∈ Finset.Icc 1 (b (M + 1)), f d) +
      ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Ioc (b (m + 1)) (b m), f d := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
    have hsplit := sum_Icc_split (b (k + 2)) (b (k + 1)) (hb (k + 1) (by omega)) f
    linarith

private lemma fract_block_eval (X q m d : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hd : d ∈ Finset.Ioc (X / ((m + 1) * q)) (X / (m * q))) :
    Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
        (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ)))) =
      ((X : ℝ) / ((q : ℝ) * (d : ℝ)) - (m : ℝ)) *
        ((m : ℝ) + 1 - (X : ℝ) / ((q : ℝ) * (d : ℝ))) := by
  obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Ioc.mp hd
  have hd1 : 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hd_lo)
  have hdq0 : (0 : ℝ) < (d : ℝ) * (q : ℝ) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    positivity
  have hle_m : (m : ℝ) ≤ (X : ℝ) / ((d : ℝ) * (q : ℝ)) := by
    have hmul : d * (m * q) ≤ X := (Nat.le_div_iff_mul_le (Nat.mul_pos hm hq)).mp hd_hi
    have hmulR : (m : ℝ) * ((d : ℝ) * (q : ℝ)) ≤ (X : ℝ) := by
      have : ((d * (m * q) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hmul
      push_cast at this
      linarith
    exact (le_div_iff₀ hdq0).mpr hmulR
  have hlt_m1 : (X : ℝ) / ((d : ℝ) * (q : ℝ)) < (m : ℝ) + 1 := by
    have hmul : X < d * ((m + 1) * q) :=
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.succ_pos m) hq)).mp hd_lo
    have hmulR : (X : ℝ) < ((m : ℝ) + 1) * ((d : ℝ) * (q : ℝ)) := by
      have : (X : ℝ) < ((d * ((m + 1) * q) : ℕ) : ℝ) := by exact_mod_cast hmul
      push_cast at this
      linarith
    exact (div_lt_iff₀ hdq0).mpr hmulR
  have hfl : ⌊(X : ℝ) / ((d : ℝ) * (q : ℝ))⌋ = (m : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hle_m, by exact_mod_cast hlt_m1⟩
  have hfr : Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) =
      (X : ℝ) / ((q : ℝ) * (d : ℝ)) - (m : ℝ) := by
    change (X : ℝ) / ((d : ℝ) * (q : ℝ)) - (⌊(X : ℝ) / ((d : ℝ) * (q : ℝ))⌋ : ℝ) = _
    rw [hfl, mul_comm (d : ℝ) (q : ℝ)]
    push_cast
    rfl
  rw [hfr]
  ring

private lemma frac_block_bound (X q m : ℕ) (hX : 1 ≤ X) (hq : 1 ≤ q) (hm : 1 ≤ m)
    {C_A : ℝ} (hC_A_pos : 0 < C_A)
    (hE : ∀ t : ℕ, |(∑ j ∈ Finset.Icc 1 t, (j : ℝ) * sqfreeWeight j) - (t : ℝ)| ≤
      C_A * (t : ℝ) ^ ((2 : ℝ) / 3)) :
    |(∑ d ∈ Finset.Ioc (X / ((m + 1) * q)) (X / (m * q)),
        (d : ℝ) * sqfreeWeight d *
          Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
          (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))))) -
      ((X : ℝ) / (q : ℝ)) * fracIntTerm m| ≤
      3 / 2 + C_A * ((X : ℝ) / ((m : ℝ) * (q : ℝ))) ^ ((2 : ℝ) / 3) := by
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set a : ℝ := (X : ℝ) / (((m + 1 : ℕ) : ℝ) * (q : ℝ))
  set b : ℝ := (X : ℝ) / ((m : ℝ) * (q : ℝ))
  set c : ℝ := (X : ℝ) / (((m : ℝ) + 1 / 2) * (q : ℝ))
  have ha0 : 0 < a := by positivity
  have hac : a ≤ c := by
    apply div_le_div_of_nonneg_left hX0.le (by positivity)
    have h1 : (m : ℝ) + 1 / 2 ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul_of_nonneg_right h1 hq0.le
  have hcb : c ≤ b := by
    apply div_le_div_of_nonneg_left hX0.le (by positivity)
    have h1 : (m : ℝ) ≤ (m : ℝ) + 1 / 2 := by linarith
    exact mul_le_mul_of_nonneg_right h1 hq0.le
  have hab : a ≤ b := le_trans hac hcb
  let v : ℝ → ℝ := fun x => (X : ℝ) / ((q : ℝ) * x)
  let f : ℝ → ℝ := fun x => (v x - (m : ℝ)) * ((m : ℝ) + 1 - v x)
  have hf_quad : ∀ x : ℝ, f x = 1 / 4 - (v x - ((m : ℝ) + 1 / 2)) ^ 2 := fun x => by
    dsimp only [f]; ring
  have hv_anti : AntitoneOn v (Set.Icc a b) := fun x hx y hy hxy => by
    dsimp only [v]
    have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
    exact div_le_div_of_nonneg_left hX0.le (mul_pos hq0 hx0)
      (mul_le_mul_of_nonneg_left hxy hq0.le)
  have hva : v a = (m : ℝ) + 1 := by
    dsimp only [v, a]; push_cast; field_simp [hq0.ne', hX0.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]
  have hvc : v c = (m : ℝ) + 1 / 2 := by
    dsimp only [v, c]; field_simp [hq0.ne', hX0.ne', (by linarith : (m : ℝ) + 1 / 2 ≠ 0)]
  have hvb : v b = (m : ℝ) := by
    dsimp only [v, b]; field_simp [hq0.ne', hX0.ne', hm0.ne']
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    have hv_cont : ContinuousOn v (Set.Icc a b) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun x hx =>
        mul_ne_zero hq0.ne' (lt_of_lt_of_le ha0 hx.1).ne'
    exact (hv_cont.sub continuousOn_const).mul (continuousOn_const.sub hv_cont)
  have hf_bd : ∀ x ∈ Set.Icc a b, 0 ≤ f x ∧ f x ≤ 1 / 4 := fun x hx => by
    have hv1 : (m : ℝ) ≤ v x := by
      rw [← hvb]; exact hv_anti hx ⟨hab, le_rfl⟩ hx.2
    have hv2 : v x ≤ (m : ℝ) + 1 := by
      rw [← hva]; exact hv_anti ⟨le_rfl, hab⟩ hx hx.1
    refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
    rw [hf_quad x]
    nlinarith [sq_nonneg (v x - ((m : ℝ) + 1 / 2))]
  have hf_inc : MonotoneOn f (Set.Icc a c) := fun x hx y hy hxy => by
    have hvy_ge : (m : ℝ) + 1 / 2 ≤ v y := by
      rw [← hvc]; exact hv_anti ⟨hy.1, le_trans hy.2 hcb⟩ ⟨hac, hcb⟩ hy.2
    have hv_le : v y ≤ v x := hv_anti ⟨hx.1, le_trans hx.2 hcb⟩ ⟨hy.1, le_trans hy.2 hcb⟩ hxy
    rw [hf_quad x, hf_quad y]
    nlinarith
  have hf_dec : AntitoneOn f (Set.Icc c b) := fun x hx y hy hxy => by
    have hvx_le : v x ≤ (m : ℝ) + 1 / 2 := by
      rw [← hvc]; exact hv_anti ⟨hac, hcb⟩ ⟨le_trans hac hx.1, hx.2⟩ hx.1
    have hv_le : v y ≤ v x := hv_anti ⟨le_trans hac hx.1, hx.2⟩ ⟨le_trans hac hy.1, hy.2⟩ hxy
    rw [hf_quad x, hf_quad y]
    nlinarith
  have hfa : ⌊a⌋₊ = X / ((m + 1) * q) := natFloor_div_mul X (m + 1) q (Nat.succ_pos m) hq
  have hfb : ⌊b⌋₊ = X / (m * q) := natFloor_div_mul X m q hm hq
  let E : ℕ → ℝ := fun t => (∑ j ∈ Finset.Icc 1 t, (j : ℝ) * sqfreeWeight j) - (t : ℝ)
  have hE_step : ∀ d : ℕ, 1 ≤ d → (d : ℝ) * sqfreeWeight d = 1 + (E d - E (d - 1)) := by
    intro d hd
    dsimp only [E]
    have hsub : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : d ∉ Finset.Icc 1 (d - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsub, Finset.sum_insert hnot, Nat.cast_sub hd, Nat.cast_one]
    ring
  have hsum_split : ∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
        (d : ℝ) * sqfreeWeight d *
          Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
          (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ)))) =
      (∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (d : ℝ)) +
      (∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (E d - E (d - 1)) * f (d : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d ∈ Finset.Ioc (X / ((m + 1) * q)) (X / (m * q)) := by rwa [← hfa, ← hfb]
    have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd').1; omega
    have hfr := fract_block_eval X q m d hq hm hd'
    rw [mul_assoc ((d : ℝ) * sqfreeWeight d), hfr, hE_step d hd1]
    change (1 + (E d - E (d - 1))) * f (d : ℝ) = f (d : ℝ) + (E d - E (d - 1)) * f (d : ℝ)
    ring
  have hRiem : |(∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (d : ℝ)) - ((X : ℝ) / (q : ℝ)) * fracIntTerm m| ≤
      3 / 2 := by
    have hint := integral_frac_piece m hm X q hX hq
    have hdiff := unimodal_riemann_sum_diff ha0.le hac hcb f (1 / 4) (by norm_num)
      hf_cont hf_bd hf_inc hf_dec
    change |(∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (d : ℝ)) - ∫ x in a..b, f x| ≤ 6 * (1 / 4) at hdiff
    rw [show ∫ x in a..b, f x = ((X : ℝ) / (q : ℝ)) * fracIntTerm m from hint] at hdiff
    linarith
  have hSbp : |∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (E d - E (d - 1)) * f (d : ℝ)| ≤
      C_A * b ^ ((2 : ℝ) / 3) := by
    rw [sum_by_parts_Ioc ⌊a⌋₊ ⌊b⌋₊ E (fun d => f (d : ℝ))]
    split_ifs with hlt
    · have hmem : ∀ d ∈ Finset.Icc (⌊a⌋₊ + 1) ⌊b⌋₊, (d : ℝ) ∈ Set.Icc a b := by
        intro d hd
        obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
        have ha_lt : a < ((⌊a⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one a
        have hb_ge : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (le_trans ha0.le hab)
        exact ⟨le_trans ha_lt.le (by exact_mod_cast hd1),
          le_trans (by exact_mod_cast hd2) hb_ge⟩
      have hEb_le : ∀ d : ℕ, d ≤ ⌊b⌋₊ → |E d| ≤ C_A * b ^ ((2 : ℝ) / 3) := by
        intro d hd
        have hd_le_b : (d : ℝ) ≤ b :=
          le_trans (by exact_mod_cast hd) (Nat.floor_le (le_trans ha0.le hab))
        exact (hE d).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg d) hd_le_b (by norm_num)) hC_A_pos.le)
      let c_nat : ℕ := if f (⌊c⌋₊ : ℝ) ≤ f ((⌊c⌋₊ + 1 : ℕ) : ℝ) then ⌊c⌋₊ + 1 else ⌊c⌋₊
      have htv : ∑ d ∈ Finset.Ico (⌊a⌋₊ + 1) ⌊b⌋₊, |f (d : ℝ) - f ((d + 1 : ℕ) : ℝ)| ≤
          2 * (1 / 4 : ℝ) := by
        refine unimodal_tv_le (⌊a⌋₊ + 1) ⌊b⌋₊ c_nat (fun d => f (d : ℝ)) (1 / 4) (by norm_num)
          (fun d hd => hf_bd (d : ℝ) (hmem d hd)) ?_ ?_
        · intro k hk hkc
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          by_cases hkeq : k = ⌊c⌋₊
          · subst hkeq
            dsimp only [c_nat] at hkc
            split_ifs at hkc with hcmp
            · exact hcmp
            · omega
          · have hk_lt : k + 1 ≤ ⌊c⌋₊ := by
              dsimp only [c_nat] at hkc
              split_ifs at hkc <;> omega
            have hc_ge : ((k + 1 : ℕ) : ℝ) ≤ c :=
              le_trans (by exact_mod_cast hk_lt) (Nat.floor_le (le_trans ha0.le hac))
            have hka : a ≤ (k : ℝ) := (hmem k (Finset.mem_Icc.mpr ⟨hk1, hk2.le⟩)).1
            have hk_le_k1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
            exact hf_inc ⟨hka, le_trans hk_le_k1 hc_ge⟩ ⟨le_trans hka hk_le_k1, hc_ge⟩ hk_le_k1
        · intro k hk hck
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          by_cases hkeq : k = ⌊c⌋₊
          · subst hkeq
            dsimp only [c_nat] at hck
            split_ifs at hck with hcmp
            · omega
            · exact le_of_not_ge hcmp
          · have hk_gt : ⌊c⌋₊ + 1 ≤ k := by
              dsimp only [c_nat] at hck
              split_ifs at hck <;> omega
            have hc_le : c ≤ (k : ℝ) := by
              have h1 : c < ((⌊c⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one c
              exact le_trans h1.le (by exact_mod_cast hk_gt)
            have hk1b : ((k + 1 : ℕ) : ℝ) ≤ b :=
              (hmem (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk2⟩)).2
            have hk_le_k1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
            exact hf_dec ⟨hc_le, le_trans hk_le_k1 hk1b⟩ ⟨le_trans hc_le hk_le_k1, hk1b⟩ hk_le_k1
      have hbd1 : |E ⌊b⌋₊ * f (⌊b⌋₊ : ℝ)| ≤ (1 / 4) * (C_A * b ^ ((2 : ℝ) / 3)) := by
        have hfb_bd := hf_bd (⌊b⌋₊ : ℝ) (hmem ⌊b⌋₊ (Finset.mem_Icc.mpr ⟨hlt, le_rfl⟩))
        rw [abs_mul, abs_of_nonneg hfb_bd.1]
        have h1 := mul_le_mul (hEb_le ⌊b⌋₊ le_rfl) hfb_bd.2 hfb_bd.1 (by positivity)
        linarith
      have hbd2 : |E ⌊a⌋₊ * f ((⌊a⌋₊ + 1 : ℕ) : ℝ)| ≤ (1 / 4) * (C_A * b ^ ((2 : ℝ) / 3)) := by
        have hfa_bd := hf_bd ((⌊a⌋₊ + 1 : ℕ) : ℝ) (hmem (⌊a⌋₊ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hlt⟩))
        rw [abs_mul, abs_of_nonneg hfa_bd.1]
        have h1 := mul_le_mul (hEb_le ⌊a⌋₊ hlt.le) hfa_bd.2 hfa_bd.1 (by positivity)
        linarith
      have hbd3 : |∑ d ∈ Finset.Ico (⌊a⌋₊ + 1) ⌊b⌋₊,
            E d * (f (d : ℝ) - f ((d + 1 : ℕ) : ℝ))| ≤
          (1 / 2) * (C_A * b ^ ((2 : ℝ) / 3)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ d ∈ Finset.Ico (⌊a⌋₊ + 1) ⌊b⌋₊, |E d * (f (d : ℝ) - f ((d + 1 : ℕ) : ℝ))|
            ≤ ∑ d ∈ Finset.Ico (⌊a⌋₊ + 1) ⌊b⌋₊,
                (C_A * b ^ ((2 : ℝ) / 3)) * |f (d : ℝ) - f ((d + 1 : ℕ) : ℝ)| := by
              refine Finset.sum_le_sum fun d hd => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right
                (hEb_le d (Finset.mem_Ico.mp hd).2.le) (abs_nonneg _)
          _ = (C_A * b ^ ((2 : ℝ) / 3)) *
                ∑ d ∈ Finset.Ico (⌊a⌋₊ + 1) ⌊b⌋₊, |f (d : ℝ) - f ((d + 1 : ℕ) : ℝ)| := by
              rw [← Finset.mul_sum]
          _ ≤ (C_A * b ^ ((2 : ℝ) / 3)) * (2 * (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left htv (by positivity)
          _ = (1 / 2) * (C_A * b ^ ((2 : ℝ) / 3)) := by ring
      have htr1 := abs_add_le
        (E ⌊b⌋₊ * f (⌊b⌋₊ : ℝ) - E ⌊a⌋₊ * f ((⌊a⌋₊ + 1 : ℕ) : ℝ))
        (∑ d ∈ Finset.Ico (⌊a⌋₊ + 1) ⌊b⌋₊, E d * (f (d : ℝ) - f ((d + 1 : ℕ) : ℝ)))
      have htr2 := abs_sub (E ⌊b⌋₊ * f (⌊b⌋₊ : ℝ)) (E ⌊a⌋₊ * f ((⌊a⌋₊ + 1 : ℕ) : ℝ))
      linarith
    · rw [abs_zero]
      positivity
  rw [← hfa, ← hfb, hsum_split]
  have hre : ((∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (d : ℝ)) +
        ∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (E d - E (d - 1)) * f (d : ℝ)) -
      ((X : ℝ) / (q : ℝ)) * fracIntTerm m =
      ((∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (d : ℝ)) - ((X : ℝ) / (q : ℝ)) * fracIntTerm m) +
      (∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (E d - E (d - 1)) * f (d : ℝ)) := by ring
  rw [hre]
  have htri := abs_add_le
    ((∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (d : ℝ)) - ((X : ℝ) / (q : ℝ)) * fracIntTerm m)
    (∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (E d - E (d - 1)) * f (d : ℝ))
  linarith

private theorem T3_asymp :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (X U : ℕ), 4 ≤ X → 1 ≤ U → U ≤ X →
        |T3 X U - fracIntConst * (U : ℝ) * (X : ℝ)| ≤
          C₃ * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
  obtain ⟨C_A, hC_A_pos, hC_A⟩ := sum_mul_sqfreeWeight_asymp
  refine ⟨4 * C_A + 3, by linarith, fun X U hX4 hU hUX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  set M₀ : ℕ := ⌊((X : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 4)⌋₊
  have hXU_ge1 : (1 : ℝ) ≤ (X : ℝ) / (U : ℝ) := (one_le_div hU0).mpr (by exact_mod_cast hUX)
  have hM₀_ge1 : 1 ≤ M₀ := by
    refine Nat.le_floor ?_
    simpa using Real.one_le_rpow hXU_ge1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
  have hM₀_le : (M₀ : ℝ) ≤ ((X : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 4) :=
    Nat.floor_le (Real.rpow_nonneg (div_nonneg hX0.le hU0.le) _)
  have hM₀_succ_gt : ((X : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 4) < ((M₀ + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hinv_UX : (((X : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 4))⁻¹ =
      ((U : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [Real.div_rpow hX0.le hU0.le, Real.div_rpow hU0.le hX0.le, inv_div]
  have hM₀_inv1 : 1 / ((M₀ + 1 : ℕ) : ℝ) ≤ ((U : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [← hinv_UX, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos hX0 hU0) _) hM₀_succ_gt.le
  have hM₀_inv2 : 1 / (2 * (M₀ : ℝ)) ≤ ((U : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 4) := by
    have h2M : ((M₀ + 1 : ℕ) : ℝ) ≤ 2 * (M₀ : ℝ) := by
      have : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
      push_cast; linarith
    exact (one_div_le_one_div_of_le (by positivity) h2M).trans hM₀_inv1
  have hUX_pow1 : (X : ℝ) * ((U : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 4) =
      (U : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.div_rpow hU0.le hX0.le]
    have hX34 : (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_sub hX0]; norm_num
    calc (X : ℝ) * ((U : ℝ) ^ ((1 : ℝ) / 4) / (X : ℝ) ^ ((1 : ℝ) / 4))
        = (U : ℝ) ^ ((1 : ℝ) / 4) * ((X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = (U : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [hX34]
  have hUX_pow2 : (U : ℝ) * ((U : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) =
      (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← mul_assoc]
    congr 1
    conv_lhs => arg 1; rw [← Real.rpow_one (U : ℝ)]
    rw [← Real.rpow_add hU0]; norm_num
  have hq_split : ∀ q ∈ Finset.Icc 1 U,
      (q : ℝ) * (∑ d ∈ Finset.Icc 1 (X / q),
        (d : ℝ) * sqfreeWeight d *
          Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
          (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))))) =
      (q : ℝ) * (∑ d ∈ Finset.Icc 1 (X / ((M₀ + 1) * q)),
        (d : ℝ) * sqfreeWeight d *
          Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
          (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))))) +
      ∑ m ∈ Finset.Icc 1 M₀, (q : ℝ) * (∑ d ∈ Finset.Ioc (X / ((m + 1) * q)) (X / (m * q)),
        (d : ℝ) * sqfreeWeight d *
          Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
          (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))))) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hblock := sum_Icc_antitone_blocks M₀ (fun m => X / (m * q))
      (fun m hm => Nat.div_le_div_left
        (Nat.mul_le_mul_right q (Nat.le_succ m)) (Nat.mul_pos hm hq1))
      (fun d => (d : ℝ) * sqfreeWeight d *
        Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
        (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ)))))
    rw [one_mul] at hblock
    rw [hblock, mul_add]
    congr 1
    exact Finset.mul_sum _ _ _
  let S_tail : ℝ := ∑ q ∈ Finset.Icc 1 U, (q : ℝ) *
    (∑ d ∈ Finset.Icc 1 (X / ((M₀ + 1) * q)),
      (d : ℝ) * sqfreeWeight d *
        Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
        (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ)))))
  let S_blk_err : ℝ := ∑ q ∈ Finset.Icc 1 U, ∑ m ∈ Finset.Icc 1 M₀,
    (q : ℝ) * ((∑ d ∈ Finset.Ioc (X / ((m + 1) * q)) (X / (m * q)),
        (d : ℝ) * sqfreeWeight d *
          Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
          (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))))) -
      ((X : ℝ) / (q : ℝ)) * fracIntTerm m)
  let S_const_err : ℝ := (U : ℝ) * (X : ℝ) *
    ((∑ m ∈ Finset.Icc 1 M₀, fracIntTerm m) - fracIntConst)
  have hdecomp : T3 X U - fracIntConst * (U : ℝ) * (X : ℝ) =
      S_tail + S_blk_err + S_const_err := by
    have hT3 : T3 X U = S_tail + ∑ q ∈ Finset.Icc 1 U, ∑ m ∈ Finset.Icc 1 M₀,
        (q : ℝ) * (∑ d ∈ Finset.Ioc (X / ((m + 1) * q)) (X / (m * q)),
          (d : ℝ) * sqfreeWeight d *
            Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
            (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))))) := by
      unfold T3
      dsimp only [S_tail]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hq_split
    have hmain_sum : ∑ q ∈ Finset.Icc 1 U, ∑ m ∈ Finset.Icc 1 M₀,
          (q : ℝ) * (((X : ℝ) / (q : ℝ)) * fracIntTerm m) =
        (U : ℝ) * (X : ℝ) * ∑ m ∈ Finset.Icc 1 M₀, fracIntTerm m := by
      have hcongr : ∑ q ∈ Finset.Icc 1 U, ∑ m ∈ Finset.Icc 1 M₀,
            (q : ℝ) * (((X : ℝ) / (q : ℝ)) * fracIntTerm m) =
          ∑ _q ∈ Finset.Icc 1 U, ((X : ℝ) * ∑ m ∈ Finset.Icc 1 M₀, fracIntTerm m) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq0 : (q : ℝ) ≠ 0 := by
          exact_mod_cast (by have := (Finset.mem_Icc.mp hq).1; omega : q ≠ 0)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by field_simp [hq0]
      rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    have hblk_rew : S_blk_err =
        (∑ q ∈ Finset.Icc 1 U, ∑ m ∈ Finset.Icc 1 M₀,
          (q : ℝ) * (∑ d ∈ Finset.Ioc (X / ((m + 1) * q)) (X / (m * q)),
            (d : ℝ) * sqfreeWeight d *
              Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
              (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ)))))) -
        (U : ℝ) * (X : ℝ) * ∑ m ∈ Finset.Icc 1 M₀, fracIntTerm m := by
      dsimp only [S_blk_err]
      rw [← hmain_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    dsimp only [S_const_err]
    linarith [hT3, hblk_rew]
  have hsum_linear : ∀ t : ℕ, ∑ d ∈ Finset.Icc 1 t, (d : ℝ) * sqfreeWeight d ≤
      (1 + C_A) * (t : ℝ) := by
    intro t
    have ht := hC_A t
    have hrpow : (t : ℝ) ^ ((2 : ℝ) / 3) ≤ (t : ℝ) := by
      by_cases ht0 : t = 0
      · subst ht0; simp [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)]
      · have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
        calc (t : ℝ) ^ ((2 : ℝ) / 3) ≤ (t : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
          _ = (t : ℝ) := Real.rpow_one _
    have h1 := (abs_le.mp ht).2
    nlinarith
  have hTail : |S_tail| ≤ ((1 + C_A) / 4) * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
    have hnonneg : 0 ≤ S_tail := by
      refine Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg q) ?_
      refine Finset.sum_nonneg fun d _ => ?_
      have h1 := Int.fract_nonneg ((X : ℝ) / ((d : ℝ) * (q : ℝ)))
      have h2 : 0 ≤ 1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) :=
        sub_nonneg.mpr (Int.fract_lt_one _).le
      have h3 := sqfreeWeight_nonneg d
      positivity
    rw [abs_of_nonneg hnonneg]
    calc S_tail ≤ ∑ _q ∈ Finset.Icc 1 U,
          ((1 + C_A) / 4) * ((U : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
          have hinner_le : ∑ d ∈ Finset.Icc 1 (X / ((M₀ + 1) * q)),
                (d : ℝ) * sqfreeWeight d *
                  Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
                  (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ)))) ≤
              (1 / 4) * ∑ d ∈ Finset.Icc 1 (X / ((M₀ + 1) * q)), (d : ℝ) * sqfreeWeight d := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun d _ => ?_
            have hfr : Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
                (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ)))) ≤ 1 / 4 := by
              nlinarith [sq_nonneg (Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) - 1 / 2)]
            have hnn : 0 ≤ (d : ℝ) * sqfreeWeight d :=
              mul_nonneg (Nat.cast_nonneg d) (sqfreeWeight_nonneg d)
            nlinarith
          have hcast_le : ((X / ((M₀ + 1) * q) : ℕ) : ℝ) ≤
              (X : ℝ) / (((M₀ + 1 : ℕ) : ℝ) * (q : ℝ)) := by
            rw [show (((M₀ + 1 : ℕ) : ℝ) * (q : ℝ)) = (((M₀ + 1) * q : ℕ) : ℝ) by push_cast; ring]
            exact Nat.cast_div_le
          calc (q : ℝ) * ∑ d ∈ Finset.Icc 1 (X / ((M₀ + 1) * q)),
                (d : ℝ) * sqfreeWeight d *
                  Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
                  (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))))
              ≤ (q : ℝ) * ((1 / 4) * ((1 + C_A) * ((X / ((M₀ + 1) * q) : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (hinner_le.trans (mul_le_mul_of_nonneg_left (hsum_linear _) (by norm_num))) hq0.le
            _ ≤ (q : ℝ) * ((1 / 4) * ((1 + C_A) * ((X : ℝ) / (((M₀ + 1 : ℕ) : ℝ) * (q : ℝ))))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hcast_le (by linarith)) (by norm_num)) hq0.le
            _ = ((1 + C_A) / 4) * ((X : ℝ) * (1 / ((M₀ + 1 : ℕ) : ℝ))) := by
                field_simp [hq0.ne']
            _ ≤ ((1 + C_A) / 4) * ((X : ℝ) * ((U : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 4)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hM₀_inv1 hX0.le) (by linarith)
            _ = ((1 + C_A) / 4) * ((U : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
                rw [hUX_pow1]
      _ = ((1 + C_A) / 4) * ((U : ℝ) * ((U : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4))) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      _ = ((1 + C_A) / 4) * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
          rw [hUX_pow2]
  have hBlk : |S_blk_err| ≤ (3 / 2 + 3 * C_A) * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hinner : ∑ q ∈ Finset.Icc 1 U, |∑ m ∈ Finset.Icc 1 M₀,
          (q : ℝ) * ((∑ d ∈ Finset.Ioc (X / ((m + 1) * q)) (X / (m * q)),
              (d : ℝ) * sqfreeWeight d *
                Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))) *
                (1 - Int.fract ((X : ℝ) / ((d : ℝ) * (q : ℝ))))) -
            ((X : ℝ) / (q : ℝ)) * fracIntTerm m)| ≤
        ∑ q ∈ Finset.Icc 1 U, ∑ m ∈ Finset.Icc 1 M₀,
          ((3 / 2) * (q : ℝ) +
            C_A * (X : ℝ) ^ ((2 : ℝ) / 3) * (q : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ (-(2 : ℝ) / 3)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      rw [abs_mul, abs_of_pos hq0]
      have hbd := frac_block_bound X q m hX1 hq1 hm1 hC_A_pos hC_A
      have hmul := mul_le_mul_of_nonneg_left hbd hq0.le
      have hpow_rew : (q : ℝ) * (C_A * ((X : ℝ) / ((m : ℝ) * (q : ℝ))) ^ ((2 : ℝ) / 3)) =
          C_A * (X : ℝ) ^ ((2 : ℝ) / 3) * (q : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [Real.div_rpow hX0.le (by positivity), Real.mul_rpow hm0.le hq0.le]
        have hq_pow : (q : ℝ) / (q : ℝ) ^ ((2 : ℝ) / 3) = (q : ℝ) ^ ((1 : ℝ) / 3) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (q : ℝ)]
          rw [← Real.rpow_sub hq0]; norm_num
        have hm_pow : ((m : ℝ) ^ ((2 : ℝ) / 3))⁻¹ = (m : ℝ) ^ (-(2 : ℝ) / 3) := by
          rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hm0.le]
        calc (q : ℝ) * (C_A * ((X : ℝ) ^ ((2 : ℝ) / 3) /
              ((m : ℝ) ^ ((2 : ℝ) / 3) * (q : ℝ) ^ ((2 : ℝ) / 3))))
            = C_A * (X : ℝ) ^ ((2 : ℝ) / 3) * ((q : ℝ) / (q : ℝ) ^ ((2 : ℝ) / 3)) *
                ((m : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := by ring
          _ = C_A * (X : ℝ) ^ ((2 : ℝ) / 3) * (q : ℝ) ^ ((1 : ℝ) / 3) *
                (m : ℝ) ^ (-(2 : ℝ) / 3) := by rw [hq_pow, hm_pow]
      linarith
    refine hinner.trans ?_
    have hsplit_sum : ∑ q ∈ Finset.Icc 1 U, ∑ m ∈ Finset.Icc 1 M₀,
          ((3 / 2) * (q : ℝ) +
            C_A * (X : ℝ) ^ ((2 : ℝ) / 3) * (q : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ (-(2 : ℝ) / 3)) =
        (3 / 2) * (M₀ : ℝ) * (∑ q ∈ Finset.Icc 1 U, (q : ℝ)) +
        C_A * (X : ℝ) ^ ((2 : ℝ) / 3) * (∑ q ∈ Finset.Icc 1 U, (q : ℝ) ^ ((1 : ℝ) / 3)) *
          (∑ m ∈ Finset.Icc 1 M₀, (m : ℝ) ^ (-(2 : ℝ) / 3)) := by
      have h1 : ∀ q ∈ Finset.Icc 1 U,
          ∑ m ∈ Finset.Icc 1 M₀,
            ((3 / 2) * (q : ℝ) +
              C_A * (X : ℝ) ^ ((2 : ℝ) / 3) * (q : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ (-(2 : ℝ) / 3)) =
          (3 / 2) * (M₀ : ℝ) * (q : ℝ) +
          (C_A * (X : ℝ) ^ ((2 : ℝ) / 3) * (∑ m ∈ Finset.Icc 1 M₀, (m : ℝ) ^ (-(2 : ℝ) / 3))) *
            (q : ℝ) ^ ((1 : ℝ) / 3) := by
        intro q _
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hsplit_sum]
    have hPart1 : (3 / 2) * (M₀ : ℝ) * (∑ q ∈ Finset.Icc 1 U, (q : ℝ)) ≤
        (3 / 2) * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
      have hUsum : ∑ q ∈ Finset.Icc 1 U, (q : ℝ) ≤ (U : ℝ) ^ 2 := by
        rw [sum_Icc_nat_real]
        have hU1R : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
        nlinarith
      have hpow74 : ((X : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 4) * (U : ℝ) ^ 2 =
          (U : ℝ) ^ ((7 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.div_rpow hX0.le hU0.le]
        have hU2 : (U : ℝ) ^ 2 / (U : ℝ) ^ ((1 : ℝ) / 4) = (U : ℝ) ^ ((7 : ℝ) / 4) := by
          rw [← Real.rpow_two (U : ℝ), ← Real.rpow_sub hU0]; norm_num
        calc (X : ℝ) ^ ((1 : ℝ) / 4) / (U : ℝ) ^ ((1 : ℝ) / 4) * (U : ℝ) ^ 2
            = ((U : ℝ) ^ 2 / (U : ℝ) ^ ((1 : ℝ) / 4)) * (X : ℝ) ^ ((1 : ℝ) / 4) := by ring
          _ = (U : ℝ) ^ ((7 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) := by rw [hU2]
      calc (3 / 2) * (M₀ : ℝ) * (∑ q ∈ Finset.Icc 1 U, (q : ℝ))
          ≤ (3 / 2) * (((X : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 4) * (U : ℝ) ^ 2) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hM₀_le hUsum (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
              (by norm_num)
        _ = (3 / 2) * ((U : ℝ) ^ ((7 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4)) := by rw [hpow74]
        _ ≤ (3 / 2) * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (rpow_seven_fourths_le X U hU hUX) (by norm_num)
    have hPart2 : C_A * (X : ℝ) ^ ((2 : ℝ) / 3) * (∑ q ∈ Finset.Icc 1 U, (q : ℝ) ^ ((1 : ℝ) / 3)) *
          (∑ m ∈ Finset.Icc 1 M₀, (m : ℝ) ^ (-(2 : ℝ) / 3)) ≤
        3 * C_A * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
      have hM13 : (M₀ : ℝ) ^ ((1 : ℝ) / 3) ≤
          (X : ℝ) ^ ((1 : ℝ) / 12) / (U : ℝ) ^ ((1 : ℝ) / 12) := by
        calc (M₀ : ℝ) ^ ((1 : ℝ) / 3)
            ≤ (((X : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 4)) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (Nat.cast_nonneg M₀) hM₀_le (by norm_num)
          _ = ((X : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 12) := by
              rw [← Real.rpow_mul (div_nonneg hX0.le hU0.le)]; norm_num
          _ = (X : ℝ) ^ ((1 : ℝ) / 12) / (U : ℝ) ^ ((1 : ℝ) / 12) :=
              Real.div_rpow hX0.le hU0.le ((1 : ℝ) / 12)
      have hcomb : (X : ℝ) ^ ((2 : ℝ) / 3) * (U : ℝ) ^ ((4 : ℝ) / 3) *
            ((X : ℝ) ^ ((1 : ℝ) / 12) / (U : ℝ) ^ ((1 : ℝ) / 12)) =
          (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
        have hU_sub : (U : ℝ) ^ ((4 : ℝ) / 3) / (U : ℝ) ^ ((1 : ℝ) / 12) =
            (U : ℝ) ^ ((5 : ℝ) / 4) := by rw [← Real.rpow_sub hU0]; norm_num
        have hX_add : (X : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 12) =
            (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hX0]; norm_num
        calc (X : ℝ) ^ ((2 : ℝ) / 3) * (U : ℝ) ^ ((4 : ℝ) / 3) *
              ((X : ℝ) ^ ((1 : ℝ) / 12) / (U : ℝ) ^ ((1 : ℝ) / 12))
            = ((U : ℝ) ^ ((4 : ℝ) / 3) / (U : ℝ) ^ ((1 : ℝ) / 12)) *
              ((X : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((1 : ℝ) / 12)) := by ring
          _ = (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [hU_sub, hX_add]
      have hq_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 U, (q : ℝ) ^ ((1 : ℝ) / 3) :=
        Finset.sum_nonneg fun q _ => Real.rpow_nonneg (Nat.cast_nonneg q) _
      have hm_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 M₀, (m : ℝ) ^ (-(2 : ℝ) / 3) :=
        Finset.sum_nonneg fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _
      calc C_A * (X : ℝ) ^ ((2 : ℝ) / 3) * (∑ q ∈ Finset.Icc 1 U, (q : ℝ) ^ ((1 : ℝ) / 3)) *
            (∑ m ∈ Finset.Icc 1 M₀, (m : ℝ) ^ (-(2 : ℝ) / 3))
          ≤ C_A * (X : ℝ) ^ ((2 : ℝ) / 3) * (U : ℝ) ^ ((4 : ℝ) / 3) *
              (3 * (M₀ : ℝ) ^ ((1 : ℝ) / 3)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (sum_rpow_one_third_le U) (by positivity))
              (sum_inv_rpow_two_thirds_le M₀) hm_nn (by positivity)
        _ = 3 * C_A * ((X : ℝ) ^ ((2 : ℝ) / 3) * (U : ℝ) ^ ((4 : ℝ) / 3) *
              (M₀ : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ ≤ 3 * C_A * ((X : ℝ) ^ ((2 : ℝ) / 3) * (U : ℝ) ^ ((4 : ℝ) / 3) *
              ((X : ℝ) ^ ((1 : ℝ) / 12) / (U : ℝ) ^ ((1 : ℝ) / 12))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM13 (by positivity)) (by positivity)
        _ = 3 * C_A * ((U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by rw [hcomb]
    linarith
  have hConst : |S_const_err| ≤ (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
    dsimp only [S_const_err]
    rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
    calc (U : ℝ) * (X : ℝ) * |fracIntConst - ∑ m ∈ Finset.Icc 1 M₀, fracIntTerm m|
        ≤ (U : ℝ) * (X : ℝ) * (1 / (2 * (M₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_fracIntTerm_tail_le M₀ hM₀_ge1) (by positivity)
      _ ≤ (U : ℝ) * (X : ℝ) * ((U : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hM₀_inv2 (by positivity)
      _ = (U : ℝ) * ((X : ℝ) * ((U : ℝ) / (X : ℝ)) ^ ((1 : ℝ) / 4)) := by ring
      _ = (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [hUX_pow1, hUX_pow2]
  rw [hdecomp]
  have htr1 := abs_add_le (S_tail + S_blk_err) S_const_err
  have htr2 := abs_add_le S_tail S_blk_err
  have hUX_nn : 0 ≤ (U : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  nlinarith

/-! ### Section 6: Assembly of `Mdiv_sub_square_asymp` -/

theorem Mdiv_sub_square_asymp :
    ∃ C_m : ℝ, 0 < C_m ∧
      ∀ (X Q₁ Q : ℕ), 4 ≤ X → (X : ℝ) ≤ (Q₁ : ℝ) ^ 2 → Q₁ < Q → Q ≤ X →
        |(2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (X / q),
                ((k : ℝ) / (k.totient : ℝ)) * ((X + 1 - q * k : ℕ) : ℝ)) -
          (X : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ))) -
         (-(Q : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q : ℝ)) -
          (2 + sqfreeConst - fracIntConst) * (Q : ℝ) * (X : ℝ))| ≤
          C_m * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) +
                 (Q₁ : ℝ) * (X : ℝ) * (1 + Real.log ((X : ℝ) / (Q₁ : ℝ))) +
                 (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (Q₁ : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := T1_asymp
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := T2_asymp
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := T3_asymp
  let C_const : ℝ := 1 + |2 + sqfreeConst - fracIntConst|
  refine ⟨2 * C₁ + 2 * C₂ + 2 * C₃ + C_const + 8, by positivity,
    fun X Q₁ Q hX4 hXQ₁2 hQ₁Q hQX => ?_⟩
  have hQ₁1 : 1 ≤ Q₁ := by
    by_contra h0
    have hQ₁0 : Q₁ = 0 := by omega
    subst hQ₁0
    have hX4R : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
    norm_num at hXQ₁2
    linarith
  have hQ1 : 1 ≤ Q := by omega
  have hQ₁X : Q₁ ≤ X := le_trans hQ₁Q.le hQX
  have hXQ2 : (X : ℝ) ≤ (Q : ℝ) ^ 2 :=
    hXQ₁2.trans (pow_le_pow_left₀ (Nat.cast_nonneg Q₁) (by exact_mod_cast hQ₁Q.le) 2)
  have hQ₁0 : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast hQ₁1
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_nn : 0 ≤ 1 + Real.log (X : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ (X : ℝ))
    linarith
  have hlogXQ₁_nn : 0 ≤ Real.log ((X : ℝ) / (Q₁ : ℝ)) :=
    Real.log_nonneg ((one_le_div hQ₁0).mpr (by exact_mod_cast hQ₁X))
  let R_plus : ℝ := 2 * ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (X / q),
    (k : ℝ) / (k.totient : ℝ)
  have hsplit_plus : 2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (X / q),
        ((k : ℝ) / (k.totient : ℝ)) * ((X + 1 - q * k : ℕ) : ℝ)) -
      (X : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ)) =
      (F_main X Q - F_main X Q₁) + R_plus := by
    have hcast_eq : ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (X / q),
          ((k : ℝ) / (k.totient : ℝ)) * ((X + 1 - q * k : ℕ) : ℝ) =
        (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (X / q),
          ((k : ℝ) / (k.totient : ℝ)) * ((X : ℝ) - (q : ℝ) * (k : ℝ))) +
        (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (X / q), (k : ℝ) / (k.totient : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hq_pos : 0 < q := by have := (Finset.mem_Ioc.mp hq).1; omega
      have hqk_le : q * k ≤ X := by
        have hkX : k ≤ X / q := (Finset.mem_Icc.mp hk).2
        have := (Nat.le_div_iff_mul_le hq_pos).mp hkX
        rwa [mul_comm] at this
      have hsub : ((X + 1 - q * k : ℕ) : ℝ) = ((X : ℝ) - (q : ℝ) * (k : ℝ)) + 1 := by
        rw [Nat.cast_sub (by omega : q * k ≤ X + 1), Nat.cast_add, Nat.cast_one, Nat.cast_mul]
        ring
      rw [hsub]
      ring
    rw [hcast_eq]
    have hIoc1 := sum_Ioc_eq_sub_Icc Q₁ Q hQ₁Q.le
      (fun q => ∑ k ∈ Finset.Icc 1 (X / q),
        ((k : ℝ) / (k.totient : ℝ)) * ((X : ℝ) - (q : ℝ) * (k : ℝ)))
    have hIoc2 := sum_Ioc_eq_sub_Icc Q₁ Q hQ₁Q.le (fun q => (1 : ℝ) / (q.totient : ℝ))
    rw [hIoc1, hIoc2]
    unfold F_main
    dsimp only [R_plus]
    ring
  have hR_plus : |R_plus| ≤ 8 * ((X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (Q₁ : ℝ)) := by
    have hnn : 0 ≤ R_plus := by
      dsimp only [R_plus]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ =>
        Finset.sum_nonneg fun k _ => by positivity)
    rw [abs_of_nonneg hnn]
    have hX_le : (X : ℝ) ≤ (X : ℝ) ^ 2 / (Q₁ : ℝ) := by
      rw [le_div_iff₀ hQ₁0]
      have hle : (Q₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hQ₁X
      nlinarith
    calc R_plus ≤ 2 * ∑ q ∈ Finset.Ioc Q₁ Q, 4 * ((X : ℝ) / (q : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by norm_num)
          exact (sum_ratio_totient_le (X / q)).trans
            (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num))
      _ = 8 * (X : ℝ) * ∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ 8 * (X : ℝ) * ∑ q ∈ Finset.Icc 1 X, (1 : ℝ) / (q : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun _ _ _ => by positivity)) (by positivity)
          intro q hq
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hq
          exact Finset.mem_Icc.mpr ⟨by omega, le_trans h2 hQX⟩
      _ = 8 * (X : ℝ) * (harmonic X : ℝ) := by
          congr 1
          rw [harmonic_eq_sum_Icc]
          push_cast
          refine Finset.sum_congr rfl fun q _ => by rw [one_div]
      _ ≤ 8 * (X : ℝ) * (1 + Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) (by positivity)
      _ ≤ 8 * ((X : ℝ) ^ 2 / (Q₁ : ℝ)) * (1 + Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hX_le (by norm_num)) hlogX_nn
      _ = 8 * ((X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (Q₁ : ℝ)) := by ring
  let E_tar : ℝ := (Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) +
    (Q₁ : ℝ) * (X : ℝ) * (1 + Real.log ((X : ℝ) / (Q₁ : ℝ))) +
    (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (Q₁ : ℝ)
  have hE1_nn : 0 ≤ (Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  have hE2_nn : 0 ≤ (Q₁ : ℝ) * (X : ℝ) * (1 + Real.log ((X : ℝ) / (Q₁ : ℝ))) := by
    have : 0 ≤ 1 + Real.log ((X : ℝ) / (Q₁ : ℝ)) := by linarith
    positivity
  have hE3_nn : 0 ≤ (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (Q₁ : ℝ) := by positivity
  have hQ₁_rpow_le : (Q₁ : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) ≤
      (Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) :=
    mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hQ₁0.le (by exact_mod_cast hQ₁Q.le) (by norm_num)) (by positivity)
  have hdivQ_le : (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (Q : ℝ) ≤
      (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (Q₁ : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hQ₁0 (by exact_mod_cast hQ₁Q.le)
  have hXlog_le : (X : ℝ) * (1 + Real.log (X : ℝ)) ≤
      (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (Q₁ : ℝ) := by
    rw [le_div_iff₀ hQ₁0]
    have hle : (Q₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hQ₁X
    have hmul : (X : ℝ) * (Q₁ : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hmul hlogX_nn
    linarith
  have hT1Q : |T1 X Q - ((X : ℝ) ^ 2 * sqfreeLogConst - (Q : ℝ) * (X : ℝ))| ≤ C₁ * E_tar :=
    (hC₁ X Q hX4 hXQ2 hQX).trans (mul_le_mul_of_nonneg_left (by dsimp only [E_tar]; linarith) hC₁_pos.le)
  have hT1Q₁ : |T1 X Q₁ - ((X : ℝ) ^ 2 * sqfreeLogConst - (Q₁ : ℝ) * (X : ℝ))| ≤ C₁ * E_tar :=
    (hC₁ X Q₁ hX4 hXQ₁2 hQ₁X).trans (mul_le_mul_of_nonneg_left (by dsimp only [E_tar]; linarith) hC₁_pos.le)
  have hT2Q : |T2 X Q - (-(Q : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q : ℝ)) -
        (1 + sqfreeConst) * (Q : ℝ) * (X : ℝ))| ≤ C₂ * E_tar :=
    (hC₂ X Q hX4 hQ1 hQX).trans (mul_le_mul_of_nonneg_left (by dsimp only [E_tar]; linarith) hC₂_pos.le)
  have hT2Q₁ : |T2 X Q₁ - (-(Q₁ : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q₁ : ℝ)) -
        (1 + sqfreeConst) * (Q₁ : ℝ) * (X : ℝ))| ≤ C₂ * E_tar :=
    (hC₂ X Q₁ hX4 hQ₁1 hQ₁X).trans (mul_le_mul_of_nonneg_left (by dsimp only [E_tar]; linarith) hC₂_pos.le)
  have hT3Q : |T3 X Q - fracIntConst * (Q : ℝ) * (X : ℝ)| ≤ C₃ * E_tar :=
    (hC₃ X Q hX4 hQ1 hQX).trans (mul_le_mul_of_nonneg_left (by dsimp only [E_tar]; linarith) hC₃_pos.le)
  have hT3Q₁ : |T3 X Q₁ - fracIntConst * (Q₁ : ℝ) * (X : ℝ)| ≤ C₃ * E_tar :=
    (hC₃ X Q₁ hX4 hQ₁1 hQ₁X).trans (mul_le_mul_of_nonneg_left (by dsimp only [E_tar]; linarith) hC₃_pos.le)
  let M_Q₁ : ℝ := -(Q₁ : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q₁ : ℝ)) -
    (2 + sqfreeConst - fracIntConst) * (Q₁ : ℝ) * (X : ℝ)
  have hMQ₁ : |M_Q₁| ≤ C_const * E_tar := by
    have h1 : |M_Q₁| ≤ (Q₁ : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q₁ : ℝ)) +
        |2 + sqfreeConst - fracIntConst| * ((Q₁ : ℝ) * (X : ℝ)) := by
      dsimp only [M_Q₁]
      have htri := abs_sub (-(Q₁ : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q₁ : ℝ)))
        ((2 + sqfreeConst - fracIntConst) * (Q₁ : ℝ) * (X : ℝ))
      have ha : |-(Q₁ : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q₁ : ℝ))| =
          (Q₁ : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q₁ : ℝ)) := by
        rw [show -(Q₁ : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q₁ : ℝ)) =
              -((Q₁ : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q₁ : ℝ))) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hQ₁0.le hX0.le) hlogXQ₁_nn)]
      have hb : |(2 + sqfreeConst - fracIntConst) * (Q₁ : ℝ) * (X : ℝ)| =
          |2 + sqfreeConst - fracIntConst| * ((Q₁ : ℝ) * (X : ℝ)) := by
        rw [mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hQ₁0.le hX0.le)]
      linarith
    have h2 : (Q₁ : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q₁ : ℝ)) +
        |2 + sqfreeConst - fracIntConst| * ((Q₁ : ℝ) * (X : ℝ)) ≤
        C_const * ((Q₁ : ℝ) * (X : ℝ) * (1 + Real.log ((X : ℝ) / (Q₁ : ℝ)))) := by
      dsimp only [C_const]
      have hQX_nn : 0 ≤ (Q₁ : ℝ) * (X : ℝ) := mul_nonneg hQ₁0.le hX0.le
      have hprod_nn : 0 ≤ |2 + sqfreeConst - fracIntConst| *
          ((Q₁ : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q₁ : ℝ))) :=
        mul_nonneg (abs_nonneg _) (mul_nonneg hQX_nn hlogXQ₁_nn)
      linarith
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left
      (by dsimp only [E_tar]; linarith) (by dsimp only [C_const]; positivity))
  have hR_plus' : |R_plus| ≤ 8 * E_tar := by
    dsimp only [E_tar]; linarith
  rw [hsplit_plus, F_main_eq_T1_add_T2_add_T3 X Q hQX,
    F_main_eq_T1_add_T2_add_T3 X Q₁ hQ₁X]
  let d1Q := T1 X Q - ((X : ℝ) ^ 2 * sqfreeLogConst - (Q : ℝ) * (X : ℝ))
  let d1Q₁ := T1 X Q₁ - ((X : ℝ) ^ 2 * sqfreeLogConst - (Q₁ : ℝ) * (X : ℝ))
  let d2Q := T2 X Q - (-(Q : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q : ℝ)) -
    (1 + sqfreeConst) * (Q : ℝ) * (X : ℝ))
  let d2Q₁ := T2 X Q₁ - (-(Q₁ : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q₁ : ℝ)) -
    (1 + sqfreeConst) * (Q₁ : ℝ) * (X : ℝ))
  let d3Q := T3 X Q - fracIntConst * (Q : ℝ) * (X : ℝ)
  let d3Q₁ := T3 X Q₁ - fracIntConst * (Q₁ : ℝ) * (X : ℝ)
  have hfinal : (T1 X Q + T2 X Q + T3 X Q - (T1 X Q₁ + T2 X Q₁ + T3 X Q₁) + R_plus) -
      (-(Q : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q : ℝ)) -
        (2 + sqfreeConst - fracIntConst) * (Q : ℝ) * (X : ℝ)) =
      (d1Q - d1Q₁) + (d2Q - d2Q₁) + (d3Q - d3Q₁) + (-M_Q₁) + R_plus := by
    dsimp only [d1Q, d1Q₁, d2Q, d2Q₁, d3Q, d3Q₁, M_Q₁]
    ring
  rw [hfinal]
  have ht1 := abs_add_le ((d1Q - d1Q₁) + (d2Q - d2Q₁) + (d3Q - d3Q₁) + (-M_Q₁)) R_plus
  have ht2 := abs_add_le ((d1Q - d1Q₁) + (d2Q - d2Q₁) + (d3Q - d3Q₁)) (-M_Q₁)
  have ht3 := abs_add_le ((d1Q - d1Q₁) + (d2Q - d2Q₁)) (d3Q - d3Q₁)
  have ht4 := abs_add_le (d1Q - d1Q₁) (d2Q - d2Q₁)
  have hs1 := abs_sub d1Q d1Q₁
  have hs2 := abs_sub d2Q d2Q₁
  have hs3 := abs_sub d3Q d3Q₁
  rw [abs_neg] at ht2
  change |d1Q| ≤ C₁ * E_tar at hT1Q
  change |d1Q₁| ≤ C₁ * E_tar at hT1Q₁
  change |d2Q| ≤ C₂ * E_tar at hT2Q
  change |d2Q₁| ≤ C₂ * E_tar at hT2Q₁
  change |d3Q| ≤ C₃ * E_tar at hT3Q
  change |d3Q₁| ≤ C₃ * E_tar at hT3Q₁
  change _ ≤ (2 * C₁ + 2 * C₂ + 2 * C₃ + C_const + 8) * E_tar
  linarith

end
end Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptoticAux
