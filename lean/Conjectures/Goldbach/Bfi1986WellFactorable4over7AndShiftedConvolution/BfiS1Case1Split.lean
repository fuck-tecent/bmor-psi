import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case1Nz

/-!
Layer 2D Part 3D-1 (`BfiS1Case1Split`):
Algebraic 4-way decomposition of `case1In2` into Diagonal, Zero-mode, Smooth-Dyadic Tail, and Nonzero
pieces (`case1In2Diag`, `case1In2Zero`, `case1In2Tail`, `case1In2Nz`), plus elementary `1/k^2` and
`∑ gcd(c, N)` helpers.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section

/-- Elementary `∑_{k=1}^N 1 / k^2 ≤ 2` by telescoping `1 / k^2 ≤ 1 / (k - 1) - 1 / k`. -/
theorem sum_inv_sq_Icc_le_two (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 := by
  have haux : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp; norm_num
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          have hsub : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hm_pos.ne', show (m : ℝ) + 1 ≠ 0 by positivity]; ring
          rw [hsub]
          refine div_le_div_of_nonneg_left zero_le_one (mul_pos hm_pos hm1_pos) ?_
          push_cast; nlinarith only [hm_pos]
        linarith only [ih hm1, hstep]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have h1 := haux N (Nat.pos_of_ne_zero hN0)
    have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith only [h1, hpos]

/-- Elementary divisor-sum bound for `∑_{c=1}^M gcd(c, N) ≤ M * τ(N)`. -/
theorem sum_gcd_Icc_le_mul_divisors {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    (∑ c ∈ Finset.Icc 1 M, (Nat.gcd c N : ℝ)) ≤ (M : ℝ) * (N.divisors.card : ℝ) := by
  have hpt : ∀ c ∈ Finset.Icc 1 M,
      (Nat.gcd c N : ℝ) ≤ ∑ e ∈ N.divisors, if e ∣ c then (e : ℝ) else 0 := fun c _ => by
    have hmem : Nat.gcd c N ∈ N.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right c N, by omega⟩
    have hle := Finset.single_le_sum (f := fun e : ℕ => if e ∣ c then (e : ℝ) else 0)
      (fun e _ => by split_ifs <;> positivity) hmem
    rwa [ite_eq_left (Nat.gcd_dvd_left c N)] at hle
  calc (∑ c ∈ Finset.Icc 1 M, (Nat.gcd c N : ℝ))
      ≤ ∑ c ∈ Finset.Icc 1 M, ∑ e ∈ N.divisors, if e ∣ c then (e : ℝ) else 0 := Finset.sum_le_sum hpt
    _ = ∑ e ∈ N.divisors, ∑ c ∈ Finset.Icc 1 M, if e ∣ c then (e : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _e ∈ N.divisors, (M : ℝ) := Finset.sum_le_sum fun e he => by
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) hN
        have hsub : (Finset.Icc 1 M).filter (e ∣ ·) ⊆ (Finset.Icc 1 (M / e)).image (e * ·) := by
          intro c hc
          obtain ⟨hcI, t, rfl⟩ := Finset.mem_filter.mp hc
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hcI
          exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨
            Nat.pos_of_ne_zero fun ht0 => by rw [ht0, mul_zero] at h1; omega,
            (Nat.le_div_iff_mul_le he1).mpr (by rw [mul_comm]; exact h2)⟩, rfl⟩
        have hc : ((Finset.Icc 1 M).filter (e ∣ ·)).card ≤ M / e :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc]; exact (Nat.add_sub_cancel (M / e) 1).le))
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        calc (((Finset.Icc 1 M).filter (e ∣ ·)).card : ℝ) * (e : ℝ)
            ≤ ((M / e : ℕ) : ℝ) * (e : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
          _ ≤ ((M : ℝ) / (e : ℝ)) * (e : ℝ) := mul_le_mul_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg _)
          _ = (M : ℝ) := div_mul_cancel₀ _ (by exact_mod_cast (by omega : e ≠ 0))
    _ = (M : ℝ) * (N.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

def case1G1Set (R₁ g : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊).filter Odd

def case1U0 (R₁ g g₁ : ℕ) : ℕ :=
  max 1 ⌊(R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))⌋₊

def case1PairsOf (R₁ g : ℕ) (R_sub : Finset ℕ) (g₁ : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (case1U0 R₁ g g₁) (4 * case1U0 R₁ g g₁)) ×ˢ
   (Finset.Icc (case1U0 R₁ g g₁) (4 * case1U0 R₁ g g₁))).filter
    (fun p => g₁ * p.2 ∈ R_sub ∧ g₁ * p.1 ∈ R_sub ∧ p.1.Coprime p.2)

def case1NInt (v_f : ℕ) (a_eff : ℤ) (f : ℕ) (p : ℕ × ℕ) (h₁ h₂ : ℕ) : ℤ :=
  a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * ((p.1 : ℤ) * (h₁ : ℤ) - (p.2 : ℤ) * (h₂ : ℤ))

def case1In2Diag (R₁ g K₁ : ℕ) (C_s F' B : ℝ) (R_sub : Finset ℕ) (γ_u : ℕ → ℂ) (W_h : ℝ → ℂ) : ℂ :=
  ∑ g₁ ∈ case1G1Set R₁ g, ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
    if f.Coprime c then
      ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
        if (g₁ * p.1 * p.2).Coprime c then
          (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) *
          (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
          dispPhiTightS ((f : ℝ) / F') *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if p.1 * h₁ = p.2 * h₂ then
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                s1InvPhaseBfi c ((g₁ * p.1 * p.2) * k₂) 0
            else 0
        else 0
    else 0

def case1In2Zero (R₁ g K₁ v_f : ℕ) (a_eff : ℤ) (C_s F' B : ℝ) (R_sub : Finset ℕ) (γ_u : ℕ → ℂ) (W_h : ℝ → ℂ) : ℂ :=
  ∑ g₁ ∈ case1G1Set R₁ g, ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
    if f.Coprime c then
      ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
        if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
          letI : NeZero c := ⟨hcop.2⟩
          (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) *
          (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
          dispPhiTightS ((f : ℝ) / F') *
          (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if p.1 * h₁ ≠ p.2 * h₂ then
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              𝓕 (dispPhiS : ℝ → ℂ) 0 *
              kloostermanSum c 0 ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) *
                (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
            else 0
        else 0
    else 0

def case1In2Tail (R₁ g K₁ v_f L_J : ℕ) (a_eff : ℤ) (C_s F' B : ℝ) (R_sub : Finset ℕ) (γ_u : ℕ → ℂ) (W_h : ℝ → ℂ) : ℂ :=
  ∑ g₁ ∈ case1G1Set R₁ g, ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
    if f.Coprime c then
      ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
        if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
          letI : NeZero c := ⟨hcop.2⟩
          (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) *
          (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
          dispPhiTightS ((f : ℝ) / F') *
          (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if p.1 * h₁ ≠ p.2 * h₂ then
              let N' : ZMod c := (case1NInt v_f a_eff f p h₁ h₂ : ZMod c) *
                (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c)
              let F_j : ℤ → ℂ := fun j => 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * kloostermanSum c (j : ZMod c) N'
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              ((∑' j : ℤ, F_j j) - F_j 0 -
                ∑ k_j ∈ Finset.range (L_J + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
            else 0
        else 0
    else 0

def case1In2NzPiece (R₁ g K₁ v_a v_f a_odd : ℕ) (C_s F' B : ℝ) (R_sub : Finset ℕ)
    (g₁ k_j : ℕ) (s_j s_a_eff : ℤ) (w_p_eff : (ℕ × ℕ) → ℂ) (W₁ W₂ : ℝ → ℂ) : ℂ :=
  ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊,
    ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
      if f.Coprime c then
        ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
          if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
            letI : NeZero c := ⟨hcop.2⟩
            w_p_eff p *
            (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
            dispPhiTightS ((f : ℝ) / F') *
            (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
            ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
              𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) *
              dyadPart k_j (j : ℝ) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                  W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                  kloostermanSum c ((s_j * (j : ℤ) : ℤ) : ZMod c)
                    ((((s_a_eff * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                        ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod c)) *
                      (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                else 0
          else 0
      else 0

def case1In2Nz (R₁ g K₁ v_a v_f a_odd L_J : ℕ) (s_a : ℤ) (C_s F' B : ℝ) (R_sub : Finset ℕ)
    (γ_u : ℕ → ℂ) (W_h : ℝ → ℂ) : ℂ :=
  ∑ g₁ ∈ case1G1Set R₁ g, ∑ k_j ∈ Finset.range (L_J + 1),
    (case1In2NzPiece R₁ g K₁ v_a v_f a_odd C_s F' B R_sub g₁ k_j 1 s_a
        (fun p => γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) W_h (fun x => starRingEnd ℂ (W_h x)) +
     case1In2NzPiece R₁ g K₁ v_a v_f a_odd C_s F' B R_sub g₁ k_j (-1) s_a
        (fun p => γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) W_h (fun x => starRingEnd ℂ (W_h x)) +
     case1In2NzPiece R₁ g K₁ v_a v_f a_odd C_s F' B R_sub g₁ k_j 1 (-s_a)
        (fun p => γ_u (g₁ * p.1) * starRingEnd ℂ (γ_u (g₁ * p.2))) (fun x => starRingEnd ℂ (W_h x)) W_h +
     case1In2NzPiece R₁ g K₁ v_a v_f a_odd C_s F' B R_sub g₁ k_j (-1) (-s_a)
        (fun p => γ_u (g₁ * p.1) * starRingEnd ℂ (γ_u (g₁ * p.2))) (fun x => starRingEnd ℂ (W_h x)) W_h)

theorem case1U0_props {R₁ g g₁ : ℕ} (hR₁ : 1 ≤ R₁) (hg1 : 1 ≤ g) (hg₁ : g₁ ∈ case1G1Set R₁ g) :
    1 ≤ case1U0 R₁ g g₁ ∧ (R₁ : ℝ) / (2 * (g : ℝ) * (g₁ : ℝ)) ≤ (case1U0 R₁ g g₁ : ℝ) ∧
    (case1U0 R₁ g g₁ : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ)) := by
  have hg1_pos : (0 : ℝ) < (g₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hg₁).1).1
  have hg1_hi : (g₁ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) :=
    (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hg₁).1).2 : (g₁ : ℝ) ≤ (⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  set y : ℝ := (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))
  have hy_ge_half : (1 / 2 : ℝ) ≤ y := by
    unfold y; rw [le_div_iff₀ (by positivity)]
    have h1 : (g : ℝ) * (g₁ : ℝ) ≤ 2 * (R₁ : ℝ) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < (g : ℝ))).mp hg1_hi; linarith only [this]
    linarith only [h1]
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · by_cases hy1 : y < 1
    · have h1 : (1 : ℝ) ≤ (case1U0 R₁ g g₁ : ℝ) := by exact_mod_cast le_max_left 1 ⌊y⌋₊
      have h2 : (R₁ : ℝ) / (2 * (g : ℝ) * (g₁ : ℝ)) = y / 2 := by unfold y; ring
      linarith only [h1, h2, hy1]
    · push Not at hy1
      have hfl_ge : y / 2 ≤ (⌊y⌋₊ : ℝ) := by
        by_cases hy2 : y < 2
        · have hfl1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor hy1
          have : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hfl1
          linarith only [this, hy2]
        · push Not at hy2
          have := Nat.lt_floor_add_one y; linarith only [this, hy2]
      have hle : (⌊y⌋₊ : ℝ) ≤ (case1U0 R₁ g g₁ : ℝ) := by exact_mod_cast le_max_right 1 ⌊y⌋₊
      have h2 : (R₁ : ℝ) / (2 * (g : ℝ) * (g₁ : ℝ)) = y / 2 := by unfold y; ring
      linarith only [hfl_ge, hle, h2]
  · by_cases hy1 : y < 1
    · have hfl0 : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
      have hUeq : case1U0 R₁ g g₁ = 1 := by unfold case1U0; rw [hfl0]; decide
      rw [hUeq, Nat.cast_one]
      have : 2 * (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ)) = 2 * y := by unfold y; ring
      linarith only [hy_ge_half, this]
    · push Not at hy1
      have hfl1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor hy1
      have hUeq : case1U0 R₁ g g₁ = ⌊y⌋₊ := max_eq_right hfl1
      rw [hUeq]
      have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by positivity)
      have : 2 * (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ)) = 2 * y := by unfold y; ring
      linarith only [h1, hy_ge_half, this]

set_option maxHeartbeats 800000 in
/-- Exact algebraic 4-way decomposition of `case1In2` via gcd grouping + `s1_b_poisson_kloosterman`. -/
theorem case1In2_eq_four_parts {R₁ g K₁ v_a v_f a_odd L_J : ℕ} {a_eff s_a : ℤ} {C_s F' B : ℝ}
    {R_sub : Finset ℕ} {γ_u : ℕ → ℂ} {W_h : ℝ → ℂ}
    (hR₁ : 1 ≤ R₁) (hg1 : 1 ≤ g) (hK₁ : 1 ≤ K₁) (haodd1 : 1 ≤ a_odd)
    (haeff_eq : a_eff = s_a * ((2 : ℕ) ^ v_a * a_odd : ℤ))
    (hRsub : ∀ r' ∈ R_sub, Odd r' ∧ (R₁ : ℝ) / (g : ℝ) ≤ (r' : ℝ) ∧ (r' : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ)) :
    ((case1In2 K₁ v_f a_eff C_s F' B R_sub γ_u W_h : ℝ) : ℂ) =
      case1In2Diag R₁ g K₁ C_s F' B R_sub γ_u W_h +
      case1In2Zero R₁ g K₁ v_f a_eff C_s F' B R_sub γ_u W_h +
      case1In2Tail R₁ g K₁ v_f L_J a_eff C_s F' B R_sub γ_u W_h +
      case1In2Nz R₁ g K₁ v_a v_f a_odd L_J s_a C_s F' B R_sub γ_u W_h := by
  have hcase1_eq :
      ((case1In2 K₁ v_f a_eff C_s F' B R_sub γ_u W_h : ℝ) : ℂ) =
      ∑ g₁ ∈ case1G1Set R₁ g,
        ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊,
          ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            if f.Coprime c then
              ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
                if (g₁ * p.1 * p.2).Coprime c then
                  (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) *
                  (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
                  dispPhiTightS ((f : ℝ) / F') *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                      s1InvPhaseBfi c ((g₁ * p.1 * p.2) * k₂) (case1NInt v_f a_eff f p h₁ h₂)
                else 0
            else 0 := by
    unfold case1In2
    rw [Complex.ofReal_sum]
    have hswap_g1 : ∀ (F_g : ℕ → ℕ → ℕ → ℂ),
        (∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ g₁ ∈ case1G1Set R₁ g, F_g g₁ c f) =
        ∑ g₁ ∈ case1G1Set R₁ g, ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, F_g g₁ c f := by
      intro F_g; simp_rw [Finset.sum_comm (s := (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd) (t := case1G1Set R₁ g)]; exact Finset.sum_comm
    rw [← hswap_g1]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    by_cases hfc : f.Coprime c
    · rw [ite_eq_left hfc, Complex.ofReal_sum]
      simp_rw [ite_eq_left hfc]
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      have hexp_k2 : ∀ k₂ ∈ Finset.Icc 1 (3 * K₁),
          ((((C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s) * dispPhiTight ((f : ℝ) / F') * dispPhi ((k₂ : ℝ) / (K₁ : ℝ)) *
              ‖∑ r₁' ∈ R_sub, γ_u r₁' * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                s1InvPhaseBfi c (r₁' * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h : ℤ))‖ ^ 2 : ℝ) : ℂ)) =
          ∑ g₁ ∈ case1G1Set R₁ g, ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if (g₁ * p.1 * p.2).Coprime c then
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) *
              (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                (dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                  s1InvPhaseBfi c ((g₁ * p.1 * p.2) * k₂) (case1NInt v_f a_eff f p h₁ h₂))
            else 0 := by
        intro k₂ _
        have hnorm : ((‖∑ r₁' ∈ R_sub, γ_u r₁' * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
              s1InvPhaseBfi c (r₁' * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h : ℤ))‖ ^ 2 : ℝ) : ℂ) =
            ∑ r₁' ∈ R_sub, ∑ r₂' ∈ R_sub,
              (γ_u r₁' * starRingEnd ℂ (γ_u r₂')) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                (s1InvPhaseBfi c (r₁' * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₁ : ℤ)) *
                  starRingEnd ℂ (s1InvPhaseBfi c (r₂' * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₂ : ℤ)))) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          simp only [map_sum, map_mul]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r₁' _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂' _ => ?_
          calc (γ_u r₁' * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                  s1InvPhaseBfi c (r₁' * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h : ℤ))) *
                (starRingEnd ℂ (γ_u r₂') * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, starRingEnd ℂ (W_h (h : ℝ)) *
                  starRingEnd ℂ (s1InvPhaseBfi c (r₂' * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h : ℤ))))
              = (γ_u r₁' * starRingEnd ℂ (γ_u r₂')) *
                ((∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h₁ : ℝ) *
                  s1InvPhaseBfi c (r₁' * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₁ : ℤ))) *
                (∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  starRingEnd ℂ (s1InvPhaseBfi c (r₂' * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₂ : ℤ))))) := by ring
            _ = _ := by
                congr 1
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun h₁ _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => by ring
        have hbij_r :
            (∑ r₁' ∈ R_sub, ∑ r₂' ∈ R_sub,
              (γ_u r₁' * starRingEnd ℂ (γ_u r₂')) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                (s1InvPhaseBfi c (r₁' * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₁ : ℤ)) *
                  starRingEnd ℂ (s1InvPhaseBfi c (r₂' * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₂ : ℤ))))) =
            ∑ g₁ ∈ case1G1Set R₁ g, ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
              if (g₁ * p.1 * p.2).Coprime c then
                (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  s1InvPhaseBfi c ((g₁ * p.1 * p.2) * k₂) (case1NInt v_f a_eff f p h₁ h₂)
              else 0 := by
          have hsig :
              (∑ g₁ ∈ case1G1Set R₁ g, ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
                if (g₁ * p.1 * p.2).Coprime c then
                  (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    s1InvPhaseBfi c ((g₁ * p.1 * p.2) * k₂) (case1NInt v_f a_eff f p h₁ h₂)
                else 0) =
              ∑ x ∈ (case1G1Set R₁ g).sigma (fun g₁ => case1PairsOf R₁ g R_sub g₁),
                if (x.1 * x.2.1 * x.2.2).Coprime c then
                  (γ_u (x.1 * x.2.2) * starRingEnd ℂ (γ_u (x.1 * x.2.1))) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    s1InvPhaseBfi c ((x.1 * x.2.1 * x.2.2) * k₂) (case1NInt v_f a_eff f x.2 h₁ h₂)
                else 0 := Finset.sum_sigma' _ _ _
          rw [← Finset.sum_product', hsig]
          refine Finset.sum_bij (fun (r : ℕ × ℕ) _ => ⟨Nat.gcd r.1 r.2, (r.2 / Nat.gcd r.1 r.2, r.1 / Nat.gcd r.1 r.2)⟩)
            ?_ ?_ ?_ ?_
          · intro r hr
            obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hr
            have h1 := hRsub r.1 hr1
            have hr1_pos : 1 ≤ r.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h1; exact Nat.not_odd_zero h1.1
            set g₁ := Nat.gcd r.1 r.2
            have hg1_pos : 1 ≤ g₁ := Nat.gcd_pos_of_pos_left r.2 hr1_pos
            have hg1_mem : g₁ ∈ case1G1Set R₁ g := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg1_pos,
              Nat.le_floor ((by exact_mod_cast Nat.le_of_dvd hr1_pos (Nat.gcd_dvd_left r.1 r.2) : (g₁ : ℝ) ≤ (r.1 : ℝ)).trans h1.2.2)⟩,
              h1.1.of_dvd_nat (Nat.gcd_dvd_left r.1 r.2)⟩
            have hU := case1U0_props hR₁ hg1 hg1_mem
            have hu1_mul : g₁ * (r.1 / g₁) = r.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left r.1 r.2)
            have hu2_mul : g₁ * (r.2 / g₁) = r.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right r.1 r.2)
            have hu_bds : ∀ m ∈ R_sub, g₁ ∣ m → case1U0 R₁ g g₁ ≤ m / g₁ ∧ m / g₁ ≤ 4 * case1U0 R₁ g g₁ := fun m hm hdvd => by
              have hmb := hRsub m hm
              have hmul : (g₁ : ℝ) * ((m / g₁ : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
              have hlo : (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ)) ≤ ((m / g₁ : ℕ) : ℝ) := by
                rw [div_le_iff₀ (by positivity)]
                have := (div_le_iff₀ (by positivity : (0 : ℝ) < (g : ℝ))).mp hmb.2.1
                nlinarith only [this, hmul]
              have hhi : ((m / g₁ : ℕ) : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ)) := by
                rw [le_div_iff₀ (by positivity)]
                have := (le_div_iff₀ (by positivity : (0 : ℝ) < (g : ℝ))).mp hmb.2.2
                nlinarith only [this, hmul]
              have hm_pos : 1 ≤ m / g₁ := Nat.div_pos (Nat.le_of_dvd
                (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmb; exact Nat.not_odd_zero hmb.1) hdvd) hg1_pos
              refine ⟨max_le hm_pos (Nat.floor_le_of_le hlo), ?_⟩
              have : ((m / g₁ : ℕ) : ℝ) ≤ 4 * (case1U0 R₁ g g₁ : ℝ) := by
                have h4 := mul_le_mul_of_nonneg_left hU.2.1 (by norm_num : (0 : ℝ) ≤ 4)
                linarith only [hhi, h4, show 4 * ((R₁ : ℝ) / (2 * (g : ℝ) * (g₁ : ℝ))) = 2 * (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ)) by ring]
              exact_mod_cast this
            have hb1 := hu_bds r.1 hr1 (Nat.gcd_dvd_left r.1 r.2)
            have hb2 := hu_bds r.2 hr2 (Nat.gcd_dvd_right r.1 r.2)
            refine Finset.mem_sigma.mpr ⟨hg1_mem, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr hb2, Finset.mem_Icc.mpr hb1⟩, hu1_mul.symm ▸ hr1, hu2_mul.symm ▸ hr2,
              (Nat.coprime_div_gcd_div_gcd hg1_pos).symm⟩⟩
          · intro r₁ _ r₂ _ heq
            have hg_eq : Nat.gcd r₁.1 r₁.2 = Nat.gcd r₂.1 r₂.2 := congrArg Sigma.fst heq
            have hp_eq : (r₁.2 / Nat.gcd r₁.1 r₁.2, r₁.1 / Nat.gcd r₁.1 r₁.2) =
                (r₂.2 / Nat.gcd r₂.1 r₂.2, r₂.1 / Nat.gcd r₂.1 r₂.2) := eq_of_heq (Sigma.mk.inj heq).2
            have hp1 : r₁.1 / Nat.gcd r₁.1 r₁.2 = r₂.1 / Nat.gcd r₂.1 r₂.2 := congrArg Prod.snd hp_eq
            have hp2 : r₁.2 / Nat.gcd r₁.1 r₁.2 = r₂.2 / Nat.gcd r₂.1 r₂.2 := congrArg Prod.fst hp_eq
            have h1 : r₁.1 = r₂.1 := by
              rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁.1 r₁.2), ← Nat.mul_div_cancel' (Nat.gcd_dvd_left r₂.1 r₂.2),
                hp1, hg_eq]
            have h2 : r₁.2 = r₂.2 := by
              rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁.1 r₁.2), ← Nat.mul_div_cancel' (Nat.gcd_dvd_right r₂.1 r₂.2),
                hp2, hg_eq]
            exact Prod.ext h1 h2
          · intro ⟨g₁, p⟩ hgp
            obtain ⟨hg1m, hpm⟩ := Finset.mem_sigma.mp hgp
            obtain ⟨_, hr1, hr2, hcop⟩ := Finset.mem_filter.mp hpm
            have hg1_pos : 1 ≤ g₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg1m).1).1
            have hgcd : Nat.gcd (g₁ * p.2) (g₁ * p.1) = g₁ := by
              rw [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
            refine ⟨(g₁ * p.2, g₁ * p.1), Finset.mem_product.mpr ⟨hr1, hr2⟩, ?_⟩
            apply Sigma.ext hgcd
            refine heq_of_eq (Prod.ext ?_ ?_)
            · dsimp only; rw [hgcd, Nat.mul_div_cancel_left _ hg1_pos]
            · dsimp only; rw [hgcd, Nat.mul_div_cancel_left _ hg1_pos]
          · intro r _
            set g₁ := Nat.gcd r.1 r.2
            set u₁ := r.1 / g₁
            set u₂ := r.2 / g₁
            have hr1_eq : r.1 = g₁ * u₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r.1 r.2)).symm
            have hr2_eq : r.2 = g₁ * u₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r.1 r.2)).symm
            have hcomm : g₁ * u₁ * u₂ = g₁ * u₂ * u₁ := by ring
            rw [hr1_eq, hr2_eq]
            by_cases hcop : (g₁ * u₂ * u₁).Coprime c
            · rw [ite_eq_left hcop]; congr 1
              refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
              congr 1; unfold case1NInt
              have hs := s1InvPhaseBfi_mul_conj_lcm_ite hc1 (c := g₁) (u₁ := u₁) (u₂ := u₂) (b := k₂)
                (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ)) (h₁ : ℤ) (h₂ : ℤ)
              rw [hcomm, ite_eq_left hcop] at hs; exact hs
            · rw [ite_eq_right hcop]
              suffices h0 : (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  (s1InvPhaseBfi c (g₁ * u₁ * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₁ : ℤ)) *
                    starRingEnd ℂ (s1InvPhaseBfi c (g₁ * u₂ * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₂ : ℤ))))) = 0 by
                rw [h0, mul_zero]
              refine Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun h₂ _ => ?_
              have hs := s1InvPhaseBfi_mul_conj_lcm_ite hc1 (c := g₁) (u₁ := u₁) (u₂ := u₂) (b := k₂)
                (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ)) (h₁ : ℤ) (h₂ : ℤ)
              rw [hcomm, ite_eq_right hcop] at hs; rw [hs, mul_zero]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, hnorm, hbij_r]
        simp_rw [← dispPhiS_apply, ← dispPhiTightS_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun p _ => ?_
        by_cases hcop : (g₁ * p.1 * p.2).Coprime c
        · rw [ite_eq_left hcop, ite_eq_left hcop, Finset.mul_sum]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => by ring
        · rw [ite_eq_right hcop, ite_eq_right hcop, mul_zero]
      rw [Finset.sum_congr rfl hexp_k2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hcop : (g₁ * p.1 * p.2).Coprime c
      · simp_rw [ite_eq_left hcop, ← Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => (Finset.mul_sum _ _ _).symm
      · simp_rw [ite_eq_right hcop, Finset.sum_const_zero]
    · rw [ite_eq_right hfc, Complex.ofReal_zero]
      exact (Finset.sum_eq_zero fun _ _ => ite_eq_right hfc).symm
  rw [hcase1_eq]
  unfold case1In2Diag case1In2Zero case1In2Tail case1In2Nz
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g₁ _ => ?_
  have hneg_swap : ∀ (k_j : ℕ) (s_j : ℤ),
      case1In2NzPiece R₁ g K₁ v_a v_f a_odd C_s F' B R_sub g₁ k_j s_j (-s_a)
        (fun p => γ_u (g₁ * p.1) * starRingEnd ℂ (γ_u (g₁ * p.2))) (fun x => starRingEnd ℂ (W_h x)) W_h =
      ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊,
        ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          if f.Coprime c then
            ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
              if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
                letI : NeZero c := ⟨hcop.2⟩
                (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) *
                (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
                dispPhiTightS ((f : ℝ) / F') *
                (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if p.1 * h₁ < p.2 * h₂ then
                      W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                      kloostermanSum c ((s_j * (j : ℤ) : ℤ) : ZMod c)
                        ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) *
                          (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                    else 0
              else 0
          else 0 := by
    intro k_j s_j; unfold case1In2NzPiece
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f _ => ?_
    by_cases hfc : f.Coprime c
    · rw [ite_eq_left hfc, ite_eq_left hfc]
      refine Finset.sum_bij (fun p _ => (p.2, p.1))
        (fun p hp => by
          obtain ⟨hP, h1, h2, hcop⟩ := Finset.mem_filter.mp hp
          obtain ⟨hP1, hP2⟩ := Finset.mem_product.mp hP
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP2, hP1⟩, h2, h1, hcop.symm⟩)
        (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1), by
          obtain ⟨hP, h1, h2, hcop⟩ := Finset.mem_filter.mp hp
          obtain ⟨hP1, hP2⟩ := Finset.mem_product.mp hP
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP2, hP1⟩, h2, h1, hcop.symm⟩, rfl⟩)
        (fun p _ => ?_)
      have hmul_eq : g₁ * p.1 * p.2 = g₁ * p.2 * p.1 := by ring
      by_cases hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0
      · have hcop' : (g₁ * p.2 * p.1).Coprime c ∧ c ≠ 0 := hmul_eq ▸ hcop
        rw [dite_eq_left hcop, dite_eq_left hcop']
        have : NeZero c := ⟨hcop.2⟩
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
        have hiff : a_odd * p.1 * h₂ > a_odd * p.2 * h₁ ↔ p.2 * h₁ < p.1 * h₂ := by
          constructor
          · intro h
            have h1 : a_odd * (p.2 * h₁) = a_odd * p.2 * h₁ := by ring
            have h2 : a_odd * (p.1 * h₂) = a_odd * p.1 * h₂ := by ring
            exact Nat.lt_of_mul_lt_mul_left (by omega : a_odd * (p.2 * h₁) < a_odd * (p.1 * h₂))
          · intro h
            calc a_odd * p.2 * h₁ = a_odd * (p.2 * h₁) := by ring
              _ < a_odd * (p.1 * h₂) := Nat.mul_lt_mul_of_pos_left h haodd1
              _ = a_odd * p.1 * h₂ := by ring
        by_cases hlt : p.2 * h₁ < p.1 * h₂
        · rw [ite_eq_left (hiff.mpr hlt), ite_eq_left hlt]
          have hN_eq : (-s_a) * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
              ((a_odd * p.1 * h₂ - a_odd * p.2 * h₁ : ℕ) : ℤ) = case1NInt v_f a_eff f (p.2, p.1) h₁ h₂ := by
            unfold case1NInt; rw [haeff_eq]
            have hle : a_odd * p.2 * h₁ ≤ a_odd * p.1 * h₂ := (hiff.mpr hlt).le
            rw [Nat.cast_sub hle, pow_add]; push_cast; ring
          have hu_eq : ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1 = ZMod.unitOfCoprime (g₁ * p.2 * p.1) hcop'.1 := by
            ext; simp [ZMod.coe_unitOfCoprime, hmul_eq]
          rw [hN_eq, hu_eq]; ring
        · rw [ite_eq_right (fun h => hlt (hiff.mp h)), ite_eq_right hlt]
      · have hcop' : ¬ ((g₁ * p.2 * p.1).Coprime c ∧ c ≠ 0) := fun hc => hcop (hmul_eq.symm ▸ hc)
        rw [dite_eq_right hcop, dite_eq_right hcop']
    · rw [ite_eq_right hfc, ite_eq_right hfc]
  have hpos_rew : ∀ (k_j : ℕ) (s_j : ℤ),
      case1In2NzPiece R₁ g K₁ v_a v_f a_odd C_s F' B R_sub g₁ k_j s_j s_a
        (fun p => γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) W_h (fun x => starRingEnd ℂ (W_h x)) =
      ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊,
        ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          if f.Coprime c then
            ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
              if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
                letI : NeZero c := ⟨hcop.2⟩
                (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) *
                (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
                dispPhiTightS ((f : ℝ) / F') *
                (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if p.2 * h₂ < p.1 * h₁ then
                      W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                      kloostermanSum c ((s_j * (j : ℤ) : ℤ) : ZMod c)
                        ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) *
                          (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                    else 0
              else 0
          else 0 := by
    intro k_j s_j; unfold case1In2NzPiece
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f _ => ?_
    by_cases hfc : f.Coprime c
    · rw [ite_eq_left hfc, ite_eq_left hfc]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0
      · rw [dite_eq_left hcop, dite_eq_left hcop]
        have : NeZero c := ⟨hcop.2⟩
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
        have hiff : a_odd * p.1 * h₁ > a_odd * p.2 * h₂ ↔ p.2 * h₂ < p.1 * h₁ := by
          constructor
          · intro h
            have h1 : a_odd * (p.2 * h₂) = a_odd * p.2 * h₂ := by ring
            have h2 : a_odd * (p.1 * h₁) = a_odd * p.1 * h₁ := by ring
            exact Nat.lt_of_mul_lt_mul_left (by omega : a_odd * (p.2 * h₂) < a_odd * (p.1 * h₁))
          · intro h
            calc a_odd * p.2 * h₂ = a_odd * (p.2 * h₂) := by ring
              _ < a_odd * (p.1 * h₁) := Nat.mul_lt_mul_of_pos_left h haodd1
              _ = a_odd * p.1 * h₁ := by ring
        by_cases hlt : p.2 * h₂ < p.1 * h₁
        · rw [ite_eq_left (hiff.mpr hlt), ite_eq_left hlt]
          have hN_eq : s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
              ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) = case1NInt v_f a_eff f p h₁ h₂ := by
            unfold case1NInt; rw [haeff_eq]
            rw [Nat.cast_sub (hiff.mpr hlt).le, pow_add]; push_cast; ring
          rw [hN_eq]
        · rw [ite_eq_right (fun h => hlt (hiff.mp h)), ite_eq_right hlt]
      · rw [dite_eq_right hcop, dite_eq_right hcop]
    · rw [ite_eq_right hfc, ite_eq_right hfc]
  simp_rw [hpos_rew, hneg_swap]
  have hmerge_k : ∀ k_j ∈ Finset.range (L_J + 1),
      ((∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.2 * h₂ < p.1 * h₁ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0) +
       (∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((-1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.2 * h₂ < p.1 * h₁ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((-1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0) +
       (∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.1 * h₁ < p.2 * h₂ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0) +
       (∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((-1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.1 * h₁ < p.2 * h₂ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((-1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0)) =
      ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
        ((if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.2 * h₂ < p.1 * h₁ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0) +
         (if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((-1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.2 * h₂ < p.1 * h₁ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((-1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0) +
         (if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.1 * h₁ < p.2 * h₂ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0) +
         (if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((-1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.1 * h₁ < p.2 * h₂ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((-1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0)) := fun k_j _ => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hmerge_k, Finset.sum_comm (s := Finset.range (L_J + 1))]
  have hsw_f : ∀ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊,
      (∑ k_j ∈ Finset.range (L_J + 1), ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
        ((if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.2 * h₂ < p.1 * h₁ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0) +
         (if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((-1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.2 * h₂ < p.1 * h₁ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((-1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0) +
         (if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.1 * h₁ < p.2 * h₂ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0) +
         (if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((-1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.1 * h₁ < p.2 * h₂ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((-1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0))) =
      ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ k_j ∈ Finset.range (L_J + 1),
        ((if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.2 * h₂ < p.1 * h₁ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0) +
         (if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((-1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.2 * h₂ < p.1 * h₁ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((-1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0) +
         (if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.1 * h₁ < p.2 * h₂ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0) +
         (if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, 𝓕 (dispPhiS : ℝ → ℂ) (((-1 : ℤ) : ℝ) * (j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.1 * h₁ < p.2 * h₂ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c (((-1 : ℤ) * (j : ℤ) : ℤ) : ZMod c) ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                  else 0
            else 0 else 0)) := fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hsw_f, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
  have hcnz : c ≠ 0 := by omega
  by_cases hfc : f.Coprime c
  · simp_rw [ite_eq_left hfc]
    conv_rhs =>
      rhs
      arg 2
      ext k_j
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.range (L_J + 1)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hcop : (g₁ * p.1 * p.2).Coprime c
    · have hcop2 : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 := ⟨hcop, hcnz⟩
      simp_rw [ite_eq_left hcop, dite_eq_left hcop2]
      have : NeZero c := ⟨hcnz⟩
      have hnz_pull :
          (∑ k_j ∈ Finset.range (L_J + 1),
            (((γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) ((((1 : ℤ) : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.2 * h₂ < p.1 * h₁ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c ((1 * (j : ℤ) : ℤ) : ZMod c)
                      ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop)⁻¹ : ZMod c))
                  else 0) +
             ((γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) ((((-1 : ℤ) : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.2 * h₂ < p.1 * h₁ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c ((-1 * (j : ℤ) : ℤ) : ZMod c)
                      ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop)⁻¹ : ZMod c))
                  else 0) +
             ((γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) ((((1 : ℤ) : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.1 * h₁ < p.2 * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c ((1 * (j : ℤ) : ℤ) : ZMod c)
                      ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop)⁻¹ : ZMod c))
                  else 0) +
             ((γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) ((((-1 : ℤ) : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.1 * h₁ < p.2 * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c ((-1 * (j : ℤ) : ℤ) : ZMod c)
                      ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop)⁻¹ : ZMod c))
                  else 0))) =
          (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
            dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if p.1 * h₁ ≠ p.2 * h₂ then
                let N' : ZMod c := (case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop)⁻¹ : ZMod c)
                let F_j : ℤ → ℂ := fun j => 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * kloostermanSum c (j : ZMod c) N'
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ∑ k_j ∈ Finset.range (L_J + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ)))
              else 0 := by
        simp_rw [← mul_add, ← Finset.mul_sum]
        congr 1
        have h1 : ∀ k_j,
            ((∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) ((((1 : ℤ) : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.2 * h₂ < p.1 * h₁ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c ((1 * (j : ℤ) : ℤ) : ZMod c)
                      ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop)⁻¹ : ZMod c))
                  else 0) +
             (∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) ((((-1 : ℤ) : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.2 * h₂ < p.1 * h₁ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c ((-1 * (j : ℤ) : ℤ) : ZMod c)
                      ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop)⁻¹ : ZMod c))
                  else 0) +
             (∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) ((((1 : ℤ) : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.1 * h₁ < p.2 * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c ((1 * (j : ℤ) : ℤ) : ZMod c)
                      ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop)⁻¹ : ZMod c))
                  else 0) +
             (∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) ((((-1 : ℤ) : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (c : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if p.1 * h₁ < p.2 * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum c ((-1 * (j : ℤ) : ℤ) : ZMod c)
                      ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop)⁻¹ : ZMod c))
                  else 0)) =
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if p.1 * h₁ ≠ p.2 * h₂ then
                let N' : ZMod c := (case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop)⁻¹ : ZMod c)
                let F_j : ℤ → ℂ := fun j => 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * kloostermanSum c (j : ZMod c) N'
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ)))
              else 0 := fun k_j => by
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          conv_lhs =>
            arg 2; ext j
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            arg 2; ext h₁
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => ?_
          by_cases heq : p.1 * h₁ = p.2 * h₂
          · have h1' : ¬ (p.2 * h₂ < p.1 * h₁) := by omega
            have h2' : ¬ (p.1 * h₁ < p.2 * h₂) := by omega
            rw [ite_eq_right (not_not.mpr heq)]
            exact Finset.sum_eq_zero fun j _ => by simp [h1', h2']
          · rw [ite_eq_left heq]
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases lt_or_gt_of_ne heq with hlt | hgt
            · have h1' : ¬ (p.2 * h₂ < p.1 * h₁) := by omega
              simp only [ite_eq_right h1', ite_eq_left hlt, mul_zero, zero_add, one_mul, Int.cast_neg,
                Int.cast_one, neg_mul, Int.cast_natCast]
              ring
            · have h2' : ¬ (p.1 * h₁ < p.2 * h₂) := by omega
              simp only [ite_eq_left hgt, ite_eq_right h2', mul_zero, add_zero, one_mul, Int.cast_neg,
                Int.cast_one, neg_mul, Int.cast_natCast]
              ring
        simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => ?_
        by_cases hne : p.1 * h₁ ≠ p.2 * h₂
        · simp_rw [ite_eq_left hne, ← Finset.mul_sum]
        · simp_rw [ite_eq_right hne, Finset.sum_const_zero]
      rw [hnz_pull]
      have h3add :
          ((γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
            dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if p.1 * h₁ ≠ p.2 * h₂ then
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                𝓕 (dispPhiS : ℝ → ℂ) 0 *
                kloostermanSum c 0 ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop)⁻¹ : ZMod c))
              else 0) +
          ((γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
            dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if p.1 * h₁ ≠ p.2 * h₂ then
                let N' : ZMod c := (case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop)⁻¹ : ZMod c)
                let F_j : ℤ → ℂ := fun j => 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * kloostermanSum c (j : ZMod c) N'
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ((∑' j : ℤ, F_j j) - F_j 0 -
                  ∑ k_j ∈ Finset.range (L_J + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                    dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
              else 0) +
          ((γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
            dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if p.1 * h₁ ≠ p.2 * h₂ then
                let N' : ZMod c := (case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop)⁻¹ : ZMod c)
                let F_j : ℤ → ℂ := fun j => 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * kloostermanSum c (j : ZMod c) N'
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ∑ k_j ∈ Finset.range (L_J + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ)))
              else 0) =
          (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
            dispPhiTightS ((f : ℝ) / F') *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if p.1 * h₁ ≠ p.2 * h₂ then
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                  s1InvPhaseBfi c ((g₁ * p.1 * p.2) * k₂) (case1NInt v_f a_eff f p h₁ h₂)
              else 0 := by
        simp_rw [← mul_add, ← Finset.sum_add_distrib]
        rw [mul_assoc _ (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ), Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => ?_
        by_cases hne : p.1 * h₁ ≠ p.2 * h₂
        · rw [ite_eq_left hne, ite_eq_left hne, ite_eq_left hne, ite_eq_left hne]
          have hpk := s1_b_poisson_kloosterman hK₁ hc1 hcop (case1NInt v_f a_eff f p h₁ h₂)
          rw [hpk]
          simp only [Int.cast_zero, zero_mul, zero_div, Complex.ofReal_div, Complex.ofReal_natCast]
          ring
        · rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hne, ite_eq_right hne, add_zero, add_zero, mul_zero]
      rw [add_assoc, add_assoc]
      conv_rhs => rhs; rw [← add_assoc, h3add]
      rw [← mul_add]
      congr 1; simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      by_cases heq : p.1 * h₁ = p.2 * h₂
      · rw [ite_eq_left heq, ite_eq_right (not_not.mpr heq), add_zero]
        unfold case1NInt
        have h0 : (p.1 : ℤ) * (h₁ : ℤ) - (p.2 : ℤ) * (h₂ : ℤ) = 0 := by
          have : ((p.1 * h₁ : ℕ) : ℤ) = ((p.2 * h₂ : ℕ) : ℤ) := by exact_mod_cast heq
          push_cast at this; linarith only [this]
        rw [h0, mul_zero]
      · rw [ite_eq_right heq, ite_eq_left heq, zero_add]
    · have hcop2 : ¬ ((g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0) := fun hc => hcop hc.1
      simp_rw [ite_eq_right hcop, dite_eq_right hcop2, add_zero, Finset.sum_const_zero, add_zero]
  · simp_rw [ite_eq_right hfc, add_zero, Finset.sum_const_zero, add_zero]

end
end Bfi47
