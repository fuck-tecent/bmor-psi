import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalf
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfMain
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfAssemble
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfFinal
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfTheorem

open scoped BigOperators Classical
open Finset Filter Topology MeasureTheory ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: Truncated Fourier Sum Bound on a Dyadic Shell `(D0, 2 D0]` -/

set_option maxHeartbeats 800000 in
/-- Uniform bound on the truncated `smoothStep4` Fourier sum over a dyadic shell `d ∈ (D0, 2 D0]`
for any constant `a0` and monotone-decreasing family `b0 d l` with variation bounded by `√(X - l^2)/(2 d)`. -/
lemma dyadic_fourier_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (X D0 : ℕ) (a0 : ℝ) (b0 : ℕ → ℕ → ℝ),
      1000 ≤ X →
      (X : ℝ) ^ (1 / 4 : ℝ) ≤ (D0 : ℝ) → (D0 : ℝ) ≤ (X : ℝ) ^ (56 / 100 : ℝ) →
      (∀ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus,
        ∀ l ∈ Finset.Icc 1 (Nat.sqrt X - 1),
          0 ≤ b0 d l - b0 d (l + 1) ∧
          b0 d l - b0 d (l + 1) ≤
            (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2)) /
              (2 * (d : ℝ))) →
      let δ : ℝ := (X : ℝ) ^ (-(85 / 1000 : ℝ))
      let H1 : ℕ := max 1 ⌊(X : ℝ) ^ (12 / 100 : ℝ)⌋₊
      let L : ℕ := Nat.sqrt X
      let Hset : Finset ℤ := (Finset.Icc (-(H1 : ℤ)) (H1 : ℤ)).filter (· ≠ 0)
      ∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus,
        ‖∑ r ∈ (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0),
          ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
            ((vonMangoldt l : ℝ) : ℂ) *
              ∑ h ∈ Hset, stepCoeff a0 (b0 d l) h * (boxMult δ h) ^ 4 *
                e1 ((h : ℝ) * (((r * ((d + 1) / 2) * l : ℕ) : ℝ) / (d : ℝ)))‖ ≤
        C * (X : ℝ) ^ (985 / 1000 : ℝ) := by
  obtain ⟨Cls, hCls, hls⟩ := dyadic_exp_sum_l1_bound
  obtain ⟨Klog2, hKlog2, hlog2⟩ := log_pow_le_rpow 2 (ε := 1 / 100) (by norm_num)
  obtain ⟨Klog1, hKlog1, hlog1⟩ := log_pow_le_rpow 1 (ε := 1 / 100) (by norm_num)
  refine ⟨20 * Cls * (Klog2 + Klog1) + 1, by positivity,
    fun X D0 a0 b0 hX hD0_lo hD0_hi hb0 => ?_⟩
  dsimp only
  set δ : ℝ := (X : ℝ) ^ (-(85 / 1000 : ℝ))
  set H1 : ℕ := max 1 ⌊(X : ℝ) ^ (12 / 100 : ℝ)⌋₊
  set L : ℕ := Nat.sqrt X
  set Hset : Finset ℤ := (Finset.Icc (-(H1 : ℤ)) (H1 : ℤ)).filter (· ≠ 0)
  set I := ((Finset.Ioc D0 (2 * D0)).filter IsGoodModulus).sigma
    (fun d => (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0))
  set c : ℕ → ℂ := fun l => if l % 2 = 1 then ((vonMangoldt l : ℝ) : ℂ) else 0
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hL1 : 1 ≤ L := Nat.le_sqrt.2 (by omega)
  have hD0X : D0 ≤ X := by
    have h1 : (D0 : ℝ) ≤ (X : ℝ) := hD0_hi.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (show (56 / 100 : ℝ) ≤ 1 by norm_num))
    exact_mod_cast h1
  have hD0_ge1 : 1 ≤ D0 := by
    have : (1 : ℝ) ≤ (D0 : ℝ) := (Real.one_le_rpow hX1 (by norm_num)).trans hD0_lo
    exact_mod_cast this
  have hD0pos : (0 : ℝ) < (D0 : ℝ) := by exact_mod_cast (by omega : 0 < D0)
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hXpos _
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    rw [Real.rpow_neg hXpos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hX1 (by norm_num))
  have hH1_le_X : H1 ≤ X := by
    have h1 : (X : ℝ) ^ (12 / 100 : ℝ) ≤ (X : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 (show (12 / 100 : ℝ) ≤ 1 by norm_num)
    have h2 : ⌊(X : ℝ) ^ (12 / 100 : ℝ)⌋₊ ≤ X := Nat.floor_le_of_le h1
    dsimp only [H1]; omega
  -- Swap sums and split stepCoeff a0 (b0 d l) h into b0-term and a0-term
  let θh (h : ℤ) (p : Σ _d : ℕ, ℕ) : ℝ :=
    ((h : ℝ) * ((p.2 * ((p.1 + 1) / 2) : ℕ) : ℝ)) / (p.1 : ℝ)
  have hstep_tri :
      ∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus,
        ‖∑ r ∈ (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0),
          ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
            ((vonMangoldt l : ℝ) : ℂ) *
              ∑ h ∈ Hset, stepCoeff a0 (b0 d l) h * (boxMult δ h) ^ 4 *
                e1 ((h : ℝ) * (((r * ((d + 1) / 2) * l : ℕ) : ℝ) / (d : ℝ)))‖ ≤
      ∑ h ∈ Hset, (‖boxMult δ h‖ ^ 4 / (2 * Real.pi * |(h : ℝ)|)) *
        (∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L, (c l * e1 ((l : ℝ) * θh h p)) * e1 (-(h : ℝ) * b0 p.1 l)‖ +
         ∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L, c l * e1 ((l : ℝ) * θh h p)‖) := by
    -- First pull ∑_{r} outside norm, combine into ∑_{p ∈ I}, then swap ∑_{h ∈ Hset} outside!
    have h1 : ∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus,
          ‖∑ r ∈ (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0),
            ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
              ((vonMangoldt l : ℝ) : ℂ) *
                ∑ h ∈ Hset, stepCoeff a0 (b0 d l) h * (boxMult δ h) ^ 4 *
                  e1 ((h : ℝ) * (((r * ((d + 1) / 2) * l : ℕ) : ℝ) / (d : ℝ)))‖ ≤
        ∑ p ∈ I, ∑ h ∈ Hset,
          ‖∑ l ∈ Finset.Icc 1 L, c l * stepCoeff a0 (b0 p.1 l) h * (boxMult δ h) ^ 4 *
              e1 ((l : ℝ) * θh h p)‖ := by
      calc _ ≤ ∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus,
                ∑ r ∈ (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0),
                  ‖∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
                    ((vonMangoldt l : ℝ) : ℂ) *
                      ∑ h ∈ Hset, stepCoeff a0 (b0 d l) h * (boxMult δ h) ^ 4 *
                        e1 ((h : ℝ) * (((r * ((d + 1) / 2) * l : ℕ) : ℝ) / (d : ℝ)))‖ :=
              Finset.sum_le_sum fun d _ => norm_sum_le _ _
        _ = ∑ p ∈ I, ‖∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
                ((vonMangoldt l : ℝ) : ℂ) *
                  ∑ h ∈ Hset, stepCoeff a0 (b0 p.1 l) h * (boxMult δ h) ^ 4 *
                    e1 ((h : ℝ) * (((p.2 * ((p.1 + 1) / 2) * l : ℕ) : ℝ) / (p.1 : ℝ)))‖ := by
              dsimp only [I]; rw [Finset.sum_sigma]
        _ ≤ ∑ p ∈ I, ∑ h ∈ Hset,
              ‖∑ l ∈ Finset.Icc 1 L, c l * stepCoeff a0 (b0 p.1 l) h * (boxMult δ h) ^ 4 *
                e1 ((l : ℝ) * θh h p)‖ := by
              refine Finset.sum_le_sum fun p _ => ?_
              have hswap : (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
                    ((vonMangoldt l : ℝ) : ℂ) *
                      ∑ h ∈ Hset, stepCoeff a0 (b0 p.1 l) h * (boxMult δ h) ^ 4 *
                        e1 ((h : ℝ) * (((p.2 * ((p.1 + 1) / 2) * l : ℕ) : ℝ) / (p.1 : ℝ)))) =
                  ∑ h ∈ Hset, ∑ l ∈ Finset.Icc 1 L,
                    c l * stepCoeff a0 (b0 p.1 l) h * (boxMult δ h) ^ 4 * e1 ((l : ℝ) * θh h p) := by
                have hfilt : ∀ g : ℕ → ℂ, (∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
                      ((vonMangoldt l : ℝ) : ℂ) * g l) = ∑ l ∈ Finset.Icc 1 L, c l * g l := by
                  intro g; rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun l _ => by dsimp only [c]; split_ifs <;> ring
                rw [hfilt]
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun l _ => ?_
                have harg : (h : ℝ) * (((p.2 * ((p.1 + 1) / 2) * l : ℕ) : ℝ) / (p.1 : ℝ)) =
                    (l : ℝ) * θh h p := by
                  dsimp only [θh]; push_cast; ring
                rw [harg]; ring
              rw [hswap]
              exact norm_sum_le _ _
    refine h1.trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun h hh => ?_
    have hh_ne : h ≠ 0 := (Finset.mem_filter.1 hh).2
    have hden_norm : ‖(((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I)‖ = 2 * Real.pi * |(h : ℝ)| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hfact : (∑ l ∈ Finset.Icc 1 L, c l * stepCoeff a0 (b0 p.1 l) h * (boxMult δ h) ^ 4 *
          e1 ((l : ℝ) * θh h p)) =
        ((boxMult δ h) ^ 4 / (((-2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I)) *
          ((∑ l ∈ Finset.Icc 1 L, (c l * e1 ((l : ℝ) * θh h p)) * e1 (-(h : ℝ) * b0 p.1 l)) -
            e1 (-(h : ℝ) * a0) * ∑ l ∈ Finset.Icc 1 L, c l * e1 ((l : ℝ) * θh h p)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [stepCoeff, hh_ne, ↓reduceIte]; ring
    rw [hfact, norm_mul, norm_div, norm_pow, hden_norm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖(∑ l ∈ Finset.Icc 1 L, (c l * e1 ((l : ℝ) * θh h p)) * e1 (-(h : ℝ) * b0 p.1 l)) -
            e1 (-(h : ℝ) * a0) * ∑ l ∈ Finset.Icc 1 L, c l * e1 ((l : ℝ) * θh h p)‖
        ≤ ‖∑ l ∈ Finset.Icc 1 L, (c l * e1 ((l : ℝ) * θh h p)) * e1 (-(h : ℝ) * b0 p.1 l)‖ +
          ‖e1 (-(h : ℝ) * a0) * ∑ l ∈ Finset.Icc 1 L, c l * e1 ((l : ℝ) * θh h p)‖ := norm_sub_le _ _
      _ = ‖∑ l ∈ Finset.Icc 1 L, (c l * e1 ((l : ℝ) * θh h p)) * e1 (-(h : ℝ) * b0 p.1 l)‖ +
          ‖∑ l ∈ Finset.Icc 1 L, c l * e1 ((l : ℝ) * θh h p)‖ := by
          rw [norm_mul, norm_e1, one_mul]
  -- Apply Abel summation to the b0-term for every h ∈ Hset and p ∈ I!
  have habel_h : ∀ h ∈ Hset,
      (∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L, (c l * e1 ((l : ℝ) * θh h p)) * e1 (-(h : ℝ) * b0 p.1 l)‖) ≤
      Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ) +
      Real.pi * |(h : ℝ)| * Cls * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ) := by
    intro h hh
    have hh_ne : h ≠ 0 := (Finset.mem_filter.1 hh).2
    have hh1 : 1 ≤ h.natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hh_ne)
    have hhX : h.natAbs ≤ X := by
      have hmem := Finset.mem_Icc.1 (Finset.mem_filter.1 hh).1
      have : h.natAbs ≤ H1 := by omega
      exact this.trans hH1_le_X
    have hpt_p : ∀ p ∈ I,
        ‖∑ l ∈ Finset.Icc 1 L, (c l * e1 ((l : ℝ) * θh h p)) * e1 (-(h : ℝ) * b0 p.1 l)‖ ≤
        ‖∑ k ∈ Finset.Icc 1 L, c k * e1 ((k : ℝ) * θh h p)‖ +
        ∑ l ∈ Finset.Icc 1 (L - 1), ‖∑ k ∈ Finset.Icc 1 l, c k * e1 ((k : ℝ) * θh h p)‖ *
          ((Real.pi * |(h : ℝ)| / (D0 : ℝ)) *
            (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2))) := by
      intro p hp
      have hab := abel_summation_Icc L hL1 (fun l => c l * e1 ((l : ℝ) * θh h p))
        (fun l => e1 (-(h : ℝ) * b0 p.1 l))
      rw [norm_e1, mul_one] at hab
      refine hab.trans (add_le_add le_rfl (Finset.sum_le_sum fun l hl => ?_))
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hd_mem := (Finset.mem_sigma.1 hp).1
      have hd_gt : D0 < p.1 := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hd_mem).1).1
      have hd_ge : (D0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hd_gt.le
      have hb_l := hb0 p.1 hd_mem l hl
      have hlip := norm_e1_sub_e1_le (-(h : ℝ) * b0 p.1 l) (-(h : ℝ) * b0 p.1 (l + 1))
      have hsub_abs : |-(h : ℝ) * b0 p.1 l - -(h : ℝ) * b0 p.1 (l + 1)| =
          |(h : ℝ)| * (b0 p.1 l - b0 p.1 (l + 1)) := by
        rw [show -(h : ℝ) * b0 p.1 l - -(h : ℝ) * b0 p.1 (l + 1) = -(h : ℝ) * (b0 p.1 l - b0 p.1 (l + 1)) by ring,
          abs_mul, abs_neg, abs_of_nonneg hb_l.1]
      rw [hsub_abs] at hlip
      have hsqrt_nn : 0 ≤ Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2) := by
        have hle : (X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) - (l : ℝ) ^ 2 := by
          have : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ l
          nlinarith
        linarith [Real.sqrt_le_sqrt hle]
      have hdiv_d : (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2)) / (2 * (p.1 : ℝ)) ≤
          (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2)) / (2 * (D0 : ℝ)) :=
        div_le_div_of_nonneg_left hsqrt_nn (by positivity) (by linarith)
      calc ‖e1 (-(h : ℝ) * b0 p.1 l) - e1 (-(h : ℝ) * b0 p.1 (l + 1))‖
          ≤ 2 * Real.pi * (|(h : ℝ)| * (b0 p.1 l - b0 p.1 (l + 1))) := hlip
        _ ≤ 2 * Real.pi * (|(h : ℝ)| *
              ((Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2)) / (2 * (D0 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb_l.2.trans hdiv_d) (abs_nonneg _)) (by positivity)
        _ = (Real.pi * |(h : ℝ)| / (D0 : ℝ)) *
              (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2)) := by ring
    -- Sum hpt_p over p ∈ I and swap ∑_{p ∈ I} inside ∑_{l=1}^{L-1}!
    have hls_L := hls X D0 L h (by omega) hD0_lo hD0X le_rfl hh1 hhX
    have htel : ∑ l ∈ Finset.Icc 1 (L - 1),
        (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2)) ≤ Real.sqrt (X : ℝ) := by
      have hid : ∀ n : ℕ, ∑ l ∈ Finset.Icc 1 n,
          (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2)) =
          Real.sqrt ((X : ℝ) - 1) - Real.sqrt ((X : ℝ) - ((n + 1 : ℕ) : ℝ) ^ 2) := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih]; ring
      rw [hid (L - 1)]
      have h1 : Real.sqrt ((X : ℝ) - 1) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have h2 : 0 ≤ Real.sqrt ((X : ℝ) - ((L - 1 + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_nonneg _
      linarith
    calc ∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L, (c l * e1 ((l : ℝ) * θh h p)) * e1 (-(h : ℝ) * b0 p.1 l)‖
        ≤ (∑ p ∈ I, ‖∑ k ∈ Finset.Icc 1 L, c k * e1 ((k : ℝ) * θh h p)‖) +
          ∑ l ∈ Finset.Icc 1 (L - 1),
            (∑ p ∈ I, ‖∑ k ∈ Finset.Icc 1 l, c k * e1 ((k : ℝ) * θh h p)‖) *
              ((Real.pi * |(h : ℝ)| / (D0 : ℝ)) *
                (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2))) := by
          calc _ ≤ ∑ p ∈ I, (‖∑ k ∈ Finset.Icc 1 L, c k * e1 ((k : ℝ) * θh h p)‖ +
                  ∑ l ∈ Finset.Icc 1 (L - 1), ‖∑ k ∈ Finset.Icc 1 l, c k * e1 ((k : ℝ) * θh h p)‖ *
                    ((Real.pi * |(h : ℝ)| / (D0 : ℝ)) *
                      (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2)))) :=
                Finset.sum_le_sum hpt_p
            _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_comm]
                congr 1; refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
      _ ≤ Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ) +
          ∑ l ∈ Finset.Icc 1 (L - 1),
            (Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) *
              ((Real.pi * |(h : ℝ)| / (D0 : ℝ)) *
                (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2))) := by
          refine add_le_add hls_L (Finset.sum_le_sum fun l hl => ?_)
          have hl_le : l ≤ L := by have := (Finset.mem_Icc.1 hl).2; omega
          have hsqrt_nn : 0 ≤ Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2) := by
            have : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ l
            linarith [Real.sqrt_le_sqrt (show (X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) - (l : ℝ) ^ 2 by nlinarith)]
          exact mul_le_mul_of_nonneg_right (hls X D0 l h (by omega) hD0_lo hD0X hl_le hh1 hhX) (by positivity)
      _ = Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ) +
          (Real.pi * |(h : ℝ)| * Cls * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) *
            ∑ l ∈ Finset.Icc 1 (L - 1),
              (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) - Real.sqrt ((X : ℝ) - ((l + 1 : ℕ) : ℝ) ^ 2)) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by field_simp [hD0pos.ne']
      _ ≤ Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ) +
          (Real.pi * |(h : ℝ)| * Cls * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) * Real.sqrt (X : ℝ) :=
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left htel (by have := Real.log_nonneg hX1; positivity)))
      _ = Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ) +
          Real.pi * |(h : ℝ)| * Cls * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ) := by ring
  -- Combine hstep_tri, habel_h, harmonic bound ∑_{h ∈ Hset} 1/|h| ≤ 4 * log X, and sum_boxMult_pow_four_le!
  have hharm : ∑ h ∈ Hset, (1 : ℝ) / |(h : ℝ)| ≤ 4 * Real.log (X : ℝ) := by
    have hdisj : Disjoint ((Finset.Icc 1 H1).image (fun k : ℕ => (k : ℤ)))
        ((Finset.Icc 1 H1).image (fun k : ℕ => -(k : ℤ))) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.1 hz1 with ⟨k1, hk1, rfl⟩
      rcases Finset.mem_image.1 hz2 with ⟨k2, hk2, heq⟩
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    have heqS : Hset = ((Finset.Icc 1 H1).image (fun k : ℕ => (k : ℤ))) ∪
        ((Finset.Icc 1 H1).image (fun k : ℕ => -(k : ℤ))) := by
      ext z; simp only [Hset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, hne⟩
        by_cases hz : 0 < z
        · left; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
        · right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [heqS, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
      Finset.sum_image (fun a _ b _ h => by omega)]
    have hpos_sum : ∑ k ∈ Finset.Icc 1 H1, (1 : ℝ) / (k : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      -- Standard harmonic bound ∑_{k=1}^{H1} 1/k ≤ 1 + log H1 ≤ 2 log X (since X ≥ 1000 → log X ≥ 6)!
      have hH_ge1 : 1 ≤ H1 := le_max_left _ _
      have h1 : ∑ k ∈ Finset.Icc 1 H1, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (H1 : ℝ) := by
        have hind : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ih =>
            by_cases hm0 : m = 0
            · subst hm0; simp
            · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp)]
              have hm1 : 1 ≤ m := by omega
              have ihm := ih hm1
              have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
                have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
                have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
                rw [← Real.log_div hm1pos.ne' hmpos.ne']
                have hinv : 1 - (1 / (((m + 1 : ℕ) : ℝ) / (m : ℝ))) = 1 / ((m + 1 : ℕ) : ℝ) := by
                  push_cast; field_simp [hmpos.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]; ring
                rw [← hinv, one_div]
                exact Real.one_sub_inv_le_log_of_pos (div_pos hm1pos hmpos)
              linarith
        exact hind H1 hH_ge1
      have hlogH : Real.log (H1 : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hH_ge1) (by exact_mod_cast hH1_le_X)
      have hlogX1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
        have h4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 4 ≤ X)
        have hl4 : (1 : ℝ) ≤ Real.log 4 := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          linarith [Real.log_two_gt_d9]
        exact hl4.trans (Real.log_le_log (by norm_num) h4)
      linarith
    have heq1 : ∑ k ∈ Finset.Icc 1 H1, (1 : ℝ) / |((k : ℤ) : ℝ)| = ∑ k ∈ Finset.Icc 1 H1, (1 : ℝ) / (k : ℝ) :=
      Finset.sum_congr rfl fun k hk => by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.1 hk).1; omega : 0 < k)
        rw [Int.cast_natCast, abs_of_pos hkpos]
    have heq2 : ∑ k ∈ Finset.Icc 1 H1, (1 : ℝ) / |((-(k : ℤ) : ℤ) : ℝ)| = ∑ k ∈ Finset.Icc 1 H1, (1 : ℝ) / (k : ℝ) :=
      Finset.sum_congr rfl fun k hk => by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.1 hk).1; omega : 0 < k)
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hkpos]
    rw [heq1, heq2]; linarith
  have hbm4 := sum_boxMult_pow_four_le δ hδpos hδ1 H1
  -- Final assembly of the two terms!
  have hterm_h : ∀ h ∈ Hset,
      (‖boxMult δ h‖ ^ 4 / (2 * Real.pi * |(h : ℝ)|)) *
        (∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L, (c l * e1 ((l : ℝ) * θh h p)) * e1 (-(h : ℝ) * b0 p.1 l)‖ +
         ∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L, c l * e1 ((l : ℝ) * θh h p)‖) ≤
      (1 / |(h : ℝ)|) * (Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) +
      ‖boxMult δ h‖ ^ 4 * (Cls * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) := by
    intro h hh
    have hh_ne : h ≠ 0 := (Finset.mem_filter.1 hh).2
    have hh1 : 1 ≤ h.natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hh_ne)
    have hhX : h.natAbs ≤ X := by
      have hmem := Finset.mem_Icc.1 (Finset.mem_filter.1 hh).1
      exact (by omega : h.natAbs ≤ H1).trans hH1_le_X
    have hab := habel_h h hh
    have hls_L := hls X D0 L h (by omega) hD0_lo hD0X le_rfl hh1 hhX
    have hbm1 : ‖boxMult δ h‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_boxMult_le_one δ hδpos h)
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hhpos : 0 < |(h : ℝ)| := abs_pos.2 (by exact_mod_cast hh_ne)
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
    calc (‖boxMult δ h‖ ^ 4 / (2 * Real.pi * |(h : ℝ)|)) *
            (∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L, (c l * e1 ((l : ℝ) * θh h p)) * e1 (-(h : ℝ) * b0 p.1 l)‖ +
             ∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L, c l * e1 ((l : ℝ) * θh h p)‖)
        ≤ (‖boxMult δ h‖ ^ 4 / (2 * Real.pi * |(h : ℝ)|)) *
            (2 * (Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) +
             Real.pi * |(h : ℝ)| * Cls * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ = (‖boxMult δ h‖ ^ 4 / (Real.pi * |(h : ℝ)|)) *
            (Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) +
          (1 / 2) * ‖boxMult δ h‖ ^ 4 *
            (Cls * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) := by
          field_simp [Real.pi_ne_zero, hhpos.ne']
      _ ≤ (1 / |(h : ℝ)|) * (Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) +
          ‖boxMult δ h‖ ^ 4 * (Cls * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc ‖boxMult δ h‖ ^ 4 / (Real.pi * |(h : ℝ)|)
                ≤ 1 / (Real.pi * |(h : ℝ)|) := div_le_div_of_nonneg_right hbm1 (by positivity)
              _ ≤ 1 / |(h : ℝ)| := one_div_le_one_div_of_le hhpos (by nlinarith)
          · have : 0 ≤ ‖boxMult δ h‖ ^ 4 * (Cls * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) := by positivity
            linarith
  have hl2 := hlog2 (X : ℝ) (by exact_mod_cast (by omega : 4 ≤ X))
  have hl1 := hlog1 (X : ℝ) (by exact_mod_cast (by omega : 4 ≤ X))
  rw [pow_one] at hl1
  have hpartA : 4 * Real.log (X : ℝ) * (Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) ≤
      4 * Cls * Klog2 * (X : ℝ) ^ (985 / 1000 : ℝ) := by
    have h1 : (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) ≤ (X : ℝ) ^ (985 / 1000 : ℝ) := by
      calc (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ)
          ≤ (X : ℝ) ^ (56 / 100 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD0_hi (by positivity)) (by positivity)
        _ = (X : ℝ) ^ (9525 / 10000 : ℝ) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ (985 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    calc 4 * Real.log (X : ℝ) * (Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ))
        = 4 * Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
      _ ≤ 4 * Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * (Klog2 * (X : ℝ) ^ (1 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = 4 * Cls * Klog2 * ((D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ)) := by ring
      _ ≤ 4 * Cls * Klog2 * (X : ℝ) ^ (985 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hpartB : (10 / δ) * (Cls * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) ≤
      10 * Cls * Klog1 * (X : ℝ) ^ (985 / 1000 : ℝ) := by
    have hinvδ : 1 / δ = (X : ℝ) ^ (85 / 1000 : ℝ) := by
      dsimp only [δ]; rw [Real.rpow_neg hXpos.le, one_div, inv_inv]
    have hexp : (X : ℝ) ^ (85 / 1000 : ℝ) * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) *
        (X : ℝ) ^ (1 / 100 : ℝ) ≤ (X : ℝ) ^ (985 / 1000 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    calc (10 / δ) * (Cls * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ))
        = 10 * Cls * ((1 / δ) * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ)) * Real.log (X : ℝ) := by ring
      _ ≤ 10 * Cls * ((X : ℝ) ^ (85 / 1000 : ℝ) * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ)) *
            (Klog1 * (X : ℝ) ^ (1 / 100 : ℝ)) := by
          rw [hinvδ]; exact mul_le_mul_of_nonneg_left hl1 (by positivity)
      _ = 10 * Cls * Klog1 * ((X : ℝ) ^ (85 / 1000 : ℝ) * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) *
            (X : ℝ) ^ (1 / 100 : ℝ)) := by ring
      _ ≤ 10 * Cls * Klog1 * (X : ℝ) ^ (985 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  calc _ ≤ ∑ h ∈ Hset,
            ((1 / |(h : ℝ)|) * (Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) +
              ‖boxMult δ h‖ ^ 4 * (Cls * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ))) :=
          hstep_tri.trans (Finset.sum_le_sum hterm_h)
    _ = (∑ h ∈ Hset, (1 : ℝ) / |(h : ℝ)|) * (Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) +
        (∑ h ∈ Hset, ‖boxMult δ h‖ ^ 4) * (Cls * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ (4 * Real.log (X : ℝ)) * (Cls * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) +
        (10 / δ) * (Cls * Real.sqrt (X : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) :=
          (add_le_add
            (mul_le_mul_of_nonneg_right hharm (by have := Real.log_nonneg hX1; positivity))
            (mul_le_mul_of_nonneg_right hbm4 (by have := Real.log_nonneg hX1; positivity)))
    _ ≤ 4 * Cls * Klog2 * (X : ℝ) ^ (985 / 1000 : ℝ) + 10 * Cls * Klog1 * (X : ℝ) ^ (985 / 1000 : ℝ) :=
          (add_le_add hpartA hpartB)
    _ ≤ (20 * Cls * (Klog2 + Klog1) + 1) * (X : ℝ) ^ (985 / 1000 : ℝ) := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith only [hCls, hKlog1, hKlog2]

end

end FouvryIwaniec1997
