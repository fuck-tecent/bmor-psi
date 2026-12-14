import Mathlib
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.QuadArith
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.QuadForms
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.LinearFraction
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.PairKloosterman
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.BilinearDispersion

/-!
# Bilinear Dispersion Main Theorem (`M = X^{0.9985}`, `N = X^{0.0835}`, Saving `X^{-0.0002}`)

This module assembles the complete bilinear dispersion estimate for quadratic
congruences from:
- `BilinearDispersion` (discrete `K`-fold box smoothing, boundary exchange, divisor & smooth bounds),
- `QuadForms.exists_bounded_representation` (injective `(m, B_{m'}) ↦ (Q₀, r, s)`),
- `PairKloosterman.quad_root_phase_decomp_strong` and `pair_incomplete_weighted_sum_bound`.

Main theorem: `bilinear_dispersion_bound`.
-/

noncomputable section

open Finset Complex Real
open scoped BigOperators Classical

namespace Iwaniec1978

/-- For any `A > 0` and `δ > 0`, `(Real.log x)^A ≤ C * x^δ` for all `x ≥ 1`. -/
lemma log_pow_le_const_rpow {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ A ≤ C * x ^ δ := by
  have hratio : 0 < δ / A := div_pos hδ hA
  refine ⟨(A / δ) ^ A, by positivity, fun x hx => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : (δ / A) * Real.log x ≤ x ^ (δ / A) := by
    rw [Real.rpow_def_of_pos hx_pos]
    have hexp := Real.add_one_le_exp (Real.log x * (δ / A))
    linarith
  have h2 : Real.log x ≤ (A / δ) * x ^ (δ / A) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ A / δ)
    have hcancel : (A / δ) * ((δ / A) * Real.log x) = Real.log x := by field_simp
    linarith
  calc (Real.log x) ^ A ≤ ((A / δ) * x ^ (δ / A)) ^ A :=
        Real.rpow_le_rpow hlog_nn h2 hA.le
    _ = (A / δ) ^ A * (x ^ (δ / A)) ^ A := Real.mul_rpow (by positivity) (by positivity)
    _ = (A / δ) ^ A * x ^ δ := by
        rw [← Real.rpow_mul hx_pos.le]
        have : (δ / A) * A = δ := by field_simp
        rw [this]

/-- Dyadic partition of `Finset.Icc 1 M` into `Nat.log 2 M + 1` disjoint blocks
`Icc (2^j) (min M (2^(j+1) - 1))`. -/
lemma dyadic_partition_Icc (M : ℕ) (hM : 1 ≤ M) :
    Finset.Icc 1 M =
      (Finset.range (Nat.log 2 M + 1)).biUnion
        (fun j => Finset.Icc (2 ^ j) (min M (2 ^ (j + 1) - 1))) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨hm1, hmM⟩
    refine ⟨Nat.log 2 m, Nat.lt_succ_of_le (Nat.log_mono_right hmM), ?_, ?_⟩
    · exact Nat.pow_log_le_self 2 (by omega)
    · refine le_min hmM ?_
      have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
      omega
  · rintro ⟨j, _, h1, h2⟩
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    exact ⟨by omega, le_trans h2 (min_le_left _ _)⟩

lemma dyadic_partition_pairwiseDisjoint (M : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range (Nat.log 2 M + 1)))
      (fun j => Finset.Icc (2 ^ j) (min M (2 ^ (j + 1) - 1))) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  rw [Finset.mem_Icc] at hm₁ hm₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
    have hpos : 1 ≤ 2 ^ (j₁ + 1) := Nat.one_le_two_pow
    have h1 : m ≤ 2 ^ (j₁ + 1) - 1 := le_trans hm₁.2 (min_le_right _ _)
    omega
  · have hpow : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hgt
    have hpos : 1 ≤ 2 ^ (j₂ + 1) := Nat.one_le_two_pow
    have h2 : m ≤ 2 ^ (j₂ + 1) - 1 := le_trans hm₂.2 (min_le_right _ _)
    omega

/-- Signed frequency reindexing of `Finset.Ico 1 d` into `1 ≤ |h| ≤ H₀` plus a rapid-decay tail:
for `H₀ ≥ 1` and `d ≥ 2`, every `h ∈ Ico 1 d` with `min h (d - h) ≤ H₀` is either `h ∈ [1, H₀]`
(positive frequency `+h`) or `d - h ∈ [1, H₀]` (negative frequency `-(d - h)`). -/
lemma split_freq_Ico_tail {d H₀ : ℕ} (hd : 1 ≤ d) (F : ℤ → ℂ)
    (hper : ∀ h₁ h₂ : ℤ, h₁ ≡ h₂ [ZMOD (d : ℤ)] → F h₁ = F h₂) :
    let H := min H₀ (d / 2)
    let I_pos := Finset.Icc (1 : ℤ) (H : ℤ)
    let I_neg := Finset.Icc (-(H : ℤ)) (-1 : ℤ)
    let I_mid := (Finset.Ico 1 d).filter (fun h => H₀ < min h (d - h))
    ‖(∑ h ∈ Finset.Ico 1 d, F (h : ℤ)) -
      ((∑ h ∈ I_pos, F h) + ∑ h ∈ I_neg, F h)‖ ≤
      (if d % 2 = 0 ∧ d / 2 ≤ H₀ then ‖F ((d / 2 : ℕ) : ℤ)‖ else 0) +
      ∑ h ∈ I_mid, ‖F (h : ℤ)‖ := by
  intro H I_pos I_neg I_mid
  let S_lo := (Finset.Ico 1 d).filter (fun h => h ≤ H)
  let S_hi := (Finset.Ico 1 d).filter (fun h => H < h ∧ d - h ≤ H)
  have hS_lo : ∑ h ∈ S_lo, F (h : ℤ) = ∑ h ∈ I_pos, F h := by
    refine Finset.sum_bij (fun h _ => (h : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro h hh
      simp only [S_lo, I_pos, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hh ⊢
      omega
    · intro h₁ _ h₂ _ heq; exact_mod_cast heq
    · intro h hh
      simp only [I_pos, Finset.mem_Icc] at hh
      refine ⟨h.toNat, ?_, by omega⟩
      simp only [S_lo, Finset.mem_filter, Finset.mem_Ico]
      have hHd : H < d := by dsimp only [H]; omega
      omega
  have hS_hi_no_mid :
      (∑ h ∈ S_hi, F (h : ℤ)) - (∑ h ∈ I_neg, F h) =
        if d % 2 = 0 ∧ d / 2 ≤ H₀ then -F ((d / 2 : ℕ) : ℤ) else 0 := by
    have hI_neg_eq : ∑ h ∈ I_neg, F h = ∑ j ∈ Finset.Icc 1 H, F (((d - j : ℕ) : ℤ)) := by
      refine Finset.sum_bij (fun h _ => (-h).toNat) ?_ ?_ ?_ ?_
      · intro h hh; simp only [I_neg, Finset.mem_Icc] at hh ⊢; omega
      · intro h₁ hh₁ h₂ hh₂ heq; simp only [I_neg, Finset.mem_Icc] at hh₁ hh₂; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨-(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro h hh
        simp only [I_neg, Finset.mem_Icc] at hh
        have hj_le : (-h).toNat ≤ d := by dsimp only [H] at hh; omega
        refine hper h ((d - (-h).toNat : ℕ) : ℤ) ?_
        refine Int.modEq_iff_dvd.mpr ⟨1, ?_⟩
        have hcast : ((d - (-h).toNat : ℕ) : ℤ) = (d : ℤ) + h := by omega
        linarith
    rw [hI_neg_eq]
    have hS_hi_eq : ∑ h ∈ S_hi, F (h : ℤ) =
        ∑ j ∈ (Finset.Icc 1 H).filter (fun j => H < d - j), F (((d - j : ℕ) : ℤ)) := by
      refine Finset.sum_bij (fun h _ => d - h) ?_ ?_ ?_ ?_
      · intro h hh
        simp only [S_hi, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hh ⊢
        refine ⟨⟨by omega, hh.2.2⟩, by omega⟩
      · intro h₁ hh₁ h₂ hh₂ heq
        simp only [S_hi, Finset.mem_filter, Finset.mem_Ico] at hh₁ hh₂; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        refine ⟨d - j, ?_, by omega⟩
        simp only [S_hi, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hj.2, by omega⟩
      · intro h hh
        simp only [S_hi, Finset.mem_filter, Finset.mem_Ico] at hh
        have : d - (d - h) = h := by omega
        rw [this]
    rw [hS_hi_eq]
    by_cases heven : d % 2 = 0 ∧ d / 2 ≤ H₀
    · rw [if_pos heven]
      have hH_eq : H = d / 2 := min_eq_right heven.2
      have hset : Finset.Icc 1 H = insert (d / 2) ((Finset.Icc 1 H).filter (fun j => H < d - j)) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        omega
      have hnot : d / 2 ∉ (Finset.Icc 1 H).filter (fun j => H < d - j) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      conv_lhs => rhs; rw [hset, Finset.sum_insert hnot]
      have hmid : d - d / 2 = d / 2 := by omega
      rw [hmid]; ring
    · rw [if_neg heven]
      have hset : (Finset.Icc 1 H).filter (fun j => H < d - j) = Finset.Icc 1 H := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
        dsimp only [H]; constructor
        · intro h; exact h.1
        · intro h; refine ⟨h, ?_⟩
          by_cases hH : H₀ < d / 2
          · omega
          · omega
      rw [hset, sub_self]
  have hpart : Finset.Ico 1 d = S_lo ∪ S_hi ∪ I_mid := by
    ext h
    simp only [S_lo, S_hi, I_mid, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    dsimp only [H]
    constructor
    · intro hh
      by_cases h1 : h ≤ min H₀ (d / 2)
      · exact Or.inl (Or.inl ⟨hh, h1⟩)
      · by_cases h2 : d - h ≤ min H₀ (d / 2)
        · exact Or.inl (Or.inr ⟨hh, not_le.mp h1, h2⟩)
        · exact Or.inr ⟨hh, by omega⟩
    · rintro ((⟨hh, _⟩ | ⟨hh, _⟩) | ⟨hh, _⟩) <;> exact hh
  have hd1 : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]; intro h h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
  have hd2 : Disjoint (S_lo ∪ S_hi) I_mid := by
    rw [Finset.disjoint_left]; intro h h1 h2
    have hm := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hl | hr
    · have := (Finset.mem_filter.mp hl).2; dsimp only [H] at this; omega
    · have := (Finset.mem_filter.mp hr).2.2; dsimp only [H] at this; omega
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, hS_lo]
  have hrew : (∑ h ∈ I_pos, F h) + (∑ h ∈ S_hi, F (h : ℤ)) + (∑ h ∈ I_mid, F (h : ℤ)) -
      ((∑ h ∈ I_pos, F h) + ∑ h ∈ I_neg, F h) =
      ((∑ h ∈ S_hi, F (h : ℤ)) - ∑ h ∈ I_neg, F h) + ∑ h ∈ I_mid, F (h : ℤ) := by ring
  rw [hrew, hS_hi_no_mid]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
  split_ifs <;> simp

/-- Normalized smooth weight `φ_norm` for a single index `(Q₀, s, n, h)` at `r : ℤ`,
combining `M₀ / m(r)`, `boxWeightHat / X`, and the smooth Archimedean phase. -/
def archWeight (g : QuadPoly) (Q₀ : BinQuad) (K L X M₀ : ℕ) (s n : ℕ) (h r : ℤ) : ℂ :=
  let m' : ℝ := (Q₀.eval r (s : ℤ) : ℝ)
  let m_r : ℝ := m' / (g.a : ℝ)
  (((M₀ : ℝ) / m_r : ℝ) : ℂ) *
    (boxWeightHat K L X ((h : ℝ) / (m_r * (n : ℝ))) / (X : ℂ)) *
    e (-((h : ℝ) * (((2 * Q₀.a * r + (Q₀.b + g.b) * (s : ℤ) : ℤ) : ℝ) /
      (2 * (s : ℝ) * m' * (n : ℝ)))))

lemma norm_archWeight_le_one (g : QuadPoly) (Q₀ : BinQuad) (K L X M₀ : ℕ) (s n : ℕ) (h r : ℤ)
    (hX : 1 ≤ X) (hm : ((g.a * M₀ : ℕ) : ℤ) ≤ Q₀.eval r (s : ℤ)) (hM₀ : 1 ≤ M₀) :
    ‖archWeight g Q₀ K L X M₀ s n h r‖ ≤ 1 := by
  unfold archWeight
  have ha_pos : (0 : ℝ) < (g.a : ℝ) := by exact_mod_cast g.a_pos
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hm' : (g.a : ℝ) * (M₀ : ℝ) ≤ (Q₀.eval r (s : ℤ) : ℝ) := by exact_mod_cast hm
  have hm_r : (M₀ : ℝ) ≤ (Q₀.eval r (s : ℤ) : ℝ) / (g.a : ℝ) := by
    rw [le_div_iff₀ ha_pos]; linarith
  have h1 : ‖(((M₀ : ℝ) / ((Q₀.eval r (s : ℤ) : ℝ) / (g.a : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hM₀_pos.le (by linarith))]
    exact (div_le_one (by linarith)).mpr hm_r
  have h2 : ‖boxWeightHat K L X ((h : ℝ) / ((Q₀.eval r (s : ℤ) : ℝ) / (g.a : ℝ) * (n : ℝ))) / (X : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one hX_pos]
    exact norm_boxWeightHat_le K L X _
  rw [norm_mul, norm_mul, norm_e, mul_one]
  exact mul_le_one₀ h1 (norm_nonneg _) h2

set_option maxHeartbeats 600000 in
/-- Step-difference bound on `archWeight` for consecutive `r, r + 1` in the dyadic block. -/
lemma norm_archWeight_sub_le (g : QuadPoly) (Q₀ : BinQuad) (K L X M₀ s n : ℕ) (h r : ℤ)
    (hX : 1 ≤ X) (hKL : K * L ≤ X) (hM₀ : 1 ≤ M₀) (hs : 1 ≤ s) (hn : 1 ≤ n)
    (C_rep : ℝ) (hC_rep : 1 ≤ C_rep)
    (hr_bd : |(r : ℝ)| ≤ C_rep * Real.sqrt ((2 * g.a * M₀ : ℕ) : ℝ))
    (hs_bd : (s : ℝ) ≤ C_rep * Real.sqrt ((2 * g.a * M₀ : ℕ) : ℝ))
    (hm_r : ((g.a * M₀ : ℕ) : ℤ) ≤ Q₀.eval r (s : ℤ))
    (hm_r1 : ((g.a * M₀ : ℕ) : ℤ) ≤ Q₀.eval (r + 1) (s : ℤ)) :
    let CQ : ℝ := (3 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) + (g.b.natAbs : ℝ) + 1) * C_rep *
      Real.sqrt ((2 * g.a : ℕ) : ℝ)
    ‖archWeight g Q₀ K L X M₀ s n h (r + 1) - archWeight g Q₀ K L X M₀ s n h r‖ ≤
      (4 * CQ ^ 2 / Real.sqrt (M₀ : ℝ)) *
        (1 + 2 * Real.pi * ((|(h : ℝ)| / (n : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ) + 1))) := by
  intro CQ
  have ha_pos : (0 : ℝ) < (g.a : ℝ) := by exact_mod_cast g.a_pos
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqM : 0 < Real.sqrt (M₀ : ℝ) := Real.sqrt_pos.mpr hM₀_pos
  have hm'0 : (g.a : ℝ) * (M₀ : ℝ) ≤ (Q₀.eval r (s : ℤ) : ℝ) := by exact_mod_cast hm_r
  have hm'1 : (g.a : ℝ) * (M₀ : ℝ) ≤ (Q₀.eval (r + 1) (s : ℤ) : ℝ) := by exact_mod_cast hm_r1
  have hm0_pos : (M₀ : ℝ) ≤ (Q₀.eval r (s : ℤ) : ℝ) / (g.a : ℝ) := by rw [le_div_iff₀ ha_pos]; linarith
  have hm1_pos : (M₀ : ℝ) ≤ (Q₀.eval (r + 1) (s : ℤ) : ℝ) / (g.a : ℝ) := by rw [le_div_iff₀ ha_pos]; linarith
  have hsq_split : Real.sqrt ((2 * g.a * M₀ : ℕ) : ℝ) =
      Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
  -- Bound |Q₀(r+1, s) - Q₀(r, s)| ≤ CQ * √M₀ and |2 a₀ r + (b₀ + g.b) s| ≤ CQ * √M₀
  have hdiff_Q : |(Q₀.eval (r + 1) (s : ℤ) : ℝ) - (Q₀.eval r (s : ℤ) : ℝ)| ≤ CQ * Real.sqrt (M₀ : ℝ) := by
    have hident : (Q₀.eval (r + 1) (s : ℤ) : ℝ) - (Q₀.eval r (s : ℤ) : ℝ) =
        2 * (Q₀.a : ℝ) * (r : ℝ) + (Q₀.a : ℝ) + (Q₀.b : ℝ) * (s : ℝ) := by
      unfold BinQuad.eval; push_cast; ring
    rw [hident]
    have ha_abs : |(Q₀.a : ℝ)| = (Q₀.a.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hb_abs : |(Q₀.b : ℝ)| = (Q₀.b.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h1le : 1 ≤ C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt ((2 * g.a : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : 1 ≤ 2 * g.a := by have := g.ha; omega
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ Real.sqrt (M₀ : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hM₀
      have h12 : 1 ≤ C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) := by nlinarith
      nlinarith
    calc |2 * (Q₀.a : ℝ) * (r : ℝ) + (Q₀.a : ℝ) + (Q₀.b : ℝ) * (s : ℝ)|
        ≤ |2 * (Q₀.a : ℝ) * (r : ℝ)| + |(Q₀.a : ℝ)| + |(Q₀.b : ℝ) * (s : ℝ)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = 2 * (Q₀.a.natAbs : ℝ) * |(r : ℝ)| + (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) * (s : ℝ) := by
          rw [abs_mul, abs_mul, abs_two, ha_abs, abs_mul, hb_abs, abs_of_pos hs_pos]
      _ ≤ 2 * (Q₀.a.natAbs : ℝ) * (C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ)) +
          (Q₀.a.natAbs : ℝ) * (C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ)) +
          (Q₀.b.natAbs : ℝ) * (C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ)) := by
          rw [hsq_split] at hr_bd hs_bd
          have hA : |(r : ℝ)| ≤ C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ) := by linarith
          have hB : (s : ℝ) ≤ C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ) := by linarith
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left hA (by positivity)
          · nlinarith
          · exact mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ CQ * Real.sqrt (M₀ : ℝ) := by
          dsimp only [CQ]
          have hrew : 2 * (Q₀.a.natAbs : ℝ) * (C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ)) +
              (Q₀.a.natAbs : ℝ) * (C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ)) +
              (Q₀.b.natAbs : ℝ) * (C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ)) =
              (3 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ)) * (C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ)) := by ring
          have hrew2 : (3 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) + (g.b.natAbs : ℝ) + 1) * C_rep *
              Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ) =
              (3 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) + (g.b.natAbs : ℝ) + 1) *
                (C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ)) := by ring
          rw [hrew, hrew2]
          exact mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (g.b.natAbs : ℝ) by positivity]) (by positivity)
  -- Triangle inequality on product of 3 unit-bounded factors: ‖a₁ b₁ c₁ - a₀ b₀ c₀‖ ≤ ‖a₁ - a₀‖ + ‖b₁ - b₀‖ + ‖c₁ - c₀‖
  have hprod3 : ∀ a₁ a₀ b₁ b₀ c₁ c₀ : ℂ, ‖a₁‖ ≤ 1 → ‖b₁‖ ≤ 1 → ‖b₀‖ ≤ 1 → ‖c₀‖ ≤ 1 →
      ‖a₁ * b₁ * c₁ - a₀ * b₀ * c₀‖ ≤ ‖a₁ - a₀‖ + ‖b₁ - b₀‖ + ‖c₁ - c₀‖ := by
    intro a₁ a₀ b₁ b₀ c₁ c₀ ha1 hb1 hb0 hc0
    have hsplit : a₁ * b₁ * c₁ - a₀ * b₀ * c₀ =
        (a₁ - a₀) * (b₀ * c₀) + a₁ * (b₁ - b₀) * c₀ + (a₁ * b₁) * (c₁ - c₀) := by ring
    rw [hsplit]
    calc ‖(a₁ - a₀) * (b₀ * c₀) + a₁ * (b₁ - b₀) * c₀ + a₁ * b₁ * (c₁ - c₀)‖
        ≤ ‖(a₁ - a₀) * (b₀ * c₀)‖ + ‖a₁ * (b₁ - b₀) * c₀‖ + ‖a₁ * b₁ * (c₁ - c₀)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖a₁ - a₀‖ * (‖b₀‖ * ‖c₀‖) + ‖a₁‖ * ‖b₁ - b₀‖ * ‖c₀‖ + (‖a₁‖ * ‖b₁‖) * ‖c₁ - c₀‖ := by
          simp only [norm_mul]
      _ ≤ ‖a₁ - a₀‖ * 1 + 1 * ‖b₁ - b₀‖ * 1 + 1 * ‖c₁ - c₀‖ := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left (mul_le_one₀ hb0 (norm_nonneg _) hc0) (norm_nonneg _)
          · exact mul_le_mul (mul_le_mul_of_nonneg_right ha1 (norm_nonneg _)) hc0 (norm_nonneg _) (by positivity)
          · exact mul_le_mul_of_nonneg_right (mul_le_one₀ ha1 (norm_nonneg _) hb1) (norm_nonneg _)
      _ = ‖a₁ - a₀‖ + ‖b₁ - b₀‖ + ‖c₁ - c₀‖ := by ring
  set m'0 : ℝ := (Q₀.eval r (s : ℤ) : ℝ)
  set m'1 : ℝ := (Q₀.eval (r + 1) (s : ℤ) : ℝ)
  have hm'0_pos : 0 < m'0 := by linarith [mul_pos ha_pos hM₀_pos]
  have hm'1_pos : 0 < m'1 := by linarith [mul_pos ha_pos hM₀_pos]
  have hfac1 : ‖(((M₀ : ℝ) / (m'1 / (g.a : ℝ)) : ℝ) : ℂ) - (((M₀ : ℝ) / (m'0 / (g.a : ℝ)) : ℝ) : ℂ)‖ ≤
      CQ / Real.sqrt (M₀ : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have heq : (M₀ : ℝ) / (m'1 / (g.a : ℝ)) - (M₀ : ℝ) / (m'0 / (g.a : ℝ)) =
        (g.a : ℝ) * (M₀ : ℝ) * (m'0 - m'1) / (m'1 * m'0) := by
      field_simp [ha_pos.ne', hm'0_pos.ne', hm'1_pos.ne']
    rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos ha_pos hM₀_pos), abs_of_pos (mul_pos hm'1_pos hm'0_pos),
      abs_sub_comm]
    have hden : ((g.a : ℝ) * (M₀ : ℝ)) * ((g.a : ℝ) * (M₀ : ℝ)) ≤ m'1 * m'0 :=
      mul_le_mul hm'1 hm'0 (by positivity) (by linarith)
    calc (g.a : ℝ) * (M₀ : ℝ) * |m'1 - m'0| / (m'1 * m'0)
        ≤ (g.a : ℝ) * (M₀ : ℝ) * (CQ * Real.sqrt (M₀ : ℝ)) / (((g.a : ℝ) * (M₀ : ℝ)) * ((g.a : ℝ) * (M₀ : ℝ))) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdiff_Q (by positivity)) (by positivity) hden
      _ = CQ / ((g.a : ℝ) * Real.sqrt (M₀ : ℝ)) := by
          have hsq : Real.sqrt (M₀ : ℝ) * Real.sqrt (M₀ : ℝ) = (M₀ : ℝ) := Real.mul_self_sqrt hM₀_pos.le
          field_simp [ha_pos.ne', hM₀_pos.ne', hsqM.ne']
          rw [Real.sq_sqrt hM₀_pos.le]; ring
      _ ≤ CQ / Real.sqrt (M₀ : ℝ) := by
          have ha1 : (1 : ℝ) ≤ (g.a : ℝ) := by exact_mod_cast g.ha
          exact div_le_div_of_nonneg_left (by positivity) hsqM (by nlinarith)
  have hfac2 : ‖boxWeightHat K L X ((h : ℝ) / (m'1 / (g.a : ℝ) * (n : ℝ))) / (X : ℂ) -
      boxWeightHat K L X ((h : ℝ) / (m'0 / (g.a : ℝ) * (n : ℝ))) / (X : ℂ)‖ ≤
      2 * Real.pi * (8 * (X : ℝ)) * |(h : ℝ)| * CQ / ((M₀ : ℝ) * Real.sqrt (M₀ : ℝ) * (n : ℝ)) := by
    rw [← sub_div, norm_div, Complex.norm_natCast]
    have hLip := norm_boxWeightHat_sub_le K L X
      ((h : ℝ) / (m'1 / (g.a : ℝ) * (n : ℝ))) ((h : ℝ) / (m'0 / (g.a : ℝ) * (n : ℝ)))
    have hθ_diff : |(h : ℝ) / (m'1 / (g.a : ℝ) * (n : ℝ)) - (h : ℝ) / (m'0 / (g.a : ℝ) * (n : ℝ))| ≤
        |(h : ℝ)| * CQ / ((M₀ : ℝ) * Real.sqrt (M₀ : ℝ) * (n : ℝ)) := by
      have heq : (h : ℝ) / (m'1 / (g.a : ℝ) * (n : ℝ)) - (h : ℝ) / (m'0 / (g.a : ℝ) * (n : ℝ)) =
          (h : ℝ) * (g.a : ℝ) * (m'0 - m'1) / (m'1 * m'0 * (n : ℝ)) := by
        field_simp [ha_pos.ne', hm'0_pos.ne', hm'1_pos.ne', hn_pos.ne']
      rw [heq, abs_div, abs_mul, abs_mul, abs_of_pos ha_pos,
        abs_of_pos (mul_pos (mul_pos hm'1_pos hm'0_pos) hn_pos), abs_sub_comm]
      have hden : ((g.a : ℝ) * (M₀ : ℝ)) * ((g.a : ℝ) * (M₀ : ℝ)) * (n : ℝ) ≤ m'1 * m'0 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hm'1 hm'0 (by positivity) (by linarith)) hn_pos.le
      calc |(h : ℝ)| * (g.a : ℝ) * |m'1 - m'0| / (m'1 * m'0 * (n : ℝ))
          ≤ |(h : ℝ)| * (g.a : ℝ) * (CQ * Real.sqrt (M₀ : ℝ)) /
              (((g.a : ℝ) * (M₀ : ℝ)) * ((g.a : ℝ) * (M₀ : ℝ)) * (n : ℝ)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdiff_Q (by positivity)) (by positivity) hden
        _ = |(h : ℝ)| * CQ / ((g.a : ℝ) * (M₀ : ℝ) * Real.sqrt (M₀ : ℝ) * (n : ℝ)) := by
            field_simp [ha_pos.ne', hM₀_pos.ne', hsqM.ne', hn_pos.ne']
            rw [Real.sq_sqrt hM₀_pos.le]
        _ ≤ |(h : ℝ)| * CQ / ((M₀ : ℝ) * Real.sqrt (M₀ : ℝ) * (n : ℝ)) := by
            have ha1 : (1 : ℝ) ≤ (g.a : ℝ) := by exact_mod_cast g.ha
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by nlinarith [mul_pos (mul_pos hM₀_pos hsqM) hn_pos])
    have hX1 : ((X + K * L : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : X + K * L ≤ 2 * X)
    have hX2 : ((X + 2 * K * L + 1 : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast (by nlinarith : X + 2 * K * L + 1 ≤ 4 * X)
    have h8 : ((X + K * L : ℕ) : ℝ) * ((X + 2 * K * L + 1 : ℕ) : ℝ) ≤ 8 * (X : ℝ) * (X : ℝ) := by
      calc ((X + K * L : ℕ) : ℝ) * ((X + 2 * K * L + 1 : ℕ) : ℝ)
          ≤ (2 * (X : ℝ)) * (4 * (X : ℝ)) := mul_le_mul hX1 hX2 (by positivity) (by positivity)
        _ = 8 * (X : ℝ) * (X : ℝ) := by ring
    calc ‖boxWeightHat K L X ((h : ℝ) / (m'1 / (g.a : ℝ) * (n : ℝ))) -
            boxWeightHat K L X ((h : ℝ) / (m'0 / (g.a : ℝ) * (n : ℝ)))‖ / (X : ℝ)
        ≤ (2 * Real.pi * ((X + K * L : ℕ) : ℝ) * ((X + 2 * K * L + 1 : ℕ) : ℝ) *
            |(h : ℝ) / (m'1 / (g.a : ℝ) * (n : ℝ)) - (h : ℝ) / (m'0 / (g.a : ℝ) * (n : ℝ))|) / (X : ℝ) :=
          div_le_div_of_nonneg_right hLip hX_pos.le
      _ ≤ (2 * Real.pi * (8 * (X : ℝ) * (X : ℝ)) *
            (|(h : ℝ)| * CQ / ((M₀ : ℝ) * Real.sqrt (M₀ : ℝ) * (n : ℝ)))) / (X : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hX_pos.le
          have hrew : 2 * Real.pi * ((X + K * L : ℕ) : ℝ) * ((X + 2 * K * L + 1 : ℕ) : ℝ) =
              2 * Real.pi * (((X + K * L : ℕ) : ℝ) * ((X + 2 * K * L + 1 : ℕ) : ℝ)) := by ring
          rw [hrew]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h8 (by positivity)) hθ_diff (abs_nonneg _) (by positivity)
      _ = 2 * Real.pi * (8 * (X : ℝ)) * |(h : ℝ)| * CQ / ((M₀ : ℝ) * Real.sqrt (M₀ : ℝ) * (n : ℝ)) := by
          field_simp [hX_pos.ne']
  -- Bound factor 3: Archimedean phase difference
  have hL_bd : |((2 * Q₀.a * r + (Q₀.b + g.b) * (s : ℤ) : ℤ) : ℝ)| ≤ CQ * Real.sqrt (M₀ : ℝ) := by
    push_cast
    have ha_abs : |(Q₀.a : ℝ)| = (Q₀.a.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hb_abs : |(Q₀.b : ℝ)| = (Q₀.b.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hgb_abs : |(g.b : ℝ)| = (g.b.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hsq_split] at hr_bd hs_bd
    calc |2 * (Q₀.a : ℝ) * (r : ℝ) + ((Q₀.b : ℝ) + (g.b : ℝ)) * (s : ℝ)|
        ≤ |2 * (Q₀.a : ℝ) * (r : ℝ)| + |(Q₀.b : ℝ) * (s : ℝ)| + |(g.b : ℝ) * (s : ℝ)| := by
          have : 2 * (Q₀.a : ℝ) * (r : ℝ) + ((Q₀.b : ℝ) + (g.b : ℝ)) * (s : ℝ) =
              (2 * (Q₀.a : ℝ) * (r : ℝ) + (Q₀.b : ℝ) * (s : ℝ)) + (g.b : ℝ) * (s : ℝ) := by ring
          rw [this]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = 2 * (Q₀.a.natAbs : ℝ) * |(r : ℝ)| + (Q₀.b.natAbs : ℝ) * (s : ℝ) + (g.b.natAbs : ℝ) * (s : ℝ) := by
          rw [abs_mul, abs_mul, abs_two, ha_abs, abs_mul, hb_abs, abs_mul, hgb_abs, abs_of_pos hs_pos]
      _ ≤ (2 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) + (g.b.natAbs : ℝ)) *
            (C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ)) := by
          have hA : |(r : ℝ)| ≤ C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ) := by linarith
          have hB : (s : ℝ) ≤ C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ) := by linarith
          have := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 * (Q₀.a.natAbs : ℝ))
          have := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (Q₀.b.natAbs : ℝ))
          have := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (g.b.natAbs : ℝ))
          linarith
      _ ≤ CQ * Real.sqrt (M₀ : ℝ) := by
          dsimp only [CQ]
          rw [show (3 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) + (g.b.natAbs : ℝ) + 1) * C_rep *
            Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ) =
            (3 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) + (g.b.natAbs : ℝ) + 1) *
              (C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (Q₀.a.natAbs : ℝ) by positivity]) (by positivity)
  have hCQ1 : 1 ≤ CQ := by
    dsimp only [CQ]
    have h1 : (1 : ℝ) ≤ Real.sqrt ((2 * g.a : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : 1 ≤ 2 * g.a := by have := g.ha; omega
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ 3 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) + (g.b.natAbs : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ (Q₀.a.natAbs : ℝ) by positivity,
        show (0 : ℝ) ≤ (Q₀.b.natAbs : ℝ) by positivity, show (0 : ℝ) ≤ (g.b.natAbs : ℝ) by positivity]
    have h3 : (1 : ℝ) ≤ (3 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) + (g.b.natAbs : ℝ) + 1) * C_rep := by
      have := mul_le_mul h2 hC_rep (by norm_num) (by linarith); linarith
    have := mul_le_mul h3 h1 (by norm_num) (by linarith); linarith
  have hfac3 :
      ‖e (-((h : ℝ) * (((2 * Q₀.a * (r + 1) + (Q₀.b + g.b) * (s : ℤ) : ℤ) : ℝ) / (2 * (s : ℝ) * m'1 * (n : ℝ))))) -
       e (-((h : ℝ) * (((2 * Q₀.a * r + (Q₀.b + g.b) * (s : ℤ) : ℤ) : ℝ) / (2 * (s : ℝ) * m'0 * (n : ℝ)))))‖ ≤
      2 * Real.pi * |(h : ℝ)| * (2 * CQ ^ 2 / (Real.sqrt (M₀ : ℝ) * (n : ℝ))) := by
    refine (norm_e_sub_e_le _ _).trans ?_
    set L0 : ℝ := ((2 * Q₀.a * r + (Q₀.b + g.b) * (s : ℤ) : ℤ) : ℝ)
    set L1 : ℝ := ((2 * Q₀.a * (r + 1) + (Q₀.b + g.b) * (s : ℤ) : ℤ) : ℝ)
    have hL_step : L1 - L0 = 2 * (Q₀.a : ℝ) := by dsimp only [L1, L0]; push_cast; ring
    have harg_eq : -((h : ℝ) * (L1 / (2 * (s : ℝ) * m'1 * (n : ℝ)))) -
        -((h : ℝ) * (L0 / (2 * (s : ℝ) * m'0 * (n : ℝ)))) =
        (h : ℝ) * (L0 * (m'1 - m'0) - 2 * (Q₀.a : ℝ) * m'0) / (2 * (s : ℝ) * m'1 * m'0 * (n : ℝ)) := by
      have hL1 : L1 = L0 + 2 * (Q₀.a : ℝ) := by linarith
      rw [hL1]; field_simp [hs_pos.ne', hm'0_pos.ne', hm'1_pos.ne', hn_pos.ne']; ring
    rw [harg_eq, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * (s : ℝ) * m'1 * m'0 * (n : ℝ))]
    have hnum_le : |L0 * (m'1 - m'0) - 2 * (Q₀.a : ℝ) * m'0| ≤
        CQ ^ 2 * (M₀ : ℝ) + CQ * m'0 := by
      have ha_abs : |2 * (Q₀.a : ℝ)| ≤ CQ := by
        rw [abs_mul, abs_two]
        have ha_eq : |(Q₀.a : ℝ)| = (Q₀.a.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [ha_eq]; dsimp only [CQ]
        have h1 : (1 : ℝ) ≤ Real.sqrt ((2 * g.a : ℕ) : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          have : 1 ≤ 2 * g.a := by have := g.ha; omega
          exact_mod_cast this
        have h2 : 2 * (Q₀.a.natAbs : ℝ) ≤ 3 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) + (g.b.natAbs : ℝ) + 1 := by
          linarith [show (0 : ℝ) ≤ (Q₀.a.natAbs : ℝ) by positivity,
            show (0 : ℝ) ≤ (Q₀.b.natAbs : ℝ) by positivity, show (0 : ℝ) ≤ (g.b.natAbs : ℝ) by positivity]
        have h3 : 1 ≤ C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ) :=
          one_mul (1 : ℝ) ▸ mul_le_mul hC_rep h1 (by norm_num) (by linarith)
        calc 2 * (Q₀.a.natAbs : ℝ)
            ≤ (3 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) + (g.b.natAbs : ℝ) + 1) * 1 := by linarith
          _ ≤ (3 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) + (g.b.natAbs : ℝ) + 1) * (C_rep * Real.sqrt ((2 * g.a : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := by ring
      calc |L0 * (m'1 - m'0) - 2 * (Q₀.a : ℝ) * m'0|
          ≤ |L0 * (m'1 - m'0)| + |2 * (Q₀.a : ℝ) * m'0| := abs_sub _ _
        _ = |L0| * |m'1 - m'0| + |2 * (Q₀.a : ℝ)| * m'0 := by rw [abs_mul, abs_mul, abs_of_pos hm'0_pos]
        _ ≤ (CQ * Real.sqrt (M₀ : ℝ)) * (CQ * Real.sqrt (M₀ : ℝ)) + CQ * m'0 :=
            (add_le_add (mul_le_mul hL_bd hdiff_Q (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right ha_abs hm'0_pos.le))
        _ = CQ ^ 2 * (M₀ : ℝ) + CQ * m'0 := by
            have hsq : Real.sqrt (M₀ : ℝ) * Real.sqrt (M₀ : ℝ) = (M₀ : ℝ) := Real.mul_self_sqrt hM₀_pos.le
            linear_combination CQ ^ 2 * hsq
    have hfrac_le : (CQ ^ 2 * (M₀ : ℝ) + CQ * m'0) / (2 * (s : ℝ) * m'1 * m'0 * (n : ℝ)) ≤
        2 * CQ ^ 2 / (Real.sqrt (M₀ : ℝ) * (n : ℝ)) := by
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have ha1 : (1 : ℝ) ≤ (g.a : ℝ) := by exact_mod_cast g.ha
      have hm0_ge : (M₀ : ℝ) ≤ m'0 := by nlinarith
      have hm1_ge : (M₀ : ℝ) ≤ m'1 := by nlinarith
      have hsqM_le : Real.sqrt (M₀ : ℝ) ≤ (M₀ : ℝ) := by
        have hM1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
        nlinarith [Real.sq_sqrt hM₀_pos.le, Real.sqrt_nonneg (M₀ : ℝ)]
      rw [add_div]
      have hp1 : CQ ^ 2 * (M₀ : ℝ) / (2 * (s : ℝ) * m'1 * m'0 * (n : ℝ)) ≤ CQ ^ 2 / (Real.sqrt (M₀ : ℝ) * (n : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h0 : (M₀ : ℝ) * Real.sqrt (M₀ : ℝ) ≤ m'1 * m'0 :=
          mul_le_mul hm1_ge (hsqM_le.trans hm0_ge) hsqM.le (by linarith)
        have h1 : (M₀ : ℝ) * Real.sqrt (M₀ : ℝ) ≤ 2 * (s : ℝ) * (m'1 * m'0) :=
          h0.trans (le_mul_of_one_le_left (by positivity) (by linarith))
        have h2 : (M₀ : ℝ) * (Real.sqrt (M₀ : ℝ) * (n : ℝ)) ≤ 2 * (s : ℝ) * m'1 * m'0 * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right h1 hn_pos.le
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg CQ)
        linarith
      have hp2 : CQ * m'0 / (2 * (s : ℝ) * m'1 * m'0 * (n : ℝ)) ≤ CQ ^ 2 / (Real.sqrt (M₀ : ℝ) * (n : ℝ)) := by
        have hcancel : CQ * m'0 / (2 * (s : ℝ) * m'1 * m'0 * (n : ℝ)) = CQ / (2 * (s : ℝ) * m'1 * (n : ℝ)) := by
          field_simp [hs_pos.ne', hm'1_pos.ne', hm'0_pos.ne', hn_pos.ne']
        rw [hcancel, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : Real.sqrt (M₀ : ℝ) ≤ 2 * (s : ℝ) * m'1 :=
          (hsqM_le.trans hm1_ge).trans (le_mul_of_one_le_left hm'1_pos.le (by linarith))
        have h2 : Real.sqrt (M₀ : ℝ) * (n : ℝ) ≤ 2 * (s : ℝ) * m'1 * (n : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hn_pos.le
        have hCQ_sq : CQ ≤ CQ ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hCQ1
        have h3 : CQ * (Real.sqrt (M₀ : ℝ) * (n : ℝ)) ≤ CQ ^ 2 * (2 * (s : ℝ) * m'1 * (n : ℝ)) :=
          mul_le_mul hCQ_sq h2 (by positivity) (by positivity)
        exact h3
      have hsum2 : CQ ^ 2 / (Real.sqrt (M₀ : ℝ) * (n : ℝ)) + CQ ^ 2 / (Real.sqrt (M₀ : ℝ) * (n : ℝ)) =
          2 * CQ ^ 2 / (Real.sqrt (M₀ : ℝ) * (n : ℝ)) := by ring
      linarith
    have hstep : |(h : ℝ)| * |L0 * (m'1 - m'0) - 2 * (Q₀.a : ℝ) * m'0| / (2 * (s : ℝ) * m'1 * m'0 * (n : ℝ)) ≤
        |(h : ℝ)| * (2 * CQ ^ 2 / (Real.sqrt (M₀ : ℝ) * (n : ℝ))) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hnum_le (by positivity)).trans hfrac_le) (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 * Real.pi)
    linarith
  -- Combine all 3 factors via hprod3
  have ha1_le : ‖(((M₀ : ℝ) / (m'1 / (g.a : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hM₀_pos.le (by linarith))]
    exact (div_le_one (by linarith)).mpr hm1_pos
  have hb1_le : ‖boxWeightHat K L X ((h : ℝ) / (m'1 / (g.a : ℝ) * (n : ℝ))) / (X : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one hX_pos]; exact norm_boxWeightHat_le K L X _
  have hb0_le : ‖boxWeightHat K L X ((h : ℝ) / (m'0 / (g.a : ℝ) * (n : ℝ))) / (X : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one hX_pos]; exact norm_boxWeightHat_le K L X _
  have hc0_le : ‖e (-((h : ℝ) * (((2 * Q₀.a * r + (Q₀.b + g.b) * (s : ℤ) : ℤ) : ℝ) / (2 * (s : ℝ) * m'0 * (n : ℝ)))))‖ ≤ 1 := by
    rw [norm_e]
  unfold archWeight
  have hmain := (hprod3 _ _ _ _ _ _ ha1_le hb1_le hb0_le hc0_le).trans (add_le_add (add_le_add hfac1 hfac2) hfac3)
  refine hmain.trans ?_
  have hCQ_sq : CQ ≤ 4 * CQ ^ 2 := by
    have hle : CQ ≤ CQ ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hCQ1
    linarith [sq_nonneg CQ]
  have h1 : CQ / Real.sqrt (M₀ : ℝ) ≤ 4 * CQ ^ 2 / Real.sqrt (M₀ : ℝ) :=
    div_le_div_of_nonneg_right hCQ_sq hsqM.le
  have h2 : 2 * Real.pi * (8 * (X : ℝ)) * |(h : ℝ)| * CQ / ((M₀ : ℝ) * Real.sqrt (M₀ : ℝ) * (n : ℝ)) ≤
      (4 * CQ ^ 2 / Real.sqrt (M₀ : ℝ)) * (2 * Real.pi * ((|(h : ℝ)| / (n : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ)))) := by
    have hrew : (4 * CQ ^ 2 / Real.sqrt (M₀ : ℝ)) * (2 * Real.pi * ((|(h : ℝ)| / (n : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ)))) =
        2 * Real.pi * (8 * (X : ℝ)) * |(h : ℝ)| * (4 * CQ ^ 2) / ((M₀ : ℝ) * Real.sqrt (M₀ : ℝ) * (n : ℝ)) := by ring
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left hCQ_sq (by positivity)
  have h3 : 2 * Real.pi * |(h : ℝ)| * (2 * CQ ^ 2 / (Real.sqrt (M₀ : ℝ) * (n : ℝ))) ≤
      (4 * CQ ^ 2 / Real.sqrt (M₀ : ℝ)) * (2 * Real.pi * (|(h : ℝ)| / (n : ℝ))) := by
    have hrew : (4 * CQ ^ 2 / Real.sqrt (M₀ : ℝ)) * (2 * Real.pi * (|(h : ℝ)| / (n : ℝ))) =
        2 * Real.pi * |(h : ℝ)| * (4 * CQ ^ 2 / (Real.sqrt (M₀ : ℝ) * (n : ℝ))) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [sq_nonneg CQ]) (by positivity)) (by positivity)
  linarith

private lemma invMod_neg_modEq {m : ℕ} (hm : 0 < m) {x : ℤ} (hcop : Nat.Coprime x.natAbs m) :
    invMod m (-x) ≡ -invMod m x [ZMOD (m : ℤ)] := by
  have hcop' : Nat.Coprime (-x).natAbs m := by simpa using hcop
  have h1 := invMod_mul_right_modEq hm hcop'
  have h2 := invMod_mul_right_modEq hm hcop
  have hmul : (-x) * invMod m (-x) ≡ (-x) * (-invMod m x) [ZMOD (m : ℤ)] := by
    have hneg : (-x) * (-invMod m x) = x * invMod m x := by ring
    rw [hneg, mul_comm (-x), mul_comm x]
    exact h1.trans h2.symm
  have h3 := hmul.mul_left (invMod m (-x))
  have h4 := (invMod_mul_right_modEq hm hcop').mul_right (invMod m (-x))
  have h5 := (invMod_mul_right_modEq hm hcop').mul_right (-invMod m x)
  rw [mul_assoc] at h4 h5
  have hL : invMod m (-x) ≡ invMod m (-x) * ((-x) * invMod m (-x)) [ZMOD (m : ℤ)] := by
    simpa [mul_assoc] using h4.symm
  have hR : invMod m (-x) * ((-x) * (-invMod m x)) ≡ -invMod m x [ZMOD (m : ℤ)] := by
    simpa [mul_assoc] using h5
  exact (hL.trans h3).trans hR

private lemma pairF_neg (Q₀ : BinQuad) {s n₁ n₂ : ℕ} (hs : 0 < s) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (B₁ B₂ h₁ h₂ r : ℤ) :
    let Q₁ : BinQuad := ⟨-Q₀.a, -Q₀.b, -Q₀.c⟩
    pairF Q₁ s n₁ n₂ (-B₁) (-B₂) h₁ h₂ r = pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ r := by
  intro Q₁
  have hvalid : pairValid Q₁ s n₁ n₂ (-B₁) (-B₂) r ↔ pairValid Q₀ s n₁ n₂ B₁ B₂ r := by
    unfold pairValid; dsimp only [Q₁]
    have h1 : 2 * -Q₀.a * r + (-Q₀.b - -B₁) * (s : ℤ) = -(2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)) := by ring
    have h1p : 2 * -Q₀.a * r + (-Q₀.b + -B₁) * (s : ℤ) = -(2 * Q₀.a * r + (Q₀.b + B₁) * (s : ℤ)) := by ring
    have h2 : 2 * -Q₀.a * r + (-Q₀.b - -B₂) * (s : ℤ) = -(2 * Q₀.a * r + (Q₀.b - B₂) * (s : ℤ)) := by ring
    have h2p : 2 * -Q₀.a * r + (-Q₀.b + -B₂) * (s : ℤ) = -(2 * Q₀.a * r + (Q₀.b + B₂) * (s : ℤ)) := by ring
    rw [h1, h1p, h2, h2p, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_neg]
  have hphase : ∀ (n : ℕ) (hn : 0 < n) (B h : ℤ),
      Nat.Coprime (2 * Q₀.a * r + (Q₀.b - B) * (s : ℤ)).natAbs (smoothPart s n * n) →
      arithPhase Q₁ s n (-B) r h = arithPhase Q₀ s n B r h := by
    intro n hn B h hcop
    unfold arithPhase; dsimp only [Q₁]
    congr 1
    set m : ℕ := smoothPart s n * n
    have hm_pos : 0 < m := Nat.mul_pos (smoothPart_pos s n) hn
    have hlin : 2 * -Q₀.a * r + (-Q₀.b - -B) * (s : ℤ) = -(2 * Q₀.a * r + (Q₀.b - B) * (s : ℤ)) := by ring
    rw [hlin]
    refine e_div_eq_of_modEq hm_pos ?_
    have hinv := invMod_neg_modEq hm_pos hcop
    have hmul := hinv.mul_left (h * (2 * -Q₀.a) * invMod m (coprimePart s n : ℤ))
    have hsimp : h * (2 * -Q₀.a) * invMod m (coprimePart s n : ℤ) * -invMod m (2 * Q₀.a * r + (Q₀.b - B) * (s : ℤ)) =
        h * (2 * Q₀.a) * invMod m (coprimePart s n : ℤ) * invMod m (2 * Q₀.a * r + (Q₀.b - B) * (s : ℤ)) := by ring
    rwa [hsimp] at hmul
  unfold pairF
  by_cases hv : pairValid Q₀ s n₁ n₂ B₁ B₂ r
  · rw [if_pos (hvalid.mpr hv), if_pos hv]
    have hc1 : Nat.Coprime (2 * Q₀.a * r + (Q₀.b - B₁) * (s : ℤ)).natAbs (smoothPart s n₁ * n₁) :=
      (coprime_smoothPart_mul_of_coprime hv.2.1.symm).symm
    have hc2 : Nat.Coprime (2 * Q₀.a * r + (Q₀.b - B₂) * (s : ℤ)).natAbs (smoothPart s n₂ * n₂) :=
      (coprime_smoothPart_mul_of_coprime hv.2.2.2.1.symm).symm
    rw [hphase n₁ hn₁ B₁ h₁ hc1, hphase n₂ hn₂ B₂ h₂ hc2]
  · rw [if_neg (mt hvalid.mp hv), if_neg hv]

/-- Extension of `pair_incomplete_weighted_sum_bound` to any `Q₀.a ≠ 0` (handling indefinite forms). -/
theorem pair_incomplete_weighted_sum_bound_ne_zero (Q₀ : BinQuad) (ha : Q₀.a ≠ 0)
    {s n₁ n₂ : ℕ} (hs : 0 < s) (hn₁ : Squarefree n₁) (hn₂ : Squarefree n₂)
    (hcop1 : Nat.Coprime n₁ (2 * Q₀.a.natAbs)) (hcop2 : Nat.Coprime n₂ (2 * Q₀.a.natAbs))
    (B₁ B₂ h₁ h₂ : ℤ) (R : ℕ) (M_lo M_hi : ℤ)
    (φ : ℤ → ℂ) {V_φ : ℝ} (hV_φ : 0 ≤ V_φ)
    (hTV : ∀ a b : ℤ, Finset.Icc a b ⊆
      (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun r => M_lo < Q₀.eval r s ∧ Q₀.eval r s ≤ M_hi) →
      a ≤ b → ‖φ b‖ + ∑ r ∈ Finset.Ico a b, ‖φ (r + 1) - φ r‖ ≤ V_φ) :
    let q := s * Nat.lcm n₁ n₂
    let s_pure := coprimePart s (n₁ * n₂)
    let s_bad := smoothPart s (n₁ * n₂)
    let u₁ := coprimePart n₁ (s * n₂)
    let u₂ := coprimePart n₂ (s * n₁)
    let S := (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun r => M_lo < Q₀.eval r s ∧ Q₀.eval r s ≤ M_hi)
    ‖∑ r ∈ S, φ r * pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ r‖ ≤
      2 * V_φ * (
        (((2 * R + 1 : ℕ) : ℝ) / Real.sqrt (s_pure : ℝ)) * (s_pure.divisors.card : ℝ) *
          Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs s_pure : ℝ) +
        (s_pure.divisors.card : ℝ) ^ 2 *
          (6 : ℝ) ^ (u₁.primeFactors.card + u₂.primeFactors.card) *
          (Real.log (q : ℝ) + 1) *
          Real.sqrt ((s_pure : ℝ) * ((s_bad : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ))) := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · let Q₁ : BinQuad := ⟨-Q₀.a, -Q₀.b, -Q₀.c⟩
    have ha1 : 0 < Q₁.a := by dsimp only [Q₁]; omega
    have hcop1' : Nat.Coprime n₁ (2 * Q₁.a.natAbs) := by simpa [Q₁] using hcop1
    have hcop2' : Nat.Coprime n₂ (2 * Q₁.a.natAbs) := by simpa [Q₁] using hcop2
    have hS_eq : (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun r => M_lo < Q₀.eval r s ∧ Q₀.eval r s ≤ M_hi) =
        (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun r => (-M_hi - 1) < Q₁.eval r s ∧ Q₁.eval r s ≤ (-M_lo - 1)) := by
      ext r; simp only [Finset.mem_filter]; constructor <;>
      · rintro ⟨hr, h1, h2⟩
        have hev : Q₁.eval r s = -(Q₀.eval r s) := by unfold BinQuad.eval; dsimp only [Q₁]; ring
        refine ⟨hr, by omega, by omega⟩
    have hTV' : ∀ a b : ℤ, Finset.Icc a b ⊆
        (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun r => (-M_hi - 1) < Q₁.eval r s ∧ Q₁.eval r s ≤ (-M_lo - 1)) →
        a ≤ b → ‖φ b‖ + ∑ r ∈ Finset.Ico a b, ‖φ (r + 1) - φ r‖ ≤ V_φ := by
      intro a b hsub hab; rw [← hS_eq] at hsub; exact hTV a b hsub hab
    have hbd := pair_incomplete_weighted_sum_bound Q₁ ha1 hs hn₁ hn₂ hcop1' hcop2' (-B₁) (-B₂) h₁ h₂ R
      (-M_hi - 1) (-M_lo - 1) φ hV_φ hTV'
    have hsum_eq : ∑ r ∈ (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun r => M_lo < Q₀.eval r s ∧ Q₀.eval r s ≤ M_hi),
          φ r * pairF Q₀ s n₁ n₂ B₁ B₂ h₁ h₂ r =
        ∑ r ∈ (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun r => (-M_hi - 1) < Q₁.eval r s ∧ Q₁.eval r s ≤ (-M_lo - 1)),
          φ r * pairF Q₁ s n₁ n₂ (-B₁) (-B₂) h₁ h₂ r := by
      rw [hS_eq]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pairF_neg Q₀ hs (Nat.pos_of_ne_zero hn₁.ne_zero) (Nat.pos_of_ne_zero hn₂.ne_zero)]
    dsimp only; rw [hsum_eq]; exact hbd
  · exact pair_incomplete_weighted_sum_bound Q₀ hpos hs hn₁ hn₂ hcop1 hcop2 B₁ B₂ h₁ h₂ R M_lo M_hi φ hV_φ hTV

/-- Periodicity modulo `d` of `h ↦ boxWeightHat K L X (h / d) * ∑_{ν ∈ rootSet d} e(h ν / d)`. -/
lemma smoothQuadTerm_periodic (g : QuadPoly) (K L X : ℕ) {d : ℕ} (hd : 0 < d) :
    ∀ h₁ h₂ : ℤ, h₁ ≡ h₂ [ZMOD (d : ℤ)] →
      boxWeightHat K L X ((h₁ : ℝ) / (d : ℝ)) *
        (∑ ν ∈ g.rootSet d, e (((h₁ : ℝ) * (ν : ℝ)) / (d : ℝ))) =
      boxWeightHat K L X ((h₂ : ℝ) / (d : ℝ)) *
        (∑ ν ∈ g.rootSet d, e (((h₂ : ℝ) * (ν : ℝ)) / (d : ℝ))) := by
  intro h₁ h₂ hmod
  refine congrArg₂ (· * ·) ?_ ?_
  · unfold boxWeightHat
    refine Finset.sum_congr rfl fun n _ => ?_
    refine congrArg ((boxWeight K L X n : ℂ) * ·) ?_
    have harg : ∀ h : ℤ, -(n : ℝ) * ((h : ℝ) / (d : ℝ)) = (((-n * h : ℤ) : ℝ)) / (d : ℝ) := by
      intro h; push_cast; ring
    rw [harg h₁, harg h₂]
    exact e_div_eq_of_modEq hd (hmod.mul_left (-n))
  · refine Finset.sum_congr rfl fun ν _ => ?_
    have harg : ∀ h : ℤ, ((h : ℝ) * (ν : ℝ)) / (d : ℝ) = (((h * (ν : ℤ) : ℤ) : ℝ)) / (d : ℝ) := by
      intro h; push_cast; ring
    rw [harg h₁, harg h₂]
    exact e_div_eq_of_modEq hd (hmod.mul_right (ν : ℤ))

/-- Rapid-decay Fourier tail bound on a large dyadic block (`M₀ * N₀ > X^{999/1000}`):
for `K = 40000`, `L = ⌊X^{9996/10000} / (2 K)⌋₊`, `H₀ = ⌈8 K M₀ N₀ / X^{9995/10000}⌉₊`,
and `X ≥ 10^8`, truncating the Fourier sum of `smoothQuadRem` at `1 ≤ |h| ≤ H₀` incurs error `≤ 4`. -/
lemma fourier_tail_block_bound (g : QuadPoly) {X M₀ M_hi N₀ N_hi : ℕ}
    (hX : (10 ^ 8 : ℕ) ≤ X) (hM₀ : 1 ≤ M₀) (hMhi : M_hi < 2 * M₀)
    (hN₀ : 1 ≤ N₀) (hNhi : N_hi < 2 * N₀)
    (hMN_hi : ((M₀ : ℝ) * (N₀ : ℝ)) ≤ (X : ℝ) ^ (1082 / 1000 : ℝ))
    (hMN_lo : (X : ℝ) ^ (999 / 1000 : ℝ) ≤ ((M₀ : ℝ) * (N₀ : ℝ)))
    (α β : ℕ → ℝ) (hα : ∀ m, |α m| ≤ 1) (hβ : ∀ n, |β n| ≤ 1) :
    let K : ℕ := 40000
    let L : ℕ := ⌊(X : ℝ) ^ (9996 / 10000 : ℝ) / (2 * (K : ℝ))⌋₊
    let H₀ : ℕ := ⌈8 * (K : ℝ) * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ)⌉₊
    ‖(∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then
          ((α m * β n * (smoothQuadCount g K L X (m * n) -
            (X : ℝ) * (g.rho (m * n) : ℝ) / ((m * n : ℕ) : ℝ)) : ℝ) : ℂ)
        else 0) -
      (∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then
          ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
            ((∑ h ∈ Finset.Icc (1 : ℤ) (H₀ : ℤ),
                boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                  ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))) +
             (∑ h ∈ Finset.Icc (-(H₀ : ℤ)) (-1 : ℤ),
                boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                  ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))))
        else 0)‖ ≤ 4 := by
  intro K L H₀
  have hX_R : (10 ^ 8 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hX9995 : (10 ^ 7 : ℝ) ≤ (X : ℝ) ^ (9995 / 10000 : ℝ) := by
    have h1 : ((10 ^ 8 : ℝ)) ^ (9995 / 10000 : ℝ) ≤ (X : ℝ) ^ (9995 / 10000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by norm_num at hX_R ⊢; linarith) (by norm_num)
    have h2 : (10 ^ 7 : ℝ) ≤ ((10 ^ 8 : ℝ)) ^ (9995 / 10000 : ℝ) := by
      rw [show (10 ^ 8 : ℝ) = (10 : ℝ) ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      rw [show (10 ^ 7 : ℝ) = (10 : ℝ) ^ (7 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h2.trans h1
  have hX9996 : (10 ^ 7 : ℝ) ≤ (X : ℝ) ^ (9996 / 10000 : ℝ) := by
    exact hX9995.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
  have hL_ge : (X : ℝ) ^ (9996 / 10000 : ℝ) / (K : ℝ) ≤ 2 * ((2 * L + 1 : ℕ) : ℝ) := by
    have hfl : (X : ℝ) ^ (9996 / 10000 : ℝ) / (2 * (K : ℝ)) - 1 < (L : ℝ) :=
      Nat.sub_one_lt_floor _
    have hK_eq : (K : ℝ) = 40000 := by dsimp only [K]; norm_num
    push_cast; linarith
  have hH₀_ge : 8 * (K : ℝ) * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ) ≤ (H₀ : ℝ) :=
    Nat.le_ceil _
  have hH₀_lt_half : H₀ < (M₀ * N₀) / 2 := by
    have hceil : (H₀ : ℝ) < 8 * (K : ℝ) * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hratio : 8 * (K : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ) ≤ 1 / 10 := by
      have hK_eq : (K : ℝ) = 40000 := by dsimp only [K]; norm_num
      rw [div_le_iff₀ (by positivity), hK_eq]; linarith
    have hMN_ge : (1000 : ℝ) ≤ (M₀ : ℝ) * (N₀ : ℝ) := by
      have h1 : (1000 : ℝ) ≤ (X : ℝ) ^ (999 / 1000 : ℝ) := by
        have ha : (10 : ℝ) ^ (3 : ℝ) ≤ (10 : ℝ) ^ ((8 : ℝ) * (999 / 1000 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have hb : (10 : ℝ) ^ ((8 : ℝ) * (999 / 1000 : ℝ)) = ((10 ^ 8 : ℝ)) ^ (999 / 1000 : ℝ) := by
          rw [Real.rpow_mul (by norm_num)]; norm_num
        have hc : ((10 ^ 8 : ℝ)) ^ (999 / 1000 : ℝ) ≤ (X : ℝ) ^ (999 / 1000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by norm_num at hX_R ⊢; linarith) (by norm_num)
        have hd : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) := by norm_num
        linarith
      linarith
    have hR : (H₀ : ℝ) + 1 < ((M₀ * N₀ : ℕ) : ℝ) / 2 := by
      have hmul : 8 * (K : ℝ) * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ) ≤
          (1 / 10) * ((M₀ : ℝ) * (N₀ : ℝ)) := by
        rw [show 8 * (K : ℝ) * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ) =
          (8 * (K : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) * ((M₀ : ℝ) * (N₀ : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right hratio (by positivity)
      rw [Nat.cast_mul]; linarith
    have hR2 : ((2 * H₀ + 2 : ℕ) : ℝ) < ((M₀ * N₀ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; push_cast; rw [Nat.cast_mul] at hR; linarith
    have hN2 : 2 * H₀ + 2 < M₀ * N₀ := by exact_mod_cast hR2
    omega
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hinner : ∀ m ∈ Finset.Icc M₀ M_hi,
      ‖(∑ n ∈ Finset.Icc N₀ N_hi, if Nat.Coprime m n then
          ((α m * β n * (smoothQuadCount g K L X (m * n) -
            (X : ℝ) * (g.rho (m * n) : ℝ) / ((m * n : ℕ) : ℝ)) : ℝ) : ℂ) else 0) -
       (∑ n ∈ Finset.Icc N₀ N_hi, if Nat.Coprime m n then
          ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
            ((∑ h ∈ Finset.Icc (1 : ℤ) (H₀ : ℤ),
                boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                  ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))) +
             (∑ h ∈ Finset.Icc (-(H₀ : ℤ)) (-1 : ℤ),
                boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                  ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ)))) else 0)‖ ≤
        (N₀ : ℝ) * (4 * (M₀ : ℝ) * (N₀ : ℝ) * (X : ℝ) ^ (-3 : ℝ)) := by
    intro m hm
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ Finset.Icc N₀ N_hi,
        ‖(if Nat.Coprime m n then
            ((α m * β n * (smoothQuadCount g K L X (m * n) -
              (X : ℝ) * (g.rho (m * n) : ℝ) / ((m * n : ℕ) : ℝ)) : ℝ) : ℂ) else 0) -
         (if Nat.Coprime m n then
            ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
              ((∑ h ∈ Finset.Icc (1 : ℤ) (H₀ : ℤ),
                  boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                    ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))) +
               (∑ h ∈ Finset.Icc (-(H₀ : ℤ)) (-1 : ℤ),
                  boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                    ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ)))) else 0)‖ ≤
          4 * (M₀ : ℝ) * (N₀ : ℝ) * (X : ℝ) ^ (-3 : ℝ) := by
      intro n hn
      by_cases hcop : Nat.Coprime m n
      · rw [if_pos hcop, if_pos hcop]
        have hm1 : M₀ ≤ m ∧ m < 2 * M₀ := by rw [Finset.mem_Icc] at hm; omega
        have hn1 : N₀ ≤ n ∧ n < 2 * N₀ := by rw [Finset.mem_Icc] at hn; omega
        have hd_pos : 0 < m * n := Nat.mul_pos (by omega) (by omega)
        have hd_ge : M₀ * N₀ ≤ m * n := Nat.mul_le_mul hm1.1 hn1.1
        have hd_le : ((m * n : ℕ) : ℝ) ≤ 4 * (M₀ : ℝ) * (N₀ : ℝ) := by
          have : m * n ≤ 4 * M₀ * N₀ := by nlinarith
          exact_mod_cast this
        have hF := smoothQuadRem_eq_fourier g K L X hd_pos
        rw [Complex.ofReal_mul, hF, ← mul_assoc, ← mul_sub, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, norm_div, norm_one, Complex.norm_natCast]
        have hαβ : |α m * β n| ≤ 1 := by
          rw [abs_mul]; exact mul_le_one₀ (hα m) (abs_nonneg _) (hβ n)
        have hsplit := split_freq_Ico_tail (d := m * n) (H₀ := H₀) hd_pos
          (fun h => boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
            ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ)))
          (smoothQuadTerm_periodic g K L X hd_pos)
        have hH_eq : min H₀ (m * n / 2) = H₀ := min_eq_left (by omega)
        have hnot_mid : ¬((m * n) % 2 = 0 ∧ (m * n) / 2 ≤ H₀) := by omega
        dsimp only at hsplit
        rw [hH_eq, if_neg hnot_mid, zero_add] at hsplit
        have hmid_le : ∑ h ∈ (Finset.Ico 1 (m * n)).filter (fun h => H₀ < min h (m * n - h)),
            ‖boxWeightHat K L X (((h : ℤ) : ℝ) / ((m * n : ℕ) : ℝ)) *
              ∑ ν ∈ g.rootSet (m * n), e ((((h : ℤ) : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))‖ ≤
            ((m * n : ℕ) : ℝ) * (((m * n : ℕ) : ℝ) * (X : ℝ) ^ (-3 : ℝ)) := by
          have hht : ∀ h ∈ (Finset.Ico 1 (m * n)).filter (fun h => H₀ < min h (m * n - h)),
              ‖boxWeightHat K L X (((h : ℤ) : ℝ) / ((m * n : ℕ) : ℝ)) *
                ∑ ν ∈ g.rootSet (m * n), e ((((h : ℤ) : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))‖ ≤
                ((m * n : ℕ) : ℝ) * (X : ℝ) ^ (-3 : ℝ) := by
            intro h hh
            rw [Finset.mem_filter, Finset.mem_Ico] at hh
            rw [norm_mul, Int.cast_natCast]
            have hhat := norm_boxWeightHat_div_le K L X hh.1.1 hh.1.2
            have hbase : ((m * n : ℕ) : ℝ) / (2 * ((2 * L + 1 : ℕ) : ℝ) * ((min h (m * n - h) : ℕ) : ℝ)) ≤
                (X : ℝ) ^ (-(1 / 10000 : ℝ)) := by
              have hmin_ge : (H₀ : ℝ) ≤ ((min h (m * n - h) : ℕ) : ℝ) := by exact_mod_cast hh.2.le
              have hden_ge : ((X : ℝ) ^ (9996 / 10000 : ℝ) / (K : ℝ)) *
                  (8 * (K : ℝ) * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ)) ≤
                  2 * ((2 * L + 1 : ℕ) : ℝ) * ((min h (m * n - h) : ℕ) : ℝ) :=
                mul_le_mul hL_ge (hH₀_ge.trans hmin_ge) (by positivity) (by positivity)
              have hden_simp : ((X : ℝ) ^ (9996 / 10000 : ℝ) / (K : ℝ)) *
                  (8 * (K : ℝ) * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ)) =
                  8 * ((M₀ : ℝ) * (N₀ : ℝ)) * (X : ℝ) ^ (1 / 10000 : ℝ) := by
                have hK0 : (K : ℝ) ≠ 0 := by dsimp only [K]; norm_num
                have hpow : (X : ℝ) ^ (9996 / 10000 : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ) =
                    (X : ℝ) ^ (1 / 10000 : ℝ) := by
                  rw [← Real.rpow_sub hX_pos]; norm_num
                calc ((X : ℝ) ^ (9996 / 10000 : ℝ) / (K : ℝ)) *
                      (8 * (K : ℝ) * ((M₀ : ℝ) * (N₀ : ℝ)) / (X : ℝ) ^ (9995 / 10000 : ℝ))
                    = 8 * ((M₀ : ℝ) * (N₀ : ℝ)) * ((X : ℝ) ^ (9996 / 10000 : ℝ) / (X : ℝ) ^ (9995 / 10000 : ℝ)) := by
                        field_simp [hK0]
                  _ = 8 * ((M₀ : ℝ) * (N₀ : ℝ)) * (X : ℝ) ^ (1 / 10000 : ℝ) := by rw [hpow]
              rw [hden_simp] at hden_ge
              calc ((m * n : ℕ) : ℝ) / (2 * ((2 * L + 1 : ℕ) : ℝ) * ((min h (m * n - h) : ℕ) : ℝ))
                  ≤ (4 * (M₀ : ℝ) * (N₀ : ℝ)) / (8 * ((M₀ : ℝ) * (N₀ : ℝ)) * (X : ℝ) ^ (1 / 10000 : ℝ)) :=
                    div_le_div₀ (by positivity) hd_le (by positivity) hden_ge
                _ = (1 / 2) * (X : ℝ) ^ (-(1 / 10000 : ℝ)) := by
                    rw [Real.rpow_neg hX_pos.le]
                    field_simp [show (M₀ : ℝ) ≠ 0 by positivity, show (N₀ : ℝ) ≠ 0 by positivity]; ring
                _ ≤ (X : ℝ) ^ (-(1 / 10000 : ℝ)) := by linarith [Real.rpow_pos_of_pos hX_pos (-(1 / 10000 : ℝ))]
            have hhat_le : ‖boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ))‖ ≤ (X : ℝ) ^ (-3 : ℝ) := by
              have hpow : (((m * n : ℕ) : ℝ) / (2 * ((2 * L + 1 : ℕ) : ℝ) * ((min h (m * n - h) : ℕ) : ℝ))) ^ K ≤
                  (X : ℝ) ^ (-4 : ℝ) := by
                calc (((m * n : ℕ) : ℝ) / (2 * ((2 * L + 1 : ℕ) : ℝ) * ((min h (m * n - h) : ℕ) : ℝ))) ^ K
                    ≤ ((X : ℝ) ^ (-(1 / 10000 : ℝ))) ^ K := pow_le_pow_left₀ (by positivity) hbase K
                  _ = (X : ℝ) ^ (-(1 / 10000 : ℝ) * (K : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
                  _ = (X : ℝ) ^ (-4 : ℝ) := by dsimp only [K]; norm_num
              calc ‖boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ))‖
                  ≤ ((X : ℝ) ^ (-4 : ℝ)) * (X : ℝ) := hhat.trans (mul_le_mul_of_nonneg_right hpow hX_pos.le)
                _ = (X : ℝ) ^ (-3 : ℝ) := by
                    conv_lhs => rhs; rw [← Real.rpow_one (X : ℝ)]
                    rw [← Real.rpow_add hX_pos]; norm_num
            have hroots : ‖∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))‖ ≤
                ((m * n : ℕ) : ℝ) := by
              calc ‖∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))‖
                  ≤ ∑ ν ∈ g.rootSet (m * n), ‖e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))‖ := norm_sum_le _ _
                _ = ((g.rootSet (m * n)).card : ℝ) := by simp [norm_e]
                _ ≤ ((m * n : ℕ) : ℝ) := by
                    have : (g.rootSet (m * n)).card ≤ m * n := by
                      unfold QuadPoly.rootSet
                      exact (Finset.card_filter_le _ _).trans (by simp)
                    exact_mod_cast this
            calc ‖boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ))‖ *
                  ‖∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))‖
                ≤ (X : ℝ) ^ (-3 : ℝ) * ((m * n : ℕ) : ℝ) :=
                  mul_le_mul hhat_le hroots (norm_nonneg _) (by positivity)
              _ = ((m * n : ℕ) : ℝ) * (X : ℝ) ^ (-3 : ℝ) := by ring
          have hcard_le : (((Finset.Ico 1 (m * n)).filter (fun h => H₀ < min h (m * n - h))).card : ℝ) ≤
              ((m * n : ℕ) : ℝ) := by
            have : ((Finset.Ico 1 (m * n)).filter (fun h => H₀ < min h (m * n - h))).card ≤ m * n :=
              (Finset.card_filter_le _ _).trans (by simp)
            exact_mod_cast this
          calc ∑ h ∈ (Finset.Ico 1 (m * n)).filter (fun h => H₀ < min h (m * n - h)),
                ‖boxWeightHat K L X (((h : ℤ) : ℝ) / ((m * n : ℕ) : ℝ)) *
                  ∑ ν ∈ g.rootSet (m * n), e ((((h : ℤ) : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))‖
              ≤ ∑ _h ∈ (Finset.Ico 1 (m * n)).filter (fun h => H₀ < min h (m * n - h)),
                  (((m * n : ℕ) : ℝ) * (X : ℝ) ^ (-3 : ℝ)) := Finset.sum_le_sum hht
            _ = (((Finset.Ico 1 (m * n)).filter (fun h => H₀ < min h (m * n - h))).card : ℝ) *
                  (((m * n : ℕ) : ℝ) * (X : ℝ) ^ (-3 : ℝ)) := by simp
            _ ≤ ((m * n : ℕ) : ℝ) * (((m * n : ℕ) : ℝ) * (X : ℝ) ^ (-3 : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard_le (by positivity)
        have hdiff_le : ‖(∑ h ∈ Finset.Ico 1 (m * n),
                boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                  ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))) -
              ((∑ h ∈ Finset.Icc (1 : ℤ) (H₀ : ℤ),
                  boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                    ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))) +
               (∑ h ∈ Finset.Icc (-(H₀ : ℤ)) (-1 : ℤ),
                  boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                    ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))))‖ ≤
            ((m * n : ℕ) : ℝ) * (((m * n : ℕ) : ℝ) * (X : ℝ) ^ (-3 : ℝ)) := by
          have hco : (∑ h ∈ Finset.Ico 1 (m * n),
                boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                  ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))) =
              (∑ h ∈ Finset.Ico 1 (m * n),
                boxWeightHat K L X (((h : ℤ) : ℝ) / ((m * n : ℕ) : ℝ)) *
                  ∑ ν ∈ g.rootSet (m * n), e ((((h : ℤ) : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))) := by
            refine Finset.sum_congr rfl fun h _ => by simp
          rw [hco]; exact hsplit.trans hmid_le
        calc |α m * β n| * (1 / ((m * n : ℕ) : ℝ)) *
              ‖(∑ h ∈ Finset.Ico 1 (m * n), _) - (_ + _)‖
            ≤ 1 * (1 / ((m * n : ℕ) : ℝ)) * (((m * n : ℕ) : ℝ) * (((m * n : ℕ) : ℝ) * (X : ℝ) ^ (-3 : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hαβ (by positivity)) hdiff_le (norm_nonneg _) (by positivity)
          _ = ((m * n : ℕ) : ℝ) * (X : ℝ) ^ (-3 : ℝ) := by
              have hd0 : ((m * n : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hd0]
          _ ≤ 4 * (M₀ : ℝ) * (N₀ : ℝ) * (X : ℝ) ^ (-3 : ℝ) :=
              mul_le_mul_of_nonneg_right hd_le (by positivity)
      · rw [if_neg hcop, if_neg hcop, sub_self, norm_zero]; positivity
    have hcardN : ((Finset.Icc N₀ N_hi).card : ℝ) ≤ (N₀ : ℝ) := by
      have : (Finset.Icc N₀ N_hi).card ≤ N₀ := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    calc ∑ n ∈ Finset.Icc N₀ N_hi, _ ≤ ∑ _n ∈ Finset.Icc N₀ N_hi, (4 * (M₀ : ℝ) * (N₀ : ℝ) * (X : ℝ) ^ (-3 : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc N₀ N_hi).card : ℝ) * (4 * (M₀ : ℝ) * (N₀ : ℝ) * (X : ℝ) ^ (-3 : ℝ)) := by simp
      _ ≤ (N₀ : ℝ) * (4 * (M₀ : ℝ) * (N₀ : ℝ) * (X : ℝ) ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcardN (by positivity)
  have hcardM : ((Finset.Icc M₀ M_hi).card : ℝ) ≤ (M₀ : ℝ) := by
    have : (Finset.Icc M₀ M_hi).card ≤ M₀ := by rw [Nat.card_Icc]; omega
    exact_mod_cast this
  calc ∑ m ∈ Finset.Icc M₀ M_hi, _
      ≤ ∑ _m ∈ Finset.Icc M₀ M_hi, ((N₀ : ℝ) * (4 * (M₀ : ℝ) * (N₀ : ℝ) * (X : ℝ) ^ (-3 : ℝ))) :=
        Finset.sum_le_sum hinner
    _ = ((Finset.Icc M₀ M_hi).card : ℝ) * ((N₀ : ℝ) * (4 * (M₀ : ℝ) * (N₀ : ℝ) * (X : ℝ) ^ (-3 : ℝ))) := by simp
    _ ≤ (M₀ : ℝ) * ((N₀ : ℝ) * (4 * (M₀ : ℝ) * (N₀ : ℝ) * (X : ℝ) ^ (-3 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcardM (by positivity)
    _ = 4 * ((M₀ : ℝ) * (N₀ : ℝ)) ^ 2 * (X : ℝ) ^ (-3 : ℝ) := by ring
    _ ≤ 4 * ((X : ℝ) ^ (1082 / 1000 : ℝ)) ^ 2 * (X : ℝ) ^ (-3 : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hMN_hi 2
    _ = 4 * (X : ℝ) ^ (-(836 / 1000 : ℝ)) := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_pos.le, mul_assoc, ← Real.rpow_add hX_pos]
        norm_num
    _ ≤ 4 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← Real.rpow_zero (X : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    _ = 4 := mul_one 4

/-- CRT bijection on quadratic root sets for coprime moduli `m, n ≥ 1`. -/
lemma rootSet_mul_sum (g : QuadPoly) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) (F : ℕ → ℂ) :
    ∑ ν ∈ g.rootSet (m * n), F ν =
      ∑ ν_m ∈ g.rootSet m, ∑ ν_n ∈ g.rootSet n, F ((Nat.chineseRemainder hcop ν_m ν_n).val % (m * n)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun ν _ => (ν % m, ν % n)) ?_ ?_ ?_ ?_
  · intro ν hν
    rw [Finset.mem_product]
    refine ⟨g.rootLift_mem_rootSet_mod (by omega) hν, ?_⟩
    have hcomm : ν ∈ g.rootSet (n * m) := by rwa [mul_comm]
    exact g.rootLift_mem_rootSet_mod (by omega) hcomm
  · intro ν₁ hν₁ ν₂ hν₂ heq
    have hm1 : ν₁ % m = ν₂ % m := congrArg Prod.fst heq
    have hn1 : ν₁ % n = ν₂ % n := congrArg Prod.snd heq
    have hmod : ν₁ ≡ ν₂ [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hn1⟩
    have hlt1 : ν₁ < m * n := (g.mem_rootSet_iff.mp hν₁).1
    have hlt2 : ν₂ < m * n := (g.mem_rootSet_iff.mp hν₂).1
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact hmod
  · intro p hp
    rw [Finset.mem_product] at hp
    let ν := (Nat.chineseRemainder hcop p.1 p.2).val % (m * n)
    have hcrt := (Nat.chineseRemainder hcop p.1 p.2).property
    have hν_m : ν % m = p.1 := by
      have h1 : ν ≡ (Nat.chineseRemainder hcop p.1 p.2).val [MOD m] :=
        (Nat.mod_modEq _ (m * n)).of_dvd (dvd_mul_right m n)
      have h2 : ν ≡ p.1 [MOD m] := h1.trans hcrt.1
      rw [Nat.ModEq, Nat.mod_eq_of_lt (g.mem_rootSet_iff.mp hp.1).1] at h2
      exact h2
    have hν_n : ν % n = p.2 := by
      have h1 : ν ≡ (Nat.chineseRemainder hcop p.1 p.2).val [MOD n] :=
        (Nat.mod_modEq _ (m * n)).of_dvd (dvd_mul_left n m)
      have h2 : ν ≡ p.2 [MOD n] := h1.trans hcrt.2
      rw [Nat.ModEq, Nat.mod_eq_of_lt (g.mem_rootSet_iff.mp hp.2).1] at h2
      exact h2
    have hν_mem : ν ∈ g.rootSet (m * n) := by
      refine g.mem_rootSet_iff.mpr ⟨Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)), ?_⟩
      have hdiv_m : (m : ℤ) ∣ g.eval (ν : ℤ) := by
        have hcong : (ν : ℤ) ≡ (p.1 : ℤ) [ZMOD (m : ℤ)] := by
          have : ν ≡ p.1 [MOD m] := by rw [Nat.ModEq, hν_m, Nat.mod_eq_of_lt (g.mem_rootSet_iff.mp hp.1).1]
          exact Int.natCast_modEq_iff.mpr this
        have hev : g.eval (ν : ℤ) ≡ g.eval (p.1 : ℤ) [ZMOD (m : ℤ)] := by
          unfold QuadPoly.eval
          exact (((hcong.pow 2).mul_left (g.a : ℤ)).add (hcong.mul_left g.b)).add_right g.c
        exact Int.modEq_zero_iff_dvd.mp (hev.trans (Int.modEq_zero_iff_dvd.mpr (g.mem_rootSet_iff.mp hp.1).2))
      have hdiv_n : (n : ℤ) ∣ g.eval (ν : ℤ) := by
        have hcong : (ν : ℤ) ≡ (p.2 : ℤ) [ZMOD (n : ℤ)] := by
          have : ν ≡ p.2 [MOD n] := by rw [Nat.ModEq, hν_n, Nat.mod_eq_of_lt (g.mem_rootSet_iff.mp hp.2).1]
          exact Int.natCast_modEq_iff.mpr this
        have hev : g.eval (ν : ℤ) ≡ g.eval (p.2 : ℤ) [ZMOD (n : ℤ)] := by
          unfold QuadPoly.eval
          exact (((hcong.pow 2).mul_left (g.a : ℤ)).add (hcong.mul_left g.b)).add_right g.c
        exact Int.modEq_zero_iff_dvd.mp (hev.trans (Int.modEq_zero_iff_dvd.mpr (g.mem_rootSet_iff.mp hp.2).2))
      have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
      push_cast; exact hcopZ.mul_dvd hdiv_m hdiv_n
    exact ⟨ν, hν_mem, Prod.ext hν_m hν_n⟩
  · intro ν hν
    congr 1
    have hcrt := (Nat.chineseRemainder hcop (ν % m) (ν % n)).property
    have hmod_m : (Nat.chineseRemainder hcop (ν % m) (ν % n)).val ≡ ν [MOD m] :=
      hcrt.1.trans (Nat.mod_modEq ν m)
    have hmod_n : (Nat.chineseRemainder hcop (ν % m) (ν % n)).val ≡ ν [MOD n] :=
      hcrt.2.trans (Nat.mod_modEq ν n)
    have hmod : (Nat.chineseRemainder hcop (ν % m) (ν % n)).val ≡ ν [MOD m * n] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_m, hmod_n⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt (g.mem_rootSet_iff.mp hν).1] at hmod
    exact hmod.symm

/-- Exact injectivity of the bounded reduced-form parameterization `(m, ν_m) ↦ (Q₀, M.r, M.s)`
for all `m ≥ |g.disc| + 1` and `ν_m ∈ g.rootSet m`. -/
lemma exists_form_param_inj (g : QuadPoly) (hb : Even g.b) :
    ∃ C_Q : ℝ, 1 ≤ C_Q ∧ ∀ {M₀ M_hi : ℕ}, |g.disc| < (M₀ : ℤ) → M_hi < 2 * M₀ →
      ∃ (Q_of : ℕ → ℕ → BinQuad) (M_of : ℕ → ℕ → SL2Z),
        (∀ m ∈ Finset.Icc M₀ M_hi, ∀ ν_m ∈ g.rootSet m,
          Q_of m ν_m ∈ BinQuad.reducedForms g.disc ∧
          0 < (M_of m ν_m).s ∧
          (Q_of m ν_m).eval (M_of m ν_m).r (M_of m ν_m).s = ((g.a * m : ℕ) : ℤ) ∧
          ((Q_of m ν_m).act (M_of m ν_m)).a = ((g.a * m : ℕ) : ℤ) ∧
          ((Q_of m ν_m).act (M_of m ν_m)).b = (2 * (g.a : ℤ) * (ν_m : ℤ) + g.b) % (2 * ((g.a * m : ℕ) : ℤ)) ∧
          |((M_of m ν_m).r : ℝ)| ≤ C_Q * Real.sqrt ((2 * g.a : ℕ) * (M₀ : ℝ)) ∧
          |((M_of m ν_m).s : ℝ)| ≤ C_Q * Real.sqrt ((2 * g.a : ℕ) * (M₀ : ℝ))) ∧
        (∀ m₁ ∈ Finset.Icc M₀ M_hi, ∀ ν₁ ∈ g.rootSet m₁,
          ∀ m₂ ∈ Finset.Icc M₀ M_hi, ∀ ν₂ ∈ g.rootSet m₂,
          Q_of m₁ ν₁ = Q_of m₂ ν₂ → (M_of m₁ ν₁).r = (M_of m₂ ν₂).r →
          (M_of m₁ ν₁).s = (M_of m₂ ν₂).s → m₁ = m₂ ∧ ν₁ = ν₂) := by
  obtain ⟨C_Q, hCQ1, hrep⟩ := BinQuad.exists_bounded_representation g.hdisc
  refine ⟨C_Q, hCQ1, fun {M₀ M_hi} hM₀ hMhi => ?_⟩
  have hhex : ∀ m ν_m : ℕ, m ∈ Finset.Icc M₀ M_hi ∧ ν_m ∈ g.rootSet m →
      ∃ p : BinQuad × SL2Z,
        p.1 ∈ BinQuad.reducedForms g.disc ∧ 0 < p.2.s ∧
        p.1.eval p.2.r p.2.s = ((g.a * m : ℕ) : ℤ) ∧
        (p.1.act p.2).a = ((g.a * m : ℕ) : ℤ) ∧
        (p.1.act p.2).b = (2 * (g.a : ℤ) * (ν_m : ℤ) + g.b) % (2 * ((g.a * m : ℕ) : ℤ)) ∧
        |(p.2.r : ℝ)| ≤ C_Q * Real.sqrt ((2 * g.a : ℕ) * (M₀ : ℝ)) ∧
        |(p.2.s : ℝ)| ≤ C_Q * Real.sqrt ((2 * g.a : ℕ) * (M₀ : ℝ)) := by
    intro m ν_m ⟨hm, hν⟩
    have hm1 : M₀ ≤ m ∧ m ≤ M_hi := Finset.mem_Icc.mp hm
    have hm_pos : 0 < m := by have : (0 : ℤ) ≤ |g.disc| := abs_nonneg _; omega
    let m' : ℕ := g.a * m
    have hm'_pos : 0 < m' := Nat.mul_pos g.a_pos hm_pos
    let B : ℤ := (2 * (g.a : ℤ) * (ν_m : ℤ) + g.b) % (2 * (m' : ℤ))
    have hdvd4 : (4 * (m' : ℤ)) ∣ B ^ 2 - g.disc := by
      have hdiv_eval : (m : ℤ) ∣ g.eval (ν_m : ℤ) := (g.mem_rootSet_iff.mp hν).2
      have h4a_eval : (4 * (m' : ℤ)) ∣ (2 * (g.a : ℤ) * (ν_m : ℤ) + g.b) ^ 2 - g.disc := by
        rcases hdiv_eval with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        have hid : 4 * (g.a : ℤ) * g.eval (ν_m : ℤ) = (2 * (g.a : ℤ) * (ν_m : ℤ) + g.b) ^ 2 - g.disc := by
          unfold QuadPoly.eval QuadPoly.disc; ring
        dsimp only [m']; push_cast; linear_combination -hid + 4 * (g.a : ℤ) * hw
      have hdiff_sq : (4 * (m' : ℤ)) ∣ B ^ 2 - (2 * (g.a : ℤ) * (ν_m : ℤ) + g.b) ^ 2 := by
        rcases hb with ⟨b₀, hb₀⟩
        have hmod : B ≡ 2 * (g.a : ℤ) * (ν_m : ℤ) + g.b [ZMOD (2 * (m' : ℤ))] :=
          Int.mod_modEq _ _
        rcases Int.modEq_iff_dvd.mp hmod with ⟨k, hk⟩
        refine ⟨k * ((m' : ℤ) * k - 2 * ((g.a : ℤ) * (ν_m : ℤ) + b₀)), ?_⟩
        have hB : B = 2 * ((g.a : ℤ) * (ν_m : ℤ) + b₀) - 2 * (m' : ℤ) * k := by linarith
        have hE : 2 * (g.a : ℤ) * (ν_m : ℤ) + g.b = 2 * ((g.a : ℤ) * (ν_m : ℤ) + b₀) := by linarith
        rw [hB, hE]; ring
      rcases h4a_eval with ⟨u, hu⟩
      rcases hdiff_sq with ⟨v, hv⟩
      exact ⟨u + v, by linarith⟩
    let Q : BinQuad := ⟨(m' : ℤ), B, (B ^ 2 - g.disc) / (4 * (m' : ℤ))⟩
    have hQ_disc : Q.disc = g.disc := by
      unfold BinQuad.disc; dsimp only [Q]
      have hmul := Int.mul_ediv_cancel' hdvd4
      linarith
    have hQ_a : 0 < Q.a := by dsimp only [Q]; exact_mod_cast hm'_pos
    obtain ⟨Q₀, hQ₀_mem, M, hact, hMs0, hr_bd, hs_bd⟩ := hrep Q hQ_disc hQ_a
    have hMs_pos : 0 < M.s := by
      by_contra hle
      have hs0 : M.s = 0 := by omega
      have hdet := M.det_one; rw [hs0, zero_mul, sub_zero] at hdet
      have hr_sq : M.r ^ 2 = 1 := by
        have h1 : M.r = 1 ∨ M.r = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet |>.imp And.left And.left
        rcases h1 with h1 | h1 <;> simp [h1]
      have hev : Q₀.eval M.r M.s = (m' : ℤ) := by
        have := congrArg BinQuad.a hact; rw [Q₀.act_a] at this; exact this
      unfold BinQuad.eval at hev
      rw [hs0, mul_zero, zero_pow (by norm_num), mul_zero, add_zero, add_zero, hr_sq, mul_one] at hev
      have ha_le := (BinQuad.mem_reducedForms_iff.mp hQ₀_mem).2.2.1
      have hm'_gt : |g.disc| < (m' : ℤ) := by
        have ha1 : 1 ≤ g.a := g.ha
        have : M₀ ≤ m' := by dsimp only [m']; nlinarith
        omega
      have : Q₀.a ≤ |g.disc| := (le_abs_self Q₀.a).trans ha_le
      omega
    have hQa_le : (Q.a : ℝ) ≤ ((2 * g.a : ℕ) : ℝ) * (M₀ : ℝ) := by
      dsimp only [Q, m']
      have : g.a * m ≤ 2 * g.a * M₀ := by nlinarith
      have hcast : ((g.a * m : ℕ) : ℝ) ≤ ((2 * g.a * M₀ : ℕ) : ℝ) := by exact_mod_cast this
      simpa [Nat.cast_mul] using hcast
    have hsqrt_le : Real.sqrt (Q.a : ℝ) ≤ Real.sqrt (((2 * g.a : ℕ) : ℝ) * (M₀ : ℝ)) :=
      Real.sqrt_le_sqrt hQa_le
    refine ⟨(Q₀, M), hQ₀_mem, hMs_pos, ?_, ?_, ?_,
      hr_bd.trans (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)),
      hs_bd.trans (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))⟩
    · rw [← Q₀.act_a M, hact]
    · rw [hact]
    · rw [hact]
  let chosen : ℕ → ℕ → BinQuad × SL2Z := fun m ν_m =>
    if h : m ∈ Finset.Icc M₀ M_hi ∧ ν_m ∈ g.rootSet m then Classical.choose (hhex m ν_m h)
    else (⟨1, 0, 1⟩, SL2Z.one)
  refine ⟨fun m ν_m => (chosen m ν_m).1, fun m ν_m => (chosen m ν_m).2, ?_, ?_⟩
  · intro m hm ν_m hν
    dsimp only [chosen]; rw [dif_pos ⟨hm, hν⟩]
    exact Classical.choose_spec (hhex m ν_m ⟨hm, hν⟩)
  · intro m₁ hm₁ ν₁ hν₁ m₂ hm₂ ν₂ hν₂ hQeq hreq hseq
    have hp1 := Classical.choose_spec (hhex m₁ ν₁ ⟨hm₁, hν₁⟩)
    have hp2 := Classical.choose_spec (hhex m₂ ν₂ ⟨hm₂, hν₂⟩)
    dsimp only [chosen] at hQeq hreq hseq
    rw [dif_pos ⟨hm₁, hν₁⟩, dif_pos ⟨hm₂, hν₂⟩] at hQeq hreq hseq
    set p1 := Classical.choose (hhex m₁ ν₁ ⟨hm₁, hν₁⟩)
    set p2 := Classical.choose (hhex m₂ ν₂ ⟨hm₂, hν₂⟩)
    have hm_eq : m₁ = m₂ := by
      have h1 := hp1.2.2.1; have h2 := hp2.2.2.1
      rw [hQeq, hreq, hseq] at h1
      have : g.a * m₁ = g.a * m₂ := by exact_mod_cast h1.symm.trans h2
      exact Nat.eq_of_mul_eq_mul_left g.a_pos this
    subst hm_eq
    refine ⟨rfl, ?_⟩
    set k : ℤ := p1.2.δ * p2.2.β - p1.2.β * p2.2.δ
    let T : SL2Z := ⟨1, k, 0, 1, by norm_num⟩
    have hM2_eq : p1.2.mul T = p2.2 := by
      refine SL2Z.ext_iff_fields ?_ ?_ ?_ ?_
      · dsimp only [SL2Z.mul, T]; linarith
      · dsimp only [SL2Z.mul, T, k]
        have hd1 := p1.2.det_one; have hd2 := p2.2.det_one
        rw [← hreq, ← hseq] at hd2
        linear_combination p2.2.β * hd1 - p1.2.β * hd2
      · dsimp only [SL2Z.mul, T]; linarith
      · dsimp only [SL2Z.mul, T, k]
        have hd1 := p1.2.det_one; have hd2 := p2.2.det_one
        rw [← hreq, ← hseq] at hd2
        linear_combination p2.2.δ * hd1 - p1.2.δ * hd2
    have hb_shift : (p2.1.act p2.2).b = (p1.1.act p1.2).b + 2 * (p1.1.act p1.2).a * k := by
      rw [← hQeq, ← hM2_eq, ← BinQuad.act_mul]
      unfold BinQuad.act; dsimp only [T]; ring
    have ha_pos : (0 : ℤ) < 2 * ((g.a * m₁ : ℕ) : ℤ) := by
      have hm1_pos : 0 < m₁ := by
        have := (Finset.mem_Icc.mp hm₁).1; have : (0 : ℤ) ≤ |g.disc| := abs_nonneg _; omega
      have : 0 < g.a * m₁ := Nat.mul_pos g.a_pos hm1_pos
      exact_mod_cast (by omega : 0 < 2 * (g.a * m₁))
    have hb1_lt := Int.emod_lt_of_pos (2 * (g.a : ℤ) * (ν₁ : ℤ) + g.b) ha_pos
    have hb1_nn := Int.emod_nonneg (2 * (g.a : ℤ) * (ν₁ : ℤ) + g.b) ha_pos.ne'
    have hb2_lt := Int.emod_lt_of_pos (2 * (g.a : ℤ) * (ν₂ : ℤ) + g.b) ha_pos
    have hb2_nn := Int.emod_nonneg (2 * (g.a : ℤ) * (ν₂ : ℤ) + g.b) ha_pos.ne'
    rw [hp1.2.2.2.1, hp1.2.2.2.2.1, hp2.2.2.2.2.1] at hb_shift
    have hk0 : k = 0 := by nlinarith
    have hb_eq : (2 * (g.a : ℤ) * (ν₁ : ℤ) + g.b) % (2 * ((g.a * m₁ : ℕ) : ℤ)) =
        (2 * (g.a : ℤ) * (ν₂ : ℤ) + g.b) % (2 * ((g.a * m₁ : ℕ) : ℤ)) := by
      rw [hk0, mul_zero, add_zero] at hb_shift; exact hb_shift.symm
    have hmod : 2 * (g.a : ℤ) * (ν₁ : ℤ) + g.b ≡ 2 * (g.a : ℤ) * (ν₂ : ℤ) + g.b [ZMOD (2 * ((g.a * m₁ : ℕ) : ℤ))] := hb_eq
    rcases Int.modEq_iff_dvd.mp hmod with ⟨w, hw⟩
    have hdiff : (m₁ : ℤ) ∣ (ν₂ : ℤ) - (ν₁ : ℤ) := by
      refine ⟨w, ?_⟩
      have ha0 : (2 * (g.a : ℤ)) ≠ 0 := by have := g.a_pos; positivity
      apply mul_left_cancel₀ ha0
      push_cast at hw; linarith
    have hlt1 : ν₁ < m₁ := (g.mem_rootSet_iff.mp hν₁).1
    have hlt2 : ν₂ < m₁ := (g.mem_rootSet_iff.mp hν₂).1
    have hmodN : ν₁ ≡ ν₂ [MOD m₁] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdiff)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmodN
    exact hmodN

/-- Single-root validity predicate whose conjunction for `(n₁, B₁)` and `(n₂, B₂)` is `pairValid`. -/
def valid1 (Q₀ : BinQuad) (s n : ℕ) (B r : ℤ) : Prop :=
  Nat.Coprime r.natAbs s ∧
  Nat.Coprime (2 * Q₀.a * r + (Q₀.b - B) * (s : ℤ)).natAbs n ∧
  Nat.Coprime (2 * Q₀.a * r + (Q₀.b + B) * (s : ℤ)).natAbs n

lemma valid1_and_iff_pairValid (Q₀ : BinQuad) (s n₁ n₂ : ℕ) (B₁ B₂ r : ℤ) :
    (valid1 Q₀ s n₁ B₁ r ∧ valid1 Q₀ s n₂ B₂ r) ↔ pairValid Q₀ s n₁ n₂ B₁ B₂ r := by
  unfold valid1 pairValid; tauto

/-- Exact equivalence `valid1 Q₀ s n B_n r ↔ Nat.Coprime m n` on any form representation
`Q₀.eval r s = g.a * m` with `Nat.Coprime r.natAbs s` and `n ∣ B_n^2 - Q₀.disc`. -/
lemma valid1_iff_coprime (g : QuadPoly) {Q₀ : BinQuad} (hQ₀_disc : Q₀.disc = g.disc)
    {m n s : ℕ} {B r : ℤ} (hcop_rs : Nat.Coprime r.natAbs s)
    (hev : Q₀.eval r (s : ℤ) = ((g.a * m : ℕ) : ℤ))
    (hcop_n2a : Nat.Coprime n (2 * Q₀.a.natAbs)) (hcop_nga : Nat.Coprime n g.a)
    (hB_dvd : (n : ℤ) ∣ B ^ 2 - g.disc) :
    valid1 Q₀ s n B r ↔ Nat.Coprime m n := by
  have hmod : 4 * Q₀.a * ((g.a * m : ℕ) : ℤ) ≡
      (2 * Q₀.a * r + (Q₀.b - B) * (s : ℤ)) * (2 * Q₀.a * r + (Q₀.b + B) * (s : ℤ)) [ZMOD (n : ℤ)] := by
    have hid : 4 * Q₀.a * Q₀.eval r (s : ℤ) = (2 * Q₀.a * r + Q₀.b * (s : ℤ)) ^ 2 - Q₀.disc * (s : ℤ) ^ 2 := by
      unfold BinQuad.eval BinQuad.disc; ring
    rw [← hev, hid, hQ₀_disc]
    rcases hB_dvd with ⟨w, hw⟩
    refine Int.modEq_iff_dvd.mpr ⟨-w * (s : ℤ) ^ 2, ?_⟩
    linear_combination -(s : ℤ) ^ 2 * hw
  have hgcd := nat_gcd_eq_of_modEq hmod
  have hcop_iff_prod :
      Nat.Coprime (4 * Q₀.a * ((g.a * m : ℕ) : ℤ)).natAbs n ↔
      Nat.Coprime ((2 * Q₀.a * r + (Q₀.b - B) * (s : ℤ)) * (2 * Q₀.a * r + (Q₀.b + B) * (s : ℤ))).natAbs n := by
    simp only [Nat.coprime_iff_gcd_eq_one, hgcd]
  have hcop_4a : Nat.Coprime (4 * Q₀.a * (g.a : ℤ)).natAbs n := by
    have h2 : Nat.Coprime 2 n := (Nat.coprime_mul_iff_right.mp hcop_n2a).1.symm
    have ha : Nat.Coprime Q₀.a.natAbs n := (Nat.coprime_mul_iff_right.mp hcop_n2a).2.symm
    have h4 : Nat.Coprime 4 n := by rw [show (4 : ℕ) = 2 * 2 by norm_num]; exact h2.mul_left h2
    have habs : (4 * Q₀.a * (g.a : ℤ)).natAbs = 4 * Q₀.a.natAbs * g.a := by
      rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    rw [habs]; exact (h4.mul_left ha).mul_left hcop_nga.symm
  have hL : Nat.Coprime (4 * Q₀.a * ((g.a * m : ℕ) : ℤ)).natAbs n ↔ Nat.Coprime m n := by
    have hrew : 4 * Q₀.a * ((g.a * m : ℕ) : ℤ) = (4 * Q₀.a * (g.a : ℤ)) * (m : ℤ) := by push_cast; ring
    rw [hrew, Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_left]
    exact ⟨fun h => h.2, fun h => ⟨hcop_4a, h⟩⟩
  have hR : Nat.Coprime ((2 * Q₀.a * r + (Q₀.b - B) * (s : ℤ)) * (2 * Q₀.a * r + (Q₀.b + B) * (s : ℤ))).natAbs n ↔
      (Nat.Coprime (2 * Q₀.a * r + (Q₀.b - B) * (s : ℤ)).natAbs n ∧
       Nat.Coprime (2 * Q₀.a * r + (Q₀.b + B) * (s : ℤ)).natAbs n) := by
    rw [Int.natAbs_mul, Nat.coprime_mul_iff_left]
  unfold valid1
  constructor
  · intro h; exact hL.mp (hcop_iff_prod.mpr (hR.mpr ⟨h.2.1, h.2.2⟩))
  · intro h; have hp := hR.mp (hcop_iff_prod.mp (hL.mpr h)); exact ⟨hcop_rs, hp.1, hp.2⟩

set_option maxHeartbeats 800000 in
/-- Core Cauchy–Schwarz + Kloosterman dispersion step on a single large dyadic block:
reduces the truncated Fourier sum to an explicit quadruple sum over
`(Q₀, s, n₁, n₂, h₁, h₂, ν₁, ν₂)` bounded by `pair_incomplete_weighted_sum_bound_ne_zero`. -/
lemma dyadic_large_block_cs_bound (g : QuadPoly) (hb : Even g.b)
    {C_Q : ℝ} (hCQ1 : 1 ≤ C_Q)
    {K L X M₀ M_hi N₀ N_hi H₀ : ℕ}
    (hX_pos : 1 ≤ X) (hKL : 2 * K * L ≤ X)
    (hM₀ : 1 ≤ M₀) (hMhi : M_hi < 2 * M₀) (hN₀ : 1 ≤ N₀) (hNhi : N_hi < 2 * N₀)
    (hH₀ : 1 ≤ H₀)
    (hM₀_disc : |g.disc| < (M₀ : ℤ))
    (α β : ℕ → ℝ) (hα : ∀ m, |α m| ≤ 1) (hβ : ∀ n, |β n| ≤ 1)
    (hβ_sf : ∀ n, β n ≠ 0 → Squarefree n ∧ Nat.Coprime n g.badMod)
    (hβ_n2a : ∀ n, β n ≠ 0 → ∀ Q₀ ∈ BinQuad.reducedForms g.disc, Nat.Coprime n (2 * Q₀.a.natAbs))
    (Q_of : ℕ → ℕ → BinQuad) (M_of : ℕ → ℕ → SL2Z)
    (hparam : ∀ m ∈ Finset.Icc M₀ M_hi, ∀ ν_m ∈ g.rootSet m,
      Q_of m ν_m ∈ BinQuad.reducedForms g.disc ∧
      0 < (M_of m ν_m).s ∧
      (Q_of m ν_m).eval (M_of m ν_m).r (M_of m ν_m).s = ((g.a * m : ℕ) : ℤ) ∧
      ((Q_of m ν_m).act (M_of m ν_m)).a = ((g.a * m : ℕ) : ℤ) ∧
      ((Q_of m ν_m).act (M_of m ν_m)).b = (2 * (g.a : ℤ) * (ν_m : ℤ) + g.b) % (2 * ((g.a * m : ℕ) : ℤ)) ∧
      |((M_of m ν_m).r : ℝ)| ≤ C_Q * Real.sqrt ((2 * g.a : ℕ) * (M₀ : ℝ)) ∧
      |((M_of m ν_m).s : ℝ)| ≤ C_Q * Real.sqrt ((2 * g.a : ℕ) * (M₀ : ℝ)))
    (hinj : ∀ m₁ ∈ Finset.Icc M₀ M_hi, ∀ ν₁ ∈ g.rootSet m₁,
      ∀ m₂ ∈ Finset.Icc M₀ M_hi, ∀ ν₂ ∈ g.rootSet m₂,
      Q_of m₁ ν₁ = Q_of m₂ ν₂ → (M_of m₁ ν₁).r = (M_of m₂ ν₂).r →
      (M_of m₁ ν₁).s = (M_of m₂ ν₂).s → m₁ = m₂ ∧ ν₁ = ν₂) :
    let I_H : Finset ℤ := Finset.Icc (1 : ℤ) (H₀ : ℤ) ∪ Finset.Icc (-(H₀ : ℤ)) (-1 : ℤ)
    let R_max : ℕ := ⌊C_Q * Real.sqrt (((2 * g.a : ℕ) : ℝ) * (M₀ : ℝ))⌋₊
    let M_supp : Finset ℕ := (Finset.Icc M₀ M_hi).filter (fun m => α m ≠ 0)
    let N_supp : Finset ℕ := (Finset.Icc N₀ N_hi).filter (fun n => β n ≠ 0)
    let M_loZ : ℤ := ((g.a * M₀ : ℕ) : ℤ) - 1
    let M_hiZ : ℤ := ((g.a * M_hi : ℕ) : ℤ)
    let CQ_tv : ℝ := 4 * (2 * (|g.disc| : ℝ) + (g.b.natAbs : ℝ) + 1) * C_Q * Real.sqrt ((2 * g.a : ℕ) : ℝ)
    let V_pair : ℝ := 1 + 2 * ((2 * R_max : ℕ) : ℝ) * (4 * CQ_tv ^ 2 / Real.sqrt (M₀ : ℝ)) *
      (1 + 2 * Real.pi * (((H₀ : ℝ) / (N₀ : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ) + 1)))
    ‖∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then
          ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
            ∑ h ∈ I_H,
              boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))
        else 0‖ ^ 2 ≤
      (((X : ℝ) / (M₀ : ℝ)) ^ 2) *
      (∑ m ∈ M_supp, ((g.rho m : ℝ))) *
      (∑ Q₀ ∈ BinQuad.reducedForms g.disc, ∑ s ∈ Finset.Icc 1 R_max,
        ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp,
          ((g.rho n₁ : ℝ) * (g.rho n₂ : ℝ)) / ((n₁ : ℝ) * (n₂ : ℝ)) *
          ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H,
            2 * V_pair * (
              (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
                ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
                Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs (coprimePart s (n₁ * n₂)) : ℝ) +
              ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
                (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
                (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) *
                Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ)))) := by
  intro I_H R_max M_supp N_supp M_loZ M_hiZ CQ_tv V_pair
  have hX_R : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
  have hM₀_R : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hN₀_R : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  let Z' : BinQuad → ℕ → ℤ → ℂ := fun Q₀ s r =>
    ∑ n ∈ N_supp, ((β n : ℂ) / (n : ℂ)) *
      ∑ h ∈ I_H, ∑ ν_n ∈ g.rootSet n,
        if valid1 Q₀ s n (g.rootLift n ν_n) r then
          archWeight g Q₀ K L X M₀ s n h r * arithPhase Q₀ s n (g.rootLift n ν_n) r h
        else 0
  let Ω_M : Finset (Σ m : ℕ, ℕ) := M_supp.sigma (fun m => g.rootSet m)
  -- Step 1: Rewrite the bilinear Fourier sum as (X / M₀) * ∑_{u ∈ Ω_M} α(u.1) * Z'(Q_u, s_u, r_u)
  have hrew_sum :
      (∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then
          ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
            ∑ h ∈ I_H,
              boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))
        else 0) =
      ((X : ℂ) / (M₀ : ℂ)) * ∑ u ∈ Ω_M,
        (α u.1 : ℂ) * Z' (Q_of u.1 u.2) (M_of u.1 u.2).s.natAbs (M_of u.1 u.2).r := by
    have hM_filt : (∑ m ∈ Finset.Icc M₀ M_hi, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then
          ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
            ∑ h ∈ I_H,
              boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))
        else 0) =
      ∑ m ∈ M_supp, ∑ n ∈ Finset.Icc N₀ N_hi,
        if Nat.Coprime m n then
          ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
            ∑ h ∈ I_H,
              boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))
        else 0 := by
      dsimp only [M_supp]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hα0 : α m = 0 <;> simp [hα0]
    rw [hM_filt, Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m hm_s => ?_
    have hm : m ∈ Finset.Icc M₀ M_hi := (Finset.mem_filter.mp hm_s).1
    have hm_pos : 1 ≤ m := by rw [Finset.mem_Icc] at hm; omega
    have hLHS_filter :
        (∑ n ∈ Finset.Icc N₀ N_hi,
          if Nat.Coprime m n then
            ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
              ∑ h ∈ I_H,
                boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                  ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))
          else 0) =
        ∑ n ∈ N_supp,
          if Nat.Coprime m n then
            ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
              ∑ h ∈ I_H,
                boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                  ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))
          else 0 := by
      dsimp only [N_supp]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hβ0 : β n = 0 <;> simp [hβ0]
    rw [hLHS_filter]
    have hterm_m : ∀ n ∈ N_supp,
        (if Nat.Coprime m n then
          ((α m * β n : ℝ) : ℂ) * (1 / ((m * n : ℕ) : ℂ)) *
            ∑ h ∈ I_H,
              boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))
        else 0) =
        ∑ ν_m ∈ g.rootSet m, ((X : ℂ) / (M₀ : ℂ)) * (α m : ℂ) * (((β n : ℂ) / (n : ℂ)) *
          ∑ h ∈ I_H, ∑ ν_n ∈ g.rootSet n,
            if valid1 (Q_of m ν_m) (M_of m ν_m).s.natAbs n (g.rootLift n ν_n) (M_of m ν_m).r then
              archWeight g (Q_of m ν_m) K L X M₀ (M_of m ν_m).s.natAbs n h (M_of m ν_m).r *
                arithPhase (Q_of m ν_m) (M_of m ν_m).s.natAbs n (g.rootLift n ν_n) (M_of m ν_m).r h
            else 0) := by
      intro n hn
      have hn_mem : n ∈ Finset.Icc N₀ N_hi := (Finset.mem_filter.mp hn).1
      have hn_ne : β n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hn_pos : 1 ≤ n := by rw [Finset.mem_Icc] at hn_mem; omega
      have hcop_nga : Nat.Coprime n g.a := by
        have hbad := (hβ_sf n hn_ne).2
        unfold QuadPoly.badMod at hbad
        exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hbad).1).2
      have hvalid_eq : ∀ ν_m ∈ g.rootSet m, ∀ ν_n ∈ g.rootSet n,
          valid1 (Q_of m ν_m) (M_of m ν_m).s.natAbs n (g.rootLift n ν_n) (M_of m ν_m).r ↔ Nat.Coprime m n := by
        intro ν_m hν_m ν_n hν_n
        have hp := hparam m hm ν_m hν_m
        have hQ_disc : (Q_of m ν_m).disc = g.disc := (BinQuad.mem_reducedForms_iff.mp hp.1).1
        have hs_eq : ((M_of m ν_m).s.natAbs : ℤ) = (M_of m ν_m).s := Int.natAbs_of_nonneg hp.2.1.le
        have hcop_rs : Nat.Coprime (M_of m ν_m).r.natAbs (M_of m ν_m).s.natAbs := by
          have h1 : IsCoprime (M_of m ν_m).r (M_of m ν_m).s :=
            ⟨(M_of m ν_m).δ, -(M_of m ν_m).β, by linear_combination (M_of m ν_m).det_one⟩
          simpa using Int.isCoprime_iff_nat_coprime.mp h1
        have hev : (Q_of m ν_m).eval (M_of m ν_m).r ((M_of m ν_m).s.natAbs : ℤ) = ((g.a * m : ℕ) : ℤ) := by
          rw [hs_eq]; exact hp.2.2.1
        have hB_dvd : (n : ℤ) ∣ (g.rootLift n ν_n) ^ 2 - g.disc :=
          dvd_trans (dvd_mul_left (n : ℤ) 4) (g.rootLift_sq_sub_disc_dvd hb hν_n)
        exact valid1_iff_coprime g hQ_disc hcop_rs hev (hβ_n2a n hn_ne _ hp.1) hcop_nga hB_dvd
      by_cases hcop : Nat.Coprime m n
      · rw [if_pos hcop]
        have hsum_h :
            ∑ h ∈ I_H, boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ)) =
            ∑ ν_m ∈ g.rootSet m, ∑ h ∈ I_H, ∑ ν_n ∈ g.rootSet n,
              boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                e (((h : ℝ) * (((Nat.chineseRemainder hcop ν_m ν_n).val % (m * n) : ℕ) : ℝ)) / ((m * n : ℕ) : ℝ)) := by
          calc ∑ h ∈ I_H, boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                  ∑ ν ∈ g.rootSet (m * n), e (((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ))
              = ∑ h ∈ I_H, ∑ ν_m ∈ g.rootSet m, ∑ ν_n ∈ g.rootSet n,
                  boxWeightHat K L X ((h : ℝ) / ((m * n : ℕ) : ℝ)) *
                    e (((h : ℝ) * (((Nat.chineseRemainder hcop ν_m ν_n).val % (m * n) : ℕ) : ℝ)) / ((m * n : ℕ) : ℝ)) := by
                refine Finset.sum_congr rfl fun h _ => ?_
                rw [rootSet_mul_sum g hm_pos hn_pos hcop, Finset.mul_sum]
                refine Finset.sum_congr rfl fun ν_m _ => by rw [Finset.mul_sum]
            _ = _ := Finset.sum_comm
        rw [hsum_h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν_m hν_m => ?_
        have hp := hparam m hm ν_m hν_m
        have hQ_disc : (Q_of m ν_m).disc = g.disc := (BinQuad.mem_reducedForms_iff.mp hp.1).1
        have hs_eq : ((M_of m ν_m).s.natAbs : ℤ) = (M_of m ν_m).s := Int.natAbs_of_nonneg hp.2.1.le
        have hcop_gam : Nat.Coprime (g.a * m) n := (hcop_nga.symm).mul_left hcop
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        refine Finset.sum_congr rfl fun ν_n hν_n => ?_
        rw [if_pos ((hvalid_eq ν_m hν_m ν_n hν_n).mpr hcop)]
        let ν := (Nat.chineseRemainder hcop ν_m ν_n).val % (m * n)
        have hcrt := (Nat.chineseRemainder hcop ν_m ν_n).property
        have hν_m_eq : ν % m = ν_m := by
          have h1 := ((Nat.mod_modEq _ (m * n)).of_dvd (dvd_mul_right m n)).trans hcrt.1
          rw [Nat.ModEq, Nat.mod_eq_of_lt (g.mem_rootSet_iff.mp hν_m).1] at h1; exact h1
        have hν_n_eq : ν % n = ν_n := by
          have h1 := ((Nat.mod_modEq _ (m * n)).of_dvd (dvd_mul_left n m)).trans hcrt.2
          rw [Nat.ModEq, Nat.mod_eq_of_lt (g.mem_rootSet_iff.mp hν_n).1] at h1; exact h1
        have hν_mem : ν ∈ g.rootSet (m * n) := by
          refine g.mem_rootSet_iff.mpr ⟨Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)), ?_⟩
          have hdiv_m : (m : ℤ) ∣ g.eval (ν : ℤ) := by
            have hc : (ν : ℤ) ≡ (ν_m : ℤ) [ZMOD (m : ℤ)] := Int.natCast_modEq_iff.mpr (by
              rw [Nat.ModEq, hν_m_eq, Nat.mod_eq_of_lt (g.mem_rootSet_iff.mp hν_m).1])
            have hev : g.eval (ν : ℤ) ≡ g.eval (ν_m : ℤ) [ZMOD (m : ℤ)] := by
              unfold QuadPoly.eval; exact (((hc.pow 2).mul_left _).add (hc.mul_left _)).add_right _
            exact Int.modEq_zero_iff_dvd.mp (hev.trans (Int.modEq_zero_iff_dvd.mpr (g.mem_rootSet_iff.mp hν_m).2))
          have hdiv_n : (n : ℤ) ∣ g.eval (ν : ℤ) := by
            have hc : (ν : ℤ) ≡ (ν_n : ℤ) [ZMOD (n : ℤ)] := Int.natCast_modEq_iff.mpr (by
              rw [Nat.ModEq, hν_n_eq, Nat.mod_eq_of_lt (g.mem_rootSet_iff.mp hν_n).1])
            have hev : g.eval (ν : ℤ) ≡ g.eval (ν_n : ℤ) [ZMOD (n : ℤ)] := by
              unfold QuadPoly.eval; exact (((hc.pow 2).mul_left _).add (hc.mul_left _)).add_right _
            exact Int.modEq_zero_iff_dvd.mp (hev.trans (Int.modEq_zero_iff_dvd.mpr (g.mem_rootSet_iff.mp hν_n).2))
          push_cast; exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)).mul_dvd hdiv_m hdiv_n
        have hact_b : ((Q_of m ν_m).act (M_of m ν_m)).b =
            (2 * (g.a : ℤ) * (ν : ℤ) + g.b) % (2 * ((g.a * m : ℕ) : ℤ)) := by
          rw [hp.2.2.2.2.1]
          have hmod_m : (ν_m : ℤ) ≡ (ν : ℤ) [ZMOD (m : ℤ)] := Int.natCast_modEq_iff.mpr (by
            rw [Nat.ModEq, hν_m_eq, Nat.mod_eq_of_lt (g.mem_rootSet_iff.mp hν_m).1])
          rcases Int.modEq_iff_dvd.mp hmod_m with ⟨w, hw⟩
          have hmod_2am : 2 * (g.a : ℤ) * (ν_m : ℤ) + g.b ≡ 2 * (g.a : ℤ) * (ν : ℤ) + g.b
              [ZMOD (2 * ((g.a * m : ℕ) : ℤ))] :=
            Int.modEq_iff_dvd.mpr ⟨w, by push_cast; linear_combination 2 * (g.a : ℤ) * hw⟩
          exact hmod_2am
        have hph := quad_root_phase_decomp_strong g hb hQ_disc hm_pos hn_pos hcop_gam
          (hβ_n2a n hn_ne _ hp.1) hν_mem hp.2.1 hp.2.2.2.1 hact_b h
        dsimp only at hph
        rw [hν_n_eq] at hph
        have he_arg : ((h : ℝ) * (ν : ℝ)) / ((m * n : ℕ) : ℝ) = (h : ℝ) * ((ν : ℝ) / ((m * n : ℕ) : ℝ)) := by ring
        rw [he_arg, hph]
        unfold archWeight; dsimp only
        have hevR : ((Q_of m ν_m).eval (M_of m ν_m).r ((M_of m ν_m).s.natAbs : ℤ) : ℝ) =
            ((g.a * m : ℕ) : ℝ) := by rw [hs_eq, hp.2.2.1]; push_cast; rfl
        have hmr_eq : ((Q_of m ν_m).eval (M_of m ν_m).r ((M_of m ν_m).s.natAbs : ℤ) : ℝ) / (g.a : ℝ) = (m : ℝ) := by
          rw [hevR, Nat.cast_mul]; have ha0 : (g.a : ℝ) ≠ 0 := by have := g.a_pos; positivity
          field_simp [ha0]
        have hmn_eq : ((Q_of m ν_m).eval (M_of m ν_m).r ((M_of m ν_m).s.natAbs : ℤ) : ℝ) / (g.a : ℝ) * (n : ℝ) =
            ((m * n : ℕ) : ℝ) := by rw [hmr_eq, Nat.cast_mul]
        rw [hmn_eq, hmr_eq, hevR, hs_eq]
        have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
        have hM₀0 : (M₀ : ℂ) ≠ 0 := by exact_mod_cast (by omega : M₀ ≠ 0)
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        push_cast; field_simp [hX0, hM₀0, hm0, hn0]
      · rw [if_neg hcop]
        symm
        refine Finset.sum_eq_zero fun ν_m hν_m => ?_
        have hzero : ∀ h ∈ I_H, ∑ ν_n ∈ g.rootSet n,
            (if valid1 (Q_of m ν_m) (M_of m ν_m).s.natAbs n (g.rootLift n ν_n) (M_of m ν_m).r then
              archWeight g (Q_of m ν_m) K L X M₀ (M_of m ν_m).s.natAbs n h (M_of m ν_m).r *
                arithPhase (Q_of m ν_m) (M_of m ν_m).s.natAbs n (g.rootLift n ν_n) (M_of m ν_m).r h
            else 0) = 0 := fun h _ =>
          Finset.sum_eq_zero fun ν_n hν_n => if_neg (mt (hvalid_eq ν_m hν_m ν_n hν_n).mp hcop)
        simp [Finset.sum_eq_zero hzero]
    rw [Finset.sum_congr rfl hterm_m, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν_m _ => ?_
    dsimp only [Z']
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  -- Step 2: Cauchy–Schwarz over u ∈ Ω_M and injective embedding into (Q₀, s, r)
  have hCS :
      ‖((X : ℂ) / (M₀ : ℂ)) * ∑ u ∈ Ω_M,
          (α u.1 : ℂ) * Z' (Q_of u.1 u.2) (M_of u.1 u.2).s.natAbs (M_of u.1 u.2).r‖ ^ 2 ≤
      (((X : ℝ) / (M₀ : ℝ)) ^ 2) * (∑ m ∈ M_supp, (g.rho m : ℝ)) *
        ∑ u ∈ Ω_M, ‖Z' (Q_of u.1 u.2) (M_of u.1 u.2).s.natAbs (M_of u.1 u.2).r‖ ^ 2 := by
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, mul_pow]
    have hsum_le : ‖∑ u ∈ Ω_M, (α u.1 : ℂ) * Z' (Q_of u.1 u.2) (M_of u.1 u.2).s.natAbs (M_of u.1 u.2).r‖ ≤
        ∑ u ∈ Ω_M, ‖Z' (Q_of u.1 u.2) (M_of u.1 u.2).s.natAbs (M_of u.1 u.2).r‖ := by
      calc ‖∑ u ∈ Ω_M, _‖ ≤ ∑ u ∈ Ω_M, ‖(α u.1 : ℂ) * Z' (Q_of u.1 u.2) (M_of u.1 u.2).s.natAbs (M_of u.1 u.2).r‖ :=
            norm_sum_le _ _
        _ ≤ ∑ u ∈ Ω_M, ‖Z' (Q_of u.1 u.2) (M_of u.1 u.2).s.natAbs (M_of u.1 u.2).r‖ := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_right (hα u.1) (norm_nonneg _)).trans (by rw [one_mul])
    have hsq := sq_sum_le_card_mul_sum_sq (s := Ω_M)
      (f := fun u => ‖Z' (Q_of u.1 u.2) (M_of u.1 u.2).s.natAbs (M_of u.1 u.2).r‖)
    have hcard_Ω : (Ω_M.card : ℝ) = ∑ m ∈ M_supp, (g.rho m : ℝ) := by
      dsimp only [Ω_M]; rw [Finset.card_sigma, Nat.cast_sum]; rfl
    rw [hcard_Ω] at hsq
    have hsq2 : ‖∑ u ∈ Ω_M, (α u.1 : ℂ) * Z' (Q_of u.1 u.2) (M_of u.1 u.2).s.natAbs (M_of u.1 u.2).r‖ ^ 2 ≤
        (∑ m ∈ M_supp, (g.rho m : ℝ)) *
          ∑ u ∈ Ω_M, ‖Z' (Q_of u.1 u.2) (M_of u.1 u.2).s.natAbs (M_of u.1 u.2).r‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hsum_le 2).trans hsq
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsq2 (by positivity)
  rw [hrew_sum]
  refine hCS.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- Step 3: Injectivity into (Q₀, s, r) box and expansion of ∑_r ‖Z'(Q₀, s, r)‖² via pair_incomplete_weighted_sum_bound_ne_zero
  let S_box : BinQuad → ℕ → Finset ℤ := fun Q₀ s =>
    (Finset.Icc (-(R_max : ℤ)) (R_max : ℤ)).filter (fun r => M_loZ < Q₀.eval r (s : ℤ) ∧ Q₀.eval r (s : ℤ) ≤ M_hiZ)
  let T_all : Finset (BinQuad × ℕ × ℤ) :=
    (BinQuad.reducedForms g.disc).biUnion fun Q₀ =>
      (Finset.Icc 1 R_max).biUnion fun s =>
        (S_box Q₀ s).image fun r => (Q₀, s, r)
  have hsum_inj :
      ∑ u ∈ Ω_M, ‖Z' (Q_of u.1 u.2) (M_of u.1 u.2).s.natAbs (M_of u.1 u.2).r‖ ^ 2 ≤
      ∑ Q₀ ∈ BinQuad.reducedForms g.disc, ∑ s ∈ Finset.Icc 1 R_max, ∑ r ∈ S_box Q₀ s, ‖Z' Q₀ s r‖ ^ 2 := by
    let emb : (Σ m : ℕ, ℕ) → BinQuad × ℕ × ℤ := fun u => (Q_of u.1 u.2, (M_of u.1 u.2).s.natAbs, (M_of u.1 u.2).r)
    have hmaps : ∀ u ∈ Ω_M, emb u ∈ T_all := by
      intro u hu
      have hm : u.1 ∈ Finset.Icc M₀ M_hi := (Finset.mem_filter.mp (Finset.mem_sigma.mp hu).1).1
      have hν : u.2 ∈ g.rootSet u.1 := (Finset.mem_sigma.mp hu).2
      have hp := hparam u.1 hm u.2 hν
      have hs_eq : ((M_of u.1 u.2).s.natAbs : ℤ) = (M_of u.1 u.2).s := Int.natAbs_of_nonneg hp.2.1.le
      have hs_leR : (M_of u.1 u.2).s.natAbs ≤ R_max := by
        refine Nat.le_floor ?_
        have h1 : ((M_of u.1 u.2).s.natAbs : ℝ) = |((M_of u.1 u.2).s : ℝ)| := by
          rw [← Int.cast_natCast, hs_eq, abs_of_pos (by exact_mod_cast hp.2.1)]
        rw [h1]; exact hp.2.2.2.2.2.2
      have hr_leR : (M_of u.1 u.2).r.natAbs ≤ R_max := by
        refine Nat.le_floor ?_
        have h1 : ((M_of u.1 u.2).r.natAbs : ℝ) = |((M_of u.1 u.2).r : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1]; exact hp.2.2.2.2.2.1
      have hr_Icc : (M_of u.1 u.2).r ∈ Finset.Icc (-(R_max : ℤ)) (R_max : ℤ) := by
        rw [Finset.mem_Icc]; omega
      have hev_bds : M_loZ < (Q_of u.1 u.2).eval (M_of u.1 u.2).r ((M_of u.1 u.2).s.natAbs : ℤ) ∧
          (Q_of u.1 u.2).eval (M_of u.1 u.2).r ((M_of u.1 u.2).s.natAbs : ℤ) ≤ M_hiZ := by
        rw [hs_eq, hp.2.2.1]
        have hm_b := Finset.mem_Icc.mp hm
        dsimp only [M_loZ, M_hiZ]
        have h1 : g.a * M₀ ≤ g.a * u.1 := Nat.mul_le_mul_left g.a hm_b.1
        have h2 : g.a * u.1 ≤ g.a * M_hi := Nat.mul_le_mul_left g.a hm_b.2
        omega
      simp only [T_all, emb, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨Q_of u.1 u.2, hp.1, (M_of u.1 u.2).s.natAbs,
        Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hp.2.1.ne', hs_leR⟩,
        (M_of u.1 u.2).r, Finset.mem_filter.mpr ⟨hr_Icc, hev_bds⟩, rfl⟩
    have hinj_emb : Set.InjOn emb ↑Ω_M := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 := Finset.mem_sigma.mp hu₁; have h2 := Finset.mem_sigma.mp hu₂
      have hm1 := (Finset.mem_filter.mp h1.1).1; have hm2 := (Finset.mem_filter.mp h2.1).1
      have hp1 := hparam u₁.1 hm1 u₁.2 h1.2; have hp2 := hparam u₂.1 hm2 u₂.2 h2.2
      have hQ : Q_of u₁.1 u₁.2 = Q_of u₂.1 u₂.2 := congrArg Prod.fst heq
      have hsN : (M_of u₁.1 u₁.2).s.natAbs = (M_of u₂.1 u₂.2).s.natAbs := congrArg (fun p => p.2.1) heq
      have hr : (M_of u₁.1 u₁.2).r = (M_of u₂.1 u₂.2).r := congrArg (fun p => p.2.2) heq
      have hs : (M_of u₁.1 u₁.2).s = (M_of u₂.1 u₂.2).s := by
        rw [← Int.natAbs_of_nonneg hp1.2.1.le, ← Int.natAbs_of_nonneg hp2.2.1.le, hsN]
      have hpair := hinj u₁.1 hm1 u₁.2 h1.2 u₂.1 hm2 u₂.2 h2.2 hQ hr hs
      rcases u₁ with ⟨m₁, ν₁⟩; rcases u₂ with ⟨m₂, ν₂⟩
      dsimp only at hpair; rcases hpair with ⟨rfl, rfl⟩; rfl
    have hle_T : ∑ u ∈ Ω_M, ‖Z' (Q_of u.1 u.2) (M_of u.1 u.2).s.natAbs (M_of u.1 u.2).r‖ ^ 2 ≤
        ∑ t ∈ T_all, ‖Z' t.1 t.2.1 t.2.2‖ ^ 2 := by
      have himg : ∑ u ∈ Ω_M, ‖Z' (Q_of u.1 u.2) (M_of u.1 u.2).s.natAbs (M_of u.1 u.2).r‖ ^ 2 =
          ∑ t ∈ Ω_M.image emb, ‖Z' t.1 t.2.1 t.2.2‖ ^ 2 :=
        (Finset.sum_image (f := fun t : BinQuad × ℕ × ℤ => ‖Z' t.1 t.2.1 t.2.2‖ ^ 2) hinj_emb).symm
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => sq_nonneg _)
    refine hle_T.trans_eq ?_
    dsimp only [T_all]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun Q₀ _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_image]
        intro r₁ _ r₂ _ h; exact congrArg (fun p => p.2.2) h
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t ht1 ht2
        rcases Finset.mem_image.mp ht1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp ht2 with ⟨_, _, h⟩
        exact hne (congrArg (fun p => p.2.1) h).symm
    · intro Q₁ _ Q₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t ht1 ht2
      rcases Finset.mem_biUnion.mp ht1 with ⟨_, _, h1⟩
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp ht2 with ⟨_, _, h2⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  refine hsum_inj.trans ?_
  refine Finset.sum_le_sum fun Q₀ hQ₀ => Finset.sum_le_sum fun s hs_mem => ?_
  have hs_bds : 1 ≤ s ∧ s ≤ R_max := Finset.mem_Icc.mp hs_mem
  have hQ₀_props := BinQuad.mem_reducedForms_iff.mp hQ₀
  -- Expand ∑_{r ∈ S_box Q₀ s} ‖Z' Q₀ s r‖² as complex sum and apply pair_incomplete_weighted_sum_bound_ne_zero
  have hsq_eq : ((∑ r ∈ S_box Q₀ s, ‖Z' Q₀ s r‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp, (((β n₁ * β n₂ : ℝ) : ℂ) / (((n₁ : ℂ) * (n₂ : ℂ)))) *
        ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H, ∑ ν₁ ∈ g.rootSet n₁, ∑ ν₂ ∈ g.rootSet n₂,
          ∑ r ∈ S_box Q₀ s,
            (archWeight g Q₀ K L X M₀ s n₁ h₁ r * star (archWeight g Q₀ K L X M₀ s n₂ h₂ r)) *
              pairF Q₀ s n₁ n₂ (g.rootLift n₁ ν₁) (g.rootLift n₂ ν₂) h₁ h₂ r := by
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum]
    calc ∑ r ∈ S_box Q₀ s, ((‖Z' Q₀ s r‖ ^ 2 : ℝ) : ℂ)
        = ∑ r ∈ S_box Q₀ s, Z' Q₀ s r * star (Z' Q₀ s r) := Finset.sum_congr rfl fun r _ => hnorm_sq _
      _ = ∑ r ∈ S_box Q₀ s, ∑ n₁ ∈ N_supp, ∑ n₂ ∈ N_supp,
            (((β n₁ * β n₂ : ℝ) : ℂ) / ((n₁ : ℂ) * (n₂ : ℂ))) *
            ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H, ∑ ν₁ ∈ g.rootSet n₁, ∑ ν₂ ∈ g.rootSet n₂,
              (archWeight g Q₀ K L X M₀ s n₁ h₁ r * star (archWeight g Q₀ K L X M₀ s n₂ h₂ r)) *
                pairF Q₀ s n₁ n₂ (g.rootLift n₁ ν₁) (g.rootLift n₂ ν₂) h₁ h₂ r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [Z']
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₂ _ => ?_
          have hst_div : star ((β n₂ : ℂ) / (n₂ : ℂ)) = (β n₂ : ℂ) / (n₂ : ℂ) := by
            rw [star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_natCast]
          rw [star_mul, hst_div, star_sum, mul_comm (∑ x ∈ I_H, _)]
          have hcoef : ((β n₁ : ℂ) / (n₁ : ℂ)) * (∑ h₁ ∈ I_H, ∑ ν₁ ∈ g.rootSet n₁,
                if valid1 Q₀ s n₁ (g.rootLift n₁ ν₁) r then
                  archWeight g Q₀ K L X M₀ s n₁ h₁ r * arithPhase Q₀ s n₁ (g.rootLift n₁ ν₁) r h₁ else 0) *
              (((β n₂ : ℂ) / (n₂ : ℂ)) * ∑ h₂ ∈ I_H, star (∑ ν₂ ∈ g.rootSet n₂,
                if valid1 Q₀ s n₂ (g.rootLift n₂ ν₂) r then
                  archWeight g Q₀ K L X M₀ s n₂ h₂ r * arithPhase Q₀ s n₂ (g.rootLift n₂ ν₂) r h₂ else 0)) =
              (((β n₁ * β n₂ : ℝ) : ℂ) / ((n₁ : ℂ) * (n₂ : ℂ))) *
              ((∑ h₁ ∈ I_H, ∑ ν₁ ∈ g.rootSet n₁,
                if valid1 Q₀ s n₁ (g.rootLift n₁ ν₁) r then
                  archWeight g Q₀ K L X M₀ s n₁ h₁ r * arithPhase Q₀ s n₁ (g.rootLift n₁ ν₁) r h₁ else 0) *
               (∑ h₂ ∈ I_H, ∑ ν₂ ∈ g.rootSet n₂,
                if valid1 Q₀ s n₂ (g.rootLift n₂ ν₂) r then
                  star (archWeight g Q₀ K L X M₀ s n₂ h₂ r) * star (arithPhase Q₀ s n₂ (g.rootLift n₂ ν₂) r h₂) else 0)) := by
            have hst : ∀ h₂ ∈ I_H, star (∑ ν₂ ∈ g.rootSet n₂,
                if valid1 Q₀ s n₂ (g.rootLift n₂ ν₂) r then
                  archWeight g Q₀ K L X M₀ s n₂ h₂ r * arithPhase Q₀ s n₂ (g.rootLift n₂ ν₂) r h₂ else 0) =
                ∑ ν₂ ∈ g.rootSet n₂,
                  if valid1 Q₀ s n₂ (g.rootLift n₂ ν₂) r then
                    star (archWeight g Q₀ K L X M₀ s n₂ h₂ r) * star (arithPhase Q₀ s n₂ (g.rootLift n₂ ν₂) r h₂) else 0 := by
              intro h₂ _; rw [star_sum]; refine Finset.sum_congr rfl fun ν₂ _ => ?_
              split_ifs <;> simp [mul_comm]
            rw [Finset.sum_congr rfl hst, Complex.ofReal_mul]; ring
          rw [hcoef]; congr 1
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ν₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν₂ _ => ?_
          unfold pairF
          have hiff := valid1_and_iff_pairValid Q₀ s n₁ n₂ (g.rootLift n₁ ν₁) (g.rootLift n₂ ν₂) r
          by_cases hv1 : valid1 Q₀ s n₁ (g.rootLift n₁ ν₁) r <;>
          by_cases hv2 : valid1 Q₀ s n₂ (g.rootLift n₂ ν₂) r
          · rw [if_pos hv1, if_pos hv2, if_pos (hiff.mp ⟨hv1, hv2⟩)]; ring
          · rw [if_pos hv1, if_neg hv2, if_neg (fun h => hv2 (hiff.mpr h).2)]; ring
          · rw [if_neg hv1, if_pos hv2, if_neg (fun h => hv1 (hiff.mpr h).1)]; ring
          · rw [if_neg hv1, if_neg hv2, if_neg (fun h => hv1 (hiff.mpr h).1)]; ring
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n₂ _ => ?_
          rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν₁ _ => ?_
          rw [Finset.sum_comm]
  have hnn_sum : 0 ≤ ∑ r ∈ S_box Q₀ s, ‖Z' Q₀ s r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm_eq : ∑ r ∈ S_box Q₀ s, ‖Z' Q₀ s r‖ ^ 2 = ‖((∑ r ∈ S_box Q₀ s, ‖Z' Q₀ s r‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn_sum]
  rw [hnorm_eq, hsq_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ hn₂ => ?_))
  have hn₁_mem := (Finset.mem_filter.mp hn₁).1
  have hn₁_ne := (Finset.mem_filter.mp hn₁).2
  have hn₂_mem := (Finset.mem_filter.mp hn₂).1
  have hn₂_ne := (Finset.mem_filter.mp hn₂).2
  have hn₁_pos : 1 ≤ n₁ := by rw [Finset.mem_Icc] at hn₁_mem; omega
  have hn₂_pos : 1 ≤ n₂ := by rw [Finset.mem_Icc] at hn₂_mem; omega
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hβ12 : |β n₁ * β n₂| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (hβ n₁) (abs_nonneg _) (hβ n₂)
  have hdiv_le : |β n₁ * β n₂| / ((n₁ : ℝ) * (n₂ : ℝ)) ≤ 1 / ((n₁ : ℝ) * (n₂ : ℝ)) :=
    div_le_div_of_nonneg_right hβ12 (by positivity)
  have hinner_le :
      ‖∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H, ∑ ν₁ ∈ g.rootSet n₁, ∑ ν₂ ∈ g.rootSet n₂,
        ∑ r ∈ S_box Q₀ s, (archWeight g Q₀ K L X M₀ s n₁ h₁ r * star (archWeight g Q₀ K L X M₀ s n₂ h₂ r)) *
          pairF Q₀ s n₁ n₂ (g.rootLift n₁ ν₁) (g.rootLift n₂ ν₂) h₁ h₂ r‖ ≤
      ((g.rho n₁ : ℝ) * (g.rho n₂ : ℝ)) *
      ∑ h₁ ∈ I_H, ∑ h₂ ∈ I_H,
        2 * V_pair * (
          (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
            ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
            Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs (coprimePart s (n₁ * n₂)) : ℝ) +
          ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
            (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
            (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) *
            Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ))) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ hh₁ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ hh₂ => ?_)
    have hh1_bd : |(h₁ : ℝ)| ≤ (H₀ : ℝ) := by
      dsimp only [I_H] at hh₁; rcases Finset.mem_union.mp hh₁ with h | h <;> rw [Finset.mem_Icc] at h <;>
        [rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ h₁))];
         rw [abs_of_neg (by exact_mod_cast (by omega : h₁ < 0))]] <;> exact_mod_cast (by omega)
    have hh2_bd : |(h₂ : ℝ)| ≤ (H₀ : ℝ) := by
      dsimp only [I_H] at hh₂; rcases Finset.mem_union.mp hh₂ with h | h <;> rw [Finset.mem_Icc] at h <;>
        [rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ h₂))];
         rw [abs_of_neg (by exact_mod_cast (by omega : h₂ < 0))]] <;> exact_mod_cast (by omega)
    have hV_nn : 0 ≤ V_pair := by dsimp only [V_pair, CQ_tv]; positivity
    have hTV_pair : ∀ a b : ℤ, Finset.Icc a b ⊆ S_box Q₀ s → a ≤ b →
        ‖archWeight g Q₀ K L X M₀ s n₁ h₁ b * star (archWeight g Q₀ K L X M₀ s n₂ h₂ b)‖ +
        ∑ r ∈ Finset.Ico a b,
          ‖archWeight g Q₀ K L X M₀ s n₁ h₁ (r + 1) * star (archWeight g Q₀ K L X M₀ s n₂ h₂ (r + 1)) -
           archWeight g Q₀ K L X M₀ s n₁ h₁ r * star (archWeight g Q₀ K L X M₀ s n₂ h₂ r)‖ ≤ V_pair := by
      intro a b hsub hab
      have hb_mem := hsub (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
      have hbm : ((g.a * M₀ : ℕ) : ℤ) ≤ Q₀.eval b (s : ℤ) := by
        have := (Finset.mem_filter.mp hb_mem).2.1; dsimp only [M_loZ] at this; omega
      have hb1 : ‖archWeight g Q₀ K L X M₀ s n₁ h₁ b * star (archWeight g Q₀ K L X M₀ s n₂ h₂ b)‖ ≤ 1 := by
        rw [norm_mul, norm_star]
        exact mul_le_one₀ (norm_archWeight_le_one g Q₀ K L X M₀ s n₁ h₁ b hX_pos hbm hM₀) (norm_nonneg _)
          (norm_archWeight_le_one g Q₀ K L X M₀ s n₂ h₂ b hX_pos hbm hM₀)
      have hCQ_le : (3 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) + (g.b.natAbs : ℝ) + 1) * C_Q *
          Real.sqrt ((2 * g.a : ℕ) : ℝ) ≤ CQ_tv := by
        have ha_le : (Q₀.a.natAbs : ℝ) ≤ (|g.disc| : ℝ) := by
          have h1 : (Q₀.a.natAbs : ℤ) ≤ |g.disc| := by rw [← Int.abs_eq_natAbs]; exact hQ₀_props.2.2.1
          have h2 : ((Q₀.a.natAbs : ℤ) : ℝ) ≤ ((|g.disc| : ℤ) : ℝ) := by exact_mod_cast h1
          simpa using h2
        have hb_le : (Q₀.b.natAbs : ℝ) ≤ (|g.disc| : ℝ) := by
          have h1 : (Q₀.b.natAbs : ℤ) ≤ |g.disc| := by rw [← Int.abs_eq_natAbs]; exact hQ₀_props.2.2.2.1
          have h2 : ((Q₀.b.natAbs : ℤ) : ℝ) ≤ ((|g.disc| : ℤ) : ℝ) := by exact_mod_cast h1
          simpa using h2
        dsimp only [CQ_tv]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
        have : (0 : ℝ) ≤ (|g.disc| : ℝ) := by exact_mod_cast abs_nonneg g.disc
        linarith
      have hstep_le : ∀ r ∈ Finset.Ico a b,
          ‖archWeight g Q₀ K L X M₀ s n₁ h₁ (r + 1) * star (archWeight g Q₀ K L X M₀ s n₂ h₂ (r + 1)) -
           archWeight g Q₀ K L X M₀ s n₁ h₁ r * star (archWeight g Q₀ K L X M₀ s n₂ h₂ r)‖ ≤
          2 * (4 * CQ_tv ^ 2 / Real.sqrt (M₀ : ℝ)) *
            (1 + 2 * Real.pi * (((H₀ : ℝ) / (N₀ : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ) + 1))) := by
        intro r hr
        have hr_mem : r ∈ S_box Q₀ s := hsub (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hr).1, (Finset.mem_Ico.mp hr).2.le⟩)
        have hr1_mem : r + 1 ∈ S_box Q₀ s := hsub (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hr).1; omega, (Finset.mem_Ico.mp hr).2⟩)
        have hmr : ((g.a * M₀ : ℕ) : ℤ) ≤ Q₀.eval r (s : ℤ) := by
          have := (Finset.mem_filter.mp hr_mem).2.1; dsimp only [M_loZ] at this; omega
        have hmr1 : ((g.a * M₀ : ℕ) : ℤ) ≤ Q₀.eval (r + 1) (s : ℤ) := by
          have := (Finset.mem_filter.mp hr1_mem).2.1; dsimp only [M_loZ] at this; omega
        have hr_bd : |(r : ℝ)| ≤ C_Q * Real.sqrt ((2 * g.a * M₀ : ℕ) : ℝ) := by
          have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr_mem).1
          have h1 : |(r : ℝ)| ≤ (R_max : ℝ) := by
            rw [abs_le]; exact ⟨by exact_mod_cast hrI.1, by exact_mod_cast hrI.2⟩
          have h2 : (R_max : ℝ) ≤ C_Q * Real.sqrt (((2 * g.a : ℕ) : ℝ) * (M₀ : ℝ)) :=
            Nat.floor_le (by positivity)
          rw [Nat.cast_mul]; exact h1.trans h2
        have hs_bd : (s : ℝ) ≤ C_Q * Real.sqrt ((2 * g.a * M₀ : ℕ) : ℝ) := by
          have h1 : (s : ℝ) ≤ (R_max : ℝ) := by exact_mod_cast hs_bds.2
          have h2 : (R_max : ℝ) ≤ C_Q * Real.sqrt (((2 * g.a : ℕ) : ℝ) * (M₀ : ℝ)) :=
            Nat.floor_le (by positivity)
          rw [Nat.cast_mul]; exact h1.trans h2
        have htri : ∀ x₁ x₀ y₁ y₀ : ℂ, ‖x₁‖ ≤ 1 → ‖y₀‖ ≤ 1 →
            ‖x₁ * star y₁ - x₀ * star y₀‖ ≤ ‖x₁ - x₀‖ + ‖y₁ - y₀‖ := by
          intro x₁ x₀ y₁ y₀ hx₁ hy₀
          have hrew : x₁ * star y₁ - x₀ * star y₀ = (x₁ - x₀) * star y₀ + x₁ * star (y₁ - y₀) := by
            rw [star_sub]; ring
          rw [hrew]
          calc ‖(x₁ - x₀) * star y₀ + x₁ * star (y₁ - y₀)‖
              ≤ ‖(x₁ - x₀) * star y₀‖ + ‖x₁ * star (y₁ - y₀)‖ := norm_add_le _ _
            _ = ‖x₁ - x₀‖ * ‖y₀‖ + ‖x₁‖ * ‖y₁ - y₀‖ := by rw [norm_mul, norm_mul, norm_star, norm_star]
            _ ≤ ‖x₁ - x₀‖ * 1 + 1 * ‖y₁ - y₀‖ :=
                (add_le_add (mul_le_mul_of_nonneg_left hy₀ (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right hx₁ (norm_nonneg _)))
            _ = ‖x₁ - x₀‖ + ‖y₁ - y₀‖ := by ring
        have hd1 := norm_archWeight_sub_le g Q₀ K L X M₀ s n₁ h₁ r hX_pos (by nlinarith) hM₀ hs_bds.1 hn₁_pos C_Q hCQ1 hr_bd hs_bd hmr hmr1
        have hd2 := norm_archWeight_sub_le g Q₀ K L X M₀ s n₂ h₂ r hX_pos (by nlinarith) hM₀ hs_bds.1 hn₂_pos C_Q hCQ1 hr_bd hs_bd hmr hmr1
        dsimp only at hd1 hd2
        have hbd_one : ∀ (n : ℕ) (h : ℤ), N₀ ≤ n → |(h : ℝ)| ≤ (H₀ : ℝ) →
            (4 * ((3 * (Q₀.a.natAbs : ℝ) + (Q₀.b.natAbs : ℝ) + (g.b.natAbs : ℝ) + 1) * C_Q *
              Real.sqrt ((2 * g.a : ℕ) : ℝ)) ^ 2 / Real.sqrt (M₀ : ℝ)) *
              (1 + 2 * Real.pi * ((|(h : ℝ)| / (n : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ) + 1))) ≤
            (4 * CQ_tv ^ 2 / Real.sqrt (M₀ : ℝ)) *
              (1 + 2 * Real.pi * (((H₀ : ℝ) / (N₀ : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ) + 1))) := by
          intro n h hnN hhH
          have hfrac : |(h : ℝ)| / (n : ℝ) ≤ (H₀ : ℝ) / (N₀ : ℝ) :=
            div_le_div₀ (by positivity) hhH hN₀_R (by exact_mod_cast hnN)
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hCQ_le 2) (by norm_num)) (by positivity)
          · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfrac (by positivity)) (by positivity))
        have h1 := hd1.trans (hbd_one n₁ h₁ (Finset.mem_Icc.mp hn₁_mem).1 hh1_bd)
        have h2 := hd2.trans (hbd_one n₂ h₂ (Finset.mem_Icc.mp hn₂_mem).1 hh2_bd)
        have ht := htri (archWeight g Q₀ K L X M₀ s n₁ h₁ (r + 1)) (archWeight g Q₀ K L X M₀ s n₁ h₁ r)
          (archWeight g Q₀ K L X M₀ s n₂ h₂ (r + 1)) (archWeight g Q₀ K L X M₀ s n₂ h₂ r)
          (norm_archWeight_le_one g Q₀ K L X M₀ s n₁ h₁ (r + 1) hX_pos hmr1 hM₀)
          (norm_archWeight_le_one g Q₀ K L X M₀ s n₂ h₂ r hX_pos hmr hM₀)
        linarith
      have hcard_Ico : ((Finset.Ico a b).card : ℝ) ≤ ((2 * R_max : ℕ) : ℝ) := by
        have ha_ge : -(R_max : ℤ) ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))).1).1
        have hb_le : b ≤ (R_max : ℤ) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1).2
        have : (Finset.Ico a b).card ≤ 2 * R_max := by rw [Int.card_Ico]; omega
        exact_mod_cast this
      have hsum_step : ∑ r ∈ Finset.Ico a b,
          ‖archWeight g Q₀ K L X M₀ s n₁ h₁ (r + 1) * star (archWeight g Q₀ K L X M₀ s n₂ h₂ (r + 1)) -
           archWeight g Q₀ K L X M₀ s n₁ h₁ r * star (archWeight g Q₀ K L X M₀ s n₂ h₂ r)‖ ≤
          ((2 * R_max : ℕ) : ℝ) * (2 * (4 * CQ_tv ^ 2 / Real.sqrt (M₀ : ℝ)) *
            (1 + 2 * Real.pi * (((H₀ : ℝ) / (N₀ : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ) + 1)))) := by
        calc ∑ r ∈ Finset.Ico a b, _ ≤ ∑ _r ∈ Finset.Ico a b,
              (2 * (4 * CQ_tv ^ 2 / Real.sqrt (M₀ : ℝ)) *
                (1 + 2 * Real.pi * (((H₀ : ℝ) / (N₀ : ℝ)) * (8 * (X : ℝ) / (M₀ : ℝ) + 1)))) :=
              Finset.sum_le_sum hstep_le
          _ = ((Finset.Ico a b).card : ℝ) * _ := by simp
          _ ≤ ((2 * R_max : ℕ) : ℝ) * _ := mul_le_mul_of_nonneg_right hcard_Ico (by positivity)
      dsimp only [V_pair]; linarith
    have hν_bd : ∀ ν₁ ∈ g.rootSet n₁, ∀ ν₂ ∈ g.rootSet n₂,
        ‖∑ r ∈ S_box Q₀ s, (archWeight g Q₀ K L X M₀ s n₁ h₁ r * star (archWeight g Q₀ K L X M₀ s n₂ h₂ r)) *
          pairF Q₀ s n₁ n₂ (g.rootLift n₁ ν₁) (g.rootLift n₂ ν₂) h₁ h₂ r‖ ≤
        2 * V_pair * (
          (((2 * R_max + 1 : ℕ) : ℝ) / Real.sqrt (coprimePart s (n₁ * n₂) : ℝ)) *
            ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) *
            Real.sqrt (Nat.gcd (h₁ * (n₂ : ℤ) - h₂ * (n₁ : ℤ)).natAbs (coprimePart s (n₁ * n₂)) : ℝ) +
          ((coprimePart s (n₁ * n₂)).divisors.card : ℝ) ^ 2 *
            (6 : ℝ) ^ ((coprimePart n₁ (s * n₂)).primeFactors.card + (coprimePart n₂ (s * n₁)).primeFactors.card) *
            (Real.log ((s * Nat.lcm n₁ n₂ : ℕ) : ℝ) + 1) *
            Real.sqrt ((coprimePart s (n₁ * n₂) : ℝ) * ((smoothPart s (n₁ * n₂) : ℝ) ^ 3) * ((n₁ * n₂ : ℕ) : ℝ))) :=
      fun ν₁ _ ν₂ _ =>
        pair_incomplete_weighted_sum_bound_ne_zero Q₀ hQ₀_props.2.1 (by omega)
          (hβ_sf n₁ hn₁_ne).1 (hβ_sf n₂ hn₂_ne).1
          (hβ_n2a n₁ hn₁_ne Q₀ hQ₀) (hβ_n2a n₂ hn₂_ne Q₀ hQ₀)
          (g.rootLift n₁ ν₁) (g.rootLift n₂ ν₂) h₁ h₂ R_max M_loZ M_hiZ _ hV_nn hTV_pair
    calc ‖∑ ν₁ ∈ g.rootSet n₁, ∑ ν₂ ∈ g.rootSet n₂, _‖
        ≤ ∑ ν₁ ∈ g.rootSet n₁, ∑ ν₂ ∈ g.rootSet n₂, ‖∑ r ∈ S_box Q₀ s, _‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _ν₁ ∈ g.rootSet n₁, ∑ _ν₂ ∈ g.rootSet n₂, _ :=
          Finset.sum_le_sum fun ν₁ hν₁ => Finset.sum_le_sum fun ν₂ hν₂ => hν_bd ν₁ hν₁ ν₂ hν₂
      _ = ((g.rho n₁ : ℝ) * (g.rho n₂ : ℝ)) * _ := by unfold QuadPoly.rho; simp [mul_assoc]
  calc |β n₁ * β n₂| / ((n₁ : ℝ) * (n₂ : ℝ)) * ‖∑ h₁ ∈ I_H, _‖
      ≤ (1 / ((n₁ : ℝ) * (n₂ : ℝ))) * (((g.rho n₁ : ℝ) * (g.rho n₂ : ℝ)) * _) :=
        mul_le_mul hdiv_le hinner_le (norm_nonneg _) (by positivity)
    _ = ((g.rho n₁ : ℝ) * (g.rho n₂ : ℝ)) / ((n₁ : ℝ) * (n₂ : ℝ)) * _ := by ring

end Iwaniec1978
