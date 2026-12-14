import Mathlib
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWTwoFactorOffDiag

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorOffDiagCS2
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators
open scoped FourierTransform ComplexConjugate Classical

namespace WeakChen17693

/-! ### Part 5: Interval Reindexing, Zero-Phase / Factored GCD Sums & `two_factor_Woff_bound` -/

/-- Upper endpoint of the `d₁` interval for off-diagonal shift `s ≠ 0`:
`r₂ = r₁ + s * d₁ ∈ Ioc R₁ R₂` with `d₁ ∈ Icc (D₁ / 2 + 1) (3 * D₁)`. -/
def offDiagD1Hi (R₁ R₂ D₁ r₁ : ℕ) (s : ℤ) : ℕ :=
  min (3 * D₁) (if 0 < s then (R₂ - r₁) / s.natAbs else (r₁ - R₁ - 1) / s.natAbs)

lemma offDiagD1Hi_mem_iff
    {R₁ R₂ D₁ r₁ d₁ : ℕ} {s : ℤ}
    (hr₁_lo : R₁ < r₁) (hr₁_hi : r₁ ≤ R₂) (hs_ne : s ≠ 0) :
    (1 ≤ d₁ ∧ d₁ ≤ 3 * D₁ ∧ D₁ < 2 * d₁ ∧
      (R₁ : ℤ) < (r₁ : ℤ) + s * (d₁ : ℤ) ∧ (r₁ : ℤ) + s * (d₁ : ℤ) ≤ (R₂ : ℤ)) ↔
    d₁ ∈ Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s) := by
  let ns : ℕ := s.natAbs
  have hns_pos : 1 ≤ ns := Int.natAbs_pos.mpr hs_ne
  change (1 ≤ d₁ ∧ d₁ ≤ 3 * D₁ ∧ D₁ < 2 * d₁ ∧
      (R₁ : ℤ) < (r₁ : ℤ) + s * (d₁ : ℤ) ∧ (r₁ : ℤ) + s * (d₁ : ℤ) ≤ (R₂ : ℤ)) ↔
    d₁ ∈ Finset.Icc (D₁ / 2 + 1) (min (3 * D₁) (if 0 < s then (R₂ - r₁) / ns else (r₁ - R₁ - 1) / ns))
  simp only [Finset.mem_Icc, le_min_iff]
  rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
  · have hnot_pos : ¬ (0 < s) := by omega
    simp only [hnot_pos, ↓reduceIte]
    have hs_eq : s = -(ns : ℤ) := by dsimp only [ns]; omega
    constructor
    · rintro ⟨hd1, hd3, h2d, hgt, _⟩
      refine ⟨by omega, hd3, (Nat.le_div_iff_mul_le hns_pos).mpr ?_⟩
      have h1 : (R₁ : ℤ) < (r₁ : ℤ) - ((d₁ * ns : ℕ) : ℤ) := by
        rw [hs_eq] at hgt; push_cast; linarith
      omega
    · rintro ⟨hlo, hd3, hdiv⟩
      have hmul : d₁ * ns ≤ r₁ - R₁ - 1 := (Nat.le_div_iff_mul_le hns_pos).mp hdiv
      have h1 : (R₁ : ℤ) < (r₁ : ℤ) - ((d₁ * ns : ℕ) : ℤ) := by omega
      have h2 : (r₁ : ℤ) - ((d₁ * ns : ℕ) : ℤ) ≤ (R₂ : ℤ) := by omega
      refine ⟨by omega, hd3, by omega, ?_, ?_⟩
      · rw [hs_eq]; push_cast at h1 ⊢; linarith
      · rw [hs_eq]; push_cast at h2 ⊢; linarith
  · simp only [hs_pos, ↓reduceIte]
    have hs_eq : s = (ns : ℤ) := by dsimp only [ns]; omega
    constructor
    · rintro ⟨hd1, hd3, h2d, _, hle⟩
      refine ⟨by omega, hd3, (Nat.le_div_iff_mul_le hns_pos).mpr ?_⟩
      have h1 : (r₁ : ℤ) + ((d₁ * ns : ℕ) : ℤ) ≤ (R₂ : ℤ) := by
        rw [hs_eq] at hle; push_cast; linarith
      omega
    · rintro ⟨hlo, hd3, hdiv⟩
      have hmul : d₁ * ns ≤ R₂ - r₁ := (Nat.le_div_iff_mul_le hns_pos).mp hdiv
      have h1 : (R₁ : ℤ) < (r₁ : ℤ) + ((d₁ * ns : ℕ) : ℤ) := by omega
      have h2 : (r₁ : ℤ) + ((d₁ * ns : ℕ) : ℤ) ≤ (R₂ : ℤ) := by omega
      refine ⟨by omega, hd3, by omega, ?_, ?_⟩
      · rw [hs_eq]; push_cast at h1 ⊢; linarith
      · rw [hs_eq]; push_cast at h2 ⊢; linarith

lemma offDiagD1Hi_card_le
    {R₁ R₂ D₁ r₁ : ℕ} {s : ℤ}
    (hr₁_lo : R₁ < r₁) (hr₁_hi : r₁ ≤ R₂) (hs_ne : s ≠ 0) :
    ((Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s)).card : ℝ) ≤
      ((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ) := by
  have hns_pos : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs_ne
  have hhi_le : offDiagD1Hi R₁ R₂ D₁ r₁ s ≤ (R₂ - R₁) / s.natAbs := by
    unfold offDiagD1Hi
    refine (min_le_right _ _).trans ?_
    split_ifs
    · exact Nat.div_le_div_right (by omega)
    · exact Nat.div_le_div_right (by omega)
  have hcard_nat : (Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s)).card ≤
      (R₂ - R₁) / s.natAbs := by
    rw [Nat.card_Icc]; omega
  have hnsR : (0 : ℝ) < (s.natAbs : ℝ) := by exact_mod_cast hns_pos
  calc ((Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s)).card : ℝ)
      ≤ (((R₂ - R₁) / s.natAbs : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ ((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ) := by
        rw [le_div_iff₀ hnsR]
        have h1 : ((R₂ - R₁) / s.natAbs) * s.natAbs ≤ R₂ - R₁ := Nat.div_mul_le_self _ _
        exact_mod_cast h1

lemma norm_weightKernel_le_two_hat
    {M_hat : ℝ} (hhat0 : ∀ ξ : ℝ, ‖SwitchSqrt.bumpHat ξ‖ ≤ M_hat)
    {D₁ d₁ : ℕ} (hD₁ : 1 ≤ D₁) (hd_lo : D₁ / 2 + 1 ≤ d₁) (α β : ℝ) :
    ‖SwitchSqrt.weightKernel α β ((d₁ : ℝ) / (D₁ : ℝ))‖ ≤ 2 * M_hat := by
  have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hu_gt : (1 : ℝ) / 2 < (d₁ : ℝ) / (D₁ : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hD1_pos]
    have : D₁ + 1 ≤ 2 * d₁ := by omega
    have hR : (D₁ : ℝ) + 1 ≤ 2 * (d₁ : ℝ) := by exact_mod_cast this
    linarith
  have hu_pos : (0 : ℝ) < (d₁ : ℝ) / (D₁ : ℝ) := by linarith
  unfold SwitchSqrt.weightKernel
  rw [norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (SwitchSqrt.bumpFun_nonneg _) hu_pos.le)]
  have hdiv_le2 : SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) / ((d₁ : ℝ) / (D₁ : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ hu_pos]
    have hb1 := SwitchSqrt.bumpFun_le_one ((d₁ : ℝ) / (D₁ : ℝ))
    linarith
  exact mul_le_mul hdiv_le2 (hhat0 _) (norm_nonneg _) (by norm_num)

/-- Factored single-tuple sum `∑_{a} Φ(a)` for the off-diagonal nonzero-phase GCD bound. -/
lemma offdiag_factored_tuple_sum_le
    {N R₂ D₁ L_Q B : ℕ} {S₂ : Finset ℕ} {Hfn : ℕ → ℕ} {M_β M_τ4 X_scale : ℝ} {s : ℤ}
    (_hN : 1 ≤ N) (hD₁ : 1 ≤ D₁) (hLQ : 1 ≤ L_Q) (hB : 1 ≤ B) (hB_R2 : B ≤ R₂)
    (hs_ne : s ≠ 0) (hs_le : s.natAbs ≤ R₂)
    (hX : 1 ≤ X_scale) (hMβ : 0 ≤ M_β) (hMτ4 : 1 ≤ M_τ4)
    (hS₂_sub : S₂ ⊆ (Finset.Icc 1 B).filter (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N))
    (hτ_bd : ∀ n ∈ Finset.Icc 1 (max R₂ (N * B ^ 4)), (n.divisors.card : ℝ) ≤ M_τ4)
    (hH_bd : ∀ m_L ∈ Finset.Icc 1 (B ^ 2),
      (Hfn m_L : ℝ) ≤ (3 * (D₁ : ℝ) * (m_L : ℝ) / (L_Q : ℝ)) * X_scale) :
    let mL_fn (d₂ d₃ : ℕ) : ℕ := Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)
    let Hset_fn (d₂ d₃ : ℕ) : Finset ℤ :=
      (Finset.Icc (-(Hfn (mL_fn d₂ d₃) : ℤ)) (Hfn (mL_fn d₂ d₃) : ℤ)).filter (fun h : ℤ => h ≠ 0)
    (∑ p ∈ (S₂ ×ˢ S₂).filter (fun p => (Nat.gcd p.1 p.2 : ℤ) ∣ s),
      ∑ h ∈ Hset_fn p.1 p.2,
        M_β * ((L_Q : ℝ) / ((D₁ * mL_fn p.1 p.2 : ℕ) : ℝ)) *
          Real.sqrt (((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) *
            (Nat.gcd h.natAbs (p.2 / Nat.gcd p.1 p.2) : ℝ) *
            (Nat.gcd s.natAbs (p.2 / Nat.gcd p.1 p.2) : ℝ))) ≤
    6 * M_β * M_τ4 ^ 2 * X_scale * (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) := by
  intro mL_fn Hset_fn
  have hns_pos : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs_ne
  have hτ_s : (s.natAbs.divisors.card : ℝ) ≤ M_τ4 :=
    hτ_bd s.natAbs (Finset.mem_Icc.mpr ⟨hns_pos, hs_le.trans (le_max_left _ _)⟩)
  have hper_pair : ∀ p ∈ (S₂ ×ˢ S₂).filter (fun p => (Nat.gcd p.1 p.2 : ℤ) ∣ s),
      (∑ h ∈ Hset_fn p.1 p.2,
        M_β * ((L_Q : ℝ) / ((D₁ * mL_fn p.1 p.2 : ℕ) : ℝ)) *
          Real.sqrt (((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) *
            (Nat.gcd h.natAbs (p.2 / Nat.gcd p.1 p.2) : ℝ) *
            (Nat.gcd s.natAbs (p.2 / Nat.gcd p.1 p.2) : ℝ))) ≤
      6 * M_β * Real.sqrt M_τ4 * X_scale *
        Real.sqrt (((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) *
          (Nat.gcd s.natAbs (p.2 / Nat.gcd p.1 p.2) : ℝ)) := by
    intro p hp
    have hp_prod := (Finset.mem_filter.mp hp).1
    have hd2_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hp_prod).1)).1
    have hd3_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hp_prod).2)).1
    set g := Nat.gcd p.1 p.2
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left p.2 hd2_I.1
    set d₃p := p.2 / g
    have hd3p_pos : 1 ≤ d₃p := Nat.div_pos (Nat.le_of_dvd hd3_I.1 (Nat.gcd_dvd_right _ _)) hg_pos
    have hd3p_le : d₃p ≤ B := (Nat.div_le_self _ _).trans hd3_I.2
    have hτ_d3p : (d₃p.divisors.card : ℝ) ≤ M_τ4 :=
      hτ_bd d₃p (Finset.mem_Icc.mpr ⟨hd3p_pos, (hd3p_le.trans hB_R2).trans (le_max_left _ _)⟩)
    have hmL_eq : mL_fn p.1 p.2 = p.1 * d₃p := by
      dsimp [mL_fn, g, d₃p]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)]
    have hmL_pos : 1 ≤ mL_fn p.1 p.2 := by rw [hmL_eq]; exact Nat.mul_pos hd2_I.1 hd3p_pos
    have hmL_le : mL_fn p.1 p.2 ≤ B ^ 2 := by
      rw [hmL_eq, sq]; exact Nat.mul_le_mul hd2_I.2 hd3p_le
    set H := Hfn (mL_fn p.1 p.2)
    have hsum_h_sqrt :
        (∑ h ∈ Hset_fn p.1 p.2, Real.sqrt (Nat.gcd h.natAbs d₃p : ℝ)) ≤
        2 * (H : ℝ) * Real.sqrt M_τ4 := by
      by_cases hH0 : H = 0
      · have hemp : Hset_fn p.1 p.2 = ∅ := by ext h; simp [Hset_fn, H, hH0]
        rw [hemp, Finset.sum_empty, hH0]; simp
      · have hH1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr hH0
        let Hpos := Finset.Icc 1 H
        have hsplit : (∑ h ∈ Hset_fn p.1 p.2, Real.sqrt (Nat.gcd h.natAbs d₃p : ℝ)) =
            2 * ∑ n ∈ Hpos, Real.sqrt (Nat.gcd n d₃p : ℝ) := by
          have hpart : Hset_fn p.1 p.2 =
              (Hpos.image (fun n : ℕ => (n : ℤ))) ∪ (Hpos.image (fun n : ℕ => -(n : ℤ))) := by
            ext h
            simp only [Hset_fn, H, Hpos, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union,
              Finset.mem_image]
            constructor
            · rintro ⟨⟨hlo, hhi⟩, hne⟩
              rcases lt_or_gt_of_ne hne with hneg | hpos
              · right; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
              · left; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
            · rintro (⟨n, ⟨hn1, hnH⟩, rfl⟩ | ⟨n, ⟨hn1, hnH⟩, rfl⟩) <;> omega
          have hdisj : Disjoint (Hpos.image (fun n : ℕ => (n : ℤ)))
              (Hpos.image (fun n : ℕ => -(n : ℤ))) := by
            rw [Finset.disjoint_left]
            intro h h1 h2
            obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨n₂, hn₂, heq⟩ := Finset.mem_image.mp h2
            have := (Finset.mem_Icc.mp hn₁).1; have := (Finset.mem_Icc.mp hn₂).1; omega
          rw [hpart, Finset.sum_union hdisj,
            Finset.sum_image (fun a _ b _ h => Nat.cast_injective h),
            Finset.sum_image (fun a _ b _ h => Nat.cast_injective (neg_inj.mp h))]
          simp only [Int.natAbs_neg, Int.natAbs_natCast]; ring
        rw [hsplit]
        have hcs : (∑ n ∈ Hpos, Real.sqrt (Nat.gcd n d₃p : ℝ)) ^ 2 ≤
            ((H : ℝ) * Real.sqrt M_τ4) ^ 2 := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq Hpos (fun _ => (1 : ℝ))
            (fun n => Real.sqrt (Nat.gcd n d₃p : ℝ))
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
          have hcard : (Hpos.card : ℝ) = (H : ℝ) := by simp [Hpos, Nat.card_Icc]
          have hsq_eq : ∀ n ∈ Hpos, (Real.sqrt (Nat.gcd n d₃p : ℝ)) ^ 2 = (Nat.gcd n d₃p : ℝ) :=
            fun n _ => Real.sq_sqrt (Nat.cast_nonneg _)
          rw [hcard, Finset.sum_congr rfl hsq_eq] at h1
          have hgcd_sum := SwitchSqrt.sum_gcd_Icc_le H d₃p hd3p_pos
          calc (∑ n ∈ Hpos, Real.sqrt (Nat.gcd n d₃p : ℝ)) ^ 2
              ≤ (H : ℝ) * ((H : ℝ) * (d₃p.divisors.card : ℝ)) :=
                h1.trans (mul_le_mul_of_nonneg_left hgcd_sum (Nat.cast_nonneg _))
            _ ≤ (H : ℝ) * ((H : ℝ) * M_τ4) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hτ_d3p (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
            _ = ((H : ℝ) * Real.sqrt M_τ4) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have hle_pos := (abs_le_of_sq_le_sq' hcs (by positivity)).2
        linarith
    have hLH : ((L_Q : ℝ) / ((D₁ * mL_fn p.1 p.2 : ℕ) : ℝ)) * (2 * (H : ℝ)) ≤ 6 * X_scale := by
      have hH_le := hH_bd (mL_fn p.1 p.2) (Finset.mem_Icc.mpr ⟨hmL_pos, hmL_le⟩)
      have hD1_R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
      have hmL_R : (0 : ℝ) < (mL_fn p.1 p.2 : ℝ) := by exact_mod_cast hmL_pos
      have hLQ_R : (0 : ℝ) < (L_Q : ℝ) := by exact_mod_cast hLQ
      calc ((L_Q : ℝ) / ((D₁ * mL_fn p.1 p.2 : ℕ) : ℝ)) * (2 * (H : ℝ))
          ≤ ((L_Q : ℝ) / ((D₁ : ℝ) * (mL_fn p.1 p.2 : ℝ))) *
              (2 * ((3 * (D₁ : ℝ) * (mL_fn p.1 p.2 : ℝ) / (L_Q : ℝ)) * X_scale)) := by
            push_cast
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 6 * X_scale := by
            field_simp [hD1_R.ne', hmL_R.ne', hLQ_R.ne']; ring
    have hfactor : ∀ h ∈ Hset_fn p.1 p.2,
        M_β * ((L_Q : ℝ) / ((D₁ * mL_fn p.1 p.2 : ℕ) : ℝ)) *
          Real.sqrt ((d₃p : ℝ) * (Nat.gcd h.natAbs d₃p : ℝ) * (Nat.gcd s.natAbs d₃p : ℝ)) =
        (M_β * ((L_Q : ℝ) / ((D₁ * mL_fn p.1 p.2 : ℕ) : ℝ)) *
          Real.sqrt ((d₃p : ℝ) * (Nat.gcd s.natAbs d₃p : ℝ))) *
          Real.sqrt (Nat.gcd h.natAbs d₃p : ℝ) := by
      intro h _
      have heq : (d₃p : ℝ) * (Nat.gcd h.natAbs d₃p : ℝ) * (Nat.gcd s.natAbs d₃p : ℝ) =
          ((d₃p : ℝ) * (Nat.gcd s.natAbs d₃p : ℝ)) * (Nat.gcd h.natAbs d₃p : ℝ) := by ring
      rw [heq, Real.sqrt_mul (by positivity)]
      ring
    change (∑ h ∈ Hset_fn p.1 p.2,
        M_β * ((L_Q : ℝ) / ((D₁ * mL_fn p.1 p.2 : ℕ) : ℝ)) *
          Real.sqrt ((d₃p : ℝ) * (Nat.gcd h.natAbs d₃p : ℝ) * (Nat.gcd s.natAbs d₃p : ℝ))) ≤ _
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    calc (M_β * ((L_Q : ℝ) / ((D₁ * mL_fn p.1 p.2 : ℕ) : ℝ)) *
            Real.sqrt ((d₃p : ℝ) * (Nat.gcd s.natAbs d₃p : ℝ))) *
          (∑ h ∈ Hset_fn p.1 p.2, Real.sqrt (Nat.gcd h.natAbs d₃p : ℝ))
        ≤ (M_β * ((L_Q : ℝ) / ((D₁ * mL_fn p.1 p.2 : ℕ) : ℝ)) *
            Real.sqrt ((d₃p : ℝ) * (Nat.gcd s.natAbs d₃p : ℝ))) *
          (2 * (H : ℝ) * Real.sqrt M_τ4) :=
          mul_le_mul_of_nonneg_left hsum_h_sqrt (by positivity)
      _ = M_β * Real.sqrt M_τ4 * Real.sqrt ((d₃p : ℝ) * (Nat.gcd s.natAbs d₃p : ℝ)) *
            (((L_Q : ℝ) / ((D₁ * mL_fn p.1 p.2 : ℕ) : ℝ)) * (2 * (H : ℝ))) := by ring
      _ ≤ M_β * Real.sqrt M_τ4 * Real.sqrt ((d₃p : ℝ) * (Nat.gcd s.natAbs d₃p : ℝ)) *
            (6 * X_scale) :=
          mul_le_mul_of_nonneg_left hLH (by positivity)
      _ = 6 * M_β * Real.sqrt M_τ4 * X_scale *
            Real.sqrt ((d₃p : ℝ) * (Nat.gcd s.natAbs d₃p : ℝ)) := by ring
  let Pset := (S₂ ×ˢ S₂).filter (fun p => (Nat.gcd p.1 p.2 : ℤ) ∣ s)
  have hmaps_g : ∀ p ∈ Pset, Nat.gcd p.1 p.2 ∈ s.natAbs.divisors := by
    intro p hp
    have hdvdZ : (Nat.gcd p.1 p.2 : ℤ) ∣ s := (Finset.mem_filter.mp hp).2
    exact Nat.mem_divisors.mpr ⟨Int.ofNat_dvd_left.mp hdvdZ, by omega⟩
  have hsum_v_Icc :
      (∑ v ∈ Finset.Icc 1 B, Real.sqrt ((v : ℝ) * (Nat.gcd s.natAbs v : ℝ))) ≤
      (B : ℝ) * Real.sqrt (B : ℝ) * Real.sqrt M_τ4 := by
    have h1 : ∀ v ∈ Finset.Icc 1 B,
        Real.sqrt ((v : ℝ) * (Nat.gcd s.natAbs v : ℝ)) ≤
        Real.sqrt (B : ℝ) * Real.sqrt (Nat.gcd v s.natAbs : ℝ) := by
      intro v hv
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Nat.gcd_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_Icc.mp hv).2)) (Real.sqrt_nonneg _)
    have hcs_v : (∑ v ∈ Finset.Icc 1 B, Real.sqrt (Nat.gcd v s.natAbs : ℝ)) ≤
        (B : ℝ) * Real.sqrt M_τ4 := by
      have hsq : (∑ v ∈ Finset.Icc 1 B, Real.sqrt (Nat.gcd v s.natAbs : ℝ)) ^ 2 ≤
          ((B : ℝ) * Real.sqrt M_τ4) ^ 2 := by
        have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 B) (fun _ => (1 : ℝ))
          (fun v => Real.sqrt (Nat.gcd v s.natAbs : ℝ))
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
          Nat.card_Icc, Nat.add_sub_cancel] at hc
        have hsq_eq : ∀ v ∈ Finset.Icc 1 B,
            (Real.sqrt (Nat.gcd v s.natAbs : ℝ)) ^ 2 = (Nat.gcd v s.natAbs : ℝ) :=
          fun _ _ => Real.sq_sqrt (Nat.cast_nonneg _)
        rw [Finset.sum_congr rfl hsq_eq] at hc
        have hg_sum := SwitchSqrt.sum_gcd_Icc_le B s.natAbs hns_pos
        calc (∑ v ∈ Finset.Icc 1 B, Real.sqrt (Nat.gcd v s.natAbs : ℝ)) ^ 2
            ≤ (B : ℝ) * ((B : ℝ) * (s.natAbs.divisors.card : ℝ)) :=
              hc.trans (mul_le_mul_of_nonneg_left hg_sum (Nat.cast_nonneg _))
          _ ≤ (B : ℝ) * ((B : ℝ) * M_τ4) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hτ_s (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          _ = ((B : ℝ) * Real.sqrt M_τ4) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    calc (∑ v ∈ Finset.Icc 1 B, Real.sqrt ((v : ℝ) * (Nat.gcd s.natAbs v : ℝ)))
        ≤ ∑ v ∈ Finset.Icc 1 B, Real.sqrt (B : ℝ) * Real.sqrt (Nat.gcd v s.natAbs : ℝ) :=
          Finset.sum_le_sum h1
      _ = Real.sqrt (B : ℝ) * ∑ v ∈ Finset.Icc 1 B, Real.sqrt (Nat.gcd v s.natAbs : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.sqrt (B : ℝ) * ((B : ℝ) * Real.sqrt M_τ4) :=
          mul_le_mul_of_nonneg_left hcs_v (Real.sqrt_nonneg _)
      _ = (B : ℝ) * Real.sqrt (B : ℝ) * Real.sqrt M_τ4 := by ring
  have hsum_Pset :
      (∑ p ∈ Pset, Real.sqrt (((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) *
        (Nat.gcd s.natAbs (p.2 / Nat.gcd p.1 p.2) : ℝ))) ≤
      M_τ4 * ((B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt M_τ4) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_g]
    have hper_g : ∀ g ∈ s.natAbs.divisors,
        (∑ p ∈ Pset.filter (fun p => Nat.gcd p.1 p.2 = g),
          Real.sqrt (((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) *
            (Nat.gcd s.natAbs (p.2 / Nat.gcd p.1 p.2) : ℝ))) ≤
        (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt M_τ4 := by
      intro g hg
      have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 hns_pos
      let F_g := Pset.filter (fun p => Nat.gcd p.1 p.2 = g)
      let φ (p : ℕ × ℕ) : ℕ × ℕ := (p.1 / g, p.2 / g)
      have hφ_inj : Set.InjOn φ F_g := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hg1 : Nat.gcd p₁.1 p₁.2 = g := (Finset.mem_filter.mp hp₁).2
        have hg2 : Nat.gcd p₂.1 p₂.2 = g := (Finset.mem_filter.mp hp₂).2
        have hd11 : g ∣ p₁.1 := hg1 ▸ Nat.gcd_dvd_left p₁.1 p₁.2
        have hd12 : g ∣ p₁.2 := hg1 ▸ Nat.gcd_dvd_right p₁.1 p₁.2
        have hd21 : g ∣ p₂.1 := hg2 ▸ Nat.gcd_dvd_left p₂.1 p₂.2
        have hd22 : g ∣ p₂.2 := hg2 ▸ Nat.gcd_dvd_right p₂.1 p₂.2
        have he1 : p₁.1 / g = p₂.1 / g := (Prod.mk.inj heq).1
        have he2 : p₁.2 / g = p₂.2 / g := (Prod.mk.inj heq).2
        ext
        · rw [← Nat.mul_div_cancel' hd11, ← Nat.mul_div_cancel' hd21, he1]
        · rw [← Nat.mul_div_cancel' hd12, ← Nat.mul_div_cancel' hd22, he2]
      have hφ_sub : F_g.image φ ⊆ Finset.Icc 1 B ×ˢ Finset.Icc 1 B := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hp_P := (Finset.mem_filter.mp hp).1
        have hgp : Nat.gcd p.1 p.2 = g := (Finset.mem_filter.mp hp).2
        have hp_prod := (Finset.mem_filter.mp hp_P).1
        have h1_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hp_prod).1)).1
        have h2_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hp_prod).2)).1
        have hd1 : g ∣ p.1 := hgp ▸ Nat.gcd_dvd_left p.1 p.2
        have hd2 : g ∣ p.2 := hgp ▸ Nat.gcd_dvd_right p.1 p.2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1_I.1 hd1) hg_pos,
            (Nat.div_le_self _ _).trans h1_I.2⟩,
           Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h2_I.1 hd2) hg_pos,
            (Nat.div_le_self _ _).trans h2_I.2⟩⟩
      have hrew_g :
          (∑ p ∈ F_g, Real.sqrt (((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) *
            (Nat.gcd s.natAbs (p.2 / Nat.gcd p.1 p.2) : ℝ))) =
          ∑ q ∈ F_g.image φ, Real.sqrt ((q.2 : ℝ) * (Nat.gcd s.natAbs q.2 : ℝ)) := by
        rw [Finset.sum_image hφ_inj]
        apply Finset.sum_congr rfl; intro p hp
        have hgp : Nat.gcd p.1 p.2 = g := (Finset.mem_filter.mp hp).2
        simp only [φ, hgp]
      rw [hrew_g]
      calc (∑ q ∈ F_g.image φ, Real.sqrt ((q.2 : ℝ) * (Nat.gcd s.natAbs q.2 : ℝ)))
          ≤ ∑ q ∈ Finset.Icc 1 B ×ˢ Finset.Icc 1 B,
              Real.sqrt ((q.2 : ℝ) * (Nat.gcd s.natAbs q.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hφ_sub (fun _ _ _ => Real.sqrt_nonneg _)
        _ = (B : ℝ) * ∑ v ∈ Finset.Icc 1 B, Real.sqrt ((v : ℝ) * (Nat.gcd s.natAbs v : ℝ)) := by
            rw [Finset.sum_product]
            dsimp only
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        _ ≤ (B : ℝ) * ((B : ℝ) * Real.sqrt (B : ℝ) * Real.sqrt M_τ4) :=
            mul_le_mul_of_nonneg_left hsum_v_Icc (Nat.cast_nonneg _)
        _ = (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt M_τ4 := by ring
    refine (Finset.sum_le_sum hper_g).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hτ_s (by positivity)
  calc (∑ p ∈ Pset, ∑ h ∈ Hset_fn p.1 p.2,
          M_β * ((L_Q : ℝ) / ((D₁ * mL_fn p.1 p.2 : ℕ) : ℝ)) *
            Real.sqrt (((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) *
              (Nat.gcd h.natAbs (p.2 / Nat.gcd p.1 p.2) : ℝ) *
              (Nat.gcd s.natAbs (p.2 / Nat.gcd p.1 p.2) : ℝ)))
      ≤ ∑ p ∈ Pset, 6 * M_β * Real.sqrt M_τ4 * X_scale *
          Real.sqrt (((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) *
            (Nat.gcd s.natAbs (p.2 / Nat.gcd p.1 p.2) : ℝ)) :=
        Finset.sum_le_sum hper_pair
    _ = (6 * M_β * Real.sqrt M_τ4 * X_scale) *
          ∑ p ∈ Pset, Real.sqrt (((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) *
            (Nat.gcd s.natAbs (p.2 / Nat.gcd p.1 p.2) : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (6 * M_β * Real.sqrt M_τ4 * X_scale) *
          (M_τ4 * ((B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt M_τ4)) :=
        mul_le_mul_of_nonneg_left hsum_Pset (by positivity)
    _ = 6 * M_β * M_τ4 * (Real.sqrt M_τ4 * Real.sqrt M_τ4) * X_scale *
          (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) := by ring
    _ = 6 * M_β * M_τ4 ^ 2 * X_scale * (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) := by
        rw [Real.mul_self_sqrt (by positivity)]; ring

/-- Zero-phase (`h_b * m_{L,a} = h_a * m_{L,b}`) sum over tuple pairs:
grouping by `L_m = Nat.lcm m_{L,a} m_{L,b} ∈ Icc 1 (B ^ 4)` cancels all `B`-powers! -/
lemma offdiag_zero_phase_pair_sum_le
    {N D₁ L_Q B : ℕ} {S₂ : Finset ℕ} {Hfn : ℕ → ℕ} {M_β M_τ4 X_scale : ℝ}
    (hN : 1 ≤ N) (hD₁ : 1 ≤ D₁) (hLQ : 1 ≤ L_Q) (hB : 1 ≤ B)
    (hX : 1 ≤ X_scale) (_hMβ : 0 ≤ M_β) (hMτ4 : 1 ≤ M_τ4)
    (hS₂_sub : S₂ ⊆ (Finset.Icc 1 B).filter (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N))
    (hτ_bd : ∀ n ∈ Finset.Icc 1 (N * B ^ 4), (n.divisors.card : ℝ) ≤ M_τ4)
    (hH_bd : ∀ m_L ∈ Finset.Icc 1 (B ^ 2),
      (Hfn m_L : ℝ) ≤ (3 * (D₁ : ℝ) * (m_L : ℝ) / (L_Q : ℝ)) * X_scale) :
    let mL_fn (d₂ d₃ : ℕ) : ℕ := Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)
    let Hset_fn (d₂ d₃ : ℕ) : Finset ℤ :=
      (Finset.Icc (-(Hfn (mL_fn d₂ d₃) : ℤ)) (Hfn (mL_fn d₂ d₃) : ℤ)).filter (fun h : ℤ => h ≠ 0)
    (∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
      ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
        if h_b * (mL_fn pa.1 pa.2 : ℤ) = h_a * (mL_fn pb.1 pb.2 : ℤ) then
          M_β ^ 4 * ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
            ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ))
        else 0) ≤
    6 * M_β ^ 4 * M_τ4 ^ 4 * X_scale * ((L_Q : ℝ) / (D₁ : ℝ)) *
      (1 + Real.log ((B ^ 4 : ℕ) : ℝ)) := by
  intro mL_fn Hset_fn
  have hper_ab : ∀ pa ∈ S₂ ×ˢ S₂, ∀ pb ∈ S₂ ×ˢ S₂,
      (∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
        if h_b * (mL_fn pa.1 pa.2 : ℤ) = h_a * (mL_fn pb.1 pb.2 : ℤ) then
          M_β ^ 4 * ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
            ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ))
        else 0) ≤
      6 * M_β ^ 4 * X_scale * ((L_Q : ℝ) / (D₁ : ℝ)) *
        ((1 : ℝ) / (Nat.lcm (mL_fn pa.1 pa.2) (mL_fn pb.1 pb.2) : ℝ)) := by
    intro pa hpa pb hpb
    have ha1_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpa).1)).1
    have ha2_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpa).2)).1
    have hb1_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpb).1)).1
    have hb2_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpb).2)).1
    set m_a := mL_fn pa.1 pa.2
    set m_b := mL_fn pb.1 pb.2
    have hma_eq : m_a = pa.1 * (pa.2 / Nat.gcd pa.1 pa.2) := by
      dsimp [m_a, mL_fn]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have hmb_eq : m_b = pb.1 * (pb.2 / Nat.gcd pb.1 pb.2) := by
      dsimp [m_b, mL_fn]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have hma_pos : 1 ≤ m_a := by
      rw [hma_eq]
      exact Nat.mul_pos ha1_I.1
        (Nat.div_pos (Nat.le_of_dvd ha2_I.1 (Nat.gcd_dvd_right _ _))
          (Nat.gcd_pos_of_pos_left pa.2 ha1_I.1))
    have hmb_pos : 1 ≤ m_b := by
      rw [hmb_eq]
      exact Nat.mul_pos hb1_I.1
        (Nat.div_pos (Nat.le_of_dvd hb2_I.1 (Nat.gcd_dvd_right _ _))
          (Nat.gcd_pos_of_pos_left pb.2 hb1_I.1))
    have hma_le : m_a ≤ B ^ 2 := by
      rw [hma_eq, sq]; exact Nat.mul_le_mul ha1_I.2 ((Nat.div_le_self _ _).trans ha2_I.2)
    set g_m := Nat.gcd m_a m_b
    have hgm_pos : 1 ≤ g_m := Nat.gcd_pos_of_pos_left m_b hma_pos
    set f_a := m_a / g_m
    set f_b := m_b / g_m
    have hfa_eq : g_m * f_a = m_a := Nat.mul_div_cancel' (Nat.gcd_dvd_left m_a m_b)
    have hfb_eq : g_m * f_b = m_b := Nat.mul_div_cancel' (Nat.gcd_dvd_right m_a m_b)
    have hfa_pos : 1 ≤ f_a := Nat.div_pos (Nat.le_of_dvd hma_pos (Nat.gcd_dvd_left _ _)) hgm_pos
    have hcop_fab : Nat.Coprime f_a f_b := Nat.coprime_div_gcd_div_gcd hgm_pos
    have hLm_eq : Nat.lcm m_a m_b = f_a * m_b := by
      have h1 : Nat.lcm m_a m_b = m_a * m_b / g_m := Nat.lcm_eq_mul_div m_a m_b
      rw [h1, ← hfa_eq, mul_assoc, Nat.mul_div_cancel_left _ hgm_pos]
    set c_ab : ℝ := M_β ^ 4 * ((L_Q : ℝ) / ((D₁ * m_a : ℕ) : ℝ)) *
      ((L_Q : ℝ) / ((D₁ * m_b : ℕ) : ℝ))
    have hcab_nn : 0 ≤ c_ab := by dsimp [c_ab]; positivity
    have hper_ha : ∀ h_a ∈ Hset_fn pa.1 pa.2,
        (∑ h_b ∈ Hset_fn pb.1 pb.2,
          if h_b * (m_a : ℤ) = h_a * (m_b : ℤ) then c_ab else 0) ≤
        if (f_a : ℤ) ∣ h_a then c_ab else 0 := by
      intro h_a _
      by_cases hfa_dvd : (f_a : ℤ) ∣ h_a
      · rw [ite_eq_left hfa_dvd, ← Finset.sum_filter]
        have hcard_le1 : ((Hset_fn pb.1 pb.2).filter
            (fun h_b => h_b * (m_a : ℤ) = h_a * (m_b : ℤ))).card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro x hx y hy
          have h1 := (Finset.mem_filter.mp hx).2
          have h2 := (Finset.mem_filter.mp hy).2
          have hmZ : (m_a : ℤ) ≠ 0 := by exact_mod_cast (show m_a ≠ 0 by omega)
          exact mul_right_cancel₀ hmZ (h1.trans h2.symm)
        rw [Finset.sum_const, nsmul_eq_mul]
        calc (((Hset_fn pb.1 pb.2).filter
                (fun h_b => h_b * (m_a : ℤ) = h_a * (m_b : ℤ))).card : ℝ) * c_ab
            ≤ 1 * c_ab := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le1) hcab_nn
          _ = c_ab := one_mul c_ab
      · rw [ite_eq_right hfa_dvd]
        refine le_of_eq (Finset.sum_eq_zero fun h_b _ => ?_)
        refine ite_eq_right fun heq => hfa_dvd ?_
        have h1 : (h_b * (f_a : ℤ)) * (g_m : ℤ) = (h_a * (f_b : ℤ)) * (g_m : ℤ) := by
          have haZ : (m_a : ℤ) = (g_m : ℤ) * (f_a : ℤ) := by exact_mod_cast hfa_eq.symm
          have hbZ : (m_b : ℤ) = (g_m : ℤ) * (f_b : ℤ) := by exact_mod_cast hfb_eq.symm
          calc (h_b * (f_a : ℤ)) * (g_m : ℤ) = h_b * (m_a : ℤ) := by rw [haZ]; ring
            _ = h_a * (m_b : ℤ) := heq
            _ = (h_a * (f_b : ℤ)) * (g_m : ℤ) := by rw [hbZ]; ring
        have hgmZ : (g_m : ℤ) ≠ 0 := by exact_mod_cast (show g_m ≠ 0 by omega)
        have h2 : (f_a : ℤ) ∣ h_a * (f_b : ℤ) := ⟨h_b, by
          have := mul_right_cancel₀ hgmZ h1; linarith⟩
        exact (Nat.isCoprime_iff_coprime.mpr hcop_fab).dvd_of_dvd_mul_right h2
    set H_a := Hfn m_a
    have hcard_fa : f_a * ((Hset_fn pa.1 pa.2).filter (fun h_a => (f_a : ℤ) ∣ h_a)).card ≤
        2 * H_a := by
      set M_hf : ℕ := H_a / f_a
      let Hdiv := (Finset.Icc (-(M_hf : ℤ)) (M_hf : ℤ)).filter (fun k : ℤ => k ≠ 0)
      have hinj : ((Hset_fn pa.1 pa.2).filter (fun h_a => (f_a : ℤ) ∣ h_a)).card ≤ Hdiv.card := by
        refine Finset.card_le_card_of_injOn (fun h => h / (f_a : ℤ)) ?_ ?_
        · intro h hh_f
          dsimp only
          have hh_m := Finset.mem_filter.mp (Finset.mem_filter.mp hh_f).1
          have hdvd_fh : (f_a : ℤ) ∣ h := (Finset.mem_filter.mp hh_f).2
          have heq := (Int.mul_ediv_cancel' hdvd_fh).symm
          have hne : h / (f_a : ℤ) ≠ 0 := by
            intro h0; rw [h0, mul_zero] at heq; exact hh_m.2 heq
          have habs : (h / (f_a : ℤ)).natAbs ≤ M_hf := by
            dsimp only [M_hf]
            refine (Nat.le_div_iff_mul_le hfa_pos).mpr ?_
            have : h.natAbs = (h / (f_a : ℤ)).natAbs * f_a := by
              conv_lhs => rw [heq]; rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
            have hle : h.natAbs ≤ H_a := by
              have := Finset.mem_Icc.mp hh_m.1; dsimp [m_a, H_a] at *; omega
            omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hne⟩
          rcases Int.natAbs_eq (h / (f_a : ℤ)) with hq | hq <;> omega
        · intro h₁ hh₁ h₂ hh₂ heq
          dsimp only at heq
          rw [← Int.mul_ediv_cancel' (Finset.mem_filter.mp hh₁).2,
            ← Int.mul_ediv_cancel' (Finset.mem_filter.mp hh₂).2, heq]
      have hcard_Hdiv : Hdiv.card ≤ 2 * M_hf := by
        have hnn : (0 : ℤ) ≤ (M_hf : ℤ) := Nat.cast_nonneg M_hf
        have h0m : (0 : ℤ) ∈ Finset.Icc (-(M_hf : ℤ)) (M_hf : ℤ) :=
          Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hnn, hnn⟩
        have heq : Hdiv = (Finset.Icc (-(M_hf : ℤ)) (M_hf : ℤ)).erase 0 := by
          ext x; simp [Hdiv, and_comm]
        rw [heq, Finset.card_erase_of_mem h0m]; simp only [Int.card_Icc]; omega
      calc f_a * ((Hset_fn pa.1 pa.2).filter (fun h_a => (f_a : ℤ) ∣ h_a)).card
          ≤ f_a * Hdiv.card := Nat.mul_le_mul_left f_a hinj
        _ ≤ f_a * (2 * M_hf) := Nat.mul_le_mul_left f_a hcard_Hdiv
        _ = 2 * (f_a * (H_a / f_a)) := by dsimp [M_hf]; ring
        _ ≤ 2 * H_a := Nat.mul_le_mul_left 2 (Nat.mul_div_le H_a f_a)
    have hD1_R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
    have hLQ_R : (0 : ℝ) < (L_Q : ℝ) := by exact_mod_cast hLQ
    have hma_R : (0 : ℝ) < (m_a : ℝ) := by exact_mod_cast hma_pos
    have hmb_R : (0 : ℝ) < (m_b : ℝ) := by exact_mod_cast hmb_pos
    have hfa_R : (0 : ℝ) < (f_a : ℝ) := by exact_mod_cast hfa_pos
    have hH_le := hH_bd m_a (Finset.mem_Icc.mpr ⟨hma_pos, hma_le⟩)
    have hcard_fa_R : (((Hset_fn pa.1 pa.2).filter (fun h_a => (f_a : ℤ) ∣ h_a)).card : ℝ) ≤
        2 * (H_a : ℝ) / (f_a : ℝ) := by
      rw [le_div_iff₀ hfa_R]
      have : ((f_a * ((Hset_fn pa.1 pa.2).filter (fun h_a => (f_a : ℤ) ∣ h_a)).card : ℕ) : ℝ) ≤
          ((2 * H_a : ℕ) : ℝ) := by exact_mod_cast hcard_fa
      push_cast at this; linarith
    calc (∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
            if h_b * (m_a : ℤ) = h_a * (m_b : ℤ) then c_ab else 0)
        ≤ ∑ h_a ∈ Hset_fn pa.1 pa.2, if (f_a : ℤ) ∣ h_a then c_ab else 0 :=
          Finset.sum_le_sum hper_ha
      _ = (((Hset_fn pa.1 pa.2).filter (fun h_a => (f_a : ℤ) ∣ h_a)).card : ℝ) * c_ab := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (H_a : ℝ) / (f_a : ℝ)) * c_ab :=
          mul_le_mul_of_nonneg_right hcard_fa_R hcab_nn
      _ ≤ (2 * ((3 * (D₁ : ℝ) * (m_a : ℝ) / (L_Q : ℝ)) * X_scale) / (f_a : ℝ)) * c_ab := by
          apply mul_le_mul_of_nonneg_right _ hcab_nn
          exact div_le_div_of_nonneg_right (by linarith) hfa_R.le
      _ = 6 * M_β ^ 4 * X_scale * ((L_Q : ℝ) / (D₁ : ℝ)) *
            ((1 : ℝ) / (Nat.lcm m_a m_b : ℝ)) := by
          dsimp only [c_ab]
          rw [hLm_eq]
          push_cast
          field_simp [hD1_R.ne', hLQ_R.ne', hma_R.ne', hmb_R.ne', hfa_R.ne']
          ring
  let Q4 := (S₂ ×ˢ S₂) ×ˢ (S₂ ×ˢ S₂)
  have hmaps_Lm : ∀ q ∈ Q4,
      Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) ∈ Finset.Icc 1 (B ^ 4) := by
    intro q hq
    have hpa := (Finset.mem_product.mp hq).1
    have hpb := (Finset.mem_product.mp hq).2
    have ha1_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpa).1)).1
    have ha2_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpa).2)).1
    have hb1_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpb).1)).1
    have hb2_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpb).2)).1
    have hma_eq : mL_fn q.1.1 q.1.2 = q.1.1 * (q.1.2 / Nat.gcd q.1.1 q.1.2) := by
      dsimp [mL_fn]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have hmb_eq : mL_fn q.2.1 q.2.2 = q.2.1 * (q.2.2 / Nat.gcd q.2.1 q.2.2) := by
      dsimp [mL_fn]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have hma_pos : 1 ≤ mL_fn q.1.1 q.1.2 := by
      rw [hma_eq]
      exact Nat.mul_pos ha1_I.1 (Nat.div_pos (Nat.le_of_dvd ha2_I.1 (Nat.gcd_dvd_right _ _))
        (Nat.gcd_pos_of_pos_left _ ha1_I.1))
    have hmb_pos : 1 ≤ mL_fn q.2.1 q.2.2 := by
      rw [hmb_eq]
      exact Nat.mul_pos hb1_I.1 (Nat.div_pos (Nat.le_of_dvd hb2_I.1 (Nat.gcd_dvd_right _ _))
        (Nat.gcd_pos_of_pos_left _ hb1_I.1))
    have hma_le : mL_fn q.1.1 q.1.2 ≤ B ^ 2 := by
      rw [hma_eq, sq]; exact Nat.mul_le_mul ha1_I.2 ((Nat.div_le_self _ _).trans ha2_I.2)
    have hmb_le : mL_fn q.2.1 q.2.2 ≤ B ^ 2 := by
      rw [hmb_eq, sq]; exact Nat.mul_le_mul hb1_I.2 ((Nat.div_le_self _ _).trans hb2_I.2)
    have hLm_pos : 1 ≤ Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) := by
      have : Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) ≠ 0 :=
        Nat.lcm_ne_zero (by omega) (by omega)
      omega
    have hLm_dvd : Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) ∣
        mL_fn q.1.1 q.1.2 * mL_fn q.2.1 q.2.2 :=
      Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    have hLm_le : Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) ≤ B ^ 4 := by
      calc Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2)
          ≤ mL_fn q.1.1 q.1.2 * mL_fn q.2.1 q.2.2 :=
            Nat.le_of_dvd (Nat.mul_pos hma_pos hmb_pos) hLm_dvd
        _ ≤ B ^ 2 * B ^ 2 := Nat.mul_le_mul hma_le hmb_le
        _ = B ^ 4 := by ring
    exact Finset.mem_Icc.mpr ⟨hLm_pos, hLm_le⟩
  have hsum_Lm :
      (∑ q ∈ Q4, (1 : ℝ) / (Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) : ℝ)) ≤
      M_τ4 ^ 4 * (1 + Real.log ((B ^ 4 : ℕ) : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_Lm]
    have hper_L : ∀ L_m ∈ Finset.Icc 1 (B ^ 4),
        (∑ q ∈ Q4.filter (fun q => Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) = L_m),
          (1 : ℝ) / (Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) : ℝ)) ≤
        M_τ4 ^ 4 * ((1 : ℝ) / (L_m : ℝ)) := by
      intro L_m hLm
      have hLm_I := Finset.mem_Icc.mp hLm
      have hcongr_L : ∀ q ∈ Q4.filter (fun q => Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) = L_m),
          (1 : ℝ) / (Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) : ℝ) = (1 : ℝ) / (L_m : ℝ) := by
        intro q hq; rw [(Finset.mem_filter.mp hq).2]
      rw [Finset.sum_congr rfl hcongr_L, Finset.sum_const, nsmul_eq_mul]
      have hsub_div : Q4.filter (fun q => Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) = L_m) ⊆
          (L_m.divisors ×ˢ L_m.divisors) ×ˢ (L_m.divisors ×ˢ L_m.divisors) := by
        intro q hq
        have hLm_eq : Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) = L_m :=
          (Finset.mem_filter.mp hq).2
        have hma_L : mL_fn q.1.1 q.1.2 ∣ L_m := hLm_eq ▸ Nat.dvd_lcm_left _ _
        have hmb_L : mL_fn q.2.1 q.2.2 ∣ L_m := hLm_eq ▸ Nat.dvd_lcm_right _ _
        have hd_mL : ∀ a b : ℕ, a ∣ mL_fn a b ∧ b ∣ mL_fn a b := by
          intro a b
          refine ⟨?_, ?_⟩
          · dsimp only [mL_fn]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
            exact dvd_mul_right _ _
          · refine ⟨a / Nat.gcd a b, ?_⟩
            have h3 : Nat.gcd a b * (b / Nat.gcd a b) = b :=
              Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
            calc mL_fn a b = (Nat.gcd a b * (b / Nat.gcd a b)) * (a / Nat.gcd a b) := by
                  dsimp only [mL_fn]; ring
              _ = b * (a / Nat.gcd a b) := by rw [h3]
        have hLm0 : L_m ≠ 0 := by omega
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨(hd_mL q.1.1 q.1.2).1.trans hma_L, hLm0⟩,
             Nat.mem_divisors.mpr ⟨(hd_mL q.1.1 q.1.2).2.trans hma_L, hLm0⟩⟩,
           Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨(hd_mL q.2.1 q.2.2).1.trans hmb_L, hLm0⟩,
             Nat.mem_divisors.mpr ⟨(hd_mL q.2.1 q.2.2).2.trans hmb_L, hLm0⟩⟩⟩
      have hτ_Lm : (L_m.divisors.card : ℝ) ≤ M_τ4 :=
        hτ_bd L_m (Finset.mem_Icc.mpr ⟨hLm_I.1, hLm_I.2.trans (Nat.le_mul_of_pos_left _ hN)⟩)
      have hcard_le :
          ((Q4.filter (fun q => Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) = L_m)).card : ℝ) ≤
          M_τ4 ^ 4 := by
        have hnat := Finset.card_le_card hsub_div
        simp only [Finset.card_product] at hnat
        have hR1 : ((Q4.filter (fun q =>
            Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) = L_m)).card : ℝ) ≤
            (((L_m.divisors.card * L_m.divisors.card) *
              (L_m.divisors.card * L_m.divisors.card) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hR2 : (((L_m.divisors.card * L_m.divisors.card) *
            (L_m.divisors.card * L_m.divisors.card) : ℕ) : ℝ) =
            (L_m.divisors.card : ℝ) ^ 4 := by push_cast; ring
        exact (hR1.trans_eq hR2).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_Lm 4)
      exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    refine (Finset.sum_le_sum hper_L).trans ?_
    rw [← Finset.mul_sum]
    have hB4_pos : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B hB
    have hharm := SwitchSqrt.sum_inv_Icc_le_log_add_one (B ^ 4) hB4_pos
    exact mul_le_mul_of_nonneg_left (hharm.trans_eq (by ring)) (by positivity)
  rw [← Finset.sum_product']
  calc (∑ q ∈ Q4, ∑ h_a ∈ Hset_fn q.1.1 q.1.2, ∑ h_b ∈ Hset_fn q.2.1 q.2.2,
          if h_b * (mL_fn q.1.1 q.1.2 : ℤ) = h_a * (mL_fn q.2.1 q.2.2 : ℤ) then
            M_β ^ 4 * ((L_Q : ℝ) / ((D₁ * mL_fn q.1.1 q.1.2 : ℕ) : ℝ)) *
              ((L_Q : ℝ) / ((D₁ * mL_fn q.2.1 q.2.2 : ℕ) : ℝ))
          else 0)
      ≤ ∑ q ∈ Q4, 6 * M_β ^ 4 * X_scale * ((L_Q : ℝ) / (D₁ : ℝ)) *
          ((1 : ℝ) / (Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) : ℝ)) :=
        Finset.sum_le_sum (fun q hq =>
          hper_ab q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2)
    _ = (6 * M_β ^ 4 * X_scale * ((L_Q : ℝ) / (D₁ : ℝ))) *
          ∑ q ∈ Q4, (1 : ℝ) / (Nat.lcm (mL_fn q.1.1 q.1.2) (mL_fn q.2.1 q.2.2) : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (6 * M_β ^ 4 * X_scale * ((L_Q : ℝ) / (D₁ : ℝ))) *
          (M_τ4 ^ 4 * (1 + Real.log ((B ^ 4 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_Lm (by positivity)
    _ = 6 * M_β ^ 4 * M_τ4 ^ 4 * X_scale * ((L_Q : ℝ) / (D₁ : ℝ)) *
          (1 + Real.log ((B ^ 4 : ℕ) : ℝ)) := by ring

set_option maxHeartbeats 1600000 in
/-- Cauchy-Schwarz #2 over `d₁` for fixed `(r₁, s)` (`r₁ ∈ Ip_cop`, `s ∈ Sset`) combining
the zero-phase `lcm` bound and nonzero-phase squarefree factored Kloosterman bound. -/
lemma offdiag_coprime_rs_cs2_le
    {C_sm2 M_hat : ℝ} (hCsm2 : 0 < C_sm2) (hM_hat : 0 < M_hat)
    (hhat0 : ∀ ξ : ℝ, ‖SwitchSqrt.bumpHat ξ‖ ≤ M_hat)
    (hsm2 : ∀ (D₁ D_hi M_cop M₃ r₁ : ℕ) (s A : ℤ) (α₁ β₁ α₂ β₂ : ℝ),
      4 ≤ D₁ → D_hi ≤ 3 * D₁ → 1 ≤ M_cop → 1 ≤ M₃ → Squarefree M₃ →
      r₁.Prime → 6 * D₁ < r₁ → Nat.Coprime M₃ r₁ → s ≠ 0 → s.natAbs < r₁ →
      let Q := M₃ * r₁
      ‖∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) D_hi).filter
            (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ M_cop ∧
              IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)),
          SwitchSqrt.weightKernel α₁ β₁ ((d₁ : ℝ) / (D₁ : ℝ)) *
            star (SwitchSqrt.weightKernel α₂ β₂ ((d₁ : ℝ) / (D₁ : ℝ))) *
            SwitchSqrt.eC (((A : ℝ) *
              (zmodInvInt Q ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q : ℝ))‖ ≤
        C_sm2 * (M_cop.divisors.card : ℝ) *
          (1 + |α₁| + |β₁|) ^ 2 * (1 + |α₂| + |β₂|) ^ 2 *
          ((Q.divisors.card : ℝ) *
            Real.sqrt ((Nat.gcd A.natAbs Q : ℝ) * (Q : ℝ)) *
            (2 * Real.log (Q : ℝ) + 6)))
    {N R₁ R₂ L_Q D₁ B r₁ : ℕ} {S₂ : Finset ℕ} {Hfn : ℕ → ℕ}
    {β : ℕ → ℝ} {Q₀ M_β M_τ4 X_scale W_osc : ℝ} {s : ℤ}
    (hN : 1 ≤ N) (hD₁ : 4 ≤ D₁) (hB : 1 ≤ B) (h6D_R1 : 6 * D₁ < R₁) (hB_R1 : B < R₁)
    (hR : R₁ < R₂) (hLQ : 1 ≤ L_Q) (hX : 1 ≤ X_scale) (hWosc : 1 ≤ W_osc)
    (hMβ : 0 ≤ M_β) (hβ_bd : ∀ d₂ ∈ S₂, |β d₂| ≤ M_β)
    (hS₂_sub : S₂ ⊆ (Finset.Icc 1 B).filter (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N))
    (hMτ4 : 1 ≤ M_τ4)
    (hτ_bd : ∀ n ∈ Finset.Icc 1 (max R₂ (N * B ^ 4)), (n.divisors.card : ℝ) ≤ M_τ4)
    (hH_bd : ∀ m_L ∈ Finset.Icc 1 (B ^ 2),
      (Hfn m_L : ℝ) ≤ (3 * (D₁ : ℝ) * (m_L : ℝ) / (L_Q : ℝ)) * X_scale ∧
      2 * Hfn m_L * B ^ 2 < R₁)
    (hr₁_pr : r₁.Prime) (hr₁_lo : R₁ < r₁) (hr₁_hi : r₁ ≤ R₂) (hr₁_N : ¬ r₁ ∣ N)
    (hQ0_r1 : |Q₀ - (N : ℝ) / (r₁ : ℝ)| ≤ (L_Q : ℝ) * W_osc)
    (hs_ne : s ≠ 0) (hs_lt_R1 : s.natAbs < R₁) :
    let mL_fn (d₂ d₃ : ℕ) : ℕ := Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)
    let Hset_fn (d₂ d₃ : ℕ) : Finset ℤ :=
      (Finset.Icc (-(Hfn (mL_fn d₂ d₃) : ℤ)) (Hfn (mL_fn d₂ d₃) : ℤ)).filter (fun h : ℤ => h ≠ 0)
    let D1_prime := (Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s)).filter
      (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ N ∧ ((r₁ : ℤ) + s * (d₁ : ℤ)).toNat.Prime)
    ‖∑ d₁ ∈ D1_prime, ∑ pa ∈ S₂ ×ˢ S₂, ∑ h_a ∈ Hset_fn pa.1 pa.2,
      (let g := Nat.gcd pa.1 pa.2
       let d₂p := pa.1 / g
       let d₃p := pa.2 / g
       let m_L := mL_fn pa.1 pa.2
       let Q_a := d₃p * r₁
       let C_a : ℤ := - h_a * (N : ℤ) * (s / (g : ℤ)) * (zmodInvNat Q_a d₂p : ℤ)
       if ((g : ℤ) ∣ s) ∧ Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 ∧
           IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) then
         ((β pa.1 * β pa.2 : ℝ) : ℂ) *
           (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
           SwitchSqrt.weightKernel
             ((h_a : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
             ((h_a : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
             ((d₁ : ℝ) / (D₁ : ℝ)) *
           SwitchSqrt.eC (((C_a : ℝ) *
             (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))
       else 0)‖ ≤
    (5 * M_hat * M_β ^ 2 * M_τ4 ^ 2 * X_scale ^ 3 * W_osc ^ 2 *
      (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) *
      (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) * Real.sqrt ((L_Q : ℝ) / (D₁ : ℝ))) +
    (1100 * Real.sqrt C_sm2 * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
      (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) *
      (Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (s.natAbs : ℝ)) *
      (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))) := by
  intro mL_fn Hset_fn D1_prime
  have hD₁_1 : 1 ≤ D₁ := by omega
  let D_hi := offDiagD1Hi R₁ R₂ D₁ r₁ s
  have hDhi_le : D_hi ≤ 3 * D₁ := min_le_left _ _
  let D1_ext := (Finset.Icc (D₁ / 2 + 1) D_hi).filter (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ N)
  let tupleT (pa : ℕ × ℕ) (h_a : ℤ) (d₁ : ℕ) : ℂ :=
    let g := Nat.gcd pa.1 pa.2
    let d₂p := pa.1 / g
    let d₃p := pa.2 / g
    let m_L := mL_fn pa.1 pa.2
    let Q_a := d₃p * r₁
    let C_a : ℤ := - h_a * (N : ℤ) * (s / (g : ℤ)) * (zmodInvNat Q_a d₂p : ℤ)
    if ((g : ℤ) ∣ s) ∧ Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 ∧
        IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) then
      ((β pa.1 * β pa.2 : ℝ) : ℂ) *
        (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
        SwitchSqrt.weightKernel
          ((h_a : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
          ((h_a : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
          ((d₁ : ℝ) / (D₁ : ℝ)) *
        SwitchSqrt.eC (((C_a : ℝ) *
          (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))
    else 0
  let A_sum (d₁ : ℕ) : ℂ := ∑ pa ∈ S₂ ×ˢ S₂, ∑ h_a ∈ Hset_fn pa.1 pa.2, tupleT pa h_a d₁
  have hcard_ext : (D1_ext.card : ℝ) ≤ ((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ) := by
    have h1 : (D1_ext.card : ℝ) ≤ ((Finset.Icc (D₁ / 2 + 1) D_hi).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    exact h1.trans (offDiagD1Hi_card_le hr₁_lo hr₁_hi hs_ne)
  have hcard_pr : (D1_prime.card : ℝ) ≤ ((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ) := by
    have hsub : D1_prime ⊆ D1_ext := by
      intro d₁ hd₁
      have hf := Finset.mem_filter.mp hd₁
      exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1, hf.2.2.1⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : (D1_prime.card : ℝ) ≤ (D1_ext.card : ℝ)).trans
      hcard_ext
  -- Step 1: CS #2 inequality and expansion into tupleT * star tupleT on D1_ext:
  have hcs2_expand :
      ‖∑ d₁ ∈ D1_prime, A_sum d₁‖ ^ 2 ≤
      (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
        ∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
          ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
            ‖∑ d₁ ∈ D1_ext, tupleT pa h_a d₁ * star (tupleT pb h_b d₁)‖ := by
    have hsub : D1_prime ⊆ D1_ext := by
      intro d₁ hd₁
      have hf := Finset.mem_filter.mp hd₁
      exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1, hf.2.2.1⟩
    have h1 : ‖∑ d₁ ∈ D1_prime, A_sum d₁‖ ^ 2 ≤
        (D1_prime.card : ℝ) * ∑ d₁ ∈ D1_ext, ‖A_sum d₁‖ ^ 2 := by
      have htri : ‖∑ d₁ ∈ D1_prime, A_sum d₁‖ ≤ ∑ d₁ ∈ D1_prime, ‖A_sum d₁‖ := norm_sum_le _ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq D1_prime (fun _ => (1 : ℝ)) (fun d₁ => ‖A_sum d₁‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      calc ‖∑ d₁ ∈ D1_prime, A_sum d₁‖ ^ 2
          ≤ (∑ d₁ ∈ D1_prime, ‖A_sum d₁‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (D1_prime.card : ℝ) * ∑ d₁ ∈ D1_prime, ‖A_sum d₁‖ ^ 2 := hcs
        _ ≤ (D1_prime.card : ℝ) * ∑ d₁ ∈ D1_ext, ‖A_sum d₁‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
              (Nat.cast_nonneg _)
    have hexp_norm :
        (∑ d₁ ∈ D1_ext, ‖A_sum d₁‖ ^ 2) ≤
        ∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
          ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
            ‖∑ d₁ ∈ D1_ext, tupleT pa h_a d₁ * star (tupleT pb h_b d₁)‖ := by
      have hC_eq : (((∑ d₁ ∈ D1_ext, ‖A_sum d₁‖ ^ 2 : ℝ)) : ℂ) =
          ∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
            ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
              ∑ d₁ ∈ D1_ext, tupleT pa h_a d₁ * star (tupleT pb h_b d₁) := by
        rw [Complex.ofReal_sum]
        have hper_d : ∀ d₁ ∈ D1_ext, (((‖A_sum d₁‖ ^ 2 : ℝ)) : ℂ) =
            ∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
              ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
                tupleT pa h_a d₁ * star (tupleT pb h_b d₁) := by
          intro d₁ _
          have hmc : (((‖A_sum d₁‖ ^ 2 : ℝ)) : ℂ) = A_sum d₁ * star (A_sum d₁) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [hmc]
          dsimp only [A_sum]
          rw [star_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro pa _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro pb _
          rw [star_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro h_a _
          rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl hper_d, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro pa _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro pb _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h_a _
        rw [Finset.sum_comm]
      have hnn_sum : 0 ≤ ∑ d₁ ∈ D1_ext, ‖A_sum d₁‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnorm_eq : (∑ d₁ ∈ D1_ext, ‖A_sum d₁‖ ^ 2) =
          ‖(((∑ d₁ ∈ D1_ext, ‖A_sum d₁‖ ^ 2 : ℝ)) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn_sum]
      rw [hnorm_eq, hC_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun pa _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun pb _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h_a _ => ?_)
      exact norm_sum_le _ _
    exact h1.trans (mul_le_mul hcard_pr hexp_norm
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  -- Step 2: Pointwise bound on ‖∑ d₁ ∈ D1_ext, tupleT pa h_a d₁ * star (tupleT pb h_b d₁)‖
  -- splitting into zero-phase and nonzero-phase:
  let Φ (pa : ℕ × ℕ) (h_a : ℤ) : ℝ :=
    if (Nat.gcd pa.1 pa.2 : ℤ) ∣ s then
      M_β * ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
        Real.sqrt (((pa.2 / Nat.gcd pa.1 pa.2 : ℕ) : ℝ) *
          (Nat.gcd h_a.natAbs (pa.2 / Nat.gcd pa.1 pa.2) : ℝ) *
          (Nat.gcd s.natAbs (pa.2 / Nat.gcd pa.1 pa.2) : ℝ))
    else 0
  have hΦ_nn : ∀ pa h_a, 0 ≤ Φ pa h_a := by
    intro pa h_a; dsimp only [Φ]; split_ifs <;> positivity
  have hB4R2_1 : (1 : ℝ) ≤ ((B ^ 4 * R₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.one_le_pow 4 B hB) (show 1 ≤ R₂ by omega)
  have hlog_BR_nn : 0 ≤ Real.log ((B ^ 4 * R₂ : ℕ) : ℝ) := Real.log_nonneg hB4R2_1
  set K_kl : ℝ := 4802 * C_sm2 * M_β ^ 2 * M_τ4 ^ 2 * X_scale ^ 4 * W_osc ^ 4 *
    Real.sqrt (R₂ : ℝ) * (6 * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)))
  have hKkl_nn : 0 ≤ K_kl := by dsimp only [K_kl]; positivity
  have hpair_split : ∀ pa ∈ S₂ ×ˢ S₂, ∀ pb ∈ S₂ ×ˢ S₂,
      ∀ h_a ∈ Hset_fn pa.1 pa.2, ∀ h_b ∈ Hset_fn pb.1 pb.2,
      ‖∑ d₁ ∈ D1_ext, tupleT pa h_a d₁ * star (tupleT pb h_b d₁)‖ ≤
      (if h_b * (mL_fn pa.1 pa.2 : ℤ) = h_a * (mL_fn pb.1 pb.2 : ℤ) then
        (4 * M_hat ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ))) *
          (M_β ^ 4 * ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
            ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ)))
      else 0) +
      K_kl * (Φ pa h_a * Φ pb h_b) := by
    intro pa hpa pb hpb h_a hha h_b hhb
    have ha2_f := Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpa).1)
    have ha3_f := Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpa).2)
    have hb2_f := Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpb).1)
    have hb3_f := Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpb).2)
    have ha2_I := Finset.mem_Icc.mp ha2_f.1; have ha3_I := Finset.mem_Icc.mp ha3_f.1
    have hb2_I := Finset.mem_Icc.mp hb2_f.1; have hb3_I := Finset.mem_Icc.mp hb3_f.1
    have hβa : |β pa.1 * β pa.2| ≤ M_β ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hβ_bd pa.1 (Finset.mem_product.mp hpa).1)
        (hβ_bd pa.2 (Finset.mem_product.mp hpa).2) (abs_nonneg _) hMβ).trans_eq (by ring)
    have hβb : |β pb.1 * β pb.2| ≤ M_β ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (hβ_bd pb.1 (Finset.mem_product.mp hpb).1)
        (hβ_bd pb.2 (Finset.mem_product.mp hpb).2) (abs_nonneg _) hMβ).trans_eq (by ring)
    by_cases hzero : h_b * (mL_fn pa.1 pa.2 : ℤ) = h_a * (mL_fn pb.1 pb.2 : ℤ)
    · rw [ite_eq_left hzero]
      have hnn_second : 0 ≤ K_kl * (Φ pa h_a * Φ pb h_b) :=
        mul_nonneg hKkl_nn (mul_nonneg (hΦ_nn pa h_a) (hΦ_nn pb h_b))
      refine le_add_of_le_of_nonneg ?_ hnn_second
      have hper_d1 : ∀ d₁ ∈ D1_ext,
          ‖tupleT pa h_a d₁ * star (tupleT pb h_b d₁)‖ ≤
          (4 * M_hat ^ 2) * (M_β ^ 4 * ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
            ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ))) := by
        intro d₁ hd₁
        have hd_lo : D₁ / 2 + 1 ≤ d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
        rw [norm_mul, norm_star]
        have hta : ‖tupleT pa h_a d₁‖ ≤
            M_β ^ 2 * ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) * (2 * M_hat) := by
          dsimp only [tupleT]
          split_ifs
          · rw [norm_mul, norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (show 0 ≤ (L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ) by positivity)]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right hβa (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
              (norm_weightKernel_le_two_hat hhat0 hD₁_1 hd_lo _ _)
              (norm_nonneg _) (by positivity)
          · rw [norm_zero]; positivity
        have htb : ‖tupleT pb h_b d₁‖ ≤
            M_β ^ 2 * ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ)) * (2 * M_hat) := by
          dsimp only [tupleT]
          split_ifs
          · rw [norm_mul, norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (show 0 ≤ (L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ) by positivity)]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right hβb (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
              (norm_weightKernel_le_two_hat hhat0 hD₁_1 hd_lo _ _)
              (norm_nonneg _) (by positivity)
          · rw [norm_zero]; positivity
        exact (mul_le_mul hta htb (norm_nonneg _) (by positivity)).trans_eq (by ring)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_d1).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcard_ext (by positivity)).trans_eq (by ring)
    · rw [ite_eq_right hzero, zero_add]
      by_cases hgs_ab : ((Nat.gcd pa.1 pa.2 : ℤ) ∣ s) ∧ ((Nat.gcd pb.1 pb.2 : ℤ) ∣ s)
      · rcases hgs_ab with ⟨hga_s, hgb_s⟩
        dsimp only [Φ]
        rw [ite_eq_left hga_s, ite_eq_left hgb_s]
        set ga := Nat.gcd pa.1 pa.2; set d₂ap := pa.1 / ga; set d₃ap := pa.2 / ga
        set gb := Nat.gcd pb.1 pb.2; set d₂bp := pb.1 / gb; set d₃bp := pb.2 / gb
        have hga_pos : 1 ≤ ga := Nat.gcd_pos_of_pos_left pa.2 ha2_I.1
        have hgb_pos : 1 ≤ gb := Nat.gcd_pos_of_pos_left pb.2 hb2_I.1
        have hd3ap_pos : 1 ≤ d₃ap := Nat.div_pos (Nat.le_of_dvd ha3_I.1 (Nat.gcd_dvd_right _ _)) hga_pos
        have hd3bp_pos : 1 ≤ d₃bp := Nat.div_pos (Nat.le_of_dvd hb3_I.1 (Nat.gcd_dvd_right _ _)) hgb_pos
        have hd3ap_le : d₃ap ≤ B := (Nat.div_le_self _ _).trans ha3_I.2
        have hd3bp_le : d₃bp ≤ B := (Nat.div_le_self _ _).trans hb3_I.2
        have hd3ap_sq : Squarefree d₃ap :=
          ha3_f.2.2.1.squarefree_of_dvd ⟨ga, (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm.trans (mul_comm _ _)⟩
        have hd3bp_sq : Squarefree d₃bp :=
          hb3_f.2.2.1.squarefree_of_dvd ⟨gb, (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm.trans (mul_comm _ _)⟩
        set M₃ := Nat.lcm d₃ap d₃bp
        set Q := M₃ * r₁
        set Q_a := d₃ap * r₁; set Q_b := d₃bp * r₁
        set u_a := M₃ / d₃ap; set u_b := M₃ / d₃bp
        set C_a : ℤ := - h_a * (N : ℤ) * (s / (ga : ℤ)) * (zmodInvNat Q_a d₂ap : ℤ)
        set C_b : ℤ := - h_b * (N : ℤ) * (s / (gb : ℤ)) * (zmodInvNat Q_b d₂bp : ℤ)
        set A_ab : ℤ := (u_a : ℤ) * C_a - (u_b : ℤ) * C_b
        obtain ⟨hM3_pos, hM3_le, hM3_sq, hM3_r1⟩ :=
          offdiag_lcm_props hd3ap_pos hd3bp_pos hd3ap_le hd3bp_le hd3ap_sq hd3bp_sq
            hr₁_pr (lt_trans hB_R1 hr₁_lo)
        set α_a : ℝ := (h_a : ℝ) * (L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)
        set β_a : ℝ := (h_a : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)
        set α_b : ℝ := (h_b : ℝ) * (L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ)
        set β_b : ℝ := (h_b : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ)
        set M_cop := N * pa.1 * pa.2 * pb.1 * pb.2
        have hMcop_pos : 1 ≤ M_cop :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN ha2_I.1) ha3_I.1) hb2_I.1) hb3_I.1
        -- Rewrite ∑ d₁ ∈ D1_ext, tupleT * star tupleT into scalar * Kloosterman sum:
        have hsum_d1_eq :
            (∑ d₁ ∈ D1_ext, tupleT pa h_a d₁ * star (tupleT pb h_b d₁)) =
            (((β pa.1 * β pa.2 * (β pb.1 * β pb.2) *
              ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
              ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ)) : ℝ)) : ℂ) *
            ∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) D_hi).filter
                (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ M_cop ∧
                  IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)),
              SwitchSqrt.weightKernel α_a β_a ((d₁ : ℝ) / (D₁ : ℝ)) *
                star (SwitchSqrt.weightKernel α_b β_b ((d₁ : ℝ) / (D₁ : ℝ))) *
                SwitchSqrt.eC (((A_ab : ℝ) *
                  (zmodInvInt Q ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q : ℝ)) := by
          have h1 : (∑ d₁ ∈ D1_ext, tupleT pa h_a d₁ * star (tupleT pb h_b d₁)) =
              ∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) D_hi).filter
                  (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ M_cop),
                (((β pa.1 * β pa.2 * (β pb.1 * β pb.2) *
                  ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                  ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ)) : ℝ)) : ℂ) *
                (SwitchSqrt.weightKernel α_a β_a ((d₁ : ℝ) / (D₁ : ℝ)) *
                  star (SwitchSqrt.weightKernel α_b β_b ((d₁ : ℝ) / (D₁ : ℝ))) *
                  (if IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q) then
                    SwitchSqrt.eC (((A_ab : ℝ) *
                      (zmodInvInt Q ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q : ℝ))
                  else 0)) := by
            have hsub_M : (Finset.Icc (D₁ / 2 + 1) D_hi).filter
                (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ M_cop) =
                D1_ext.filter (fun d₁ : ℕ => Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 ∧
                  Nat.Coprime d₁ pb.1 ∧ Nat.Coprime d₁ pb.2) := by
              ext d₁
              simp only [D1_ext, M_cop, Finset.mem_filter, Nat.coprime_mul_iff_right]
              tauto
            rw [hsub_M, Finset.sum_filter (s := D1_ext)]
            apply Finset.sum_congr rfl; intro d₁ _
            by_cases hcop4 : Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 ∧
                Nat.Coprime d₁ pb.1 ∧ Nat.Coprime d₁ pb.2
            · rw [ite_eq_left hcop4]
              rcases hcop4 with ⟨hc1, hc2, hc3, hc4⟩
              have hphase := pair_kloosterman_lcm_phase_eq hd3ap_pos hd3bp_pos hr₁_pr.one_le
                C_a C_b ((r₁ : ℤ) + s * (d₁ : ℤ))
              dsimp only at hphase
              dsimp only [tupleT]
              have hca : ((ga : ℤ) ∣ s) ∧ d₁.Coprime pa.1 ∧ d₁.Coprime pa.2 ∧
                  IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) ↔
                  IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) := by tauto
              have hcb : ((gb : ℤ) ∣ s) ∧ d₁.Coprime pb.1 ∧ d₁.Coprime pb.2 ∧
                  IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_b) ↔
                  IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_b) := by tauto
              rw [if_congr hca rfl rfl, if_congr hcb rfl rfl]
              by_cases hua : IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) <;>
                by_cases hub : IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_b)
              · rw [ite_eq_left hua, ite_eq_left hub] at hphase ⊢
                rw [star_mul', star_mul', star_mul', Complex.star_def,
                  Complex.conj_ofReal, Complex.conj_ofReal]
                change _ * _ * SwitchSqrt.weightKernel α_a β_a ((d₁ : ℝ) / (D₁ : ℝ)) * _ *
                  (_ * _ * star (SwitchSqrt.weightKernel α_b β_b ((d₁ : ℝ) / (D₁ : ℝ))) *
                    star (SwitchSqrt.eC (((C_b : ℝ) *
                      (zmodInvInt Q_b ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_b : ℝ)))) = _
                have hrearrange_eC :
                    (((β pa.1 * β pa.2 : ℝ) : ℂ) *
                      (((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ) : ℝ) : ℂ) *
                      SwitchSqrt.weightKernel α_a β_a ((d₁ : ℝ) / (D₁ : ℝ)) *
                      SwitchSqrt.eC (((C_a : ℝ) *
                        (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))) *
                    ((((β pb.1 * β pb.2 : ℝ) : ℂ) *
                      (((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ) : ℝ) : ℂ) *
                      star (SwitchSqrt.weightKernel α_b β_b ((d₁ : ℝ) / (D₁ : ℝ)))) *
                      star (SwitchSqrt.eC (((C_b : ℝ) *
                        (zmodInvInt Q_b ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_b : ℝ)))) =
                    (((β pa.1 * β pa.2 * (β pb.1 * β pb.2) *
                      ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                      ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ)) : ℝ)) : ℂ) *
                    (SwitchSqrt.weightKernel α_a β_a ((d₁ : ℝ) / (D₁ : ℝ)) *
                      star (SwitchSqrt.weightKernel α_b β_b ((d₁ : ℝ) / (D₁ : ℝ))) *
                      (SwitchSqrt.eC (((C_a : ℝ) *
                        (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ)) *
                       star (SwitchSqrt.eC (((C_b : ℝ) *
                        (zmodInvInt Q_b ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_b : ℝ))))) := by
                  push_cast
                  generalize SwitchSqrt.weightKernel α_a β_a ((d₁ : ℝ) / (D₁ : ℝ)) = W1
                  generalize star (SwitchSqrt.weightKernel α_b β_b ((d₁ : ℝ) / (D₁ : ℝ))) = W2
                  generalize SwitchSqrt.eC (((C_a : ℝ) *
                    (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ)) = E1
                  generalize star (SwitchSqrt.eC (((C_b : ℝ) *
                    (zmodInvInt Q_b ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_b : ℝ))) = E2
                  ring
                rw [hrearrange_eC, hphase]; rfl
              · rw [ite_eq_left hua, ite_eq_right hub] at hphase ⊢
                rw [star_zero, mul_zero] at hphase ⊢
                rw [← hphase, mul_zero, mul_zero]
              · rw [ite_eq_right hua, zero_mul] at hphase ⊢
                rw [← hphase, mul_zero, mul_zero]
              · rw [ite_eq_right hua, zero_mul] at hphase ⊢
                rw [← hphase, mul_zero, mul_zero]
            · rw [ite_eq_right hcop4]
              dsimp only [tupleT]
              by_cases h1a : d₁.Coprime pa.1 ∧ d₁.Coprime pa.2
              · have hnotb : ¬ ((gb : ℤ) ∣ s ∧ d₁.Coprime pb.1 ∧ d₁.Coprime pb.2 ∧
                    IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_b)) :=
                  fun h => hcop4 ⟨h1a.1, h1a.2, h.2.1, h.2.2.1⟩
                rw [ite_eq_right hnotb, star_zero, mul_zero]
              · have hnota : ¬ ((ga : ℤ) ∣ s ∧ d₁.Coprime pa.1 ∧ d₁.Coprime pa.2 ∧
                    IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a)) :=
                  fun h => h1a ⟨h.2.1, h.2.2.1⟩
                rw [ite_eq_right hnota, zero_mul]
          rw [h1, ← Finset.mul_sum]
          refine congrArg₂ (· * ·) rfl ?_
          have hset : ((Finset.Icc (D₁ / 2 + 1) D_hi).filter
              (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ M_cop)).filter
              (fun d₁ : ℕ => IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)) =
              (Finset.Icc (D₁ / 2 + 1) D_hi).filter
                (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ M_cop ∧
                  IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)) := by
            ext d₁; simp only [Finset.mem_filter]; tauto
          symm
          rw [← hset, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro d₁ _
          by_cases huQ : IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)
          · rw [ite_eq_left huQ, ite_eq_left huQ]
          · rw [ite_eq_right huQ, ite_eq_right huQ, mul_zero]
        rw [hsum_d1_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (show 0 ≤ (L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ) by positivity),
          abs_of_nonneg (show 0 ≤ (L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ) by positivity)]
        -- Apply smooth_d1_pair_kloosterman_Icc_le and factored GCD bound:
        have hkl := hsm2 D₁ D_hi M_cop M₃ r₁ s A_ab α_a β_a α_b β_b
          hD₁ hDhi_le hMcop_pos hM3_pos hM3_sq hr₁_pr (lt_trans h6D_R1 hr₁_lo) hM3_r1
          hs_ne (lt_trans hs_lt_R1 hr₁_lo)
        dsimp only at hkl
        have hma_eq : mL_fn pa.1 pa.2 = pa.1 * d₃ap := by
          dsimp [mL_fn, ga, d₃ap]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
        have hmb_eq : mL_fn pb.1 pb.2 = pb.1 * d₃bp := by
          dsimp [mL_fn, gb, d₃bp]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
        have hma_pos : 1 ≤ mL_fn pa.1 pa.2 := by rw [hma_eq]; exact Nat.mul_pos ha2_I.1 hd3ap_pos
        have hmb_pos : 1 ≤ mL_fn pb.1 pb.2 := by rw [hmb_eq]; exact Nat.mul_pos hb2_I.1 hd3bp_pos
        have hma_le : mL_fn pa.1 pa.2 ≤ B ^ 2 := by
          rw [hma_eq, sq]; exact Nat.mul_le_mul ha2_I.2 hd3ap_le
        have hmb_le : mL_fn pb.1 pb.2 ≤ B ^ 2 := by
          rw [hmb_eq, sq]; exact Nat.mul_le_mul hb2_I.2 hd3bp_le
        have hHa_prop := hH_bd (mL_fn pa.1 pa.2) (Finset.mem_Icc.mpr ⟨hma_pos, hma_le⟩)
        have hHb_prop := hH_bd (mL_fn pb.1 pb.2) (Finset.mem_Icc.mpr ⟨hmb_pos, hmb_le⟩)
        have hha_abs : h_a.natAbs ≤ Hfn (mL_fn pa.1 pa.2) := by
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hha).1; omega
        have hhb_abs : h_b.natAbs ≤ Hfn (mL_fn pb.1 pb.2) := by
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hhb).1; omega
        have hosc_a : (1 + |α_a| + |β_a|) ^ 2 ≤ 49 * X_scale ^ 2 * W_osc ^ 2 :=
          one_add_abs_alpha_beta_sq_le hD₁_1 hma_pos hLQ hX hWosc
            ((by exact_mod_cast hha_abs : (h_a.natAbs : ℝ) ≤ _).trans hHa_prop.1) hQ0_r1
        have hosc_b : (1 + |α_b| + |β_b|) ^ 2 ≤ 49 * X_scale ^ 2 * W_osc ^ 2 :=
          one_add_abs_alpha_beta_sq_le hD₁_1 hmb_pos hLQ hX hWosc
            ((by exact_mod_cast hhb_abs : (h_b.natAbs : ℝ) ≤ _).trans hHb_prop.1) hQ0_r1
        have hτ_Mcop : (M_cop.divisors.card : ℝ) ≤ M_τ4 := by
          have hMcop_le : M_cop ≤ N * B ^ 4 := by
            dsimp only [M_cop]
            calc N * pa.1 * pa.2 * pb.1 * pb.2 = N * ((pa.1 * pa.2) * (pb.1 * pb.2)) := by ring
              _ ≤ N * ((B * B) * (B * B)) :=
                Nat.mul_le_mul_left N
                  (Nat.mul_le_mul (Nat.mul_le_mul ha2_I.2 ha3_I.2) (Nat.mul_le_mul hb2_I.2 hb3_I.2))
              _ = N * B ^ 4 := by ring
          exact hτ_bd M_cop (Finset.mem_Icc.mpr ⟨hMcop_pos, hMcop_le.trans (le_max_right _ _)⟩)
        have hdiv_Q : ((M₃ * r₁).divisors.card : ℝ) ≤ 2 * M_τ4 := by
          have h1 := ExceptionalModuli.divisors_card_mul_le M₃ r₁
          have h2 : r₁.divisors.card = 2 := by
            rw [hr₁_pr.divisors, Finset.card_pair hr₁_pr.ne_one.symm]
          rw [h2] at h1
          have hτ_M3 : (M₃.divisors.card : ℝ) ≤ M_τ4 := by
            have hM3_NB : M₃ ≤ N * B ^ 4 := by
              calc M₃ ≤ B ^ 2 := hM3_le
                _ = 1 * (B ^ 2 * 1) := by ring
                _ ≤ 1 * (B ^ 2 * B ^ 2) :=
                  Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left _ (Nat.one_le_pow 2 B hB))
                _ ≤ N * (B ^ 2 * B ^ 2) := Nat.mul_le_mul_right _ hN
                _ = N * B ^ 4 := by ring
            exact hτ_bd M₃ (Finset.mem_Icc.mpr ⟨hM3_pos, hM3_NB.trans (le_max_right _ _)⟩)
          have h1R : (((M₃ * r₁).divisors.card : ℕ) : ℝ) ≤ 2 * (M₃.divisors.card : ℝ) := by
            have : (M₃ * r₁).divisors.card ≤ 2 * M₃.divisors.card := by omega
            exact_mod_cast this
          linarith
        have hlog_Q : 2 * Real.log ((M₃ * r₁ : ℕ) : ℝ) + 6 ≤
            6 * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) := by
          have hQ_le : M₃ * r₁ ≤ B ^ 4 * R₂ := by
            have hB24 : B ^ 2 ≤ B ^ 4 := by
              calc B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
                _ ≤ B ^ 2 * B ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 B hB)
                _ = B ^ 4 := by ring
            exact Nat.mul_le_mul (hM3_le.trans hB24) hr₁_hi
          have hl : Real.log ((M₃ * r₁ : ℕ) : ℝ) ≤ Real.log ((B ^ 4 * R₂ : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast Nat.mul_pos hM3_pos hr₁_pr.pos)
              (by exact_mod_cast hQ_le)
          linarith
        have hdiff_lt_r1 :
            (h_b * (mL_fn pa.1 pa.2 : ℤ) - h_a * (mL_fn pb.1 pb.2 : ℤ)).natAbs < r₁ := by
          have htri := Int.natAbs_sub_le (h_b * (mL_fn pa.1 pa.2 : ℤ))
            (h_a * (mL_fn pb.1 pb.2 : ℤ))
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at htri
          have h1 : h_b.natAbs * mL_fn pa.1 pa.2 ≤ Hfn (mL_fn pb.1 pb.2) * B ^ 2 :=
            Nat.mul_le_mul hhb_abs hma_le
          have h2' : h_a.natAbs * mL_fn pb.1 pb.2 ≤ Hfn (mL_fn pa.1 pa.2) * B ^ 2 :=
            Nat.mul_le_mul hha_abs hmb_le
          have hHa_lt := hHa_prop.2
          have hHb_lt := hHb_prop.2
          rw [mul_assoc] at hHa_lt hHb_lt
          omega
        have hgcd_fac := offdiag_r1_coprime_and_factored_gcd
          ha2_I.1 ha3_I.1 hb2_I.1 hb3_I.1 ha2_I.2 ha3_I.2 hb2_I.2 hb3_I.2
          ha3_f.2.2.1 hb3_f.2.2.1 ha3_f.2.2.2 hb3_f.2.2.2
          hr₁_pr (lt_trans hB_R1 hr₁_lo) hr₁_N hs_ne (lt_trans hs_lt_R1 hr₁_lo)
          hga_s hgb_s hzero hdiff_lt_r1
        dsimp only at hgcd_fac
        have hsqrt_Q :
            Real.sqrt ((Nat.gcd A_ab.natAbs (M₃ * r₁) : ℝ) * ((M₃ * r₁ : ℕ) : ℝ)) ≤
            Real.sqrt ((d₃ap : ℝ) * (Nat.gcd h_a.natAbs d₃ap : ℝ) * (Nat.gcd s.natAbs d₃ap : ℝ)) *
            Real.sqrt ((d₃bp : ℝ) * (Nat.gcd h_b.natAbs d₃bp : ℝ) * (Nat.gcd s.natAbs d₃bp : ℝ)) *
            Real.sqrt (R₂ : ℝ) := by
          have hle_R2 :
              (Nat.gcd A_ab.natAbs (M₃ * r₁) : ℝ) * ((M₃ * r₁ : ℕ) : ℝ) ≤
              (((d₃ap : ℝ) * (Nat.gcd h_a.natAbs d₃ap : ℝ) * (Nat.gcd s.natAbs d₃ap : ℝ)) *
               ((d₃bp : ℝ) * (Nat.gcd h_b.natAbs d₃bp : ℝ) * (Nat.gcd s.natAbs d₃bp : ℝ))) *
              (R₂ : ℝ) := by
            have h1 : (Nat.gcd A_ab.natAbs (M₃ * r₁) * (M₃ * r₁)) ≤
                (d₃ap * Nat.gcd h_a.natAbs d₃ap * Nat.gcd s.natAbs d₃ap) *
                (d₃bp * Nat.gcd h_b.natAbs d₃bp * Nat.gcd s.natAbs d₃bp) * R₂ :=
              hgcd_fac.trans (Nat.mul_le_mul_left _ hr₁_hi)
            have h1R : ((Nat.gcd A_ab.natAbs (M₃ * r₁) * (M₃ * r₁) : ℕ) : ℝ) ≤
                (((d₃ap * Nat.gcd h_a.natAbs d₃ap * Nat.gcd s.natAbs d₃ap) *
                  (d₃bp * Nat.gcd h_b.natAbs d₃bp * Nat.gcd s.natAbs d₃bp) * R₂ : ℕ) : ℝ) :=
              Nat.cast_le.mpr h1
            push_cast at h1R ⊢
            linarith
          refine (Real.sqrt_le_sqrt hle_R2).trans_eq ?_
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        have hkl_le :
            ‖∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) D_hi).filter
                (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ M_cop ∧
                  IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)),
              SwitchSqrt.weightKernel α_a β_a ((d₁ : ℝ) / (D₁ : ℝ)) *
                star (SwitchSqrt.weightKernel α_b β_b ((d₁ : ℝ) / (D₁ : ℝ))) *
                SwitchSqrt.eC (((A_ab : ℝ) *
                  (zmodInvInt Q ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q : ℝ))‖ ≤
            (4802 * C_sm2 * M_τ4 ^ 2 * X_scale ^ 4 * W_osc ^ 4 * Real.sqrt (R₂ : ℝ) *
              (6 * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)))) *
            (Real.sqrt ((d₃ap : ℝ) * (Nat.gcd h_a.natAbs d₃ap : ℝ) * (Nat.gcd s.natAbs d₃ap : ℝ)) *
             Real.sqrt ((d₃bp : ℝ) * (Nat.gcd h_b.natAbs d₃bp : ℝ) * (Nat.gcd s.natAbs d₃bp : ℝ))) := by
          have hL1 : C_sm2 * (M_cop.divisors.card : ℝ) *
              (1 + |α_a| + |β_a|) ^ 2 * (1 + |α_b| + |β_b|) ^ 2 ≤
              C_sm2 * M_τ4 * (49 * X_scale ^ 2 * W_osc ^ 2) * (49 * X_scale ^ 2 * W_osc ^ 2) := by
            have ha1 := mul_le_mul (mul_le_mul_of_nonneg_left hτ_Mcop hCsm2.le) hosc_a
              (sq_nonneg _) (by positivity)
            exact mul_le_mul ha1 hosc_b (sq_nonneg _) (by positivity)
          have hR1 : (((M₃ * r₁).divisors.card : ℝ) *
              Real.sqrt ((Nat.gcd A_ab.natAbs (M₃ * r₁) : ℝ) * ((M₃ * r₁ : ℕ) : ℝ)) *
              (2 * Real.log ((M₃ * r₁ : ℕ) : ℝ) + 6)) ≤
              (2 * M_τ4) *
              (Real.sqrt ((d₃ap : ℝ) * (Nat.gcd h_a.natAbs d₃ap : ℝ) * (Nat.gcd s.natAbs d₃ap : ℝ)) *
               Real.sqrt ((d₃bp : ℝ) * (Nat.gcd h_b.natAbs d₃bp : ℝ) * (Nat.gcd s.natAbs d₃bp : ℝ)) *
               Real.sqrt (R₂ : ℝ)) *
              (6 * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ))) := by
            apply mul_le_mul (mul_le_mul hdiv_Q hsqrt_Q (Real.sqrt_nonneg _) (by positivity)) hlog_Q
            · have : 0 ≤ Real.log ((M₃ * r₁ : ℕ) : ℝ) :=
                Real.log_nonneg (by exact_mod_cast Nat.mul_pos hM3_pos hr₁_pr.pos)
              linarith
            · positivity
          have hR_nn : 0 ≤ (((M₃ * r₁).divisors.card : ℝ) *
              Real.sqrt ((Nat.gcd A_ab.natAbs (M₃ * r₁) : ℝ) * ((M₃ * r₁ : ℕ) : ℝ)) *
              (2 * Real.log ((M₃ * r₁ : ℕ) : ℝ) + 6)) := by
            have : 0 ≤ Real.log ((M₃ * r₁ : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast Nat.mul_pos hM3_pos hr₁_pr.pos)
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (by linarith)
          exact hkl.trans ((mul_le_mul hL1 hR1 hR_nn (by positivity)).trans_eq (by ring))
        have hβ_ab : |β pa.1 * β pa.2| * |β pb.1 * β pb.2| ≤ M_β ^ 4 :=
          (mul_le_mul hβa hβb (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
        have hsc_le : |β pa.1 * β pa.2| * |β pb.1 * β pb.2| *
            ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
            ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ)) ≤
            M_β ^ 4 * ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
            ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hβ_ab (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        exact (mul_le_mul hsc_le hkl_le (norm_nonneg _) (by positivity)).trans_eq
          (by dsimp only [K_kl]; ring)
      · have hsum0 : (∑ d₁ ∈ D1_ext, tupleT pa h_a d₁ * star (tupleT pb h_b d₁)) = 0 := by
          apply Finset.sum_eq_zero; intro d₁ _
          dsimp only [tupleT]
          by_cases hga : (Nat.gcd pa.1 pa.2 : ℤ) ∣ s
          · have hgb : ¬ ((Nat.gcd pb.1 pb.2 : ℤ) ∣ s) := fun hb => hgs_ab ⟨hga, hb⟩
            have hnb : ¬ (((Nat.gcd pb.1 pb.2 : ℤ) ∣ s) ∧ d₁.Coprime pb.1 ∧ d₁.Coprime pb.2 ∧
                IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod ((pb.2 / Nat.gcd pb.1 pb.2) * r₁))) :=
              fun h => hgb h.1
            rw [ite_eq_right hnb, star_zero, mul_zero]
          · have hna : ¬ (((Nat.gcd pa.1 pa.2 : ℤ) ∣ s) ∧ d₁.Coprime pa.1 ∧ d₁.Coprime pa.2 ∧
                IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod ((pa.2 / Nat.gcd pa.1 pa.2) * r₁))) :=
              fun h => hga h.1
            rw [ite_eq_right hna, zero_mul]
        rw [hsum0, norm_zero]
        exact mul_nonneg hKkl_nn (mul_nonneg (hΦ_nn pa h_a) (hΦ_nn pb h_b))
  -- Step 3: Sum hpair_split over all (pa, pb, h_a, h_b) and take Real.sqrt:
  have hsum_zero := offdiag_zero_phase_pair_sum_le hN hD₁_1 hLQ hB hX hMβ hMτ4 hS₂_sub
    (fun n hn => hτ_bd n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans (le_max_right _ _)⟩))
    (fun m hm => (hH_bd m hm).1)
  have hsum_Φ :
      (∑ pa ∈ S₂ ×ˢ S₂, ∑ h_a ∈ Hset_fn pa.1 pa.2, Φ pa h_a) ≤
      6 * M_β * M_τ4 ^ 2 * X_scale * (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) := by
    have hfilt_eq :
        (∑ pa ∈ S₂ ×ˢ S₂, ∑ h_a ∈ Hset_fn pa.1 pa.2, Φ pa h_a) =
        ∑ pa ∈ (S₂ ×ˢ S₂).filter (fun p => (Nat.gcd p.1 p.2 : ℤ) ∣ s),
          ∑ h_a ∈ Hset_fn pa.1 pa.2,
            M_β * ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
              Real.sqrt (((pa.2 / Nat.gcd pa.1 pa.2 : ℕ) : ℝ) *
                (Nat.gcd h_a.natAbs (pa.2 / Nat.gcd pa.1 pa.2) : ℝ) *
                (Nat.gcd s.natAbs (pa.2 / Nat.gcd pa.1 pa.2) : ℝ)) := by
      rw [Finset.sum_filter (s := S₂ ×ˢ S₂)]
      apply Finset.sum_congr rfl; intro pa _
      by_cases hgs : (Nat.gcd pa.1 pa.2 : ℤ) ∣ s
      · rw [ite_eq_left hgs]
        apply Finset.sum_congr rfl; intro h_a _; dsimp only [Φ]; rw [ite_eq_left hgs]
      · rw [ite_eq_right hgs]
        apply Finset.sum_eq_zero; intro h_a _; dsimp only [Φ]; rw [ite_eq_right hgs]
    rw [hfilt_eq]
    exact offdiag_factored_tuple_sum_le hN hD₁_1 hLQ hB (by omega) hs_ne (by omega)
      hX hMβ hMτ4 hS₂_sub hτ_bd (fun m hm => (hH_bd m hm).1)
  have hsum_Φ_sq :
      (∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
        ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2, K_kl * (Φ pa h_a * Φ pb h_b)) ≤
      K_kl * (6 * M_β * M_τ4 ^ 2 * X_scale * (B : ℝ) ^ 2 * Real.sqrt (B : ℝ)) ^ 2 := by
    have hfac :
        (∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
          ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2, K_kl * (Φ pa h_a * Φ pb h_b)) =
        K_kl * (∑ pa ∈ S₂ ×ˢ S₂, ∑ h_a ∈ Hset_fn pa.1 pa.2, Φ pa h_a) ^ 2 := by
      symm
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro pa _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro pb _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro h_a _
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hfac]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀
        (Finset.sum_nonneg fun pa _ => Finset.sum_nonneg fun h_a _ => hΦ_nn pa h_a) hsum_Φ 2)
      hKkl_nn
  set Z_term : ℝ := (5 * M_hat * M_β ^ 2 * M_τ4 ^ 2 * X_scale ^ 3 * W_osc ^ 2 *
    (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) *
    (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) * Real.sqrt ((L_Q : ℝ) / (D₁ : ℝ)))
  set NZ_term : ℝ := (1100 * Real.sqrt C_sm2 * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
    (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) *
    (Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (s.natAbs : ℝ)) *
    (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ)))
  have hZ_nn : 0 ≤ Z_term := by dsimp only [Z_term]; positivity
  have hNZ_nn : 0 ≤ NZ_term := by dsimp only [NZ_term]; positivity
  have hsq_le : ‖∑ d₁ ∈ D1_prime, A_sum d₁‖ ^ 2 ≤ (Z_term + NZ_term) ^ 2 := by
    have hlog_B4_le : 1 + Real.log ((B ^ 4 : ℕ) : ℝ) ≤
        (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 := by
      have hl1 : Real.log ((B ^ 4 : ℕ) : ℝ) ≤ Real.log ((B ^ 4 * R₂ : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast Nat.one_le_pow 4 B hB)
          (by exact_mod_cast Nat.le_mul_of_pos_right (B ^ 4) (show 0 < R₂ by omega))
      nlinarith
    have h1_le_X5 : 1 ≤ X_scale ^ 5 * W_osc ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX) (one_le_pow₀ hWosc)
    have hzero_total :
        (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
          (∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
            ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
              if h_b * (mL_fn pa.1 pa.2 : ℤ) = h_a * (mL_fn pb.1 pb.2 : ℤ) then
                (4 * M_hat ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ))) *
                  (M_β ^ 4 * ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                    ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ)))
              else 0) ≤ Z_term ^ 2 := by
      have hpull :
          (∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
            ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
              if h_b * (mL_fn pa.1 pa.2 : ℤ) = h_a * (mL_fn pb.1 pb.2 : ℤ) then
                (4 * M_hat ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ))) *
                  (M_β ^ 4 * ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                    ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ)))
              else 0) ≤
          (4 * M_hat ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ))) *
            (6 * M_β ^ 4 * M_τ4 ^ 4 * X_scale * ((L_Q : ℝ) / (D₁ : ℝ)) *
              (1 + Real.log ((B ^ 4 : ℕ) : ℝ))) := by
        have hpull_eq :
            (∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
              ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
                if h_b * (mL_fn pa.1 pa.2 : ℤ) = h_a * (mL_fn pb.1 pb.2 : ℤ) then
                  (4 * M_hat ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ))) *
                    (M_β ^ 4 * ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                      ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ)))
                else 0) =
            (4 * M_hat ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ))) *
              (∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
                ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
                  if h_b * (mL_fn pa.1 pa.2 : ℤ) = h_a * (mL_fn pb.1 pb.2 : ℤ) then
                    M_β ^ 4 * ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                      ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ))
                  else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro pa _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro pb _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro h_a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro h_b _
          split_ifs <;> ring
        rw [hpull_eq]
        exact mul_le_mul_of_nonneg_left hsum_zero (by positivity)
      calc (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) * _
          ≤ (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
              ((4 * M_hat ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ))) *
                (6 * M_β ^ 4 * M_τ4 ^ 4 * X_scale * ((L_Q : ℝ) / (D₁ : ℝ)) *
                  (1 + Real.log ((B ^ 4 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left hpull (by positivity)
        _ ≤ Z_term ^ 2 := by
            dsimp only [Z_term]
            have hsq_LQ : (Real.sqrt ((L_Q : ℝ) / (D₁ : ℝ))) ^ 2 = (L_Q : ℝ) / (D₁ : ℝ) :=
              Real.sq_sqrt (by positivity)
            have hZ_expand :
                (5 * M_hat * M_β ^ 2 * M_τ4 ^ 2 * X_scale ^ 3 * W_osc ^ 2 *
                  (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) *
                  (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
                  Real.sqrt ((L_Q : ℝ) / (D₁ : ℝ))) ^ 2 =
                25 * (M_hat ^ 2 * M_β ^ 4 * M_τ4 ^ 4 * X_scale *
                  (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) ^ 2 * ((L_Q : ℝ) / (D₁ : ℝ))) *
                  ((1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 * (X_scale ^ 5 * W_osc ^ 4)) := by
              calc (5 * M_hat * M_β ^ 2 * M_τ4 ^ 2 * X_scale ^ 3 * W_osc ^ 2 *
                    (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) *
                    (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
                    Real.sqrt ((L_Q : ℝ) / (D₁ : ℝ))) ^ 2
                  = (5 * M_hat * M_β ^ 2 * M_τ4 ^ 2 * X_scale ^ 3 * W_osc ^ 2 *
                      (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) *
                      (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ))) ^ 2 *
                      (Real.sqrt ((L_Q : ℝ) / (D₁ : ℝ))) ^ 2 := by ring
                _ = 25 * (M_hat ^ 2 * M_β ^ 4 * M_τ4 ^ 4 * X_scale *
                      (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) ^ 2 * ((L_Q : ℝ) / (D₁ : ℝ))) *
                      ((1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 * (X_scale ^ 5 * W_osc ^ 4)) := by
                    rw [hsq_LQ]; ring
            rw [hZ_expand]
            have hbase : 0 ≤ M_hat ^ 2 * M_β ^ 4 * M_τ4 ^ 4 * X_scale *
                (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) ^ 2 * ((L_Q : ℝ) / (D₁ : ℝ)) := by positivity
            have hprod_le : (1 + Real.log ((B ^ 4 : ℕ) : ℝ)) * 1 ≤
                (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 * (X_scale ^ 5 * W_osc ^ 4) :=
              mul_le_mul hlog_B4_le h1_le_X5 zero_le_one (by positivity)
            nlinarith
    have hnz_total :
        (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
          (∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
            ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
              K_kl * (Φ pa h_a * Φ pb h_b)) ≤ NZ_term ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hsum_Φ_sq (by positivity)).trans ?_
      dsimp only [NZ_term, K_kl]
      have hs_pos : (0 : ℝ) < (s.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hs_ne
      have hsq_C : (Real.sqrt C_sm2) ^ 2 = C_sm2 := Real.sq_sqrt hCsm2.le
      have hsq_B : (Real.sqrt (B : ℝ)) ^ 2 = (B : ℝ) := Real.sq_sqrt (Nat.cast_nonneg B)
      have hsq_R2 : (Real.sqrt (Real.sqrt (R₂ : ℝ))) ^ 2 = Real.sqrt (R₂ : ℝ) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      have hsq_div : (Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (s.natAbs : ℝ)) ^ 2 =
          ((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ) := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hs_pos.le]
      have hNZ_expand :
          (1100 * Real.sqrt C_sm2 * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
            (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) *
            (Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (s.natAbs : ℝ)) *
            (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))) ^ 2 =
          1210000 * (C_sm2 * M_β ^ 4 * M_τ4 ^ 6 * X_scale ^ 6 * W_osc ^ 4 *
            (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
            (B : ℝ) ^ 5 * Real.sqrt (R₂ : ℝ) * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ))) *
            (M_τ4 ^ 2 * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ))) := by
        calc (1100 * Real.sqrt C_sm2 * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
              (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) *
              (Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (s.natAbs : ℝ)) *
              (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))) ^ 2
            = 1210000 * (Real.sqrt C_sm2) ^ 2 * M_β ^ 4 * M_τ4 ^ 8 * X_scale ^ 6 * W_osc ^ 4 *
                (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
                (Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (s.natAbs : ℝ)) ^ 2 *
                (B : ℝ) ^ 4 * (Real.sqrt (B : ℝ)) ^ 2 *
                (Real.sqrt (Real.sqrt (R₂ : ℝ))) ^ 2 := by ring
          _ = 1210000 * (C_sm2 * M_β ^ 4 * M_τ4 ^ 6 * X_scale ^ 6 * W_osc ^ 4 *
                (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
                (B : ℝ) ^ 5 * Real.sqrt (R₂ : ℝ) * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ))) *
                (M_τ4 ^ 2 * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ))) := by
              rw [hsq_C, hsq_div, hsq_B, hsq_R2]; ring
      have hLHS_expand :
          (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
            ((4802 * C_sm2 * M_β ^ 2 * M_τ4 ^ 2 * X_scale ^ 4 * W_osc ^ 4 *
              Real.sqrt (R₂ : ℝ) * (6 * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)))) *
              (6 * M_β * M_τ4 ^ 2 * X_scale * (B : ℝ) ^ 2 * Real.sqrt (B : ℝ)) ^ 2) =
          1037232 * (C_sm2 * M_β ^ 4 * M_τ4 ^ 6 * X_scale ^ 6 * W_osc ^ 4 *
            (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
            (B : ℝ) ^ 5 * Real.sqrt (R₂ : ℝ) * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ))) := by
        calc (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
              ((4802 * C_sm2 * M_β ^ 2 * M_τ4 ^ 2 * X_scale ^ 4 * W_osc ^ 4 *
                Real.sqrt (R₂ : ℝ) * (6 * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)))) *
                (6 * M_β * M_τ4 ^ 2 * X_scale * (B : ℝ) ^ 2 * Real.sqrt (B : ℝ)) ^ 2)
            = 1037232 * C_sm2 * M_β ^ 4 * M_τ4 ^ 6 * X_scale ^ 6 * W_osc ^ 4 *
                (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
                (B : ℝ) ^ 4 * (Real.sqrt (B : ℝ)) ^ 2 * Real.sqrt (R₂ : ℝ) *
                (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) := by ring
          _ = 1037232 * (C_sm2 * M_β ^ 4 * M_τ4 ^ 6 * X_scale ^ 6 * W_osc ^ 4 *
                (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
                (B : ℝ) ^ 5 * Real.sqrt (R₂ : ℝ) * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ))) := by
              rw [hsq_B]; ring
      rw [hLHS_expand, hNZ_expand]
      have hbase2 : 0 ≤ C_sm2 * M_β ^ 4 * M_τ4 ^ 6 * X_scale ^ 6 * W_osc ^ 4 *
          (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ)) *
          (B : ℝ) ^ 5 * Real.sqrt (R₂ : ℝ) * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) := by positivity
      have hmult2 : 1 ≤ M_τ4 ^ 2 * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hMτ4) (by linarith)
      nlinarith
    have hsum_both :
        (∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
          ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
            ‖∑ d₁ ∈ D1_ext, tupleT pa h_a d₁ * star (tupleT pb h_b d₁)‖) ≤
        (∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
          ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
            if h_b * (mL_fn pa.1 pa.2 : ℤ) = h_a * (mL_fn pb.1 pb.2 : ℤ) then
              (4 * M_hat ^ 2 * (((R₂ - R₁ : ℕ) : ℝ) / (s.natAbs : ℝ))) *
                (M_β ^ 4 * ((L_Q : ℝ) / ((D₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                  ((L_Q : ℝ) / ((D₁ * mL_fn pb.1 pb.2 : ℕ) : ℝ)))
            else 0) +
        (∑ pa ∈ S₂ ×ˢ S₂, ∑ pb ∈ S₂ ×ˢ S₂,
          ∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ h_b ∈ Hset_fn pb.1 pb.2,
            K_kl * (Φ pa h_a * Φ pb h_b)) := by
      refine (Finset.sum_le_sum fun pa hpa => (Finset.sum_le_sum fun pb hpb =>
        (Finset.sum_le_sum fun h_a hha => (Finset.sum_le_sum fun h_b hhb =>
          hpair_split pa hpa pb hpb h_a hha h_b hhb).trans_eq Finset.sum_add_distrib).trans_eq
        Finset.sum_add_distrib).trans_eq Finset.sum_add_distrib).trans_eq Finset.sum_add_distrib
    have hcomb :
        ‖∑ d₁ ∈ D1_prime, A_sum d₁‖ ^ 2 ≤ Z_term ^ 2 + NZ_term ^ 2 := by
      refine hcs2_expand.trans ?_
      refine (mul_le_mul_of_nonneg_left hsum_both (by positivity)).trans ?_
      rw [mul_add]
      exact add_le_add hzero_total hnz_total
    nlinarith
  have hnorm_nn : 0 ≤ ‖∑ d₁ ∈ D1_prime, A_sum d₁‖ := norm_nonneg _
  by_contra hlt
  push Not at hlt
  have hpos_prod :
      0 < (‖∑ d₁ ∈ D1_prime, A_sum d₁‖ - (Z_term + NZ_term)) *
        (‖∑ d₁ ∈ D1_prime, A_sum d₁‖ + (Z_term + NZ_term)) :=
    mul_pos (by linarith) (by linarith)
  have hdiff_sq :
      (‖∑ d₁ ∈ D1_prime, A_sum d₁‖ - (Z_term + NZ_term)) *
        (‖∑ d₁ ∈ D1_prime, A_sum d₁‖ + (Z_term + NZ_term)) =
      ‖∑ d₁ ∈ D1_prime, A_sum d₁‖ ^ 2 - (Z_term + NZ_term) ^ 2 := by ring
  linarith

end WeakChen17693
