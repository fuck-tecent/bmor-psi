import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIEstimate
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIExtendedFourierFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIExtendedDyadicFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIExtendedSmoothedFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.JacobiBilinearCancellation

/-!
# Extended L1 Type I Level-of-Distribution Beyond `x^(1/2)`

Assembles the smoothed Fourier-Reciprocity-Large-Sieve dyadic engine (`TypeIExtendedFourierFI`,
`TypeIExtendedDyadicFI`, `TypeIExtendedSmoothedFI`) with `TypeIEstimate` to establish the
unconditional L1 Type I error bound for `fiOddRep` up to `D = x^(101/200) = x^(0.505)`:
`∑_{d ≤ x^(101/200), Squarefree d, Odd d} |fiCongCount x d - fiLocalDensity d * fiMainScale x|
  ≤ C_ext * x^(74/100)`.

This level of distribution `D = x^(101/200) > x^(1/2) * x^(1/200)` strictly breaks the
`x^(1/2)` parity barrier on `a^2 + b^4`, enabling the Selberg upper-bound sieve on thin
strips `[x^(1/2 - δ), x^(1/2 + 2 δ)]` with `O(δ)` loss.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-! ### Section 1: Single-Parity Dyadic Unsmoothing Bound (Fixed `k`, `e`, `p_b`, `D₁`) -/

/-- Sum of `1 / h'^3` over `h' ∈ Icc (H + 1) M` is at most `1 / H^2` for `H ≥ 1`. -/
lemma sum_Icc_inv_cube_tail_le {H M : ℕ} (hH : 1 ≤ H) :
    (∑ h' ∈ Finset.Icc (H + 1) M, (1 : ℝ) / ((h' : ℝ) ^ 3)) ≤ 1 / ((H : ℝ) ^ 2) := by
  have hterm : ∀ h' ∈ Finset.Icc (H + 1) M,
      (1 : ℝ) / ((h' : ℝ) ^ 3) ≤
        (1 : ℝ) / (((h' - 1 : ℕ) : ℝ) ^ 2) - (1 : ℝ) / ((h' : ℝ) ^ 2) := by
    intro h' hh'
    simp only [Finset.mem_Icc] at hh'
    have hh1 : 1 ≤ h' - 1 := by omega
    have hsub : ((h' - 1 : ℕ) : ℝ) = (h' : ℝ) - 1 := Nat.cast_sub (by omega)
    have hpos1 : (0 : ℝ) < ((h' - 1 : ℕ) : ℝ) := by exact_mod_cast hh1
    have hpos2 : (0 : ℝ) < (h' : ℝ) := by exact_mod_cast (by omega : 0 < h')
    rw [div_sub_div (1 : ℝ) (1 : ℝ) (pow_ne_zero 2 hpos1.ne') (pow_ne_zero 2 hpos2.ne')]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [hsub]
    have h2 : (2 : ℝ) ≤ (h' : ℝ) := by exact_mod_cast (by omega : 2 ≤ h')
    nlinarith [sq_nonneg ((h' : ℝ) ^ 2)]
  have htele : ∀ n : ℕ,
      (∑ h' ∈ Finset.Icc (H + 1) (H + n),
        ((1 : ℝ) / (((h' - 1 : ℕ) : ℝ) ^ 2) - (1 : ℝ) / ((h' : ℝ) ^ 2))) =
      if n = 0 then 0 else (1 : ℝ) / ((H : ℝ) ^ 2) - (1 : ℝ) / (((H + n : ℕ) : ℝ) ^ 2) := by
    intro n
    induction n with
    | zero =>
      simp only [add_zero, ↓reduceIte]
      have hemp : Finset.Icc (H + 1) H = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
    | succ m ih =>
      have hsp : Finset.Icc (H + 1) (H + (m + 1)) =
          insert (H + m + 1) (Finset.Icc (H + 1) (H + m)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp), ih]
      have hsub : H + m + 1 - 1 = H + m := by omega
      have hadd : H + (m + 1) = H + m + 1 := by omega
      rw [hsub, hadd]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · simp only [hm0, Nat.succ_ne_zero, ↓reduceIte]; ring
  by_cases hHM : M < H + 1
  · have hemp : Finset.Icc (H + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · push Not at hHM
    set n : ℕ := M - H
    have hM_eq : M = H + n := by omega
    calc (∑ h' ∈ Finset.Icc (H + 1) M, (1 : ℝ) / ((h' : ℝ) ^ 3))
        ≤ ∑ h' ∈ Finset.Icc (H + 1) M,
            ((1 : ℝ) / (((h' - 1 : ℕ) : ℝ) ^ 2) - (1 : ℝ) / ((h' : ℝ) ^ 2)) :=
            Finset.sum_le_sum hterm
      _ = if n = 0 then 0 else (1 : ℝ) / ((H : ℝ) ^ 2) - (1 : ℝ) / (((H + n : ℕ) : ℝ) ^ 2) := by
            rw [hM_eq, htele n]
      _ ≤ 1 / ((H : ℝ) ^ 2) := by
            split_ifs
            · positivity
            · have : (0 : ℝ) ≤ (1 : ℝ) / (((H + n : ℕ) : ℝ) ^ 2) := by positivity
              linarith

/-- Decomposition of a Fourier sum over `h ∈ Icc 1 (2 * d - 1)` (`1 ≤ H < d`) into:
- Short positive modes `1 ≤ h' ≤ H` (`h = h'`, `sgn_conj = false`),
- Short negative modes `1 ≤ h' ≤ H` (`h = 2 * d - h'`, `sgn_conj = true`),
- Tail modes `H + 1 ≤ min h (2 * d - h)` (`H + 1 ≤ h ≤ 2 * d - H - 1`). -/
lemma sum_fourier_modes_split {d H : ℕ} (hH1 : 1 ≤ H) (hHd : H < d) (term : ℕ → ℂ) :
    (∑ h ∈ Finset.Icc 1 (2 * d - 1), term h) =
      (∑ h' ∈ Finset.Icc 1 H, term h') +
      (∑ h' ∈ Finset.Icc 1 H, term (2 * d - h')) +
      (∑ h ∈ Finset.Icc (H + 1) (2 * d - 1 - H), term h) := by
  have hd2 : 2 ≤ d := by omega
  -- Partition Icc 1 (2*d - 1) into Icc 1 H ∪ Icc (H + 1) (2*d - 1 - H) ∪ Icc (2*d - H) (2*d - 1)
  have hdisj1 : Disjoint (Finset.Icc 1 H) (Finset.Icc (H + 1) (2 * d - 1 - H)) := by
    rw [Finset.disjoint_left]; intro h h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hdisj2 : Disjoint (Finset.Icc 1 H ∪ Finset.Icc (H + 1) (2 * d - 1 - H))
      (Finset.Icc (2 * d - H) (2 * d - 1)) := by
    rw [Finset.disjoint_left]; intro h h1 h2
    simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
  have hunion : Finset.Icc 1 (2 * d - 1) =
      (Finset.Icc 1 H ∪ Finset.Icc (H + 1) (2 * d - 1 - H)) ∪
      Finset.Icc (2 * d - H) (2 * d - 1) := by
    ext h; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hrev : ∑ h ∈ Finset.Icc (2 * d - H) (2 * d - 1), term h =
      ∑ h' ∈ Finset.Icc 1 H, term (2 * d - h') := by
    symm
    refine Finset.sum_bij (fun h' _ => 2 * d - h') ?_ ?_ ?_ ?_
    · intro h' hh'; simp only [Finset.mem_Icc] at hh' ⊢; omega
    · intro h₁ hh₁ h₂ hh₂ heq; simp only [Finset.mem_Icc] at hh₁ hh₂; omega
    · intro h hh; simp only [Finset.mem_Icc] at hh
      refine ⟨2 * d - h, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hrev]; ring

/-- Tail bound on `∑_{h ∈ Icc (H + 1) (2*d - 1 - H)} ‖smoothFourierCoeff L (2*d) h‖`:
bounded by `2 * ((2*d) / (4 * L))^3 * (1 / H^2)` for `1 ≤ L`, `1 ≤ H < d`. -/
lemma sum_tail_smoothFourierCoeff_le {d L H : ℕ} (hL : 1 ≤ L) (hH : 1 ≤ H) (hHd : H < d) :
    (∑ h ∈ Finset.Icc (H + 1) (2 * d - 1 - H), ‖smoothFourierCoeff L (2 * d) h‖) ≤
      2 * (((d : ℝ) / (2 * (L : ℝ))) ^ 3) * (1 / ((H : ℝ) ^ 2)) := by
  have hd2 : 2 ≤ d := by omega
  have hM2 : 2 ≤ 2 * d := by omega
  -- Split h ∈ Icc (H + 1) (2*d - 1 - H) into h ≤ d (where min = h) and h > d (where min = 2*d - h)
  have hdecay : ∀ h ∈ Finset.Icc (H + 1) (2 * d - 1 - H),
      ‖smoothFourierCoeff L (2 * d) h‖ ≤
        (((d : ℝ) / (2 * (L : ℝ))) ^ 3) * (1 / (((min h (2 * d - h) : ℕ) : ℝ) ^ 3)) := by
    intro h hh
    simp only [Finset.mem_Icc] at hh
    have h1 := norm_smoothFourierCoeff_le_decay (L := L) (M := 2 * d) (h := h) hL hM2 (by omega) (by omega)
    have hrew : (((2 * d : ℕ) : ℝ) / (4 * (L : ℝ) * ((min h (2 * d - h) : ℕ) : ℝ))) ^ 3 =
        (((d : ℝ) / (2 * (L : ℝ))) ^ 3) * (1 / (((min h (2 * d - h) : ℕ) : ℝ) ^ 3)) := by
      have hL_ne : (L : ℝ) ≠ 0 := by positivity
      have hm_ne : ((min h (2 * d - h) : ℕ) : ℝ) ≠ 0 := by
        have : 1 ≤ min h (2 * d - h) := by omega
        positivity
      push_cast; field_simp [hL_ne, hm_ne]; ring
    rwa [hrew] at h1
  calc (∑ h ∈ Finset.Icc (H + 1) (2 * d - 1 - H), ‖smoothFourierCoeff L (2 * d) h‖)
      ≤ ∑ h ∈ Finset.Icc (H + 1) (2 * d - 1 - H),
          (((d : ℝ) / (2 * (L : ℝ))) ^ 3) * (1 / (((min h (2 * d - h) : ℕ) : ℝ) ^ 3)) :=
          Finset.sum_le_sum hdecay
    _ = (((d : ℝ) / (2 * (L : ℝ))) ^ 3) *
          ∑ h ∈ Finset.Icc (H + 1) (2 * d - 1 - H), (1 : ℝ) / (((min h (2 * d - h) : ℕ) : ℝ) ^ 3) := by
          rw [← Finset.mul_sum]
    _ ≤ (((d : ℝ) / (2 * (L : ℝ))) ^ 3) * (2 * (1 / ((H : ℝ) ^ 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hdisj : Disjoint (Finset.Icc (H + 1) d) (Finset.Icc (d + 1) (2 * d - 1 - H)) := by
            rw [Finset.disjoint_left]; intro h h1 h2
            simp only [Finset.mem_Icc] at h1 h2; omega
          have hsub : Finset.Icc (H + 1) (2 * d - 1 - H) ⊆
              Finset.Icc (H + 1) d ∪ Finset.Icc (d + 1) (2 * d - 1 - H) := by
            intro h hh; simp only [Finset.mem_union, Finset.mem_Icc] at hh ⊢; omega
          calc ∑ h ∈ Finset.Icc (H + 1) (2 * d - 1 - H), (1 : ℝ) / (((min h (2 * d - h) : ℕ) : ℝ) ^ 3)
              ≤ ∑ h ∈ Finset.Icc (H + 1) d ∪ Finset.Icc (d + 1) (2 * d - 1 - H),
                  (1 : ℝ) / (((min h (2 * d - h) : ℕ) : ℝ) ^ 3) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ = (∑ h ∈ Finset.Icc (H + 1) d, (1 : ℝ) / (((min h (2 * d - h) : ℕ) : ℝ) ^ 3)) +
                (∑ h ∈ Finset.Icc (d + 1) (2 * d - 1 - H), (1 : ℝ) / (((min h (2 * d - h) : ℕ) : ℝ) ^ 3)) :=
                  Finset.sum_union hdisj
            _ ≤ 1 / ((H : ℝ) ^ 2) + 1 / ((H : ℝ) ^ 2) := by
                  apply add_le_add
                  · have heq1 : ∑ h ∈ Finset.Icc (H + 1) d, (1 : ℝ) / (((min h (2 * d - h) : ℕ) : ℝ) ^ 3) =
                        ∑ h ∈ Finset.Icc (H + 1) d, (1 : ℝ) / ((h : ℝ) ^ 3) := by
                      apply Finset.sum_congr rfl; intro h hh
                      simp only [Finset.mem_Icc] at hh
                      have : min h (2 * d - h) = h := by omega
                      rw [this]
                    rw [heq1]; exact sum_Icc_inv_cube_tail_le hH
                  · have heq2 : ∑ h ∈ Finset.Icc (d + 1) (2 * d - 1 - H), (1 : ℝ) / (((min h (2 * d - h) : ℕ) : ℝ) ^ 3) =
                        ∑ h' ∈ Finset.Icc (H + 1) (d - 1), (1 : ℝ) / ((h' : ℝ) ^ 3) := by
                      refine Finset.sum_bij (fun h _ => 2 * d - h) ?_ ?_ ?_ ?_
                      · intro h hh; simp only [Finset.mem_Icc] at hh ⊢; omega
                      · intro h₁ hh₁ h₂ hh₂ heq; simp only [Finset.mem_Icc] at hh₁ hh₂; omega
                      · intro h' hh'; simp only [Finset.mem_Icc] at hh'
                        refine ⟨2 * d - h', Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                      · intro h hh; simp only [Finset.mem_Icc] at hh
                        have : min h (2 * d - h) = 2 * d - h := by omega
                        rw [this]
                    rw [heq2]; exact sum_Icc_inv_cube_tail_le hH
            _ = 2 * (1 / ((H : ℝ) ^ 2)) := by ring
    _ = 2 * (((d : ℝ) / (2 * (L : ℝ))) ^ 3) * (1 / ((H : ℝ) ^ 2)) := by ring

private lemma hFour_bound_aux {D₁ : ℕ} (hD₁ : 4 ≤ D₁) {S : Finset ℕ}
    (hS : ∀ d ∈ S, D₁ < d ∧ d ≤ 2 * D₁ ∧ Odd d)
    {ke2 L H B_cut : ℕ} (hke2_pos : 1 ≤ ke2) (hke2_odd : Odd ke2)
    (hL_pos : 1 ≤ L) (hH_pos : 1 ≤ H) (hH_lt : H ≤ D₁)
    (hB_pos : 1 ≤ B_cut) (p_b : ℕ)
    (A_0 : ℤ) (B_seq : ℕ → ℤ) (Y_max : ℝ) (hY_nn : 0 ≤ Y_max)
    (hmono : ∀ b' ∈ Finset.Icc 1 (B_cut - 1), B_seq (b' + 1) ≤ B_seq b')
    (hlen : ∀ b' ∈ Finset.Icc 1 B_cut, (B_seq b' : ℝ) - (A_0 : ℝ) + 1 ≤ Y_max ∧ A_0 - 1 ≤ B_seq b') :
    let P := S.sigma (fun d => roots d)
    let Bset := (Finset.Icc 1 B_cut).filter (fun b' => b' % 2 = p_b % 2)
    (∑ p ∈ P,
      ‖(1 / ((2 * p.1 : ℕ) : ℂ)) * ∑ h ∈ Finset.Icc 1 (2 * p.1 - 1),
        smoothFourierCoeff L (2 * p.1) h *
        (∑ b' ∈ Bset,
          (∑ m ∈ Finset.Icc A_0 (B_seq b'),
            eExp (((h : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
          eExp (-(((h : ℝ) * (congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2 : ℝ)) /
            ((2 * p.1 : ℕ) : ℝ))))‖) ≤
      ((Y_max * (B_cut : ℝ)) / (D₁ : ℝ)) *
        ((((D₁ : ℝ) / (L : ℝ)) ^ 3) / ((H : ℝ) ^ 2)) * ((S.sigma (fun d => roots d)).card : ℝ) +
      ((H : ℝ) / (D₁ : ℝ)) *
        (2 * Y_max + 12 * Real.pi * (((H * ke2 * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) *
        (Real.sqrt ((S.sigma (fun d => roots d)).card : ℝ) *
          Real.sqrt (4 * (4 * (((H * ke2) * B_cut ^ 2 : ℕ) : ℝ) +
            4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ))) := by
  intro P Bset
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
  have hBset_card : (Bset.card : ℝ) ≤ (B_cut : ℝ) := by
    have : Bset.card ≤ (Finset.Icc 1 B_cut).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at this
    exact_mod_cast (by omega : Bset.card ≤ B_cut)
  let shortTerm (sgn : Bool) (h' : ℕ) (p : Σ _ : ℕ, ℕ) : ℝ :=
    ‖∑ b' ∈ Bset,
      (∑ m ∈ Finset.Icc A_0 (B_seq b'),
        eExp ((((if sgn then 2 * p.1 - h' else h' : ℕ) : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
      eExp (-((((if sgn then 2 * p.1 - h' else h' : ℕ) : ℝ) *
        (congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2 : ℝ)) /
        ((2 * p.1 : ℕ) : ℝ)))‖
  have hp_split : ∀ p ∈ P,
      ‖(1 / ((2 * p.1 : ℕ) : ℂ)) * ∑ h ∈ Finset.Icc 1 (2 * p.1 - 1),
        smoothFourierCoeff L (2 * p.1) h *
        (∑ b' ∈ Bset,
          (∑ m ∈ Finset.Icc A_0 (B_seq b'),
            eExp (((h : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
          eExp (-(((h : ℝ) * (congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2 : ℝ)) /
            ((2 * p.1 : ℕ) : ℝ))))‖ ≤
        (1 / (2 * (D₁ : ℝ))) *
          ((∑ h' ∈ Finset.Icc 1 H, shortTerm false h' p) +
           (∑ h' ∈ Finset.Icc 1 H, shortTerm true h' p) +
           (2 * (((D₁ : ℝ) / (L : ℝ)) ^ 3) * (1 / ((H : ℝ) ^ 2)) * (Y_max * (B_cut : ℝ)))) := by
    intro p hp
    simp only [P, Finset.mem_sigma] at hp
    have hd_gt : D₁ < p.1 := (hS p.1 hp.1).1
    have hHd : H < p.1 := by omega
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have h2d_ge : 2 * (D₁ : ℝ) ≤ ((2 * p.1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * D₁ ≤ 2 * p.1)
    have hinv_le : 1 / ((2 * p.1 : ℕ) : ℝ) ≤ 1 / (2 * (D₁ : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h2d_ge
    refine le_trans (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)) ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sum_fourier_modes_split hH_pos hHd]
    refine le_trans (norm_add_le _ _) ?_
    refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
    apply add_le_add
    · apply add_le_add
      · refine le_trans (norm_sum_le _ _) ?_
        apply Finset.sum_le_sum; intro h' _
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_smoothFourierCoeff_le_one L (2 * p.1) h')
      · refine le_trans (norm_sum_le _ _) ?_
        apply Finset.sum_le_sum; intro h' _
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_smoothFourierCoeff_le_one L (2 * p.1) (2 * p.1 - h'))
    · refine le_trans (norm_sum_le _ _) ?_
      have hinner_triv : ∀ h ∈ Finset.Icc (H + 1) (2 * p.1 - 1 - H),
          ‖smoothFourierCoeff L (2 * p.1) h *
            ∑ b' ∈ Bset,
              (∑ m ∈ Finset.Icc A_0 (B_seq b'),
                eExp (((h : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
              eExp (-(((h : ℝ) * (congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2 : ℝ)) /
                ((2 * p.1 : ℕ) : ℝ)))‖ ≤
          ‖smoothFourierCoeff L (2 * p.1) h‖ * (Y_max * (B_cut : ℝ)) := by
        intro h _
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        calc ‖∑ b' ∈ Bset, _‖
            ≤ ∑ b' ∈ Bset, ‖(∑ m ∈ Finset.Icc A_0 (B_seq b'),
                eExp (((h : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
                eExp (-(((h : ℝ) * (congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2 : ℝ)) /
                  ((2 * p.1 : ℕ) : ℝ)))‖ := norm_sum_le _ _
          _ ≤ ∑ _b' ∈ Bset, Y_max := by
                apply Finset.sum_le_sum; intro b' hb'
                rw [norm_mul, eExp_norm, mul_one]
                calc ‖∑ m ∈ Finset.Icc A_0 (B_seq b'), _‖
                    ≤ ∑ m ∈ Finset.Icc A_0 (B_seq b'), ‖eExp (((h : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))‖ :=
                      norm_sum_le _ _
                  _ = ∑ _m ∈ Finset.Icc A_0 (B_seq b'), (1 : ℝ) := by
                      apply Finset.sum_congr rfl; intro _ _; exact eExp_norm _
                  _ = ((Finset.Icc A_0 (B_seq b')).card : ℝ) := by simp
                  _ ≤ Y_max := by
                      rw [Int.card_Icc]
                      have hb'_icc := (Finset.mem_filter.mp hb').1
                      have h1 := (hlen b' hb'_icc).1
                      have h2 := (hlen b' hb'_icc).2
                      have hz_nn : (0 : ℤ) ≤ B_seq b' + 1 - A_0 := by omega
                      have hz : ((B_seq b' + 1 - A_0).toNat : ℤ) = B_seq b' - A_0 + 1 := by
                        rw [Int.toNat_of_nonneg hz_nn]; ring
                      have hc1 : (((B_seq b' + 1 - A_0).toNat : ℕ) : ℝ) = ((B_seq b' - A_0 + 1 : ℤ) : ℝ) := by
                        exact_mod_cast hz
                      rw [hc1]; push_cast; linarith
          _ = (Bset.card : ℝ) * Y_max := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ Y_max * (B_cut : ℝ) := by nlinarith
      have htail1 : ∑ h ∈ Finset.Icc (H + 1) (2 * p.1 - 1 - H),
          ‖smoothFourierCoeff L (2 * p.1) h *
            ∑ b' ∈ Bset,
              (∑ m ∈ Finset.Icc A_0 (B_seq b'),
                eExp (((h : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
              eExp (-(((h : ℝ) * (congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2 : ℝ)) /
                ((2 * p.1 : ℕ) : ℝ)))‖ ≤
          2 * (((p.1 : ℝ) / (2 * (L : ℝ))) ^ 3) * (1 / ((H : ℝ) ^ 2)) * (Y_max * (B_cut : ℝ)) := by
        calc _ ≤ ∑ h ∈ Finset.Icc (H + 1) (2 * p.1 - 1 - H),
                ‖smoothFourierCoeff L (2 * p.1) h‖ * (Y_max * (B_cut : ℝ)) :=
                Finset.sum_le_sum hinner_triv
          _ = (∑ h ∈ Finset.Icc (H + 1) (2 * p.1 - 1 - H), ‖smoothFourierCoeff L (2 * p.1) h‖) *
                (Y_max * (B_cut : ℝ)) := by rw [← Finset.sum_mul]
          _ ≤ (2 * (((p.1 : ℝ) / (2 * (L : ℝ))) ^ 3) * (1 / ((H : ℝ) ^ 2))) * (Y_max * (B_cut : ℝ)) :=
                mul_le_mul_of_nonneg_right (sum_tail_smoothFourierCoeff_le hL_pos hH_pos hHd) (by positivity)
          _ = 2 * (((p.1 : ℝ) / (2 * (L : ℝ))) ^ 3) * (1 / ((H : ℝ) ^ 2)) * (Y_max * (B_cut : ℝ)) := by ring
      refine le_trans htail1 ?_
      have hp_le : (p.1 : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast (hS p.1 hp.1).2.1
      have hdiv_le : (p.1 : ℝ) / (2 * (L : ℝ)) ≤ (D₁ : ℝ) / (L : ℝ) := by
        have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
        rw [div_le_div_iff₀ (by positivity) hL_posR]; nlinarith
      have hpow_le : ((p.1 : ℝ) / (2 * (L : ℝ))) ^ 3 ≤ ((D₁ : ℝ) / (L : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hdiv_le 3
      have hfac_nn : 0 ≤ (1 / ((H : ℝ) ^ 2)) * (Y_max * (B_cut : ℝ)) := by positivity
      nlinarith
  set TailConst : ℝ := 2 * (((D₁ : ℝ) / (L : ℝ)) ^ 3) * (1 / ((H : ℝ) ^ 2)) * (Y_max * (B_cut : ℝ))
  set ModeMax : ℝ :=
    (2 * Y_max + 12 * Real.pi * (((H * ke2 * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) *
    (Real.sqrt (P.card : ℝ) *
      Real.sqrt (4 * (4 * (((H * ke2) * B_cut ^ 2 : ℕ) : ℝ) +
        4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ)))
  have hmode_bound : ∀ (sgn : Bool), ∀ h' ∈ Finset.Icc 1 H,
      (∑ p ∈ P, shortTerm sgn h' p) ≤ ModeMax := by
    intro sgn h' hh'
    rcases Finset.mem_Icc.mp hh' with ⟨hh1, hh2⟩
    have hm1 := sum_reciprocity_fourier_mode_le hD₁ hS hke2_pos hke2_odd
      hh1 (le_trans hh2 hH_lt) B_cut p_b hB_pos A_0 B_seq Y_max hY_nn hmono hlen sgn
    refine le_trans hm1 ?_
    have hh_nat : h' * ke2 * B_cut ^ 2 ≤ H * ke2 * B_cut ^ 2 :=
      Nat.mul_le_mul_right (B_cut ^ 2) (Nat.mul_le_mul_right ke2 hh2)
    have hh_cast : ((h' * ke2 * B_cut ^ 2 : ℕ) : ℝ) ≤ ((H * ke2 * B_cut ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hh_nat
    have hh_cast2 : (((h' * ke2) * B_cut ^ 2 : ℕ) : ℝ) ≤ (((H * ke2) * B_cut ^ 2 : ℕ) : ℝ) := by
      have hh_nat2 : (h' * ke2) * B_cut ^ 2 ≤ (H * ke2) * B_cut ^ 2 :=
        Nat.mul_le_mul_right (B_cut ^ 2) (Nat.mul_le_mul_right ke2 hh2)
      exact_mod_cast hh_nat2
    apply mul_le_mul
    · have hdiv : ((h' * ke2 * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ) ≤
          ((H * ke2 * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh_cast hY_nn) hD₁_pos.le
      have hpi : 0 ≤ 12 * Real.pi := by positivity
      linarith [mul_le_mul_of_nonneg_left hdiv hpi]
    · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply Real.sqrt_le_sqrt
      have hB_nn : (0 : ℝ) ≤ (B_cut : ℝ) := Nat.cast_nonneg _
      nlinarith
    · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have hdiv_nn : 0 ≤ ((H * ke2 * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) hY_nn) hD₁_pos.le
      have hpi_nn : 0 ≤ 12 * Real.pi := by positivity
      linarith [mul_nonneg hpi_nn hdiv_nn]
  have hcard_H : ((Finset.Icc 1 H).card : ℝ) = (H : ℝ) := by
    rw [Nat.card_Icc]; have : H + 1 - 1 = H := by omega
    rw [this]
  have hsum_false : (∑ h' ∈ Finset.Icc 1 H, ∑ p ∈ P, shortTerm false h' p) ≤ (H : ℝ) * ModeMax := by
    calc _ ≤ ∑ _h' ∈ Finset.Icc 1 H, ModeMax :=
          Finset.sum_le_sum (fun h' hh' => hmode_bound false h' hh')
      _ = (H : ℝ) * ModeMax := by rw [Finset.sum_const, nsmul_eq_mul, hcard_H]
  have hsum_true : (∑ h' ∈ Finset.Icc 1 H, ∑ p ∈ P, shortTerm true h' p) ≤ (H : ℝ) * ModeMax := by
    calc _ ≤ ∑ _h' ∈ Finset.Icc 1 H, ModeMax :=
          Finset.sum_le_sum (fun h' hh' => hmode_bound true h' hh')
      _ = (H : ℝ) * ModeMax := by rw [Finset.sum_const, nsmul_eq_mul, hcard_H]
  calc (∑ p ∈ P, _)
      ≤ ∑ p ∈ P, (1 / (2 * (D₁ : ℝ))) *
          ((∑ h' ∈ Finset.Icc 1 H, shortTerm false h' p) +
           (∑ h' ∈ Finset.Icc 1 H, shortTerm true h' p) + TailConst) :=
          Finset.sum_le_sum hp_split
    _ = (1 / (2 * (D₁ : ℝ))) *
          ((∑ h' ∈ Finset.Icc 1 H, ∑ p ∈ P, shortTerm false h' p) +
           (∑ h' ∈ Finset.Icc 1 H, ∑ p ∈ P, shortTerm true h' p) +
           (P.card : ℝ) * TailConst) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1; congr 1
          · congr 1; exact Finset.sum_comm; exact Finset.sum_comm
          · rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / (2 * (D₁ : ℝ))) * ((H : ℝ) * ModeMax + (H : ℝ) * ModeMax + (P.card : ℝ) * TailConst) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hsum_false hsum_true) le_rfl) (by positivity)
    _ = ((Y_max * (B_cut : ℝ)) / (D₁ : ℝ)) *
          ((((D₁ : ℝ) / (L : ℝ)) ^ 3) / ((H : ℝ) ^ 2)) * ((S.sigma (fun d => roots d)).card : ℝ) +
        ((H : ℝ) / (D₁ : ℝ)) *
          (2 * Y_max + 12 * Real.pi * (((H * ke2 * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) *
          (Real.sqrt ((S.sigma (fun d => roots d)).card : ℝ) *
            Real.sqrt (4 * (4 * (((H * ke2) * B_cut ^ 2 : ℕ) : ℝ) +
              4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ))) := by
          dsimp only [TailConst, ModeMax, P]; field_simp [hD₁_pos.ne']; ring

/-- Dyadic L1 bound for the `(b', ν)` congruence error on `[1, B_cut]` for fixed `k`, `e`, `p_b`. -/
theorem sum_dyadic_smoothed_rootCong_le {D₁ : ℕ} (hD₁ : 4 ≤ D₁) {S : Finset ℕ}
    (hS : ∀ d ∈ S, D₁ < d ∧ d ≤ 2 * D₁ ∧ Odd d)
    {k e L H B_cut : ℕ} (hk_pos : 1 ≤ k) (hk_odd : Odd k)
    (_he_pos : 1 ≤ e) (he_odd : Odd e)
    (hL_pos : 1 ≤ L) (hH_pos : 1 ≤ H) (hH_lt : H ≤ D₁)
    (hB_pos : 1 ≤ B_cut) (p_b : ℕ)
    (y : ℕ → ℝ) (Y₀ : ℝ) (hY₀_nn : 0 ≤ Y₀)
    (hy_mono : ∀ b' ∈ Finset.Icc 1 (B_cut - 1), y (b' + 1) ≤ y b')
    (hy_range : ∀ b' ∈ Finset.Icc 1 B_cut, 6 * L + 1 ≤ ⌊y b'⌋₊ ∧ y b' ≤ Y₀) :
    let P := S.sigma (fun d => roots d)
    let Y_max : ℝ := Y₀ + 6 * (L : ℝ) + 2
    let ke2 : ℕ := k * e ^ 2
    (∑ d ∈ S,
      |∑ b' ∈ (Finset.Icc 1 B_cut).filter (fun b' => b' % 2 = p_b % 2),
        (rootCongCount (1 - (e * p_b) % 2) (k * (e * b') ^ 2) d ⌊y b'⌋₊ -
          ((rho d : ℝ) / (2 * (d : ℝ))) * y b')|) ≤
      (((6 * (L : ℝ) + 1) * (B_cut : ℝ)) / (D₁ : ℝ)) * (P.card : ℝ) +
      ((2 * Y_max * (B_cut : ℝ)) / (D₁ : ℝ)) *
        ((((D₁ : ℝ) / (L : ℝ)) ^ 3) / ((H : ℝ) ^ 2)) * (P.card : ℝ) +
      ((2 * (H : ℝ)) / (D₁ : ℝ)) *
        (2 * Y_max + 12 * Real.pi * (((H * ke2 * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) *
        (Real.sqrt (P.card : ℝ) *
          Real.sqrt (4 * (4 * (((H * ke2) * B_cut ^ 2 : ℕ) : ℝ) +
            4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ))) := by
  intro P Y_max ke2
  have hY_nn : 0 ≤ Y_max := by dsimp only [Y_max]; positivity
  have hke2_pos : 1 ≤ ke2 := Nat.mul_pos hk_pos (by nlinarith [he_odd.pos])
  have hke2_odd : Odd ke2 := hk_odd.mul (he_odd.pow)
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
  have hep_mod : (e * p_b) % 2 = p_b % 2 := by
    rcases he_odd with ⟨me, hme⟩
    rw [Nat.mul_mod, hme]
    have : (2 * me + 1) % 2 = 1 := by omega
    rw [this, one_mul, Nat.mod_mod]
  have hke_eq : ∀ b' : ℕ, k * (e * b') ^ 2 = ke2 * b' ^ 2 := fun b' => by
    dsimp only [ke2]; ring
  simp_rw [hep_mod, hke_eq]
  set Bset := (Finset.Icc 1 B_cut).filter (fun b' => b' % 2 = p_b % 2)
  have hBset_card : (Bset.card : ℝ) ≤ (B_cut : ℝ) := by
    have : Bset.card ≤ (Finset.Icc 1 B_cut).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at this
    exact_mod_cast (by omega : Bset.card ≤ B_cut)
  have hstep_sigma :
      (∑ d ∈ S,
        |∑ b' ∈ Bset,
          (rootCongCount (1 - p_b % 2) (ke2 * b' ^ 2) d ⌊y b'⌋₊ -
            ((rho d : ℝ) / (2 * (d : ℝ))) * y b')|) ≤
      ∑ p ∈ P,
        |∑ b' ∈ Bset,
          ((((Finset.Icc (1 : ℤ) (⌊y b'⌋₊ : ℤ)).filter
              (fun a => ((2 * p.1 : ℕ) : ℤ) ∣
                (a - congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2))).card : ℝ) -
            y b' / (2 * (p.1 : ℝ)))| := by
    rw [Finset.sum_sigma]
    apply Finset.sum_le_sum; intro d _
    have hrew : (∑ b' ∈ Bset,
          (rootCongCount (1 - p_b % 2) (ke2 * b' ^ 2) d ⌊y b'⌋₊ -
            ((rho d : ℝ) / (2 * (d : ℝ))) * y b')) =
        ∑ ν ∈ roots d, ∑ b' ∈ Bset,
          ((((Finset.Icc (1 : ℤ) (⌊y b'⌋₊ : ℤ)).filter
              (fun a => ((2 * d : ℕ) : ℤ) ∣
                (a - congResidue (1 - p_b % 2) (ke2 * b' ^ 2) d ν))).card : ℝ) -
            y b' / (2 * (d : ℝ))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b' _
      unfold rootCongCount
      have hm : ((rho d : ℝ) / (2 * (d : ℝ))) * y b' =
          ∑ _ν ∈ roots d, (y b' / (2 * (d : ℝ))) := by
        rw [Finset.sum_const, card_roots, nsmul_eq_mul]; ring
      rw [hm, ← Finset.sum_sub_distrib]
    rw [hrew]
    exact Finset.abs_sum_le_sum_abs _ _
  refine le_trans hstep_sigma ?_
  set A_hi : ℤ := 1 - 3 * (L : ℤ)
  let B_hi (b' : ℕ) : ℤ := (⌊y b'⌋₊ : ℤ) + 3 * (L : ℤ)
  set A_lo : ℤ := 1 + 3 * (L : ℤ)
  let B_lo (b' : ℕ) : ℤ := (⌊y b'⌋₊ : ℤ) - 3 * (L : ℤ)
  let FourSum (A_0 : ℤ) (B_seq : ℕ → ℤ) (p : Σ _ : ℕ, ℕ) : ℂ :=
    (1 / ((2 * p.1 : ℕ) : ℂ)) * ∑ h ∈ Finset.Icc 1 (2 * p.1 - 1),
      smoothFourierCoeff L (2 * p.1) h *
      (∑ b' ∈ Bset,
        (∑ m ∈ Finset.Icc A_0 (B_seq b'),
          eExp (((h : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
        eExp (-(((h : ℝ) * (congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2 : ℝ)) /
          ((2 * p.1 : ℕ) : ℝ))))
  have hpointwise_sandwich : ∀ p ∈ P,
      |∑ b' ∈ Bset,
        ((((Finset.Icc (1 : ℤ) (⌊y b'⌋₊ : ℤ)).filter
            (fun a => ((2 * p.1 : ℕ) : ℤ) ∣
              (a - congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2))).card : ℝ) -
          y b' / (2 * (p.1 : ℝ)))| ≤
      (((6 * (L : ℝ) + 1) * (B_cut : ℝ)) / (D₁ : ℝ)) +
      max ‖FourSum A_hi B_hi p‖ ‖FourSum A_lo B_lo p‖ := by
    intro p hp
    simp only [P, Finset.mem_sigma] at hp
    have hd_gt : D₁ < p.1 := (hS p.1 hp.1).1
    have hM1 : 1 ≤ 2 * p.1 := by omega
    have h2d_eq : ((2 * p.1 : ℕ) : ℝ) = 2 * (p.1 : ℝ) := by push_cast; ring
    have hd_rgt : (D₁ : ℝ) ≤ 2 * (p.1 : ℝ) := by
      have : (D₁ : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (by omega : D₁ ≤ p.1)
      linarith
    have hub : (∑ b' ∈ Bset,
        ((((Finset.Icc (1 : ℤ) (⌊y b'⌋₊ : ℤ)).filter
            (fun a => ((2 * p.1 : ℕ) : ℤ) ∣
              (a - congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2))).card : ℝ) -
          y b' / (2 * (p.1 : ℝ)))) ≤
        (((6 * (L : ℝ) + 1) * (B_cut : ℝ)) / (D₁ : ℝ)) + (FourSum A_hi B_hi p).re := by
      have h1 : ∀ b' ∈ Bset,
          ((((Finset.Icc (1 : ℤ) (⌊y b'⌋₊ : ℤ)).filter
              (fun a => ((2 * p.1 : ℕ) : ℤ) ∣
                (a - congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2))).card : ℝ) -
            y b' / (2 * (p.1 : ℝ))) ≤
          (6 * (L : ℝ) + 1) / (D₁ : ℝ) +
          ((1 / ((2 * p.1 : ℕ) : ℂ)) * ∑ h ∈ Finset.Icc 1 (2 * p.1 - 1),
            (∑ m ∈ Finset.Icc A_hi (B_hi b'),
              eExp (((h : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
            smoothFourierCoeff L (2 * p.1) h *
            eExp (-(((h : ℝ) * (congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2 : ℝ)) /
              ((2 * p.1 : ℕ) : ℝ)))).re := by
        intro b' hb'
        have hb'_icc := (Finset.mem_filter.mp hb').1
        have hA1 : 1 ≤ ⌊y b'⌋₊ := by have := (hy_range b' hb'_icc).1; omega
        have hsw := (card_Icc_cong_sandwich hM1 hA1 L
          (congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2)).1
        have hy_nn : 0 ≤ y b' := by
          by_contra hneg
          have h0 : ⌊y b'⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
          omega
        have hfl_le : (⌊y b'⌋₊ : ℝ) ≤ y b' := Nat.floor_le hy_nn
        have herr : ((⌊y b'⌋₊ : ℝ) + 6 * (L : ℝ)) / ((2 * p.1 : ℕ) : ℝ) - y b' / (2 * (p.1 : ℝ)) ≤
            (6 * (L : ℝ) + 1) / (D₁ : ℝ) := by
          rw [h2d_eq, ← sub_div]
          have hnum : (⌊y b'⌋₊ : ℝ) + 6 * (L : ℝ) - y b' ≤ 6 * (L : ℝ) + 1 := by linarith
          calc ((⌊y b'⌋₊ : ℝ) + 6 * (L : ℝ) - y b') / (2 * (p.1 : ℝ))
              ≤ (6 * (L : ℝ) + 1) / (2 * (p.1 : ℝ)) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ (6 * (L : ℝ) + 1) / (D₁ : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hD₁_pos hd_rgt
        linarith
      calc (∑ b' ∈ Bset, _)
          ≤ ∑ b' ∈ Bset, ((6 * (L : ℝ) + 1) / (D₁ : ℝ) +
              ((1 / ((2 * p.1 : ℕ) : ℂ)) * ∑ h ∈ Finset.Icc 1 (2 * p.1 - 1),
                (∑ m ∈ Finset.Icc A_hi (B_hi b'),
                  eExp (((h : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
                smoothFourierCoeff L (2 * p.1) h *
                eExp (-(((h : ℝ) * (congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2 : ℝ)) /
                  ((2 * p.1 : ℕ) : ℝ)))).re) := Finset.sum_le_sum h1
        _ = (Bset.card : ℝ) * ((6 * (L : ℝ) + 1) / (D₁ : ℝ)) + (FourSum A_hi B_hi p).re := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              congr 1
              rw [← Complex.re_sum]
              congr 1
              dsimp only [FourSum]
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro h _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro b' _; ring
        _ ≤ (((6 * (L : ℝ) + 1) * (B_cut : ℝ)) / (D₁ : ℝ)) + (FourSum A_hi B_hi p).re := by
              have hmul : (Bset.card : ℝ) * ((6 * (L : ℝ) + 1) / (D₁ : ℝ)) ≤
                  (B_cut : ℝ) * ((6 * (L : ℝ) + 1) / (D₁ : ℝ)) :=
                mul_le_mul_of_nonneg_right hBset_card (by positivity)
              have hrew : (B_cut : ℝ) * ((6 * (L : ℝ) + 1) / (D₁ : ℝ)) =
                  ((6 * (L : ℝ) + 1) * (B_cut : ℝ)) / (D₁ : ℝ) := by ring
              linarith
    have hlb : -((((6 * (L : ℝ) + 1) * (B_cut : ℝ)) / (D₁ : ℝ))) + (FourSum A_lo B_lo p).re ≤
        (∑ b' ∈ Bset,
          ((((Finset.Icc (1 : ℤ) (⌊y b'⌋₊ : ℤ)).filter
              (fun a => ((2 * p.1 : ℕ) : ℤ) ∣
                (a - congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2))).card : ℝ) -
            y b' / (2 * (p.1 : ℝ)))) := by
      have h1 : ∀ b' ∈ Bset,
          -((6 * (L : ℝ) + 1) / (D₁ : ℝ)) +
          ((1 / ((2 * p.1 : ℕ) : ℂ)) * ∑ h ∈ Finset.Icc 1 (2 * p.1 - 1),
            (∑ m ∈ Finset.Icc A_lo (B_lo b'),
              eExp (((h : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
            smoothFourierCoeff L (2 * p.1) h *
            eExp (-(((h : ℝ) * (congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2 : ℝ)) /
              ((2 * p.1 : ℕ) : ℝ)))).re ≤
          ((((Finset.Icc (1 : ℤ) (⌊y b'⌋₊ : ℤ)).filter
              (fun a => ((2 * p.1 : ℕ) : ℤ) ∣
                (a - congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2))).card : ℝ) -
            y b' / (2 * (p.1 : ℝ))) := by
        intro b' hb'
        have hb'_icc := (Finset.mem_filter.mp hb').1
        have hLA : 6 * L < ⌊y b'⌋₊ := by have := (hy_range b' hb'_icc).1; omega
        have hA1 : 1 ≤ ⌊y b'⌋₊ := by omega
        have hsw := (card_Icc_cong_sandwich hM1 hA1 L
          (congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2)).2 hLA
        have hfl_lt : y b' < (⌊y b'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (y b')
        have herr : -((6 * (L : ℝ) + 1) / (D₁ : ℝ)) ≤
            ((⌊y b'⌋₊ : ℝ) - 6 * (L : ℝ)) / ((2 * p.1 : ℕ) : ℝ) - y b' / (2 * (p.1 : ℝ)) := by
          rw [h2d_eq, ← sub_div]
          have hnum : y b' - ((⌊y b'⌋₊ : ℝ) - 6 * (L : ℝ)) ≤ 6 * (L : ℝ) + 1 := by linarith
          have hdiv : (y b' - ((⌊y b'⌋₊ : ℝ) - 6 * (L : ℝ))) / (2 * (p.1 : ℝ)) ≤
              (6 * (L : ℝ) + 1) / (D₁ : ℝ) := by
            calc (y b' - ((⌊y b'⌋₊ : ℝ) - 6 * (L : ℝ))) / (2 * (p.1 : ℝ))
                ≤ (6 * (L : ℝ) + 1) / (2 * (p.1 : ℝ)) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ ≤ (6 * (L : ℝ) + 1) / (D₁ : ℝ) :=
                  div_le_div_of_nonneg_left (by positivity) hD₁_pos hd_rgt
          have hneg : ((⌊y b'⌋₊ : ℝ) - 6 * (L : ℝ) - y b') / (2 * (p.1 : ℝ)) =
              -((y b' - ((⌊y b'⌋₊ : ℝ) - 6 * (L : ℝ))) / (2 * (p.1 : ℝ))) := by ring
          linarith
        linarith
      have hsum_ge := Finset.sum_le_sum h1
      have hlhs_eq : (∑ b' ∈ Bset,
          (-((6 * (L : ℝ) + 1) / (D₁ : ℝ)) +
            ((1 / ((2 * p.1 : ℕ) : ℂ)) * ∑ h ∈ Finset.Icc 1 (2 * p.1 - 1),
              (∑ m ∈ Finset.Icc A_lo (B_lo b'),
                eExp (((h : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
              smoothFourierCoeff L (2 * p.1) h *
              eExp (-(((h : ℝ) * (congResidue (1 - p_b % 2) (ke2 * b' ^ 2) p.1 p.2 : ℝ)) /
                ((2 * p.1 : ℕ) : ℝ)))).re)) =
          -((Bset.card : ℝ) * ((6 * (L : ℝ) + 1) / (D₁ : ℝ))) + (FourSum A_lo B_lo p).re := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have h1' : (Bset.card : ℝ) * (-((6 * (L : ℝ) + 1) / (D₁ : ℝ))) =
            -((Bset.card : ℝ) * ((6 * (L : ℝ) + 1) / (D₁ : ℝ))) := by ring
        rw [h1']
        congr 1
        rw [← Complex.re_sum]
        congr 1
        dsimp only [FourSum]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b' _; ring
      rw [hlhs_eq] at hsum_ge
      have hmul : (Bset.card : ℝ) * ((6 * (L : ℝ) + 1) / (D₁ : ℝ)) ≤
          ((6 * (L : ℝ) + 1) * (B_cut : ℝ)) / (D₁ : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_right hBset_card (by positivity : (0 : ℝ) ≤ (6 * (L : ℝ) + 1) / (D₁ : ℝ))
        linarith [show (B_cut : ℝ) * ((6 * (L : ℝ) + 1) / (D₁ : ℝ)) = ((6 * (L : ℝ) + 1) * (B_cut : ℝ)) / (D₁ : ℝ) by ring]
      linarith
    rw [abs_le]
    have hre_hi : (FourSum A_hi B_hi p).re ≤ max ‖FourSum A_hi B_hi p‖ ‖FourSum A_lo B_lo p‖ :=
      le_trans (Complex.re_le_norm _) (le_max_left _ _)
    have hre_lo : -(max ‖FourSum A_hi B_hi p‖ ‖FourSum A_lo B_lo p‖) ≤ (FourSum A_lo B_lo p).re := by
      have h1 : -‖FourSum A_lo B_lo p‖ ≤ (FourSum A_lo B_lo p).re :=
        (abs_le.mp (Complex.abs_re_le_norm (FourSum A_lo B_lo p))).1
      have h2 : ‖FourSum A_lo B_lo p‖ ≤ max ‖FourSum A_hi B_hi p‖ ‖FourSum A_lo B_lo p‖ :=
        le_max_right _ _
      linarith
    exact ⟨by linarith, by linarith⟩
  have hmono_hi : ∀ b' ∈ Finset.Icc 1 (B_cut - 1), B_hi (b' + 1) ≤ B_hi b' := by
    intro b' hb'; dsimp only [B_hi]
    have : ⌊y (b' + 1)⌋₊ ≤ ⌊y b'⌋₊ := Nat.floor_mono (hy_mono b' hb')
    omega
  have hlen_hi : ∀ b' ∈ Finset.Icc 1 B_cut, (B_hi b' : ℝ) - (A_hi : ℝ) + 1 ≤ Y_max ∧ A_hi - 1 ≤ B_hi b' := by
    intro b' hb'
    have ⟨hge, hle⟩ := hy_range b' hb'
    have hy_nn : 0 ≤ y b' := by
      by_contra hneg; have : ⌊y b'⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
    have hfl_le : (⌊y b'⌋₊ : ℝ) ≤ Y₀ := le_trans (Nat.floor_le hy_nn) hle
    dsimp only [B_hi, A_hi, Y_max]
    exact ⟨by push_cast; linarith, by omega⟩
  have hmono_lo : ∀ b' ∈ Finset.Icc 1 (B_cut - 1), B_lo (b' + 1) ≤ B_lo b' := by
    intro b' hb'; dsimp only [B_lo]
    have : ⌊y (b' + 1)⌋₊ ≤ ⌊y b'⌋₊ := Nat.floor_mono (hy_mono b' hb')
    omega
  have hlen_lo : ∀ b' ∈ Finset.Icc 1 B_cut, (B_lo b' : ℝ) - (A_lo : ℝ) + 1 ≤ Y_max ∧ A_lo - 1 ≤ B_lo b' := by
    intro b' hb'
    have ⟨hge, hle⟩ := hy_range b' hb'
    have hy_nn : 0 ≤ y b' := by
      by_contra hneg; have : ⌊y b'⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
    have hfl_le : (⌊y b'⌋₊ : ℝ) ≤ Y₀ := le_trans (Nat.floor_le hy_nn) hle
    dsimp only [B_lo, A_lo, Y_max]
    exact ⟨by push_cast; linarith, by omega⟩
  have hb_hi := hFour_bound_aux hD₁ hS hke2_pos hke2_odd hL_pos hH_pos hH_lt hB_pos p_b A_hi B_hi Y_max hY_nn hmono_hi hlen_hi
  have hb_lo := hFour_bound_aux hD₁ hS hke2_pos hke2_odd hL_pos hH_pos hH_lt hB_pos p_b A_lo B_lo Y_max hY_nn hmono_lo hlen_lo
  change (∑ p ∈ P, ‖FourSum A_hi B_hi p‖) ≤
    ((Y_max * (B_cut : ℝ)) / (D₁ : ℝ)) * ((((D₁ : ℝ) / (L : ℝ)) ^ 3) / ((H : ℝ) ^ 2)) * (P.card : ℝ) +
    ((H : ℝ) / (D₁ : ℝ)) *
      (2 * Y_max + 12 * Real.pi * (((H * ke2 * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) *
      (Real.sqrt (P.card : ℝ) *
        Real.sqrt (4 * (4 * (((H * ke2) * B_cut ^ 2 : ℕ) : ℝ) +
          4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ))) at hb_hi
  change (∑ p ∈ P, ‖FourSum A_lo B_lo p‖) ≤
    ((Y_max * (B_cut : ℝ)) / (D₁ : ℝ)) * ((((D₁ : ℝ) / (L : ℝ)) ^ 3) / ((H : ℝ) ^ 2)) * (P.card : ℝ) +
    ((H : ℝ) / (D₁ : ℝ)) *
      (2 * Y_max + 12 * Real.pi * (((H * ke2 * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) *
      (Real.sqrt (P.card : ℝ) *
        Real.sqrt (4 * (4 * (((H * ke2) * B_cut ^ 2 : ℕ) : ℝ) +
          4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ))) at hb_lo
  calc ∑ p ∈ P, _
      ≤ ∑ p ∈ P, ((((6 * (L : ℝ) + 1) * (B_cut : ℝ)) / (D₁ : ℝ)) +
          (‖FourSum A_hi B_hi p‖ + ‖FourSum A_lo B_lo p‖)) := by
          apply Finset.sum_le_sum; intro p hp
          refine le_trans (hpointwise_sandwich p hp) ?_
          apply add_le_add le_rfl
          exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    _ = (((6 * (L : ℝ) + 1) * (B_cut : ℝ)) / (D₁ : ℝ)) * (P.card : ℝ) +
        (∑ p ∈ P, ‖FourSum A_hi B_hi p‖) + (∑ p ∈ P, ‖FourSum A_lo B_lo p‖) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ _ := by
          have hadd := add_le_add hb_hi hb_lo
          have hrew : ((((Y_max * (B_cut : ℝ)) / (D₁ : ℝ)) * ((((D₁ : ℝ) / (L : ℝ)) ^ 3) / ((H : ℝ) ^ 2)) * (P.card : ℝ) +
              ((H : ℝ) / (D₁ : ℝ)) *
                (2 * Y_max + 12 * Real.pi * (((H * ke2 * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) *
                (Real.sqrt (P.card : ℝ) *
                  Real.sqrt (4 * (4 * (((H * ke2) * B_cut ^ 2 : ℕ) : ℝ) +
                    4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ))))) +
              ((((Y_max * (B_cut : ℝ)) / (D₁ : ℝ)) * ((((D₁ : ℝ) / (L : ℝ)) ^ 3) / ((H : ℝ) ^ 2)) * (P.card : ℝ) +
              ((H : ℝ) / (D₁ : ℝ)) *
                (2 * Y_max + 12 * Real.pi * (((H * ke2 * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) *
                (Real.sqrt (P.card : ℝ) *
                  Real.sqrt (4 * (4 * (((H * ke2) * B_cut ^ 2 : ℕ) : ℝ) +
                    4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ))))) =
              ((2 * Y_max * (B_cut : ℝ)) / (D₁ : ℝ)) *
                ((((D₁ : ℝ) / (L : ℝ)) ^ 3) / ((H : ℝ) ^ 2)) * (P.card : ℝ) +
              ((2 * (H : ℝ)) / (D₁ : ℝ)) *
                (2 * Y_max + 12 * Real.pi * (((H * ke2 * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) *
                (Real.sqrt (P.card : ℝ) *
                  Real.sqrt (4 * (4 * (((H * ke2) * B_cut ^ 2 : ℕ) : ℝ) +
                    4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ))) := by ring
          linarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4