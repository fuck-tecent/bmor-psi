import Mathlib
import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.VanDerCorput
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.Basic

open Finset Filter
open scoped BigOperators ComplexConjugate

namespace Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares

open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

noncomputable section

/-! ## Weyl–van der Corput A-step (Weyl Differencing) -/

/-- Exact Weyl–van der Corput A-process inequality on `Ioc a b` with shift parameter `R ≥ 1`. -/
theorem weyl_van_der_corput_A {a b R : ℕ} (hab : a ≤ b) (hR : 1 ≤ R) (f : ℕ → ℝ) :
    ‖∑ n ∈ Ioc a b, ePhase (f n)‖ ^ 2 ≤
      (((b - a : ℕ) : ℝ) + (R : ℝ)) * (((b - a : ℕ) : ℝ) / (R : ℝ)) +
      (2 * (((b - a : ℕ) : ℝ) + (R : ℝ)) / (R : ℝ)) *
        ∑ d ∈ Icc 1 (R - 1), ‖∑ n ∈ Ioc a (b - d), ePhase (f (n + d) - f n)‖ := by
  let L : ℕ := b - a
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  -- Define shifted indicator `z : ℤ → ℂ` supported on `n ∈ (a, b]`
  let z : ℤ → ℂ := fun m => if (a : ℤ) < m ∧ m ≤ (b : ℤ) then ePhase (f m.toNat) else 0
  let S : ℂ := ∑ n ∈ Ioc a b, ePhase (f n)
  let I : Finset ℤ := Icc ((a : ℤ) + 1 - (R : ℤ)) (b : ℤ)
  -- Identity `R * S = ∑ m ∈ I, ∑ r ∈ range R, z (m + r)`
  have hRS : (R : ℂ) * S = ∑ m ∈ I, ∑ r ∈ range R, z (m + (r : ℤ)) := by
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ range R, ∑ m ∈ I, z (m + (r : ℤ)) = S := by
      intro r hr
      have hr_lt : r < R := mem_range.mp hr
      -- Reindex `m ↦ n = (m + r).toNat`
      have hfilt : ∑ m ∈ I, z (m + (r : ℤ)) =
          ∑ m ∈ I.filter (fun m => (a : ℤ) < m + (r : ℤ) ∧ m + (r : ℤ) ≤ (b : ℤ)),
            ePhase (f (m + (r : ℤ)).toNat) :=
        (Finset.sum_filter _ _).symm
      rw [hfilt]
      dsimp only [S]
      refine Finset.sum_bij (fun m _ => (m + (r : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [mem_filter, I, mem_Icc, mem_Ioc] at hm ⊢
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [mem_filter] at hm₁ hm₂
        omega
      · intro n hn
        rw [mem_Ioc] at hn
        refine ⟨(n : ℤ) - (r : ℤ), ?_, ?_⟩
        · simp only [mem_filter, I, mem_Icc]
          omega
        · omega
      · intro m _; rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_range, nsmul_eq_mul]
  -- Card of `I` is `L + R`
  have hIcard : (I.card : ℝ) = (L : ℝ) + (R : ℝ) := by
    dsimp only [I, L]
    rw [Int.card_Icc]
    have h1 : ((b : ℤ) + 1 - ((a : ℤ) + 1 - (R : ℤ))).toNat = (b - a) + R := by omega
    rw [h1, Nat.cast_add]
  -- Cauchy-Schwarz: `(R * ‖S‖)² ≤ I.card * ∑ m ∈ I, ‖∑ r ∈ range R, z (m + r)‖²`
  have hcs : ((R : ℝ) * ‖S‖) ^ 2 ≤
      ((L : ℝ) + (R : ℝ)) * ∑ m ∈ I, ‖∑ r ∈ range R, z (m + (r : ℤ))‖ ^ 2 := by
    have hnorm : (R : ℝ) * ‖S‖ ≤ ∑ m ∈ I, ‖∑ r ∈ range R, z (m + (r : ℤ))‖ := by
      calc (R : ℝ) * ‖S‖ = ‖(R : ℂ) * S‖ := by rw [norm_mul, Complex.norm_natCast]
        _ = ‖∑ m ∈ I, ∑ r ∈ range R, z (m + (r : ℤ))‖ := by rw [hRS]
        _ ≤ ∑ m ∈ I, ‖∑ r ∈ range R, z (m + (r : ℤ))‖ := norm_sum_le _ _
    calc ((R : ℝ) * ‖S‖) ^ 2
        ≤ (∑ m ∈ I, ‖∑ r ∈ range R, z (m + (r : ℤ))‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hnorm 2
      _ ≤ (I.card : ℝ) * ∑ m ∈ I, ‖∑ r ∈ range R, z (m + (r : ℤ))‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = ((L : ℝ) + (R : ℝ)) * ∑ m ∈ I, ‖∑ r ∈ range R, z (m + (r : ℤ))‖ ^ 2 := by
          rw [hIcard]
  -- Expand `∑ m ∈ I, ‖∑ r ∈ range R, z (m + r)‖²`
  have hexpand : ∑ m ∈ I, ‖∑ r ∈ range R, z (m + (r : ℤ))‖ ^ 2 ≤
      (R : ℝ) * (L : ℝ) +
      2 * (R : ℝ) * ∑ d ∈ Icc 1 (R - 1), ‖∑ n ∈ Ioc a (b - d), ePhase (f (n + d) - f n)‖ := by
    have hC : ((∑ m ∈ I, ‖∑ r ∈ range R, z (m + (r : ℤ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ r₁ ∈ range R, ∑ r₂ ∈ range R, ∑ m ∈ I, z (m + (r₁ : ℤ)) * conj (z (m + (r₂ : ℤ))) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ m ∈ I, ((‖∑ r ∈ range R, z (m + (r : ℤ))‖ ^ 2 : ℝ) : ℂ) =
          ∑ r₁ ∈ range R, ∑ r₂ ∈ range R, z (m + (r₁ : ℤ)) * conj (z (m + (r₂ : ℤ))) := by
        intro m _
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
    -- Evaluate each pair `(r₁, r₂)`
    have hpair : ∀ r₁ ∈ range R, ∀ r₂ ∈ range R,
        ‖∑ m ∈ I, z (m + (r₁ : ℤ)) * conj (z (m + (r₂ : ℤ)))‖ ≤
          if r₁ = r₂ then (L : ℝ)
          else if r₂ < r₁ then ‖∑ n ∈ Ioc a (b - (r₁ - r₂)), ePhase (f (n + (r₁ - r₂)) - f n)‖
          else ‖∑ n ∈ Ioc a (b - (r₂ - r₁)), ePhase (f (n + (r₂ - r₁)) - f n)‖ := by
      intro r₁ hr₁ r₂ hr₂
      have hr₁_lt := mem_range.mp hr₁
      have hr₂_lt := mem_range.mp hr₂
      rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
      · rw [if_neg hlt.ne, if_neg (not_lt.mpr hlt.le)]
        let d : ℕ := r₂ - r₁
        have hsum_eq : ∑ m ∈ I, z (m + (r₁ : ℤ)) * conj (z (m + (r₂ : ℤ))) =
            conj (∑ n ∈ Ioc a (b - d), ePhase (f (n + d) - f n)) := by
          rw [map_sum]
          have hfilt : ∑ m ∈ I, z (m + (r₁ : ℤ)) * conj (z (m + (r₂ : ℤ))) =
              ∑ m ∈ I.filter (fun m => (a : ℤ) < m + (r₁ : ℤ) ∧ m + (r₂ : ℤ) ≤ (b : ℤ)),
                ePhase (f (m + (r₁ : ℤ)).toNat) * conj (ePhase (f (m + (r₂ : ℤ)).toNat)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ => ?_
            dsimp only [z]
            by_cases hc : (a : ℤ) < m + (r₁ : ℤ) ∧ m + (r₂ : ℤ) ≤ (b : ℤ)
            · rw [if_pos hc, if_pos ⟨hc.1, by omega⟩, if_pos ⟨by omega, hc.2⟩]
            · rw [if_neg hc]
              by_cases h1 : (a : ℤ) < m + (r₁ : ℤ) ∧ m + (r₁ : ℤ) ≤ (b : ℤ)
              · have h2 : ¬ ((a : ℤ) < m + (r₂ : ℤ) ∧ m + (r₂ : ℤ) ≤ (b : ℤ)) := by omega
                rw [if_pos h1, if_neg h2, map_zero, mul_zero]
              · rw [if_neg h1, zero_mul]
          rw [hfilt]
          refine Finset.sum_bij (fun m _ => (m + (r₁ : ℤ)).toNat) ?_ ?_ ?_ ?_
          · intro m hm; simp only [mem_filter, I, mem_Icc, mem_Ioc, d] at hm ⊢; omega
          · intro m₁ hm₁ m₂ hm₂ heq; simp only [mem_filter] at hm₁ hm₂; omega
          · intro n hn; rw [mem_Ioc] at hn
            refine ⟨(n : ℤ) - (r₁ : ℤ), ?_, ?_⟩
            · simp only [mem_filter, I, mem_Icc, d]; omega
            · omega
          · intro m hm
            simp only [mem_filter] at hm
            have h2 : (m + (r₂ : ℤ)).toNat = (m + (r₁ : ℤ)).toNat + d := by dsimp only [d]; omega
            rw [h2, star_ePhase, star_ePhase, ← ePhase_add]
            congr 1; ring
        rw [hsum_eq, Complex.norm_conj]
      · subst heq
        rw [if_pos rfl]
        have hdiag : ∑ m ∈ I, z (m + (r₁ : ℤ)) * conj (z (m + (r₁ : ℤ))) = (L : ℂ) := by
          have hfilt : ∑ m ∈ I, z (m + (r₁ : ℤ)) * conj (z (m + (r₁ : ℤ))) =
              ∑ m ∈ I.filter (fun m => (a : ℤ) < m + (r₁ : ℤ) ∧ m + (r₁ : ℤ) ≤ (b : ℤ)), (1 : ℂ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ => ?_
            dsimp only [z]
            split_ifs
            · rw [star_ePhase, ← ePhase_add, add_neg_cancel, ePhase_zero]
            · simp
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (I.filter (fun m => (a : ℤ) < m + (r₁ : ℤ) ∧ m + (r₁ : ℤ) ≤ (b : ℤ))).card = L := by
            have hbij : (I.filter (fun m => (a : ℤ) < m + (r₁ : ℤ) ∧ m + (r₁ : ℤ) ≤ (b : ℤ))).card =
                (Ioc a b).card := by
              refine Finset.card_bij (fun m _ => (m + (r₁ : ℤ)).toNat) ?_ ?_ ?_
              · intro m hm; simp only [mem_filter, I, mem_Icc, mem_Ioc] at hm ⊢; omega
              · intro m₁ hm₁ m₂ hm₂ heq; simp only [mem_filter] at hm₁ hm₂; omega
              · intro n hn; rw [mem_Ioc] at hn
                refine ⟨(n : ℤ) - (r₁ : ℤ), ?_, ?_⟩
                · simp only [mem_filter, I, mem_Icc]; omega
                · omega
            rw [hbij, Nat.card_Ioc]
          rw [hcard]
        rw [hdiag, Complex.norm_natCast]
      · rw [if_neg hgt.ne', if_pos hgt]
        let d : ℕ := r₁ - r₂
        have hsum_eq : ∑ m ∈ I, z (m + (r₁ : ℤ)) * conj (z (m + (r₂ : ℤ))) =
            ∑ n ∈ Ioc a (b - d), ePhase (f (n + d) - f n) := by
          have hfilt : ∑ m ∈ I, z (m + (r₁ : ℤ)) * conj (z (m + (r₂ : ℤ))) =
              ∑ m ∈ I.filter (fun m => (a : ℤ) < m + (r₂ : ℤ) ∧ m + (r₁ : ℤ) ≤ (b : ℤ)),
                ePhase (f (m + (r₁ : ℤ)).toNat) * conj (ePhase (f (m + (r₂ : ℤ)).toNat)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ => ?_
            dsimp only [z]
            by_cases hc : (a : ℤ) < m + (r₂ : ℤ) ∧ m + (r₁ : ℤ) ≤ (b : ℤ)
            · rw [if_pos hc, if_pos ⟨by omega, hc.2⟩, if_pos ⟨hc.1, by omega⟩]
            · rw [if_neg hc]
              by_cases h1 : (a : ℤ) < m + (r₁ : ℤ) ∧ m + (r₁ : ℤ) ≤ (b : ℤ)
              · have h2 : ¬ ((a : ℤ) < m + (r₂ : ℤ) ∧ m + (r₂ : ℤ) ≤ (b : ℤ)) := by omega
                rw [if_pos h1, if_neg h2, map_zero, mul_zero]
              · rw [if_neg h1, zero_mul]
          rw [hfilt]
          refine Finset.sum_bij (fun m _ => (m + (r₂ : ℤ)).toNat) ?_ ?_ ?_ ?_
          · intro m hm; simp only [mem_filter, I, mem_Icc, mem_Ioc, d] at hm ⊢; omega
          · intro m₁ hm₁ m₂ hm₂ heq; simp only [mem_filter] at hm₁ hm₂; omega
          · intro n hn; rw [mem_Ioc] at hn
            refine ⟨(n : ℤ) - (r₂ : ℤ), ?_, ?_⟩
            · simp only [mem_filter, I, mem_Icc, d]; omega
            · omega
          · intro m hm
            simp only [mem_filter] at hm
            have h1 : (m + (r₁ : ℤ)).toNat = (m + (r₂ : ℤ)).toNat + d := by dsimp only [d]; omega
            rw [h1, star_ePhase, ← ePhase_add, sub_eq_add_neg]
        rw [hsum_eq]
    have hnn : 0 ≤ ∑ m ∈ I, ‖∑ r ∈ range R, z (m + (r : ℤ))‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hnorm := congrArg norm hC
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm
    rw [hnorm]
    let g : ℕ → ℝ := fun d => ‖∑ n ∈ Ioc a (b - d), ePhase (f (n + d) - f n)‖
    calc ‖∑ r₁ ∈ range R, ∑ r₂ ∈ range R, ∑ m ∈ I, z (m + (r₁ : ℤ)) * conj (z (m + (r₂ : ℤ)))‖
        ≤ ∑ r₁ ∈ range R, ∑ r₂ ∈ range R,
            (if r₁ = r₂ then (L : ℝ) else if r₂ < r₁ then g (r₁ - r₂) else g (r₂ - r₁)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => hpair r₁ hr₁ r₂ hr₂))
      _ = (∑ r₁ ∈ range R, ∑ r₂ ∈ range R, if r₁ = r₂ then (L : ℝ) else 0) +
          (∑ r₁ ∈ range R, ∑ r₂ ∈ range R, if r₂ < r₁ then g (r₁ - r₂) else 0) +
          (∑ r₁ ∈ range R, ∑ r₂ ∈ range R, if r₁ < r₂ then g (r₂ - r₁) else 0) := by
          have hsp : ∀ r₁ r₂ : ℕ,
              (if r₁ = r₂ then (L : ℝ) else if r₂ < r₁ then g (r₁ - r₂) else g (r₂ - r₁)) =
              (if r₁ = r₂ then (L : ℝ) else 0) +
              (if r₂ < r₁ then g (r₁ - r₂) else 0) +
              (if r₁ < r₂ then g (r₂ - r₁) else 0) := by
            intro r₁ r₂
            rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
            · rw [if_neg hlt.ne, if_neg (not_lt.mpr hlt.le), if_neg hlt.ne,
                if_neg (not_lt.mpr hlt.le), if_pos hlt]; ring
            · subst heq; simp
            · rw [if_neg hgt.ne', if_pos hgt, if_neg hgt.ne', if_pos hgt,
                if_neg (not_lt.mpr hgt.le)]; ring
          simp_rw [hsp, Finset.sum_add_distrib]
      _ ≤ (R : ℝ) * (L : ℝ) + 2 * (R : ℝ) * ∑ d ∈ Icc 1 (R - 1), g d := by
          have hd : ∑ r₁ ∈ range R, ∑ r₂ ∈ range R, (if r₁ = r₂ then (L : ℝ) else 0) =
              (R : ℝ) * (L : ℝ) := by
            have h1 : ∀ r₁ ∈ range R,
                (∑ r₂ ∈ range R, if r₁ = r₂ then (L : ℝ) else 0) = (L : ℝ) := by
              intro r₁ hr₁
              rw [Finset.sum_eq_single r₁]
              · simp
              · intro r₂ _ hne; simp [Ne.symm hne]
              · intro h; exact absurd hr₁ h
            rw [Finset.sum_congr rfl h1, Finset.sum_const, card_range, nsmul_eq_mul]
          have hgt_le : ∑ r₁ ∈ range R, ∑ r₂ ∈ range R, (if r₂ < r₁ then g (r₁ - r₂) else 0) ≤
              (R : ℝ) * ∑ d ∈ Icc 1 (R - 1), g d := by
            have h1 : ∀ r₁ ∈ range R,
                (∑ r₂ ∈ range R, if r₂ < r₁ then g (r₁ - r₂) else 0) ≤ ∑ d ∈ Icc 1 (R - 1), g d := by
              intro r₁ hr₁
              have hr₁_lt := mem_range.mp hr₁
              rw [← Finset.sum_filter]
              have hbij : ∑ r₂ ∈ (range R).filter (fun r₂ => r₂ < r₁), g (r₁ - r₂) =
                  ∑ d ∈ Icc 1 r₁, g d := by
                refine Finset.sum_bij (fun r₂ _ => r₁ - r₂) ?_ ?_ ?_ ?_
                · intro r₂ hr₂; simp only [mem_filter, mem_range, mem_Icc] at hr₂ ⊢; omega
                · intro x hx y hy heq; simp only [mem_filter] at hx hy; omega
                · intro d hd; rw [mem_Icc] at hd
                  refine ⟨r₁ - d, ?_, ?_⟩
                  · simp only [mem_filter, mem_range]; omega
                  · omega
                · intro _ _; rfl
              rw [hbij]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ => norm_nonneg _)
            calc _ ≤ ∑ _r₁ ∈ range R, ∑ d ∈ Icc 1 (R - 1), g d := Finset.sum_le_sum h1
              _ = (R : ℝ) * ∑ d ∈ Icc 1 (R - 1), g d := by
                  rw [Finset.sum_const, card_range, nsmul_eq_mul]
          have hlt_eq : ∑ r₁ ∈ range R, ∑ r₂ ∈ range R, (if r₁ < r₂ then g (r₂ - r₁) else 0) =
              ∑ r₁ ∈ range R, ∑ r₂ ∈ range R, (if r₂ < r₁ then g (r₁ - r₂) else 0) :=
            Finset.sum_comm
          linarith [hd, hgt_le, hlt_eq]
  -- Combine `hcs` and `hexpand` and divide by `R²`
  have hcomb : (R : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
      ((L : ℝ) + (R : ℝ)) * ((R : ℝ) * (L : ℝ) +
        2 * (R : ℝ) * ∑ d ∈ Icc 1 (R - 1), ‖∑ n ∈ Ioc a (b - d), ePhase (f (n + d) - f n)‖) := by
    have hmul : ((R : ℝ) * ‖S‖) ^ 2 = (R : ℝ) ^ 2 * ‖S‖ ^ 2 := mul_pow _ _ 2
    rw [← hmul]
    exact hcs.trans (mul_le_mul_of_nonneg_left hexpand (by positivity))
  have hdiv := div_le_div_of_nonneg_right hcomb (sq_nonneg (R : ℝ))
  have hlhs : (R : ℝ) ^ 2 * ‖S‖ ^ 2 / (R : ℝ) ^ 2 = ‖S‖ ^ 2 := by
    field_simp [hRpos.ne']
  have hrhs : ((L : ℝ) + (R : ℝ)) * ((R : ℝ) * (L : ℝ) +
      2 * (R : ℝ) * ∑ d ∈ Icc 1 (R - 1), ‖∑ n ∈ Ioc a (b - d), ePhase (f (n + d) - f n)‖) / (R : ℝ) ^ 2 =
      ((L : ℝ) + (R : ℝ)) * ((L : ℝ) / (R : ℝ)) +
      (2 * ((L : ℝ) + (R : ℝ)) / (R : ℝ)) *
        ∑ d ∈ Icc 1 (R - 1), ‖∑ n ∈ Ioc a (b - d), ePhase (f (n + d) - f n)‖ := by
    field_simp [hRpos.ne']
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/-! ## Elementary Power Sums `∑ d^(1/2)` and `∑ d^(-1/2)` -/

lemma sum_Icc_rpow_half_le (K : ℕ) :
    ∑ d ∈ Icc 1 K, (d : ℝ) ^ ((1 : ℝ) / 2) ≤ (K : ℝ) ^ ((3 : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
    calc ∑ d ∈ Icc 1 K, (d : ℝ) ^ ((1 : ℝ) / 2)
        ≤ ∑ _d ∈ Icc 1 K, (K : ℝ) ^ ((1 : ℝ) / 2) := by
          refine Finset.sum_le_sum fun d hd => ?_
          exact Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast (mem_Icc.mp hd).2) (by norm_num)
      _ = (K : ℝ) * (K : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]
      _ = (K : ℝ) ^ ((3 : ℝ) / 2) := by
          conv_lhs => lhs; rw [← Real.rpow_one (K : ℝ)]
          rw [← Real.rpow_add hK_pos]; norm_num

lemma sum_Icc_rpow_neg_half_le (K : ℕ) :
    ∑ d ∈ Icc 1 K, (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (K : ℝ) ^ ((1 : ℝ) / 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Icc 1 (K + 1) = insert (K + 1) (Icc 1 K) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    have hnot : K + 1 ∉ Icc 1 K := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hK1_pos : (0 : ℝ) < (K + 1 : ℕ) := by positivity
    have hstep : ((K + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        2 * ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) - 2 * (K : ℝ) ^ ((1 : ℝ) / 2) := by
      -- Multiply by `√(K+1) + √K`
      have hsq : (((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) - (K : ℝ) ^ ((1 : ℝ) / 2)) *
          (((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) + (K : ℝ) ^ ((1 : ℝ) / 2)) = 1 := by
        have h1 : (((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = ((K + 1 : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hK1_pos.le]; norm_num
        have h2 : ((K : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (K : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg K)]; norm_num
        have hdiff : ((K + 1 : ℕ) : ℝ) - (K : ℝ) = 1 := by push_cast; ring
        nlinarith [h1, h2, hdiff]
      have hsum_le : ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) + (K : ℝ) ^ ((1 : ℝ) / 2) ≤
          2 * ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        have hmono : (K : ℝ) ^ ((1 : ℝ) / 2) ≤ ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg K) (by push_cast; linarith) (by norm_num)
        linarith
      have hsum_pos : 0 < ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) + (K : ℝ) ^ ((1 : ℝ) / 2) :=
        (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hK1_pos _) (Real.rpow_nonneg (Nat.cast_nonneg K) _))
      have hinv : 1 / (2 * ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ≤
          ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) - (K : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [div_le_iff₀ (by positivity)]
        calc (1 : ℝ) = (((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) - (K : ℝ) ^ ((1 : ℝ) / 2)) *
              (((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) + (K : ℝ) ^ ((1 : ℝ) / 2)) := hsq.symm
          _ ≤ (((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) - (K : ℝ) ^ ((1 : ℝ) / 2)) *
              (2 * ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by
              have hnn : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) - (K : ℝ) ^ ((1 : ℝ) / 2) := by
                have := Real.rpow_le_rpow (Nat.cast_nonneg K) (show (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) by push_cast; linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
                linarith
              exact mul_le_mul_of_nonneg_left hsum_le hnn
      have hneg : ((K + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [show -(1 / 2 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hK1_pos.le, ← one_div]
      rw [hneg]
      have h2 := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
      have hsimp : 2 * (1 / (2 * ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2))) =
          1 / ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        have hpos := Real.rpow_pos_of_pos hK1_pos ((1 : ℝ) / 2)
        field_simp [hpos.ne']
      linarith
    linarith

/-! ## Third-Derivative van der Corput Test -/

/-- General third-derivative van der Corput bound with an explicit shift parameter `R ∈ [1, b - a]`. -/
theorem vanDerCorput_third_deriv_param {f f' f'' f''' : ℝ → ℝ} {a b R : ℕ}
    (hab : a ≤ b) (hR1 : 1 ≤ R) (hRL : R ≤ b - a)
    {lam₃ c : ℝ} (hlam0 : 0 < lam₃) (hc : 1 ≤ c)
    (hf : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f'' (f''' t) t)
    (hf'''_cont : ContinuousOn f''' (Set.Icc (a : ℝ) (b : ℝ)))
    (hbd : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), lam₃ ≤ |f''' t| ∧ |f''' t| ≤ c * lam₃) :
    ‖∑ n ∈ Ioc a b, ePhase (f (n : ℝ))‖ ^ 2 ≤
      2 * ((b - a : ℕ) : ℝ) ^ 2 / (R : ℝ) +
      4 * (20 * c + 20) * (((b - a : ℕ) : ℝ) ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2) +
        2 * ((b - a : ℕ) : ℝ) * (R : ℝ) ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ))) := by
  let L : ℕ := b - a
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hRL_R : (R : ℝ) ≤ (L : ℝ) := by exact_mod_cast hRL
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le hRpos hRL_R
  have hA := weyl_van_der_corput_A hab hR1 (fun n => f (n : ℝ))
  -- For each `d ∈ Icc 1 (R - 1)`, apply `vanDerCorput_second_deriv` to `g_d(t) = f(t + d) - f(t)`
  have hshift_bd : ∀ d ∈ Icc 1 (R - 1),
      ‖∑ n ∈ Ioc a (b - d), ePhase (f ((n + d : ℕ) : ℝ) - f (n : ℝ))‖ ≤
        (20 * c + 20) * ((L : ℝ) * ((d : ℝ) * lam₃) ^ ((1 : ℝ) / 2) +
          ((d : ℝ) * lam₃) ^ (-(1 / 2 : ℝ))) := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdR : d ≤ R - 1 := (mem_Icc.mp hd).2
    have hab_d : a + 1 ≤ b - d := by omega
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    let g : ℝ → ℝ := fun t => f (t + (d : ℝ)) - f t
    let g' : ℝ → ℝ := fun t => f' (t + (d : ℝ)) - f' t
    let g'' : ℝ → ℝ := fun t => f'' (t + (d : ℝ)) - f'' t
    have hsub_ab : ∀ t ∈ Set.Icc (a : ℝ) ((b - d : ℕ) : ℝ),
        t ∈ Set.Icc (a : ℝ) (b : ℝ) ∧ t + (d : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) := by
      intro t ht
      have hbd_cast : ((b - d : ℕ) : ℝ) + (d : ℝ) = (b : ℝ) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : d ≤ b)]
      exact ⟨⟨ht.1, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hg : ∀ t ∈ Set.Icc (a : ℝ) ((b - d : ℕ) : ℝ), HasDerivAt g (g' t) t := by
      intro t ht
      have h1 := (hf (t + (d : ℝ)) (hsub_ab t ht).2).comp t ((hasDerivAt_id t).add_const (d : ℝ))
      simp only [mul_one] at h1
      exact h1.sub (hf t (hsub_ab t ht).1)
    have hg' : ∀ t ∈ Set.Icc (a : ℝ) ((b - d : ℕ) : ℝ), HasDerivAt g' (g'' t) t := by
      intro t ht
      have h1 := (hf' (t + (d : ℝ)) (hsub_ab t ht).2).comp t ((hasDerivAt_id t).add_const (d : ℝ))
      simp only [mul_one] at h1
      exact h1.sub (hf' t (hsub_ab t ht).1)
    have hg''_cont : ContinuousOn g'' (Set.Icc (a : ℝ) ((b - d : ℕ) : ℝ)) := by
      have hf''_cont : ContinuousOn f'' (Set.Icc (a : ℝ) (b : ℝ)) := fun t ht =>
        (hf'' t ht).continuousAt.continuousWithinAt
      have h1 : ContinuousOn (fun t : ℝ => f'' (t + (d : ℝ))) (Set.Icc (a : ℝ) ((b - d : ℕ) : ℝ)) :=
        hf''_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => (hsub_ab t ht).2)
      have h2 : ContinuousOn f'' (Set.Icc (a : ℝ) ((b - d : ℕ) : ℝ)) :=
        hf''_cont.mono (fun t ht => (hsub_ab t ht).1)
      exact h1.sub h2
    have hg''_bd : ∀ t ∈ Set.Icc (a : ℝ) ((b - d : ℕ) : ℝ),
        (d : ℝ) * lam₃ ≤ |g'' t| ∧ |g'' t| ≤ c * ((d : ℝ) * lam₃) := by
      intro t ht
      have ht_lo : (a : ℝ) ≤ t := (hsub_ab t ht).1.1
      have ht_hi : t + (d : ℝ) ≤ (b : ℝ) := (hsub_ab t ht).2.2
      have hlt : t < t + (d : ℝ) := by linarith
      have hcont : ContinuousOn f'' (Set.Icc t (t + (d : ℝ))) := fun u hu =>
        (hf'' u ⟨by linarith [hu.1], by linarith [hu.2]⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo t (t + (d : ℝ)), HasDerivAt f'' (f''' u) u := fun u hu =>
        hf'' u ⟨by linarith [hu.1], by linarith [hu.2]⟩
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope f'' f''' hlt hcont hdiff
      have hξ_mem : ξ ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      have hgd : g'' t = (d : ℝ) * f''' ξ := by
        dsimp only [g'']
        rw [add_sub_cancel_left] at hξ_eq
        rw [hξ_eq]; field_simp [hd_pos.ne']
      rw [hgd, abs_mul, abs_of_pos hd_pos]
      have h3 := hbd ξ hξ_mem
      constructor
      · exact mul_le_mul_of_nonneg_left h3.1 hd_pos.le
      · have := mul_le_mul_of_nonneg_left h3.2 hd_pos.le
        linarith
    have hvdc := vanDerCorput_second_deriv hab_d (mul_pos hd_pos hlam0) hc hg hg' hg''_cont hg''_bd
    have hcongr : (∑ n ∈ Ioc a (b - d), ePhase (f ((n + d : ℕ) : ℝ) - f (n : ℝ))) =
        ∑ n ∈ Ioc a (b - d), Complex.exp (2 * Real.pi * (g (n : ℝ) : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold ePhase; dsimp only [g]
      congr 1; push_cast; ring
    rw [hcongr]
    refine hvdc.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    have hle : ((b - d : ℕ) : ℝ) - (a : ℝ) ≤ (L : ℝ) := by
      dsimp only [L]
      rw [Nat.cast_sub (by omega : d ≤ b), Nat.cast_sub hab]
      linarith
    exact hle
  -- Sum `hshift_bd` over `d ∈ Icc 1 (R - 1)`
  have hsum_d :
      ∑ d ∈ Icc 1 (R - 1), ‖∑ n ∈ Ioc a (b - d), ePhase (f ((n + d : ℕ) : ℝ) - f (n : ℝ))‖ ≤
      (20 * c + 20) * ((L : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2) +
        2 * (R : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 2 : ℝ))) := by
    have h1 : ∀ d ∈ Icc 1 (R - 1),
        (L : ℝ) * ((d : ℝ) * lam₃) ^ ((1 : ℝ) / 2) + ((d : ℝ) * lam₃) ^ (-(1 / 2 : ℝ)) =
        (L : ℝ) * lam₃ ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) +
          lam₃ ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro d hd
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      rw [Real.mul_rpow hd0 hlam0.le, Real.mul_rpow hd0 hlam0.le]
      ring
    calc ∑ d ∈ Icc 1 (R - 1), ‖∑ n ∈ Ioc a (b - d), ePhase (f ((n + d : ℕ) : ℝ) - f (n : ℝ))‖
        ≤ ∑ d ∈ Icc 1 (R - 1), (20 * c + 20) *
            ((L : ℝ) * ((d : ℝ) * lam₃) ^ ((1 : ℝ) / 2) + ((d : ℝ) * lam₃) ^ (-(1 / 2 : ℝ))) :=
          Finset.sum_le_sum hshift_bd
      _ = (20 * c + 20) * ((L : ℝ) * lam₃ ^ ((1 : ℝ) / 2) * (∑ d ∈ Icc 1 (R - 1), (d : ℝ) ^ ((1 : ℝ) / 2)) +
            lam₃ ^ (-(1 / 2 : ℝ)) * (∑ d ∈ Icc 1 (R - 1), (d : ℝ) ^ (-(1 / 2 : ℝ)))) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (20 * c + 20) * ((L : ℝ) * lam₃ ^ ((1 : ℝ) / 2) * ((R - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) +
            lam₃ ^ (-(1 / 2 : ℝ)) * (2 * ((R - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add
            (mul_le_mul_of_nonneg_left (sum_Icc_rpow_half_le (R - 1)) (by positivity))
            (mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_half_le (R - 1)) (by positivity))
      _ ≤ (20 * c + 20) * ((L : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2) +
            2 * (R : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hRm : ((R - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.sub_le R 1
          have h32 : ((R - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ (R : ℝ) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hRm (by norm_num)
          have h12 : ((R - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ (R : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hRm (by norm_num)
          have ha1 := mul_le_mul_of_nonneg_left h32 (show 0 ≤ (L : ℝ) * lam₃ ^ ((1 : ℝ) / 2) by positivity)
          have ha2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 (by norm_num : (0 : ℝ) ≤ 2))
            (Real.rpow_nonneg hlam0.le (-(1 / 2 : ℝ)))
          linarith
  -- Plug `hsum_d` into `hA` and use `(L + R) ≤ 2 L`
  have hLR : (L : ℝ) + (R : ℝ) ≤ 2 * (L : ℝ) := by linarith
  have h1st : ((L : ℝ) + (R : ℝ)) * ((L : ℝ) / (R : ℝ)) ≤ 2 * (L : ℝ) ^ 2 / (R : ℝ) := by
    have := mul_le_mul_of_nonneg_right hLR (show 0 ≤ (L : ℝ) / (R : ℝ) by positivity)
    linarith [show 2 * (L : ℝ) * ((L : ℝ) / (R : ℝ)) = 2 * (L : ℝ) ^ 2 / (R : ℝ) by ring]
  have h2nd_fac : 2 * ((L : ℝ) + (R : ℝ)) / (R : ℝ) ≤ 4 * (L : ℝ) / (R : ℝ) := by
    apply div_le_div_of_nonneg_right _ hRpos.le
    linarith
  have hR32_div : (R : ℝ) ^ ((3 : ℝ) / 2) / (R : ℝ) = (R : ℝ) ^ ((1 : ℝ) / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one (R : ℝ)]
    rw [← Real.rpow_sub hRpos]; norm_num
  have hR12_div : (R : ℝ) ^ ((1 : ℝ) / 2) / (R : ℝ) = (R : ℝ) ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => rhs; rw [← Real.rpow_one (R : ℝ)]
    rw [← Real.rpow_sub hRpos]; norm_num
  have h2nd : (2 * ((L : ℝ) + (R : ℝ)) / (R : ℝ)) *
      ∑ d ∈ Icc 1 (R - 1), ‖∑ n ∈ Ioc a (b - d), ePhase (f ((n + d : ℕ) : ℝ) - f (n : ℝ))‖ ≤
      4 * (20 * c + 20) * ((L : ℝ) ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2) +
        2 * (L : ℝ) * (R : ℝ) ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ))) := by
    calc _ ≤ (4 * (L : ℝ) / (R : ℝ)) *
          ((20 * c + 20) * ((L : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2) +
            2 * (R : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul h2nd_fac hsum_d (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = 4 * (20 * c + 20) * ((L : ℝ) ^ 2 * ((R : ℝ) ^ ((3 : ℝ) / 2) / (R : ℝ)) * lam₃ ^ ((1 : ℝ) / 2) +
            2 * (L : ℝ) * ((R : ℝ) ^ ((1 : ℝ) / 2) / (R : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ))) := by ring
      _ = _ := by rw [hR32_div, hR12_div]
  have hA' : ‖∑ n ∈ Ioc a b, ePhase (f (n : ℝ))‖ ^ 2 ≤
      ((L : ℝ) + (R : ℝ)) * ((L : ℝ) / (R : ℝ)) +
      (2 * ((L : ℝ) + (R : ℝ)) / (R : ℝ)) *
        ∑ d ∈ Icc 1 (R - 1), ‖∑ n ∈ Ioc a (b - d), ePhase (f ((n + d : ℕ) : ℝ) - f (n : ℝ))‖ := by
    simpa only [Nat.cast_add] using hA
  exact hA'.trans (add_le_add h1st h2nd)

private lemma vdc3_combine_sq {S L R lam₃ c : ℝ} (hc : 1 ≤ c) (hL : 0 < L) (hlam : 0 < lam₃)
    (hS : 0 ≤ S)
    (hmain : S ^ 2 ≤ 2 * L ^ 2 / R +
      4 * (20 * c + 20) * (L ^ 2 * R ^ ((1 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2) +
        2 * L * R ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ))))
    (hterm1 : 2 * L ^ 2 / R ≤ 4 * L ^ 2 * lam₃ ^ ((1 : ℝ) / 3))
    (hterm2 : L ^ 2 * R ^ ((1 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2) ≤ L ^ 2 * lam₃ ^ ((1 : ℝ) / 3))
    (hterm3 : 2 * L * R ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ)) ≤ 4 * L * lam₃ ^ (-(1 / 3 : ℝ))) :
    S ≤ (20 * c + 20) * (L * lam₃ ^ ((1 : ℝ) / 6) + L ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ))) := by
  have hC_ge40 : (40 : ℝ) ≤ 20 * c + 20 := by linarith
  have hC_nn : 0 ≤ 20 * c + 20 := by linarith
  have hX_nn : 0 ≤ L ^ 2 * lam₃ ^ ((1 : ℝ) / 3) := by positivity
  have hY_nn : 0 ≤ L * lam₃ ^ (-(1 / 3 : ℝ)) := by positivity
  have hC1 : 4 + 4 * (20 * c + 20) ≤ (20 * c + 20) ^ 2 := by nlinarith
  have hC2 : 16 * (20 * c + 20) ≤ (20 * c + 20) ^ 2 := by nlinarith
  have h23 : 4 * (20 * c + 20) * (L ^ 2 * R ^ ((1 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2) +
      2 * L * R ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ))) ≤
      4 * (20 * c + 20) * (L ^ 2 * lam₃ ^ ((1 : ℝ) / 3) + 4 * L * lam₃ ^ (-(1 / 3 : ℝ))) :=
    mul_le_mul_of_nonneg_left (add_le_add hterm2 hterm3) (by positivity)
  have hstep1 : 2 * L ^ 2 / R +
      4 * (20 * c + 20) * (L ^ 2 * R ^ ((1 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2) +
        2 * L * R ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ))) ≤
      (4 + 4 * (20 * c + 20)) * (L ^ 2 * lam₃ ^ ((1 : ℝ) / 3)) +
      (16 * (20 * c + 20)) * (L * lam₃ ^ (-(1 / 3 : ℝ))) :=
    (add_le_add hterm1 h23).trans_eq (by ring)
  have hstep2 := add_le_add (mul_le_mul_of_nonneg_right hC1 hX_nn) (mul_le_mul_of_nonneg_right hC2 hY_nn)
  have hcomb : S ^ 2 ≤ (20 * c + 20) ^ 2 * (L ^ 2 * lam₃ ^ ((1 : ℝ) / 3) + L * lam₃ ^ (-(1 / 3 : ℝ))) :=
    hmain.trans (hstep1.trans (hstep2.trans_eq (by ring)))
  have hA_sq : (L * lam₃ ^ ((1 : ℝ) / 6)) ^ 2 = L ^ 2 * lam₃ ^ ((1 : ℝ) / 3) := by
    rw [mul_pow, ← Real.rpow_natCast (lam₃ ^ ((1 : ℝ) / 6)) 2, ← Real.rpow_mul hlam.le]; norm_num
  have hB_sq : (L ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ))) ^ 2 = L * lam₃ ^ (-(1 / 3 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hL.le,
      ← Real.rpow_natCast (lam₃ ^ (-(1 / 6 : ℝ))) 2, ← Real.rpow_mul hlam.le]; norm_num
  have hrhs_ge : (20 * c + 20) ^ 2 * (L ^ 2 * lam₃ ^ ((1 : ℝ) / 3) + L * lam₃ ^ (-(1 / 3 : ℝ))) ≤
      ((20 * c + 20) * (L * lam₃ ^ ((1 : ℝ) / 6) + L ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ)))) ^ 2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hcross : 0 ≤ (L * lam₃ ^ ((1 : ℝ) / 6)) * (L ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ))) := by positivity
    nlinarith [hA_sq, hB_sq, hcross]
  exact le_of_sq_le_sq (hcomb.trans hrhs_ge) (by positivity)

/-- Unconditional standard third-derivative van der Corput bound (valid for ALL `lam₃ > 0`!). -/
theorem vanDerCorput_third_deriv_std {f f' f'' f''' : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    {lam₃ c : ℝ} (hlam0 : 0 < lam₃) (hc : 1 ≤ c)
    (hf : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f'' (f''' t) t)
    (hf'''_cont : ContinuousOn f''' (Set.Icc (a : ℝ) (b : ℝ)))
    (hbd : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), lam₃ ≤ |f''' t| ∧ |f''' t| ≤ c * lam₃) :
    ‖∑ n ∈ Ioc a b, ePhase (f (n : ℝ))‖ ≤
      (20 * c + 20) * (((b - a : ℕ) : ℝ) * lam₃ ^ ((1 : ℝ) / 6) +
        ((b - a : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ))) := by
  let L : ℕ := b - a
  have htriv : ‖∑ n ∈ Ioc a b, ePhase (f (n : ℝ))‖ ≤ (L : ℝ) := by
    calc _ ≤ ∑ _n ∈ Ioc a b, (1 : ℝ) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by rw [norm_ePhase])
      _ = (L : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  have hC_ge1 : (1 : ℝ) ≤ 20 * c + 20 := by linarith
  rcases Nat.eq_zero_or_pos L with hL0 | hL_pos
  · have heq : b = a := by omega
    subst heq; simp only [Ioc_eq_empty_of_le le_rfl, sum_empty, norm_zero]
    positivity
  · have hLR_pos : (0 : ℝ) < L := by exact_mod_cast hL_pos
    -- Case 1: `lam₃ ≥ 1` (trivial bound `L ≤ L * lam₃^(1/6)`)
    by_cases hbig : 1 ≤ lam₃
    · have h1 : (L : ℝ) ≤ (L : ℝ) * lam₃ ^ ((1 : ℝ) / 6) :=
        le_mul_of_one_le_right hLR_pos.le (Real.one_le_rpow hbig (by norm_num))
      have h2 : (L : ℝ) * lam₃ ^ ((1 : ℝ) / 6) ≤
          (L : ℝ) * lam₃ ^ ((1 : ℝ) / 6) + (L : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ)) := by
        linarith [show (0 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ)) by positivity]
      exact htriv.trans ((h1.trans h2).trans (le_mul_of_one_le_left (by positivity) hC_ge1))
    -- Case 2: `lam₃ ≤ L^(-3)` (trivial bound `L ≤ L^(1/2) * lam₃^(-1/6)`)
    by_cases hsmall : lam₃ ≤ (L : ℝ) ^ (-(3 : ℝ))
    · have h1 : (L : ℝ) ^ ((1 : ℝ) / 2) ≤ lam₃ ^ (-(1 / 6 : ℝ)) := by
        have hp := Real.rpow_le_rpow_of_nonpos hlam0 hsmall (by norm_num : -(1 / 6 : ℝ) ≤ 0)
        have hrew : ((L : ℝ) ^ (-(3 : ℝ))) ^ (-(1 / 6 : ℝ)) = (L : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_mul hLR_pos.le]; norm_num
        rwa [hrew] at hp
      have h2 : (L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ)) := by
        have hsq : (L : ℝ) ^ ((1 : ℝ) / 2) * (L : ℝ) ^ ((1 : ℝ) / 2) = (L : ℝ) := by
          rw [← Real.rpow_add hLR_pos]; norm_num
        calc (L : ℝ) = (L : ℝ) ^ ((1 : ℝ) / 2) * (L : ℝ) ^ ((1 : ℝ) / 2) := hsq.symm
          _ ≤ (L : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hLR_pos.le _)
      have h3 : (L : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ)) ≤
          (L : ℝ) * lam₃ ^ ((1 : ℝ) / 6) + (L : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ)) := by
        linarith [show (0 : ℝ) ≤ (L : ℝ) * lam₃ ^ ((1 : ℝ) / 6) by positivity]
      exact htriv.trans ((h2.trans h3).trans (le_mul_of_one_le_left (by positivity) hC_ge1))
    -- Case 3: `L^(-3) < lam₃ < 1`, pick `R = ⌊lam₃^(-1/3)⌋₊ ∈ [1, L]`
    push_neg at hbig hsmall
    let t : ℝ := lam₃ ^ (-(1 / 3 : ℝ))
    have ht_ge1 : 1 ≤ t := by
      dsimp only [t]
      rw [show -(1 / 3 : ℝ) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hlam0.le, one_le_inv₀ (Real.rpow_pos_of_pos hlam0 _)]
      exact Real.rpow_le_one hlam0.le hbig.le (by norm_num)
    have ht_leL : t ≤ (L : ℝ) := by
      dsimp only [t]
      have hp := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLR_pos _) hsmall.le (by norm_num : -(1 / 3 : ℝ) ≤ 0)
      have hrew : ((L : ℝ) ^ (-(3 : ℝ))) ^ (-(1 / 3 : ℝ)) = (L : ℝ) := by
        rw [← Real.rpow_mul hLR_pos.le]; norm_num
      rwa [hrew] at hp
    let R : ℕ := ⌊t⌋₊
    have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hlt := Nat.lt_floor_add_one t
      dsimp only [R] at h0
      rw [h0] at hlt; simp at hlt; linarith)
    have hRL : R ≤ L := by
      have : (R : ℝ) ≤ (L : ℝ) := (Nat.floor_le (by linarith)).trans ht_leL
      exact_mod_cast this
    have hR_le_t : (R : ℝ) ≤ t := Nat.floor_le (by linarith)
    have hR_ge_half : t / 2 ≤ (R : ℝ) := by
      have hlt := Nat.lt_floor_add_one t
      have hR1_R : (1 : ℝ) ≤ R := by exact_mod_cast hR1
      linarith
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    have hmain := vanDerCorput_third_deriv_param hab hR1 hRL hlam0 hc hf hf' hf'' hf'''_cont hbd
    -- Simplify the three terms in `hmain` using `t / 2 ≤ R ≤ t` and `t = lam₃^(-1/3)`
    have ht_inv : 1 / t = lam₃ ^ ((1 : ℝ) / 3) := by
      dsimp only [t]; rw [show -(1 / 3 : ℝ) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hlam0.le, one_div, inv_inv]
    have ht_half : t ^ ((1 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2) = lam₃ ^ ((1 : ℝ) / 3) := by
      dsimp only [t]
      rw [← Real.rpow_mul hlam0.le, ← Real.rpow_add hlam0]; norm_num
    have ht_neghalf : (t / 2) ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ)) ≤ 2 * lam₃ ^ (-(1 / 3 : ℝ)) := by
      have h1 : (t / 2) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ ((1 : ℝ) / 2) * t ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by positivity),
          show -(1 / 2 : ℝ) = -((1 : ℝ) / 2) by ring,
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
        ring
      have h2 : t ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ)) = lam₃ ^ (-(1 / 3 : ℝ)) := by
        dsimp only [t]
        rw [← Real.rpow_mul hlam0.le, ← Real.rpow_add hlam0]; norm_num
      have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)
      rw [h1, mul_assoc, h2]
      exact mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hlam0.le _)
    have hterm1 : 2 * (L : ℝ) ^ 2 / (R : ℝ) ≤ 4 * (L : ℝ) ^ 2 * lam₃ ^ ((1 : ℝ) / 3) := by
      calc 2 * (L : ℝ) ^ 2 / (R : ℝ) ≤ 2 * (L : ℝ) ^ 2 / (t / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) hR_ge_half
        _ = 4 * (L : ℝ) ^ 2 * (1 / t) := by ring
        _ = 4 * (L : ℝ) ^ 2 * lam₃ ^ ((1 : ℝ) / 3) := by rw [ht_inv]
    have hterm2 : (L : ℝ) ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2) ≤
        (L : ℝ) ^ 2 * lam₃ ^ ((1 : ℝ) / 3) := by
      have hR12 : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ t ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hR_pos.le hR_le_t (by norm_num)
      calc _ ≤ (L : ℝ) ^ 2 * (t ^ ((1 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR12 (by positivity)) (by positivity)
        _ = (L : ℝ) ^ 2 * lam₃ ^ ((1 : ℝ) / 3) := by rw [ht_half]
    have hterm3 : 2 * (L : ℝ) * (R : ℝ) ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ)) ≤
        4 * (L : ℝ) * lam₃ ^ (-(1 / 3 : ℝ)) := by
      have hRn12 : (R : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (t / 2) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hR_ge_half (by norm_num)
      calc _ = 2 * (L : ℝ) * ((R : ℝ) ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ 2 * (L : ℝ) * ((t / 2) ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRn12 (by positivity)) (by positivity)
        _ ≤ 2 * (L : ℝ) * (2 * lam₃ ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left ht_neghalf (by positivity)
        _ = 4 * (L : ℝ) * lam₃ ^ (-(1 / 3 : ℝ)) := by ring
    exact vdc3_combine_sq hc hLR_pos hlam0 (norm_nonneg _) hmain hterm1 hterm2 hterm3

/-! ## Specialization to `f(t) = A t² + B t^γ` -/

private lemma hasDerivAt_quad_rpow_triple {a b : ℕ} (ha : 1 ≤ a) {γ A B : ℝ} :
    (∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      HasDerivAt (fun x => A * x ^ 2 + B * x ^ γ) (2 * A * t + B * γ * t ^ (γ - 1)) t) ∧
    (∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      HasDerivAt (fun x => 2 * A * x + B * γ * x ^ (γ - 1)) (2 * A + B * γ * (γ - 1) * t ^ (γ - 2)) t) ∧
    (∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      HasDerivAt (fun x => 2 * A + B * γ * (γ - 1) * x ^ (γ - 2))
        (B * γ * (γ - 1) * (γ - 2) * t ^ (γ - 3)) t) ∧
    ContinuousOn (fun x => B * γ * (γ - 1) * (γ - 2) * x ^ (γ - 3)) (Set.Icc (a : ℝ) (b : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha_pos ht.1).ne'
    have h1 : HasDerivAt (fun x : ℝ => A * x ^ 2) (2 * A * t) t :=
      ((hasDerivAt_pow 2 t).const_mul A).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => B * x ^ γ) (B * γ * t ^ (γ - 1)) t :=
      ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl ht0)).const_mul B).congr_deriv (by ring)
    exact h1.add h2
  · intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha_pos ht.1).ne'
    have h1 : HasDerivAt (fun x : ℝ => 2 * A * x) (2 * A) t :=
      ((hasDerivAt_id' t).const_mul (2 * A)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => B * γ * x ^ (γ - 1)) (B * γ * (γ - 1) * t ^ (γ - 2)) t :=
      ((Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl ht0)).const_mul (B * γ)).congr_deriv
        (by rw [show γ - 1 - 1 = γ - 2 by ring]; ring)
    exact h1.add h2
  · intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha_pos ht.1).ne'
    have h1 : HasDerivAt (fun _ : ℝ => 2 * A) 0 t := hasDerivAt_const t (2 * A)
    have h2 : HasDerivAt (fun x : ℝ => B * γ * (γ - 1) * x ^ (γ - 2))
        (B * γ * (γ - 1) * (γ - 2) * t ^ (γ - 3)) t :=
      ((Real.hasDerivAt_rpow_const (p := γ - 2) (Or.inl ht0)).const_mul (B * γ * (γ - 1))).congr_deriv
        (by rw [show γ - 2 - 1 = γ - 3 by ring]; ring)
    exact (h1.add h2).congr_deriv (by ring)
  · refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht => ?_)
    exact Or.inl (lt_of_lt_of_le ha_pos ht.1).ne'

/-- Exact third-derivative van der Corput bound for `f(t) = A * t^2 + B * t^γ` on `Ioc a b`
with `1 ≤ a ≤ b`, `B ≠ 0`, `γ ∈ (0, 1)`, and `b ≤ K * a` (so `|f'''|` varies by at most `K^3`). -/
theorem quad_rpow_vdc3_std {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {γ A B K : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : B ≠ 0) (hK : 1 ≤ K)
    (hba : (b : ℝ) ≤ K * (a : ℝ)) :
    let lam₃ : ℝ := |B| * γ * (1 - γ) * (2 - γ) * (b : ℝ) ^ (γ - 3)
    ‖∑ n ∈ Ioc a b, ePhase (A * (n : ℝ) ^ 2 + B * (n : ℝ) ^ γ)‖ ≤
      (20 * K ^ 3 + 20) * (((b - a : ℕ) : ℝ) * lam₃ ^ ((1 : ℝ) / 6) +
        ((b - a : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ))) := by
  intro lam₃
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hB_pos : 0 < |B| := abs_pos.mpr hB
  have hlam0 : 0 < lam₃ := by
    dsimp only [lam₃]
    have h1 : 0 < 1 - γ := sub_pos.mpr hγ1
    have h2 : 0 < 2 - γ := by linarith only [hγ1]
    positivity
  have hc : 1 ≤ K ^ 3 := one_le_pow₀ hK
  obtain ⟨hf, hf', hf'', hf'''_cont⟩ := hasDerivAt_quad_rpow_triple (a := a) (b := b) ha (γ := γ) (A := A) (B := B)
  have hbd : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      lam₃ ≤ |B * γ * (γ - 1) * (γ - 2) * t ^ (γ - 3)| ∧
      |B * γ * (γ - 1) * (γ - 2) * t ^ (γ - 3)| ≤ K ^ 3 * lam₃ := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have hf_abs : |B * γ * (γ - 1) * (γ - 2) * t ^ (γ - 3)| =
        |B| * γ * (1 - γ) * (2 - γ) * t ^ (γ - 3) := by
      have h1 : |γ - 1| = 1 - γ := by rw [abs_of_neg (sub_neg.mpr hγ1)]; ring
      have h2 : |γ - 2| = 2 - γ := by rw [abs_of_neg (by linarith only [hγ1])]; ring
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hγ0, h1, h2,
        abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    rw [hf_abs]
    have hC_nn : 0 ≤ |B| * γ * (1 - γ) * (2 - γ) := by
      have h1 : 0 < 1 - γ := sub_pos.mpr hγ1
      have h2 : 0 < 2 - γ := by linarith only [hγ1]
      positivity
    have hγ3_le : γ - 3 ≤ 0 := by linarith only [hγ1]
    constructor
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht_pos ht.2 hγ3_le) hC_nn
    · have ht_pow : t ^ (γ - 3) ≤ K ^ 3 * (b : ℝ) ^ (γ - 3) := by
        have h1 : t ^ (γ - 3) ≤ (a : ℝ) ^ (γ - 3) :=
          Real.rpow_le_rpow_of_nonpos ha_pos ht.1 hγ3_le
        have h2 : (K * (a : ℝ)) ^ (γ - 3) ≤ (b : ℝ) ^ (γ - 3) :=
          Real.rpow_le_rpow_of_nonpos hb_pos hba hγ3_le
        have h3 : (K * (a : ℝ)) ^ (γ - 3) = K ^ (γ - 3) * (a : ℝ) ^ (γ - 3) :=
          Real.mul_rpow (by linarith only [hK]) ha_pos.le
        have h4 : K ^ (-(3 : ℝ)) ≤ K ^ (γ - 3) :=
          Real.rpow_le_rpow_of_exponent_le hK (by linarith only [hγ0])
        have hmul : K ^ (-(3 : ℝ)) * (a : ℝ) ^ (γ - 3) ≤ (b : ℝ) ^ (γ - 3) :=
          (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ha_pos.le _)).trans (h3 ▸ h2)
        have h5 := mul_le_mul_of_nonneg_left hmul (pow_nonneg (by linarith only [hK] : (0 : ℝ) ≤ K) 3)
        have hcancel : K ^ 3 * (K ^ (-(3 : ℝ)) * (a : ℝ) ^ (γ - 3)) = (a : ℝ) ^ (γ - 3) := by
          rw [← mul_assoc, ← Real.rpow_natCast K 3, ← Real.rpow_add (by linarith only [hK] : 0 < K)]
          norm_num
        exact h1.trans (hcancel.symm.trans_le h5)
      exact (mul_le_mul_of_nonneg_left ht_pow hC_nn).trans_eq (by dsimp only [lam₃]; ring)
  have hres := vanDerCorput_third_deriv_std
    (f := fun x => A * x ^ 2 + B * x ^ γ)
    (f' := fun x => 2 * A * x + B * γ * x ^ (γ - 1))
    (f'' := fun x => 2 * A + B * γ * (γ - 1) * x ^ (γ - 2))
    (f''' := fun x => B * γ * (γ - 1) * (γ - 2) * x ^ (γ - 3))
    (lam₃ := lam₃) (c := K ^ 3)
    hab hlam0 hc hf hf' hf'' hf'''_cont hbd
  exact hres

/-- Optimal dyadic third-derivative van der Corput bound on `Ioc (X/2) X` for
`f(n) = α * n² + h * n^γ` with `1 ≤ |h| ≤ X^(1 - γ)` using shift parameter `R = ⌊(X - X/2)/4⌋₊`. -/
theorem quad_rpow_dyadic_majorant_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {X : ℕ} (hX : 16 ≤ X) (α : ℝ) {h : ℤ} (hh0 : h ≠ 0)
    (hh_le : |(h : ℝ)| ≤ (X : ℝ) ^ (1 - γ)) :
    ‖∑ n ∈ Ioc (X / 2) X, ePhase (α * (n : ℝ) ^ 2 + (h : ℝ) * (n : ℝ) ^ γ)‖ ≤
      (400 / Real.sqrt (γ * (1 - γ) * (2 - γ))) *
        (X : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ) / 4) * |(h : ℝ)| ^ (-(1 / 4 : ℝ)) := by
  let a : ℕ := X / 2
  let b : ℕ := X
  let L : ℕ := b - a
  let R : ℕ := L / 4
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
  have hab : a ≤ b := by dsimp only [a, b]; omega
  have hL_ge : 8 ≤ L := by dsimp only [L, a, b]; omega
  have hR1 : 1 ≤ R := by dsimp only [R]; omega
  have hRL : R ≤ L := Nat.div_le_self L 4
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX_ge1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL_le_X : (L : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show L ≤ X by omega)
  have hL_ge_half : (X : ℝ) / 2 ≤ (L : ℝ) := by
    have : X ≤ 2 * L := by dsimp only [L, a, b]; omega
    have : (X : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast this
    linarith
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hR_le_X : (R : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show R ≤ X by omega)
  have hR_ge_X16 : (X : ℝ) / 16 ≤ (R : ℝ) := by
    have : X ≤ 16 * R := by dsimp only [R, L, a, b]; omega
    have : (X : ℝ) ≤ 16 * (R : ℝ) := by exact_mod_cast this
    linarith
  have hK : (b : ℝ) ≤ 3 * (a : ℝ) := by
    have : X ≤ 3 * (X / 2) := by omega
    exact_mod_cast this
  have hγ_c_pos : 0 < γ * (1 - γ) * (2 - γ) := by
    have : 0 < 1 - γ := by linarith
    have : 0 < 2 - γ := by linarith
    positivity
  have hγ_c_le : γ * (1 - γ) * (2 - γ) ≤ 2 := by
    have h1 : γ * (1 - γ) ≤ 1 := by nlinarith
    have h2 : 0 ≤ γ * (1 - γ) := by nlinarith
    nlinarith
  have hh_ge1 : (1 : ℝ) ≤ |(h : ℝ)| := by
    have : (1 : ℤ) ≤ |h| := by
      rcases lt_or_gt_of_ne hh0 with hlt | hgt
      · rw [abs_of_neg hlt]; omega
      · rw [abs_of_pos hgt]; omega
    exact_mod_cast this
  have hh_pos : 0 < |(h : ℝ)| := by linarith
  let cγ : ℝ := γ * (1 - γ) * (2 - γ)
  let lam₃ : ℝ := |(h : ℝ)| * cγ * (X : ℝ) ^ (γ - 3)
  have hlam0 : 0 < lam₃ := by dsimp only [lam₃]; positivity
  -- Apply `vanDerCorput_third_deriv_param` with `c = 27` (`3^3`)
  let f : ℝ → ℝ := fun t => α * t ^ 2 + (h : ℝ) * t ^ γ
  let f' : ℝ → ℝ := fun t => 2 * α * t + (h : ℝ) * γ * t ^ (γ - 1)
  let f'' : ℝ → ℝ := fun t => 2 * α + (h : ℝ) * γ * (γ - 1) * t ^ (γ - 2)
  let f''' : ℝ → ℝ := fun t => (h : ℝ) * γ * (γ - 1) * (γ - 2) * t ^ (γ - 3)
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hf : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha_pos ht.1).ne'
    have h1 : HasDerivAt (fun x : ℝ => α * x ^ 2) (2 * α * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul α using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => (h : ℝ) * x ^ γ) ((h : ℝ) * γ * t ^ (γ - 1)) t := by
      convert (Real.hasDerivAt_rpow_const (p := γ) (Or.inl ht0)).const_mul (h : ℝ) using 1; ring
    exact h1.add h2
  have hf' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha_pos ht.1).ne'
    have h1 : HasDerivAt (fun x : ℝ => 2 * α * x) (2 * α) t := by
      simpa [mul_one] using (hasDerivAt_id' t).const_mul (2 * α)
    have h2 : HasDerivAt (fun x : ℝ => (h : ℝ) * γ * x ^ (γ - 1))
        ((h : ℝ) * γ * (γ - 1) * t ^ (γ - 2)) t := by
      convert (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl ht0)).const_mul ((h : ℝ) * γ) using 1
      rw [show γ - 1 - 1 = γ - 2 by ring]; ring
    exact h1.add h2
  have hf'' : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f'' (f''' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha_pos ht.1).ne'
    have h1 : HasDerivAt (fun _ : ℝ => 2 * α) 0 t := hasDerivAt_const t (2 * α)
    have h2 : HasDerivAt (fun x : ℝ => (h : ℝ) * γ * (γ - 1) * x ^ (γ - 2))
        ((h : ℝ) * γ * (γ - 1) * (γ - 2) * t ^ (γ - 3)) t := by
      convert (Real.hasDerivAt_rpow_const (p := γ - 2) (Or.inl ht0)).const_mul ((h : ℝ) * γ * (γ - 1)) using 1
      rw [show γ - 2 - 1 = γ - 3 by ring]; ring
    convert h1.add h2 using 1; ring
  have hf'''_cont : ContinuousOn f''' (Set.Icc (a : ℝ) (b : ℝ)) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht =>
      Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')
  have hbd : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), lam₃ ≤ |f''' t| ∧ |f''' t| ≤ 27 * lam₃ := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have habs : |f''' t| = |(h : ℝ)| * cγ * t ^ (γ - 3) := by
      dsimp only [f''', cγ]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hγ0,
        abs_of_neg (by linarith : γ - 1 < 0), abs_of_neg (by linarith : γ - 2 < 0),
        abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
      ring
    rw [habs]
    constructor
    · dsimp only [lam₃]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht_pos ht.2 (by linarith)) (by positivity)
    · dsimp only [lam₃]
      have ht_pow : t ^ (γ - 3) ≤ 27 * (X : ℝ) ^ (γ - 3) := by
        have h1 : t ^ (γ - 3) ≤ (a : ℝ) ^ (γ - 3) :=
          Real.rpow_le_rpow_of_nonpos ha_pos ht.1 (by linarith)
        have h2 : (3 * (a : ℝ)) ^ (γ - 3) ≤ (X : ℝ) ^ (γ - 3) :=
          Real.rpow_le_rpow_of_nonpos hX_pos hK (by linarith)
        have h3 : (3 * (a : ℝ)) ^ (γ - 3) = (3 : ℝ) ^ (γ - 3) * (a : ℝ) ^ (γ - 3) :=
          Real.mul_rpow (by norm_num) ha_pos.le
        have h4 : (3 : ℝ) ^ (-(3 : ℝ)) ≤ (3 : ℝ) ^ (γ - 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h33 : (27 : ℝ) * (3 : ℝ) ^ (-(3 : ℝ)) = 1 := by
          rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]; norm_num
        have hmul : (3 : ℝ) ^ (-(3 : ℝ)) * (a : ℝ) ^ (γ - 3) ≤ (X : ℝ) ^ (γ - 3) :=
          (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ha_pos.le _)).trans (h3.symm.le.trans h2)
        have h5 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 27)
        rw [← mul_assoc, h33, one_mul] at h5
        exact h1.trans h5
      have := mul_le_mul_of_nonneg_left ht_pow (show 0 ≤ |(h : ℝ)| * cγ by positivity)
      linarith
  have hmain := vanDerCorput_third_deriv_param hab hR1 hRL hlam0 (by norm_num : (1 : ℝ) ≤ 27)
    hf hf' hf'' hf'''_cont hbd
  -- Bound each of the 3 terms in `hmain` by a multiple of `(1/cγ) * X^((3 + 1 - γ)/2) * |h|^(-1/2)`
  let T : ℝ := (X : ℝ) ^ ((3 : ℝ) / 2 + (1 - γ) / 2) * |(h : ℝ)| ^ (-(1 / 2 : ℝ))
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  -- Note `X^(3/2) ≤ T` because `|h| ≤ X^(1 - γ)`
  have hX32_le_T : (X : ℝ) ^ ((3 : ℝ) / 2) ≤ T := by
    dsimp only [T]
    have hh_pow : (X : ℝ) ^ (-((1 - γ) / 2)) ≤ |(h : ℝ)| ^ (-(1 / 2 : ℝ)) := by
      have hp := Real.rpow_le_rpow_of_nonpos hh_pos hh_le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hrew : ((X : ℝ) ^ (1 - γ)) ^ (-(1 / 2 : ℝ)) = (X : ℝ) ^ (-((1 - γ) / 2)) := by
        rw [← Real.rpow_mul hX_pos.le]; congr 1; ring
      rwa [hrew] at hp
    calc (X : ℝ) ^ ((3 : ℝ) / 2)
        = (X : ℝ) ^ ((3 : ℝ) / 2 + (1 - γ) / 2) * (X : ℝ) ^ (-((1 - γ) / 2)) := by
          rw [← Real.rpow_add hX_pos]; congr 1; ring
      _ ≤ (X : ℝ) ^ ((3 : ℝ) / 2 + (1 - γ) / 2) * |(h : ℝ)| ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hh_pow (Real.rpow_nonneg hX_pos.le _)
  -- Term 1: `2 L^2 / R ≤ 32 X ≤ 32 X^(3/2) ≤ 32 T`
  have ht1 : 2 * (L : ℝ) ^ 2 / (R : ℝ) ≤ 32 * T := by
    have hX_le_X32 : (X : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 2) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    calc 2 * (L : ℝ) ^ 2 / (R : ℝ)
        ≤ 2 * (X : ℝ) ^ 2 / ((X : ℝ) / 16) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_pos.le hL_le_X 2) (by norm_num))
            (by positivity) hR_ge_X16
      _ = 32 * (X : ℝ) := by field_simp [hX_pos.ne']; ring
      _ ≤ 32 * (X : ℝ) ^ ((3 : ℝ) / 2) := by linarith
      _ ≤ 32 * T := by linarith
  -- Term 2: `L^2 * R^(1/2) * lam₃^(1/2) ≤ 2 * X^(3/2) ≤ 2 * T`
  have ht2 : (L : ℝ) ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2) ≤ 2 * T := by
    have hlam_pow : lam₃ ^ ((1 : ℝ) / 2) ≤ 2 * (X : ℝ) ^ (-(1 : ℝ)) := by
      have hlam_le : lam₃ ≤ 2 * (X : ℝ) ^ (-(2 : ℝ)) := by
        dsimp only [lam₃]
        calc |(h : ℝ)| * cγ * (X : ℝ) ^ (γ - 3)
            ≤ (X : ℝ) ^ (1 - γ) * 2 * (X : ℝ) ^ (γ - 3) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hh_le hγ_c_le hγ_c_pos.le (Real.rpow_nonneg hX_pos.le _))
                (Real.rpow_nonneg hX_pos.le _)
          _ = 2 * ((X : ℝ) ^ (1 - γ) * (X : ℝ) ^ (γ - 3)) := by ring
          _ = 2 * (X : ℝ) ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hX_pos]; congr 2; ring
      calc lam₃ ^ ((1 : ℝ) / 2)
          ≤ (2 * (X : ℝ) ^ (-(2 : ℝ))) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hlam0.le hlam_le (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * ((X : ℝ) ^ (-(2 : ℝ))) ^ ((1 : ℝ) / 2) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hX_pos.le _)
        _ ≤ 2 * (X : ℝ) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_mul hX_pos.le, show (-(2 : ℝ)) * ((1 : ℝ) / 2) = -(1 : ℝ) by norm_num]
            have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
              simpa only [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)
            exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX_pos.le _)
    have hLR_bd : (L : ℝ) ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((5 : ℝ) / 2) := by
      have h1 : (L : ℝ) ^ 2 ≤ (X : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; exact pow_le_pow_left₀ hL_pos.le hL_le_X 2
      have h2 : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hR_pos.le hR_le_X (by norm_num)
      calc _ ≤ (X : ℝ) ^ (2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (X : ℝ) ^ ((5 : ℝ) / 2) := by rw [← Real.rpow_add hX_pos]; norm_num
    calc _ ≤ (X : ℝ) ^ ((5 : ℝ) / 2) * (2 * (X : ℝ) ^ (-(1 : ℝ))) :=
          mul_le_mul hLR_bd hlam_pow (by positivity) (by positivity)
      _ = 2 * ((X : ℝ) ^ ((5 : ℝ) / 2) * (X : ℝ) ^ (-(1 : ℝ))) := by ring
      _ = 2 * (X : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hX_pos]; norm_num
      _ ≤ 2 * T := by linarith
  -- Term 3: `2 * L * R^(-1/2) * lam₃^(-1/2) ≤ 8 / √cγ * T`
  have ht3 : 2 * (L : ℝ) * (R : ℝ) ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ)) ≤
      (8 / Real.sqrt cγ) * T := by
    have hR_neg : (R : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 4 * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hp := Real.rpow_le_rpow_of_nonpos (by positivity) hR_ge_X16 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have h16 : ((X : ℝ) / 16) ^ (-(1 / 2 : ℝ)) = 4 * (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hX_pos.le (by positivity),
          show -(1 / 2 : ℝ) = -((1 : ℝ) / 2) by ring,
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ (16 : ℝ)⁻¹),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 16), inv_inv]
        have h4 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
          rw [← Real.sqrt_eq_rpow]; norm_num
        rw [h4]; ring
      rwa [h16] at hp
    have hlam_neg : lam₃ ^ (-(1 / 2 : ℝ)) =
        (1 / Real.sqrt cγ) * |(h : ℝ)| ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 - γ) / 2) := by
      dsimp only [lam₃]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hX_pos.le _),
        Real.mul_rpow hh_pos.le hγ_c_pos.le,
        ← Real.rpow_mul hX_pos.le, show (γ - 3) * -(1 / 2 : ℝ) = (3 - γ) / 2 by ring,
        show -(1 / 2 : ℝ) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hγ_c_pos.le,
        ← Real.sqrt_eq_rpow, one_div]
      ring
    calc 2 * (L : ℝ) * (R : ℝ) ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ))
        ≤ 2 * (X : ℝ) * (4 * (X : ℝ) ^ (-(1 / 2 : ℝ))) *
            ((1 / Real.sqrt cγ) * |(h : ℝ)| ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 - γ) / 2)) := by
          rw [← hlam_neg]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlam0.le _)
          exact mul_le_mul (by linarith) hR_neg (by positivity) (by positivity)
      _ = (8 / Real.sqrt cγ) * (((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 - γ) / 2)) *
            |(h : ℝ)| ^ (-(1 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = (8 / Real.sqrt cγ) * T := by
          dsimp only [T]
          rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
          congr 3; ring
  -- Notice `1 / √cγ ≤ 1 / cγ`? Wait: `cγ ≤ 2`, so `1 ≤ 2 / cγ` and `1 / √cγ ≤ 2 / cγ`!
  -- Actually `√cγ ≤ √2 ≤ 2`, so `1 ≤ 2 / √cγ` AND `1 / √cγ ≤ √2 / cγ` -> we want `400 / √cγ` squared = `160000 / cγ`!
  have hsq_c : Real.sqrt cγ ≤ 2 := by
    have : Real.sqrt cγ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
    have h4 : Real.sqrt 4 = 2 := by norm_num
    linarith
  have h1_le_c : (1 : ℝ) ≤ 2 / cγ := by
    rw [le_div_iff₀ hγ_c_pos]; linarith
  have h1_le_sqc : 1 / Real.sqrt cγ ≤ 2 / cγ := by
    have hpos : 0 < Real.sqrt cγ := Real.sqrt_pos.mpr hγ_c_pos
    rw [div_le_div_iff₀ hpos hγ_c_pos]
    calc 1 * cγ = Real.sqrt cγ * Real.sqrt cγ := by rw [one_mul, Real.mul_self_sqrt hγ_c_pos.le]
      _ ≤ 2 * Real.sqrt cγ := mul_le_mul_of_nonneg_right hsq_c hpos.le
  have htot_sq : ‖∑ n ∈ Ioc (X / 2) X, ePhase (α * (n : ℝ) ^ 2 + (h : ℝ) * (n : ℝ) ^ γ)‖ ^ 2 ≤
      ((400 / Real.sqrt cγ) * (X : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ) / 4) *
        |(h : ℝ)| ^ (-(1 / 4 : ℝ))) ^ 2 := by
    have hrhs_eq : ((400 / Real.sqrt cγ) * (X : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ) / 4) *
        |(h : ℝ)| ^ (-(1 / 4 : ℝ))) ^ 2 = (160000 / cγ) * T := by
      dsimp only [T]
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hγ_c_pos.le,
        ← Real.rpow_natCast ((X : ℝ) ^ ((3 : ℝ) / 4 + (1 - γ) / 4)) 2, ← Real.rpow_mul hX_pos.le,
        ← Real.rpow_natCast (|(h : ℝ)| ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hh_pos.le]
      have h1 : ((3 : ℝ) / 4 + (1 - γ) / 4) * ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 + (1 - γ) / 2 := by push_cast; ring
      have h2 : (-(1 / 4 : ℝ)) * ((2 : ℕ) : ℝ) = -(1 / 2 : ℝ) := by push_cast; ring
      rw [h1, h2]; ring
    rw [hrhs_eq]
    have hconst : (32 : ℝ) + 4 * (20 * 27 + 20) * (2 + 8 / Real.sqrt cγ) ≤ 160000 / cγ := by
      have h27 : (4 : ℝ) * (20 * 27 + 20) = 2240 := by norm_num
      have h8 : 8 / Real.sqrt cγ = 8 * (1 / Real.sqrt cγ) := by ring
      have h16 : 160000 / cγ = 80000 * (2 / cγ) := by ring
      rw [h27, h8, h16]
      linarith only [h1_le_c, h1_le_sqc]
    have hmain' : ‖∑ n ∈ Ioc (X / 2) X, ePhase (α * (n : ℝ) ^ 2 + (h : ℝ) * (n : ℝ) ^ γ)‖ ^ 2 ≤
        (32 + 4 * (20 * 27 + 20) * (2 + 8 / Real.sqrt cγ)) * T := by
      have h1 : 2 * (L : ℝ) ^ 2 / (R : ℝ) +
          4 * (20 * 27 + 20) * ((L : ℝ) ^ 2 * (R : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ ((1 : ℝ) / 2) +
            2 * (L : ℝ) * (R : ℝ) ^ (-(1 / 2 : ℝ)) * lam₃ ^ (-(1 / 2 : ℝ))) ≤
          32 * T + 4 * (20 * 27 + 20) * (2 * T + (8 / Real.sqrt cγ) * T) :=
        (add_le_add ht1 (mul_le_mul_of_nonneg_left (add_le_add ht2 ht3) (by norm_num)))
      exact hmain.trans (h1.trans_eq (by ring))
    exact hmain'.trans (mul_le_mul_of_nonneg_right hconst hT_pos.le)
  exact le_of_sq_le_sq htot_sq (by positivity)

end

end Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares
