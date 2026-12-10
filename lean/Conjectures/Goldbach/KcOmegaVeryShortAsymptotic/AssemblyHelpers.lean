import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.Basic
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.ShortParseval
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcsChar
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcs
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsPrep
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsTools
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcs

/-!
# Final Assembly for `KcOmegaVeryShortAsymptotic`

Combines:
- `small_omega_short_interval` (`Basic.lean`),
- `short_interval_parseval` (`ShortParseval.lean`),
- `minor_arc_short_interval_L2` (`MinorArcs.lean`),
- `major_arc_main_eval` (`MajorArcs.lean`),
- `hGRH` (`SingleN2sSelberg.GRHProp`) and `hSD` (Selberg-Delange coefficient asymptotic)
to prove the exact statement of `Conjectures.Goldbach.KcOmegaVeryShortAsymptotic`.
-/

namespace KcOmegaVeryShortAsymptotic.Assembly

open Finset Real Complex MeasureTheory Set Filter Topology
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
open KcOmegaVeryShortAsymptotic.MinorArcs KcOmegaVeryShortAsymptotic.MajorArcs
open scoped BigOperators Classical

noncomputable section

/-! ### Helper lemmas for Assembly -/

/-- For a squarefree positive integer `m`, `Ω(m) = ω(m)`. -/
lemma cardFactors_eq_primeFactors_card_of_squarefree {m : ℕ} (hm : 1 ≤ m) (hsf : Squarefree m) :
    ArithmeticFunction.cardFactors m = m.primeFactors.card := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hm1
      let k : ℕ := m / p
      have hmul : p * k = m := Nat.mul_div_cancel' hpd
      have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
      have hk_lt : k < m := Nat.div_lt_self (by omega) hp.one_lt
      have hndvd : ¬ (p ∣ k) := by
        intro hd
        have hsq : p * p ∣ m := by rw [← hmul]; exact mul_dvd_mul_left p hd
        exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hsq))
      have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hndvd
      have hsfk : Squarefree k := (Nat.squarefree_mul hcop).mp (hmul.symm ▸ hsf) |>.2
      have hcf : ArithmeticFunction.cardFactors m = 1 + ArithmeticFunction.cardFactors k := by
        rw [← hmul, ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega), ArithmeticFunction.cardFactors_apply_prime hp]
      have hpf : m.primeFactors.card = 1 + k.primeFactors.card := by
        rw [← hmul, Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors,
            Finset.singleton_union, Finset.card_insert_of_notMem (fun h => hndvd (Nat.dvd_of_mem_primeFactors h))]
        omega
      rw [hcf, hpf, ih k hk_lt hk1 hsfk]

/-- Positive lower bound on `Real.Gamma (1 + ξ)` for `ξ ∈ [0, R + 1]`. -/
lemma gamma_lower_bound (R : ℝ) (hR : 0 < R) :
    ∃ g_min : ℝ, 0 < g_min ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ R + 1 → g_min ≤ Real.Gamma (1 + ξ) := by
  have hcont : ContinuousOn (fun ξ : ℝ => Real.Gamma (1 + ξ)) (Set.Icc 0 (R + 1)) := by
    intro ξ hξ
    have hne : ∀ m : ℕ, 1 + ξ ≠ -(m : ℝ) := fun m => by linarith [hξ.1, Nat.cast_nonneg (α := ℝ) m]
    have hca : ContinuousAt Real.Gamma (1 + ξ) := (Real.differentiableAt_Gamma hne).continuousAt
    have hcomp : ContinuousAt (fun x : ℝ => Real.Gamma (1 + x)) ξ :=
      hca.comp (continuousAt_const.add continuousAt_id)
    exact hcomp.continuousWithinAt
  obtain ⟨ξ₀, hξ₀_mem, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by linarith)) hcont
  refine ⟨Real.Gamma (1 + ξ₀), Real.Gamma_pos_of_pos (by linarith [hξ₀_mem.1]), fun ξ h0 h1 => ?_⟩
  exact hmin ⟨h0, h1⟩

/-- Uniform upper bound on the finite Euler product `Gb N ξ y` for `0 ≤ ξ ≤ R + 1`. -/
lemma euler_Gb_bound (R : ℝ) (hR : 0 < R) :
    ∃ C_Gb : ℝ, 0 < C_Gb ∧ ∀ (N : ℕ) (ξ : ℝ), 0 ≤ ξ → ξ ≤ R + 1 →
      ∀ y : ℕ, 0 ≤ Gb N ξ y ∧ Gb N ξ y ≤ C_Gb := by
  let P0 : ℕ := ⌈2 * R + 10⌉₊ + 10
  let Bsmall : ℝ := 1 + 2 * (R + 1)
  have hBsmall1 : 1 ≤ Bsmall := by dsimp [Bsmall]; linarith
  refine ⟨Bsmall ^ P0 * Real.exp (2 * (R + 1)), by positivity, ?_⟩
  intro N ξ hξ0 hξ1 y
  unfold Gb
  have hfac_nn : ∀ p ∈ (Finset.range y).filter Nat.Prime,
      0 ≤ Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phib N ξ p := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    refine mul_nonneg (Real.exp_pos _).le ?_
    unfold Phib
    by_cases h1 : Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N)
    · rw [if_pos h1]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hden : (0 : ℝ) < ((p : ℝ) - 2) * (p : ℝ) := by nlinarith
      have hnum : (0 : ℝ) ≤ ((p : ℝ) - 1) * ξ := by nlinarith
      have : 0 ≤ ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * (p : ℝ)) := div_nonneg hnum hden.le
      linarith
    · rw [if_neg h1]
      by_cases h2 : p = 2
      · rw [if_pos h2]; split_ifs <;> norm_num
      · rw [if_neg h2]; norm_num
  refine ⟨Finset.prod_nonneg hfac_nn, ?_⟩
  -- Split product into p < P0 and P0 ≤ p
  let S := (Finset.range y).filter Nat.Prime
  let S1 := S.filter (fun p => p < P0)
  let S2 := S.filter (fun p => ¬ (p < P0))
  have hsplit : ∏ p ∈ S, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phib N ξ p =
      (∏ p ∈ S1, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phib N ξ p) *
      (∏ p ∈ S2, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phib N ξ p) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun p => p < P0) _).symm
  rw [hsplit]
  have hS1_bd : ∏ p ∈ S1, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phib N ξ p ≤ Bsmall ^ P0 := by
    have hle : ∀ p ∈ S1, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phib N ξ p ≤ Bsmall := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hexp1 : Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hlog0 : Real.log (1 - 1 / (p : ℝ)) ≤ 0 :=
          Real.log_nonpos (by have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2; linarith)
            (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
        nlinarith
      have hphi_le : Phib N ξ p ≤ Bsmall := by
        unfold Phib; dsimp [Bsmall]
        by_cases h1 : Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N)
        · rw [if_pos h1]
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
          have hrat : ((p : ℝ) - 1) / (((p : ℝ) - 2) * (p : ℝ)) ≤ 2 := by
            rw [div_le_iff₀ (by nlinarith)]; nlinarith
          have hrew : ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * (p : ℝ)) =
              (((p : ℝ) - 1) / (((p : ℝ) - 2) * (p : ℝ))) * ξ := by ring
          rw [hrew]; nlinarith
        · rw [if_neg h1]
          by_cases h2 : p = 2
          · rw [if_pos h2]; split_ifs <;> linarith
          · rw [if_neg h2]; linarith
      have hphi_nn : 0 ≤ Phib N ξ p :=
        nonneg_of_mul_nonneg_right (hfac_nn p (Finset.mem_filter.mp hp).1) (Real.exp_pos _)
      exact (mul_le_of_le_one_left hphi_nn hexp1).trans hphi_le
    calc _ ≤ ∏ _p ∈ S1, Bsmall := prod_le_prod_real S1 _ _ (fun p hp => hfac_nn p (Finset.mem_filter.mp hp).1) hle
      _ = Bsmall ^ S1.card := Finset.prod_const _
      _ ≤ Bsmall ^ P0 := pow_le_pow_right₀ hBsmall1 (by
          have hsub : S1 ⊆ Finset.range P0 := fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range]))
  have hS2_bd : ∏ p ∈ S2, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phib N ξ p ≤ Real.exp (2 * (R + 1)) := by
    have hfac_exp : ∀ p ∈ S2,
        Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phib N ξ p ≤
          Real.exp (ξ * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) := by
      intro p hp
      have hp_ge : P0 ≤ p := by have := (Finset.mem_filter.mp hp).2; omega
      have hp10 : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 10 ≤ p by dsimp [P0] at hp_ge; omega)
      have hlog_le : Real.log (1 - 1 / (p : ℝ)) ≤ -(1 / (p : ℝ)) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 1 / (p : ℝ) by
          have : 1 / (p : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hp10; linarith)
        linarith
      have hexp1 : Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) ≤ Real.exp (-(ξ / (p : ℝ))) :=
        Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_left hlog_le hξ0
          linarith [show ξ * -(1 / (p : ℝ)) = -(ξ / (p : ℝ)) by ring])
      have hphi_le : Phib N ξ p ≤ Real.exp (ξ / (p : ℝ) + ξ * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) := by
        have h1 : Phib N ξ p ≤ 1 + ξ / (p : ℝ) + ξ * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) := by
          unfold Phib
          by_cases h1 : Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N)
          · rw [if_pos h1]
            have hdiff : ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * (p : ℝ)) - ξ / (p : ℝ) =
                ξ / (((p : ℝ) - 2) * (p : ℝ)) := by
              have hp0 : (p : ℝ) ≠ 0 := by linarith
              have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
              field_simp [hp0, hp2]; ring
            have hbound : 1 / (((p : ℝ) - 2) * (p : ℝ)) ≤ 1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) := by
              have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
              have hne2 : (p : ℝ) - 2 ≠ 0 := by linarith
              have heq : 1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) = 1 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
                field_simp [hne1, hne2]; ring
              rw [heq]
              exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
            have h2' : ξ / (((p : ℝ) - 2) * (p : ℝ)) ≤ ξ * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) := by
              rw [div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_left hbound hξ0
            linarith
          · rw [if_neg h1, if_neg (show p ≠ 2 by dsimp [P0] at hp_ge; omega)]
            have hsub_nn : 0 ≤ 1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) := by
              have := one_div_le_one_div_of_le (show (0 : ℝ) < (p : ℝ) - 2 by linarith) (by linarith : (p : ℝ) - 2 ≤ (p : ℝ) - 1)
              linarith
            have : 0 ≤ ξ / (p : ℝ) := div_nonneg hξ0 (by linarith)
            nlinarith
        exact h1.trans (by linarith [Real.add_one_le_exp (ξ / (p : ℝ) + ξ * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)))])
      have hphi_nn : 0 ≤ Phib N ξ p :=
        nonneg_of_mul_nonneg_right (hfac_nn p (Finset.mem_filter.mp hp).1) (Real.exp_pos _)
      calc Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phib N ξ p
          ≤ Real.exp (-(ξ / (p : ℝ))) * Real.exp (ξ / (p : ℝ) + ξ * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) :=
            mul_le_mul hexp1 hphi_le hphi_nn (Real.exp_pos _).le
        _ = Real.exp (ξ * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) := by rw [← Real.exp_add]; congr 1; ring
    have hsum_tele : ∑ p ∈ S2, (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) ≤ 1 := by
      have hsub : S2 ⊆ Finset.Icc 3 (y + 3) := by
        intro p hp
        have hp_lt : p < y := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have hp_ge : P0 ≤ p := by have := (Finset.mem_filter.mp hp).2; omega
        exact Finset.mem_Icc.mpr ⟨by dsimp [P0] at hp_ge; omega, by omega⟩
      have h1 : ∑ p ∈ S2, (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) ≤
          ∑ n ∈ Finset.Icc 3 (y + 3), (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
          have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have := one_div_le_one_div_of_le (show (0 : ℝ) < (n : ℝ) - 2 by linarith) (by linarith : (n : ℝ) - 2 ≤ (n : ℝ) - 1)
          linarith
      have htele : ∀ m : ℕ, 3 ≤ m →
          ∑ n ∈ Finset.Icc 3 m, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) = 1 - 1 / ((m : ℝ) - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
        | succ k hk ih =>
          have hI : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega), ih]
          push_cast; ring
      rw [htele (y + 3) (by omega)] at h1
      have hnn : 0 ≤ 1 / (((y + 3 : ℕ) : ℝ) - 1) := by
        have : (3 : ℝ) ≤ ((y + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ y + 3 by omega)
        exact div_nonneg zero_le_one (by linarith)
      linarith
    calc _ ≤ ∏ p ∈ S2, Real.exp (ξ * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) :=
          prod_le_prod_real S2 _ _ (fun p hp => hfac_nn p (Finset.mem_filter.mp hp).1) hfac_exp
      _ = Real.exp (∑ p ∈ S2, ξ * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) := (Real.exp_sum _ _).symm
      _ = Real.exp (ξ * ∑ p ∈ S2, (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (2 * (R + 1)) := Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul hS1_bd hS2_bd (Finset.prod_nonneg fun p hp => hfac_nn p (Finset.mem_filter.mp hp).1) (by positivity)

/-- Uniform upper bound on the finite Euler product `G N ξ y` for `0 ≤ ξ ≤ R1g` when `∀ p ≤ R, p ∣ N`. -/
lemma euler_G_bound (R : ℝ) (hR : 0 < R) :
    let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}
    let R1g : ℝ := (R + (R + (pR : ℝ)) / 2) / 2
    ∃ C_G : ℝ, 0 < C_G ∧ ∀ (N : ℕ) (ξ : ℝ), 0 ≤ ξ → ξ ≤ R1g →
      (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → p ∣ N) →
      ∀ y : ℕ, 0 ≤ G N ξ y ∧ G N ξ y ≤ C_G := by
  intro pR R1g
  have hne : {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}.Nonempty := by
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (⌈R⌉₊ + 1)
    refine ⟨p, hp, ?_⟩
    have h1 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have h2 : (⌈R⌉₊ + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    linarith
  have hpR_mem : pR.Prime ∧ R < (pR : ℝ) := Nat.sInf_mem hne
  have hgap : 0 < (pR : ℝ) - R1g := by dsimp [R1g]; linarith [hpR_mem.2]
  have hgap2 : ∀ (N : ℕ) (p : ℕ), Nat.Prime p → ¬ (p ∣ N) → (∀ q : ℕ, Nat.Prime q → (q : ℝ) ≤ R → q ∣ N) →
      (pR : ℝ) ≤ (p : ℝ) := by
    intro N p hp hndvd hdiv
    have hgt : R < (p : ℝ) := by
      by_contra hle; push Not at hle; exact hndvd (hdiv p hp hle)
    exact_mod_cast Nat.sInf_le (show p ∈ {q : ℕ | Nat.Prime q ∧ R < (q : ℝ)} from ⟨hp, hgt⟩)
  let P0 : ℕ := ⌈4 * R1g + 10⌉₊ + 10
  let Bsmall : ℝ := 1 + 2 * (R1g + 1) / ((pR : ℝ) - R1g) + 2 / max ((pR : ℝ) - R1g) 1
  have hR1g_pos : 0 < R1g := by dsimp [R1g]; linarith [hpR_mem.2]
  have hBsmall1 : 1 ≤ Bsmall := by
    dsimp [Bsmall]
    have : 0 ≤ 2 * (R1g + 1) / ((pR : ℝ) - R1g) + 2 / max ((pR : ℝ) - R1g) 1 := by positivity
    linarith
  refine ⟨Bsmall ^ P0 * Real.exp (4 * (R1g + 1) ^ 2 + 4 * (R1g + 1)), by positivity, ?_⟩
  intro N ξ hξ0 hξ1 hdiv y
  unfold G
  have hfac_nn : ∀ p ∈ (Finset.range y).filter Nat.Prime,
      0 ≤ Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phi N ξ p := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    refine mul_nonneg (Real.exp_pos _).le ?_
    unfold Phi
    by_cases h1 : Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N)
    · rw [if_pos h1]
      have hpR_le := hgap2 N p hpp h1.2.2 hdiv
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hden : 0 < ((p : ℝ) - 2) * ((p : ℝ) - ξ) := mul_pos (by linarith) (by linarith)
      have : 0 ≤ ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * ((p : ℝ) - ξ)) := div_nonneg (by nlinarith) hden.le
      linarith
    · rw [if_neg h1]
      by_cases h2 : p = 2
      · rw [if_pos h2]
        by_cases hev : Even N
        · rw [if_pos hev]; norm_num
        · rw [if_neg hev]
          have hnot2 : ¬ (2 ∣ N) := fun hd => hev (even_iff_two_dvd.mpr hd)
          have hpR_le : (pR : ℝ) ≤ 2 := by simpa using hgap2 N 2 Nat.prime_two hnot2 hdiv
          exact div_nonneg zero_le_one (by linarith)
      · rw [if_neg h2]; norm_num
  refine ⟨Finset.prod_nonneg hfac_nn, ?_⟩
  let S := (Finset.range y).filter Nat.Prime
  let S1 := S.filter (fun p => p < P0)
  let S2 := S.filter (fun p => ¬ (p < P0))
  have hsplit : ∏ p ∈ S, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phi N ξ p =
      (∏ p ∈ S1, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phi N ξ p) *
      (∏ p ∈ S2, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phi N ξ p) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun p => p < P0) _).symm
  rw [hsplit]
  have hS1_bd : ∏ p ∈ S1, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phi N ξ p ≤ Bsmall ^ P0 := by
    have hle : ∀ p ∈ S1, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phi N ξ p ≤ Bsmall := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hexp1 : Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hlog0 : Real.log (1 - 1 / (p : ℝ)) ≤ 0 :=
          Real.log_nonpos (by have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2; linarith)
            (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
        nlinarith
      have hphi_le : Phi N ξ p ≤ Bsmall := by
        unfold Phi; dsimp [Bsmall]
        by_cases h1 : Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N)
        · rw [if_pos h1]
          have hpR_le := hgap2 N p hpp h1.2.2 hdiv
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
          have h1' : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          have h2' : ξ / ((p : ℝ) - ξ) ≤ (R1g + 1) / ((pR : ℝ) - R1g) :=
            div_le_div₀ (by linarith) (by linarith) hgap (by linarith)
          have hrew : ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * ((p : ℝ) - ξ)) =
              (((p : ℝ) - 1) / ((p : ℝ) - 2)) * (ξ / ((p : ℝ) - ξ)) := (div_mul_div_comm _ _ _ _).symm
          rw [hrew]
          have h3' := mul_le_mul h1' h2' (div_nonneg hξ0 (by linarith)) (by norm_num)
          have h3'' : 2 * ((R1g + 1) / ((pR : ℝ) - R1g)) = 2 * (R1g + 1) / ((pR : ℝ) - R1g) := by ring
          have hnn : 0 ≤ 2 / max ((pR : ℝ) - R1g) 1 := by positivity
          linarith
        · rw [if_neg h1]
          by_cases h2 : p = 2
          · rw [if_pos h2]
            by_cases hev : Even N
            · rw [if_pos hev]
              have : 0 ≤ 2 * (R1g + 1) / ((pR : ℝ) - R1g) + 2 / max ((pR : ℝ) - R1g) 1 := by positivity
              linarith
            · rw [if_neg hev]
              have hnot2 : ¬ (2 ∣ N) := fun hd => hev (even_iff_two_dvd.mpr hd)
              have hpR_le : (pR : ℝ) ≤ 2 := by simpa using hgap2 N 2 Nat.prime_two hnot2 hdiv
              have hinv : 1 / (2 - ξ) ≤ 1 / ((pR : ℝ) - R1g) :=
                one_div_le_one_div_of_le hgap (by linarith)
              have hle2 : 1 / ((pR : ℝ) - R1g) ≤ 2 * (R1g + 1) / ((pR : ℝ) - R1g) :=
                div_le_div_of_nonneg_right (by linarith) hgap.le
              have hnn : 0 ≤ 2 / max ((pR : ℝ) - R1g) 1 := by positivity
              linarith
          · rw [if_neg h2]
            have : 0 ≤ 2 * (R1g + 1) / ((pR : ℝ) - R1g) + 2 / max ((pR : ℝ) - R1g) 1 := by positivity
            linarith
      have hphi_nn : 0 ≤ Phi N ξ p := by
        have h := hfac_nn p (Finset.mem_filter.mp hp).1
        exact nonneg_of_mul_nonneg_right h (Real.exp_pos _)
      exact (mul_le_of_le_one_left hphi_nn hexp1).trans hphi_le
    calc _ ≤ ∏ _p ∈ S1, Bsmall := prod_le_prod_real S1 _ _ (fun p hp => hfac_nn p (Finset.mem_filter.mp hp).1) hle
      _ = Bsmall ^ S1.card := Finset.prod_const _
      _ ≤ Bsmall ^ P0 := pow_le_pow_right₀ hBsmall1 (by
          have hsub : S1 ⊆ Finset.range P0 := fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range]))
  have hS2_bd : ∏ p ∈ S2, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phi N ξ p ≤
      Real.exp (4 * (R1g + 1) ^ 2 + 4 * (R1g + 1)) := by
    let K : ℝ := 4 * (R1g + 1) ^ 2 + 4 * (R1g + 1)
    have hKpos : 0 < K := by dsimp [K]; positivity
    have hfac_exp : ∀ p ∈ S2,
        Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phi N ξ p ≤
          Real.exp (K * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) := by
      intro p hp
      have hp_ge : P0 ≤ p := by have := (Finset.mem_filter.mp hp).2; omega
      have hp10 : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 10 ≤ p by dsimp [P0] at hp_ge; omega)
      have hp_4R : 4 * R1g + 10 ≤ (p : ℝ) := by
        have h1 : (⌈4 * R1g + 10⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show ⌈4 * R1g + 10⌉₊ ≤ p by dsimp [P0] at hp_ge; omega)
        linarith [Nat.le_ceil (4 * R1g + 10)]
      have hlog_le : Real.log (1 - 1 / (p : ℝ)) ≤ -(1 / (p : ℝ)) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 1 / (p : ℝ) by
          have : 1 / (p : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hp10; linarith)
        linarith
      have hexp1 : Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) ≤ Real.exp (-(ξ / (p : ℝ))) :=
        Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_left hlog_le hξ0
          linarith [show ξ * -(1 / (p : ℝ)) = -(ξ / (p : ℝ)) by ring])
      have hdiff_id : 1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) = 1 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
        have h1 : (p : ℝ) - 2 ≠ 0 := by linarith
        have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [h1, h2]; ring
      have hphi_le : Phi N ξ p ≤ Real.exp (ξ / (p : ℝ) + K * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) := by
        have h1 : Phi N ξ p ≤ 1 + ξ / (p : ℝ) + K * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) := by
          unfold Phi
          by_cases h1 : Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N)
          · rw [if_pos h1]
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
            have hpξ : (p : ℝ) - ξ ≠ 0 := by linarith
            have hsub_eq : ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * ((p : ℝ) - ξ)) - ξ / (p : ℝ) =
                ξ * ((p : ℝ) + ((p : ℝ) - 2) * ξ) / ((p : ℝ) * ((p : ℝ) - 2) * ((p : ℝ) - ξ)) := by
              field_simp [hp0, hp2, hpξ]; ring
            rw [hdiff_id]
            have hnum : ξ * ((p : ℝ) + ((p : ℝ) - 2) * ξ) ≤ (R1g * (1 + R1g)) * (p : ℝ) := by
              have h1' : (p : ℝ) + ((p : ℝ) - 2) * ξ ≤ (1 + R1g) * (p : ℝ) := by nlinarith
              have h2' := mul_le_mul hξ1 h1' (by nlinarith) hR1g_pos.le
              linarith
            have hden : (1 / 2 : ℝ) * (p : ℝ) * (((p : ℝ) - 2) * ((p : ℝ) - 1)) ≤
                (p : ℝ) * ((p : ℝ) - 2) * ((p : ℝ) - ξ) := by
              have hlt : ((p : ℝ) - 1) / 2 ≤ (p : ℝ) - ξ := by linarith
              have hmul := mul_le_mul_of_nonneg_left hlt (show 0 ≤ (p : ℝ) * ((p : ℝ) - 2) by nlinarith)
              linarith
            have hden1_pos : 0 < (p : ℝ) * ((p : ℝ) - 2) * ((p : ℝ) - ξ) :=
              mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
            have hden2_pos : 0 < ((p : ℝ) - 2) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
            have hquot : ξ * ((p : ℝ) + ((p : ℝ) - 2) * ξ) / ((p : ℝ) * ((p : ℝ) - 2) * ((p : ℝ) - ξ)) ≤
                K / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
              rw [div_le_div_iff₀ hden1_pos hden2_pos]
              have hK2 : 2 * (R1g * (1 + R1g)) ≤ K := by dsimp [K]; nlinarith
              have hA : ξ * ((p : ℝ) + ((p : ℝ) - 2) * ξ) * (((p : ℝ) - 2) * ((p : ℝ) - 1)) ≤
                  (R1g * (1 + R1g)) * (p : ℝ) * (((p : ℝ) - 2) * ((p : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_right hnum hden2_pos.le
              have hB : (R1g * (1 + R1g)) * (p : ℝ) * (((p : ℝ) - 2) * ((p : ℝ) - 1)) ≤
                  K * ((1 / 2 : ℝ) * (p : ℝ) * (((p : ℝ) - 2) * ((p : ℝ) - 1))) := by
                have hnn : 0 ≤ (p : ℝ) * (((p : ℝ) - 2) * ((p : ℝ) - 1)) := mul_nonneg (by linarith) hden2_pos.le
                have := mul_le_mul_of_nonneg_right (show R1g * (1 + R1g) ≤ K * (1 / 2) by linarith) hnn
                linarith
              have hC : K * ((1 / 2 : ℝ) * (p : ℝ) * (((p : ℝ) - 2) * ((p : ℝ) - 1))) ≤
                  K * ((p : ℝ) * ((p : ℝ) - 2) * ((p : ℝ) - ξ)) :=
                mul_le_mul_of_nonneg_left hden hKpos.le
              linarith
            rw [mul_one_div]; linarith
          · rw [if_neg h1, if_neg (show p ≠ 2 by dsimp [P0] at hp_ge; omega), hdiff_id]
            have : 0 ≤ ξ / (p : ℝ) := div_nonneg hξ0 (by linarith)
            have : 0 ≤ K * (1 / (((p : ℝ) - 2) * ((p : ℝ) - 1))) :=
              mul_nonneg hKpos.le (one_div_nonneg.mpr (mul_nonneg (by linarith) (by linarith)))
            linarith
        exact h1.trans (by linarith [Real.add_one_le_exp (ξ / (p : ℝ) + K * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)))])
      have hphi_nn : 0 ≤ Phi N ξ p := nonneg_of_mul_nonneg_right (hfac_nn p (Finset.mem_filter.mp hp).1) (Real.exp_pos _)
      calc Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * Phi N ξ p
          ≤ Real.exp (-(ξ / (p : ℝ))) * Real.exp (ξ / (p : ℝ) + K * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) :=
            mul_le_mul hexp1 hphi_le hphi_nn (Real.exp_pos _).le
        _ = Real.exp (K * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) := by rw [← Real.exp_add]; congr 1; ring
    have hsum_tele : ∑ p ∈ S2, (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) ≤ 1 := by
      have hsub : S2 ⊆ Finset.Icc 3 (y + 3) := by
        intro p hp
        have hp_lt : p < y := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have hp_ge : P0 ≤ p := by have := (Finset.mem_filter.mp hp).2; omega
        exact Finset.mem_Icc.mpr ⟨by dsimp [P0] at hp_ge; omega, by omega⟩
      have h1 : ∑ p ∈ S2, (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) ≤
          ∑ n ∈ Finset.Icc 3 (y + 3), (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
          have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have := one_div_le_one_div_of_le (show (0 : ℝ) < (n : ℝ) - 2 by linarith) (by linarith : (n : ℝ) - 2 ≤ (n : ℝ) - 1)
          linarith
      have htele : ∀ m : ℕ, 3 ≤ m →
          ∑ n ∈ Finset.Icc 3 m, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) = 1 - 1 / ((m : ℝ) - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
        | succ k hk ih =>
          have hI : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega), ih]
          push_cast; ring
      rw [htele (y + 3) (by omega)] at h1
      have hnn : 0 ≤ 1 / (((y + 3 : ℕ) : ℝ) - 1) := by
        have : (3 : ℝ) ≤ ((y + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ y + 3 by omega)
        exact div_nonneg zero_le_one (by linarith)
      linarith
    calc _ ≤ ∏ p ∈ S2, Real.exp (K * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) :=
          prod_le_prod_real S2 _ _ (fun p hp => hfac_nn p (Finset.mem_filter.mp hp).1) hfac_exp
      _ = Real.exp (K * ∑ p ∈ S2, (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1))) := by rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ Real.exp K := Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul hS1_bd hS2_bd (Finset.prod_nonneg fun p hp => hfac_nn p (Finset.mem_filter.mp hp).1) (by positivity)

/-- Missing elements of `[1, N - 1]` with `Ω(m) = j` (and squarefree if `sqfree`) not in `M_good`
are either `Y_sm`-smooth or divisible by `q^2` for some prime `q > Y_sm`. -/
lemma card_missing_M_good_le {X j N : ℕ} {Y_sm : ℝ} {sqfree : Bool}
    (hN2X : N ≤ 2 * X) (hY2 : 2 ≤ Y_sm) :
    (((Finset.Icc 1 (N - 1)).filter (fun m =>
        ArithmeticFunction.cardFactors m = j ∧ (sqfree = true → Squarefree m) ∧
        m ∉ M_good X Y_sm j sqfree)).card : ℝ) ≤
      ((smoothSet (2 * X) Y_sm).card : ℝ) + 4 * (X : ℝ) / Y_sm := by
  let S_miss := (Finset.Icc 1 (N - 1)).filter (fun m =>
    ArithmeticFunction.cardFactors m = j ∧ (sqfree = true → Squarefree m) ∧ m ∉ M_good X Y_sm j sqfree)
  let S_sq := (Finset.Icc 1 (2 * X)).filter (fun m => ∃ q : ℕ, q.Prime ∧ Y_sm < (q : ℝ) ∧ q ^ 2 ∣ m)
  have hsub : S_miss ⊆ smoothSet (2 * X) Y_sm ∪ S_sq := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hmN⟩, hΩ, hsf, hnot⟩
    rw [Finset.mem_union]
    by_cases hsm : (maxPrimeFactor m : ℝ) ≤ Y_sm
    · left
      unfold smoothSet
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩, ?_⟩
      exact (maxPrimeFactor_le_iff (by linarith)).mp hsm
    · right
      push Not at hsm
      have hm2 : 2 ≤ m := by
        by_contra hlt; push Not at hlt; have : m = 1 := by omega
        subst this; simp [maxPrimeFactor] at hsm; linarith
      have hsq_dvd : (maxPrimeFactor m) ^ 2 ∣ m := by
        by_contra hnsq
        apply hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩, hΩ, hsf, hsm, hnsq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩,
        maxPrimeFactor m, maxPrimeFactor_prime hm2, hsm, hsq_dvd⟩
  have hcard : (S_miss.card : ℝ) ≤ ((smoothSet (2 * X) Y_sm).card : ℝ) + (S_sq.card : ℝ) := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast this
  have hsq_bd := card_large_prime_sq_dvd (2 * X) hY2
  have hrew : 2 * ((2 * X : ℕ) : ℝ) / Y_sm = 4 * (X : ℝ) / Y_sm := by push_cast; ring
  rw [hrew] at hsq_bd
  linarith

set_option maxHeartbeats 800000 in
/-- Pointwise transfer from `F_j / log N` to `piJb j N` (`sqfree = true`) or `piJ j N` (`sqfree = false`). -/
lemma pi_vs_weighted_F_j {X M₀ R_tent j N : ℕ} {Y_sm : ℝ} {sqfree : Bool}
    (hX : 1000 ≤ X) (hM₀ : 500 ≤ M₀) (hRcov : 2 * X ≤ 2 ^ (R_tent + 1) * M₀)
    (hXN : X ≤ N) (hN2X : N ≤ 2 * X) (h4M₀ : 4 * M₀ ≤ X) (hY2 : 2 ≤ Y_sm)
    (hlog_half : Real.log (N : ℝ) / 2 ≤ Real.log ((2 * M₀ : ℕ) : ℝ)) :
    let F_j : ℝ := ∑ m ∈ (M_good X Y_sm j sqfree).filter (fun m => m < N),
      phiTotal M₀ R_tent (N - m) * ArithmeticFunction.vonMangoldt (N - m)
    |((if sqfree = true then piJb j N else piJ j N : ℕ) : ℝ) - F_j / Real.log (N : ℝ)| ≤
      ((smoothSet (2 * X) Y_sm).card : ℝ) + 4 * (X : ℝ) / Y_sm +
      3 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ) + 2) + 2 * (M₀ : ℝ) +
      2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * (F_j / Real.log (N : ℝ)) := by
  intro F_j
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  -- Rewrite pi_target as card of {m ∈ Icc 1 (N-1) : (N - m).Prime ∧ Ω(m) = j ∧ (sqfree → Squarefree m)}
  let P_all := (Finset.Icc 1 (N - 1)).filter (fun m =>
    Nat.Prime (N - m) ∧ ArithmeticFunction.cardFactors m = j ∧ (sqfree = true → Squarefree m))
  let P_good := (M_good X Y_sm j sqfree).filter (fun m => m < N ∧ Nat.Prime (N - m))
  have hpi_eq : (if sqfree = true then piJb j N else piJ j N) = P_all.card := by
    cases sqfree
    · simp only [Bool.false_eq_true, ↓reduceIte, piJ, P_all]
      refine Finset.card_bij (fun p _ => N - p) ?_ ?_ ?_
      · intro p hp; rw [Finset.mem_filter, Finset.mem_range] at hp
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hpp : p.Prime := hp.2.1
        have hp2 : 2 ≤ p := hpp.two_le
        have hsub : N - (N - p) = p := by omega
        exact ⟨⟨by omega, by omega⟩, hsub.symm ▸ hpp, hp.2.2, fun h => h.elim⟩
      · intro p₁ h₁ p₂ h₂ heq
        rw [Finset.mem_filter, Finset.mem_range] at h₁ h₂; omega
      · intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm
        refine ⟨N - m, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, hm.2.1, ?_⟩
        rw [show N - (N - m) = m by omega]; exact hm.2.2.1
    · simp only [↓reduceIte, piJb, P_all]
      refine Finset.card_bij (fun p _ => N - p) ?_ ?_ ?_
      · intro p hp; rw [Finset.mem_filter, Finset.mem_range] at hp
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hpp : p.Prime := hp.2.1
        have hp2 : 2 ≤ p := hpp.two_le
        have hsub : N - (N - p) = p := by omega
        refine ⟨⟨by omega, by omega⟩, hsub.symm ▸ hpp, ?_, fun _ => hp.2.2.1⟩
        rw [cardFactors_eq_primeFactors_card_of_squarefree (by omega) hp.2.2.1]
        exact hp.2.2.2
      · intro p₁ h₁ p₂ h₂ heq
        rw [Finset.mem_filter, Finset.mem_range] at h₁ h₂; omega
      · intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm
        refine ⟨N - m, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_range]
        have hsf : Squarefree m := hm.2.2.2 trivial
        have hcf := cardFactors_eq_primeFactors_card_of_squarefree hm.1.1 hsf
        rw [show N - (N - m) = m by omega]
        exact ⟨by omega, hm.2.1, hsf, hcf.symm.trans hm.2.2.1⟩
  -- Step 1: |P_all.card - P_good.card| ≤ card_missing_M_good_le
  have hstep1 : |(P_all.card : ℝ) - (P_good.card : ℝ)| ≤
      ((smoothSet (2 * X) Y_sm).card : ℝ) + 4 * (X : ℝ) / Y_sm := by
    have hsub_pg : P_good ⊆ P_all := by
      intro m hm; rw [Finset.mem_filter, M_good, Finset.mem_filter, Finset.mem_Icc] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.1.1.1, by omega⟩, hm.2.2, hm.1.2.1, hm.1.2.2.1⟩
    have hsdiff_sub : P_all \ P_good ⊆ (Finset.Icc 1 (N - 1)).filter (fun m =>
        ArithmeticFunction.cardFactors m = j ∧ (sqfree = true → Squarefree m) ∧ m ∉ M_good X Y_sm j sqfree) := by
      intro m hm; rw [Finset.mem_sdiff, Finset.mem_filter] at hm
      refine Finset.mem_filter.mpr ⟨hm.1.1, hm.1.2.2.1, hm.1.2.2.2, fun hM => hm.2 ?_⟩
      exact Finset.mem_filter.mpr ⟨hM, by have := (Finset.mem_Icc.mp hm.1.1).2; omega, hm.1.2.1⟩
    have hcard_eq : (P_all.card : ℝ) - (P_good.card : ℝ) = ((P_all \ P_good).card : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card hsub_pg
      have hR : ((P_all \ P_good).card : ℝ) + (P_good.card : ℝ) = (P_all.card : ℝ) := by exact_mod_cast this
      linarith
    rw [hcard_eq, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr (Finset.card_le_card hsdiff_sub)).trans (card_missing_M_good_le hN2X hY2)
  -- Step 2: Compare P_good.card with F_prime / log N (prime terms in F_j)
  let F_prime : ℝ := ∑ m ∈ P_good, phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ)
  have hF_nn : 0 ≤ F_j := Finset.sum_nonneg fun m _ =>
    mul_nonneg (phiTotal_nonneg _ _ _) ArithmeticFunction.vonMangoldt_nonneg
  have hF_prime_le : F_prime ≤ F_j := by
    dsimp [F_prime, F_j]
    have hsub : P_good ⊆ (M_good X Y_sm j sqfree).filter (fun m => m < N) := by
      intro m hm; rw [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.1⟩
    have heq : ∑ m ∈ P_good, phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) =
        ∑ m ∈ P_good, phiTotal M₀ R_tent (N - m) * ArithmeticFunction.vonMangoldt (N - m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hm).2.2]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
      mul_nonneg (phiTotal_nonneg _ _ _) ArithmeticFunction.vonMangoldt_nonneg
  -- Step 2a: Non-prime terms in F_j / log N ≤ 3 √(2 X) log(2 X + 2)
  have hstep2a : |F_j / Real.log (N : ℝ) - F_prime / Real.log (N : ℝ)| ≤
      3 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ) + 2) := by
    have hdiff : F_j - F_prime = ∑ m ∈ ((M_good X Y_sm j sqfree).filter (fun m => m < N)).filter (fun m => ¬ Nat.Prime (N - m)),
        phiTotal M₀ R_tent (N - m) * ArithmeticFunction.vonMangoldt (N - m) := by
      dsimp [F_j, F_prime]
      rw [← Finset.sum_filter_add_sum_filter_not ((M_good X Y_sm j sqfree).filter (fun m => m < N)) (fun m => Nat.Prime (N - m))]
      have hsame : ((M_good X Y_sm j sqfree).filter (fun m => m < N)).filter (fun m => Nat.Prime (N - m)) = P_good := by
        ext m; simp [P_good, and_assoc]
      rw [hsame]
      have hterm : ∑ m ∈ P_good, phiTotal M₀ R_tent (N - m) * ArithmeticFunction.vonMangoldt (N - m) =
          ∑ m ∈ P_good, phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun m hm => by rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hm).2.2]
      rw [hterm]; ring
    rw [← sub_div, hdiff, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun m _ =>
      mul_nonneg (phiTotal_nonneg _ _ _) ArithmeticFunction.vonMangoldt_nonneg) hlogN_pos.le)]
    rw [Finset.sum_div]
    -- Map m ↦ N - m injectively into (Icc 2 (2 * X)).filter (¬ Prime)
    let S_np := ((M_good X Y_sm j sqfree).filter (fun m => m < N)).filter (fun m => ¬ Nat.Prime (N - m))
    calc ∑ m ∈ S_np, phiTotal M₀ R_tent (N - m) * ArithmeticFunction.vonMangoldt (N - m) / Real.log (N : ℝ)
        ≤ ∑ m ∈ S_np.filter (fun m => 2 ≤ N - m),
            ArithmeticFunction.vonMangoldt (N - m) / Real.log ((N - m : ℕ) : ℝ) := by
          have hdrop1 : ∑ m ∈ S_np, phiTotal M₀ R_tent (N - m) * ArithmeticFunction.vonMangoldt (N - m) / Real.log (N : ℝ) =
              ∑ m ∈ S_np.filter (fun m => 2 ≤ N - m),
                phiTotal M₀ R_tent (N - m) * ArithmeticFunction.vonMangoldt (N - m) / Real.log (N : ℝ) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
            have hmN : m < N := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            have h1 : N - m = 1 := by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hm, by omega⟩)
            rw [h1, ArithmeticFunction.vonMangoldt_apply_one]; simp
          rw [hdrop1]
          refine Finset.sum_le_sum fun m hm => ?_
          have h2 : 2 ≤ N - m := (Finset.mem_filter.mp hm).2
          have hlog_pos : 0 < Real.log ((N - m : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N - m by omega))
          have hlog_le : Real.log ((N - m : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (show N - m ≤ N by omega))
          have hphi1 : phiTotal M₀ R_tent (N - m) * ArithmeticFunction.vonMangoldt (N - m) ≤
              ArithmeticFunction.vonMangoldt (N - m) :=
            mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (phiTotal_le_one (by omega))
          exact (div_le_div_of_nonneg_right hphi1 hlogN_pos.le).trans
            (div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hlog_pos hlog_le)
      _ ≤ ∑ n ∈ (Finset.Icc 2 (2 * X)).filter (fun n => ¬ Nat.Prime n),
            ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) := by
          have hinj : Set.InjOn (fun m => N - m) ↑(S_np.filter (fun m => 2 ≤ N - m)) := by
            intro m₁ h₁ m₂ h₂ heq
            have hm1 : m₁ < N := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
            have hm2 : m₂ < N := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
            dsimp only at heq; omega
          rw [← Finset.sum_image (f := fun n => ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => ?_)
          · intro n hn; rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
            have hnp : ¬ Nat.Prime (N - m) := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            have h2 : 2 ≤ N - m := (Finset.mem_filter.mp hm).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, by omega⟩, hnp⟩
          · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega)))
      _ ≤ 3 * Real.sqrt ((2 * X : ℕ) : ℝ) * Real.log (((2 * X : ℕ) : ℝ) + 2) :=
          sum_vonMangoldt_div_log_prime_powers_le (2 * X) (by omega)
      _ = 3 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ) + 2) := by push_cast; ring
  -- Step 2b: |P_good.card - F_prime / log N| ≤ 2 * M₀ + 2 * (log(N / (2 M₀)) / log N) * (F_j / log N)
  have hstep2b : |(P_good.card : ℝ) - F_prime / Real.log (N : ℝ)| ≤
      2 * (M₀ : ℝ) + 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * (F_j / Real.log (N : ℝ)) := by
    have hdiff : (P_good.card : ℝ) - F_prime / Real.log (N : ℝ) =
        ∑ m ∈ P_good, (1 - phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) / Real.log (N : ℝ)) := by
      dsimp [F_prime]; rw [Finset.sum_div]
      have h1 : (P_good.card : ℝ) = ∑ _m ∈ P_good, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1, ← Finset.sum_sub_distrib]
    have hnonneg : ∀ m ∈ P_good,
        0 ≤ 1 - phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) / Real.log (N : ℝ) := by
      intro m hm
      have hpp : (N - m).Prime := (Finset.mem_filter.mp hm).2.2
      have hlog_le : Real.log ((N - m : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast (show N - m ≤ N by omega))
      have hphi1 : phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        (mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)) (phiTotal_le_one (by omega))).trans hlog_le
      have : phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) / Real.log (N : ℝ) ≤ 1 :=
        (div_le_one hlogN_pos).mpr hphi1
      linarith
    rw [hdiff, abs_of_nonneg (Finset.sum_nonneg hnonneg)]
    rw [← Finset.sum_filter_add_sum_filter_not P_good (fun m => N - m < 2 * M₀)]
    have hsmall : ∑ m ∈ P_good.filter (fun m => N - m < 2 * M₀),
          (1 - phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) / Real.log (N : ℝ)) ≤ 2 * (M₀ : ℝ) := by
      calc _ ≤ ∑ _m ∈ P_good.filter (fun m => N - m < 2 * M₀), (1 : ℝ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hpp : (N - m).Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2
            have hnn : 0 ≤ phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) / Real.log (N : ℝ) :=
              div_nonneg (mul_nonneg (phiTotal_nonneg _ _ _) (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))) hlogN_pos.le
            linarith
        _ = ((P_good.filter (fun m => N - m < 2 * M₀)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 2 * (M₀ : ℝ) := by
            have hinj : Set.InjOn (fun m => N - m) ↑(P_good.filter (fun m => N - m < 2 * M₀)) := by
              intro m₁ h₁ m₂ h₂ heq
              have hm1 : m₁ < N := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.1
              have hm2 : m₂ < N := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.1
              dsimp only at heq; omega
            have hsub : (P_good.filter (fun m => N - m < 2 * M₀)).image (fun m => N - m) ⊆ Finset.range (2 * M₀) := by
              intro k hk; rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
            have hc : (P_good.filter (fun m => N - m < 2 * M₀)).card ≤ 2 * M₀ := by
              rw [← Finset.card_image_of_injOn hinj]
              exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
            have hR : ((P_good.filter (fun m => N - m < 2 * M₀)).card : ℝ) ≤ ((2 * M₀ : ℕ) : ℝ) := by exact_mod_cast hc
            push_cast at hR; exact hR
    have hlarge : ∑ m ∈ P_good.filter (fun m => ¬ (N - m < 2 * M₀)),
          (1 - phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) / Real.log (N : ℝ)) ≤
        2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * (F_j / Real.log (N : ℝ)) := by
      have hterm : ∀ m ∈ P_good.filter (fun m => ¬ (N - m < 2 * M₀)),
          1 - phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) / Real.log (N : ℝ) ≤
            2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) *
              (phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) / Real.log (N : ℝ)) := by
        intro m hm
        have hge : 2 * M₀ ≤ N - m := by have := (Finset.mem_filter.mp hm).2; omega
        have hle : N - m ≤ 2 ^ (R_tent + 1) * M₀ := by omega
        rw [phiTotal_eq_one (by omega) hge hle, one_mul]
        have hlog_ge : Real.log ((2 * M₀ : ℕ) : ℝ) ≤ Real.log ((N - m : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hge)
        have hhalf : (1 / 2 : ℝ) ≤ Real.log ((N - m : ℕ) : ℝ) / Real.log (N : ℝ) := by
          rw [le_div_iff₀ hlogN_pos]; linarith
        have h1sub : 1 - Real.log ((N - m : ℕ) : ℝ) / Real.log (N : ℝ) ≤
            Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ) := by
          rw [Real.log_div (by exact_mod_cast (show N ≠ 0 by omega)) (by exact_mod_cast (show 2 * M₀ ≠ 0 by omega))]
          rw [show (1 : ℝ) - Real.log ((N - m : ℕ) : ℝ) / Real.log (N : ℝ) =
              (Real.log (N : ℝ) - Real.log ((N - m : ℕ) : ℝ)) / Real.log (N : ℝ) by field_simp [hlogN_pos.ne']]
          exact div_le_div_of_nonneg_right (by linarith) hlogN_pos.le
        have hratio_nn : 0 ≤ Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ) := by
          refine div_nonneg (Real.log_nonneg ?_) hlogN_pos.le
          rw [one_le_div (by positivity)]; exact_mod_cast (show 2 * M₀ ≤ N by omega)
        nlinarith
      calc _ ≤ ∑ m ∈ P_good.filter (fun m => ¬ (N - m < 2 * M₀)),
            2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) *
              (phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) / Real.log (N : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) *
            ∑ m ∈ P_good.filter (fun m => ¬ (N - m < 2 * M₀)),
              (phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) / Real.log (N : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * (F_prime / Real.log (N : ℝ)) := by
            have hratio_nn : 0 ≤ 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) := by
              refine mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg ?_) hlogN_pos.le)
              rw [one_le_div (by positivity)]; exact_mod_cast (show 2 * M₀ ≤ N by omega)
            refine mul_le_mul_of_nonneg_left ?_ hratio_nn
            dsimp [F_prime]; rw [Finset.sum_div]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ =>
              div_nonneg (mul_nonneg (phiTotal_nonneg _ _ _)
                (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hm).2.2.one_lt.le))) hlogN_pos.le
        _ ≤ 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * (F_j / Real.log (N : ℝ)) := by
            have hratio_nn : 0 ≤ 2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) := by
              refine mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg ?_) hlogN_pos.le)
              rw [one_le_div (by positivity)]; exact_mod_cast (show 2 * M₀ ≤ N by omega)
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hF_prime_le hlogN_pos.le) hratio_nn
    linarith
  rw [hpi_eq]
  have htri1 := abs_sub_le (P_all.card : ℝ) (P_good.card : ℝ) (F_j / Real.log (N : ℝ))
  have htri2 := abs_sub_le (P_good.card : ℝ) (F_prime / Real.log (N : ℝ)) (F_j / Real.log (N : ℝ))
  rw [abs_sub_comm (F_prime / Real.log (N : ℝ))] at htri2
  linarith

/-! ### Main Theorem Assembly -/

/-- Exact Selberg-Delange coefficient type (matching `Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff`). -/
abbrev SDProp : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}
    let Rp : ℝ := (R + (pR : ℝ)) / 2
    let R1g : ℝ := (R + Rp) / 2
    let R1f : ℝ := (R + (R + 1)) / 2
    ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ X ^ 2 →
    let varpi : ℕ := if Even b then 0 else 1
    let sb : ℝ := ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)
    let mX : ℝ := Real.log (Real.log X) - sb
    let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then rho d else 0
    let rfl : ℕ → ℝ := fun d => (if Squarefree d then 1 else 0) * rfun d
    (∀ r' : ℕ, (r' : ℝ) ≤ R1g * mX → (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b) →
      let α : ℝ := (r' : ℝ) / mX
      let Phi : ℕ → ℝ := fun p => if 2 < p ∧ ¬ ((p : ℤ) ∣ b) then 1 + ((p : ℝ) - 1) * α / (((p : ℝ) - 2) * ((p : ℝ) - α)) else if p = 2 then (if Even b then 1 else 1 / (2 - α)) else 1
      let Gpart : ℕ → ℝ := fun y => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (α * Real.log (1 - 1 / (p : ℝ))) * Phi p
      let S : ℝ := ∑ n ∈ Finset.Icc 1 (Nat.floor X), if ArithmeticFunction.cardFactors n = r' + 1 + varpi then rfun n else 0
      let main : ℝ := X / Real.log X * mX ^ r' / (Nat.factorial r' : ℝ)
      ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => Gpart y) Filter.atTop (nhds G) ∧ |S - main * (Real.exp (sb * α) * G / Real.Gamma (1 + α))| ≤ C * main * ((r' : ℝ) + 1) / mX ^ 2) ∧
    (∀ r' : ℕ, (r' : ℝ) ≤ R1f * mX →
      let α : ℝ := (r' : ℝ) / mX
      let Phib : ℕ → ℝ := fun p => if 2 < p ∧ ¬ ((p : ℤ) ∣ b) then 1 + ((p : ℝ) - 1) * α / (((p : ℝ) - 2) * (p : ℝ)) else if p = 2 then (if Even b then 1 else 1 / 2) else 1
      let Gbpart : ℕ → ℝ := fun y => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (α * Real.log (1 - 1 / (p : ℝ))) * Phib p
      let Sb : ℝ := ∑ n ∈ Finset.Icc 1 (Nat.floor X), if ArithmeticFunction.cardFactors n = r' + 1 + varpi then rfl n else 0
      let main : ℝ := X / Real.log X * mX ^ r' / (Nat.factorial r' : ℝ)
      ∃ Gb : ℝ, Filter.Tendsto (fun y : ℕ => Gbpart y) Filter.atTop (nhds Gb) ∧ |Sb - main * (Real.exp (sb * α) * Gb / Real.Gamma (1 + α))| ≤ C * main * ((r' : ℝ) + 1) / mX ^ 2)


end
end KcOmegaVeryShortAsymptotic.Assembly
