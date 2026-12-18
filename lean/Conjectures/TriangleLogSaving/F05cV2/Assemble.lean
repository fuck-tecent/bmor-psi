import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.F05cV2.Variance

namespace Conjectures.TriangleLogSaving.F05cV2

open Finset Real MeasureTheory Conjectures.TriangleLogSaving.SV3Aux
open Conjectures.TriangleLogSaving.F05cV2Core

noncomputable section

private lemma norm_add_four_sq_le (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have htri : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have hsq : ‖a + b + c + d‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h4 : (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
      sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]
  exact hsq.trans h4

private lemma svV_div_sq_le_one (a q : ℕ) (hq : 1 ≤ q) : svV a q / (q : ℝ) ^ 2 ≤ 1 := by
  unfold svV
  split_ifs with h
  · have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    rw [div_pow, div_div, mul_comm, ← div_div, div_self (pow_ne_zero 2 hq0.ne')]
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  · simp

private lemma coeffA_eq_svV_div_sq {q a : ℕ} (hq2 : 2 ≤ q) (hcop : Nat.Coprime a q) :
    coeffA q = svV a q / (q : ℝ) ^ 2 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  unfold coeffA svV
  by_cases hsq : Squarefree q
  · rw [ite_eq_left ⟨hq2, hsq⟩, ite_eq_left ⟨hsq, hcop.symm⟩]
    have hphi0 : (Nat.totient q : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q)).ne'
    field_simp [hq0.ne', hphi0]
  · rw [ite_eq_right (fun h => hsq h.2), ite_eq_right (fun h => hsq h.1), zero_div]

private lemma sum_inv_int_half_sq_le :
    Summable (fun k : ℤ => if k = 0 ∨ k = -1 then (0 : ℝ) else 1 / (1 + |(k : ℝ)| / 2) ^ 2) ∧
    (∑' k : ℤ, if k = 0 ∨ k = -1 then (0 : ℝ) else 1 / (1 + |(k : ℝ)| / 2) ^ 2) ≤ 32 := by
  have hnat : Summable (fun n : ℕ => (4 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 4
    have hsh := (summable_nat_add_iff 1).mpr h
    refine hsh.congr (fun n => ?_)
    push_cast; ring
  have htsum_nat : (∑' n : ℕ, (4 : ℝ) / ((n : ℝ) + 1) ^ 2) ≤ 8 := by
    refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) (fun m => ?_)
    have h := sum_inv_succ_sq_le_two m
    have heq : (∑ n ∈ Finset.range m, (4 : ℝ) / ((n : ℝ) + 1) ^ 2) =
        4 * ∑ n ∈ Finset.range m, (1 : ℝ) / (1 + (n : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => by ring)
    rw [heq]; linarith
  let g : ℤ → ℝ := fun k => if k = 0 ∨ k = -1 then 0 else 1 / (1 + |(k : ℝ)| / 2) ^ 2
  have hg_nn : ∀ k : ℤ, 0 ≤ g k := fun k => by unfold g; split_ifs <;> positivity
  have hle_pos : ∀ n : ℕ, g (n : ℤ) ≤ 4 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    unfold g
    by_cases h : (n : ℤ) = 0 ∨ (n : ℤ) = -1
    · rw [ite_eq_left h]; positivity
    · rw [ite_eq_right h]
      have hne0 : (n : ℤ) ≠ 0 := fun hz => h (Or.inl hz)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
      have hden : ((n : ℝ) + 1) / 2 ≤ 1 + (n : ℝ) / 2 := by linarith
      have hsq : (((n : ℝ) + 1) / 2) ^ 2 ≤ (1 + (n : ℝ) / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hden 2
      rw [div_pow] at hsq
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hle_neg : ∀ n : ℕ, g (-(n : ℤ)) ≤ 4 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    unfold g
    by_cases h : -(n : ℤ) = 0 ∨ -(n : ℤ) = -1
    · rw [ite_eq_left h]; positivity
    · rw [ite_eq_right h]
      have hne0 : n ≠ 0 := by intro hz; subst hz; exact h (Or.inl rfl)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
      have hden : ((n : ℝ) + 1) / 2 ≤ 1 + (n : ℝ) / 2 := by linarith
      have hsq : (((n : ℝ) + 1) / 2) ^ 2 ≤ (1 + (n : ℝ) / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hden 2
      rw [div_pow] at hsq
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hle_neg1 : ∀ n : ℕ, g (-((n + 1 : ℕ) : ℤ)) ≤ 4 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    unfold g
    split_ifs with h
    · positivity
    · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (n + 1))]
      push_cast
      have hden : ((n : ℝ) + 1) / 2 ≤ 1 + ((n : ℝ) + 1) / 2 := by linarith
      have hsq : (((n : ℝ) + 1) / 2) ^ 2 ≤ (1 + ((n : ℝ) + 1) / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hden 2
      rw [div_pow] at hsq
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hs_pos : Summable (fun n : ℕ => g (n : ℤ)) :=
    Summable.of_nonneg_of_le (fun n => hg_nn _) hle_pos hnat
  have hs_neg : Summable (fun n : ℕ => g (-(n : ℤ))) :=
    Summable.of_nonneg_of_le (fun n => hg_nn _) hle_neg hnat
  have hs_neg1 : Summable (fun n : ℕ => g (-((n + 1 : ℕ) : ℤ))) :=
    Summable.of_nonneg_of_le (fun n => hg_nn _) hle_neg1 hnat
  have hs_int : Summable g := summable_int_iff_summable_nat_and_neg.mpr ⟨hs_pos, hs_neg⟩
  refine ⟨hs_int, ?_⟩
  have hsplit : (∑' k : ℤ, g k) = (∑' n : ℕ, g (n : ℤ)) + ∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ)) :=
    tsum_of_nat_of_neg_add_one hs_pos hs_neg1
  rw [hsplit]
  have h1 : (∑' n : ℕ, g (n : ℤ)) ≤ 8 := (hs_pos.tsum_le_tsum hle_pos hnat).trans htsum_nat
  have h2 : (∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ))) ≤ 8 := (hs_neg1.tsum_le_tsum hle_neg1 hnat).trans htsum_nat
  linarith

/-- Replace the smoothly-truncated `blockSum` by the reindexed `k = 0` sum over `1 ≤ a ≤ ⌊8 θ Q₀⌋` and `1 ≤ q ≤ 2 Q₀`. -/
lemma poisson_reindexed_approx {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hWc : Continuous W) (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Q₀ : ℕ) (θ x : ℝ),
      1 ≤ N → 2 ≤ Q₀ → 0 < θ → θ ≤ x → x ≤ 2 * θ → x ≤ 1 / 4 → 1 ≤ (N : ℝ) * x →
      ‖(∑ p ∈ indexPair 2 (2 * Q₀), (wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) * termP Φ N p.1 p.2 x) -
        ∑ a ∈ Finset.Icc 1 ⌊8 * θ * (Q₀ : ℝ)⌋₊, ∑ q ∈ Finset.Icc 1 (2 * Q₀),
          (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV a q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
            phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))‖ ≤
        C * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
  obtain ⟨CΦ, hCΦ, hbΦ⟩ := phiHat_decay hΦ hΦsupp (M + 2)
  refine ⟨200 * CΦ, by positivity, ?_⟩
  intro N Q₀ θ x hN hQ₀ hθ hθx hx2θ hx4 hNx
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hQ0 : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by omega)
  have hΦM : ∀ u : ℝ, ‖phiHat Φ u‖ ≤ CΦ / (1 + |u|) ^ M := fun u =>
    (hbΦ u).trans (div_le_div_of_nonneg_left hCΦ.le (by positivity)
      (pow_le_pow_right₀ (by linarith [abs_nonneg u]) (by omega)))
  -- Step 1: Poisson k = 0 extraction on each p ∈ indexPair 2 (2 * Q₀)
  have hpois_pt : ∀ p ∈ indexPair 2 (2 * Q₀),
      ‖termP Φ N p.1 p.2 x -
        (coeffA p.1 : ℂ) * (N : ℂ) * phiHat Φ ((N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) - x))‖ ≤
        35 * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
    intro p hp
    have hpm := (Finset.mem_filter.mp hp).2
    have hq2 : 2 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
    have hq0 : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
    have hr0 : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hpm.1
    have hrq : (p.2 : ℝ) / (p.1 : ℝ) < 1 := (div_lt_one hq0).mpr (by exact_mod_cast hpm.2.1)
    have hrq0 : 0 < (p.2 : ℝ) / (p.1 : ℝ) := div_pos hr0 hq0
    have hp_sum := poisson_sum_Icc hΦ hΦsupp hN (x - (p.2 : ℝ) / (p.1 : ℝ))
    have hterm_eq : termP Φ N p.1 p.2 x =
        (coeffA p.1 : ℂ) * ((N : ℂ) * ∑' k : ℤ, phiHat Φ ((N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ))))) := by
      unfold termP; rw [hp_sum.2]
    have h0term : (N : ℝ) * (((0 : ℤ) : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ))) =
        (N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) - x) := by push_cast; ring
    have htsum_split : (∑' k : ℤ, phiHat Φ ((N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ))))) -
        phiHat Φ ((N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) - x)) =
        ∑' k : ℤ, if k = 0 then (0 : ℂ) else phiHat Φ ((N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))) := by
      have hsc : Summable (fun k : ℤ => phiHat Φ ((N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ))))) :=
        hp_sum.1.of_norm
      have hs0 : Summable (fun k : ℤ => if k = 0 then phiHat Φ ((N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) - x)) else 0) :=
        summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp at hk; simp [hk])
      have hts0 : (∑' k : ℤ, if k = 0 then phiHat Φ ((N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) - x)) else 0) =
          phiHat Φ ((N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) - x)) := by simp
      rw [← hts0, ← hsc.tsum_sub hs0]
      refine tsum_congr (fun k => ?_)
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk]
    have hdiff_eq : termP Φ N p.1 p.2 x -
        (coeffA p.1 : ℂ) * (N : ℂ) * phiHat Φ ((N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) - x)) =
        (coeffA p.1 : ℂ) * (N : ℂ) *
          ∑' k : ℤ, if k = 0 then (0 : ℂ) else phiHat Φ ((N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))) := by
      rw [hterm_eq, ← htsum_split]; ring
    rw [hdiff_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (coeffA_nonneg p.1), Complex.norm_natCast]
    have ha_le1 : coeffA p.1 ≤ 1 := by
      unfold coeffA; split_ifs
      · have hphi1 : (1 : ℝ) ≤ (Nat.totient p.1 : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
        exact div_le_one_of_le₀ (by nlinarith) (by positivity)
      · norm_num
    -- Bound the k ≠ 0 tsum directly via `k = -1` plus `k ≠ 0, -1`
    have hk_ne0_sum : Summable (fun k : ℤ => ‖if k = 0 then (0 : ℂ) else
        phiHat Φ ((N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ))))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hp_sum.1
      split_ifs <;> simp [norm_nonneg]
    -- Use explicit `k = -1` + geometric/harmonic tail on `k ≥ 1` and `k ≤ -2`
    have hdom_k : ∀ k : ℤ,
        ‖if k = 0 then (0 : ℂ) else phiHat Φ ((N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ))))‖ ≤
        (CΦ / (1 + (N : ℝ) * θ) ^ M) *
          ((if k = -1 then (1 : ℝ) else 0) +
           (if k = 0 ∨ k = -1 then (0 : ℝ) else 1 / (1 + |(k : ℝ)| / 2) ^ 2)) := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [ite_eq_right hk0]
        by_cases hkm1 : k = -1
        · subst hkm1
          simp only [ite_true, or_true, add_zero, mul_one]
          have harg : (N : ℝ) * θ ≤ |(N : ℝ) * (((-1 : ℤ) : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))| := by
            have h1 : (N : ℝ) * θ ≤ -((N : ℝ) * (((-1 : ℤ) : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))) := by
              push_cast; nlinarith
            exact h1.trans (neg_le_abs _)
          calc ‖phiHat Φ _‖ ≤ CΦ / (1 + |(N : ℝ) * (((-1 : ℤ) : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))|) ^ M := hΦM _
            _ ≤ CΦ / (1 + (N : ℝ) * θ) ^ M := div_le_div_of_nonneg_left hCΦ.le (by positivity)
                (pow_le_pow_left₀ (by positivity) (by linarith) M)
        · simp only [hkm1, ite_false, hk0, or_self, zero_add]
          have hge_θ : (N : ℝ) * θ ≤ |(N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))| := by
            by_cases hkp : 1 ≤ k
            · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkp
              have h1 : (N : ℝ) * θ ≤ (N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ))) := by nlinarith
              exact h1.trans (le_abs_self _)
            · have hkn : k ≤ -2 := by omega
              have hkR : (k : ℝ) ≤ -2 := by exact_mod_cast hkn
              have h1 : (N : ℝ) * θ ≤ -((N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))) := by nlinarith
              exact h1.trans (neg_le_abs _)
          have hge_k : |(k : ℝ)| / 2 ≤ |(N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))| := by
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            by_cases hkp : 1 ≤ k
            · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkp
              rw [abs_of_pos (by linarith : (0 : ℝ) < (k : ℝ))]
              have h1 : (k : ℝ) / 2 ≤ (N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ))) := by nlinarith
              exact h1.trans (le_abs_self _)
            · have hkn : k ≤ -2 := by omega
              have hkR : (k : ℝ) ≤ -2 := by exact_mod_cast hkn
              rw [abs_of_neg (by linarith : (k : ℝ) < 0)]
              have h1 : -(k : ℝ) / 2 ≤ -((N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))) := by nlinarith
              exact h1.trans (neg_le_abs _)
          have hpM : (1 + (N : ℝ) * θ) ^ M ≤
              (1 + |(N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))|) ^ M :=
            pow_le_pow_left₀ (by positivity) (by linarith) M
          have hp2 : (1 + |(k : ℝ)| / 2) ^ 2 ≤
              (1 + |(N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))|) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          calc ‖phiHat Φ _‖
              ≤ CΦ / (1 + |(N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))|) ^ (M + 2) := hbΦ _
            _ = CΦ / ((1 + |(N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))|) ^ M *
                  (1 + |(N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ)))|) ^ 2) := by rw [pow_add]
            _ ≤ CΦ / ((1 + (N : ℝ) * θ) ^ M * (1 + |(k : ℝ)| / 2) ^ 2) :=
                div_le_div_of_nonneg_left hCΦ.le (by positivity)
                  (mul_le_mul hpM hp2 (by positivity) (by positivity))
            _ = (CΦ / (1 + (N : ℝ) * θ) ^ M) * (1 / (1 + |(k : ℝ)| / 2) ^ 2) := by
                rw [div_mul_div_comm, mul_one]
    -- Finish norm bound of k ≠ 0 tsum
    have hsm1 : Summable (fun k : ℤ => if k = -1 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {-1}) (fun k hk => by simp at hk; simp [hk])
    have hsum_rhs : Summable (fun k : ℤ => (CΦ / (1 + (N : ℝ) * θ) ^ M) *
        ((if k = -1 then (1 : ℝ) else 0) +
         (if k = 0 ∨ k = -1 then (0 : ℝ) else 1 / (1 + |(k : ℝ)| / 2) ^ 2))) :=
      (hsm1.add sum_inv_int_half_sq_le.1).mul_left _
    have hts_le : ‖∑' k : ℤ, if k = 0 then (0 : ℂ) else
        phiHat Φ ((N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ))))‖ ≤
        35 * CΦ / (1 + (N : ℝ) * θ) ^ M := by
      calc ‖∑' k : ℤ, if k = 0 then (0 : ℂ) else
            phiHat Φ ((N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ))))‖
          ≤ ∑' k : ℤ, ‖if k = 0 then (0 : ℂ) else
            phiHat Φ ((N : ℝ) * ((k : ℝ) - (x - (p.2 : ℝ) / (p.1 : ℝ))))‖ :=
            norm_tsum_le_tsum_norm hk_ne0_sum
        _ ≤ ∑' k : ℤ, (CΦ / (1 + (N : ℝ) * θ) ^ M) *
              ((if k = -1 then (1 : ℝ) else 0) +
               (if k = 0 ∨ k = -1 then (0 : ℝ) else 1 / (1 + |(k : ℝ)| / 2) ^ 2)) :=
            hk_ne0_sum.tsum_le_tsum hdom_k hsum_rhs
        _ = (CΦ / (1 + (N : ℝ) * θ) ^ M) *
              ((∑' k : ℤ, if k = -1 then (1 : ℝ) else 0) +
               (∑' k : ℤ, if k = 0 ∨ k = -1 then (0 : ℝ) else 1 / (1 + |(k : ℝ)| / 2) ^ 2)) := by
            rw [tsum_mul_left, hsm1.tsum_add sum_inv_int_half_sq_le.1]
        _ ≤ (CΦ / (1 + (N : ℝ) * θ) ^ M) * (1 + 32) := by
            rw [tsum_ite_eq]
            exact mul_le_mul_of_nonneg_left (by linarith [sum_inv_int_half_sq_le.2]) (by positivity)
        _ ≤ 35 * CΦ / (1 + (N : ℝ) * θ) ^ M := by
            have : 0 ≤ CΦ / (1 + (N : ℝ) * θ) ^ M := by positivity
            linarith [show (CΦ / (1 + (N : ℝ) * θ) ^ M) * (1 + 32) = 33 * (CΦ / (1 + (N : ℝ) * θ) ^ M) by ring,
              show 35 * CΦ / (1 + (N : ℝ) * θ) ^ M = 35 * (CΦ / (1 + (N : ℝ) * θ) ^ M) by ring]
    calc coeffA p.1 * (N : ℝ) * ‖∑' k : ℤ, _‖
        ≤ 1 * (N : ℝ) * (35 * CΦ / (1 + (N : ℝ) * θ) ^ M) :=
          mul_le_mul (mul_le_mul_of_nonneg_right ha_le1 hN0.le) hts_le (norm_nonneg _) (by positivity)
      _ = 35 * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by ring
  -- Now reindex the k=0 sum and drop q ≤ a and a > ⌊8 θ Q₀⌋₊
  let fullSum : ℂ := ∑ a ∈ Finset.Icc 1 (2 * Q₀), ∑ q ∈ Finset.Icc 1 (2 * Q₀),
      (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV a q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
        phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))
  let k0Sum : ℂ := ∑ p ∈ indexPair 2 (2 * Q₀), (wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) *
      ((coeffA p.1 : ℂ) * (N : ℂ) * phiHat Φ ((N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) - x)))
  have hk0_eq : k0Sum = ∑ a ∈ Finset.Icc 1 (2 * Q₀), ∑ q ∈ Finset.Icc 1 (2 * Q₀),
      if a < q then
        (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV a q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))
      else 0 := by
    unfold k0Sum indexPair
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    -- Rewrite outer sum from `range (2 * Q₀)` to `Icc 1 (2 * Q₀)` and inner sum from `Icc 2 (2 * Q₀)` to `Icc 1 (2 * Q₀)`
    have houter : ∀ f : ℕ → ℂ, f 0 = 0 → f (2 * Q₀) = 0 →
        (∑ a ∈ Finset.range (2 * Q₀), f a) = ∑ a ∈ Finset.Icc 1 (2 * Q₀), f a := by
      intro f h0 htop
      rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < 2 * Q₀), h0, zero_add]
      have hIco : Finset.Ico 1 (2 * Q₀) = Finset.Icc 1 (2 * Q₀ - 1) := by ext a; simp; omega
      rw [hIco]
      have htop_eq : Finset.Icc 1 (2 * Q₀) = insert (2 * Q₀) (Finset.Icc 1 (2 * Q₀ - 1)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [htop_eq, Finset.sum_insert (by simp; omega), htop, zero_add]
    rw [houter _ (by simp) (by
      refine Finset.sum_eq_zero (fun q hq => ?_)
      have hqle : q ≤ 2 * Q₀ := (Finset.mem_Icc.mp hq).2
      simp [show ¬ 2 * Q₀ < q by omega])]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hinner : ∀ g : ℕ → ℂ, g 1 = 0 →
        (∑ q ∈ Finset.Icc 2 (2 * Q₀), g q) = ∑ q ∈ Finset.Icc 1 (2 * Q₀), g q := by
      intro g h1
      have hset : Finset.Icc 1 (2 * Q₀) = insert 1 (Finset.Icc 2 (2 * Q₀)) := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp), h1, zero_add]
    rw [hinner _ (by simp [show ¬ a < 1 by omega])]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    by_cases haq : a < q
    · have hq2 : 2 ≤ q := by omega
      by_cases hcop : Nat.Coprime a q
      · have hcond : 0 < a ∧ a < q ∧ Nat.Coprime a q := ⟨by omega, haq, hcop⟩
        rw [ite_eq_left hcond, ite_eq_left haq, coeffA_eq_svV_div_sq hq2 hcop]
        push_cast; ring
      · have hnc : ¬(0 < a ∧ a < q ∧ Nat.Coprime a q) := fun h => hcop h.2.2
        rw [ite_eq_right hnc, ite_eq_left haq]
        have hsv0 : svV a q = 0 := by
          unfold svV; exact ite_eq_right (fun h => hcop h.2.symm)
        simp [hsv0]
    · simp [haq]
  -- Bound `‖∑ indexPair - k0Sum‖`
  have hcard_idx : ((indexPair 2 (2 * Q₀)).card : ℝ) ≤ 4 * (Q₀ : ℝ) ^ 2 := by
    have h1 : (indexPair 2 (2 * Q₀)).card ≤ ((Finset.Icc 2 (2 * Q₀)) ×ˢ Finset.range (2 * Q₀)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range] at h1
    have h2 : (2 * Q₀ + 1 - 2) * (2 * Q₀) ≤ (2 * Q₀) * (2 * Q₀) := Nat.mul_le_mul_right _ (by omega)
    have h3 : ((indexPair 2 (2 * Q₀)).card : ℝ) ≤ (((2 * Q₀) * (2 * Q₀) : ℕ) : ℝ) := by
      exact_mod_cast h1.trans h2
    push_cast at h3; linarith
  have hE1 : ‖(∑ p ∈ indexPair 2 (2 * Q₀), (wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) * termP Φ N p.1 p.2 x) - k0Sum‖ ≤
      140 * CΦ * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
    unfold k0Sum
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ p ∈ indexPair 2 (2 * Q₀), _‖
        ≤ ∑ p ∈ indexPair 2 (2 * Q₀),
            ‖(wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) *
              (termP Φ N p.1 p.2 x - (coeffA p.1 : ℂ) * (N : ℂ) * phiHat Φ ((N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ) - x)))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
          rw [← mul_sub]
      _ ≤ ∑ _p ∈ indexPair 2 (2 * Q₀), (35 * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hwb := wCut_bounds hWc hWsupp hW0 hWpos (Q₀ : ℝ) (p.1 : ℝ)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwb.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hwb.2).trans (hpois_pt p hp)
      _ = ((indexPair 2 (2 * Q₀)).card : ℝ) * (35 * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (Q₀ : ℝ) ^ 2) * (35 * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) :=
          mul_le_mul_of_nonneg_right hcard_idx (by positivity)
      _ = 140 * CΦ * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by ring
  -- Bound `‖k0Sum - fullSum‖` (only `q ≤ a` terms, where `a/q - x ≥ 3/4 ≥ θ`)
  have hE2 : ‖k0Sum - fullSum‖ ≤ 4 * CΦ * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
    rw [hk0_eq]
    unfold fullSum
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ a ∈ Finset.Icc 1 (2 * Q₀), _‖
        ≤ ∑ a ∈ Finset.Icc 1 (2 * Q₀), ∑ q ∈ Finset.Icc 1 (2 * Q₀),
            (CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a ha => ?_))
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun q hq => ?_))
          by_cases haq : a < q
          · simp [haq]; positivity
          · rw [ite_eq_right haq, zero_sub, norm_neg]
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
            have hqa : q ≤ a := by omega
            have hwb := wCut_bounds hWc hWsupp hW0 hWpos (Q₀ : ℝ) (q : ℝ)
            have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
            have haq_ge : (1 : ℝ) ≤ (a : ℝ) / (q : ℝ) := (one_le_div hq0).mpr (by exact_mod_cast hqa)
            have harg : (N : ℝ) * θ ≤ |(N : ℝ) * ((a : ℝ) / (q : ℝ) - x)| :=
              (by nlinarith : (N : ℝ) * θ ≤ (N : ℝ) * ((a : ℝ) / (q : ℝ) - x)).trans (le_abs_self _)
            have hphi : ‖phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))‖ ≤ CΦ / (1 + (N : ℝ) * θ) ^ M :=
              (hΦM _).trans (div_le_div_of_nonneg_left hCΦ.le (by positivity)
                (pow_le_pow_left₀ (by positivity) (by linarith) M))
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwb.1,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := svV_nonneg a q; positivity)]
            have hcoef : svV a q * (N : ℝ) / (q : ℝ) ^ 2 ≤ (N : ℝ) := by
              rw [show svV a q * (N : ℝ) / (q : ℝ) ^ 2 = (svV a q / (q : ℝ) ^ 2) * (N : ℝ) by ring]
              exact mul_le_of_le_one_left hN0.le (svV_div_sq_le_one a q hq1)
            calc wCut W (Q₀ : ℝ) (q : ℝ) * (svV a q * (N : ℝ) / (q : ℝ) ^ 2) * ‖phiHat Φ _‖
                ≤ 1 * (N : ℝ) * (CΦ / (1 + (N : ℝ) * θ) ^ M) :=
                  mul_le_mul (mul_le_mul hwb.2 hcoef (by have := svV_nonneg a q; positivity) zero_le_one)
                    hphi (norm_nonneg _) (by positivity)
              _ = CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by ring
      _ = 4 * CΦ * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : 2 * Q₀ + 1 - 1 = 2 * Q₀ := by omega
          rw [this]; push_cast; ring
  -- Bound `‖fullSum - truncSum‖` (dropping `a > ⌊8 * θ * Q₀⌋₊`, where `a/q > 4θ ≥ 2x`)
  let Amax : ℕ := ⌊8 * θ * (Q₀ : ℝ)⌋₊
  have hAmax_le : Amax ≤ 2 * Q₀ := by
    unfold Amax
    have h1 : 8 * θ * (Q₀ : ℝ) ≤ (2 * Q₀ : ℕ) := by push_cast; nlinarith
    exact Nat.floor_le_of_le h1
  let truncSum : ℂ := ∑ a ∈ Finset.Icc 1 Amax, ∑ q ∈ Finset.Icc 1 (2 * Q₀),
      (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV a q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
        phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))
  have hE3 : ‖fullSum - truncSum‖ ≤ 4 * CΦ * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
    have hsplit_a : fullSum - truncSum =
        ∑ a ∈ (Finset.Icc 1 (2 * Q₀)).filter (fun a => Amax < a),
          ∑ q ∈ Finset.Icc 1 (2 * Q₀),
            (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV a q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
              phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x)) := by
      unfold fullSum truncSum
      have hsub : Finset.Icc 1 Amax ⊆ Finset.Icc 1 (2 * Q₀) := Finset.Icc_subset_Icc_right hAmax_le
      have hs := (Finset.sum_sdiff hsub (f := fun a =>
          ∑ q ∈ Finset.Icc 1 (2 * Q₀),
            (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV a q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
              phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x)))).symm
      have hsdiff : Finset.Icc 1 (2 * Q₀) \ Finset.Icc 1 Amax =
          (Finset.Icc 1 (2 * Q₀)).filter (fun a => Amax < a) := by
        ext a; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hsdiff] at hs
      linear_combination hs
    rw [hsplit_a]
    have hcard_a : (((Finset.Icc 1 (2 * Q₀)).filter (fun a => Amax < a)).card : ℝ) ≤ 2 * (Q₀ : ℝ) := by
      have h1 := Finset.card_le_card (Finset.filter_subset (fun a => Amax < a) (Finset.Icc 1 (2 * Q₀)))
      rw [Nat.card_Icc] at h1
      have h2 : 2 * Q₀ + 1 - 1 = 2 * Q₀ := by omega
      rw [h2] at h1
      exact_mod_cast h1
    calc ‖∑ a ∈ (Finset.Icc 1 (2 * Q₀)).filter (fun a => Amax < a), _‖
        ≤ ∑ _a ∈ (Finset.Icc 1 (2 * Q₀)).filter (fun a => Amax < a),
            ∑ _q ∈ Finset.Icc 1 (2 * Q₀), (CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a ha => ?_))
          have ha_gt : 8 * θ * (Q₀ : ℝ) < (a : ℝ) := by
            have h1 : Amax < a := (Finset.mem_filter.mp ha).2
            have h2 : 8 * θ * (Q₀ : ℝ) < (Amax : ℝ) + 1 := Nat.lt_floor_add_one _
            have h3 : (Amax : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h1
            linarith
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun q hq => ?_))
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hq2Q : q ≤ 2 * Q₀ := (Finset.mem_Icc.mp hq).2
          have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
          have hq2QR : (q : ℝ) ≤ 2 * (Q₀ : ℝ) := by exact_mod_cast hq2Q
          have haq4 : 4 * θ < (a : ℝ) / (q : ℝ) := by
            rw [lt_div_iff₀ hq0]; nlinarith
          have harg : (N : ℝ) * θ ≤ |(N : ℝ) * ((a : ℝ) / (q : ℝ) - x)| :=
            (by nlinarith : (N : ℝ) * θ ≤ (N : ℝ) * ((a : ℝ) / (q : ℝ) - x)).trans (le_abs_self _)
          have hphi : ‖phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))‖ ≤ CΦ / (1 + (N : ℝ) * θ) ^ M :=
            (hΦM _).trans (div_le_div_of_nonneg_left hCΦ.le (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith) M))
          have hwb := wCut_bounds hWc hWsupp hW0 hWpos (Q₀ : ℝ) (q : ℝ)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwb.1,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := svV_nonneg a q; positivity)]
          have hcoef : svV a q * (N : ℝ) / (q : ℝ) ^ 2 ≤ (N : ℝ) := by
            rw [show svV a q * (N : ℝ) / (q : ℝ) ^ 2 = (svV a q / (q : ℝ) ^ 2) * (N : ℝ) by ring]
            exact mul_le_of_le_one_left hN0.le (svV_div_sq_le_one a q hq1)
          calc wCut W (Q₀ : ℝ) (q : ℝ) * (svV a q * (N : ℝ) / (q : ℝ) ^ 2) * ‖phiHat Φ _‖
              ≤ 1 * (N : ℝ) * (CΦ / (1 + (N : ℝ) * θ) ^ M) :=
                mul_le_mul (mul_le_mul hwb.2 hcoef (by have := svV_nonneg a q; positivity) zero_le_one)
                  hphi (norm_nonneg _) (by positivity)
            _ = CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by ring
      _ ≤ (2 * (Q₀ : ℝ)) * ((2 * (Q₀ : ℝ)) * (CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M)) := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : 2 * Q₀ + 1 - 1 = 2 * Q₀ := by omega
          rw [this]; push_cast
          exact mul_le_mul_of_nonneg_right hcard_a (by positivity)
      _ = 4 * CΦ * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by ring
  -- Combine E1, E2, E3
  have htri : ‖(∑ p ∈ indexPair 2 (2 * Q₀), (wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) * termP Φ N p.1 p.2 x) - truncSum‖ ≤
      ‖(∑ p ∈ indexPair 2 (2 * Q₀), (wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) * termP Φ N p.1 p.2 x) - k0Sum‖ +
      ‖k0Sum - fullSum‖ + ‖fullSum - truncSum‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub
      (∑ p ∈ indexPair 2 (2 * Q₀), (wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) * termP Φ N p.1 p.2 x) k0Sum truncSum
    have h2 := norm_sub_le_norm_sub_add_norm_sub k0Sum fullSum truncSum
    linarith
  have hnn : 0 ≤ CΦ * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by positivity
  change ‖(∑ p ∈ indexPair 2 (2 * Q₀), (wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) * termP Φ N p.1 p.2 x) - truncSum‖ ≤ _
  linarith only [htri, hE1, hE2, hE3, hnn,
    show 140 * CΦ * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M =
      140 * (CΦ * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) by ring,
    show 4 * CΦ * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M =
      4 * (CΦ * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) by ring,
    show 200 * CΦ * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M =
      200 * (CΦ * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) by ring]

/-- Approximate the `a`-th finite sum by `Ua x + svM a * M_a x` with rapid-decay error. -/
lemma term_approx_Ua_Ma {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hWc : Continuous W) (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Q₀ a : ℕ) (θ θ' x : ℝ),
      1 ≤ N → 2 ≤ Q₀ → 1 ≤ a → 0 < θ → θ ≤ θ' → θ' ≤ x → x ≤ (3 / 2 : ℝ) * θ' → x ≤ 2 * θ →
      let s₀ : ℝ := (N : ℝ) * θ' ^ 2 / (a : ℝ)
      let Ta : ℂ := ∑ q ∈ Finset.Icc 1 (2 * Q₀),
        (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV a q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))
      let Ua : ℂ := (((N : ℝ) / ((a : ℝ) / x) ^ 2 : ℝ) : ℂ) *
        ∑' n : ℕ, ((svV a (n + 1) - svM a : ℝ) : ℂ) *
          kVar Φ W N Q₀ a s₀ ((a : ℝ) / x) ((((n + 1 : ℕ) : ℝ) - (a : ℝ) / x) * s₀)
      let Ma : ℂ := ∑ q ∈ Finset.Icc 1 (2 * Q₀),
        (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))
      ‖Ta - (Ua + (svM a : ℂ) * Ma)‖ ≤ C * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
  obtain ⟨CΦ, hCΦ, hbΦ⟩ := phiHat_decay hΦ hΦsupp M
  refine ⟨4 * (1 + Real.exp 3) * (2 : ℝ) ^ M * CΦ, by positivity, ?_⟩
  intro N Q₀ a θ θ' x hN hQ₀ ha hθ hθθ' hθ'x hx32 hx2θ s₀ Ta Ua Ma
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hθ'0 : 0 < θ' := lt_of_lt_of_le hθ hθθ'
  have hx0 : 0 < x := lt_of_lt_of_le hθ'0 hθ'x
  have hs₀ : 0 < s₀ := by unfold s₀; positivity
  let u : ℝ := (a : ℝ) / x
  have hu0 : 0 < u := div_pos ha0 hx0
  -- First show the `tsum` in `Ua` equals the finite sum over `q ∈ Finset.Icc 1 (2 * Q₀)`!
  have hUa_fin : Ua = ∑ q ∈ Finset.Icc 1 (2 * Q₀),
      ((svV a q - svM a : ℝ) : ℂ) *
        ((((N : ℝ) / u ^ 2 : ℝ) : ℂ) * kVar Φ W N Q₀ a s₀ u (((q : ℝ) - u) * s₀)) := by
    unfold Ua
    have hzero_tail : ∀ n : ℕ, n ∉ Finset.range (2 * Q₀) →
        ((svV a (n + 1) - svM a : ℝ) : ℂ) *
          kVar Φ W N Q₀ a s₀ u ((((n + 1 : ℕ) : ℝ) - u) * s₀) = 0 := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hge : 2 * (Q₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 * Q₀ ≤ n + 1 by omega)
      have hr : 1 + (((n + 1 : ℕ) : ℝ) - u) * s₀ / (u * s₀) = ((n + 1 : ℕ) : ℝ) / u := by
        field_simp [hu0.ne', hs₀.ne']; ring
      have hur : u * (((n + 1 : ℕ) : ℝ) / u) = ((n + 1 : ℕ) : ℝ) := mul_div_cancel₀ _ hu0.ne'
      unfold kVar; dsimp only
      rw [hr]
      split_ifs
      · simp
      · rw [hur, wCut_eq_zero hWsupp (by positivity) hge]; simp
    rw [tsum_eq_sum hzero_tail, Finset.mul_sum]
    refine (Finset.sum_bij (fun n _ => n + 1)
      (fun n hn => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩)
      (fun _ _ _ _ h => by omega)
      (fun q hq => ⟨q - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hq; omega), by have := Finset.mem_Icc.mp hq; omega⟩)
      (fun n _ => by ring))
  have hdiff_eq : Ta - (Ua + (svM a : ℂ) * Ma) =
      ∑ q ∈ Finset.Icc 1 (2 * Q₀),
        ((svV a q - svM a : ℝ) : ℂ) *
          ((wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
            phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x)) -
           (((N : ℝ) / u ^ 2 : ℝ) : ℂ) * kVar Φ W N Q₀ a s₀ u (((q : ℝ) - u) * s₀)) := by
    rw [hUa_fin]
    unfold Ta Ma
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun q _ => by push_cast; ring)
  rw [hdiff_eq]
  have hMb := svM_bounds ha
  have hterm : ∀ q ∈ Finset.Icc 1 (2 * Q₀),
      ‖((svV a q - svM a : ℝ) : ℂ) *
        ((wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x)) -
         (((N : ℝ) / u ^ 2 : ℝ) : ℂ) * kVar Φ W N Q₀ a s₀ u (((q : ℝ) - u) * s₀))‖ ≤
        2 * (1 + Real.exp 3) * (2 : ℝ) ^ M * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hax : (a : ℝ) / u = x := div_div_cancel₀ ha0.ne'
    by_cases hin : (1 / 2 : ℝ) * u ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * u
    · rw [kVar_eq_weighted_term Φ W N Q₀ a q s₀ u hu0 hs₀ hin.1 hin.2, hax, sub_self, mul_zero, norm_zero]
      positivity
    · -- Outside `[u/2, 2u]`, so `|a/q - x| ≥ x/2 ≥ θ/2`!
      have hdist : θ / 2 ≤ |(a : ℝ) / (q : ℝ) - x| := by
        simp only [not_and_or, not_le] at hin
        rcases hin with hlt | hgt
        · have haq : 2 * x < (a : ℝ) / (q : ℝ) := by
            rw [lt_div_iff₀ hq0]
            have : (q : ℝ) < (a : ℝ) / (2 * x) := by
              unfold u at hlt; linarith [show (1 / 2 : ℝ) * ((a : ℝ) / x) = (a : ℝ) / (2 * x) by ring]
            have := (lt_div_iff₀ (show 0 < 2 * x by positivity)).mp this; linarith
          have h1 : θ / 2 ≤ (a : ℝ) / (q : ℝ) - x := by linarith
          exact h1.trans (le_abs_self _)
        · have haq : (a : ℝ) / (q : ℝ) < x / 2 := by
            rw [div_lt_iff₀ hq0]
            have : 2 * (a : ℝ) / x < (q : ℝ) := by
              unfold u at hgt; linarith [show 2 * ((a : ℝ) / x) = 2 * (a : ℝ) / x by ring]
            have := (div_lt_iff₀ hx0).mp this; linarith
          have h1 : θ / 2 ≤ -((a : ℝ) / (q : ℝ) - x) := by linarith
          exact h1.trans (neg_le_abs _)
      have h12 : 1 + (N : ℝ) * θ ≤ 2 * (1 + |(N : ℝ) * ((a : ℝ) / (q : ℝ) - x)|) := by
        rw [abs_mul, abs_of_pos hN0]; nlinarith
      have hpM : (1 + (N : ℝ) * θ) ^ M ≤ (2 : ℝ) ^ M * (1 + |(N : ℝ) * ((a : ℝ) / (q : ℝ) - x)|) ^ M := by
        calc (1 + (N : ℝ) * θ) ^ M ≤ (2 * (1 + |(N : ℝ) * ((a : ℝ) / (q : ℝ) - x)|)) ^ M :=
              pow_le_pow_left₀ (by positivity) h12 M
          _ = (2 : ℝ) ^ M * (1 + |(N : ℝ) * ((a : ℝ) / (q : ℝ) - x)|) ^ M := mul_pow _ _ _
      have hphi : ‖phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))‖ ≤
          (2 : ℝ) ^ M * CΦ / (1 + (N : ℝ) * θ) ^ M := by
        calc ‖phiHat Φ _‖ ≤ CΦ / (1 + |(N : ℝ) * ((a : ℝ) / (q : ℝ) - x)|) ^ M := hbΦ _
          _ ≤ (2 : ℝ) ^ M * CΦ / (1 + (N : ℝ) * θ) ^ M := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hpM]
      have hkv_eq : (((N : ℝ) / u ^ 2 : ℝ) : ℂ) * kVar Φ W N Q₀ a s₀ u (((q : ℝ) - u) * s₀) =
          ((if (q : ℝ) / u ≤ 1 / 4 then (0 : ℝ) else trapCutoff ((q : ℝ) / u)) : ℂ) *
            ((wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
              phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))) := by
        have hr : 1 + ((q : ℝ) - u) * s₀ / (u * s₀) = (q : ℝ) / u := by
          field_simp [hu0.ne', hs₀.ne']; ring
        have hur : u * ((q : ℝ) / u) = (q : ℝ) := mul_div_cancel₀ _ hu0.ne'
        unfold kVar; dsimp only
        rw [hr]
        split_ifs with hle
        · simp
        · rw [hur, hax]
          push_cast
          field_simp [hu0.ne', hq0.ne']
      rw [hkv_eq]
      have hfac : ((wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x)) -
          ((if (q : ℝ) / u ≤ 1 / 4 then (0 : ℝ) else trapCutoff ((q : ℝ) / u)) : ℂ) *
            ((wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
              phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x)))) =
          ((1 - if (q : ℝ) / u ≤ 1 / 4 then (0 : ℝ) else trapCutoff ((q : ℝ) / u) : ℝ) : ℂ) *
            (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
            phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x)) := by split_ifs <;> (push_cast; ring)
      rw [hfac]
      have h1mt : |1 - if (q : ℝ) / u ≤ 1 / 4 then (0 : ℝ) else trapCutoff ((q : ℝ) / u)| ≤ 1 := by
        split_ifs
        · norm_num
        · have htb := trapCutoff_bounds ((q : ℝ) / u)
          rw [abs_of_nonneg (by linarith)]; linarith
      have hwb := wCut_bounds hWc hWsupp hW0 hWpos (Q₀ : ℝ) (q : ℝ)
      have hsv_bd : |svV a q - svM a| / (q : ℝ) ^ 2 ≤ 1 + Real.exp 3 := by
        have h1 : |svV a q - svM a| ≤ svV a q + Real.exp 3 := by
          have hnn := svV_nonneg a q
          rw [abs_le]; constructor <;> linarith [hMb.1, hMb.2]
        have hq2ge1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
        calc |svV a q - svM a| / (q : ℝ) ^ 2
            ≤ (svV a q + Real.exp 3) / (q : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
          _ = svV a q / (q : ℝ) ^ 2 + Real.exp 3 / (q : ℝ) ^ 2 := by ring
          _ ≤ 1 + Real.exp 3 / 1 := add_le_add (svV_div_sq_le_one a q hq1)
              (div_le_div_of_nonneg_left (Real.exp_pos _).le zero_lt_one hq2ge1)
          _ = 1 + Real.exp 3 := by ring
      have hreorg : ((svV a q - svM a : ℝ) : ℂ) *
          (((1 - if (q : ℝ) / u ≤ 1 / 4 then (0 : ℝ) else trapCutoff ((q : ℝ) / u) : ℝ) : ℂ) *
            (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
            phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))) =
          (((svV a q - svM a) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
            ((1 - if (q : ℝ) / u ≤ 1 / 4 then (0 : ℝ) else trapCutoff ((q : ℝ) / u) : ℝ) : ℂ) *
            (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (N : ℂ) *
            phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x)) := by split_ifs <;> (push_cast; ring)
      rw [hreorg, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (q : ℝ) ^ 2),
        Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwb.1, Complex.norm_natCast]
      calc |svV a q - svM a| / (q : ℝ) ^ 2 *
            |1 - if (q : ℝ) / u ≤ 1 / 4 then (0 : ℝ) else trapCutoff ((q : ℝ) / u)| *
            wCut W (Q₀ : ℝ) (q : ℝ) * (N : ℝ) * ‖phiHat Φ _‖
          ≤ (1 + Real.exp 3) * 1 * 1 * (N : ℝ) * ((2 : ℝ) ^ M * CΦ / (1 + (N : ℝ) * θ) ^ M) := by
            have h1 := mul_le_mul hsv_bd h1mt (abs_nonneg _) (by positivity)
            have h2 := mul_le_mul h1 hwb.2 hwb.1 (by positivity)
            have h3 := mul_le_mul_of_nonneg_right h2 hN0.le
            exact mul_le_mul h3 hphi (norm_nonneg _) (by positivity)
        _ ≤ 2 * (1 + Real.exp 3) * (2 : ℝ) ^ M * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
            have hnn : 0 ≤ (1 + Real.exp 3) * (2 : ℝ) ^ M * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by positivity
            linarith [show (1 + Real.exp 3) * 1 * 1 * (N : ℝ) * ((2 : ℝ) ^ M * CΦ / (1 + (N : ℝ) * θ) ^ M) =
              (1 + Real.exp 3) * (2 : ℝ) ^ M * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M by ring,
              show 2 * (1 + Real.exp 3) * (2 : ℝ) ^ M * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M =
              2 * ((1 + Real.exp 3) * (2 : ℝ) ^ M * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) by ring]
  calc ‖∑ q ∈ Finset.Icc 1 (2 * Q₀), _‖
      ≤ ∑ q ∈ Finset.Icc 1 (2 * Q₀), _ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ Finset.Icc 1 (2 * Q₀),
          (2 * (1 + Real.exp 3) * (2 : ℝ) ^ M * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) :=
        Finset.sum_le_sum hterm
    _ = 4 * (1 + Real.exp 3) * (2 : ℝ) ^ M * CΦ * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : 2 * Q₀ + 1 - 1 = 2 * Q₀ := by omega
        rw [this]; push_cast; ring

/-- Auxiliary bound on `‖T_1 - T_1^filt‖` for `a = 1`. -/
lemma a1_filt_approx {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hWc : Continuous W) (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Q₀ : ℕ) (θ x : ℝ),
      1 ≤ N → 2 ≤ Q₀ → 0 < θ → θ ≤ x → x ≤ 2 * θ →
      ‖(∑ q ∈ Finset.Icc 1 (2 * Q₀),
          (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
            phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))) -
        (∑ q ∈ (Finset.Icc 1 (2 * Q₀)).filter (fun q : ℕ => (1 / 4 : ℝ) / θ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 / θ),
          (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
            phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x)))‖ ≤
        C * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
  obtain ⟨CΦ, hCΦ, hbΦ⟩ := phiHat_decay hΦ hΦsupp M
  refine ⟨2 * (2 : ℝ) ^ M * CΦ, by positivity, ?_⟩
  intro N Q₀ θ x hN hQ₀ hθ hθx hx2θ
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let P : ℕ → Prop := fun q => (1 / 4 : ℝ) / θ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 / θ
  have hdiff : (∑ q ∈ Finset.Icc 1 (2 * Q₀),
        (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))) -
      (∑ q ∈ (Finset.Icc 1 (2 * Q₀)).filter P,
        (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))) =
      ∑ q ∈ (Finset.Icc 1 (2 * Q₀)).filter (fun q => ¬ P q),
        (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x)) := by
    have := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * Q₀)) P
      (fun q => (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x)))).symm
    linear_combination this
  rw [hdiff]
  have hcard : (((Finset.Icc 1 (2 * Q₀)).filter (fun q => ¬ P q)).card : ℝ) ≤ 2 * (Q₀ : ℝ) := by
    have h1 := Finset.card_le_card (Finset.filter_subset (fun q => ¬ P q) (Finset.Icc 1 (2 * Q₀)))
    rw [Nat.card_Icc] at h1
    have : 2 * Q₀ + 1 - 1 = 2 * Q₀ := by omega
    rw [this] at h1; exact_mod_cast h1
  calc ‖∑ q ∈ (Finset.Icc 1 (2 * Q₀)).filter (fun q => ¬ P q), _‖
      ≤ ∑ _q ∈ (Finset.Icc 1 (2 * Q₀)).filter (fun q => ¬ P q),
          ((2 : ℝ) ^ M * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun q hq => ?_))
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hnotP := (Finset.mem_filter.mp hq).2
        unfold P at hnotP
        simp only [not_and_or, not_le] at hnotP
        have hdist : θ / 2 ≤ |1 / (q : ℝ) - x| := by
          rcases hnotP with hlt | hgt
          · have h1q : 4 * θ < 1 / (q : ℝ) := by
              rw [lt_div_iff₀ hq0]
              have := (lt_div_iff₀ hθ).mp hlt; linarith
            exact (by linarith : θ / 2 ≤ 1 / (q : ℝ) - x).trans (le_abs_self _)
          · have h1q : 1 / (q : ℝ) < θ / 4 := by
              rw [div_lt_iff₀ hq0]
              have := (div_lt_iff₀ hθ).mp hgt; linarith
            exact (by linarith : θ / 2 ≤ -(1 / (q : ℝ) - x)).trans (neg_le_abs _)
        have h12 : 1 + (N : ℝ) * θ ≤ 2 * (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|) := by
          rw [abs_mul, abs_of_pos hN0]; nlinarith
        have hpM : (1 + (N : ℝ) * θ) ^ M ≤ (2 : ℝ) ^ M * (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|) ^ M := by
          calc (1 + (N : ℝ) * θ) ^ M ≤ (2 * (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|)) ^ M :=
                pow_le_pow_left₀ (by positivity) h12 M
            _ = (2 : ℝ) ^ M * (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|) ^ M := mul_pow _ _ _
        have hphi : ‖phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))‖ ≤ (2 : ℝ) ^ M * CΦ / (1 + (N : ℝ) * θ) ^ M := by
          calc ‖phiHat Φ _‖ ≤ CΦ / (1 + |(N : ℝ) * (1 / (q : ℝ) - x)|) ^ M := hbΦ _
            _ ≤ (2 : ℝ) ^ M * CΦ / (1 + (N : ℝ) * θ) ^ M := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hpM]
        have hwb := wCut_bounds hWc hWsupp hW0 hWpos (Q₀ : ℝ) (q : ℝ)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwb.1,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := svV_nonneg 1 q; positivity)]
        have hcoef : svV 1 q * (N : ℝ) / (q : ℝ) ^ 2 ≤ (N : ℝ) := by
          rw [show svV 1 q * (N : ℝ) / (q : ℝ) ^ 2 = (svV 1 q / (q : ℝ) ^ 2) * (N : ℝ) by ring]
          exact mul_le_of_le_one_left hN0.le (svV_div_sq_le_one 1 q hq1)
        calc wCut W (Q₀ : ℝ) (q : ℝ) * (svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) * ‖phiHat Φ _‖
            ≤ 1 * (N : ℝ) * ((2 : ℝ) ^ M * CΦ / (1 + (N : ℝ) * θ) ^ M) :=
              mul_le_mul (mul_le_mul hwb.2 hcoef (by have := svV_nonneg 1 q; positivity) zero_le_one)
                hphi (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ M * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by ring
    _ = (((Finset.Icc 1 (2 * Q₀)).filter (fun q => ¬ P q)).card : ℝ) *
          ((2 : ℝ) ^ M * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Q₀ : ℝ)) * ((2 : ℝ) ^ M * CΦ * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * (2 : ℝ) ^ M * CΦ * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by ring

/-- Extracted helper for the pointwise error bound `hErr_pt` on `[θ', (3/2) θ']`. -/
private lemma subinterval_err_pt_bound {Φ W : ℝ → ℝ} {M N Q₀ a₀ : ℕ}
    {θ θ' Ctrunc Cpois Cua Ca1f : ℝ}
    (hN1 : 1 ≤ N) (hNge2 : (2 : ℝ) ≤ (N : ℝ)) (hQ₀2 : 2 ≤ Q₀) (hQ₀R : (Q₀ : ℝ) = (N : ℝ) ^ 4)
    (hθ : 0 < θ) (hθ8 : θ ≤ 1 / 8) (hθθ' : θ ≤ θ') (hθ'2θ : (3 / 2 : ℝ) * θ' ≤ 2 * θ)
    (hNθ_ge6 : 6 ≤ (N : ℝ) * θ) (hdecay_1Nθ : 1 / (1 + (N : ℝ) * θ) ^ M ≤ 1 / (N : ℝ) ^ 19)
    (ha₀_def : a₀ = if (9 / 16 : ℝ) ≤ (N : ℝ) * θ ^ 2 then 2 else 1)
    (hCpois : 0 < Cpois) (hCua : 0 < Cua) (hCa1f : 0 < Ca1f)
    (Htrunc : ∀ x : ℝ,
      ‖(∑ n ∈ Finset.Icc 1 (2 * N), ((Φ ((n : ℝ) / (N : ℝ)) * (singS n - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ))) -
        (∑ p ∈ indexPair 2 (2 * Q₀), (wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) * termP Φ N p.1 p.2 x)‖ ≤
        Ctrunc * (N : ℝ) ^ 2 / (Q₀ : ℝ))
    (Hpois : ∀ x : ℝ, θ ≤ x → x ≤ 2 * θ → x ≤ 1 / 4 → 1 ≤ (N : ℝ) * x →
      ‖(∑ p ∈ indexPair 2 (2 * Q₀), (wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) * termP Φ N p.1 p.2 x) -
        (∑ a ∈ Finset.Icc 1 ⌊8 * θ * (Q₀ : ℝ)⌋₊, ∑ q ∈ Finset.Icc 1 (2 * Q₀),
          (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV a q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
            phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x)))‖ ≤
        Cpois * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M)
    (Hua : ∀ (a : ℕ) (x : ℝ), 1 ≤ a → θ' ≤ x → x ≤ (3 / 2 : ℝ) * θ' → x ≤ 2 * θ →
      let s₀ := (N : ℝ) * θ' ^ 2 / (a : ℝ)
      let Ta : ℂ := ∑ q ∈ Finset.Icc 1 (2 * Q₀),
        (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV a q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))
      let Ua : ℂ := (((N : ℝ) / ((a : ℝ) / x) ^ 2 : ℝ) : ℂ) *
        ∑' n : ℕ, ((svV a (n + 1) - svM a : ℝ) : ℂ) *
          kVar Φ W N Q₀ a s₀ ((a : ℝ) / x) ((((n + 1 : ℕ) : ℝ) - (a : ℝ) / x) * s₀)
      let Ma : ℂ := ∑ q ∈ Finset.Icc 1 (2 * Q₀),
        (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))
      ‖Ta - (Ua + (svM a : ℂ) * Ma)‖ ≤ Cua * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M)
    (Ha1f : ∀ x : ℝ, θ ≤ x → x ≤ 2 * θ →
      ‖(∑ q ∈ Finset.Icc 1 (2 * Q₀),
          (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
            phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))) -
        (∑ q ∈ (Finset.Icc 1 (2 * Q₀)).filter (fun q : ℕ => (1 / 4 : ℝ) / θ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 / θ),
          (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
            phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x)))‖ ≤
        Ca1f * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) :
    let Amax : ℕ := ⌊8 * θ * (Q₀ : ℝ)⌋₊
    let s₀_fn : ℕ → ℝ := fun a => (N : ℝ) * θ' ^ 2 / (a : ℝ)
    let Ua_fn : ℕ → ℝ → ℂ := fun a x =>
      (((N : ℝ) / ((a : ℝ) / x) ^ 2 : ℝ) : ℂ) *
        ∑' n : ℕ, ((svV a (n + 1) - svM a : ℝ) : ℂ) *
          kVar Φ W N Q₀ a (s₀_fn a) ((a : ℝ) / x) ((((n + 1 : ℕ) : ℝ) - (a : ℝ) / x) * s₀_fn a)
    let Ma_fn : ℕ → ℝ → ℂ := fun a x =>
      (svM a : ℂ) * ∑ q ∈ Finset.Icc 1 (2 * Q₀),
        (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))
    let Opt1 : ℝ → ℂ := fun x =>
      if a₀ = 2 ∧ 1 ≤ Amax then
        ∑ q ∈ (Finset.Icc 1 (2 * Q₀)).filter (fun q : ℕ => (1 / 4 : ℝ) / θ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 / θ),
          (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
            phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))
      else 0
    let F : ℝ → ℂ := fun x =>
      ∑ n ∈ Finset.Icc 1 (2 * N), ((Φ ((n : ℝ) / (N : ℝ)) * (singS n - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ))
    ∀ x ∈ Set.Icc θ' ((3 / 2 : ℝ) * θ'),
      ‖F x - ((∑ a ∈ Finset.Icc a₀ Amax, Ua_fn a x) + (∑ a ∈ Finset.Icc a₀ Amax, Ma_fn a x) + Opt1 x)‖ ≤
        (Ctrunc + Cpois + 8 * Cua + Ca1f) / (N : ℝ) ^ 2 := by
  intro Amax s₀_fn Ua_fn Ma_fn Opt1 F x hx
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hxθ : θ ≤ x := hθθ'.trans hx.1
  have hx2θ : x ≤ 2 * θ := hx.2.trans hθ'2θ
  have hx4 : x ≤ 1 / 4 := by linarith
  have hNx : 1 ≤ (N : ℝ) * x := by nlinarith [hNθ_ge6]
  have h1 := Htrunc x
  have h2 := Hpois x hxθ hx2θ hx4 hNx
  let Ta_fn : ℕ → ℂ := fun a =>
    ∑ q ∈ Finset.Icc 1 (2 * Q₀),
      (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV a q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
        phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))
  have hAmax_le : (Amax : ℝ) ≤ 8 * θ * (Q₀ : ℝ) := Nat.floor_le (by positivity)
  have ha₀1 : 1 ≤ a₀ := by rw [ha₀_def]; split_ifs <;> omega
  have h3 : ‖(∑ a ∈ Finset.Icc 1 Amax, Ta_fn a) -
      ((∑ a ∈ Finset.Icc a₀ Amax, Ua_fn a x) + (∑ a ∈ Finset.Icc a₀ Amax, Ma_fn a x) + Opt1 x)‖ ≤
      (8 * Cua + Ca1f) * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
    have ha_diff : ∀ a ∈ Finset.Icc a₀ Amax,
        ‖Ta_fn a - (Ua_fn a x + Ma_fn a x)‖ ≤ Cua * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
      intro a ha
      have ha1 : 1 ≤ a := le_trans ha₀1 (Finset.mem_Icc.mp ha).1
      exact Hua a x ha1 hx.1 hx.2 hx2θ
    by_cases hcase : a₀ = 2 ∧ 1 ≤ Amax
    · have hsplit : (∑ a ∈ Finset.Icc 1 Amax, Ta_fn a) = Ta_fn 1 + ∑ a ∈ Finset.Icc 2 Amax, Ta_fn a := by
        have hset : Finset.Icc 1 Amax = insert 1 (Finset.Icc 2 Amax) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hset, Finset.sum_insert (by simp)]
      have hOpt : Opt1 x = ∑ q ∈ (Finset.Icc 1 (2 * Q₀)).filter
          (fun q : ℕ => (1 / 4 : ℝ) / θ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 / θ),
          (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
            phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x)) := by unfold Opt1; rw [ite_eq_left hcase]
      have hMain : (∑ a ∈ Finset.Icc a₀ Amax, Ua_fn a x) + (∑ a ∈ Finset.Icc a₀ Amax, Ma_fn a x) =
          ∑ a ∈ Finset.Icc 2 Amax, (Ua_fn a x + Ma_fn a x) := by
        rw [hcase.1, ← Finset.sum_add_distrib]
      have hre : (∑ a ∈ Finset.Icc 1 Amax, Ta_fn a) -
          ((∑ a ∈ Finset.Icc a₀ Amax, Ua_fn a x) + (∑ a ∈ Finset.Icc a₀ Amax, Ma_fn a x) + Opt1 x) =
          (Ta_fn 1 - Opt1 x) + ∑ a ∈ Finset.Icc 2 Amax, (Ta_fn a - (Ua_fn a x + Ma_fn a x)) := by
        rw [hsplit, hMain, Finset.sum_sub_distrib]; ring
      rw [hre]
      have hT1 : ‖Ta_fn 1 - Opt1 x‖ ≤ Ca1f * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
        rw [hOpt]
        simpa [Ta_fn] using Ha1f x hxθ hx2θ
      have hTrest : ‖∑ a ∈ Finset.Icc 2 Amax, (Ta_fn a - (Ua_fn a x + Ma_fn a x))‖ ≤
          8 * Cua * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
        calc ‖∑ a ∈ Finset.Icc 2 Amax, (Ta_fn a - (Ua_fn a x + Ma_fn a x))‖
            ≤ ∑ a ∈ Finset.Icc 2 Amax, ‖Ta_fn a - (Ua_fn a x + Ma_fn a x)‖ := norm_sum_le _ _
          _ ≤ ∑ _a ∈ Finset.Icc 2 Amax, (Cua * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) :=
              Finset.sum_le_sum (fun a ha => ha_diff a (by rwa [hcase.1]))
          _ = ((Finset.Icc 2 Amax).card : ℝ) * (Cua * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (8 * (Q₀ : ℝ)) * (Cua * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hc : (Finset.Icc 2 Amax).card ≤ Amax := by rw [Nat.card_Icc]; omega
              have hcR : ((Finset.Icc 2 Amax).card : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast hc
              nlinarith
          _ = 8 * Cua * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by ring
      have hQ1 : (Q₀ : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (show 1 ≤ Q₀ by omega)
        nlinarith
      have hT1' : ‖Ta_fn 1 - Opt1 x‖ ≤ Ca1f * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M :=
        hT1.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ1 hCa1f.le) hN0.le) (by positivity))
      exact (norm_add_le _ _).trans ((add_le_add hT1' hTrest).trans_eq (by ring))
    · have hOpt0 : Opt1 x = 0 := by unfold Opt1; rw [ite_eq_right hcase]
      rw [hOpt0, add_zero]
      have hIcc_eq : Finset.Icc 1 Amax = Finset.Icc a₀ Amax := by
        by_cases ha2 : a₀ = 2
        · have hA0 : Amax = 0 := by omega
          simp [ha2, hA0]
        · have ha1 : a₀ = 1 := by rw [ha₀_def] at ha2 ⊢; split_ifs at ha2 ⊢ <;> omega
          rw [ha1]
      rw [hIcc_eq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      calc ‖∑ a ∈ Finset.Icc a₀ Amax, (Ta_fn a - (Ua_fn a x + Ma_fn a x))‖
          ≤ ∑ _a ∈ Finset.Icc a₀ Amax, (Cua * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum ha_diff)
        _ = ((Finset.Icc a₀ Amax).card : ℝ) * (Cua * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * (Q₀ : ℝ)) * (Cua * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : (Finset.Icc a₀ Amax).card ≤ Amax := by rw [Nat.card_Icc]; omega
            have hcR : ((Finset.Icc a₀ Amax).card : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast hc
            nlinarith
        _ ≤ (8 * Cua + Ca1f) * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
            have hnn : 0 ≤ Ca1f * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by positivity
            linarith only [hnn,
              show 8 * (Q₀ : ℝ) * (Cua * (Q₀ : ℝ) * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M) =
                8 * Cua * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M by ring,
              show (8 * Cua + Ca1f) * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M =
                8 * Cua * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M +
                Ca1f * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M by ring]
  have htri : ‖F x - ((∑ a ∈ Finset.Icc a₀ Amax, Ua_fn a x) + (∑ a ∈ Finset.Icc a₀ Amax, Ma_fn a x) + Opt1 x)‖ ≤
      Ctrunc * (N : ℝ) ^ 2 / (Q₀ : ℝ) +
      (Cpois + 8 * Cua + Ca1f) * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M := by
    let mid1 := ∑ p ∈ indexPair 2 (2 * Q₀), (wCut W (Q₀ : ℝ) (p.1 : ℝ) : ℂ) * termP Φ N p.1 p.2 x
    let mid2 := ∑ a ∈ Finset.Icc 1 Amax, Ta_fn a
    have ha1 := norm_sub_le_norm_sub_add_norm_sub (F x) mid1
      ((∑ a ∈ Finset.Icc a₀ Amax, Ua_fn a x) + (∑ a ∈ Finset.Icc a₀ Amax, Ma_fn a x) + Opt1 x)
    have ha2 := norm_sub_le_norm_sub_add_norm_sub mid1 mid2
      ((∑ a ∈ Finset.Icc a₀ Amax, Ua_fn a x) + (∑ a ∈ Finset.Icc a₀ Amax, Ma_fn a x) + Opt1 x)
    change ‖F x - mid1‖ ≤ _ at h1
    change ‖mid1 - mid2‖ ≤ _ at h2
    linarith only [ha1, ha2, h1, h2, h3,
      show (Cpois + 8 * Cua + Ca1f) * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M =
        Cpois * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M +
        (8 * Cua + Ca1f) * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M by ring]
  have hpow1 : (N : ℝ) ^ 2 / (Q₀ : ℝ) = 1 / (N : ℝ) ^ 2 := by
    rw [hQ₀R]; field_simp [hN0.ne']
  have hpow2 : (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M ≤ 1 / (N : ℝ) ^ 2 := by
    rw [hQ₀R, show ((N : ℝ) ^ 4) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M =
        (N : ℝ) ^ 9 * (1 / (1 + (N : ℝ) * θ) ^ M) by ring]
    calc (N : ℝ) ^ 9 * (1 / (1 + (N : ℝ) * θ) ^ M)
        ≤ (N : ℝ) ^ 9 * (1 / (N : ℝ) ^ 19) := mul_le_mul_of_nonneg_left hdecay_1Nθ (by positivity)
      _ = 1 / (N : ℝ) ^ 10 := by field_simp [hN0.ne']
      _ ≤ 1 / (N : ℝ) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_right₀ (by linarith) (by norm_num))
  calc ‖F x - ((∑ a ∈ Finset.Icc a₀ Amax, Ua_fn a x) + (∑ a ∈ Finset.Icc a₀ Amax, Ma_fn a x) + Opt1 x)‖
      ≤ Ctrunc * (1 / (N : ℝ) ^ 2) + (Cpois + 8 * Cua + Ca1f) * (1 / (N : ℝ) ^ 2) := by
        have hmul1 : Ctrunc * (N : ℝ) ^ 2 / (Q₀ : ℝ) = Ctrunc * (1 / (N : ℝ) ^ 2) := by
          rw [mul_div_assoc, hpow1]
        have hmul2 : (Cpois + 8 * Cua + Ca1f) * (Q₀ : ℝ) ^ 2 * (N : ℝ) / (1 + (N : ℝ) * θ) ^ M ≤
            (Cpois + 8 * Cua + Ca1f) * (1 / (N : ℝ) ^ 2) := by
          rw [mul_assoc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hpow2 (by positivity)
        linarith only [htri, hmul1, hmul2]
    _ = (Ctrunc + Cpois + 8 * Cua + Ca1f) / (N : ℝ) ^ 2 := by ring

/-- Extracted helper for the pointwise mean bound `hMean_pt` on `[θ', (3/2) θ']`. -/
private lemma subinterval_mean_pt_bound {Φ W : ℝ → ℝ} {M N Q₀ a₀ : ℕ}
    {θ θ' z Cmean S3 : ℝ}
    (hN1 : 1 ≤ N) (hNge2 : (2 : ℝ) ≤ (N : ℝ)) (hQ₀R : (Q₀ : ℝ) = (N : ℝ) ^ 4)
    (hθ : 0 < θ) (hθ8 : θ ≤ 1 / 8) (hθθ' : θ ≤ θ') (hθ'2θ : (3 / 2 : ℝ) * θ' ≤ 2 * θ)
    (hz2_eq : z ^ 2 = (N : ℝ) * θ ^ 2) (hNθ_ge6 : 6 ≤ (N : ℝ) * θ)
    (hdecay_Nθ : 1 / ((N : ℝ) * θ) ^ M ≤ 1 / (N : ℝ) ^ 19)
    (hdecay_1Nθ : 1 / (1 + (N : ℝ) * θ) ^ M ≤ 1 / (N : ℝ) ^ 19)
    (ha₀1 : 1 ≤ a₀) (hCmean : 0 < Cmean)
    (hS3 : Summable (fun a : ℕ => (a : ℝ) ^ (-3 : ℝ))) (hS3eq : S3 = ∑' a : ℕ, (a : ℝ) ^ (-3 : ℝ))
    (Hmean : ∀ (a : ℕ) (x : ℝ), 1 ≤ a → θ ≤ x → x ≤ 2 * θ → x ≤ 1 / 4 → 1 ≤ (N : ℝ) * x →
      ‖∑ q ∈ Finset.Icc 1 (2 * Q₀),
        (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))‖ ≤
        Cmean * (((N : ℝ) * x ^ 2) ^ 2 / (a : ℝ) ^ 3 + 1 / ((N : ℝ) ^ 2 * (a : ℝ) ^ 3) +
          1 / ((a : ℝ) * (1 + (N : ℝ) * x) ^ M) +
          if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then 1 / ((a : ℝ) * ((N : ℝ) * θ) ^ M) else 0)) :
    let Amax : ℕ := ⌊8 * θ * (Q₀ : ℝ)⌋₊
    let Ma_fn : ℕ → ℝ → ℂ := fun a x =>
      (svM a : ℂ) * ∑ q ∈ Finset.Icc 1 (2 * Q₀),
        (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))
    ∀ x ∈ Set.Icc θ' ((3 / 2 : ℝ) * θ'),
      ‖∑ a ∈ Finset.Icc a₀ Amax, Ma_fn a x‖ ≤
        Real.exp 3 * Cmean * (16 * S3 * z ^ 4 + 2 * S3 / (N : ℝ) ^ 2 + 40 / (N : ℝ) ^ 2) := by
  intro Amax Ma_fn x hx
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hS3nn : 0 ≤ S3 := by rw [hS3eq]; exact tsum_nonneg (fun a => Real.rpow_nonneg (Nat.cast_nonneg a) _)
  have hxθ : θ ≤ x := hθθ'.trans hx.1
  have hx2θ : x ≤ 2 * θ := hx.2.trans hθ'2θ
  have hx4 : x ≤ 1 / 4 := by linarith
  have hNx : 1 ≤ (N : ℝ) * x := by nlinarith [hNθ_ge6]
  have hNx2 : ((N : ℝ) * x ^ 2) ^ 2 ≤ 16 * z ^ 4 := by
    have h1 : (N : ℝ) * x ^ 2 ≤ 4 * z ^ 2 := by rw [hz2_eq]; nlinarith [hx2θ, hθ]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith [show (4 * z ^ 2) ^ 2 = 16 * z ^ 4 by ring]
  have hsum_a3 : (∑ a ∈ Finset.Icc a₀ Amax, (1 : ℝ) / (a : ℝ) ^ 3) ≤ S3 := by
    have heq : (∑ a ∈ Finset.Icc a₀ Amax, (1 : ℝ) / (a : ℝ) ^ 3) =
        ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (-3 : ℝ) := by
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have ha1 : 1 ≤ a := le_trans ha₀1 (Finset.mem_Icc.mp ha).1
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      rw [Real.rpow_neg ha0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    rw [heq, hS3eq]
    exact hS3.sum_le_tsum _ (fun a _ => Real.rpow_nonneg (Nat.cast_nonneg a) _)
  have hsum_1a : (∑ a ∈ Finset.Icc a₀ Amax, (1 : ℝ) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ M)) ≤
      8 / (N : ℝ) ^ 2 := by
    have hterm : ∀ a ∈ Finset.Icc a₀ Amax,
        (1 : ℝ) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ M) ≤ 1 / (N : ℝ) ^ 19 := by
      intro a ha
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast le_trans ha₀1 (Finset.mem_Icc.mp ha).1
      calc (1 : ℝ) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ M)
          ≤ 1 / (1 + (N : ℝ) * θ) ^ M := by
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            have hp : (1 + (N : ℝ) * θ) ^ M ≤ (1 + (N : ℝ) * x) ^ M :=
              pow_le_pow_left₀ (by positivity) (by nlinarith) M
            nlinarith [pow_pos (by positivity : 0 < 1 + (N : ℝ) * x) M]
        _ ≤ 1 / (N : ℝ) ^ 19 := hdecay_1Nθ
    have hcard : ((Finset.Icc a₀ Amax).card : ℝ) ≤ 8 * (Q₀ : ℝ) := by
      have hc : (Finset.Icc a₀ Amax).card ≤ Amax := by rw [Nat.card_Icc]; omega
      have hcR : ((Finset.Icc a₀ Amax).card : ℝ) ≤ (Amax : ℝ) := by exact_mod_cast hc
      have hA : (Amax : ℝ) ≤ 8 * θ * (Q₀ : ℝ) := Nat.floor_le (by positivity)
      nlinarith
    calc (∑ a ∈ Finset.Icc a₀ Amax, (1 : ℝ) / ((a : ℝ) * (1 + (N : ℝ) * x) ^ M))
        ≤ ∑ _a ∈ Finset.Icc a₀ Amax, (1 / (N : ℝ) ^ 19) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc a₀ Amax).card : ℝ) * (1 / (N : ℝ) ^ 19) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * (Q₀ : ℝ)) * (1 / (N : ℝ) ^ 19) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 8 / (N : ℝ) ^ 15 := by rw [hQ₀R]; field_simp [hN0.ne']
      _ ≤ 8 / (N : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsum_big : (∑ a ∈ Finset.Icc a₀ Amax,
      if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then 1 / ((a : ℝ) * ((N : ℝ) * θ) ^ M) else 0) ≤
      32 / (N : ℝ) ^ 2 := by
    have hterm : ∀ a ∈ Finset.Icc a₀ Amax,
        (if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then 1 / ((a : ℝ) * ((N : ℝ) * θ) ^ M) else 0) ≤
        4 / (θ * (Q₀ : ℝ) * (N : ℝ) ^ 19) := by
      intro a _
      split_ifs with hb
      · calc 1 / ((a : ℝ) * ((N : ℝ) * θ) ^ M)
            = (1 / (a : ℝ)) * (1 / ((N : ℝ) * θ) ^ M) := by ring
          _ ≤ (4 / (θ * (Q₀ : ℝ))) * (1 / (N : ℝ) ^ 19) := by
              refine mul_le_mul ?_ hdecay_Nθ (by positivity) (by positivity)
              rw [div_le_div_iff₀ (by linarith [show 0 < (1 / 4 : ℝ) * θ * (Q₀ : ℝ) by rw [hQ₀R]; positivity]) (by rw [hQ₀R]; positivity)]
              linarith
          _ = 4 / (θ * (Q₀ : ℝ) * (N : ℝ) ^ 19) := by ring
      · rw [hQ₀R]; positivity
    have hcard : ((Finset.Icc a₀ Amax).card : ℝ) ≤ 8 * θ * (Q₀ : ℝ) := by
      have hc : (Finset.Icc a₀ Amax).card ≤ Amax := by rw [Nat.card_Icc]; omega
      exact (by exact_mod_cast hc : ((Finset.Icc a₀ Amax).card : ℝ) ≤ (Amax : ℝ)).trans
        (Nat.floor_le (by positivity))
    calc (∑ a ∈ Finset.Icc a₀ Amax, _)
        ≤ ∑ _a ∈ Finset.Icc a₀ Amax, (4 / (θ * (Q₀ : ℝ) * (N : ℝ) ^ 19)) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc a₀ Amax).card : ℝ) * (4 / (θ * (Q₀ : ℝ) * (N : ℝ) ^ 19)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * θ * (Q₀ : ℝ)) * (4 / (θ * (Q₀ : ℝ) * (N : ℝ) ^ 19)) :=
          mul_le_mul_of_nonneg_right hcard (by rw [hQ₀R]; positivity)
      _ = 32 / (N : ℝ) ^ 19 := by field_simp [hθ.ne', (show (Q₀ : ℝ) ≠ 0 by rw [hQ₀R]; positivity)]; norm_num
      _ ≤ 32 / (N : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by norm_num))
  calc ‖∑ a ∈ Finset.Icc a₀ Amax, Ma_fn a x‖
      ≤ ∑ a ∈ Finset.Icc a₀ Amax, ‖Ma_fn a x‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.Icc a₀ Amax, Real.exp 3 * Cmean *
          (16 * z ^ 4 * (1 / (a : ℝ) ^ 3) + (1 / (N : ℝ) ^ 2) * (1 / (a : ℝ) ^ 3) +
           1 / ((a : ℝ) * (1 + (N : ℝ) * x) ^ M) +
           if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then 1 / ((a : ℝ) * ((N : ℝ) * θ) ^ M) else 0) := by
        refine Finset.sum_le_sum (fun a ha => ?_)
        have ha1 : 1 ≤ a := le_trans ha₀1 (Finset.mem_Icc.mp ha).1
        have hMb := svM_bounds ha1
        have hmw := Hmean a x ha1 hxθ hx2θ hx4 hNx
        unfold Ma_fn
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hMb.1]
        calc svM a * ‖∑ q ∈ Finset.Icc 1 (2 * Q₀), _‖
            ≤ Real.exp 3 * (Cmean * (((N : ℝ) * x ^ 2) ^ 2 / (a : ℝ) ^ 3 + 1 / ((N : ℝ) ^ 2 * (a : ℝ) ^ 3) +
                1 / ((a : ℝ) * (1 + (N : ℝ) * x) ^ M) +
                if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then 1 / ((a : ℝ) * ((N : ℝ) * θ) ^ M) else 0)) :=
              mul_le_mul hMb.2 hmw (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ Real.exp 3 * Cmean *
                (16 * z ^ 4 * (1 / (a : ℝ) ^ 3) + (1 / (N : ℝ) ^ 2) * (1 / (a : ℝ) ^ 3) +
                 1 / ((a : ℝ) * (1 + (N : ℝ) * x) ^ M) +
                 if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then 1 / ((a : ℝ) * ((N : ℝ) * θ) ^ M) else 0) := by
              rw [← mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have h1 : ((N : ℝ) * x ^ 2) ^ 2 / (a : ℝ) ^ 3 ≤ 16 * z ^ 4 * (1 / (a : ℝ) ^ 3) := by
                rw [mul_one_div]; exact div_le_div_of_nonneg_right hNx2 (by positivity)
              have h2 : 1 / ((N : ℝ) ^ 2 * (a : ℝ) ^ 3) = (1 / (N : ℝ) ^ 2) * (1 / (a : ℝ) ^ 3) := by ring
              linarith only [h1, h2]
    _ = Real.exp 3 * Cmean *
          (16 * z ^ 4 * (∑ a ∈ Finset.Icc a₀ Amax, (1 : ℝ) / (a : ℝ) ^ 3) +
           (1 / (N : ℝ) ^ 2) * (∑ a ∈ Finset.Icc a₀ Amax, (1 : ℝ) / (a : ℝ) ^ 3) +
           (∑ a ∈ Finset.Icc a₀ Amax, 1 / ((a : ℝ) * (1 + (N : ℝ) * x) ^ M)) +
           (∑ a ∈ Finset.Icc a₀ Amax,
             if (1 / 4 : ℝ) * θ * (Q₀ : ℝ) < (a : ℝ) then 1 / ((a : ℝ) * ((N : ℝ) * θ) ^ M) else 0)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ Real.exp 3 * Cmean * (16 * S3 * z ^ 4 + 2 * S3 / (N : ℝ) ^ 2 + 40 / (N : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := mul_le_mul_of_nonneg_left hsum_a3 (by positivity : 0 ≤ 16 * z ^ 4)
        have h2 := mul_le_mul_of_nonneg_left hsum_a3 (by positivity : 0 ≤ 1 / (N : ℝ) ^ 2)
        have hS3N : 0 ≤ S3 / (N : ℝ) ^ 2 := by positivity
        linarith only [h1, h2, hsum_1a, hsum_big, hS3N,
          show 16 * z ^ 4 * S3 = 16 * S3 * z ^ 4 by ring,
          show 1 / (N : ℝ) ^ 2 * S3 = S3 / (N : ℝ) ^ 2 by ring,
          show 2 * S3 / (N : ℝ) ^ 2 = 2 * (S3 / (N : ℝ) ^ 2) by ring,
          show 8 / (N : ℝ) ^ 2 + 32 / (N : ℝ) ^ 2 = 40 / (N : ℝ) ^ 2 by ring]

/-- Extracted helper for the main L² integral bound on `J := Set.Icc θ' ((3/2) * θ')`. -/
private lemma subinterval_main_L2_bound {Φ W : ℝ → ℝ} {N Q₀ a₀ Amax : ℕ}
    {θ θ' z δ Cvar S54 S94 : ℝ}
    (hN1024 : 1024 ≤ N) (hθ : 0 < θ) (hθθ' : θ ≤ θ') (hθ'le : θ' ≤ (4 / 3 : ℝ) * θ)
    (hzpos : 0 < z) (hz : z ≤ 1) (hz2_eq : z ^ 2 = (N : ℝ) * θ ^ 2)
    (hNθ_ge6 : 6 ≤ (N : ℝ) * θ) (hδ : 0 < δ) (hδ1 : δ < 1) (hCvar : 0 < Cvar)
    (ha₀_def : a₀ = if (9 / 16 : ℝ) ≤ (N : ℝ) * θ ^ 2 then 2 else 1)
    (hS54 : Summable (fun a : ℕ => (a : ℝ) ^ (-5 / 4 : ℝ))) (hS54eq : S54 = ∑' a : ℕ, (a : ℝ) ^ (-5 / 4 : ℝ))
    (hS94 : Summable (fun a : ℕ => (a : ℝ) ^ (-9 / 4 + δ / 2 : ℝ)))
    (hS94eq : S94 = ∑' a : ℕ, (a : ℝ) ^ (-9 / 4 + δ / 2 : ℝ))
    (Hvar : ∀ a : ℕ, 1 ≤ a →
      let s₀ := (N : ℝ) * θ' ^ 2 / (a : ℝ)
      let Q := (2 / 3 : ℝ) * (a : ℝ) / θ'
      s₀ ≤ 1 → 16 ≤ Q → 4 ≤ Q * s₀ →
      let Ua : ℝ → ℂ := fun x =>
        (((N : ℝ) / ((a : ℝ) / x) ^ 2 : ℝ) : ℂ) *
          ∑' n : ℕ, ((svV a (n + 1) - svM a : ℝ) : ℂ) *
            kVar Φ W N Q₀ a s₀ ((a : ℝ) / x) ((((n + 1 : ℕ) : ℝ) - (a : ℝ) / x) * s₀)
      IntegrableOn (fun x => ‖Ua x‖ ^ 2) (Set.Icc θ' ((3 / 2 : ℝ) * θ')) ∧
      (∫ x in Set.Icc θ' ((3 / 2 : ℝ) * θ'), ‖Ua x‖ ^ 2) ≤
        Cvar * θ' * ((N : ℝ) * θ' ^ 2) ^ ((3 / 2 : ℝ) - δ / 4) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2)) :
    let s₀_fn : ℕ → ℝ := fun a => (N : ℝ) * θ' ^ 2 / (a : ℝ)
    let Ua_fn : ℕ → ℝ → ℂ := fun a x =>
      (((N : ℝ) / ((a : ℝ) / x) ^ 2 : ℝ) : ℂ) *
        ∑' n : ℕ, ((svV a (n + 1) - svM a : ℝ) : ℂ) *
          kVar Φ W N Q₀ a (s₀_fn a) ((a : ℝ) / x) ((((n + 1 : ℕ) : ℝ) - (a : ℝ) / x) * s₀_fn a)
    (∀ x : ℝ, ‖∑ a ∈ Finset.Icc a₀ Amax, Ua_fn a x‖ ^ 2 ≤
        S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) ∧
    IntegrableOn (fun x => S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2)
      (Set.Icc θ' ((3 / 2 : ℝ) * θ')) ∧
    (∫ x in Set.Icc θ' ((3 / 2 : ℝ) * θ'),
        S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) ≤
      S54 * S94 * Cvar * 100 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by
  intro s₀_fn Ua_fn
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hθ'0 : 0 < θ' := lt_of_lt_of_le hθ hθθ'
  have ha₀1 : 1 ≤ a₀ := by rw [ha₀_def]; split_ifs <;> omega
  have hS54nn : 0 ≤ S54 := by rw [hS54eq]; exact tsum_nonneg (fun a => Real.rpow_nonneg (Nat.cast_nonneg a) _)
  have hS94nn : 0 ≤ S94 := by rw [hS94eq]; exact tsum_nonneg (fun a => Real.rpow_nonneg (Nat.cast_nonneg a) _)
  let J := Set.Icc θ' ((3 / 2 : ℝ) * θ')
  have hUa_single : ∀ a ∈ Finset.Icc a₀ Amax,
      IntegrableOn (fun x => ‖Ua_fn a x‖ ^ 2) J ∧
      (∫ x in J, ‖Ua_fn a x‖ ^ 2) ≤
        Cvar * 100 * θ * z ^ (3 - δ / 2) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2) := by
    intro a ha
    have ha_ge : a₀ ≤ a := (Finset.mem_Icc.mp ha).1
    have ha1 : 1 ≤ a := le_trans ha₀1 ha_ge
    have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hs₀1 : s₀_fn a ≤ 1 := by
      unfold s₀_fn
      rw [div_le_one ha0]
      by_cases hhi : (9 / 16 : ℝ) ≤ (N : ℝ) * θ ^ 2
      · have ha2 : 2 ≤ a := by rw [ha₀_def, ite_eq_left hhi] at ha_ge; exact ha_ge
        have ha2R : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
        have hθ'2 : θ' ^ 2 ≤ (16 / 9 : ℝ) * θ ^ 2 := by nlinarith
        have hNθ2 : (N : ℝ) * θ ^ 2 ≤ 1 := by rw [← hz2_eq]; nlinarith
        nlinarith
      · push Not at hhi
        have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have hθ'2 : θ' ^ 2 ≤ (16 / 9 : ℝ) * θ ^ 2 := by nlinarith
        nlinarith
    have hQ16 : 16 ≤ (2 / 3 : ℝ) * (a : ℝ) / θ' := by
      rw [le_div_iff₀ hθ'0]
      have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have hN1024R : (1024 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1024
      have hNθ2 : (N : ℝ) * θ ^ 2 ≤ 1 := by rw [← hz2_eq]; nlinarith
      have hθ_ub : θ ≤ 1 / 32 := by nlinarith
      nlinarith
    have hQs4 : 4 ≤ (2 / 3 : ℝ) * (a : ℝ) / θ' * s₀_fn a := by
      unfold s₀_fn
      have heq : (2 / 3 : ℝ) * (a : ℝ) / θ' * ((N : ℝ) * θ' ^ 2 / (a : ℝ)) = (2 / 3 : ℝ) * ((N : ℝ) * θ') := by
        field_simp [hθ'0.ne', ha0.ne']
      rw [heq]; nlinarith
    have hhv := Hvar a ha1 hs₀1 hQ16 hQs4
    refine ⟨hhv.1, hhv.2.trans ?_⟩
    have hNθ'2 : (N : ℝ) * θ' ^ 2 ≤ (16 / 9 : ℝ) * z ^ 2 := by
      rw [hz2_eq]
      have hθ'2 : θ' ^ 2 ≤ (16 / 9 : ℝ) * θ ^ 2 := by nlinarith [hθ'0, hθ'le]
      nlinarith [hN0, hθ'2]
    have hexp_nn : 0 ≤ (3 / 2 : ℝ) - δ / 4 := by linarith
    have hrpow : ((N : ℝ) * θ' ^ 2) ^ ((3 / 2 : ℝ) - δ / 4) ≤ 8 * z ^ (3 - δ / 2) := by
      have h1 : ((N : ℝ) * θ' ^ 2) ^ ((3 / 2 : ℝ) - δ / 4) ≤ ((16 / 9 : ℝ) * z ^ 2) ^ ((3 / 2 : ℝ) - δ / 4) :=
        Real.rpow_le_rpow (by positivity) hNθ'2 hexp_nn
      rw [Real.mul_rpow (by norm_num) (sq_nonneg z), ← Real.rpow_natCast z 2, ← Real.rpow_mul hzpos.le] at h1
      have h2 : (16 / 9 : ℝ) ^ ((3 / 2 : ℝ) - δ / 4) ≤ 8 := by
        calc (16 / 9 : ℝ) ^ ((3 / 2 : ℝ) - δ / 4) ≤ (4 : ℝ) ^ ((3 / 2 : ℝ) - δ / 4) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) hexp_nn
          _ ≤ (4 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 8 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
                ← Real.rpow_mul (by norm_num)]; norm_num
      have h3 : ((2 : ℕ) : ℝ) * ((3 / 2 : ℝ) - δ / 4) = 3 - δ / 2 := by push_cast; ring
      rw [h3] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hzpos.le _))
    calc Cvar * θ' * ((N : ℝ) * θ' ^ 2) ^ ((3 / 2 : ℝ) - δ / 4) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2)
        ≤ Cvar * ((4 / 3 : ℝ) * θ) * (8 * z ^ (3 - δ / 2)) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2) := by gcongr
      _ ≤ Cvar * 100 * θ * z ^ (3 - δ / 2) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2) := by
          have hnn : 0 ≤ Cvar * θ * z ^ (3 - δ / 2) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2) := by positivity
          linarith [show Cvar * ((4 / 3 : ℝ) * θ) * (8 * z ^ (3 - δ / 2)) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2) =
            (32 / 3 : ℝ) * (Cvar * θ * z ^ (3 - δ / 2) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2)) by ring,
            show Cvar * 100 * θ * z ^ (3 - δ / 2) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2) =
            100 * (Cvar * θ * z ^ (3 - δ / 2) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2)) by ring]
  have hMain_pt : ∀ x : ℝ,
      ‖∑ a ∈ Finset.Icc a₀ Amax, Ua_fn a x‖ ^ 2 ≤
        S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2 := by
    intro x
    have hnorm : ‖∑ a ∈ Finset.Icc a₀ Amax, Ua_fn a x‖ ≤
        ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (-5 / 4 : ℝ) * ((a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a ha => ?_))
      have ha1 : 1 ≤ a := le_trans ha₀1 (Finset.mem_Icc.mp ha).1
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      rw [← mul_assoc, ← Real.rpow_add ha0, show (-5 / 4 : ℝ) + 5 / 4 = 0 by norm_num, Real.rpow_zero, one_mul]
    have hcs := weighted_sq_sum_le (Finset.Icc a₀ Amax) (fun a => (a : ℝ) ^ (-5 / 4 : ℝ))
      (fun a => (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖) (fun a _ => Real.rpow_nonneg (Nat.cast_nonneg a) _)
    have hS54_le : (∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (-5 / 4 : ℝ)) ≤ S54 := by
      rw [hS54eq]; exact hS54.sum_le_tsum _ (fun a _ => Real.rpow_nonneg (Nat.cast_nonneg a) _)
    have hsimp : (∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (-5 / 4 : ℝ) * ((a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖) ^ 2) =
        ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have ha1 : 1 ≤ a := le_trans ha₀1 (Finset.mem_Icc.mp ha).1
      have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast ((a : ℝ) ^ (5 / 4 : ℝ)) 2, ← Real.rpow_mul ha0.le,
        ← Real.rpow_add ha0]
      congr 2; push_cast; ring
    calc ‖∑ a ∈ Finset.Icc a₀ Amax, Ua_fn a x‖ ^ 2
        ≤ (∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (-5 / 4 : ℝ) * ((a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (-5 / 4 : ℝ)) *
            (∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) := by
          rw [← hsimp]; exact hcs
      _ ≤ S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hS54_le
            (Finset.sum_nonneg (fun a _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg a) _) (sq_nonneg _)))
  have hMain_dom_int : IntegrableOn (fun x => S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) J :=
    (MeasureTheory.integrable_finsetSum (Finset.Icc a₀ Amax) (fun a ha => (hUa_single a ha).1.const_mul _)).const_mul S54
  refine ⟨hMain_pt, hMain_dom_int, ?_⟩
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ (fun a ha => (hUa_single a ha).1.const_mul _)]
  have hsum_le : (∑ a ∈ Finset.Icc a₀ Amax, ∫ x in J, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) ≤
      S94 * (Cvar * 100 * θ * z ^ (3 - δ / 2)) := by
    calc (∑ a ∈ Finset.Icc a₀ Amax, ∫ x in J, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2)
        = ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ∫ x in J, ‖Ua_fn a x‖ ^ 2 :=
          Finset.sum_congr rfl (fun a _ => integral_const_mul _ _)
      _ ≤ ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) *
            (Cvar * 100 * θ * z ^ (3 - δ / 2) * (a : ℝ) ^ ((-7 / 2 : ℝ) + δ / 2)) :=
          Finset.sum_le_sum (fun a ha =>
            mul_le_mul_of_nonneg_left (hUa_single a ha).2 (Real.rpow_nonneg (Nat.cast_nonneg a) _))
      _ = (∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (-9 / 4 + δ / 2 : ℝ)) * (Cvar * 100 * θ * z ^ (3 - δ / 2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a ha => ?_)
          have ha1 : 1 ≤ a := le_trans ha₀1 (Finset.mem_Icc.mp ha).1
          have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
          rw [mul_comm (Cvar * 100 * θ * z ^ (3 - δ / 2)), ← mul_assoc, ← Real.rpow_add ha0]
          congr 2; ring
      _ ≤ S94 * (Cvar * 100 * θ * z ^ (3 - δ / 2)) := by
          rw [hS94eq]
          exact mul_le_mul_of_nonneg_right
            (hS94.sum_le_tsum _ (fun a _ => Real.rpow_nonneg (Nat.cast_nonneg a) _)) (by positivity)
  have hz_cmp : θ * z ^ (3 - δ / 2) ≤ z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by
    have heq : z ^ (1 - δ) * (N : ℝ) * θ ^ 3 = θ * z ^ (3 - δ) := by
      have h1 : (N : ℝ) * θ ^ 3 = θ * z ^ 2 := by rw [hz2_eq]; ring
      rw [mul_assoc, h1, ← mul_assoc, mul_comm (z ^ (1 - δ)) θ, mul_assoc,
        ← Real.rpow_natCast z 2, ← Real.rpow_add hzpos]
      congr 2; push_cast; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hzpos hz (by linarith)) hθ.le
  calc S54 * ∑ a ∈ Finset.Icc a₀ Amax, ∫ x in J, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2
      ≤ S54 * (S94 * (Cvar * 100 * θ * z ^ (3 - δ / 2))) := mul_le_mul_of_nonneg_left hsum_le hS54nn
    _ = S54 * S94 * Cvar * 100 * (θ * z ^ (3 - δ / 2)) := by ring
    _ ≤ S54 * S94 * Cvar * 100 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3) :=
        mul_le_mul_of_nonneg_left hz_cmp (by positivity)
    _ = S54 * S94 * Cvar * 100 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by ring

/-- Subinterval L² bound for `F N x` on `[θ', (3/2) * θ'] ⊆ [θ, 2 * θ]`. -/
lemma subinterval_energy_bound (hRH : RiemannHypothesis) {Φ W : ℝ → ℝ}
    (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ) (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hW : ∀ n : ℕ, ContDiff ℝ n W) (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x)
    {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ) (θ θ' : ℝ),
      N₀ ≤ N → 0 < θ → θ ≤ 1 / 8 → (N : ℝ) ^ ε ≤ Real.pi * (N : ℝ) * θ →
      let z : ℝ := θ * Real.sqrt (N : ℝ)
      z ≤ 1 → θ ≤ θ' → (3 / 2 : ℝ) * θ' ≤ 2 * θ →
      let F : ℝ → ℂ := fun x =>
        ∑ n ∈ Finset.Icc 1 (2 * N), ((Φ ((n : ℝ) / (N : ℝ)) * (singS n - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ))
      (∫ x in Set.Icc θ' ((3 / 2 : ℝ) * θ'), ‖F x‖ ^ 2) ≤ C * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by
  let M : ℕ := ⌈20 / ε⌉₊ + 20
  have hM1 : 1 ≤ M := by unfold M; omega
  have hεM : (20 : ℝ) + 20 * ε ≤ ε * (M : ℝ) := by
    unfold M; push_cast
    have h1 : 20 / ε ≤ (⌈20 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 20 ≤ ε * (⌈20 / ε⌉₊ : ℝ) := (div_le_iff₀ hε).mp h1 |> fun h => by linarith
    nlinarith
  obtain ⟨Ctrunc, hCtrunc, Htrunc⟩ := smooth_trunc_F (hΦ 0).continuous hΦsupp (hW 0).continuous hWsupp hW0 hWpos
  obtain ⟨Cpois, hCpois, Hpois⟩ := poisson_reindexed_approx hΦ hΦsupp (hW 0).continuous hWsupp hW0 hWpos M
  obtain ⟨Cua, hCua, Hua⟩ := term_approx_Ua_Ma hΦ hΦsupp (hW 0).continuous hWsupp hW0 hWpos M
  obtain ⟨Ca1f, hCa1f, Ha1f⟩ := a1_filt_approx hΦ hΦsupp (hW 0).continuous hWsupp hW0 hWpos M
  obtain ⟨Cmean, hCmean, Hmean⟩ := weighted_mean_sum_bound hΦ hΦsupp hW hWsupp hW0 hWpos M hM1
  obtain ⟨Cvar, hCvar, Hvar⟩ := single_a_interval_bound hRH hΦ hΦsupp hW hWsupp hW0 hWpos hδ hδ1
  obtain ⟨Ca1, hCa1, Ha1⟩ := small_a1_high_z_bound hΦ hΦsupp (hW 0).continuous hWsupp hW0 hWpos
  have hS54 : Summable (fun a : ℕ => (a : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hS94 : Summable (fun a : ℕ => (a : ℝ) ^ (-9 / 4 + δ / 2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hS3 : Summable (fun a : ℕ => (a : ℝ) ^ (-3 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  let S54 : ℝ := ∑' a : ℕ, (a : ℝ) ^ (-5 / 4 : ℝ)
  let S94 : ℝ := ∑' a : ℕ, (a : ℝ) ^ (-9 / 4 + δ / 2 : ℝ)
  let S3 : ℝ := ∑' a : ℕ, (a : ℝ) ^ (-3 : ℝ)
  have hS54nn : 0 ≤ S54 := tsum_nonneg (fun a => Real.rpow_nonneg (Nat.cast_nonneg a) _)
  have hS94nn : 0 ≤ S94 := tsum_nonneg (fun a => Real.rpow_nonneg (Nat.cast_nonneg a) _)
  have hS3nn : 0 ≤ S3 := tsum_nonneg (fun a => Real.rpow_nonneg (Nat.cast_nonneg a) _)
  -- Choose N₀ large enough so:
  -- 1) `1024 ≤ N`, 2) `(N:ℝ)^ε ≥ 6 * π`, 3) `(π : ℝ)^(2*M) ≤ (N : ℝ)^4`
  let N_eps : ℕ := ⌈(6 * Real.pi) ^ (1 / ε)⌉₊ + 1
  let N_pi : ℕ := ⌈Real.pi ^ M⌉₊ + 1
  let N₀ : ℕ := max 1024 (max N_eps N_pi)
  let Cerr : ℝ := Ctrunc + Cpois + 8 * Cua + Ca1f + 40 * Real.exp 3 * Cmean
  let Cfinal : ℝ := 4 * (S54 * S94 * Cvar * 100 + 256 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 +
      4 * Ca1 + 128 * Cerr ^ 2) + 1
  refine ⟨Cfinal, by positivity, N₀, by unfold N₀; omega, ?_⟩
  intro N θ θ' hN hθ hθ8 hNε z hz hθθ' hθ'2θ F
  have hN1024 : 1024 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hθ'0 : 0 < θ' := lt_of_lt_of_le hθ hθθ'
  have hθ'le : θ' ≤ (4 / 3 : ℝ) * θ := by linarith
  have hzpos : 0 < z := mul_pos hθ (Real.sqrt_pos.mpr hN0)
  have hz2_eq : z ^ 2 = (N : ℝ) * θ ^ 2 := by
    unfold z; rw [mul_pow, Real.sq_sqrt hN0.le]; ring
  have hNθ_ge6 : (6 : ℝ) ≤ (N : ℝ) * θ := by
    have hNe : N_eps ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    have h1 : (6 * Real.pi) ^ (1 / ε) ≤ (N : ℝ) := by
      have h2 : ⌈(6 * Real.pi) ^ (1 / ε)⌉₊ ≤ N := by unfold N_eps at hNe; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
    have h3 : 6 * Real.pi ≤ (N : ℝ) ^ ε := by
      have h4 := Real.rpow_le_rpow (by positivity) h1 hε.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one] at h4
      exact h4
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [hNε]
  have hpiM_le_N : Real.pi ^ M ≤ (N : ℝ) := by
    have hNp : N_pi ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
    have h2 : ⌈Real.pi ^ M⌉₊ ≤ N := by unfold N_pi at hNp; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
  have hdecay_Nθ : 1 / ((N : ℝ) * θ) ^ M ≤ 1 / (N : ℝ) ^ 19 := by
    have hNθ_lb : (N : ℝ) ^ ε / Real.pi ≤ (N : ℝ) * θ := by
      rw [div_le_iff₀ Real.pi_pos]; linarith
    have hpow : ((N : ℝ) ^ ε / Real.pi) ^ M ≤ ((N : ℝ) * θ) ^ M :=
      pow_le_pow_left₀ (by positivity) hNθ_lb M
    rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ ε) M, ← Real.rpow_mul hN0.le] at hpow
    have hN20 : (N : ℝ) ^ (20 : ℝ) ≤ (N : ℝ) ^ (ε * (M : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hN19 : (N : ℝ) ^ 19 ≤ ((N : ℝ) * θ) ^ M := by
      have h1 : (N : ℝ) ^ 20 / Real.pi ^ M ≤ ((N : ℝ) * θ) ^ M := by
        calc (N : ℝ) ^ 20 / Real.pi ^ M = (N : ℝ) ^ (20 : ℝ) / Real.pi ^ M := by norm_cast
          _ ≤ (N : ℝ) ^ (ε * (M : ℝ)) / Real.pi ^ M := div_le_div_of_nonneg_right hN20 (by positivity)
          _ ≤ ((N : ℝ) * θ) ^ M := hpow
      have h2 : (N : ℝ) ^ 19 ≤ (N : ℝ) ^ 20 / Real.pi ^ M := by
        rw [le_div_iff₀ (by positivity)]
        calc (N : ℝ) ^ 19 * Real.pi ^ M ≤ (N : ℝ) ^ 19 * (N : ℝ) :=
              mul_le_mul_of_nonneg_left hpiM_le_N (by positivity)
          _ = (N : ℝ) ^ 20 := by rw [← pow_succ]
      exact h2.trans h1
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hN19
  have hdecay_1Nθ : 1 / (1 + (N : ℝ) * θ) ^ M ≤ 1 / (N : ℝ) ^ 19 :=
    (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) M)).trans hdecay_Nθ
  -- Lower bound on `z^(1 - δ) * N * θ^3`: `θ / (32 * N^(3/2)) ≤ z^(1 - δ) * N * θ^3`!
  have hz_lb : θ / (32 * (N : ℝ) ^ (3 / 2 : ℝ)) ≤ z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by
    have hz_ge : 1 / Real.sqrt (N : ℝ) ≤ z := by
      unfold z
      have h1 : (1 : ℝ) ≤ (N : ℝ) * θ := by linarith
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hN0), mul_assoc, Real.mul_self_sqrt hN0.le]
      linarith
    have hpow_z : z ^ (3 : ℝ) ≤ z ^ (3 - δ) :=
      Real.rpow_le_rpow_of_exponent_ge hzpos hz (by linarith)
    have h3_eq : z ^ (1 - δ) * (N : ℝ) * θ ^ 3 = θ * z ^ (3 - δ) := by
      have h1 : (N : ℝ) * θ ^ 3 = θ * z ^ 2 := by rw [hz2_eq]; ring
      rw [mul_assoc, h1, ← mul_assoc, mul_comm (z ^ (1 - δ)) θ, mul_assoc,
        ← Real.rpow_natCast z 2, ← Real.rpow_add hzpos]
      congr 2; push_cast; ring
    rw [h3_eq]
    have hz3 : 1 / (N : ℝ) ^ (3 / 2 : ℝ) ≤ z ^ (3 : ℝ) := by
      have h1 : (1 / Real.sqrt (N : ℝ)) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by positivity) hz_ge 3
      rw [div_pow, one_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 3,
        ← Real.rpow_mul hN0.le] at h1
      norm_num at h1
      simpa [Real.rpow_natCast] using h1
    have h132 : 1 / (32 * (N : ℝ) ^ (3 / 2 : ℝ)) ≤ 1 / (N : ℝ) ^ (3 / 2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [Real.rpow_pos_of_pos hN0 (3 / 2 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_left (h132.trans (hz3.trans hpow_z)) hθ.le
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
  -- Set Q₀ := N^4 and Amax := ⌊8 * θ * Q₀⌋₊
  let Q₀ : ℕ := N ^ 4
  have hQ₀2 : 2 ≤ Q₀ := by
    unfold Q₀
    calc 2 ≤ N := by omega
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hQ₀R : (Q₀ : ℝ) = (N : ℝ) ^ 4 := by unfold Q₀; push_cast; rfl
  let Amax : ℕ := ⌊8 * θ * (Q₀ : ℝ)⌋₊
  -- Decide whether `a = 1` needs `small_a1_high_z_bound` (when `9/16 ≤ N * θ^2` and `θ' > θ`)
  let a₀ : ℕ := if (9 / 16 : ℝ) ≤ (N : ℝ) * θ ^ 2 then 2 else 1
  -- Define the 4 pieces on `[θ', (3/2) θ']`: Main (sum of Ua for a ∈ Icc a₀ Amax), Mean, Opt1, Err!
  let s₀_fn : ℕ → ℝ := fun a => (N : ℝ) * θ' ^ 2 / (a : ℝ)
  let Ua_fn : ℕ → ℝ → ℂ := fun a x =>
    (((N : ℝ) / ((a : ℝ) / x) ^ 2 : ℝ) : ℂ) *
      ∑' n : ℕ, ((svV a (n + 1) - svM a : ℝ) : ℂ) *
        kVar Φ W N Q₀ a (s₀_fn a) ((a : ℝ) / x) ((((n + 1 : ℕ) : ℝ) - (a : ℝ) / x) * s₀_fn a)
  let Ma_fn : ℕ → ℝ → ℂ := fun a x =>
    (svM a : ℂ) * ∑ q ∈ Finset.Icc 1 (2 * Q₀),
      (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((N : ℝ) / (q : ℝ) ^ 2 : ℝ) : ℂ) *
        phiHat Φ ((N : ℝ) * ((a : ℝ) / (q : ℝ) - x))
  let Opt1 : ℝ → ℂ := fun x =>
    if a₀ = 2 ∧ 1 ≤ Amax then
      ∑ q ∈ (Finset.Icc 1 (2 * Q₀)).filter (fun q : ℕ => (1 / 4 : ℝ) / θ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 / θ),
        (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
          phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x))
    else 0
  let Main : ℝ → ℂ := fun x => ∑ a ∈ Finset.Icc a₀ Amax, Ua_fn a x
  let Mean : ℝ → ℂ := fun x => ∑ a ∈ Finset.Icc a₀ Amax, Ma_fn a x
  let Err : ℝ → ℂ := fun x => F x - (Main x + Mean x + Opt1 x)
  have ha₀1 : 1 ≤ a₀ := by unfold a₀; split_ifs <;> omega
  have hErr_pt : ∀ x ∈ Set.Icc θ' ((3 / 2 : ℝ) * θ'),
      ‖Err x‖ ≤ (Ctrunc + Cpois + 8 * Cua + Ca1f) / (N : ℝ) ^ 2 :=
    subinterval_err_pt_bound hN1 hNge2 hQ₀2 hQ₀R hθ hθ8 hθθ' hθ'2θ hNθ_ge6 hdecay_1Nθ rfl
      hCpois hCua hCa1f
      (fun x => Htrunc N Q₀ x hN1 hQ₀2)
      (fun x hxθ hx2θ hx4 hNx => Hpois N Q₀ θ x hN1 hQ₀2 hθ hxθ hx2θ hx4 hNx)
      (fun a x ha1 hx1 hx2 hx2θ => Hua N Q₀ a θ θ' x hN1 hQ₀2 ha1 hθ hθθ' hx1 hx2 hx2θ)
      (fun x hxθ hx2θ => Ha1f N Q₀ θ x hN1 hQ₀2 hθ hxθ hx2θ)
  have hMean_pt : ∀ x ∈ Set.Icc θ' ((3 / 2 : ℝ) * θ'),
      ‖Mean x‖ ≤ Real.exp 3 * Cmean * (16 * S3 * z ^ 4 + 2 * S3 / (N : ℝ) ^ 2 + 40 / (N : ℝ) ^ 2) :=
    subinterval_mean_pt_bound hN1 hNge2 hQ₀R hθ hθ8 hθθ' hθ'2θ hz2_eq hNθ_ge6 hdecay_Nθ hdecay_1Nθ
      ha₀1 hCmean hS3 rfl
      (fun a x ha1 hxθ hx2θ hx4 hNx => Hmean N Q₀ a θ x hN1 hQ₀2 ha1 hθ hxθ hx2θ hx4 hNx)
  -- Bound the 4 integrals on `J := Set.Icc θ' ((3/2) * θ')`!
  let J := Set.Icc θ' ((3 / 2 : ℝ) * θ')
  have hJvol : (MeasureTheory.volume J).toReal = θ' / 2 := by
    unfold J; rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  -- 1) Main integral via Cauchy-Schwarz + single_a_interval_bound
  obtain ⟨hMain_pt, hMain_dom_int, hMain_int_bd⟩ :=
    subinterval_main_L2_bound (Amax := Amax) hN1024 hθ hθθ' hθ'le hzpos hz hz2_eq hNθ_ge6 hδ hδ1 hCvar rfl
      hS54 rfl hS94 rfl
      (fun a ha1 hs1 hQ16 hQs4 => Hvar N Q₀ a θ' hN1 hQ₀2 ha1 hθ'0 hs1 hQ16 hQs4)
  -- 2) Opt1 integral bound
  have hOpt1_int : IntegrableOn (fun x => ‖Opt1 x‖ ^ 2) J ∧
      (∫ x in J, ‖Opt1 x‖ ^ 2) ≤ 4 * Ca1 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by
    by_cases hcase : a₀ = 2 ∧ 1 ≤ Amax
    · have hhi : (9 / 16 : ℝ) ≤ (N : ℝ) * θ ^ 2 := by
        by_contra hlt; unfold a₀ at hcase; rw [ite_eq_right hlt] at hcase; omega
      have hNθ2le : (N : ℝ) * θ ^ 2 ≤ 1 := by
        rw [← hz2_eq]; nlinarith only [hz, hzpos]
      have hOpt_fn : Opt1 = fun x =>
          ∑ q ∈ (Finset.Icc 1 (2 * Q₀)).filter (fun q : ℕ => (1 / 4 : ℝ) / θ ≤ (q : ℝ) ∧ (q : ℝ) ≤ 4 / θ),
            (wCut W (Q₀ : ℝ) (q : ℝ) : ℂ) * (((svV 1 q * (N : ℝ) / (q : ℝ) ^ 2) : ℝ) : ℂ) *
              phiHat Φ ((N : ℝ) * (1 / (q : ℝ) - x)) := by
        ext x; unfold Opt1; rw [ite_eq_left hcase]
      have hOpt_c : Continuous Opt1 := by
        rw [hOpt_fn]
        exact continuous_finsetSum _ (fun q _ => continuous_const.mul ((phiHat_continuous hΦ hΦsupp).comp (by fun_prop)))
      refine ⟨(hOpt_c.norm.pow 2).continuousOn.integrableOn_Icc, ?_⟩
      have hJsub : J ⊆ Set.Icc θ (2 * θ) := fun x hx => ⟨hθθ'.trans hx.1, hx.2.trans hθ'2θ⟩
      have hmono : (∫ x in J, ‖Opt1 x‖ ^ 2) ≤ ∫ x in Set.Icc θ (2 * θ), ‖Opt1 x‖ ^ 2 :=
        MeasureTheory.setIntegral_mono_set (hOpt_c.norm.pow 2).continuousOn.integrableOn_Icc
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hJsub)
      have ha1 := Ha1 N Q₀ θ hN1 hQ₀2 hθ hθ8 hhi hNθ2le
      have hOpt_eq : (∫ x in Set.Icc θ (2 * θ), ‖Opt1 x‖ ^ 2) ≤ Ca1 * (N : ℝ) * θ ^ 3 := by
        rw [hOpt_fn]; exact ha1
      have hz_ge34 : (3 / 4 : ℝ) ≤ z := by
        have hsq : (3 / 4 : ℝ) ^ 2 ≤ z ^ 2 := by
          rw [hz2_eq]; linarith only [hhi]
        nlinarith only [hsq, hzpos]
      have hz1d : (1 / 4 : ℝ) ≤ z ^ (1 - δ) := by
        calc (1 / 4 : ℝ) ≤ 3 / 4 := by norm_num
          _ ≤ z := hz_ge34
          _ = z ^ (1 : ℝ) := (Real.rpow_one z).symm
          _ ≤ z ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_ge hzpos hz (by linarith only [hδ])
      have h4z : (1 : ℝ) ≤ 4 * z ^ (1 - δ) := by linarith only [hz1d]
      calc (∫ x in J, ‖Opt1 x‖ ^ 2) ≤ Ca1 * (N : ℝ) * θ ^ 3 := hmono.trans hOpt_eq
        _ = 1 * (Ca1 * (N : ℝ) * θ ^ 3) := by ring
        _ ≤ (4 * z ^ (1 - δ)) * (Ca1 * (N : ℝ) * θ ^ 3) :=
            mul_le_mul_of_nonneg_right h4z (by positivity)
        _ = 4 * Ca1 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by ring
    · have h0 : Opt1 = fun _ => 0 := by ext x; unfold Opt1; rw [ite_eq_right hcase]
      rw [h0]
      simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), MeasureTheory.integral_zero]
      exact ⟨integrableOn_zero, by positivity⟩
  -- 3) Mean + Err pointwise-squared bounds on J!
  let Mbound : ℝ := Real.exp 3 * Cmean * (16 * S3 * z ^ 4 + 2 * S3 / (N : ℝ) ^ 2 + 40 / (N : ℝ) ^ 2)
  let Ebound : ℝ := (Ctrunc + Cpois + 8 * Cua + Ca1f) / (N : ℝ) ^ 2
  have hF_dom : ∀ x ∈ J,
      ‖F x‖ ^ 2 ≤ 4 * ((S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) +
        Mbound ^ 2 + ‖Opt1 x‖ ^ 2 + Ebound ^ 2) := by
    intro x hx
    have hsplit : F x = Main x + Mean x + Opt1 x + Err x := by unfold Err; ring
    rw [hsplit]
    have h4 := norm_add_four_sq_le (Main x) (Mean x) (Opt1 x) (Err x)
    have hM2 : ‖Mean x‖ ^ 2 ≤ Mbound ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hMean_pt x hx) 2
    have hE2 : ‖Err x‖ ^ 2 ≤ Ebound ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hErr_pt x hx) 2
    have hMp : ‖Main x‖ ^ 2 ≤ S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2 :=
      hMain_pt x
    linarith only [h4, hM2, hE2, hMp]
  have hFc : Continuous F := by
    unfold F; exact continuous_finsetSum _ (fun n _ => continuous_const.mul (by fun_prop))
  have hRHS_int : IntegrableOn (fun x => 4 * ((S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) +
      Mbound ^ 2 + ‖Opt1 x‖ ^ 2 + Ebound ^ 2)) J :=
    (((hMain_dom_int.add (integrableOn_const (hs := measure_Icc_lt_top.ne))).add hOpt1_int.1).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul 4
  have hJ_meas_le : (MeasureTheory.volume J).toReal ≤ θ := by
    rw [hJvol]; linarith only [hθ'le, hθ]
  -- Bound `θ * Mbound^2` and `θ * Ebound^2` by `C * z^(1-δ) * N * θ^3`!
  have hN2_to_z : θ / (N : ℝ) ^ 4 ≤ 32 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by
    have hN32 : (N : ℝ) ^ (3 / 2 : ℝ) ≤ (N : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast (N : ℝ) 4]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hNge2]) (by norm_num)
    have h1 : θ / (N : ℝ) ^ 4 ≤ θ / (N : ℝ) ^ (3 / 2 : ℝ) :=
      div_le_div_of_nonneg_left hθ.le (by positivity) hN32
    have h2 : θ / (N : ℝ) ^ (3 / 2 : ℝ) = 32 * (θ / (32 * (N : ℝ) ^ (3 / 2 : ℝ))) := by ring
    linarith only [h1, h2, hz_lb, show 32 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3) =
      32 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 by ring]
  have hz8_to_z : θ * z ^ 8 ≤ z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by
    have h3_eq : z ^ (1 - δ) * (N : ℝ) * θ ^ 3 = θ * z ^ (3 - δ) := by
      have h1 : (N : ℝ) * θ ^ 3 = θ * z ^ 2 := by rw [hz2_eq]; ring
      rw [mul_assoc, h1, ← mul_assoc, mul_comm (z ^ (1 - δ)) θ, mul_assoc,
        ← Real.rpow_natCast z 2, ← Real.rpow_add hzpos]
      congr 2; push_cast; ring
    rw [h3_eq]
    have hpow : z ^ (8 : ℝ) ≤ z ^ (3 - δ) :=
      Real.rpow_le_rpow_of_exponent_ge hzpos hz (by linarith only [hδ, hδ1])
    have h8 : z ^ 8 = z ^ (8 : ℝ) := (Real.rpow_natCast z 8).symm
    rw [h8]
    exact mul_le_mul_of_nonneg_left hpow hθ.le
  have hMbound_bd : θ * Mbound ^ 2 ≤
      (256 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 + 64 * Cerr ^ 2) * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by
    have hA : Mbound = (Real.exp 3 * Cmean * (16 * S3 * z ^ 4 + 2 * S3 / (N : ℝ) ^ 2)) +
        (40 * Real.exp 3 * Cmean / (N : ℝ) ^ 2) := by unfold Mbound; ring
    have hB : Mbound ^ 2 ≤ 2 * (Real.exp 3 * Cmean * (16 * S3 * z ^ 4 + 2 * S3 / (N : ℝ) ^ 2)) ^ 2 +
        2 * (40 * Real.exp 3 * Cmean / (N : ℝ) ^ 2) ^ 2 := by
      rw [hA]
      nlinarith only [sq_nonneg ((Real.exp 3 * Cmean * (16 * S3 * z ^ 4 + 2 * S3 / (N : ℝ) ^ 2)) -
        (40 * Real.exp 3 * Cmean / (N : ℝ) ^ 2))]
    have hC : (16 * S3 * z ^ 4 + 2 * S3 / (N : ℝ) ^ 2) ^ 2 ≤
        2 * (16 * S3 + 2) ^ 2 * (z ^ 8 + 1 / (N : ℝ) ^ 4) := by
      have hz4nn : 0 ≤ z ^ 4 := pow_nonneg hzpos.le 4
      have h1 : 16 * S3 * z ^ 4 ≤ (16 * S3 + 2) * z ^ 4 := by nlinarith only [hz4nn]
      have h2 : 2 * S3 / (N : ℝ) ^ 2 ≤ (16 * S3 + 2) * (1 / (N : ℝ) ^ 2) := by
        have hinv0 : 0 ≤ 1 / (N : ℝ) ^ 2 := by positivity
        have hle2 : 2 * S3 ≤ 16 * S3 + 2 := by linarith only [hS3nn]
        have hm := mul_le_mul_of_nonneg_right hle2 hinv0
        linarith only [hm, show 2 * S3 / (N : ℝ) ^ 2 = (2 * S3) * (1 / (N : ℝ) ^ 2) by ring]
      have h3 : (16 * S3 * z ^ 4 + 2 * S3 / (N : ℝ) ^ 2) ≤
          (16 * S3 + 2) * (z ^ 4 + 1 / (N : ℝ) ^ 2) := by
        linarith only [h1, h2, show (16 * S3 + 2) * (z ^ 4 + 1 / (N : ℝ) ^ 2) =
          (16 * S3 + 2) * z ^ 4 + (16 * S3 + 2) * (1 / (N : ℝ) ^ 2) by ring]
      have h4 := pow_le_pow_left₀ (by positivity) h3 2
      rw [mul_pow] at h4
      have h5 : (z ^ 4 + 1 / (N : ℝ) ^ 2) ^ 2 ≤ 2 * (z ^ 8 + 1 / (N : ℝ) ^ 4) := by
        nlinarith only [sq_nonneg (z ^ 4 - 1 / (N : ℝ) ^ 2), show (z ^ 4) ^ 2 = z ^ 8 by ring,
          show (1 / (N : ℝ) ^ 2) ^ 2 = 1 / (N : ℝ) ^ 4 by ring]
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (16 * S3 + 2))
      linarith only [h4, h6, show (16 * S3 + 2) ^ 2 * (2 * (z ^ 8 + 1 / (N : ℝ) ^ 4)) =
        2 * (16 * S3 + 2) ^ 2 * (z ^ 8 + 1 / (N : ℝ) ^ 4) by ring]
    have h40le : 40 * Real.exp 3 * Cmean ≤ Cerr := by
      unfold Cerr; linarith only [hCtrunc, hCpois, hCua, hCa1f]
    have h40sq : (40 * Real.exp 3 * Cmean) ^ 2 ≤ Cerr ^ 2 :=
      pow_le_pow_left₀ (by positivity) h40le 2
    have hMsq : Mbound ^ 2 ≤
        4 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (z ^ 8 + 1 / (N : ℝ) ^ 4) +
        2 * Cerr ^ 2 / (N : ℝ) ^ 4 := by
      rw [mul_pow, div_pow, show ((N : ℝ) ^ 2) ^ 2 = (N : ℝ) ^ 4 by ring] at hB
      have hmulC := mul_le_mul_of_nonneg_left hC (sq_nonneg (Real.exp 3 * Cmean))
      have hdiv40 : (40 * Real.exp 3 * Cmean) ^ 2 / (N : ℝ) ^ 4 ≤ Cerr ^ 2 / (N : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right h40sq (by positivity)
      have hrew : 2 * ((Real.exp 3 * Cmean) ^ 2 * (2 * (16 * S3 + 2) ^ 2 * (z ^ 8 + 1 / (N : ℝ) ^ 4))) =
          4 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (z ^ 8 + 1 / (N : ℝ) ^ 4) := by ring
      linarith only [hB, hmulC, hdiv40, hrew,
        show 2 * (Cerr ^ 2 / (N : ℝ) ^ 4) = 2 * Cerr ^ 2 / (N : ℝ) ^ 4 by ring]
    have h1 : θ * (z ^ 8 + 1 / (N : ℝ) ^ 4) ≤ 33 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3) := by
      have : θ * (z ^ 8 + 1 / (N : ℝ) ^ 4) = θ * z ^ 8 + θ / (N : ℝ) ^ 4 := by ring
      rw [this]
      linarith only [hz8_to_z, hN2_to_z,
        show 32 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 = 32 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3) by ring]
    have h2 : θ * (2 * Cerr ^ 2 / (N : ℝ) ^ 4) ≤ 64 * Cerr ^ 2 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3) := by
      have : θ * (2 * Cerr ^ 2 / (N : ℝ) ^ 4) = 2 * Cerr ^ 2 * (θ / (N : ℝ) ^ 4) := by ring
      rw [this]
      have hm := mul_le_mul_of_nonneg_left hN2_to_z (by positivity : 0 ≤ 2 * Cerr ^ 2)
      exact hm.trans_eq (by ring)
    have h3 : θ * (4 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (z ^ 8 + 1 / (N : ℝ) ^ 4)) ≤
        256 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3) := by
      have hrw : θ * (4 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (z ^ 8 + 1 / (N : ℝ) ^ 4)) =
          4 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (θ * (z ^ 8 + 1 / (N : ℝ) ^ 4)) := by ring
      rw [hrw]
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2)
      have hnn : 0 ≤ (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3) := by positivity
      linarith only [hmul, hnn,
        show 4 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (33 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3)) =
          132 * ((Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3)) by ring,
        show 256 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3) =
          256 * ((Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3)) by ring]
    calc θ * Mbound ^ 2
        ≤ θ * (4 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (z ^ 8 + 1 / (N : ℝ) ^ 4) +
            2 * Cerr ^ 2 / (N : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hMsq hθ.le
      _ = θ * (4 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (z ^ 8 + 1 / (N : ℝ) ^ 4)) +
          θ * (2 * Cerr ^ 2 / (N : ℝ) ^ 4) := by ring
      _ ≤ 256 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3) +
          64 * Cerr ^ 2 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3) := add_le_add h3 h2
      _ = (256 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 + 64 * Cerr ^ 2) * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by ring
  have hEbound_bd : θ * Ebound ^ 2 ≤ 64 * Cerr ^ 2 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by
    have hEle : Ctrunc + Cpois + 8 * Cua + Ca1f ≤ Cerr := by
      unfold Cerr
      have hpos40 : 0 ≤ 40 * Real.exp 3 * Cmean := by positivity
      linarith only [hpos40]
    have hEsq : Ebound ^ 2 ≤ Cerr ^ 2 / (N : ℝ) ^ 4 := by
      unfold Ebound
      rw [div_pow, show ((N : ℝ) ^ 2) ^ 2 = (N : ℝ) ^ 4 by ring]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hEle 2) (by positivity)
    calc θ * Ebound ^ 2
        ≤ θ * (Cerr ^ 2 / (N : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hEsq hθ.le
      _ = Cerr ^ 2 * (θ / (N : ℝ) ^ 4) := by ring
      _ ≤ Cerr ^ 2 * (32 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3) :=
          mul_le_mul_of_nonneg_left hN2_to_z (sq_nonneg _)
      _ ≤ 64 * Cerr ^ 2 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by
          have hnn : 0 ≤ Cerr ^ 2 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3) := by positivity
          linarith only [hnn,
            show Cerr ^ 2 * (32 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3) =
              32 * (Cerr ^ 2 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3)) by ring,
            show 64 * Cerr ^ 2 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 =
              64 * (Cerr ^ 2 * (z ^ (1 - δ) * (N : ℝ) * θ ^ 3)) by ring]
  have hint_M : (∫ _x in J, Mbound ^ 2) ≤ θ * Mbound ^ 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
    exact mul_le_mul_of_nonneg_right hJ_meas_le (sq_nonneg _)
  have hint_E : (∫ _x in J, Ebound ^ 2) ≤ θ * Ebound ^ 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
    exact mul_le_mul_of_nonneg_right hJ_meas_le (sq_nonneg _)
  have hMain_dom_int' : IntegrableOn (fun x => S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) J :=
    hMain_dom_int
  have hMain_int_bd' : (∫ x in J, S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) ≤
      S54 * S94 * Cvar * 100 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 :=
    hMain_int_bd
  have hM_int : IntegrableOn (fun _ : ℝ => Mbound ^ 2) J := integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hE_int : IntegrableOn (fun _ : ℝ => Ebound ^ 2) J := integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hRHS_val : (∫ x in J, 4 * ((S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) +
      Mbound ^ 2 + ‖Opt1 x‖ ^ 2 + Ebound ^ 2)) =
      4 * ((∫ x in J, S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) +
        (∫ _x in J, Mbound ^ 2) + (∫ x in J, ‖Opt1 x‖ ^ 2) + (∫ _x in J, Ebound ^ 2)) := by
    rw [integral_const_mul]
    congr 1
    have h12 : IntegrableOn (fun x => (S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) + Mbound ^ 2) J :=
      hMain_dom_int'.add hM_int
    have h123 : IntegrableOn (fun x => (S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) + Mbound ^ 2 + ‖Opt1 x‖ ^ 2) J :=
      h12.add hOpt1_int.1
    rw [MeasureTheory.integral_add h123 hE_int, MeasureTheory.integral_add h12 hOpt1_int.1,
      MeasureTheory.integral_add hMain_dom_int' hM_int]
  calc (∫ x in J, ‖F x‖ ^ 2)
      ≤ ∫ x in J, 4 * ((S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) +
          Mbound ^ 2 + ‖Opt1 x‖ ^ 2 + Ebound ^ 2) :=
        MeasureTheory.setIntegral_mono_on (hFc.norm.pow 2).continuousOn.integrableOn_Icc hRHS_int
          measurableSet_Icc hF_dom
    _ = 4 * ((∫ x in J, S54 * ∑ a ∈ Finset.Icc a₀ Amax, (a : ℝ) ^ (5 / 4 : ℝ) * ‖Ua_fn a x‖ ^ 2) +
          (∫ _x in J, Mbound ^ 2) + (∫ x in J, ‖Opt1 x‖ ^ 2) + (∫ _x in J, Ebound ^ 2)) := hRHS_val
    _ ≤ 4 * (S54 * S94 * Cvar * 100 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 +
          (256 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 + 64 * Cerr ^ 2) * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 +
          4 * Ca1 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 +
          64 * Cerr ^ 2 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3) := by
        linarith only [hMain_int_bd', hint_M, hMbound_bd, hOpt1_int.2, hint_E, hEbound_bd]
    _ ≤ Cfinal * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by
        unfold Cfinal
        have hnn : 0 ≤ z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by positivity
        linarith only [hnn,
          show 4 * (S54 * S94 * Cvar * 100 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 +
            (256 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 + 64 * Cerr ^ 2) * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 +
            4 * Ca1 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 +
            64 * Cerr ^ 2 * z ^ (1 - δ) * (N : ℝ) * θ ^ 3) +
            z ^ (1 - δ) * (N : ℝ) * θ ^ 3 =
            (4 * (S54 * S94 * Cvar * 100 + 256 * (Real.exp 3 * Cmean * (16 * S3 + 2)) ^ 2 +
              4 * Ca1 + 128 * Cerr ^ 2) + 1) * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 by ring]

/-- Full-interval energy bound on `Set.Icc θ (2 * θ)` by covering with `[θ, (3/2)θ]` and `[(4/3)θ, 2θ]`. -/
lemma main_energy_bound {Φ W : ℝ → ℝ} (hRH : RiemannHypothesis)
    (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ) (hΦsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hW : ∀ n : ℕ, ContDiff ℝ n W) (hWsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → W x = 0)
    (hW0 : ∀ x : ℝ, 0 ≤ W x) (hWpos : ∃ x, 0 < W x)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N : ℕ) (θ : ℝ),
      N₀ ≤ N → 0 < θ → θ ≤ 1 / 8 → (N : ℝ) ^ ε ≤ Real.pi * (N : ℝ) * θ →
      let z : ℝ := θ * Real.sqrt (N : ℝ)
      z ≤ 1 →
      let F : ℝ → ℂ := fun x =>
        ∑ n ∈ Finset.Icc 1 (2 * N), ((Φ ((n : ℝ) / (N : ℝ)) * (singS n - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ))
      (∫ x in Set.Icc θ (2 * θ), ‖F x‖ ^ 2) ≤ C * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by
  obtain ⟨Csub, hCsub, N₀, hN₀, Hsub⟩ :=
    subinterval_energy_bound hRH hΦ hΦsupp hW hWsupp hW0 hWpos hε hε1 hδ hδ1
  refine ⟨2 * Csub, by positivity, N₀, hN₀, ?_⟩
  intro N θ hN hθ hθ8 hNε z hz F
  have hFc : Continuous F := by
    unfold F; exact continuous_finsetSum _ (fun n _ => continuous_const.mul (by fun_prop))
  have hF2c : Continuous (fun x => ‖F x‖ ^ 2) := hFc.norm.pow 2
  have h1 := Hsub N θ θ hN hθ hθ8 hNε hz le_rfl (by linarith)
  have h2 := Hsub N θ ((4 / 3 : ℝ) * θ) hN hθ hθ8 hNε hz (by linarith) (by linarith)
  have h2' : (∫ x in Set.Icc ((4 / 3 : ℝ) * θ) (2 * θ), ‖F x‖ ^ 2) ≤
      Csub * z ^ (1 - δ) * (N : ℝ) * θ ^ 3 := by
    have heq : (3 / 2 : ℝ) * ((4 / 3 : ℝ) * θ) = 2 * θ := by ring
    rwa [heq] at h2
  have hunion : Set.Icc θ (2 * θ) = Set.Icc θ ((3 / 2 : ℝ) * θ) ∪ Set.Ioc ((3 / 2 : ℝ) * θ) (2 * θ) := by
    ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ⟨hlo, hhi⟩
      by_cases hx : x ≤ (3 / 2 : ℝ) * θ
      · exact Or.inl ⟨hlo, hx⟩
      · exact Or.inr ⟨lt_of_not_ge hx, hhi⟩
    · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩) <;> constructor <;> linarith
  have hdisj : Disjoint (Set.Icc θ ((3 / 2 : ℝ) * θ)) (Set.Ioc ((3 / 2 : ℝ) * θ) (2 * θ)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have hsplit : (∫ x in Set.Icc θ (2 * θ), ‖F x‖ ^ 2) =
      (∫ x in Set.Icc θ ((3 / 2 : ℝ) * θ), ‖F x‖ ^ 2) +
      (∫ x in Set.Ioc ((3 / 2 : ℝ) * θ) (2 * θ), ‖F x‖ ^ 2) := by
    rw [hunion]
    exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
      hF2c.continuousOn.integrableOn_Icc
      (hF2c.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hsub2 : Set.Ioc ((3 / 2 : ℝ) * θ) (2 * θ) ⊆ Set.Icc ((4 / 3 : ℝ) * θ) (2 * θ) := by
    intro x hx; exact ⟨by linarith [hx.1], hx.2⟩
  have hmono2 : (∫ x in Set.Ioc ((3 / 2 : ℝ) * θ) (2 * θ), ‖F x‖ ^ 2) ≤
      ∫ x in Set.Icc ((4 / 3 : ℝ) * θ) (2 * θ), ‖F x‖ ^ 2 :=
    MeasureTheory.setIntegral_mono_set hF2c.continuousOn.integrableOn_Icc
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub2)
  linarith

end
end Conjectures.TriangleLogSaving.F05cV2
