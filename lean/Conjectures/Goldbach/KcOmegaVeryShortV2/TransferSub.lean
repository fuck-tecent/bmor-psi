import Mathlib
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.AssemblyPrep
import Conjectures.Goldbach.KcOmegaVeryShortV2.MajorArcsSub

/-!
# Transfer from Weighted Exponential Sum to Filtered Prime Counts

Connects `M_sub` with `P_e := hasHitPrime LB Z` (for `Z ≤ Y_sm`) to the unweighted counts
`cnt` and `cntb` of primes `p < N` for which `N - p` has `Ω(N - p) = j` (optionally squarefree)
and a prime divisor `r ∈ (LB, Z]`.
-/

namespace KcOmegaVeryShortV2.TransferSub

open Finset Real Complex MeasureTheory Set
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
open KcOmegaVeryShortAsymptotic.MinorArcs KcOmegaVeryShortAsymptotic.MajorArcs
open KcOmegaVeryShortAsymptotic.Assembly
open KcOmegaVeryShortV2.MajorArcsSub
open scoped BigOperators Classical

noncomputable section

/-- Predicate asserting that `m` is divisible by some prime `r ∈ (LB, Z]`. -/
def hasHitPrime (LB Z : ℝ) (m : ℕ) : Prop :=
  ∃ r ∈ Finset.range (Nat.floor Z + 1), Nat.Prime r ∧ LB < (r : ℝ) ∧ (r : ℝ) ≤ Z ∧ r ∣ m

/-- Filtered count matching `cnt` (`sqfree = false`) and `cntb` (`sqfree = true`). -/
def cntHit (sqfree : Bool) (LB Z : ℝ) (j N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p =>
    Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j ∧
    (sqfree = true → Squarefree (N - p)) ∧ hasHitPrime LB Z (N - p))).card

/-- For `m ∈ M_good` and `Z ≤ Y_sm`, any prime divisor `r ≤ Z` of `m` divides `m / P^+(m)`. -/
lemma hasHitPrime_iff_div_maxPrimeFactor {X j m : ℕ} {Y_sm LB Z : ℝ} {sqfree : Bool}
    (hm : m ∈ M_good X Y_sm j sqfree) (hY2 : 2 ≤ Y_sm) (hZY : Z ≤ Y_sm) :
    hasHitPrime LB Z m ↔ hasHitPrime LB Z (m / maxPrimeFactor m) := by
  rw [M_good, Finset.mem_filter, Finset.mem_Icc] at hm
  rcases hm with ⟨⟨hm1, _⟩, _, _, hYlt, _⟩
  have hm2 : 2 ≤ m := by
    by_contra hlt; push Not at hlt
    have hm_eq : m = 1 := by omega
    subst hm_eq
    have : maxPrimeFactor 1 = 0 := by simp only [maxPrimeFactor, Nat.primeFactors_one, Finset.max_empty]; rfl
    rw [this] at hYlt; norm_num at hYlt; linarith
  let q := maxPrimeFactor m
  have hq : q.Prime := maxPrimeFactor_prime hm2
  have hqdvd : q ∣ m := maxPrimeFactor_dvd hm2
  have heq_mul : (m / q) * q = m := Nat.div_mul_cancel hqdvd
  constructor
  · rintro ⟨r, hr_mem, hrp, hrLB, hrZ, hrdvd⟩
    refine ⟨r, hr_mem, hrp, hrLB, hrZ, ?_⟩
    rw [← heq_mul] at hrdvd
    rcases hrp.dvd_mul.mp hrdvd with h1 | h2
    · exact h1
    · have hreq : r = q := (Nat.prime_dvd_prime_iff_eq hrp hq).mp h2
      subst hreq
      linarith
  · rintro ⟨r, hr_mem, hrp, hrLB, hrZ, hrdvd⟩
    refine ⟨r, hr_mem, hrp, hrLB, hrZ, ?_⟩
    rw [← heq_mul]
    exact dvd_mul_of_dvd_left hrdvd q

/-- For `Z ≤ Y_sm`, `M_sub` with `hasHitPrime LB Z` equals `M_good.filter (hasHitPrime LB Z)`. -/
lemma M_sub_eq_filter_hit {X j : ℕ} {Y_sm LB Z : ℝ} {sqfree : Bool}
    (hY2 : 2 ≤ Y_sm) (hZY : Z ≤ Y_sm) :
    M_sub X Y_sm j sqfree (hasHitPrime LB Z) =
      (M_good X Y_sm j sqfree).filter (hasHitPrime LB Z) := by
  ext m
  simp only [M_sub, Finset.mem_filter]
  constructor
  · rintro ⟨hm, hPe⟩
    exact ⟨hm, (hasHitPrime_iff_div_maxPrimeFactor hm hY2 hZY).mpr hPe⟩
  · rintro ⟨hm, hPm⟩
    exact ⟨hm, (hasHitPrime_iff_div_maxPrimeFactor hm hY2 hZY).mp hPm⟩

set_option maxHeartbeats 800000 in
/-- Pointwise transfer from `F_j_sub / log N` to `cntHit sqfree LB Z j N` when `Z ≤ Y_sm`. -/
lemma cnt_vs_weighted_F_j_sub {X M₀ R_tent j N : ℕ} {Y_sm LB Z : ℝ} {sqfree : Bool}
    (hX : 1000 ≤ X) (hM₀ : 500 ≤ M₀) (hRcov : 2 * X ≤ 2 ^ (R_tent + 1) * M₀)
    (hXN : X ≤ N) (hN2X : N ≤ 2 * X) (h4M₀ : 4 * M₀ ≤ X) (hY2 : 2 ≤ Y_sm) (hZY : Z ≤ Y_sm)
    (hlog_half : Real.log (N : ℝ) / 2 ≤ Real.log ((2 * M₀ : ℕ) : ℝ)) :
    let F_j : ℝ := ∑ m ∈ (M_sub X Y_sm j sqfree (hasHitPrime LB Z)).filter (fun m => m < N),
      phiTotal M₀ R_tent (N - m) * ArithmeticFunction.vonMangoldt (N - m)
    |(cntHit sqfree LB Z j N : ℝ) - F_j / Real.log (N : ℝ)| ≤
      ((smoothSet (2 * X) Y_sm).card : ℝ) + 4 * (X : ℝ) / Y_sm +
      3 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ) + 2) + 2 * (M₀ : ℝ) +
      2 * (Real.log ((N : ℝ) / ((2 * M₀ : ℕ) : ℝ)) / Real.log (N : ℝ)) * (F_j / Real.log (N : ℝ)) := by
  intro F_j
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hMsub_eq : M_sub X Y_sm j sqfree (hasHitPrime LB Z) =
      (M_good X Y_sm j sqfree).filter (hasHitPrime LB Z) :=
    M_sub_eq_filter_hit hY2 hZY
  let P_all := (Finset.Icc 1 (N - 1)).filter (fun m =>
    Nat.Prime (N - m) ∧ ArithmeticFunction.cardFactors m = j ∧
    (sqfree = true → Squarefree m) ∧ hasHitPrime LB Z m)
  let P_good := (M_sub X Y_sm j sqfree (hasHitPrime LB Z)).filter (fun m => m < N ∧ Nat.Prime (N - m))
  have hcnt_eq : cntHit sqfree LB Z j N = P_all.card := by
    unfold cntHit
    dsimp [P_all]
    refine Finset.card_bij (fun p _ => N - p) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hpp : p.Prime := hp.2.1
      have hp2 : 2 ≤ p := hpp.two_le
      have hsub : N - (N - p) = p := by omega
      exact ⟨⟨by omega, by omega⟩, hsub.symm ▸ hpp, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    · intro p₁ h₁ p₂ h₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at h₁ h₂; omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      refine ⟨N - m, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      have hsub : N - (N - m) = m := by omega
      exact ⟨by omega, hm.2.1, hsub.symm ▸ hm.2.2.1, fun h => hsub.symm ▸ hm.2.2.2.1 h, hsub.symm ▸ hm.2.2.2.2⟩
  -- Step 1: |P_all.card - P_good.card| ≤ card_missing_M_good_le
  have hstep1 : |(P_all.card : ℝ) - (P_good.card : ℝ)| ≤
      ((smoothSet (2 * X) Y_sm).card : ℝ) + 4 * (X : ℝ) / Y_sm := by
    have hsub_pg : P_good ⊆ P_all := by
      intro m hm
      dsimp [P_good] at hm
      rw [hMsub_eq, Finset.mem_filter, Finset.mem_filter, M_good, Finset.mem_filter, Finset.mem_Icc] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.1.1.1.1, by omega⟩, hm.2.2, hm.1.1.2.1, hm.1.1.2.2.1, hm.1.2⟩
    have hsdiff_sub : P_all \ P_good ⊆ (Finset.Icc 1 (N - 1)).filter (fun m =>
        ArithmeticFunction.cardFactors m = j ∧ (sqfree = true → Squarefree m) ∧ m ∉ M_good X Y_sm j sqfree) := by
      intro m hm
      rw [Finset.mem_sdiff, Finset.mem_filter] at hm
      refine Finset.mem_filter.mpr ⟨hm.1.1, hm.1.2.2.1, hm.1.2.2.2.1, fun hM => hm.2 ?_⟩
      dsimp [P_good]
      rw [hMsub_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hM, hm.1.2.2.2.2⟩,
        by have := (Finset.mem_Icc.mp hm.1.1).2; omega, hm.1.2.1⟩
    have hcard_eq : (P_all.card : ℝ) - (P_good.card : ℝ) = ((P_all \ P_good).card : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card hsub_pg
      have hR : ((P_all \ P_good).card : ℝ) + (P_good.card : ℝ) = (P_all.card : ℝ) := by exact_mod_cast this
      linarith
    rw [hcard_eq, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr (Finset.card_le_card hsdiff_sub)).trans (card_missing_M_good_le hN2X hY2)
  -- Step 2: Compare P_good.card with F_prime / log N
  let F_prime : ℝ := ∑ m ∈ P_good, phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ)
  have hF_nn : 0 ≤ F_j := Finset.sum_nonneg fun m _ =>
    mul_nonneg (phiTotal_nonneg _ _ _) ArithmeticFunction.vonMangoldt_nonneg
  have hF_prime_le : F_prime ≤ F_j := by
    dsimp [F_prime, F_j]
    have hsub : P_good ⊆ (M_sub X Y_sm j sqfree (hasHitPrime LB Z)).filter (fun m => m < N) := by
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
    have hdiff : F_j - F_prime = ∑ m ∈ ((M_sub X Y_sm j sqfree (hasHitPrime LB Z)).filter (fun m => m < N)).filter (fun m => ¬ Nat.Prime (N - m)),
        phiTotal M₀ R_tent (N - m) * ArithmeticFunction.vonMangoldt (N - m) := by
      dsimp [F_j, F_prime]
      rw [← Finset.sum_filter_add_sum_filter_not ((M_sub X Y_sm j sqfree (hasHitPrime LB Z)).filter (fun m => m < N)) (fun m => Nat.Prime (N - m))]
      have hsame : ((M_sub X Y_sm j sqfree (hasHitPrime LB Z)).filter (fun m => m < N)).filter (fun m => Nat.Prime (N - m)) = P_good := by
        ext m; simp only [P_good, Finset.mem_filter, and_assoc]
      rw [hsame]
      have hterm : ∑ m ∈ P_good, phiTotal M₀ R_tent (N - m) * ArithmeticFunction.vonMangoldt (N - m) =
          ∑ m ∈ P_good, phiTotal M₀ R_tent (N - m) * Real.log ((N - m : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun m hm => by rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hm).2.2]
      rw [hterm]; ring
    rw [← sub_div, hdiff, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun m _ =>
      mul_nonneg (phiTotal_nonneg _ _ _) ArithmeticFunction.vonMangoldt_nonneg) hlogN_pos.le)]
    rw [Finset.sum_div]
    let S_np := ((M_sub X Y_sm j sqfree (hasHitPrime LB Z)).filter (fun m => m < N)).filter (fun m => ¬ Nat.Prime (N - m))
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
            rw [h1, ArithmeticFunction.vonMangoldt_apply_one, mul_zero, zero_div]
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
  rw [hcnt_eq]
  have htri1 := abs_sub_le (P_all.card : ℝ) (P_good.card : ℝ) (F_j / Real.log (N : ℝ))
  have htri2 := abs_sub_le (P_good.card : ℝ) (F_prime / Real.log (N : ℝ)) (F_j / Real.log (N : ℝ))
  rw [abs_sub_comm (F_prime / Real.log (N : ℝ))] at htri2
  linarith

end
end KcOmegaVeryShortV2.TransferSub
