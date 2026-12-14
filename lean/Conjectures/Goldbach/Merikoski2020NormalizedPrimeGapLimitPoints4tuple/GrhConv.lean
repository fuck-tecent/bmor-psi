import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.TwistedPrefix
import Conjectures.Goldbach.RhSchoenfeldPsi

open Finset BigOperators

namespace Merikoski4

/-!
GRH-based arithmetic progression discrepancy, Schoenfeld prime counting on intervals,
twisted prime character sums via Abel summation, and multiplicative prime-product
equidistribution in residue classes modulo `Q`.
-/

theorem grh_prog_error :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 :=
  Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

theorem rh_psi_bound :
    ∀ x : ℝ, (73.2 : ℝ) ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) :=
  Conjectures.Goldbach.RhSchoenfeldPsi (fun s hs hs1 => by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)))

theorem grh_twisted_vonMangoldt :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ Y : ℕ, 2 ≤ Y →
        ‖∑ n ∈ Finset.Icc 1 Y,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
          C₁ * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by
  classical
  obtain ⟨C, hC, hT⟩ := LinnikK3Outside.twistedPrefix LFunction_eq_zero_re
  refine ⟨C, hC, fun q _ χ hχ Y hY => ?_⟩
  have h1 := hT q χ Y hY
  have hP : GoldbachProgression.principalMainTerm χ Y = 0 := by
    simp [GoldbachProgression.principalMainTerm, hχ]
  rw [hP, sub_zero] at h1
  have hsum : GoldbachProgression.twistedVonMangoldt χ Y =
      Finset.sum (Finset.Icc 1 Y)
        (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) := by
    unfold GoldbachProgression.twistedVonMangoldt
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, ArithmeticFunction.map_zero, Complex.ofReal_zero, mul_zero,
      zero_add]
    apply Finset.sum_congr (by ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
    intro n _; ring
  rwa [hsum] at h1

/-- Upper bound on the prime-power contribution to `∑_{n ≤ N} Λ(n)` (for non-primes). -/
lemma sum_vonMangoldt_nonprime_le (N : ℕ) (hN : 2 ≤ N) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n) ≤
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h1
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    exact h2
  have hlogN_ge : (1 / 2 : ℝ) < Real.log (N : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  set S := (Finset.Icc 1 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hsub : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hns => ?_)
    · rcases Finset.mem_filter.mp hn with ⟨hI, hnp, _⟩
      exact Finset.mem_filter.mpr ⟨hI, hnp⟩
    · rcases Finset.mem_filter.mp hn with ⟨hI, hnp⟩
      have hnotpp : ¬ IsPrimePow n := fun hpp => hns (Finset.mem_filter.mpr ⟨hI, hnp, hpp⟩)
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
  rw [hsub]
  have hle_log : ∀ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
    intro n hn
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact (ArithmeticFunction.vonMangoldt_le_log (n := n)).trans
      (Real.log_le_log (by exact_mod_cast hnI.1) (by exact_mod_cast hnI.2))
  have hsum_le : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) ≤ (S.card : ℝ) * Real.log (N : ℝ) := by
    calc
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ ∑ _n ∈ S, Real.log (N : ℝ) :=
        Finset.sum_le_sum hle_log
      _ = (S.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Every `n ∈ S` is `p ^ k` with `2 ≤ p ≤ Nat.sqrt N` and `2 ≤ k ≤ Nat.log 2 N`.
  have hScard : S.card ≤ Nat.sqrt N * Nat.log 2 N := by
    set B := (Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 2 (Nat.log 2 N + 1))
    have himg : S ⊆ B.image (fun pk => pk.1 ^ pk.2) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hnp, hpp⟩
      rcases Finset.mem_Icc.mp hI with ⟨hn1, hnN⟩
      rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk0, rfl⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1; simp at hnp; exact hnp hp
      have hp2 : 2 ≤ p := hp.two_le
      have hp_sq : p * p ≤ N := by
        calc p * p = p ^ 2 := by ring
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
          _ ≤ N := hnN
      have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp_sq
      have hk_le : k ≤ Nat.log 2 N := by
        refine Nat.le_log_of_pow_le (by decide : 1 < 2) ?_
        exact (Nat.pow_le_pow_left hp2 k).trans hnN
      exact Finset.mem_image.mpr ⟨(p, k),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩,
          Finset.mem_Icc.mpr ⟨hk2, by omega⟩⟩, rfl⟩
    calc S.card ≤ (B.image (fun pk => pk.1 ^ pk.2)).card := Finset.card_le_card himg
      _ ≤ B.card := Finset.card_image_le
      _ = Nat.sqrt N * Nat.log 2 N := by
          simp only [B, Finset.card_product, Nat.card_Icc]
          rw [Nat.add_sub_cancel, show Nat.log 2 N + 1 + 1 - 2 = Nat.log 2 N by omega]
  have hsqrt : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hNpos.le, ← Nat.cast_pow, sq]
    exact_mod_cast Nat.sqrt_le N
  have hlog2N : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ (by linarith)]
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have hlog2N_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h1 : Real.log (N : ℝ) / Real.log 2 ≤ Real.log (N : ℝ) / (1 / 2) :=
      div_le_div_of_nonneg_left hlogN (by norm_num) hlog2.le
    linarith [hlog2N, h1]
  have hScardR : (S.card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have h1 : (S.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hScard
    have h2 : (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) :=
      mul_le_mul hsqrt hlog2N_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hScardR hlogN
  linarith [hsum_le, hmul, show 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ) =
    2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 by ring]

/-- Upper and lower bounds on prime counts in `(U, V]` from `rh_psi_bound`. -/
lemma prime_count_Ioc_bounds {U V : ℕ} (hU : 74 ≤ U) (hUV : U ≤ V) :
    (((V : ℝ) - (U : ℝ) - 3 * Real.sqrt (V : ℝ) * (Real.log (V : ℝ)) ^ 2) / Real.log (V : ℝ) ≤
      (((Finset.Ioc U V).filter Nat.Prime).card : ℝ)) ∧
    ((((Finset.Ioc U V).filter Nat.Prime).card : ℝ) ≤
      ((V : ℝ) - (U : ℝ) + Real.sqrt (V : ℝ) * (Real.log (V : ℝ)) ^ 2) / Real.log (U : ℝ)) := by
  have hU73 : (73.2 : ℝ) ≤ (U : ℝ) := by
    have hU74 : (74 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
    linarith
  have hV73 : (73.2 : ℝ) ≤ (V : ℝ) := by
    have hUVR : (U : ℝ) ≤ (V : ℝ) := by exact_mod_cast hUV
    linarith
  have hUpos : (0 : ℝ) < (U : ℝ) := by linarith
  have hVpos : (0 : ℝ) < (V : ℝ) := by linarith
  have hlogU : 0 < Real.log (U : ℝ) := Real.log_pos (by linarith)
  have hlogV : 0 < Real.log (V : ℝ) := Real.log_pos (by linarith)
  have hlogUV : Real.log (U : ℝ) ≤ Real.log (V : ℝ) := Real.log_le_log hUpos (by exact_mod_cast hUV)
  have hpsiU := rh_psi_bound (U : ℝ) hU73
  have hpsiV := rh_psi_bound (V : ℝ) hV73
  rw [Nat.floor_natCast] at hpsiU hpsiV
  have hsplit_psi : (∑ n ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt n) -
      (∑ n ∈ Finset.Icc 1 U, ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ Finset.Ioc U V, ArithmeticFunction.vonMangoldt n := by
    have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Ioc U V) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_Icc.mp h1).2
      have := (Finset.mem_Ioc.mp h2).1
      omega
    have hunion : Finset.Icc 1 V = Finset.Icc 1 U ∪ Finset.Ioc U V := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  have hdiff_psi : |(∑ n ∈ Finset.Ioc U V, ArithmeticFunction.vonMangoldt n) - ((V : ℝ) - (U : ℝ))| ≤
      Real.sqrt (V : ℝ) * (Real.log (V : ℝ)) ^ 2 := by
    have hrew : (∑ n ∈ Finset.Ioc U V, ArithmeticFunction.vonMangoldt n) - ((V : ℝ) - (U : ℝ)) =
        ((∑ n ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt n) - (V : ℝ)) -
        ((∑ n ∈ Finset.Icc 1 U, ArithmeticFunction.vonMangoldt n) - (U : ℝ)) := by
      rw [← hsplit_psi]; ring
    rw [hrew]
    have htri := abs_sub ((∑ n ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt n) - (V : ℝ))
      ((∑ n ∈ Finset.Icc 1 U, ArithmeticFunction.vonMangoldt n) - (U : ℝ))
    have hsqU : Real.sqrt (U : ℝ) ≤ Real.sqrt (V : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hUV)
    have hlogU_sq : (Real.log (U : ℝ)) ^ 2 ≤ (Real.log (V : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogU.le hlogUV 2
    have hUV_err : Real.sqrt (U : ℝ) * (Real.log (U : ℝ)) ^ 2 / (8 * Real.pi) ≤
        Real.sqrt (V : ℝ) * (Real.log (V : ℝ)) ^ 2 / (8 * Real.pi) :=
      div_le_div_of_nonneg_right (mul_le_mul hsqU hlogU_sq (sq_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2div : (2 : ℝ) / (8 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hnn : 0 ≤ Real.sqrt (V : ℝ) * (Real.log (V : ℝ)) ^ 2 := by positivity
    calc _ ≤ Real.sqrt (V : ℝ) * (Real.log (V : ℝ)) ^ 2 / (8 * Real.pi) +
            Real.sqrt (U : ℝ) * (Real.log (U : ℝ)) ^ 2 / (8 * Real.pi) := by linarith [htri, hpsiU, hpsiV]
      _ ≤ (2 / (8 * Real.pi)) * (Real.sqrt (V : ℝ) * (Real.log (V : ℝ)) ^ 2) := by
          have : Real.sqrt (V : ℝ) * (Real.log (V : ℝ)) ^ 2 / (8 * Real.pi) +
              Real.sqrt (V : ℝ) * (Real.log (V : ℝ)) ^ 2 / (8 * Real.pi) =
              (2 / (8 * Real.pi)) * (Real.sqrt (V : ℝ) * (Real.log (V : ℝ)) ^ 2) := by ring
          linarith
      _ ≤ 1 * (Real.sqrt (V : ℝ) * (Real.log (V : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right h2div hnn
      _ = Real.sqrt (V : ℝ) * (Real.log (V : ℝ)) ^ 2 := one_mul _
  rw [abs_le] at hdiff_psi
  set P := (Finset.Ioc U V).filter Nat.Prime
  have htheta_eq : (∑ p ∈ P, Real.log (p : ℝ)) =
      ∑ p ∈ P, ArithmeticFunction.vonMangoldt p :=
    Finset.sum_congr rfl fun p hp => (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
  have htheta_le : ∑ p ∈ P, Real.log (p : ℝ) ≤ ∑ n ∈ Finset.Ioc U V, ArithmeticFunction.vonMangoldt n := by
    rw [htheta_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hnp_le : (∑ n ∈ Finset.Ioc U V, ArithmeticFunction.vonMangoldt n) - (∑ p ∈ P, Real.log (p : ℝ)) ≤
      2 * Real.sqrt (V : ℝ) * (Real.log (V : ℝ)) ^ 2 := by
    rw [htheta_eq]
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.Ioc U V) Nat.Prime
      (fun n => ArithmeticFunction.vonMangoldt n)
    have hdiff_eq : (∑ n ∈ Finset.Ioc U V, ArithmeticFunction.vonMangoldt n) -
        ∑ p ∈ P, ArithmeticFunction.vonMangoldt p =
        ∑ n ∈ (Finset.Ioc U V).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
      dsimp only [P]; linarith
    rw [hdiff_eq]
    have hsub : (Finset.Ioc U V).filter (fun n => ¬ n.Prime) ⊆ (Finset.Icc 1 V).filter (fun n => ¬ n.Prime) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hnp⟩
      rcases Finset.mem_Ioc.mp hI with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hnp⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans
      (sum_vonMangoldt_nonprime_le V (by omega))
  constructor
  · rw [div_le_iff₀ hlogV]
    have hup : ∑ p ∈ P, Real.log (p : ℝ) ≤ (P.card : ℝ) * Real.log (V : ℝ) := by
      calc ∑ p ∈ P, Real.log (p : ℝ) ≤ ∑ _p ∈ P, Real.log (V : ℝ) :=
            Finset.sum_le_sum fun p hp => Real.log_le_log
              (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos)
              (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
        _ = (P.card : ℝ) * Real.log (V : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  · rw [le_div_iff₀ hlogU]
    have hlo : (P.card : ℝ) * Real.log (U : ℝ) ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
      calc (P.card : ℝ) * Real.log (U : ℝ) = ∑ _p ∈ P, Real.log (U : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ P, Real.log (p : ℝ) :=
            Finset.sum_le_sum fun p hp => Real.log_le_log hUpos
              (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le)
    linarith

/-- Discrete Abel summation bound for a sequence `a : ℕ → ℂ` against a positive
nonincreasing real weight `f` on `Ioc U V`. -/
lemma norm_sum_abel_decreasing {U V : ℕ} (a : ℕ → ℂ) (f : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf_pos : ∀ n ∈ Finset.Ioc U V, 0 ≤ f n)
    (hf_dec : ∀ n, U < n → n < V → f (n + 1) ≤ f n)
    (hpart : ∀ k ∈ Finset.Ioc U V, ‖∑ n ∈ Finset.Ioc U k, a n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc U V, a n * (f n : ℂ)‖ ≤ M * (if U < V then f (U + 1) else 0) := by
  by_cases hUV : U < V
  · simp only [hUV, ↓reduceIte]
    let A : ℕ → ℂ := fun k => ∑ n ∈ Finset.Ioc U k, a n
    have hAU : A U = 0 := by simp [A, Finset.Ioc_eq_empty (lt_irrefl U)]
    have hstep : ∀ n, U < n → a n = A n - A (n - 1) := by
      intro n hn
      have hIoc : Finset.Ioc U n = insert n (Finset.Ioc U (n - 1)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : n ∉ Finset.Ioc U (n - 1) := by simp only [Finset.mem_Ioc]; omega
      dsimp only [A]; rw [hIoc, Finset.sum_insert hnot]; ring
    -- Prove by induction on `k` (with `U < k ≤ V`) that `∑_{n ∈ Ioc U k} a n * f n = A k * f k + ∑_{n ∈ Ioc U (k-1)} A n * (f n - f (n+1))`.
    have hident : ∀ k : ℕ, U + 1 ≤ k →
        ∑ n ∈ Finset.Ioc U k, a n * (f n : ℂ) =
          A k * (f k : ℂ) + ∑ n ∈ Finset.Ioc U (k - 1), A n * ((f n - f (n + 1) : ℝ) : ℂ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have h1 : Finset.Ioc U (U + 1) = {U + 1} := by ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        have h2 : Finset.Ioc U U = ∅ := Finset.Ioc_eq_empty (lt_irrefl U)
        simp [A, h1, h2]
      | succ m hm ih =>
        have hI1 : Finset.Ioc U (m + 1) = insert (m + 1) (Finset.Ioc U m) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hI2 : Finset.Ioc U m = insert m (Finset.Ioc U (m - 1)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot1 : m + 1 ∉ Finset.Ioc U m := by simp only [Finset.mem_Ioc]; omega
        have hnot2 : m ∉ Finset.Ioc U (m - 1) := by simp only [Finset.mem_Ioc]; omega
        rw [hI1, Finset.sum_insert hnot1, ih, show m + 1 - 1 = m by omega, hI2, Finset.sum_insert hnot2]
        have ha_m1 : a (m + 1) = A (m + 1) - A m := by
          simpa using hstep (m + 1) (by omega)
        rw [ha_m1, Complex.ofReal_sub]; ring
    rw [hident V (by omega)]
    have hnorm : ‖A V * (f V : ℂ) + ∑ n ∈ Finset.Ioc U (V - 1), A n * ((f n - f (n + 1) : ℝ) : ℂ)‖ ≤
        M * f V + ∑ n ∈ Finset.Ioc U (V - 1), M * (f n - f (n + 1)) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf_pos V (Finset.mem_Ioc.mpr ⟨hUV, le_rfl⟩))]
        exact mul_le_mul_of_nonneg_right (hpart V (Finset.mem_Ioc.mpr ⟨hUV, le_rfl⟩))
          (hf_pos V (Finset.mem_Ioc.mpr ⟨hUV, le_rfl⟩))
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        rcases Finset.mem_Ioc.mp hn with ⟨hn1, hn2⟩
        have hnn : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hf_dec n hn1 (by omega))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_right (hpart n (Finset.mem_Ioc.mpr ⟨hn1, by omega⟩)) hnn
    have htele : ∀ k : ℕ, U + 1 ≤ k →
        f k + ∑ n ∈ Finset.Ioc U (k - 1), (f n - f (n + 1)) = f (U + 1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        rw [Nat.add_sub_cancel, Finset.Ioc_eq_empty (lt_irrefl U), Finset.sum_empty, add_zero]
      | succ m hm ih =>
        have hI2 : Finset.Ioc U m = insert m (Finset.Ioc U (m - 1)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot2 : m ∉ Finset.Ioc U (m - 1) := by simp only [Finset.mem_Ioc]; omega
        rw [show m + 1 - 1 = m by omega, hI2, Finset.sum_insert hnot2]
        linarith
    rw [← Finset.mul_sum, ← mul_add, htele V (by omega)] at hnorm
    exact hnorm
  · have hemp : Finset.Ioc U V = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [hUV, hemp]

/-- GRH bound for character sums over primes in `(U, V]` (for non-principal `χ`). -/
theorem grh_twisted_prime_Ioc :
    ∃ C_p : ℝ, 1 ≤ C_p ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ U V : ℕ, 2 ≤ U → U ≤ V →
        ‖∑ p ∈ (Finset.Ioc U V).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          C_p * Real.sqrt (V : ℝ) * (Real.log (2 * (q : ℝ) * (V : ℝ))) ^ 2 := by
  obtain ⟨C₁, hC₁, hT⟩ := grh_twisted_vonMangoldt
  refine ⟨max 1 (4 * (2 * C₁ + 2)), le_max_left _ _, ?_⟩
  intro q _ χ hχ U V hU hUV
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hVR : (2 : ℝ) ≤ (V : ℝ) := by exact_mod_cast (hU.trans hUV)
  have hlog_pos : 0 < Real.log (2 * (q : ℝ) * (V : ℝ)) := Real.log_pos (by nlinarith)
  set M : ℝ := (2 * C₁ + 2) * Real.sqrt (V : ℝ) * (Real.log (2 * (q : ℝ) * (V : ℝ))) ^ 2
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  -- Bound running sums `∑_{p ∈ (Ioc U k).filter Prime} log p * χ p`
  let a : ℕ → ℂ := fun n => if n.Prime then ((Real.log (n : ℝ) : ℝ) : ℂ) * χ (n : ZMod q) else 0
  have hpart : ∀ k ∈ Finset.Ioc U V, ‖∑ n ∈ Finset.Ioc U k, a n‖ ≤ M := by
    intro k hk
    rcases Finset.mem_Ioc.mp hk with ⟨hkU, hkV⟩
    have hk2 : 2 ≤ k := by omega
    have hsplit : (∑ n ∈ Finset.Ioc U k, a n) =
        (∑ n ∈ Finset.Icc 1 k, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) -
        (∑ n ∈ Finset.Icc 1 U, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) -
        (∑ n ∈ (Finset.Ioc U k).filter (fun n => ¬ n.Prime),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) := by
      have hIcc : Finset.Icc 1 k = Finset.Icc 1 U ∪ Finset.Ioc U k := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Ioc U k) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hIcc, Finset.sum_union hdisj, add_sub_cancel_left]
      have hsp := Finset.sum_filter_add_sum_filter_not (Finset.Ioc U k) Nat.Prime
        (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q))
      have heq : (∑ n ∈ Finset.Ioc U k, a n) =
          ∑ n ∈ (Finset.Ioc U k).filter Nat.Prime,
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) := by
        dsimp only [a]; rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2]
      rw [heq]; linear_combination hsp
    rw [hsplit]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have h1 : ‖∑ n ∈ Finset.Icc 1 k, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        C₁ * Real.sqrt (V : ℝ) * (Real.log (2 * (q : ℝ) * (V : ℝ))) ^ 2 := by
      refine (hT q χ hχ k hk2).trans ?_
      have hsq : Real.sqrt (k : ℝ) ≤ Real.sqrt (V : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hkV)
      have hk_le : (k : ℝ) ≤ (V : ℝ) := by exact_mod_cast hkV
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hlog : Real.log (2 * (q : ℝ) * (k : ℝ)) ≤ Real.log (2 * (q : ℝ) * (V : ℝ)) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * (k : ℝ)) :=
        Real.log_nonneg (by nlinarith)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hC₁.le) (pow_le_pow_left₀ hlog_nn hlog 2)
        (sq_nonneg _) (by positivity)
    have h2 : ‖∑ n ∈ Finset.Icc 1 U, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        C₁ * Real.sqrt (V : ℝ) * (Real.log (2 * (q : ℝ) * (V : ℝ))) ^ 2 := by
      refine (hT q χ hχ U hU).trans ?_
      have hsq : Real.sqrt (U : ℝ) ≤ Real.sqrt (V : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hUV)
      have hU_le : (U : ℝ) ≤ (V : ℝ) := by exact_mod_cast hUV
      have hU_ge2 : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
      have hlog : Real.log (2 * (q : ℝ) * (U : ℝ)) ≤ Real.log (2 * (q : ℝ) * (V : ℝ)) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * (U : ℝ)) :=
        Real.log_nonneg (by nlinarith)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hC₁.le) (pow_le_pow_left₀ hlog_nn hlog 2)
        (sq_nonneg _) (by positivity)
    have h3 : ‖∑ n ∈ (Finset.Ioc U k).filter (fun n => ¬ n.Prime),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
        2 * Real.sqrt (V : ℝ) * (Real.log (2 * (q : ℝ) * (V : ℝ))) ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ n ∈ (Finset.Ioc U k).filter (fun n => ¬ n.Prime),
          ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖ ≤
            ArithmeticFunction.vonMangoldt n := fun n _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        simpa using mul_le_mul_of_nonneg_left (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
      refine (Finset.sum_le_sum hpt).trans ?_
      have hsub : (Finset.Ioc U k).filter (fun n => ¬ n.Prime) ⊆ (Finset.Icc 1 V).filter (fun n => ¬ n.Prime) := by
        intro n hn; rcases Finset.mem_filter.mp hn with ⟨hI, hnp⟩
        rcases Finset.mem_Ioc.mp hI with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2.trans hkV⟩, hnp⟩
      refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans (sum_vonMangoldt_nonprime_le V (by omega))).trans ?_
      have hlogV : Real.log (V : ℝ) ≤ Real.log (2 * (q : ℝ) * (V : ℝ)) :=
        Real.log_le_log (by linarith) (by nlinarith)
      have hlogV_nn : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by linarith)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogV_nn hlogV 2) (by positivity)
    calc _ ≤ ‖(∑ n ∈ Finset.Icc 1 k, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) -
            (∑ n ∈ Finset.Icc 1 U, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q))‖ +
            ‖∑ n ∈ (Finset.Ioc U k).filter (fun n => ¬ n.Prime),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖ := norm_sub_le _ _
      _ ≤ (‖∑ n ∈ Finset.Icc 1 k, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖ +
            ‖∑ n ∈ Finset.Icc 1 U, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖) +
            ‖∑ n ∈ (Finset.Ioc U k).filter (fun n => ¬ n.Prime),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ M := by dsimp only [M]; linarith
  -- Apply Abel summation with `f n = (Real.log n)⁻¹`
  have hsum_eq : (∑ p ∈ (Finset.Ioc U V).filter Nat.Prime, χ (p : ZMod q)) =
      ∑ n ∈ Finset.Ioc U V, a n * ((Real.log (n : ℝ))⁻¹ : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp only [a]
    by_cases hp : n.Prime
    · simp only [hp, ↓reduceIte]
      have hlogn : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      rw [mul_right_comm, ← Complex.ofReal_mul, mul_inv_cancel₀ hlogn, Complex.ofReal_one, one_mul]
    · simp [hp]
  rw [hsum_eq]
  have habel := norm_sum_abel_decreasing (U := U) (V := V) a (fun n => (Real.log (n : ℝ))⁻¹) hM_nn
    (fun n hn => inv_nonneg.mpr (Real.log_nonneg (by have := (Finset.mem_Ioc.mp hn).1; exact_mod_cast (by omega : 1 ≤ n))))
    (fun n hn _ => inv_anti₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast Nat.le_succ n)))
    hpart
  refine habel.trans ?_
  have hfactor : (if U < V then (Real.log ((U + 1 : ℕ) : ℝ))⁻¹ else 0) ≤ 4 := by
    split_ifs with hlt
    · have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlogU1 : (1 / 2 : ℝ) < Real.log ((U + 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ U + 1)))
      have hinv : (Real.log ((U + 1 : ℕ) : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) hlogU1.le
      have h2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
      linarith
    · norm_num
  calc M * (if U < V then (Real.log ((U + 1 : ℕ) : ℝ))⁻¹ else 0)
      ≤ M * 4 := mul_le_mul_of_nonneg_left hfactor hM_nn
    _ = (4 * (2 * C₁ + 2)) * Real.sqrt (V : ℝ) * (Real.log (2 * (q : ℝ) * (V : ℝ))) ^ 2 := by
        dsimp only [M]; ring
    _ ≤ max 1 (4 * (2 * C₁ + 2)) * Real.sqrt (V : ℝ) * (Real.log (2 * (q : ℝ) * (V : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) (sq_nonneg _)

/-- Character orthogonality for reduced residues mod `Q`. -/
lemma sum_dirichletChar_eq_ite {Q A m : ℕ} [NeZero Q] (hA : Nat.Coprime A Q) :
    (∑ χ : DirichletCharacter ℂ Q, χ ((A : ZMod Q)⁻¹) * χ (m : ZMod Q)) =
      if m % Q = A % Q then (Q.totient : ℂ) else 0 := by
  have haUnit : IsUnit (A : ZMod Q) := (ZMod.isUnit_iff_coprime A Q).mpr hA
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ haUnit (m : ZMod Q)
  rw [h]
  have hiff : (A : ZMod Q) = (m : ZMod Q) ↔ m % Q = A % Q := by
    rw [eq_comm, ZMod.natCast_eq_natCast_iff']
  by_cases hm : m % Q = A % Q
  · simp [hm, hiff.mpr hm]
  · simp [hm, show (A : ZMod Q) ≠ (m : ZMod Q) from fun heq => hm (hiff.mp heq)]

/-- Product-difference telescope bound for `Fin r` products of nonnegative reals. -/
lemma abs_prod_sub_prod_le {r : ℕ} (a b c : Fin r → ℝ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hac : ∀ t, a t ≤ c t) (hbc : ∀ t, b t ≤ c t) :
    |(∏ t : Fin r, a t) - (∏ t : Fin r, b t)| ≤
      ∑ t : Fin r, |a t - b t| * ∏ s ∈ Finset.univ.erase t, c s := by
  have hgen : ∀ s : Finset (Fin r),
      |(∏ t ∈ s, a t) - (∏ t ∈ s, b t)| ≤
        ∑ t ∈ s, |a t - b t| * ∏ u ∈ s.erase t, c u := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert t s hts ih =>
      rw [Finset.prod_insert hts, Finset.prod_insert hts, Finset.sum_insert hts]
      have hrew : a t * (∏ x ∈ s, a x) - b t * (∏ x ∈ s, b x) =
          (a t - b t) * (∏ x ∈ s, a x) + b t * ((∏ x ∈ s, a x) - (∏ x ∈ s, b x)) := by ring
      rw [hrew]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun x _ => ha x), Finset.erase_insert hts]
        exact mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun x _ => ha x) (fun x _ => hac x)) (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg (hb t)]
        refine (mul_le_mul_of_nonneg_left ih (hb t)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu => ?_
        have hut : u ≠ t := fun h => hts (h ▸ hu)
        have herase : (insert t s).erase u = insert t (s.erase u) := Finset.erase_insert_of_ne hut.symm
        have ht_nmem : t ∉ s.erase u := fun h => hts (Finset.mem_of_mem_erase h)
        rw [herase, Finset.prod_insert ht_nmem]
        have h1 : b t * (|a u - b u| * ∏ x ∈ s.erase u, c x) =
            |a u - b u| * (b t * ∏ x ∈ s.erase u, c x) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hbc t) (Finset.prod_nonneg fun x _ => (ha x).trans (hac x)))
          (abs_nonneg _)
  exact hgen Finset.univ

set_option maxHeartbeats 800000 in
/-- Under GRH, products of `r` primes in boxes `(U t, V t]` are equidistributed mod `Q`
with pointwise error `C_p^r √(∏ V t) (log(2 Q ∏ V t))^(2r)` plus the `p ∣ Q` correction. -/
theorem grh_prime_prod_mod_approx :
    ∃ C_p : ℝ, 1 ≤ C_p ∧ ∀ {r : ℕ} (hr : 1 ≤ r) (U V : Fin r → ℕ)
      (hU : ∀ t, 2 ≤ U t) (hUV : ∀ t, U t ≤ V t)
      (Q A : ℕ) (hQ : 1 ≤ Q) (hAQ : Nat.Coprime A Q),
      let PBox := Fintype.piFinset (fun t : Fin r => (Finset.Ioc (U t) (V t)).filter Nat.Prime)
      |((PBox.filter (fun q => (∏ t : Fin r, q t) % Q = A % Q)).card : ℝ) -
        (1 / (Q.totient : ℝ)) * ∏ t : Fin r, (((Finset.Ioc (U t) (V t)).filter Nat.Prime).card : ℝ)| ≤
        C_p ^ r * Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) *
          (Real.log (2 * (Q : ℝ) * ((∏ t : Fin r, V t : ℕ) : ℝ))) ^ (2 * r) +
        (1 / (Q.totient : ℝ)) * ∑ t : Fin r, (Q.primeFactors.card : ℝ) * ∏ s ∈ Finset.univ.erase t, (V s : ℝ) := by
  classical
  obtain ⟨C_p, hC_p, htwist⟩ := grh_twisted_prime_Ioc
  refine ⟨C_p, hC_p, ?_⟩
  intro r hr U V hU hUV Q A hQ hAQ PBox
  have : NeZero Q := ⟨by omega⟩
  have hQtot_pos : (0 : ℝ) < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hQcard : (Fintype.card (DirichletCharacter ℂ Q) : ℝ) = (Q.totient : ℝ) := by
    exact_mod_cast (by
      simpa only [Nat.card_eq_fintype_card] using
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q :
      Fintype.card (DirichletCharacter ℂ Q) = Q.totient)
  -- Express count via character orthogonality
  have hcount : (((PBox.filter (fun q => (∏ t : Fin r, q t) % Q = A % Q)).card : ℕ) : ℂ) =
      (Q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
        χ ((A : ZMod Q)⁻¹) * ∏ t : Fin r, ∑ p ∈ (Finset.Ioc (U t) (V t)).filter Nat.Prime, χ (p : ZMod Q) := by
    have hcard_sum : (((PBox.filter (fun q => (∏ t : Fin r, q t) % Q = A % Q)).card : ℕ) : ℂ) =
        ∑ _q ∈ PBox.filter (fun q => (∏ t : Fin r, q t) % Q = A % Q), (1 : ℂ) := by
      simp [Finset.sum_const]
    rw [hcard_sum]
    have hfilt : (∑ _q ∈ PBox.filter (fun q => (∏ t : Fin r, q t) % Q = A % Q), (1 : ℂ)) =
        ∑ q ∈ PBox, if (∏ t : Fin r, q t) % Q = A % Q then (1 : ℂ) else 0 := by
      rw [Finset.sum_filter]
    rw [hfilt]
    have hpt : ∀ q ∈ PBox, (if (∏ t : Fin r, q t) % Q = A % Q then (1 : ℂ) else 0) =
        (Q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
          χ ((A : ZMod Q)⁻¹) * ∏ t : Fin r, χ ((q t : ℕ) : ZMod Q) := fun q _ => by
      have hprod_map : ∀ χ : DirichletCharacter ℂ Q,
          (∏ t : Fin r, χ ((q t : ℕ) : ZMod Q)) = χ (((∏ t : Fin r, q t : ℕ) : ZMod Q)) := fun χ => by
        rw [Nat.cast_prod, map_prod]
      simp_rw [hprod_map]
      rw [sum_dirichletChar_eq_ite hAQ]
      split_ifs
      · have hne : (Q.totient : ℂ) ≠ 0 := by exact_mod_cast hQtot_pos.ne'
        exact (inv_mul_cancel₀ hne).symm
      · simp
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    dsimp only [PBox]
    exact (Finset.prod_univ_sum (t := fun t : Fin r => (Finset.Ioc (U t) (V t)).filter Nat.Prime)
      (f := fun _ p => χ (p : ZMod Q))).symm
  -- Separate principal character `χ = 1`
  have h1_term : (1 : DirichletCharacter ℂ Q) ((A : ZMod Q)⁻¹) *
      ∏ t : Fin r, ∑ p ∈ (Finset.Ioc (U t) (V t)).filter Nat.Prime, (1 : DirichletCharacter ℂ Q) (p : ZMod Q) =
      ((∏ t : Fin r, (((Finset.Ioc (U t) (V t)).filter (fun p => p.Prime ∧ Nat.Coprime p Q)).card : ℝ) : ℝ) : ℂ) := by
    have haInv : IsUnit ((A : ZMod Q)⁻¹) :=
      isUnit_of_dvd_one ⟨(A : ZMod Q), (ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime A Q).mpr hAQ)).symm⟩
    rw [MulChar.one_apply haInv, one_mul, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hpt1 : ∀ p ∈ (Finset.Ioc (U t) (V t)).filter Nat.Prime,
        (1 : DirichletCharacter ℂ Q) (p : ZMod Q) = if Nat.Coprime p Q then (1 : ℂ) else 0 := fun p _ => by
      by_cases hc : Nat.Coprime p Q
      · simp [hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime p Q).mpr hc)]
      · have hnu : ¬ IsUnit (p : ZMod Q) := fun hu => hc ((ZMod.isUnit_iff_coprime p Q).mp hu)
        simp [hc, MulChar.map_nonunit _ hnu]
    rw [Finset.sum_congr rfl hpt1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_filter, Complex.ofReal_natCast]
  -- Split `χ = 1` vs `χ ≠ 1`
  have hsplit_chi : ((((PBox.filter (fun q => (∏ t : Fin r, q t) % Q = A % Q)).card : ℝ) -
        (1 / (Q.totient : ℝ)) * ∏ t : Fin r,
          (((Finset.Ioc (U t) (V t)).filter (fun p => p.Prime ∧ Nat.Coprime p Q)).card : ℝ) : ℝ) : ℂ) =
      (Q.totient : ℂ)⁻¹ * ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
        χ ((A : ZMod Q)⁻¹) * ∏ t : Fin r, ∑ p ∈ (Finset.Ioc (U t) (V t)).filter Nat.Prime, χ (p : ZMod Q) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, Complex.ofReal_natCast, one_div, hcount,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ Q)), h1_term, mul_add]
    ring
  -- Bound the non-principal character sum
  have hnonprin : |((PBox.filter (fun q => (∏ t : Fin r, q t) % Q = A % Q)).card : ℝ) -
      (1 / (Q.totient : ℝ)) * ∏ t : Fin r,
        (((Finset.Ioc (U t) (V t)).filter (fun p => p.Prime ∧ Nat.Coprime p Q)).card : ℝ)| ≤
      C_p ^ r * Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) *
        (Real.log (2 * (Q : ℝ) * ((∏ t : Fin r, V t : ℕ) : ℝ))) ^ (2 * r) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hsplit_chi, norm_mul, norm_inv, Complex.norm_natCast,
      ← div_eq_inv_mul, div_le_iff₀ hQtot_pos]
    set B := C_p ^ r * Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) *
      (Real.log (2 * (Q : ℝ) * ((∏ t : Fin r, V t : ℕ) : ℝ))) ^ (2 * r)
    have hB_nn : 0 ≤ B := by
      dsimp only [B]
      have hprodV_ge1 : (1 : ℝ) ≤ ((∏ t : Fin r, V t : ℕ) : ℝ) := by
        exact_mod_cast Finset.prod_pos fun t _ => (by have := hU t; have := hUV t; omega : 0 < V t)
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
      have hlog_nn : 0 ≤ Real.log (2 * (Q : ℝ) * ((∏ t : Fin r, V t : ℕ) : ℝ)) :=
        Real.log_nonneg (by nlinarith)
      positivity
    have hper : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
        ‖χ ((A : ZMod Q)⁻¹) * ∏ t : Fin r, ∑ p ∈ (Finset.Ioc (U t) (V t)).filter Nat.Prime, χ (p : ZMod Q)‖ ≤ B := by
      intro χ hχ
      have hχ1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
      rw [norm_mul, norm_prod]
      have h1 : ‖χ ((A : ZMod Q)⁻¹)‖ ≤ 1 := χ.norm_le_one _
      have h2 : (∏ t : Fin r, ‖∑ p ∈ (Finset.Ioc (U t) (V t)).filter Nat.Prime, χ (p : ZMod Q)‖) ≤
          ∏ t : Fin r, (C_p * Real.sqrt (V t : ℝ) * (Real.log (2 * (Q : ℝ) * ((∏ s : Fin r, V s : ℕ) : ℝ))) ^ 2) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => ?_
        refine (htwist Q χ hχ1 (U t) (V t) (hU t) (hUV t)).trans ?_
        have hVt_le : (V t : ℝ) ≤ ((∏ s : Fin r, V s : ℕ) : ℝ) := by
          exact_mod_cast Finset.single_le_prod' (fun s _ => by have := hU s; have := hUV s; omega) (Finset.mem_univ t)
        have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
        have hVt_pos : (0 : ℝ) < (V t : ℝ) := by have := hU t; have := hUV t; exact_mod_cast (by omega : 0 < V t)
        have hlog_le : Real.log (2 * (Q : ℝ) * (V t : ℝ)) ≤ Real.log (2 * (Q : ℝ) * ((∏ s : Fin r, V s : ℕ) : ℝ)) :=
          Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hVt_le (by positivity))
        have hlog_nn : 0 ≤ Real.log (2 * (Q : ℝ) * (V t : ℝ)) := by
          have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
          have : (2 : ℝ) ≤ (V t : ℝ) := by have := hU t; have := hUV t; exact_mod_cast (by omega : 2 ≤ V t)
          exact Real.log_nonneg (by nlinarith)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) (by positivity)
      have hsqrt_prod : (∏ t : Fin r, Real.sqrt (V t : ℝ)) = Real.sqrt ((∏ t : Fin r, V t : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
        have haux : ∀ s : Finset (Fin r), (∏ t ∈ s, Real.sqrt (V t : ℝ)) = Real.sqrt (∏ t ∈ s, (V t : ℝ)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, ← Real.sqrt_mul (Nat.cast_nonneg _)]
        exact haux Finset.univ
      have hprod_eval : (∏ t : Fin r, (C_p * Real.sqrt (V t : ℝ) *
            (Real.log (2 * (Q : ℝ) * ((∏ s : Fin r, V s : ℕ) : ℝ))) ^ 2)) = B := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, hsqrt_prod, ← pow_mul]
      rw [hprod_eval] at h2
      calc _ ≤ 1 * B := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
        _ = B := one_mul B
    calc _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q),
            ‖χ ((A : ZMod Q)⁻¹) * ∏ t : Fin r, ∑ p ∈ (Finset.Ioc (U t) (V t)).filter Nat.Prime, χ (p : ZMod Q)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q), B := Finset.sum_le_sum hper
      _ = ((Finset.univ.erase (1 : DirichletCharacter ℂ Q)).card : ℝ) * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q.totient : ℝ) * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB_nn
          rw [← hQcard]
          exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
      _ = B * (Q.totient : ℝ) := mul_comm _ _
  -- Bound the `p ∣ Q` correction in the principal character term
  have hcop_diff : |(1 / (Q.totient : ℝ)) * (∏ t : Fin r,
        (((Finset.Ioc (U t) (V t)).filter (fun p => p.Prime ∧ Nat.Coprime p Q)).card : ℝ)) -
      (1 / (Q.totient : ℝ)) * (∏ t : Fin r, (((Finset.Ioc (U t) (V t)).filter Nat.Prime).card : ℝ))| ≤
      (1 / (Q.totient : ℝ)) * ∑ t : Fin r, (Q.primeFactors.card : ℝ) * ∏ s ∈ Finset.univ.erase t, (V s : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (Q.totient : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set af : Fin r → ℝ := fun t => (((Finset.Ioc (U t) (V t)).filter (fun p => p.Prime ∧ Nat.Coprime p Q)).card : ℝ)
    set bf : Fin r → ℝ := fun t => (((Finset.Ioc (U t) (V t)).filter Nat.Prime).card : ℝ)
    have hcard_Ioc_le : ∀ t : Fin r, ((Finset.Ioc (U t) (V t)).card : ℝ) ≤ (V t : ℝ) := fun t => by
      have h1 : (Finset.Ioc (U t) (V t)).card ≤ V t := by rw [Nat.card_Ioc]; exact Nat.sub_le _ _
      exact_mod_cast h1
    have haf_le : ∀ t : Fin r, af t ≤ (V t : ℝ) := fun t => by
      have h1 : af t ≤ ((Finset.Ioc (U t) (V t)).card : ℝ) := by
        dsimp only [af]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      exact h1.trans (hcard_Ioc_le t)
    have hbf_le : ∀ t : Fin r, bf t ≤ (V t : ℝ) := fun t => by
      have h1 : bf t ≤ ((Finset.Ioc (U t) (V t)).card : ℝ) := by
        dsimp only [bf]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      exact h1.trans (hcard_Ioc_le t)
    have htele := abs_prod_sub_prod_le af bf (fun t => (V t : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) haf_le hbf_le
    refine htele.trans (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _))
    dsimp only [af, bf]
    have hsub : (Finset.Ioc (U t) (V t)).filter (fun p => p.Prime ∧ Nat.Coprime p Q) ⊆
        (Finset.Ioc (U t) (V t)).filter Nat.Prime := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hI, hpp, _⟩
      exact Finset.mem_filter.mpr ⟨hI, hpp⟩
    have hle : (((Finset.Ioc (U t) (V t)).filter (fun p => p.Prime ∧ Nat.Coprime p Q)).card : ℝ) ≤
        (((Finset.Ioc (U t) (V t)).filter Nat.Prime).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hdiff_nat : ((Finset.Ioc (U t) (V t)).filter Nat.Prime).card -
        ((Finset.Ioc (U t) (V t)).filter (fun p => p.Prime ∧ Nat.Coprime p Q)).card ≤ Q.primeFactors.card := by
      rw [← Finset.card_sdiff_of_subset hsub]
      refine Finset.card_le_card fun p hp => ?_
      rcases Finset.mem_sdiff.mp hp with ⟨h1, h2⟩
      rcases Finset.mem_filter.mp h1 with ⟨hI, hpp⟩
      have hnc : ¬ Nat.Coprime p Q := fun hc => h2 (Finset.mem_filter.mpr ⟨hI, hpp, hc⟩)
      have hdvd : p ∣ Q := by
        by_contra hnd; exact hnc (hpp.coprime_iff_not_dvd.mpr hnd)
      exact Nat.mem_primeFactors.mpr ⟨hpp, hdvd, by omega⟩
    have hcast : (((Finset.Ioc (U t) (V t)).filter Nat.Prime).card : ℝ) -
        (((Finset.Ioc (U t) (V t)).filter (fun p => p.Prime ∧ Nat.Coprime p Q)).card : ℝ) =
        ((((Finset.Ioc (U t) (V t)).filter Nat.Prime).card -
          ((Finset.Ioc (U t) (V t)).filter (fun p => p.Prime ∧ Nat.Coprime p Q)).card : ℕ) : ℝ) :=
      (Nat.cast_sub (Finset.card_le_card hsub)).symm
    rw [hcast]; exact_mod_cast hdiff_nat
  have htri := abs_sub_le
    ((PBox.filter (fun q => (∏ t : Fin r, q t) % Q = A % Q)).card : ℝ)
    ((1 / (Q.totient : ℝ)) * ∏ t : Fin r,
      (((Finset.Ioc (U t) (V t)).filter (fun p => p.Prime ∧ Nat.Coprime p Q)).card : ℝ))
    ((1 / (Q.totient : ℝ)) * ∏ t : Fin r, (((Finset.Ioc (U t) (V t)).filter Nat.Prime).card : ℝ))
  linarith

end Merikoski4
