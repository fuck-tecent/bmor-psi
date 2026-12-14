import Mathlib
import Conjectures.Goldbach.Ogp07CancellationBoth.MrtMinorArcB

namespace Conjectures.Goldbach.Ogp07.Mrt

open Finset Real Complex
open scoped Classical BigOperators
open AnalyticNumberTheory.PrimeDistribution
open Conjectures.Goldbach.AnalyticLargeSieve_aux

noncomputable section

/-! ## Section 3: Helper Lemmas for Montgomery–Vaughan Minor-Arc Theorem -/

/-- Prime-indexed coprime term appearing after peeling prime-power/divisible contributions from
`∑_{d=1}^M Λ(d) ∑_{m=1}^{M/d} f(d m) Ex(α d m)`. -/
private def mvTermP (M : ℕ) (f : ℕ → ℂ) (α : ℝ) (p : ℕ) : ℂ :=
  ((Real.log (p : ℝ) : ℝ) : ℂ) * f p *
    ∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m), f m * Ex (α * ((p * m : ℕ) : ℝ))

/-- Peeling error: replacing `∑_{d=1}^M Λ(d) ∑_{m=1}^{M/d} f(d m) Ex(α d m)` by
`∑_{p ∈ [2,M] prime} mvTermP M f α p` costs at most `40 * M`. -/
private lemma mv_prime_err_bound {M : ℕ} (hM : 2 ≤ M) {f : ℕ → ℂ} (hf : IsMultBdd f) (α : ℝ) :
    ‖(∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 (M / d), f (d * m) * Ex (α * ((d * m : ℕ) : ℝ))) -
      (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, mvTermP M f α p)‖ ≤ 40 * (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) Nat.Prime]
  have hI12 : (Finset.Icc 1 M).filter Nat.Prime = (Finset.Icc 2 M).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨hp.two_le, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩
  rw [hI12]
  have hnonprime : ‖∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d.Prime),
      ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 (M / d), f (d * m) * Ex (α * ((d * m : ℕ) : ℝ))‖ ≤ 36 * (M : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d.Prime),
        ‖((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 (M / d), f (d * m) * Ex (α * ((d * m : ℕ) : ℝ))‖ ≤
        (M : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hm_bd : ‖∑ m ∈ Finset.Icc 1 (M / d), f (d * m) * Ex (α * ((d * m : ℕ) : ℝ))‖ ≤ (M : ℝ) / (d : ℝ) := by
        calc
          _ ≤ ∑ m ∈ Finset.Icc 1 (M / d), ‖f (d * m) * Ex (α * ((d * m : ℕ) : ℝ))‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Icc 1 (M / d), (1 : ℝ) := Finset.sum_le_sum fun m hm => by
                rw [norm_mul, norm_Ex, mul_one]
                exact hf.1 (d * m) (Nat.mul_pos hd1 (Finset.mem_Icc.mp hm).1)
          _ = ((M / d : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp
          _ ≤ (M : ℝ) / (d : ℝ) := Nat.cast_div_le
      calc
        ArithmeticFunction.vonMangoldt d * _ ≤ ArithmeticFunction.vonMangoldt d * ((M : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hm_bd ArithmeticFunction.vonMangoldt_nonneg
        _ = (M : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_not_prime_vonMangoldt_div_le_const M) hM_pos.le).trans_eq (by ring)
  have hprime_diff : ‖(∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
      ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 (M / p), f (p * m) * Ex (α * ((p * m : ℕ) : ℝ))) -
      (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, mvTermP M f α p)‖ ≤ 4 * (M : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
        ‖((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) *
            (∑ m ∈ Finset.Icc 1 (M / p), f (p * m) * Ex (α * ((p * m : ℕ) : ℝ))) -
          mvTermP M f α p‖ ≤ (M : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2
      dsimp only [mvTermP]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]
      have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (M / p)) (fun m => p ∣ m)
        (fun m => f (p * m) * Ex (α * ((p * m : ℕ) : ℝ)))).symm
      have hcop_eq : (∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m),
            f (p * m) * Ex (α * ((p * m : ℕ) : ℝ))) =
          f p * ∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m),
            f m * Ex (α * ((p * m : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        obtain ⟨hmI, hnd⟩ := Finset.mem_filter.mp hm
        rw [hf.2 p m hpp.pos (Finset.mem_Icc.mp hmI).1 (hpp.coprime_iff_not_dvd.mpr hnd)]; ring
      rw [hsp, hcop_eq, mul_add, ← mul_assoc, add_sub_cancel_right]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))]
      have hsum_p2 : ‖∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => p ∣ m),
          f (p * m) * Ex (α * ((p * m : ℕ) : ℝ))‖ ≤ (M : ℝ) / ((p : ℝ) ^ 2) := by
        refine (norm_sum_le _ _).trans ?_
        have h1 : (∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => p ∣ m),
            ‖f (p * m) * Ex (α * ((p * m : ℕ) : ℝ))‖) ≤
            (((Finset.Icc 1 (M / p)).filter (fun m => p ∣ m)).card : ℝ) := by
          calc
            _ ≤ ∑ _m ∈ (Finset.Icc 1 (M / p)).filter (fun m => p ∣ m), (1 : ℝ) :=
              Finset.sum_le_sum fun m hm => by
                rw [norm_mul, norm_Ex, mul_one]
                exact hf.1 (p * m) (Nat.mul_pos hpp.pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        refine h1.trans ?_
        have hcard : ((Finset.Icc 1 (M / p)).filter (fun m => p ∣ m)).card ≤ M / (p * p) := by
          have hinj : Set.InjOn (fun m => m / p) (↑((Finset.Icc 1 (M / p)).filter (fun m => p ∣ m)) : Set ℕ) := by
            intro m₁ h1 m₂ h2 heq
            dsimp only at heq
            calc m₁ = p * (m₁ / p) := (Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2).symm
              _ = p * (m₂ / p) := by rw [heq]
              _ = m₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2
          have hsub : ((Finset.Icc 1 (M / p)).filter (fun m => p ∣ m)).image (fun m => m / p) ⊆
              Finset.Icc 1 (M / (p * p)) := by
            intro k hk
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
            obtain ⟨hmI, hpm⟩ := Finset.mem_filter.mp hm
            refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hpm) hpp.pos, ?_⟩
            exact (Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2).trans_eq (Nat.div_div_eq_div_mul M p p)
          calc
            _ = (((Finset.Icc 1 (M / p)).filter (fun m => p ∣ m)).image (fun m => m / p)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 (M / (p * p))).card := Finset.card_le_card hsub
            _ = M / (p * p) := by simp [Nat.card_Icc]
        have hcast : (((Finset.Icc 1 (M / p)).filter (fun m => p ∣ m)).card : ℝ) ≤ ((M / (p * p) : ℕ) : ℝ) := by
          exact_mod_cast hcard
        exact hcast.trans ((Nat.cast_div_le (m := M) (n := p * p) (α := ℝ)).trans_eq (by push_cast; ring))
      calc
        Real.log (p : ℝ) * _ ≤ Real.log (p : ℝ) * ((M : ℝ) / ((p : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_p2 (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
        _ = (M : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hsum_p2 : (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) ^ 2)) ≤ 4 := by
      have hsub : (Finset.Icc 2 M).filter Nat.Prime ⊆ Finset.Ioc 1 M := fun p hp =>
        Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hp).2.one_lt, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
      have h1 : ∀ n ∈ Finset.Ioc 1 M, Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤
          4 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
        intro n hn
        have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hnR)
          rw [Real.log_sqrt hnR.le] at h; linarith
        have hstepA : Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤ 2 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc
            Real.log (n : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ))
              ≤ (2 * Real.sqrt (n : ℝ)) * ((n : ℝ) * Real.sqrt (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hlog_le (by positivity)
            _ = 2 * ((n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by ring
            _ = 2 * (n : ℝ) ^ 2 := by rw [Real.mul_self_sqrt hnR.le]; ring
        have hsub_eq : 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
            1 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
          have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
          have hsm : Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnm1).ne'
          have hsum_ne : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hdiff_sq : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
            have hsq : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
                (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) =
                Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 := by ring
            rw [hsq, Real.sq_sqrt hnR.le, Real.sq_sqrt hnm1.le]
            have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
            linarith
          field_simp [hsn, hsm, hsum_ne]
          linarith
        have hden_le : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤ 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          have hle_s : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n - 1 ≤ n))
          calc
            Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))
              ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ)) := by gcongr
            _ = 2 * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)) := by ring
            _ = 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by rw [Real.mul_self_sqrt hnR.le]
        have hposL : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) := by positivity
        have hdiv1 : 1 / (2 * ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
            1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) := by
          rw [hsub_eq]; exact div_le_div_of_nonneg_left (by norm_num) hposL hden_le
        have hstepB : 2 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
            4 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
          have h4 := mul_le_mul_of_nonneg_left hdiv1 (by norm_num : (0 : ℝ) ≤ 4)
          have heq : 4 * (1 / (2 * ((n : ℝ) * Real.sqrt (n : ℝ)))) = 2 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          linarith
        exact hstepA.trans hstepB
      have htele : ∀ k : ℕ, 1 ≤ k →
          (∑ n ∈ Finset.Ioc 1 k, 4 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ))) =
            4 * (1 - 1 / Real.sqrt (k : ℝ)) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hsp : Finset.Ioc 1 (m + 1) = insert (m + 1) (Finset.Ioc 1 m) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
        have := Real.log_nonneg (by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le : (1 : ℝ) ≤ (n : ℝ))
        positivity).trans ?_
      refine (Finset.sum_le_sum h1).trans ?_
      rw [htele M (by omega)]
      have : 0 ≤ 1 / Real.sqrt (M : ℝ) := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left hsum_p2 hM_pos.le).trans_eq (by ring)
  calc
    ‖(∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
        ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 (M / p), f (p * m) * Ex (α * ((p * m : ℕ) : ℝ))) +
      (∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d.Prime),
        ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 (M / d), f (d * m) * Ex (α * ((d * m : ℕ) : ℝ))) -
      (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, mvTermP M f α p)‖
      = ‖((∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
            ((ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) *
              ∑ m ∈ Finset.Icc 1 (M / p), f (p * m) * Ex (α * ((p * m : ℕ) : ℝ))) -
          (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, mvTermP M f α p)) +
         (∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d.Prime),
            ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) *
              ∑ m ∈ Finset.Icc 1 (M / d), f (d * m) * Ex (α * ((d * m : ℕ) : ℝ)))‖ := by ring_nf
    _ ≤ 4 * (M : ℝ) + 36 * (M : ℝ) := (norm_add_le _ _).trans (add_le_add hprime_diff hnonprime)
    _ = 40 * (M : ℝ) := by ring

/-- Reusable small-prime end bound via Mertens 1:
for any `S ⊆ (Icc 2 B).filter Nat.Prime` (`1 ≤ B`),
`‖∑ p ∈ S, mvTermP M f α p‖ ≤ M * (log B + mertensOneBound)`. -/
private lemma mv_end_lo_bound {M B : ℕ} (hB : 1 ≤ B) {f : ℕ → ℂ}
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (α : ℝ)
    {S : Finset ℕ} (hsub : S ⊆ (Finset.Icc 2 B).filter Nat.Prime) :
    ‖∑ p ∈ S, mvTermP M f α p‖ ≤ (M : ℝ) * (Real.log (B : ℝ) + mertensOneBound) := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ p ∈ S, ‖mvTermP M f α p‖ ≤ (M : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp => by
    have hpp := (Finset.mem_filter.mp (hsub hp)).2
    dsimp only [mvTermP]
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))]
    have hsum_m : ‖∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m),
        f m * Ex (α * ((p * m : ℕ) : ℝ))‖ ≤ (M : ℝ) / (p : ℝ) := by
      calc
        _ ≤ ∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m), ‖f m * Ex (α * ((p * m : ℕ) : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m), (1 : ℝ) :=
            Finset.sum_le_sum fun m hm => by
              rw [norm_mul, norm_Ex, mul_one]; exact hf m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        _ = (((Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((Finset.Icc 1 (M / p)).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ = ((M / p : ℕ) : ℝ) := by rw [Nat.card_Icc]; simp
        _ ≤ (M : ℝ) / (p : ℝ) := Nat.cast_div_le
    calc
      Real.log (p : ℝ) * ‖f p‖ * _ ≤ Real.log (p : ℝ) * 1 * ((M : ℝ) / (p : ℝ)) := by
        gcongr; exact hf p hpp.pos
      _ = (M : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
    have := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le : (1 : ℝ) ≤ (p : ℝ))
    positivity).trans (sum_log_div_primes_le hB)) (Nat.cast_nonneg M)

/-- Reusable large-prime end bound via Chebyshev `ϑ(x) ≤ 2 x` and harmonic sum:
for any `S ⊆ (Icc 2 M).filter Nat.Prime` and `B ≥ 1` with `∀ p ∈ S, M / p ≤ B`,
`‖∑ p ∈ S, mvTermP M f α p‖ ≤ 2 * M * (1 + log B)`. -/
private lemma mv_end_hi_bound {M B : ℕ} (hB : 1 ≤ B) {f : ℕ → ℂ}
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (α : ℝ)
    {S : Finset ℕ} (hsub : S ⊆ (Finset.Icc 2 M).filter Nat.Prime)
    (hMp : ∀ p ∈ S, M / p ≤ B) :
    ‖∑ p ∈ S, mvTermP M f α p‖ ≤ 2 * (M : ℝ) * (1 + Real.log (B : ℝ)) := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : (∑ p ∈ S, ‖mvTermP M f α p‖) ≤ ∑ p ∈ S, Real.log (p : ℝ) * ((M / p : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := (Finset.mem_filter.mp (hsub hp)).2
    dsimp only [mvTermP]
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))]
    have hm_bd : ‖∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m),
        f m * Ex (α * ((p * m : ℕ) : ℝ))‖ ≤ ((M / p : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m), ‖f m * Ex (α * ((p * m : ℕ) : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m), (1 : ℝ) :=
            Finset.sum_le_sum fun m hm => by
              rw [norm_mul, norm_Ex, mul_one]; exact hf m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        _ = (((Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((Finset.Icc 1 (M / p)).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ = ((M / p : ℕ) : ℝ) := by rw [Nat.card_Icc]; simp
    calc
      Real.log (p : ℝ) * ‖f p‖ * _ ≤ Real.log (p : ℝ) * 1 * ((M / p : ℕ) : ℝ) := by
        gcongr; exact hf p hpp.pos
      _ = Real.log (p : ℝ) * ((M / p : ℕ) : ℝ) := by ring
  refine h1.trans ?_
  have hswap : (∑ p ∈ S, Real.log (p : ℝ) * ((M / p : ℕ) : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 B, ∑ p ∈ (Finset.Icc 2 (M / m)).filter Nat.Prime, Real.log (p : ℝ) := by
    have heq_m : ∀ p ∈ S, Real.log (p : ℝ) * ((M / p : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc 1 B, if p * m ≤ M then Real.log (p : ℝ) else 0 := by
      intro p hp
      have hpp := (Finset.mem_filter.mp (hsub hp)).2
      have hMp_le := hMp p hp
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1; congr 1
      have hset : (Finset.Icc 1 B).filter (fun m => p * m ≤ M) = Finset.Icc 1 (M / p) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hm1, _⟩, hpm⟩; exact ⟨hm1, (Nat.le_div_iff_mul_le hpp.pos).mpr (by linarith)⟩
        · rintro ⟨hm1, hmMp⟩
          exact ⟨⟨hm1, hmMp.trans hMp_le⟩, (Nat.mul_le_mul_left p hmMp).trans (Nat.mul_div_le M p)⟩
      rw [hset, Nat.card_Icc]; simp
    rw [Finset.sum_congr rfl heq_m, Finset.sum_comm]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
    intro p hp
    obtain ⟨hpS, hpm⟩ := Finset.mem_filter.mp hp
    have hpp := (Finset.mem_filter.mp (hsub hpS)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le,
      (Nat.le_div_iff_mul_le (Finset.mem_Icc.mp hm).1).mpr hpm⟩, hpp⟩
  refine hswap.trans ?_
  calc
    (∑ m ∈ Finset.Icc 1 B, ∑ p ∈ (Finset.Icc 2 (M / m)).filter Nat.Prime, Real.log (p : ℝ))
      ≤ ∑ m ∈ Finset.Icc 1 B, (2 * ((M / m : ℕ) : ℝ)) := Finset.sum_le_sum fun m _ => sum_log_primes_le (M / m)
    _ ≤ ∑ m ∈ Finset.Icc 1 B, (2 * ((M : ℝ) / (m : ℝ))) := Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)
    _ = 2 * (M : ℝ) * ∑ m ∈ Finset.Icc 1 B, (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ 2 * (M : ℝ) * (1 + Real.log (B : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le hB) (by positivity)

/-- Single interior dyadic block bound in terms of `R'^(-1/8)`. -/
private lemma mv_dyadic_block_rpow_bound {M P q : ℕ} {a : ℤ} {α R' : ℝ} {f : ℕ → ℂ}
    (hM16 : 16 ≤ M) (hlog100 : 100 ≤ Real.log (M : ℝ))
    (hP16 : 16 ≤ P) (hPM : P ≤ M)
    (hP_ge_L4 : (Real.log (M : ℝ)) ^ (4 : ℝ) ≤ (P : ℝ))
    (hP_le_MdivL4 : (P : ℝ) ≤ (M : ℝ) / ((Real.log (M : ℝ)) ^ (4 : ℝ)))
    (hR'16 : 16 ≤ R') (hR'_le_q : R' ≤ (q : ℝ)) (hq_le_MR' : (q : ℝ) ≤ (M : ℝ) / R')
    (hR'_le_log : R' ≤ (Real.log (M : ℝ)) ^ (1 / 10 : ℝ))
    (hcop : Nat.Coprime a.natAbs q) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2))
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) :
    ‖∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, mvTermP M f α p‖ ≤
      60000 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hdy := dyadic_prime_bilinear_bound (M := M) (P := P) (q := q) (a := a) (α := α) (R' := R')
    hM16 hP16 hPM hR'16 hR'_le_q hq_le_MR' hcop happrox hf
  refine hdy.trans ?_
  have hlog_rpow : 1 + Real.log R' ≤ 9 * R' ^ (1 / 8 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < R' ^ (1 / 8 : ℝ) by positivity)
    rw [Real.log_rpow (by linarith)] at h1
    have h2 : (1 : ℝ) ≤ R' ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hR'_inv_ge : (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ R' ^ (-(1 / 8 : ℝ)) := by
    calc
      (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ))
        ≤ (Real.log (M : ℝ)) ^ (-(1 / 80 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = ((Real.log (M : ℝ)) ^ (1 / 10 : ℝ)) ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_mul hlogM_pos.le]; congr 1; norm_num
      _ ≤ R' ^ (-(1 / 8 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by linarith) hR'_le_log (by norm_num)
  have ht0 : 4 * (M : ℝ) / (P : ℝ) ≤ 4 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
    have hL4_ge : (Real.log (M : ℝ)) ^ (1 / 2 : ℝ) ≤ (Real.log (M : ℝ)) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h1 : 1 / (P : ℝ) ≤ (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hlogM_pos.le, one_div]
      exact inv_anti₀ (by positivity) (hL4_ge.trans hP_ge_L4)
    calc
      4 * (M : ℝ) / (P : ℝ) = 4 * (M : ℝ) * (1 / (P : ℝ)) := by ring
      _ ≤ 4 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans hR'_inv_ge) (by positivity)
  have ht1 : Real.sqrt ((1 + Real.log R') ^ 2 / Real.sqrt R') ≤ 9 * R' ^ (-(1 / 8 : ℝ)) := by
    have hsq : (1 + Real.log R') ^ 2 / Real.sqrt R' ≤ (9 * R' ^ (-(1 / 8 : ℝ))) ^ 2 := by
      have hnum : (1 + Real.log R') ^ 2 ≤ (9 * R' ^ (1 / 8 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ R')]) hlog_rpow 2
      calc
        (1 + Real.log R') ^ 2 / Real.sqrt R'
          ≤ (9 * R' ^ (1 / 8 : ℝ)) ^ 2 / Real.sqrt R' := div_le_div_of_nonneg_right hnum (by positivity)
        _ = (9 * R' ^ (-(1 / 8 : ℝ))) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (R' ^ (1 / 8 : ℝ)) 2,
              ← Real.rpow_natCast (R' ^ (-(1 / 8 : ℝ))) 2, ← Real.rpow_mul (by linarith),
              ← Real.rpow_mul (by linarith), mul_div_assoc, ← Real.rpow_sub (by linarith)]
            congr 2; norm_num
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have ht2 : Real.sqrt ((1 + Real.log (M : ℝ)) / (P : ℝ)) ≤ 2 * R' ^ (-(1 / 8 : ℝ)) := by
    have h1 : (1 + Real.log (M : ℝ)) / (P : ℝ) ≤ 2 * (Real.log (M : ℝ)) ^ (-1 : ℝ) := by
      have hnum : 1 + Real.log (M : ℝ) ≤ 2 * Real.log (M : ℝ) := by linarith
      have hL4 : (Real.log (M : ℝ)) ^ (4 : ℝ) = Real.log (M : ℝ) * (Real.log (M : ℝ)) ^ (3 : ℝ) := by
        rw [← Real.rpow_one_add' hlogM_pos.le (by norm_num)]; congr 1; norm_num
      have hL2 : Real.log (M : ℝ) * Real.log (M : ℝ) ≤ (P : ℝ) := by
        have h3 : Real.log (M : ℝ) ≤ (Real.log (M : ℝ)) ^ (3 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one (Real.log (M : ℝ))]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h4 : Real.log (M : ℝ) * Real.log (M : ℝ) ≤ (Real.log (M : ℝ)) ^ (4 : ℝ) := by
          rw [hL4]; exact mul_le_mul_of_nonneg_left h3 hlogM_pos.le
        exact h4.trans hP_ge_L4
      calc
        (1 + Real.log (M : ℝ)) / (P : ℝ)
          ≤ (2 * Real.log (M : ℝ)) / (Real.log (M : ℝ) * Real.log (M : ℝ)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hL2
        _ = 2 * (Real.log (M : ℝ)) ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]; field_simp [hlogM_pos.ne']
    have h2 : Real.sqrt (2 * (Real.log (M : ℝ)) ^ (-1 : ℝ)) ≤ 2 * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((Real.log (M : ℝ)) ^ (-1 : ℝ)),
        ← Real.rpow_mul hlogM_pos.le]
      have hexp : (-1 : ℝ) * (1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
      rw [hexp]
      have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right hrt2 (by positivity)
    exact ((Real.sqrt_le_sqrt h1).trans h2).trans (mul_le_mul_of_nonneg_left hR'_inv_ge (by norm_num))
  have ht3 : Real.sqrt ((P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) / (M : ℝ)) ≤ 2 * R' ^ (-(1 / 8 : ℝ)) := by
    have hR'_log_le : 1 + Real.log R' ≤ 2 * Real.log (M : ℝ) := by
      have hle1 : R' ≤ Real.log (M : ℝ) := hR'_le_log.trans (by
        conv_rhs => rw [← Real.rpow_one (Real.log (M : ℝ))]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      have hle2 : Real.log R' ≤ Real.log (M : ℝ) :=
        (Real.log_le_log (by linarith) hle1).trans (by
          have := Real.log_le_sub_one_of_pos hlogM_pos; linarith)
      linarith
    have h1 : (P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) / (M : ℝ) ≤
        4 * (Real.log (M : ℝ)) ^ (-2 : ℝ) := by
      have hPM_rat : (P : ℝ) / (M : ℝ) ≤ (Real.log (M : ℝ)) ^ (-(4 : ℝ)) := by
        rw [Real.rpow_neg hlogM_pos.le, div_le_iff₀ hM_pos, mul_comm, ← div_eq_mul_inv]
        exact hP_le_MdivL4
      have hprod : (1 + Real.log R') * (1 + Real.log (M : ℝ)) ≤ 4 * (Real.log (M : ℝ)) ^ (2 : ℝ) := by
        have hL2 : (Real.log (M : ℝ)) ^ (2 : ℝ) = Real.log (M : ℝ) * Real.log (M : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
        rw [hL2]
        have h1' : 1 + Real.log (M : ℝ) ≤ 2 * Real.log (M : ℝ) := by linarith
        have : 0 ≤ 1 + Real.log R' := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ R')]
        nlinarith
      calc
        (P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) / (M : ℝ)
          = ((P : ℝ) / (M : ℝ)) * ((1 + Real.log R') * (1 + Real.log (M : ℝ))) := by ring
        _ ≤ (Real.log (M : ℝ)) ^ (-(4 : ℝ)) * (4 * (Real.log (M : ℝ)) ^ (2 : ℝ)) :=
            mul_le_mul hPM_rat hprod
              (mul_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ R')]) (by linarith))
              (by positivity)
        _ = 4 * (Real.log (M : ℝ)) ^ (-2 : ℝ) := by
            rw [mul_left_comm, ← Real.rpow_add hlogM_pos]; congr 2; norm_num
    have h2 : Real.sqrt (4 * (Real.log (M : ℝ)) ^ (-2 : ℝ)) ≤ 2 * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hlogM_pos.le]
      have hexp : (-2 : ℝ) * (1 / 2 : ℝ) = (-1 : ℝ) := by norm_num
      rw [hexp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)
    exact ((Real.sqrt_le_sqrt h1).trans h2).trans (mul_le_mul_of_nonneg_left hR'_inv_ge (by norm_num))
  have hR'inv_nn : 0 ≤ R' ^ (-(1 / 8 : ℝ)) := by positivity
  nlinarith

/-- Interior dyadic blocks `2^(k_lo+1) < p ≤ 2^k_hi` bound via `mv_dyadic_block_rpow_bound`. -/
private lemma mv_mid_in_bound {M P₁ q : ℕ} {a : ℤ} {α R' : ℝ} {f : ℕ → ℂ}
    (hM16 : 16 ≤ M) (hlog100 : 100 ≤ Real.log (M : ℝ))
    (hP1_100 : 100 ≤ P₁) (hP1_lt_P2 : P₁ < M / P₁)
    (hP1_ge : (Real.log (M : ℝ)) ^ (4 : ℝ) + 99 ≤ (P₁ : ℝ))
    (hR'16 : 16 ≤ R') (hR'_le_q : R' ≤ (q : ℝ)) (hq_le_MR' : (q : ℝ) ≤ (M : ℝ) / R')
    (hR'_le_log : R' ≤ (Real.log (M : ℝ)) ^ (1 / 10 : ℝ))
    (hcop : Nat.Coprime a.natAbs q) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2))
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) :
    let P₂ := M / P₁
    let k_lo := Nat.log 2 P₁
    let k_hi := Nat.log 2 P₂
    let Pr_mid_in := (((Finset.Icc 2 M).filter Nat.Prime).filter (fun p => P₁ < p ∧ p ≤ P₂)).filter
      (fun p => 2 ^ (k_lo + 1) < p ∧ p ≤ 2 ^ k_hi)
    ‖∑ p ∈ Pr_mid_in, mvTermP M f α p‖ ≤
      120000 * (M : ℝ) * Real.log (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
  intro P₂ k_lo k_hi Pr_mid_in
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hcov : Pr_mid_in = (Finset.Ico (k_lo + 1) k_hi).biUnion
      (fun k => (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime) := by
    ext p
    simp only [Pr_mid_in, Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_Ico, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨⟨_, _⟩, hpp⟩, _, _⟩, hgt, hle⟩
      let k := Nat.log 2 (p - 1)
      have h2k_le : 2 ^ k ≤ p - 1 := Nat.pow_log_le_self 2 (by have := hpp.two_le; omega)
      have hlt_2k1 : p - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
      have hk_lo1 : k_lo + 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have hk_lt_hi : k < k_hi := by
        by_contra hge; push Not at hge
        have : 2 ^ k_hi ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hge
        omega
      refine ⟨k, ⟨hk_lo1, hk_lt_hi⟩, ⟨by omega, ?_⟩, hpp⟩
      rw [← pow_succ']; omega
    · rintro ⟨k, ⟨hk1, hk2⟩, ⟨hlo, hhi⟩, hpp⟩
      have h2k_ge : 2 ^ (k_lo + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
      have hP1_lt_2k : P₁ < 2 ^ (k_lo + 1) := Nat.lt_pow_succ_log_self (by norm_num) P₁
      have h2k1_le : 2 * 2 ^ k ≤ 2 ^ k_hi := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hk2
      have h2khi_le : 2 ^ k_hi ≤ P₂ := Nat.pow_log_le_self 2 (by omega)
      have hP2_le_M : P₂ ≤ M := Nat.div_le_self M P₁
      exact ⟨⟨⟨⟨hpp.two_le, by omega⟩, hpp⟩, by omega, by omega⟩, by omega, by omega⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico (k_lo + 1) k_hi) : Set ℕ)
      (fun k => (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
    have h1I := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1
    have h2I := Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * 2 ^ k₁ ≤ 2 ^ k₂ := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 * 2 ^ k₂ ≤ 2 ^ k₁ := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hgt
      omega
  rw [hcov, Finset.sum_biUnion hdisj]
  refine (norm_sum_le _ _).trans ?_
  have hblock : ∀ k ∈ Finset.Ico (k_lo + 1) k_hi,
      ‖∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, mvTermP M f α p‖ ≤
        60000 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    set P := 2 ^ k
    have hP_ge_P1 : P₁ ≤ P := by
      have : P₁ < 2 ^ (k_lo + 1) := Nat.lt_pow_succ_log_self (by norm_num) P₁
      have : 2 ^ (k_lo + 1) ≤ P := Nat.pow_le_pow_right (by norm_num) hk1
      omega
    have hP_le_P2 : P ≤ P₂ := (Nat.pow_le_pow_right (by norm_num) hk2.le).trans (Nat.pow_log_le_self 2 (by omega))
    have hP_ge_L4 : (Real.log (M : ℝ)) ^ (4 : ℝ) ≤ (P : ℝ) := by
      have : (P₁ : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge_P1
      linarith [hP1_ge]
    have hP_le_MdivL4 : (P : ℝ) ≤ (M : ℝ) / ((Real.log (M : ℝ)) ^ (4 : ℝ)) := by
      have h1 : (P : ℝ) * (P₁ : ℝ) ≤ (M : ℝ) := by
        have : P * P₁ ≤ M := (Nat.mul_le_mul_right P₁ hP_le_P2).trans (by rw [mul_comm]; exact Nat.mul_div_le M P₁)
        exact_mod_cast this
      rw [le_div_iff₀ (by positivity)]
      calc
        (P : ℝ) * (Real.log (M : ℝ)) ^ (4 : ℝ) ≤ (P : ℝ) * (P₁ : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith [hP1_ge]) (Nat.cast_nonneg _)
        _ ≤ (M : ℝ) := h1
    exact mv_dyadic_block_rpow_bound hM16 hlog100 (by omega)
      (hP_le_P2.trans (Nat.div_le_self M P₁)) hP_ge_L4 hP_le_MdivL4
      hR'16 hR'_le_q hq_le_MR' hR'_le_log hcop happrox hf
  calc
    (∑ k ∈ Finset.Ico (k_lo + 1) k_hi, ‖∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, mvTermP M f α p‖)
      ≤ ∑ _k ∈ Finset.Ico (k_lo + 1) k_hi, (60000 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ))) :=
          Finset.sum_le_sum hblock
    _ = ((Finset.Ico (k_lo + 1) k_hi).card : ℝ) * (60000 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log (M : ℝ)) * (60000 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ))) := by
          have hcard : ((Finset.Ico (k_lo + 1) k_hi).card : ℝ) ≤ 2 * Real.log (M : ℝ) := by
            have h1 : (Finset.Ico (k_lo + 1) k_hi).card ≤ k_hi := by rw [Nat.card_Ico]; omega
            have h2 : (2 : ℝ) ^ k_hi ≤ (M : ℝ) := by
              have : 2 ^ k_hi ≤ M := (Nat.pow_log_le_self 2 (by omega)).trans (Nat.div_le_self M P₁)
              exact_mod_cast this
            have h3 := Real.log_le_log (by positivity) h2
            rw [Real.log_pow] at h3
            have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
            have h4 : (k_hi : ℝ) ≤ 2 * Real.log (M : ℝ) := by nlinarith
            exact (by exact_mod_cast h1 : ((Finset.Ico (k_lo + 1) k_hi).card : ℝ) ≤ (k_hi : ℝ)).trans h4
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 120000 * (M : ℝ) * Real.log (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by ring

/-- Combined prime-sum bound on `(Icc 2 M).filter Nat.Prime` for abstract cutoff `P₁ : ℕ`. -/
private lemma mv_prime_split_bound {M P₁ q : ℕ} {a : ℤ} {α R' : ℝ} {f : ℕ → ℂ}
    (hM16 : 16 ≤ M) (hlog100 : 100 ≤ Real.log (M : ℝ))
    (hmert_le : mertensOneBound + 40 ≤ (Real.log (M : ℝ)) ^ (1 / 2 : ℝ))
    (hP1_100 : 100 ≤ P₁) (hP1_lt_P2 : P₁ < M / P₁)
    (hP1_ge : (Real.log (M : ℝ)) ^ (4 : ℝ) + 99 ≤ (P₁ : ℝ))
    (hlogP1_le : Real.log (P₁ : ℝ) ≤ Real.log (M : ℝ) / (40 * R'))
    (hR'16 : 16 ≤ R') (hR'_le_q : R' ≤ (q : ℝ)) (hq_le_MR' : (q : ℝ) ≤ (M : ℝ) / R')
    (hR'_le_log : R' ≤ (Real.log (M : ℝ)) ^ (1 / 10 : ℝ))
    (hcop : Nat.Coprime a.natAbs q) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2))
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) :
    ‖∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, mvTermP M f α p‖ ≤
      130000 * (M : ℝ) * Real.log (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  let P₂ : ℕ := M / P₁
  let Pr_all := (Finset.Icc 2 M).filter Nat.Prime
  let Pr_lo := Pr_all.filter (fun p => p ≤ P₁)
  let Pr_mid := Pr_all.filter (fun p => P₁ < p ∧ p ≤ P₂)
  let Pr_hi := Pr_all.filter (fun p => P₂ < p)
  have hPr_split : Pr_all = Pr_lo ∪ Pr_mid ∪ Pr_hi := by
    ext p; simp only [Pr_lo, Pr_mid, Pr_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases h1 : p ≤ P₁
      · left; left; exact ⟨h, h1⟩
      · by_cases h2 : p ≤ P₂
        · left; right; exact ⟨h, by omega, h2⟩
        · right; exact ⟨h, by omega⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd_lo_mid : Disjoint Pr_lo Pr_mid := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
  have hd_lm_hi : Disjoint (Pr_lo ∪ Pr_mid) Pr_hi := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hhi := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with ha | hb
    · have := (Finset.mem_filter.mp ha).2; omega
    · have := (Finset.mem_filter.mp hb).2.2; omega
  have hS_eq : (∑ p ∈ Pr_all, mvTermP M f α p) =
      (∑ p ∈ Pr_lo, mvTermP M f α p) + (∑ p ∈ Pr_mid, mvTermP M f α p) + (∑ p ∈ Pr_hi, mvTermP M f α p) := by
    conv_lhs => rw [hPr_split]
    rw [Finset.sum_union hd_lm_hi, Finset.sum_union hd_lo_mid]
  have hEnd1 : ‖∑ p ∈ Pr_lo, mvTermP M f α p‖ ≤ (M : ℝ) * (Real.log (M : ℝ) / (40 * R') + mertensOneBound) := by
    have hsub : Pr_lo ⊆ (Finset.Icc 2 P₁).filter Nat.Prime := fun p hp => by
      obtain ⟨hA, hle⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hA).2.two_le, hle⟩,
        (Finset.mem_filter.mp hA).2⟩
    exact (mv_end_lo_bound (by omega) hf α hsub).trans (mul_le_mul_of_nonneg_left (by linarith) hM_pos.le)
  have hEnd2 : ‖∑ p ∈ Pr_hi, mvTermP M f α p‖ ≤ 2 * (M : ℝ) * (1 + Real.log (M : ℝ) / (40 * R')) := by
    have hMp : ∀ p ∈ Pr_hi, M / p ≤ P₁ := fun p hp => by
      have hp_gt : P₂ < p := (Finset.mem_filter.mp hp).2
      by_contra hgt; push Not at hgt
      have h1 : p * (P₁ + 1) ≤ M := (Nat.mul_le_mul_left p hgt).trans (Nat.mul_div_le M p)
      have hdiv := Nat.div_add_mod M P₁
      have hmod := Nat.mod_lt M (by omega : 0 < P₁)
      change P₁ * P₂ + M % P₁ = M at hdiv
      nlinarith
    exact (mv_end_hi_bound (by omega) hf α (Finset.filter_subset _ _) hMp).trans (by gcongr)
  let k_lo : ℕ := Nat.log 2 P₁
  let k_hi : ℕ := Nat.log 2 P₂
  let Pr_mid_lo := Pr_mid.filter (fun p => p ≤ 2 ^ (k_lo + 1))
  let Pr_mid_hi := Pr_mid.filter (fun p => 2 ^ k_hi < p ∧ ¬ p ≤ 2 ^ (k_lo + 1))
  let Pr_mid_in := Pr_mid.filter (fun p => 2 ^ (k_lo + 1) < p ∧ p ≤ 2 ^ k_hi)
  have hmid_split : Pr_mid = Pr_mid_lo ∪ Pr_mid_in ∪ Pr_mid_hi := by
    ext p; simp only [Pr_mid_lo, Pr_mid_in, Pr_mid_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases h1 : p ≤ 2 ^ (k_lo + 1)
      · left; left; exact ⟨h, h1⟩
      · by_cases h2 : p ≤ 2 ^ k_hi
        · left; right; exact ⟨h, by omega, h2⟩
        · right; exact ⟨h, by omega, h1⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd_m1 : Disjoint Pr_mid_lo Pr_mid_in := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
  have hd_m2 : Disjoint (Pr_mid_lo ∪ Pr_mid_in) Pr_mid_hi := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hhi := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with ha | hb
    · exact hhi.2 (Finset.mem_filter.mp ha).2
    · have := (Finset.mem_filter.mp hb).2.2; omega
  have hMid_eq : (∑ p ∈ Pr_mid, mvTermP M f α p) =
      (∑ p ∈ Pr_mid_lo, mvTermP M f α p) + (∑ p ∈ Pr_mid_in, mvTermP M f α p) +
        (∑ p ∈ Pr_mid_hi, mvTermP M f α p) := by
    conv_lhs => rw [hmid_split]
    rw [Finset.sum_union hd_m2, Finset.sum_union hd_m1]
  have hMid_lo : ‖∑ p ∈ Pr_mid_lo, mvTermP M f α p‖ ≤ (M : ℝ) * (Real.log (M : ℝ) / (40 * R') + 1 + mertensOneBound) := by
    have h2P1 : 2 ^ (k_lo + 1) ≤ 2 * P₁ := by
      rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    have hsub : Pr_mid_lo ⊆ (Finset.Icc 2 (2 * P₁)).filter Nat.Prime := fun p hp => by
      obtain ⟨hA, hle⟩ := Finset.mem_filter.mp hp
      have hpp := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, hle.trans h2P1⟩, hpp⟩
    have hlog2P1 : Real.log ((2 * P₁ : ℕ) : ℝ) ≤ Real.log (P₁ : ℝ) + 1 := by
      push_cast; rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : P₁ ≠ 0))]
      have hlog2 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp 1)
      linarith
    exact (mv_end_lo_bound (by omega) hf α hsub).trans (mul_le_mul_of_nonneg_left (by linarith) hM_pos.le)
  have hMid_hi : ‖∑ p ∈ Pr_mid_hi, mvTermP M f α p‖ ≤ 2 * (M : ℝ) * (3 + Real.log (M : ℝ) / (40 * R')) := by
    have hP2_lt : P₂ < 2 * (2 ^ k_hi) := by
      rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) P₂
    have hMp : ∀ p ∈ Pr_mid_hi, M / p ≤ 3 * P₁ := fun p hp => by
      have hp_gt : 2 ^ k_hi < p := (Finset.mem_filter.mp hp).2.1
      have hP2_big : M < (P₂ + 1) * P₁ := by
        have hdiv := Nat.div_add_mod M P₁
        have hmod := Nat.mod_lt M (by omega : 0 < P₁)
        change P₁ * P₂ + M % P₁ = M at hdiv
        nlinarith
      have h2p : P₂ + 1 ≤ 2 * p := by omega
      have hM_lt : M < (3 * P₁ + 1) * p := by
        have h1 : (P₂ + 1) * P₁ ≤ 2 * p * P₁ := Nat.mul_le_mul_right P₁ h2p
        nlinarith
      by_contra hgt; push Not at hgt
      have : p * (3 * P₁ + 1) ≤ M := (Nat.mul_le_mul_left p hgt).trans (Nat.mul_div_le M p)
      nlinarith
    have hsub : Pr_mid_hi ⊆ Pr_all := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hlog3P1 : Real.log ((3 * P₁ : ℕ) : ℝ) ≤ 2 + Real.log (P₁ : ℝ) := by
      push_cast; rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : P₁ ≠ 0))]
      have hlog3 : Real.log 3 ≤ 2 := by
        have : (3 : ℝ) ≤ Real.exp 2 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
            _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp 2)
      linarith
    exact (mv_end_hi_bound (by omega) hf α hsub hMp).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hMid_in : ‖∑ p ∈ Pr_mid_in, mvTermP M f α p‖ ≤
      120000 * (M : ℝ) * Real.log (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) :=
    mv_mid_in_bound hM16 hlog100 hP1_100 hP1_lt_P2 hP1_ge
      hR'16 hR'_le_q hq_le_MR' hR'_le_log hcop happrox hf
  have hR'_inv_ge : (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ R' ^ (-(1 / 8 : ℝ)) := by
    calc
      (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ))
        ≤ (Real.log (M : ℝ)) ^ (-(1 / 80 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = ((Real.log (M : ℝ)) ^ (1 / 10 : ℝ)) ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_mul hlogM_pos.le]; congr 1; norm_num
      _ ≤ R' ^ (-(1 / 8 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by linarith) hR'_le_log (by norm_num)
  have htri : ‖∑ p ∈ Pr_all, mvTermP M f α p‖ ≤
      ‖∑ p ∈ Pr_lo, mvTermP M f α p‖ + ‖∑ p ∈ Pr_mid_lo, mvTermP M f α p‖ +
      ‖∑ p ∈ Pr_mid_in, mvTermP M f α p‖ + ‖∑ p ∈ Pr_mid_hi, mvTermP M f α p‖ +
      ‖∑ p ∈ Pr_hi, mvTermP M f α p‖ := by
    rw [hS_eq, hMid_eq]
    have h1 := norm_add_le ((∑ p ∈ Pr_lo, mvTermP M f α p) +
        ((∑ p ∈ Pr_mid_lo, mvTermP M f α p) + (∑ p ∈ Pr_mid_in, mvTermP M f α p) +
          (∑ p ∈ Pr_mid_hi, mvTermP M f α p))) (∑ p ∈ Pr_hi, mvTermP M f α p)
    have h2 := norm_add_le (∑ p ∈ Pr_lo, mvTermP M f α p)
        ((∑ p ∈ Pr_mid_lo, mvTermP M f α p) + (∑ p ∈ Pr_mid_in, mvTermP M f α p) +
          (∑ p ∈ Pr_mid_hi, mvTermP M f α p))
    have h3 := norm_add_le ((∑ p ∈ Pr_mid_lo, mvTermP M f α p) + (∑ p ∈ Pr_mid_in, mvTermP M f α p))
        (∑ p ∈ Pr_mid_hi, mvTermP M f α p)
    have h4 := norm_add_le (∑ p ∈ Pr_mid_lo, mvTermP M f α p) (∑ p ∈ Pr_mid_in, mvTermP M f α p)
    linarith
  have hR'_inv : 1 / R' ≤ R' ^ (-(1 / 8 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hmert_rpow : (mertensOneBound + 40) ≤ Real.log (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
    have h2 : (Real.log (M : ℝ)) ^ (1 / 2 : ℝ) = Real.log (M : ℝ) * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' hlogM_pos.le (by norm_num)]; congr 1; norm_num
    exact hmert_le.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left hR'_inv_ge hlogM_pos.le)
  have h1_le : (1 : ℝ) ≤ Real.log (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
    have : (0 : ℝ) ≤ mertensOneBound := mertensOneBound_pos.le
    linarith
  have hdivR : Real.log (M : ℝ) / (40 * R') ≤ Real.log (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
    calc
      Real.log (M : ℝ) / (40 * R') ≤ Real.log (M : ℝ) * (1 / R') := by
        have : 0 ≤ Real.log (M : ℝ) / R' := by positivity
        linarith [show Real.log (M : ℝ) / (40 * R') = (1 / 40) * (Real.log (M : ℝ) / R') by ring,
          show Real.log (M : ℝ) * (1 / R') = Real.log (M : ℝ) / R' by ring]
      _ ≤ Real.log (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hR'_inv hlogM_pos.le
  have hM_nn : 0 ≤ (M : ℝ) := hM_pos.le
  nlinarith [htri, hEnd1, hEnd2, hMid_lo, hMid_hi, hMid_in, hmert_rpow, h1_le, hdivR]

/-! ## Section 4: Main Montgomery–Vaughan Minor-Arc Theorem -/

/-- **Montgomery–Vaughan Minor-Arc Theorem** (`mv_minor_arc_bound`):
For any 1-bounded multiplicative `f : ℕ → ℂ` with `f 1 = 1`, `M ≥ M₀`, `1 ≤ R ≤ q ≤ M / R`,
`Nat.Coprime a.natAbs q`, `|α - a / q| ≤ 1 / q^2`:
  `‖∑ n ∈ Finset.Icc 1 M, f n * Ex (α * n)‖ ≤ C_mv * M * (R^(-1/80) + (Real.log M)^(-1/80))`. -/
theorem mv_minor_arc_bound :
    ∃ C_mv : ℝ, 0 < C_mv ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∀ f : ℕ → ℂ, IsMultBdd f → f 1 = 1 →
        ∀ (α : ℝ) (a : ℤ) (q : ℕ) (R : ℝ),
          1 ≤ R → R ≤ (q : ℝ) → (q : ℝ) ≤ (M : ℝ) / R →
          Nat.Coprime a.natAbs q → |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) →
          ‖∑ n ∈ Finset.Icc 1 M, f n * Ex (α * (n : ℝ))‖ ≤
            (M : ℝ) * C_mv * (R ^ (-(1 / 80 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 80 : ℝ))) := by
  have hev : ∀ᶠ M : ℕ in Filter.atTop,
      1000 ≤ M ∧
      100 ≤ Real.log (M : ℝ) ∧
      mertensOneBound + 40 ≤ (Real.log (M : ℝ)) ^ (1 / 2 : ℝ) ∧
      (Real.log (M : ℝ)) ^ (4 : ℝ) + 100 ≤ Real.exp ((Real.log (M : ℝ)) ^ (9 / 10 : ℝ) / 80) := by
    have hlog_top : Filter.Tendsto (fun M : ℕ => Real.log (M : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ M : ℕ in Filter.atTop, 1000 ≤ M := Filter.eventually_ge_atTop 1000
    have h2 : ∀ᶠ M : ℕ in Filter.atTop, 100 ≤ Real.log (M : ℝ) := hlog_top.eventually_ge_atTop 100
    have h3 : ∀ᶠ M : ℕ in Filter.atTop, mertensOneBound + 40 ≤ (Real.log (M : ℝ)) ^ (1 / 2 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog_top).eventually_ge_atTop _
    have h4 : ∀ᶠ M : ℕ in Filter.atTop,
        (Real.log (M : ℝ)) ^ (4 : ℝ) + 100 ≤ Real.exp ((Real.log (M : ℝ)) ^ (9 / 10 : ℝ) / 80) := by
      have hpow_top : Filter.Tendsto (fun M : ℕ => (Real.log (M : ℝ)) ^ (7 / 5 : ℝ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 5)).comp hlog_top
      filter_upwards [h2, hpow_top.eventually_ge_atTop (2 * 720 * (80 : ℝ) ^ 6)] with M hlog100 hbig
      set L := Real.log (M : ℝ)
      have hL_pos : 0 < L := by linarith
      set u := L ^ (9 / 10 : ℝ) / 80
      have hu_nn : 0 ≤ u := by positivity
      have hexp_ge : u ^ 6 / 720 ≤ Real.exp u := by
        have h := Real.sum_le_exp_of_nonneg hu_nn 7
        have hmem : (6 : ℕ) ∈ Finset.range 7 := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun k => u ^ k / (Nat.factorial k : ℝ))
          (fun k _ => by positivity) hmem
        have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
        rw [hfac] at hle
        exact hle.trans h
      have hu6 : u ^ 6 = L ^ (27 / 5 : ℝ) / (80 : ℝ) ^ 6 := by
        dsimp only [u]; rw [div_pow, ← Real.rpow_natCast (L ^ (9 / 10 : ℝ)) 6, ← Real.rpow_mul hL_pos.le]
        congr 2; norm_num
      have hL54 : L ^ (27 / 5 : ℝ) = L ^ (4 : ℝ) * L ^ (7 / 5 : ℝ) := by
        rw [← Real.rpow_add hL_pos]; congr 1; norm_num
      have hL4_ge : 100 ≤ L ^ (4 : ℝ) := by
        have h1' : (100 : ℝ) ≤ L := hlog100
        have h2' : (1 : ℝ) ≤ L ^ (3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        have h3' : L ^ (4 : ℝ) = L * L ^ (3 : ℝ) := by
          rw [← Real.rpow_one_add' hL_pos.le (by norm_num)]; congr 1; norm_num
        have hmul := mul_le_mul h1' h2' (by norm_num) (by linarith)
        rw [h3']; linarith
      rw [hu6, hL54] at hexp_ge
      have hquot : 2 * L ^ (4 : ℝ) ≤ L ^ (4 : ℝ) * L ^ (7 / 5 : ℝ) / (80 : ℝ) ^ 6 / 720 := by
        rw [div_div, le_div_iff₀ (by positivity)]
        have : L ^ (4 : ℝ) * (2 * (720 * (80 : ℝ) ^ 6)) ≤ L ^ (4 : ℝ) * L ^ (7 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      linarith
    filter_upwards [h1, h2, h3, h4] with M a b c d using ⟨a, b, c, d⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨10 ^ 6, by positivity, M₀, fun M hM f hf _hf1 α a q R hR hq_lo hq_hi hcop happrox => ?_⟩
  obtain ⟨hM1000, hlog100, hmert_le, hexp_big⟩ := hM₀ M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  let R' : ℝ := min R ((Real.log (M : ℝ)) ^ (1 / 10 : ℝ))
  have hR'_ge1 : 1 ≤ R' := le_min hR (Real.one_le_rpow (by linarith) (by norm_num))
  have hR'_rpow_le : R' ^ (-(1 / 8 : ℝ)) ≤ R ^ (-(1 / 80 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 80 : ℝ)) := by
    rcases le_total R ((Real.log (M : ℝ)) ^ (1 / 10 : ℝ)) with hle | hle
    · have hEq : R' = R := min_eq_left hle
      rw [hEq]
      have h1 : R ^ (-(1 / 8 : ℝ)) ≤ R ^ (-(1 / 80 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
      have h2 : 0 ≤ (Real.log (M : ℝ)) ^ (-(1 / 80 : ℝ)) := by positivity
      linarith
    · have hEq : R' = (Real.log (M : ℝ)) ^ (1 / 10 : ℝ) := min_eq_right hle
      rw [hEq, ← Real.rpow_mul hlogM_pos.le]
      have hexp : (1 / 10 : ℝ) * -(1 / 8 : ℝ) = -(1 / 80 : ℝ) := by norm_num
      rw [hexp]
      have h1 : 0 ≤ R ^ (-(1 / 80 : ℝ)) := by positivity
      linarith
  by_cases hR'16 : 16 ≤ R'
  swap
  · push Not at hR'16
    have htriv : ‖∑ n ∈ Finset.Icc 1 M, f n * Ex (α * (n : ℝ))‖ ≤ (M : ℝ) := by
      calc
        _ ≤ ∑ n ∈ Finset.Icc 1 M, ‖f n * Ex (α * (n : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun n hn => by
              rw [norm_mul, norm_Ex, mul_one]; exact hf.1 n (Finset.mem_Icc.mp hn).1
        _ = (M : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp
    have hlow : (16 : ℝ) ^ (-(1 / 8 : ℝ)) ≤ R' ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hR'16.le (by norm_num)
    have h16 : (1 / 10 : ℝ) ≤ (16 : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), one_div,
        inv_le_inv₀ (by norm_num) (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 16) _)]
      have h2 : (16 : ℝ) ≤ (10 : ℝ) ^ (8 : ℝ) := by norm_num
      have h3 := Real.rpow_le_rpow (by norm_num) h2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_mul (by norm_num)] at h3; norm_num at h3; exact h3
    calc
      ‖∑ n ∈ Finset.Icc 1 M, f n * Ex (α * (n : ℝ))‖ ≤ (M : ℝ) := htriv
      _ ≤ (M : ℝ) * (10 ^ 6 : ℝ) * (1 / 10 : ℝ) := by nlinarith
      _ ≤ (M : ℝ) * (10 ^ 6 : ℝ) * (R' ^ (-(1 / 8 : ℝ))) := by gcongr; linarith
      _ ≤ (M : ℝ) * (10 ^ 6 : ℝ) * (R ^ (-(1 / 80 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 80 : ℝ))) := by gcongr
  have hR'_le_q : R' ≤ (q : ℝ) := (min_le_left _ _).trans hq_lo
  have hq_le_MR' : (q : ℝ) ≤ (M : ℝ) / R' :=
    hq_hi.trans (div_le_div_of_nonneg_left hM_pos.le (by linarith) (min_le_left _ _))
  have hR'_le_log : R' ≤ (Real.log (M : ℝ)) ^ (1 / 10 : ℝ) := min_le_right _ _
  have hstep1 := norm_sub_log_weighted_le (M := M) (by omega)
    (g := fun n => f n * Ex (α * (n : ℝ))) (fun n hn => by rw [norm_mul, norm_Ex, mul_one]; exact hf.1 n hn)
  rw [sum_log_mul_eq_sum_vonMangoldt] at hstep1
  have hprime_err := mv_prime_err_bound (by omega : 2 ≤ M) hf α
  let P₁ : ℕ := ⌊Real.exp (Real.log (M : ℝ) / (40 * R'))⌋₊
  have hP1_ge : (Real.log (M : ℝ)) ^ (4 : ℝ) + 99 ≤ (P₁ : ℝ) := by
    have hexp_ge : Real.exp ((Real.log (M : ℝ)) ^ (9 / 10 : ℝ) / 80) ≤ Real.exp (Real.log (M : ℝ) / (40 * R')) := by
      apply Real.exp_le_exp.mpr
      have hdiv : (Real.log (M : ℝ)) ^ (9 / 10 : ℝ) / 40 ≤ Real.log (M : ℝ) / (40 * R') := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have h1 : (Real.log (M : ℝ)) ^ (9 / 10 : ℝ) * R' ≤
            (Real.log (M : ℝ)) ^ (9 / 10 : ℝ) * (Real.log (M : ℝ)) ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left hR'_le_log (by positivity)
        rw [← Real.rpow_add hlogM_pos, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, Real.rpow_one] at h1
        linarith
      have : 0 ≤ (Real.log (M : ℝ)) ^ (9 / 10 : ℝ) := by positivity
      linarith
    have hfl := Nat.lt_floor_add_one (Real.exp (Real.log (M : ℝ) / (40 * R')))
    change Real.exp (Real.log (M : ℝ) / (40 * R')) < (P₁ : ℝ) + 1 at hfl
    linarith [hexp_big, hexp_ge, hfl]
  have hP1_100 : 100 ≤ P₁ := by
    have h1 : (100 : ℝ) ≤ (P₁ : ℝ) := by
      have : (1 : ℝ) ≤ (Real.log (M : ℝ)) ^ (4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    exact_mod_cast h1
  have hlogP1_le : Real.log (P₁ : ℝ) ≤ Real.log (M : ℝ) / (40 * R') := by
    have h1 : (P₁ : ℝ) ≤ Real.exp (Real.log (M : ℝ) / (40 * R')) := Nat.floor_le (Real.exp_pos _).le
    exact (Real.log_le_log (by exact_mod_cast (by omega : 0 < P₁)) h1).trans_eq (Real.log_exp _)
  have hP1_sq_le_M : (P₁ : ℝ) ^ 2 ≤ (M : ℝ) / 4 := by
    have h1 : (P₁ : ℝ) ^ 2 ≤ Real.exp (Real.log (M : ℝ) / (20 * R')) := by
      have hle : (P₁ : ℝ) ≤ Real.exp (Real.log (M : ℝ) / (40 * R')) := Nat.floor_le (Real.exp_pos _).le
      calc
        (P₁ : ℝ) ^ 2 ≤ (Real.exp (Real.log (M : ℝ) / (40 * R'))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
        _ = Real.exp (2 * (Real.log (M : ℝ) / (40 * R'))) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ = Real.exp (Real.log (M : ℝ) / (20 * R')) := by congr 1; ring
    refine h1.trans ?_
    have h2 : Real.log (M : ℝ) / (20 * R') ≤ Real.log (M : ℝ) - Real.log 4 := by
      have hlog4 : Real.log 4 ≤ 2 := by
        have : (4 : ℝ) ≤ Real.exp 2 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) this 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp 2)
      have hdiv_le : Real.log (M : ℝ) / (20 * R') ≤ Real.log (M : ℝ) / 2 :=
        div_le_div_of_nonneg_left hlogM_pos.le (by norm_num) (by linarith)
      linarith
    have h3 : Real.exp (Real.log (M : ℝ) - Real.log 4) = (M : ℝ) / 4 := by
      rw [Real.exp_sub, Real.exp_log hM_pos, Real.exp_log (by norm_num)]
    exact (Real.exp_le_exp.mpr h2).trans_eq h3
  let P₂ : ℕ := M / P₁
  have hP1_lt_P2 : P₁ < P₂ := by
    have h1 : P₁ * (P₁ + 1) ≤ M := by
      have hR' : (P₁ : ℝ) * ((P₁ : ℝ) + 1) ≤ (M : ℝ) := by
        have hP1R : (100 : ℝ) ≤ (P₁ : ℝ) := by exact_mod_cast hP1_100
        nlinarith [hP1_sq_le_M]
      exact_mod_cast (by push_cast; exact hR' : ((P₁ * (P₁ + 1) : ℕ) : ℝ) ≤ (M : ℝ))
    exact Nat.succ_le_iff.mp ((Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith))
  let Pr_all := (Finset.Icc 2 M).filter Nat.Prime
  have hR'_inv_ge : (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ R' ^ (-(1 / 8 : ℝ)) := by
    calc
      (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ))
        ≤ (Real.log (M : ℝ)) ^ (-(1 / 80 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = ((Real.log (M : ℝ)) ^ (1 / 10 : ℝ)) ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_mul hlogM_pos.le]; congr 1; norm_num
      _ ≤ R' ^ (-(1 / 8 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by linarith) hR'_le_log (by norm_num)
  have hS_prime_cop : ‖∑ p ∈ Pr_all, mvTermP M f α p‖ ≤
      130000 * (M : ℝ) * Real.log (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) :=
    mv_prime_split_bound (by omega) hlog100 hmert_le hP1_100 hP1_lt_P2 hP1_ge hlogP1_le
      hR'16 hR'_le_q hq_le_MR' hR'_le_log hcop happrox hf.1
  have hlog_inv_comb :
      ‖(((Real.log (M : ℝ))⁻¹ : ℝ) : ℂ) * ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 (M / d), f (d * m) * Ex (α * ((d * m : ℕ) : ℝ))‖ ≤
      131000 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hlogM_pos.le)]
    have hsum_norm : ‖∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 (M / d), f (d * m) * Ex (α * ((d * m : ℕ) : ℝ))‖ ≤
        40 * (M : ℝ) + 130000 * (M : ℝ) * Real.log (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
      have htri := norm_add_le ((∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 (M / d), f (d * m) * Ex (α * ((d * m : ℕ) : ℝ))) -
          (∑ p ∈ Pr_all, mvTermP M f α p)) (∑ p ∈ Pr_all, mvTermP M f α p)
      rw [sub_add_cancel] at htri; linarith
    have h40_le : 40 * (M : ℝ) ≤ 1000 * (M : ℝ) * Real.log (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
      have h2 : (1 : ℝ) ≤ Real.log (M : ℝ) * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_one_add' hlogM_pos.le (by norm_num), show (1 : ℝ) + -(1 / 2) = 1 / 2 by norm_num]
        exact Real.one_le_rpow (by linarith) (by norm_num)
      have h3 : (1 : ℝ) ≤ Real.log (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) :=
        h2.trans (mul_le_mul_of_nonneg_left hR'_inv_ge hlogM_pos.le)
      nlinarith
    calc
      (Real.log (M : ℝ))⁻¹ * _
        ≤ (Real.log (M : ℝ))⁻¹ * (131000 * (M : ℝ) * Real.log (M : ℝ) * R' ^ (-(1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hlogM_pos.le)
      _ = 131000 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by field_simp [hlogM_pos.ne']
  have herr_step1 : 2 * (M : ℝ) * (1 + Real.log (Real.log (M : ℝ))) / Real.log (M : ℝ) ≤
      10 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
    have hloglog : 1 + Real.log (Real.log (M : ℝ)) ≤ 2 * (Real.log (M : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (Real.log (M : ℝ)) ^ (1 / 2 : ℝ) by positivity)
      rw [Real.log_rpow hlogM_pos] at h1
      have h2 : (1 : ℝ) ≤ (Real.log (M : ℝ)) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    have h1 : (1 + Real.log (Real.log (M : ℝ))) / Real.log (M : ℝ) ≤ 2 * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      calc
        (1 + Real.log (Real.log (M : ℝ))) / Real.log (M : ℝ)
          ≤ (2 * (Real.log (M : ℝ)) ^ (1 / 2 : ℝ)) / Real.log (M : ℝ) :=
            div_le_div_of_nonneg_right hloglog hlogM_pos.le
        _ = 2 * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) := by
            rw [mul_div_assoc, ← Real.rpow_sub_one hlogM_pos.ne']; congr 2; norm_num
    calc
      2 * (M : ℝ) * (1 + Real.log (Real.log (M : ℝ))) / Real.log (M : ℝ)
        = 2 * (M : ℝ) * ((1 + Real.log (Real.log (M : ℝ))) / Real.log (M : ℝ)) := by ring
      _ ≤ 2 * (M : ℝ) * (2 * R' ^ (-(1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hR'_inv_ge (by norm_num))) (by positivity)
      _ ≤ 10 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
          have hnn : 0 ≤ (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by positivity
          linarith [show 2 * (M : ℝ) * (2 * R' ^ (-(1 / 8 : ℝ))) = 4 * ((M : ℝ) * R' ^ (-(1 / 8 : ℝ))) by ring,
            show 10 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) = 10 * ((M : ℝ) * R' ^ (-(1 / 8 : ℝ))) by ring]
  have hfinal_tri : ‖∑ n ∈ Finset.Icc 1 M, f n * Ex (α * (n : ℝ))‖ ≤
      131010 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
    have htri := norm_add_le
      ((∑ n ∈ Finset.Icc 1 M, f n * Ex (α * (n : ℝ))) -
        (((Real.log (M : ℝ))⁻¹ : ℝ) : ℂ) * ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 (M / d), f (d * m) * Ex (α * ((d * m : ℕ) : ℝ)))
      ((((Real.log (M : ℝ))⁻¹ : ℝ) : ℂ) * ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 (M / d), f (d * m) * Ex (α * ((d * m : ℕ) : ℝ)))
    rw [sub_add_cancel] at htri
    linarith [htri, hstep1, herr_step1, hlog_inv_comb]
  calc
    ‖∑ n ∈ Finset.Icc 1 M, f n * Ex (α * (n : ℝ))‖
      ≤ 131010 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := hfinal_tri
    _ ≤ (M : ℝ) * (10 ^ 6 : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by
        have hnn : 0 ≤ (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) := by positivity
        linarith [show 131010 * (M : ℝ) * R' ^ (-(1 / 8 : ℝ)) = 131010 * ((M : ℝ) * R' ^ (-(1 / 8 : ℝ))) by ring,
          show (M : ℝ) * (10 ^ 6 : ℝ) * R' ^ (-(1 / 8 : ℝ)) = 10 ^ 6 * ((M : ℝ) * R' ^ (-(1 / 8 : ℝ))) by ring]
    _ ≤ (M : ℝ) * (10 ^ 6 : ℝ) * (R ^ (-(1 / 80 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 80 : ℝ))) := by gcongr

end
end Conjectures.Goldbach.Ogp07.Mrt
