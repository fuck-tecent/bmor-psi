import Mathlib
import Conjectures.Goldbach.Ogp07CancellationBoth.MrtMinorArc

namespace Conjectures.Goldbach.Ogp07.Mrt

open Finset Real Complex
open scoped Classical BigOperators
open AnalyticNumberTheory.PrimeDistribution
open Conjectures.Goldbach.AnalyticLargeSieve_aux

noncomputable section

/-!
# MrtMinorArcB: Dyadic Bilinear Prime Sum & Montgomery–Vaughan Minor-Arc Theorem

Combines `MrtSieve.shifted_prime_pairs_le` and `MrtMinorArc.sum_weighted_geomCap_le` to prove:
1. `dyadic_prime_bilinear_bound`: Cauchy–Schwarz in `m ≤ M / P` on each dyadic block `p ∈ (P, 2 P]`
   cancelling `(log P)^2` against the shifted prime-pair upper bound.
2. `log_weight_prime_decomp`: exact reduction of `∑_{n=1}^M f n * Ex (α n)` via `(log n) / (log M)`
   and `log n = ∑_{d ∣ n} Λ(d)` into `p ≤ P₁`, `m < P₁`, and dyadic middle blocks `P ∈ [P₁/2, M/P₁]`.
3. `mv_minor_arc_bound`: full Montgomery–Vaughan minor-arc bound for 1-bounded multiplicative `f`:
     `‖∑ n ∈ Finset.Icc 1 M, f n * Ex (α n)‖ ≤ C_mv * M * (R^(-1/80) + (Real.log M)^(-1/80))`
   whenever `1 ≤ R ≤ q ≤ M / R`, `Nat.Coprime a.natAbs q`, `|α - a / q| ≤ 1 / q^2`.
-/

/-- Local definition of 1-bounded multiplicative functions (matches `L1Interface.IsBoundedMult`). -/
def IsMultBdd (f : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b

/-! ## Section 1: Dyadic Bilinear Prime-Integer Exponential Sum Bound -/

/-- Helper 1 for `dyadic_prime_bilinear_bound`: expand `∑_m ‖∑_p ...‖^2` into `geomCap` pairs. -/
private lemma dyadic_prime_bilinear_expand {M P : ℕ} {α : ℝ} (_hM : 16 ≤ M) (hP : 16 ≤ P)
    {f : ℕ → ℂ} (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) :
    let Pr := (Finset.Ioc P (2 * P)).filter Nat.Prime
    (∑ m ∈ Finset.Icc 1 (M / P),
      ‖∑ p ∈ Pr.filter (fun p => p * m ≤ M),
        ((Real.log (p : ℝ) : ℝ) : ℂ) * f p * Ex (α * ((p * m : ℕ) : ℝ))‖ ^ 2) ≤
    ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr,
      Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) := by
  intro Pr
  have hnorm_sq : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (z * star z).re := fun z => by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum_eq :
      (∑ m ∈ Finset.Icc 1 (M / P),
        ‖∑ p ∈ Pr.filter (fun p => p * m ≤ M),
          ((Real.log (p : ℝ) : ℝ) : ℂ) * f p * Ex (α * ((p * m : ℕ) : ℝ))‖ ^ 2) =
      (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr,
        ((Real.log (p₁ : ℝ) : ℝ) : ℂ) * f p₁ * (((Real.log (p₂ : ℝ) : ℝ) : ℂ) * star (f p₂)) *
        ∑ m ∈ Finset.Icc 1 (min (M / p₁) (M / p₂)),
          Ex ((α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) * (m : ℝ))).re := by
    simp_rw [hnorm_sq, ← Complex.re_sum]
    congr 1
    have hinner : ∀ m ∈ Finset.Icc 1 (M / P),
        (∑ p ∈ Pr.filter (fun p => p * m ≤ M), ((Real.log (p : ℝ) : ℝ) : ℂ) * f p * Ex (α * ((p * m : ℕ) : ℝ))) *
        star (∑ p ∈ Pr.filter (fun p => p * m ≤ M), ((Real.log (p : ℝ) : ℝ) : ℂ) * f p * Ex (α * ((p * m : ℕ) : ℝ))) =
        ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr,
          if p₁ * m ≤ M ∧ p₂ * m ≤ M then
            ((Real.log (p₁ : ℝ) : ℝ) : ℂ) * f p₁ * (((Real.log (p₂ : ℝ) : ℝ) : ℂ) * star (f p₂)) *
              Ex ((α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) * (m : ℝ))
          else 0 := by
      intro m _
      rw [star_sum, Finset.sum_mul_sum]
      simp_rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      by_cases h1 : p₁ * m ≤ M
      · simp only [h1, ↓reduceIte, true_and]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        by_cases h2 : p₂ * m ≤ M
        · simp only [h2, ↓reduceIte]
          rw [Complex.star_def, map_mul, map_mul, Complex.conj_ofReal]
          have hconjEx : (starRingEnd ℂ) (Ex (α * ((p₂ * m : ℕ) : ℝ))) = Ex (-(α * ((p₂ * m : ℕ) : ℝ))) := by
            unfold Ex; rw [← Complex.exp_conj]; congr 1
            simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
            push_cast; ring
          rw [hconjEx]
          have hEx_comb : Ex (α * ((p₁ * m : ℕ) : ℝ)) * Ex (-(α * ((p₂ * m : ℕ) : ℝ))) =
              Ex ((α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) * (m : ℝ)) := by
            rw [← Ex_add]; congr 1; push_cast; ring
          calc
            ((Real.log (p₁ : ℝ) : ℝ) : ℂ) * f p₁ * Ex (α * ((p₁ * m : ℕ) : ℝ)) *
                (((Real.log (p₂ : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ) (f p₂) * Ex (-(α * ((p₂ * m : ℕ) : ℝ))))
              = ((Real.log (p₁ : ℝ) : ℝ) : ℂ) * f p₁ * (((Real.log (p₂ : ℝ) : ℝ) : ℂ) * star (f p₂)) *
                  (Ex (α * ((p₁ * m : ℕ) : ℝ)) * Ex (-(α * ((p₂ * m : ℕ) : ℝ)))) := by
                  rw [← Complex.star_def]; ring
            _ = _ := by rw [hEx_comb, Complex.star_def]
        · simp only [h2, ↓reduceIte]
      · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    have hp1I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
    have hp2I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨hm1, _⟩, h1, h2⟩
      exact ⟨hm1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith),
        (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩
    · rintro ⟨hm1, h1, h2⟩
      have hm1' : p₁ * m ≤ M := (Nat.mul_le_mul_left p₁ h1).trans (Nat.mul_div_le M p₁)
      have hm2' : p₂ * m ≤ M := (Nat.mul_le_mul_left p₂ h2).trans (Nat.mul_div_le M p₂)
      exact ⟨⟨hm1, (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)⟩, hm1', hm2'⟩
  rw [hsum_eq]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ hp₁ => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₂ hp₂ => ?_)
  have hpp1 := (Finset.mem_filter.mp hp₁).2
  have hpp2 := (Finset.mem_filter.mp hp₂).2
  have hp1I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
  have hlog1_nn : 0 ≤ Real.log (p₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hpp1.one_lt.le)
  have hlog2_nn : 0 ≤ Real.log (p₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hpp2.one_lt.le)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hlog1_nn, Real.norm_of_nonneg hlog2_nn]
  have hmin_le : ((min (M / p₁) (M / p₂) : ℕ) : ℝ) ≤ (M : ℝ) / (P : ℝ) := by
    have hle : min (M / p₁) (M / p₂) ≤ M / P := (min_le_left _ _).trans (Nat.div_le_div_left hp1I.1.le (by omega))
    exact (by exact_mod_cast hle : ((min (M / p₁) (M / p₂) : ℕ) : ℝ) ≤ ((M / P : ℕ) : ℝ)).trans Nat.cast_div_le
  have hsum_m : ‖∑ m ∈ Finset.Icc 1 (min (M / p₁) (M / p₂)),
        Ex ((α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) * (m : ℝ))‖ ≤
      geomCap ((M : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) :=
    (norm_sum_Ex_Icc_le _ _).trans (geomCap_mono_M hmin_le _)
  have hf1 : ‖f p₁‖ ≤ 1 := hf p₁ hpp1.pos
  have hf2 : ‖f p₂‖ ≤ 1 := hf p₂ hpp2.pos
  calc
    Real.log (p₁ : ℝ) * ‖f p₁‖ * (Real.log (p₂ : ℝ) * ‖f p₂‖) *
        ‖∑ m ∈ Finset.Icc 1 (min (M / p₁) (M / p₂)), Ex ((α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) * (m : ℝ))‖
      ≤ Real.log (p₁ : ℝ) * 1 * (Real.log (p₂ : ℝ) * 1) *
          geomCap ((M : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ)) := by gcongr
    _ = _ := by ring

/-- Helper 2 for `dyadic_prime_bilinear_bound`: diagonal + shifted prime-pair off-diagonal bound. -/
private lemma dyadic_prime_bilinear_diag_off {M P : ℕ} {α : ℝ}
    (hM : 16 ≤ M) (hP : 16 ≤ P) (hPM : P ≤ M) :
    let Pr := (Finset.Ioc P (2 * P)).filter Nat.Prime
    (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr,
      Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ))) ≤
    4 * (M : ℝ) * (1 + Real.log (M : ℝ)) +
    1600 * (P : ℝ) * ∑ h ∈ Finset.Icc 1 P, ((h : ℝ) / (Nat.totient h : ℝ)) * geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ)) := by
  intro Pr
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hMcap_pos : 0 < (M : ℝ) / (P : ℝ) := div_pos hM_pos hP_pos
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hdecomp :
      (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr,
        Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ))) =
      (∑ p ∈ Pr, Real.log (p : ℝ) ^ 2 * geomCap ((M : ℝ) / (P : ℝ)) 0) +
      2 * ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (fun p₂ => p₁ < p₂),
        Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₂ - p₁ : ℕ) : ℝ)) := by
    have htri : ∀ p₁ ∈ Pr,
        (∑ p₂ ∈ Pr, Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ))) =
        Real.log (p₁ : ℝ) ^ 2 * geomCap ((M : ℝ) / (P : ℝ)) 0 +
        (∑ p₂ ∈ Pr.filter (fun p₂ => p₁ < p₂),
          Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₂ - p₁ : ℕ) : ℝ))) +
        (∑ p₂ ∈ Pr.filter (fun p₂ => p₂ < p₁),
          Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₁ - p₂ : ℕ) : ℝ))) := by
      intro p₁ hp₁
      have hsp : Pr = insert p₁ (Pr.filter (fun p₂ => p₁ < p₂) ∪ Pr.filter (fun p₂ => p₂ < p₁)) := by
        ext p₂; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro h; rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
          · right; left; exact ⟨h, hlt⟩
          · left; rfl
          · right; right; exact ⟨h, hgt⟩
        · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩) <;> assumption
      have hnot : p₁ ∉ Pr.filter (fun p₂ => p₁ < p₂) ∪ Pr.filter (fun p₂ => p₂ < p₁) := by simp
      have hdisj : Disjoint (Pr.filter (fun p₂ => p₁ < p₂)) (Pr.filter (fun p₂ => p₂ < p₁)) := by
        rw [Finset.disjoint_left]; intro p₂ h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      conv_lhs => rw [hsp]
      rw [Finset.sum_insert hnot, Finset.sum_union hdisj]
      have h0 : Real.log (p₁ : ℝ) * Real.log (p₁ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₁ : ℤ) : ℤ) : ℝ)) =
          Real.log (p₁ : ℝ) ^ 2 * geomCap ((M : ℝ) / (P : ℝ)) 0 := by simp [sq]
      have hlt_eq : (∑ p₂ ∈ Pr.filter (fun p₂ => p₁ < p₂),
            Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ))) =
          ∑ p₂ ∈ Pr.filter (fun p₂ => p₁ < p₂),
            Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₂ - p₁ : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
        have hlt : p₁ < p₂ := (Finset.mem_filter.mp hp₂).2
        have heq_arg : α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) = -(α * ((p₂ - p₁ : ℕ) : ℝ)) := by
          rw [Nat.cast_sub hlt.le]; push_cast; ring
        rw [heq_arg, geomCap_neg]
      have hgt_eq : (∑ p₂ ∈ Pr.filter (fun p₂ => p₂ < p₁),
            Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ))) =
          ∑ p₂ ∈ Pr.filter (fun p₂ => p₂ < p₁),
            Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₁ - p₂ : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
        have hgt : p₂ < p₁ := (Finset.mem_filter.mp hp₂).2
        have heq_arg : α * (((p₁ : ℤ) - (p₂ : ℤ) : ℤ) : ℝ) = α * ((p₁ - p₂ : ℕ) : ℝ) := by
          rw [Nat.cast_sub hgt.le]; push_cast; ring
        rw [heq_arg]
      rw [h0, hlt_eq, hgt_eq]; ring
    rw [Finset.sum_congr rfl htri, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsym : (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (fun p₂ => p₂ < p₁),
          Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₁ - p₂ : ℕ) : ℝ))) =
        ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (fun p₂ => p₁ < p₂),
          Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₂ - p₁ : ℕ) : ℝ)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
      split_ifs <;> ring
    rw [hsym]; ring
  rw [hdecomp]
  have hdiag : (∑ p ∈ Pr, Real.log (p : ℝ) ^ 2 * geomCap ((M : ℝ) / (P : ℝ)) 0) ≤
      4 * (M : ℝ) * (1 + Real.log (M : ℝ)) := by
    have hsub : Pr ⊆ (Finset.Icc 2 (2 * P)).filter Nat.Prime := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.two_le,
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩, (Finset.mem_filter.mp hp).2⟩
    have hcheb : (∑ p ∈ Pr, Real.log (p : ℝ)) ≤ 4 * (P : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)).trans ?_
      have := sum_log_primes_le (2 * P); push_cast at this; linarith
    have hlog2P : Real.log ((2 * P : ℕ) : ℝ) ≤ 1 + Real.log (M : ℝ) := by
      have h1 : Real.log ((2 * P : ℕ) : ℝ) = Real.log 2 + Real.log (P : ℝ) := by
        push_cast; rw [Real.log_mul (by norm_num) hP_pos.ne']
      have h2 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp 1)
      have h3 : Real.log (P : ℝ) ≤ Real.log (M : ℝ) := Real.log_le_log hP_pos (by exact_mod_cast hPM)
      linarith
    have h1 : (∑ p ∈ Pr, Real.log (p : ℝ) ^ 2 * geomCap ((M : ℝ) / (P : ℝ)) 0) ≤
        ((1 + Real.log (M : ℝ)) * ((M : ℝ) / (P : ℝ))) * ∑ p ∈ Pr, Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hpp := (Finset.mem_filter.mp hp).2
      have hlogp_le : Real.log (p : ℝ) ≤ 1 + Real.log (M : ℝ) :=
        (Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hpI.2)).trans hlog2P
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      have hgc : geomCap ((M : ℝ) / (P : ℝ)) 0 ≤ (M : ℝ) / (P : ℝ) := geomCap_le_left _
      have hgc_nn : 0 ≤ geomCap ((M : ℝ) / (P : ℝ)) 0 := geomCap_nonneg hMcap_pos.le 0
      calc
        Real.log (p : ℝ) ^ 2 * geomCap ((M : ℝ) / (P : ℝ)) 0
          = Real.log (p : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) 0 * Real.log (p : ℝ) := by ring
        _ ≤ (1 + Real.log (M : ℝ)) * ((M : ℝ) / (P : ℝ)) * Real.log (p : ℝ) := by gcongr
    calc
      _ ≤ ((1 + Real.log (M : ℝ)) * ((M : ℝ) / (P : ℝ))) * (4 * (P : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left hcheb (by positivity))
      _ = 4 * (M : ℝ) * (1 + Real.log (M : ℝ)) := by field_simp [hP_pos.ne']
  have hoff : 2 * (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (fun p₂ => p₁ < p₂),
        Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₂ - p₁ : ℕ) : ℝ))) ≤
      1600 * (P : ℝ) * ∑ h ∈ Finset.Icc 1 P,
        ((h : ℝ) / (Nat.totient h : ℝ)) * geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ)) := by
    have hgroup : (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (fun p₂ => p₁ < p₂),
          Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₂ - p₁ : ℕ) : ℝ))) ≤
        (2 * Real.log (P : ℝ)) ^ 2 * ∑ h ∈ Finset.Icc 1 P,
          ((((Finset.Ioc P (2 * P)).filter (fun p => p.Prime ∧ (p + h).Prime)).card) : ℝ) *
            geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ)) := by
      have hlog2P_le : Real.log ((2 * P : ℕ) : ℝ) ≤ 2 * Real.log (P : ℝ) := by
        have h1 : ((2 * P : ℕ) : ℝ) ≤ (P : ℝ) ^ 2 := by
          push_cast
          have hP16 : (16 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
          nlinarith
        have h2 := Real.log_le_log (by positivity) h1
        rwa [Real.log_pow, Nat.cast_ofNat] at h2
      have hle_const : (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (fun p₂ => p₁ < p₂),
            Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₂ - p₁ : ℕ) : ℝ))) ≤
          (2 * Real.log (P : ℝ)) ^ 2 * ∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (fun p₂ => p₁ < p₂),
            geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₂ - p₁ : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p₁ hp₁ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p₂ hp₂ => ?_
        have hp1I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
        have hp2I := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1
        have h1 : Real.log (p₁ : ℝ) ≤ 2 * Real.log (P : ℝ) :=
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < p₁)) (by exact_mod_cast hp1I.2)).trans hlog2P_le
        have h2 : Real.log (p₂ : ℝ) ≤ 2 * Real.log (P : ℝ) :=
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < p₂)) (by exact_mod_cast hp2I.2)).trans hlog2P_le
        have hgc_nn : 0 ≤ geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₂ - p₁ : ℕ) : ℝ)) := geomCap_nonneg hMcap_pos.le _
        have hl1_nn : 0 ≤ Real.log (p₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p₁))
        have hl2_nn : 0 ≤ Real.log (p₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p₂))
        have hprod : Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) ≤ (2 * Real.log (P : ℝ)) ^ 2 := by
          rw [sq]; exact mul_le_mul h1 h2 hl2_nn (by positivity)
        exact mul_le_mul_of_nonneg_right hprod hgc_nn
      refine hle_const.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have hfib : (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (fun p₂ => p₁ < p₂),
            geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₂ - p₁ : ℕ) : ℝ))) ≤
          ∑ h ∈ Finset.Icc 1 P,
            ∑ p₁ ∈ (Finset.Ioc P (2 * P)).filter (fun p => p.Prime ∧ (p + h).Prime),
              geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ)) := by
        have h1 : (∑ p₁ ∈ Pr, ∑ p₂ ∈ Pr.filter (fun p₂ => p₁ < p₂),
              geomCap ((M : ℝ) / (P : ℝ)) (α * ((p₂ - p₁ : ℕ) : ℝ))) =
            ∑ p₁ ∈ Pr, ∑ h ∈ Finset.Icc 1 P,
              if p₁ + h ∈ Pr then geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
          have hp1I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun p₂ _ => p₂ - p₁) ?_ ?_ ?_ ?_
          · intro p₂ hp₂
            obtain ⟨hp2Pr, hlt⟩ := Finset.mem_filter.mp hp₂
            have hp2I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2Pr).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            rwa [Nat.add_sub_of_le hlt.le]
          · intro a ha b hb heq
            have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
          · intro h hh
            obtain ⟨hhI, hph⟩ := Finset.mem_filter.mp hh
            have hh1 := (Finset.mem_Icc.mp hhI).1
            exact ⟨p₁ + h, Finset.mem_filter.mpr ⟨hph, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [h1, Finset.sum_comm]
        refine Finset.sum_le_sum fun h hh => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => geomCap_nonneg hMcap_pos.le _
        intro p hp
        obtain ⟨hpPr, hphPr⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpPr).1, (Finset.mem_filter.mp hpPr).2,
          (Finset.mem_filter.mp hphPr).2⟩
      refine hfib.trans_eq ?_
      refine Finset.sum_congr rfl fun h _ => by rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left hgroup (by norm_num)).trans ?_
    have hstep_h : (∑ h ∈ Finset.Icc 1 P,
          ((((Finset.Ioc P (2 * P)).filter (fun p => p.Prime ∧ (p + h).Prime)).card) : ℝ) *
            geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ))) ≤
        (200 * ((P : ℝ) / (Real.log (P : ℝ)) ^ 2)) *
          ∑ h ∈ Finset.Icc 1 P, ((h : ℝ) / (Nat.totient h : ℝ)) * geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h hh => ?_
      have hpair := shifted_prime_pairs_le hP (Finset.mem_Icc.mp hh).1
      have hgc_nn : 0 ≤ geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ)) := geomCap_nonneg hMcap_pos.le _
      calc
        _ ≤ (200 * ((P : ℝ) / (Real.log (P : ℝ)) ^ 2) * ((h : ℝ) / (Nat.totient h : ℝ))) *
              geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ)) := mul_le_mul_of_nonneg_right hpair hgc_nn
        _ = _ := by ring
    calc
      2 * ((2 * Real.log (P : ℝ)) ^ 2 * _)
        ≤ 2 * ((2 * Real.log (P : ℝ)) ^ 2 * ((200 * ((P : ℝ) / (Real.log (P : ℝ)) ^ 2)) *
            ∑ h ∈ Finset.Icc 1 P, ((h : ℝ) / (Nat.totient h : ℝ)) * geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ)))) := by
          gcongr
      _ = 1600 * (P : ℝ) * ∑ h ∈ Finset.Icc 1 P, ((h : ℝ) / (Nat.totient h : ℝ)) * geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ)) := by
          have hpref : 2 * ((2 * Real.log (P : ℝ)) ^ 2 * (200 * ((P : ℝ) / (Real.log (P : ℝ)) ^ 2))) = 1600 * (P : ℝ) := by
            field_simp [hlogP_pos.ne']; ring
          rw [← mul_assoc ((2 * Real.log (P : ℝ)) ^ 2), ← mul_assoc (2 : ℝ), hpref]
  exact add_le_add hdiag hoff

/-- Dyadic bilinear bound on `p ∈ (P, 2 P]` prime, `m ≤ M / p`, `¬ p ∣ m`, using Cauchy–Schwarz
in `m` and `MrtSieve.shifted_prime_pairs_le`. -/
lemma dyadic_prime_bilinear_bound {M P q : ℕ} {a : ℤ} {α R' : ℝ}
    (hM : 16 ≤ M) (hP : 16 ≤ P) (hPM : P ≤ M) (hR' : 16 ≤ R')
    (hq_lo : R' ≤ (q : ℝ)) (hq_hi : (q : ℝ) ≤ (M : ℝ) / R')
    (hcop : Nat.Coprime a.natAbs q) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2))
    {f : ℕ → ℂ} (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) :
    ‖∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime,
        ((Real.log (p : ℝ) : ℝ) : ℂ) * f p *
          ∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m), f m * Ex (α * ((p * m : ℕ) : ℝ))‖ ≤
      4 * (M : ℝ) / (P : ℝ) +
      2000 * (M : ℝ) *
        (Real.sqrt ((1 + Real.log R') ^ 2 / Real.sqrt R') +
         Real.sqrt ((1 + Real.log (M : ℝ)) / (P : ℝ)) +
         Real.sqrt ((P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) / (M : ℝ))) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hlogR'_nn : 0 ≤ Real.log R' := Real.log_nonneg (by linarith)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  let Pr := (Finset.Ioc P (2 * P)).filter Nat.Prime
  -- Step 1: Remove the `¬ p ∣ m` filter at cost `≤ 4 M / P`
  let S_full : ℂ := ∑ p ∈ Pr, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p *
    ∑ m ∈ Finset.Icc 1 (M / p), f m * Ex (α * ((p * m : ℕ) : ℝ))
  have hdrop : ‖(∑ p ∈ Pr, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p *
        ∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m), f m * Ex (α * ((p * m : ℕ) : ℝ))) - S_full‖ ≤
      4 * (M : ℝ) / (P : ℝ) := by
    dsimp only [S_full]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ Pr,
        ‖((Real.log (p : ℝ) : ℝ) : ℂ) * f p *
            (∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m), f m * Ex (α * ((p * m : ℕ) : ℝ))) -
         ((Real.log (p : ℝ) : ℝ) : ℂ) * f p *
            (∑ m ∈ Finset.Icc 1 (M / p), f m * Ex (α * ((p * m : ℕ) : ℝ)))‖ ≤
        Real.log (p : ℝ) * ((M : ℝ) / ((P : ℝ) ^ 2)) := by
      intro p hp
      have hp_I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hpp := (Finset.mem_filter.mp hp).2
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      rw [← mul_sub]
      have hdiff : (∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m), f m * Ex (α * ((p * m : ℕ) : ℝ))) -
          (∑ m ∈ Finset.Icc 1 (M / p), f m * Ex (α * ((p * m : ℕ) : ℝ))) =
          -(∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => p ∣ m), f m * Ex (α * ((p * m : ℕ) : ℝ))) := by
        have hsp := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (M / p)) (fun m => p ∣ m)
          (fun m => f m * Ex (α * ((p * m : ℕ) : ℝ)))
        linear_combination hsp
      rw [hdiff, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlogp_nn]
      have hfp : ‖f p‖ ≤ 1 := hf p hpp.pos
      have hsum_div : ‖∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => p ∣ m), f m * Ex (α * ((p * m : ℕ) : ℝ))‖ ≤
          (M : ℝ) / ((P : ℝ) ^ 2) := by
        refine (norm_sum_le _ _).trans ?_
        have h1 : (∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => p ∣ m), ‖f m * Ex (α * ((p * m : ℕ) : ℝ))‖) ≤
            (((Finset.Icc 1 (M / p)).filter (fun m => p ∣ m)).card : ℝ) := by
          calc
            _ ≤ ∑ _m ∈ (Finset.Icc 1 (M / p)).filter (fun m => p ∣ m), (1 : ℝ) :=
              Finset.sum_le_sum fun m hm => by
                rw [norm_mul, norm_Ex, mul_one]
                exact hf m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        refine h1.trans ?_
        have hcard_le : ((Finset.Icc 1 (M / p)).filter (fun m => p ∣ m)).card ≤ M / (p * p) := by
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
            obtain ⟨hm1, hmMp⟩ := Finset.mem_Icc.mp hmI
            refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hpm) hpp.pos, ?_⟩
            exact (Nat.div_le_div_right hmMp).trans_eq (Nat.div_div_eq_div_mul M p p)
          calc
            _ = (((Finset.Icc 1 (M / p)).filter (fun m => p ∣ m)).image (fun m => m / p)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 (M / (p * p))).card := Finset.card_le_card hsub
            _ = M / (p * p) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
        have hcast : (((Finset.Icc 1 (M / p)).filter (fun m => p ∣ m)).card : ℝ) ≤ ((M / (p * p) : ℕ) : ℝ) := by
          exact_mod_cast hcard_le
        refine hcast.trans ((Nat.cast_div_le (m := M) (n := p * p) (α := ℝ)).trans ?_)
        have hP2_le : (P : ℝ) ^ 2 ≤ ((p * p : ℕ) : ℝ) := by
          push_cast; have : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_I.1.le
          nlinarith
        exact div_le_div_of_nonneg_left hM_pos.le (sq_pos_of_pos hP_pos) hP2_le
      calc
        Real.log (p : ℝ) * ‖f p‖ * ‖∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => p ∣ m), f m * Ex (α * ((p * m : ℕ) : ℝ))‖
          ≤ Real.log (p : ℝ) * 1 * ((M : ℝ) / ((P : ℝ) ^ 2)) := by
            gcongr
        _ = Real.log (p : ℝ) * ((M : ℝ) / ((P : ℝ) ^ 2)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hcheb : (∑ p ∈ Pr, Real.log (p : ℝ)) ≤ 4 * (P : ℝ) := by
      have hsub : Pr ⊆ (Finset.Icc 2 (2 * P)).filter Nat.Prime := fun p hp => by
        obtain ⟨hI, hpp⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, (Finset.mem_Ioc.mp hI).2⟩, hpp⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)).trans ?_
      have := sum_log_primes_le (2 * P)
      push_cast at this; linarith
    calc
      (∑ p ∈ Pr, Real.log (p : ℝ)) * ((M : ℝ) / ((P : ℝ) ^ 2))
        ≤ (4 * (P : ℝ)) * ((M : ℝ) / ((P : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hcheb (by positivity)
      _ = 4 * (M : ℝ) / (P : ℝ) := by field_simp [hP_pos.ne']
  -- Step 2: Bound ‖S_full‖ via Cauchy–Schwarz in m ∈ Icc 1 (M / P)
  have hS_full : ‖S_full‖ ≤ 2000 * (M : ℝ) *
      (Real.sqrt ((1 + Real.log R') ^ 2 / Real.sqrt R') +
       Real.sqrt ((1 + Real.log (M : ℝ)) / (P : ℝ)) +
       Real.sqrt ((P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) / (M : ℝ))) := by
    have hswap : S_full = ∑ m ∈ Finset.Icc 1 (M / P), f m *
        ∑ p ∈ Pr.filter (fun p => p * m ≤ M), ((Real.log (p : ℝ) : ℝ) : ℂ) * f p * Ex (α * ((p * m : ℕ) : ℝ)) := by
      dsimp only [S_full]
      have h1 : ∀ p ∈ Pr, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p *
            (∑ m ∈ Finset.Icc 1 (M / p), f m * Ex (α * ((p * m : ℕ) : ℝ))) =
          ∑ m ∈ Finset.Icc 1 (M / P),
            if p * m ≤ M then ((Real.log (p : ℝ) : ℝ) : ℂ) * f p * (f m * Ex (α * ((p * m : ℕ) : ℝ))) else 0 := by
        intro p hp
        have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        have hpp := (Finset.mem_filter.mp hp).2
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext m; simp only [Finset.mem_Icc, Finset.mem_filter]
        constructor
        · intro ⟨hm1, hmMp⟩
          have hpm : p * m ≤ M := by
            have := Nat.mul_le_mul_left p hmMp
            exact this.trans (Nat.mul_div_le M p)
          have hmMP : m ≤ M / P := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
          exact ⟨⟨hm1, hmMP⟩, hpm⟩
        · intro ⟨⟨hm1, _⟩, hpm⟩
          exact ⟨hm1, (Nat.le_div_iff_mul_le hpp.pos).mpr (by linarith)⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hcs_sq : ‖S_full‖ ^ 2 ≤ ((M : ℝ) / (P : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (M / P),
          ‖∑ p ∈ Pr.filter (fun p => p * m ≤ M),
            ((Real.log (p : ℝ) : ℝ) : ℂ) * f p * Ex (α * ((p * m : ℕ) : ℝ))‖ ^ 2 := by
      rw [hswap]
      have h1 : ‖∑ m ∈ Finset.Icc 1 (M / P), f m *
            ∑ p ∈ Pr.filter (fun p => p * m ≤ M),
              ((Real.log (p : ℝ) : ℝ) : ℂ) * f p * Ex (α * ((p * m : ℕ) : ℝ))‖ ≤
          ∑ m ∈ Finset.Icc 1 (M / P),
            ‖∑ p ∈ Pr.filter (fun p => p * m ≤ M),
              ((Real.log (p : ℝ) : ℝ) : ℂ) * f p * Ex (α * ((p * m : ℕ) : ℝ))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hf m (Finset.mem_Icc.mp hm).1)
      have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        (sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 (M / P))
          (f := fun m => ‖∑ p ∈ Pr.filter (fun p => p * m ≤ M),
            ((Real.log (p : ℝ) : ℝ) : ℂ) * f p * Ex (α * ((p * m : ℕ) : ℝ))‖))
      refine h2.trans ?_
      rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right Nat.cast_div_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hexpand := dyadic_prime_bilinear_expand (α := α) hM hP hf
    have hsplit_diag := dyadic_prime_bilinear_diag_off (α := α) hM hP hPM
    -- Combine hcs_sq, hexpand, hsplit_diag, and sum_weighted_geomCap_le!
    have hV := sum_weighted_geomCap_le hM hP hPM hR' hq_lo hq_hi hcop happrox
    have hcomb_sq : ‖S_full‖ ^ 2 ≤
        (2000 * (M : ℝ)) ^ 2 *
          ((1 + Real.log R') ^ 2 / Real.sqrt R' +
           (1 + Real.log (M : ℝ)) / (P : ℝ) +
           (P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) / (M : ℝ)) := by
      have h1 : ‖S_full‖ ^ 2 ≤ ((M : ℝ) / (P : ℝ)) *
          (4 * (M : ℝ) * (1 + Real.log (M : ℝ)) +
           1600 * (P : ℝ) * (600 * (M : ℝ) * (1 + Real.log R') ^ 2 / Real.sqrt R' +
             100 * (M : ℝ) * (1 + Real.log R') / (P : ℝ) +
             400 * (P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)))) := by
        refine hcs_sq.trans (mul_le_mul_of_nonneg_left (hexpand.trans (hsplit_diag.trans ?_)) (by positivity))
        gcongr
      refine h1.trans ?_
      have hR'_le_M : 1 + Real.log R' ≤ 1 + Real.log (M : ℝ) := by
        have hRM : R' ≤ (M : ℝ) := by
          have : R' ≤ (q : ℝ) := hq_lo
          have : (q : ℝ) ≤ (M : ℝ) / R' := hq_hi
          have : (M : ℝ) / R' ≤ (M : ℝ) := div_le_self hM_pos.le (by linarith)
          linarith
        linarith [Real.log_le_log (by linarith) hRM]
      have hsimp : ((M : ℝ) / (P : ℝ)) *
          (4 * (M : ℝ) * (1 + Real.log (M : ℝ)) +
           1600 * (P : ℝ) * (600 * (M : ℝ) * (1 + Real.log R') ^ 2 / Real.sqrt R' +
             100 * (M : ℝ) * (1 + Real.log R') / (P : ℝ) +
             400 * (P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)))) =
          (M : ℝ) ^ 2 * (960000 * ((1 + Real.log R') ^ 2 / Real.sqrt R') +
            4 * ((1 + Real.log (M : ℝ)) / (P : ℝ)) +
            160000 * ((1 + Real.log R') / (P : ℝ)) +
            640000 * ((P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) / (M : ℝ))) := by
        field_simp [hP_pos.ne', hM_pos.ne']; ring
      rw [hsimp]
      have hA : 160000 * ((1 + Real.log R') / (P : ℝ)) ≤ 160000 * ((1 + Real.log (M : ℝ)) / (P : ℝ)) := by
        gcongr
      have hB : 0 ≤ (1 + Real.log R') ^ 2 / Real.sqrt R' := by positivity
      have hC : 0 ≤ (1 + Real.log (M : ℝ)) / (P : ℝ) := by positivity
      have hD : 0 ≤ (P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) / (M : ℝ) := by positivity
      have hM2 : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    -- Take square root and use √(a + b + c) ≤ √a + √b + √c
    have hsqrt_le := Real.sqrt_le_sqrt hcomb_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt_le
    refine hsqrt_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hadd_sqrt : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := fun x y hx hy => by
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))]
      apply Real.sqrt_le_sqrt
      rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
      nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    refine (hadd_sqrt _ _ (by positivity) (by positivity)).trans ?_
    gcongr
    exact hadd_sqrt _ _ (by positivity) (by positivity)
  have htri : ‖∑ p ∈ Pr, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p *
        ∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m), f m * Ex (α * ((p * m : ℕ) : ℝ))‖ ≤
      ‖(∑ p ∈ Pr, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p *
        ∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m), f m * Ex (α * ((p * m : ℕ) : ℝ))) - S_full‖ +
      ‖S_full‖ := by
    have := norm_add_le ((∑ p ∈ Pr, ((Real.log (p : ℝ) : ℝ) : ℂ) * f p *
        ∑ m ∈ (Finset.Icc 1 (M / p)).filter (fun m => ¬ p ∣ m), f m * Ex (α * ((p * m : ℕ) : ℝ))) - S_full) S_full
    simpa [sub_add_cancel] using this
  linarith

/-! ## Section 2: Logarithmic Weight Insertion and Prime-Integer Expansion -/

/-- Exact identity `∑_{n=1}^M (log n) f(n) Ex(α n) = ∑_{d=1}^M Λ(d) ∑_{m=1}^{M/d} f(d m) Ex(α d m)`. -/
lemma sum_log_mul_eq_sum_vonMangoldt (M : ℕ) (g : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 M, ((Real.log (n : ℝ) : ℝ) : ℂ) * g n) =
      ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 (M / d), g (d * m) := by
  have hlog : ∀ n ∈ Finset.Icc 1 M, ((Real.log (n : ℝ) : ℝ) : ℂ) * g n =
      ∑ d ∈ Finset.Icc 1 M, if d ∣ n then ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) * g n else 0 := by
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hn_le : n ≤ M := (Finset.mem_Icc.mp hn).2
    rw [← ArithmeticFunction.vonMangoldt_sum (n := n), Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdn, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn_pos, (Nat.le_of_dvd hn_pos hdn).trans hn_le⟩, hdn⟩
    · rintro ⟨_, hdn⟩; exact ⟨hdn, hn_pos.ne'⟩
  rw [Finset.sum_congr rfl hlog, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnI, hdn⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hdn) hd_pos,
      Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩
  · intro n₁ h1 n₂ h2 heq
    calc n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2).symm
      _ = d * (n₂ / d) := by rw [heq]
      _ = n₂ := Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2
  · intro m hm
    obtain ⟨hm1, hmMd⟩ := Finset.mem_Icc.mp hm
    refine ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
      (Nat.mul_le_mul_left d hmMd).trans (Nat.mul_div_le M d)⟩, dvd_mul_right d m⟩,
      Nat.mul_div_cancel_left m hd_pos⟩
  · intro n hn
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]

/-- Logarithmic weight insertion: `‖∑_{n=1}^M g n - (1/log M) ∑_{n=1}^M (log n) g n‖ ≤ 2 M (1 + log log M) / log M`. -/
lemma norm_sub_log_weighted_le {M : ℕ} (hM : 16 ≤ M) {g : ℕ → ℂ} (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.Icc 1 M, g n) -
      (((Real.log (M : ℝ))⁻¹ : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 M, ((Real.log (n : ℝ) : ℝ) : ℂ) * g n‖ ≤
      2 * (M : ℝ) * (1 + Real.log (Real.log (M : ℝ))) / Real.log (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM : 1 ≤ Real.log (M : ℝ) := by
    have : Real.exp 1 ≤ (M : ℝ) := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h16 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) this)
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hrew : (∑ n ∈ Finset.Icc 1 M, g n) -
      (((Real.log (M : ℝ))⁻¹ : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 M, ((Real.log (n : ℝ) : ℝ) : ℂ) * g n =
      ∑ n ∈ Finset.Icc 1 M, (((1 - Real.log (n : ℝ) / Real.log (M : ℝ)) : ℝ) : ℂ) * g n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by push_cast; ring
  rw [hrew]
  refine (norm_sum_le _ _).trans ?_
  let K : ℕ := ⌊(M : ℝ) / Real.log (M : ℝ)⌋₊
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun n => n ≤ K)]
  have hsmall : (∑ n ∈ (Finset.Icc 1 M).filter (fun n => n ≤ K),
      ‖(((1 - Real.log (n : ℝ) / Real.log (M : ℝ)) : ℝ) : ℂ) * g n‖) ≤ (M : ℝ) / Real.log (M : ℝ) := by
    have hsub : (Finset.Icc 1 M).filter (fun n => n ≤ K) ⊆ Finset.Icc 1 K := fun n hn =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2⟩
    calc
      _ ≤ ∑ _n ∈ (Finset.Icc 1 M).filter (fun n => n ≤ K), (1 : ℝ) := Finset.sum_le_sum fun n hn => by
            have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg]
            · have hgn := hg n hnI.1
              have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hnI.1)
              have : 1 - Real.log (n : ℝ) / Real.log (M : ℝ) ≤ 1 := by
                linarith [div_nonneg hlogn_nn hlogM_pos.le]
              have hlog_le : Real.log (n : ℝ) ≤ Real.log (M : ℝ) :=
                Real.log_le_log (by exact_mod_cast hnI.1 : (0 : ℝ) < (n : ℝ)) (by exact_mod_cast hnI.2)
              exact (mul_le_of_le_one_right (by linarith [(div_le_one hlogM_pos).mpr hlog_le]) hgn).trans this
            · have : Real.log (n : ℝ) ≤ Real.log (M : ℝ) :=
                Real.log_le_log (by exact_mod_cast hnI.1) (by exact_mod_cast hnI.2)
              linarith [(div_le_one hlogM_pos).mpr this]
      _ = (((Finset.Icc 1 M).filter (fun n => n ≤ K)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((Finset.Icc 1 K).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (K : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ (M : ℝ) / Real.log (M : ℝ) := Nat.floor_le (div_nonneg hM_pos.le hlogM_pos.le)
  have hlarge : (∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n ≤ K),
      ‖(((1 - Real.log (n : ℝ) / Real.log (M : ℝ)) : ℝ) : ℂ) * g n‖) ≤
      (M : ℝ) * Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ) := by
    have hterm : ∀ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n ≤ K),
        ‖(((1 - Real.log (n : ℝ) / Real.log (M : ℝ)) : ℝ) : ℂ) * g n‖ ≤
          Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ) := by
      intro n hn
      obtain ⟨hnI, hgt⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hnI
      have hn_gt : (M : ℝ) / Real.log (M : ℝ) < (n : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((M : ℝ) / Real.log (M : ℝ))
        change (M : ℝ) / Real.log (M : ℝ) < (K : ℝ) + 1 at hfl
        have : K + 1 ≤ n := by omega
        have : (K : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hlog_ge : Real.log (M : ℝ) - Real.log (Real.log (M : ℝ)) ≤ Real.log (n : ℝ) := by
        have := Real.log_le_log (div_pos hM_pos hlogM_pos) hn_gt.le
        rwa [Real.log_div hM_pos.ne' hlogM_pos.ne'] at this
      have hdiff_le : 1 - Real.log (n : ℝ) / Real.log (M : ℝ) ≤ Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ) := by
        rw [show (1 : ℝ) - Real.log (n : ℝ) / Real.log (M : ℝ) = (Real.log (M : ℝ) - Real.log (n : ℝ)) / Real.log (M : ℝ) by
          field_simp [hlogM_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hlogM_pos.le
      have hdiff_nn : 0 ≤ 1 - Real.log (n : ℝ) / Real.log (M : ℝ) := by
        have : Real.log (n : ℝ) ≤ Real.log (M : ℝ) :=
          Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnM)
        linarith [(div_le_one hlogM_pos).mpr this]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
      exact (mul_le_of_le_one_right hdiff_nn (hg n hn1)).trans hdiff_le
    calc
      _ ≤ ∑ _n ∈ (Finset.Icc 1 M).filter (fun n => ¬ n ≤ K), (Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Icc 1 M).filter (fun n => ¬ n ≤ K)).card : ℝ) * (Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ)) := by
          have hcard : ((Finset.Icc 1 M).filter (fun n => ¬ n ≤ K)).card ≤ M := by
            have := Finset.card_filter_le (Finset.Icc 1 M) (fun n => ¬ n ≤ K)
            rw [Nat.card_Icc] at this; omega
          have hll_nn : 0 ≤ Real.log (Real.log (M : ℝ)) := Real.log_nonneg hlogM
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (M : ℝ) * Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ) := by ring
  have hsum : (M : ℝ) / Real.log (M : ℝ) + (M : ℝ) * Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ) =
      (M : ℝ) * (1 + Real.log (Real.log (M : ℝ))) / Real.log (M : ℝ) := by ring
  have h2 : 2 * (M : ℝ) * (1 + Real.log (Real.log (M : ℝ))) / Real.log (M : ℝ) =
      2 * ((M : ℝ) * (1 + Real.log (Real.log (M : ℝ))) / Real.log (M : ℝ)) := by ring
  have hnn : 0 ≤ (M : ℝ) * (1 + Real.log (Real.log (M : ℝ))) / Real.log (M : ℝ) := by
    have : 0 ≤ Real.log (Real.log (M : ℝ)) := Real.log_nonneg hlogM
    positivity
  linarith [hsmall, hlarge, hsum, h2, hnn]


end
end Conjectures.Goldbach.Ogp07.Mrt
