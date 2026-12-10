import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.Basic
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.ShortParseval
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcsChar
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcs
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsPrep
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsTools
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcs
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.AssemblyHelpers

/-!
# Final Assembly for `KcOmegaVeryShortAsymptotic`

Combines:
- `short_interval_parseval` (`ShortParseval.lean`),
- `minor_arc_short_interval_L2` (`MinorArcs.lean`),
- `major_arc_main_eval` (`MajorArcs.lean`, using `SingularTail.lean`),
- `pi_vs_weighted_F_j` (`AssemblyHelpers.lean`),
- `hGRH` (`SingleN2sSelberg.GRHProp`) and `hSD` (`SDProp`)
to prove the exact statement of `Conjectures.Goldbach.KcOmegaVeryShortAsymptotic`.
-/

namespace KcOmegaVeryShortAsymptotic.Assembly

open Finset Real Complex MeasureTheory Set Filter Topology
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
open KcOmegaVeryShortAsymptotic.MinorArcs KcOmegaVeryShortAsymptotic.MajorArcs
open scoped BigOperators Classical

noncomputable section

/-! ### Elementary uniform bounds for fixed `j ≥ 2` and `Even N` -/

/-- `ω(N) ≤ 2 * log N` for every `N ≥ 2`. -/
lemma omega_le_two_log {N : ℕ} (hN : 2 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hprod_dvd : (∏ p ∈ N.primeFactors, p) ∣ N :=
    Finset.prod_primes_dvd N (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      (fun p hp => Nat.dvd_of_mem_primeFactors hp)
  have hpow_le : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p :=
        Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ N := Nat.le_of_dvd (by omega) hprod_dvd
  have hlog := Real.log_le_log (by positivity) (show ((2 ^ N.primeFactors.card : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast hpow_le)
  rw [Nat.cast_pow, Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
  norm_num at hlog
  nlinarith

/-- Uniform Mertens bound on `sN N = ∑_{p ∣ N, p > 2} 1 / p` for EVERY `N ∈ [1, 2 X]`
without any exceptional set `E_ω`: `sN N ≤ 12 * log (log L) + 34`. -/
lemma sN_le_mertens_log3 {X N : ℕ} (hX : 1000 ≤ X) (hL : 100 ≤ Real.log (X : ℝ))
    (hN1 : 1 ≤ N) (hN2X : N ≤ 2 * X) :
    sN N ≤ 12 * Real.log (Real.log (Real.log (X : ℝ))) + 34 := by
  let L : ℝ := Real.log (X : ℝ)
  have hLpos : 0 < L := by dsimp [L]; linarith
  let S := N.primeFactors.filter (fun p => 2 < p)
  have hsplit : sN N = (∑ p ∈ S.filter (fun p => p ≤ ⌊L⌋₊), 1 / (p : ℝ)) +
      (∑ p ∈ S.filter (fun p => ¬ (p ≤ ⌊L⌋₊)), 1 / (p : ℝ)) := by
    unfold sN; exact (Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊L⌋₊) _).symm
  rw [hsplit]
  have hfl3 : 3 ≤ ⌊L⌋₊ := (Nat.le_floor_iff hLpos.le).mpr (by dsimp [L]; linarith)
  have hpart1 : ∑ p ∈ S.filter (fun p => p ≤ ⌊L⌋₊), 1 / (p : ℝ) ≤
      12 * Real.log (Real.log L) + 30 := by
    have hsub : S.filter (fun p => p ≤ ⌊L⌋₊) ⊆ (Finset.range (⌊L⌋₊ + 1)).filter Nat.Prime := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors h2.1⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_inv_primes_le_mertens ⌊L⌋₊ hfl3)
    have hfl_ge3 : (3 : ℝ) ≤ (⌊L⌋₊ : ℝ) := by exact_mod_cast hfl3
    have hlogfl_pos : 0 < Real.log (⌊L⌋₊ : ℝ) := Real.log_pos (by linarith)
    have hlog2_le : Real.log (Real.log (⌊L⌋₊ : ℝ)) ≤ Real.log (Real.log L) :=
      Real.log_le_log hlogfl_pos (Real.log_le_log (by linarith) (Nat.floor_le hLpos.le))
    linarith
  have hpart2 : ∑ p ∈ S.filter (fun p => ¬ (p ≤ ⌊L⌋₊)), 1 / (p : ℝ) ≤ 4 := by
    have hterm : ∀ p ∈ S.filter (fun p => ¬ (p ≤ ⌊L⌋₊)), 1 / (p : ℝ) ≤ 1 / L := by
      intro p hp
      have hgt : ⌊L⌋₊ < p := by have := (Finset.mem_filter.mp hp).2; omega
      have hpL : L ≤ (p : ℝ) := by
        have h1 : (⌊L⌋₊ + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt
        linarith [Nat.lt_floor_add_one L]
      exact one_div_le_one_div_of_le hLpos hpL
    have hcard : ((S.filter (fun p => ¬ (p ≤ ⌊L⌋₊))).card : ℝ) ≤ 4 * L := by
      have hc1 : (S.filter (fun p => ¬ (p ≤ ⌊L⌋₊))).card ≤ N.primeFactors.card :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_le_card (Finset.filter_subset _ _))
      by_cases hN2 : 2 ≤ N
      · have hω := omega_le_two_log hN2
        have hlogN : Real.log (N : ℝ) ≤ 2 * L := by
          have h1 : Real.log (N : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
            Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hN2X)
          rw [Real.log_mul (by norm_num) (by positivity)] at h1
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
          dsimp [L]; linarith
        have hcast : ((S.filter (fun p => ¬ (p ≤ ⌊L⌋₊))).card : ℝ) ≤ (N.primeFactors.card : ℝ) := by exact_mod_cast hc1
        linarith
      · have hN_eq : N = 1 := by omega
        have hpf : N.primeFactors = ∅ := by rw [hN_eq]; simp
        rw [hpf, Finset.card_empty] at hc1
        have hc0 : (S.filter (fun p => ¬ (p ≤ ⌊L⌋₊))).card = 0 := Nat.eq_zero_of_le_zero hc1
        rw [hc0]; simp; linarith
    calc _ ≤ ∑ _p ∈ S.filter (fun p => ¬ (p ≤ ⌊L⌋₊)), (1 / L) := Finset.sum_le_sum hterm
      _ = ((S.filter (fun p => ¬ (p ≤ ⌊L⌋₊))).card : ℝ) * (1 / L) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * L) * (1 / L) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 := by field_simp [hLpos.ne']
  linarith

/-- Elementary log bounds: `t - t^2 ≤ log (1 + t) ≤ t` for `0 ≤ t`. -/
lemma log_one_add_bounds {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 ≤ Real.log (1 + t) ∧ Real.log (1 + t) ≤ t := by
  constructor
  · have hpos : 0 < 1 + t := by linarith
    have hu : 0 < 1 - t / (1 + t) := by
      rw [show (1 : ℝ) - t / (1 + t) = 1 / (1 + t) by field_simp [hpos.ne']; ring]
      positivity
    have hlog := Real.log_le_sub_one_of_pos hu
    have heq : Real.log (1 - t / (1 + t)) = -Real.log (1 + t) := by
      rw [show (1 : ℝ) - t / (1 + t) = (1 + t)⁻¹ by field_simp [hpos.ne']; ring, Real.log_inv]
    rw [heq] at hlog
    have hsub : t - t ^ 2 ≤ t / (1 + t) := by
      rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg t]
    linarith
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)]

/-- Elementary log bounds: `-u - 2 * u^2 ≤ log (1 - u) ≤ -u` for `0 ≤ u ≤ 1 / 2`. -/
lemma log_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -u - 2 * u ^ 2 ≤ Real.log (1 - u) ∧ Real.log (1 - u) ≤ -u := by
  constructor
  · have hpos : 0 < 1 - u := by linarith
    have heq : Real.log (1 - u) = -Real.log (1 + u / (1 - u)) := by
      rw [show (1 : ℝ) + u / (1 - u) = (1 - u)⁻¹ by field_simp [hpos.ne']; ring, Real.log_inv, neg_neg]
    rw [heq]
    have h1 := (log_one_add_bounds (div_nonneg hu0 hpos.le)).2
    have h2 : u / (1 - u) ≤ u + 2 * u ^ 2 := by
      rw [div_le_iff₀ hpos]; nlinarith
    linarith
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - u by linarith)]

/-- Elementary exponential perturbation bound: `|exp x - 1| ≤ 2 * |x|` for `|x| ≤ 1 / 2`. -/
lemma abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  rcases le_total 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    have hnn : 0 ≤ Real.exp x - 1 := by linarith [Real.one_le_exp hx0]
    rw [abs_of_nonneg hnn]
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hpos : 0 < 1 - x := by linarith
    have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos x) hpos, ← Real.exp_neg]; exact h1
    have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
      rw [show (1 - x)⁻¹ - 1 = x / (1 - x) by field_simp [hpos.ne']; ring, div_le_iff₀ hpos]
      nlinarith
    linarith
  · rw [abs_of_nonpos hx0]
    have hnp : Real.exp x - 1 ≤ 0 := by
      have : Real.exp x ≤ Real.exp 0 := Real.exp_le_exp.mpr hx0
      rw [Real.exp_zero] at this; linarith
    rw [abs_of_nonpos hnp]
    linarith [Real.add_one_le_exp x]

/-- Telescoping bound `∑_{p ∈ S, 3 ≤ p} 1 / p^2 ≤ 1`. -/
lemma sum_inv_sq_ge3_le_one (y : ℕ) :
    ∑ p ∈ ((Finset.range y).filter Nat.Prime).filter (fun p => 2 < p), (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  have hsub : ((Finset.range y).filter Nat.Prime).filter (fun p => 2 < p) ⊆ Finset.Icc 3 (y + 3) := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp h1.1).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have htele : ∀ m : ℕ, 3 ≤ m →
      ∑ n ∈ Finset.Icc 3 m, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 / 2 - 1 / (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
    | succ k hk ih =>
      have hI : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega), ih]
      push_cast; ring
  calc _ ≤ ∑ p ∈ ((Finset.range y).filter Nat.Prime).filter (fun p => 2 < p),
          (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
        have heq : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / (((p : ℝ) - 1) * (p : ℝ)) := by
          field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith), (show (p : ℝ) ≠ 0 by linarith)]; ring
        rw [heq]
        exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    _ ≤ ∑ n ∈ Finset.Icc 3 (y + 3), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
          have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have := one_div_le_one_div_of_le (show 0 < (n : ℝ) - 1 by linarith) (by linarith : (n : ℝ) - 1 ≤ (n : ℝ))
          linarith
    _ = 1 / 2 - 1 / ((y + 3 : ℕ) : ℝ) := htele (y + 3) (by omega)
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((y + 3 : ℕ) : ℝ) := by positivity
        linarith

/-- Uniform closeness of the truncated Euler products `Gb N ξ y` and `G N ξ y` to `1`
for `Even N` and small `ξ ∈ [0, 1 / 4]`. -/
lemma euler_Gb_G_near_one {N : ℕ} (hEv : Even N) (hN1 : 1 ≤ N) {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hξ14 : ξ ≤ 1 / 4) (hsmall : (13 + 2 * sN N) * ξ ≤ 1 / 2) (y : ℕ) :
    |Gb N ξ y - 1| ≤ 2 * (13 + 2 * sN N) * ξ ∧ |G N ξ y - 1| ≤ 2 * (13 + 2 * sN N) * ξ := by
  let S := (Finset.range y).filter Nat.Prime
  have hsum_dvd : ∑ p ∈ S.filter (fun p => 2 < p ∧ p ∣ N), (1 : ℝ) / (p : ℝ) ≤ sN N := by
    unfold sN
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have hpp : p.Prime := (Finset.mem_filter.mp h1.1).2
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, h1.2.2, by omega⟩, h1.2.1⟩
  have hcore : ∀ (f : ℕ → ℝ),
      (∀ p ∈ S, 0 < f p) →
      (f 2 = 1) →
      (∀ p ∈ S, 2 < p → p ∣ N → f p = 1) →
      (∀ p ∈ S, 2 < p → ¬ (p ∣ N) → |ξ * Real.log (1 - 1 / (p : ℝ)) + Real.log (f p)| ≤ 12 * ξ / (p : ℝ) ^ 2) →
      |(∏ p ∈ S, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * f p) - 1| ≤ 2 * (13 + 2 * sN N) * ξ := by
    intro f hfpos hf2 hfdvd hfndvd
    have hprod_eq : ∏ p ∈ S, Real.exp (ξ * Real.log (1 - 1 / (p : ℝ))) * f p =
        Real.exp (∑ p ∈ S, (ξ * Real.log (1 - 1 / (p : ℝ)) + Real.log (f p))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Real.exp_add, Real.exp_log (hfpos p hp)]
    rw [hprod_eq]
    have hlog_bd : |∑ p ∈ S, (ξ * Real.log (1 - 1 / (p : ℝ)) + Real.log (f p))| ≤ (13 + 2 * sN N) * ξ := by
      calc |∑ p ∈ S, (ξ * Real.log (1 - 1 / (p : ℝ)) + Real.log (f p))|
          ≤ ∑ p ∈ S, |ξ * Real.log (1 - 1 / (p : ℝ)) + Real.log (f p)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ S, ((if p = 2 then ξ else 0) +
              (if 2 < p ∧ p ∣ N then 2 * ξ / (p : ℝ) else 0) +
              (if 2 < p then 12 * ξ / (p : ℝ) ^ 2 else 0)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpp : p.Prime := (Finset.mem_filter.mp hp).2
            have hp2 : 2 ≤ p := hpp.two_le
            by_cases h2 : p = 2
            · subst h2; rw [hf2, Real.log_one, add_zero]
              simp only [↓reduceIte, lt_self_iff_false, false_and, add_zero]
              have hlog12 : |Real.log (1 - 1 / (2 : ℝ))| ≤ 1 := by
                have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
                rw [h1, one_div, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by norm_num))]
                linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
              rw [abs_mul, abs_of_nonneg hξ0]
              exact mul_le_of_le_one_right hξ0 hlog12
            · have hgt2 : 2 < p := by omega
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
              by_cases hdvd : p ∣ N
              · rw [hfdvd p hp hgt2 hdvd, Real.log_one, add_zero]
                simp only [if_neg h2, if_pos (And.intro hgt2 hdvd), if_pos hgt2, zero_add]
                have hlb := log_one_sub_bounds (u := 1 / (p : ℝ)) (by positivity)
                  (one_div_le_one_div_of_le (by norm_num) (by linarith))
                have habs : |Real.log (1 - 1 / (p : ℝ))| ≤ 2 / (p : ℝ) := by
                  rw [abs_of_nonpos (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])]
                  have hsq : 1 / (p : ℝ) ^ 2 ≤ 1 / (2 * (p : ℝ)) := by
                    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
                  have hrew : 2 * (1 / (p : ℝ)) ^ 2 = 2 * (1 / (p : ℝ) ^ 2) := by ring
                  have hrew2 : 2 * (1 / (2 * (p : ℝ))) = 1 / (p : ℝ) := by ring
                  have hrew3 : 1 / (p : ℝ) + 1 / (p : ℝ) = 2 / (p : ℝ) := by ring
                  linarith
                rw [abs_mul, abs_of_nonneg hξ0]
                have h1 : ξ * |Real.log (1 - 1 / (p : ℝ))| ≤ 2 * ξ / (p : ℝ) := by
                  calc ξ * |Real.log (1 - 1 / (p : ℝ))| ≤ ξ * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_left habs hξ0
                    _ = 2 * ξ / (p : ℝ) := by ring
                have hnn : 0 ≤ 12 * ξ / (p : ℝ) ^ 2 := by positivity
                linarith
              · simp only [if_neg h2, if_neg (show ¬ (2 < p ∧ p ∣ N) by tauto), if_pos hgt2, zero_add]
                exact hfndvd p hp hgt2 hdvd
        _ = (∑ p ∈ S, if p = 2 then ξ else 0) +
            (∑ p ∈ S, if 2 < p ∧ p ∣ N then 2 * ξ / (p : ℝ) else 0) +
            (∑ p ∈ S, if 2 < p then 12 * ξ / (p : ℝ) ^ 2 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ ξ + 2 * ξ * sN N + 12 * ξ := by
            have hA : ∑ p ∈ S, (if p = 2 then ξ else 0) ≤ ξ := by
              rw [Finset.sum_ite_eq']
              split_ifs <;> linarith
            have hB : ∑ p ∈ S, (if 2 < p ∧ p ∣ N then 2 * ξ / (p : ℝ) else 0) ≤ 2 * ξ * sN N := by
              rw [← Finset.sum_filter]
              have hrew : ∑ p ∈ S.filter (fun p => 2 < p ∧ p ∣ N), 2 * ξ / (p : ℝ) =
                  (2 * ξ) * ∑ p ∈ S.filter (fun p => 2 < p ∧ p ∣ N), 1 / (p : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
              rw [hrew]
              exact mul_le_mul_of_nonneg_left hsum_dvd (by linarith)
            have hC : ∑ p ∈ S, (if 2 < p then 12 * ξ / (p : ℝ) ^ 2 else 0) ≤ 12 * ξ := by
              rw [← Finset.sum_filter]
              have hrew : ∑ p ∈ S.filter (fun p => 2 < p), 12 * ξ / (p : ℝ) ^ 2 =
                  (12 * ξ) * ∑ p ∈ S.filter (fun p => 2 < p), 1 / (p : ℝ) ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
              rw [hrew]
              exact mul_le_of_le_one_right (by linarith) (sum_inv_sq_ge3_le_one y)
            linarith
        _ = (13 + 2 * sN N) * ξ := by ring
    exact (abs_exp_sub_one_le (hlog_bd.trans hsmall)).trans (by linarith)
  constructor
  · -- Gb N ξ y
    refine hcore (Phib N ξ) ?_ ?_ ?_ ?_
    · intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      unfold Phib
      by_cases h1 : Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N)
      · rw [if_pos h1]
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        have : 0 ≤ ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * (p : ℝ)) := div_nonneg (by nlinarith) (by nlinarith)
        linarith
      · rw [if_neg h1]; split_ifs <;> norm_num
    · unfold Phib; simp [hEv]
    · intro p _ hgt hdvd; unfold Phib
      rw [if_neg (by tauto), if_neg (by omega)]
    · intro p hp hgt hndvd
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hphi : Phib N ξ p = 1 + ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * (p : ℝ)) := by
        unfold Phib; rw [if_pos ⟨hpp, hgt, hndvd⟩]
      rw [hphi]
      set t : ℝ := ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * (p : ℝ))
      have ht0 : 0 ≤ t := div_nonneg (by nlinarith) (by nlinarith)
      have ht_lo : ξ / (p : ℝ) ≤ t := by
        dsimp [t]; rw [div_le_div_iff₀ (by linarith) (by nlinarith)]; nlinarith
      have ht_hi : t ≤ ξ / (p : ℝ) + 3 * ξ / (p : ℝ) ^ 2 := by
        dsimp [t]
        have hdiff : ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * (p : ℝ)) - ξ / (p : ℝ) =
            ξ / (((p : ℝ) - 2) * (p : ℝ)) := by
          field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 2 ≠ 0 by linarith)]; ring
        have h1 : ξ / (((p : ℝ) - 2) * (p : ℝ)) ≤ 3 * ξ / (p : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
          have h3p : (p : ℝ) ^ 2 ≤ 3 * (((p : ℝ) - 2) * (p : ℝ)) := by nlinarith
          have := mul_le_mul_of_nonneg_left h3p hξ0
          linarith
        linarith
      have ht_sq : t ^ 2 ≤ ξ / (p : ℝ) ^ 2 := by
        have h1 : t ≤ 2 * ξ / (p : ℝ) := by
          dsimp [t]; rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
          have h2p : ((p : ℝ) - 1) * (p : ℝ) ≤ 2 * (((p : ℝ) - 2) * (p : ℝ)) := by nlinarith
          have := mul_le_mul_of_nonneg_left h2p hξ0
          linarith
        have h2 := pow_le_pow_left₀ ht0 h1 2
        have h3 : (2 * ξ / (p : ℝ)) ^ 2 = (4 * ξ) * (ξ / (p : ℝ) ^ 2) := by ring
        rw [h3] at h2
        exact h2.trans (mul_le_of_le_one_left (by positivity) (by linarith))
      have hlog1 := log_one_sub_bounds (u := 1 / (p : ℝ)) (by positivity)
        (one_div_le_one_div_of_le (by norm_num) (by linarith))
      have hlog2 := log_one_add_bounds ht0
      have h1 : ξ * (-(1 / (p : ℝ)) - 2 * (1 / (p : ℝ)) ^ 2) ≤ ξ * Real.log (1 - 1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog1.1 hξ0
      have h2 : ξ * Real.log (1 - 1 / (p : ℝ)) ≤ ξ * -(1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog1.2 hξ0
      have hrew1 : ξ * (-(1 / (p : ℝ)) - 2 * (1 / (p : ℝ)) ^ 2) = -(ξ / (p : ℝ)) - 2 * ξ / (p : ℝ) ^ 2 := by ring
      have hrew2 : ξ * -(1 / (p : ℝ)) = -(ξ / (p : ℝ)) := by ring
      have hrew3 : 3 * ξ / (p : ℝ) ^ 2 = 3 * (ξ / (p : ℝ) ^ 2) := by ring
      have hrew4 : 2 * ξ / (p : ℝ) ^ 2 = 2 * (ξ / (p : ℝ) ^ 2) := by ring
      have hrew5 : 12 * ξ / (p : ℝ) ^ 2 = 12 * (ξ / (p : ℝ) ^ 2) := by ring
      rw [hrew1] at h1; rw [hrew2] at h2
      rw [abs_le]; constructor <;> linarith [show 0 ≤ ξ / (p : ℝ) ^ 2 by positivity]
  · -- G N ξ y
    refine hcore (Phi N ξ) ?_ ?_ ?_ ?_
    · intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      unfold Phi
      by_cases h1 : Nat.Prime p ∧ 2 < p ∧ ¬ (p ∣ N)
      · rw [if_pos h1]
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        have : 0 ≤ ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * ((p : ℝ) - ξ)) := div_nonneg (by nlinarith) (by nlinarith)
        linarith
      · rw [if_neg h1]; split_ifs <;> linarith
    · unfold Phi; simp [hEv]
    · intro p _ hgt hdvd; unfold Phi
      rw [if_neg (by tauto), if_neg (by omega)]
    · intro p hp hgt hndvd
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hphi : Phi N ξ p = 1 + ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * ((p : ℝ) - ξ)) := by
        unfold Phi; rw [if_pos ⟨hpp, hgt, hndvd⟩]
      rw [hphi]
      set t : ℝ := ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * ((p : ℝ) - ξ))
      have ht0 : 0 ≤ t := div_nonneg (by nlinarith) (by nlinarith)
      have ht_lo : ξ / (p : ℝ) ≤ t := by
        dsimp [t]; rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
        have h1 : ((p : ℝ) - 2) * ((p : ℝ) - ξ) ≤ ((p : ℝ) - 1) * (p : ℝ) := by nlinarith
        have := mul_le_mul_of_nonneg_left h1 hξ0
        linarith
      have ht_hi : t ≤ ξ / (p : ℝ) + 12 * ξ / (p : ℝ) ^ 2 := by
        dsimp [t]
        have hdiff : ((p : ℝ) - 1) * ξ / (((p : ℝ) - 2) * ((p : ℝ) - ξ)) - ξ / (p : ℝ) =
            ξ * ((p : ℝ) + ((p : ℝ) - 2) * ξ) / ((p : ℝ) * ((p : ℝ) - 2) * ((p : ℝ) - ξ)) := by
          field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 2 ≠ 0 by linarith), (show (p : ℝ) - ξ ≠ 0 by linarith)]
          ring
        have h1 : ξ * ((p : ℝ) + ((p : ℝ) - 2) * ξ) / ((p : ℝ) * ((p : ℝ) - 2) * ((p : ℝ) - ξ)) ≤
            12 * ξ / (p : ℝ) ^ 2 := by
          have hden_pos : 0 < (p : ℝ) * ((p : ℝ) - 2) * ((p : ℝ) - ξ) :=
            mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          have hnum : (p : ℝ) + ((p : ℝ) - 2) * ξ ≤ 2 * (p : ℝ) := by nlinarith
          have hden : (p : ℝ) ^ 3 / 6 ≤ (p : ℝ) * ((p : ℝ) - 2) * ((p : ℝ) - ξ) := by
            have hA : (p : ℝ) / 3 ≤ (p : ℝ) - 2 := by linarith
            have hB : (p : ℝ) / 2 ≤ (p : ℝ) - ξ := by linarith
            have hAB : (p : ℝ) ^ 2 / 6 ≤ ((p : ℝ) - 2) * ((p : ℝ) - ξ) := by nlinarith
            nlinarith
          have hstep1 : ((p : ℝ) + ((p : ℝ) - 2) * ξ) * (p : ℝ) ^ 2 ≤ 12 * ((p : ℝ) * ((p : ℝ) - 2) * ((p : ℝ) - ξ)) := by
            have h2p3 : ((p : ℝ) + ((p : ℝ) - 2) * ξ) * (p : ℝ) ^ 2 ≤ 2 * (p : ℝ) ^ 3 := by
              have := mul_le_mul_of_nonneg_right hnum (sq_nonneg (p : ℝ))
              linarith
            linarith
          have := mul_le_mul_of_nonneg_left hstep1 hξ0
          linarith
        linarith
      have ht_sq : t ^ 2 ≤ 4 * ξ / (p : ℝ) ^ 2 := by
        have h1 : t ≤ 4 * ξ / (p : ℝ) := by
          dsimp [t]; rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
          have hA : (p : ℝ) - 1 ≤ 2 * ((p : ℝ) - 2) := by linarith
          have hB : (p : ℝ) ≤ 2 * ((p : ℝ) - ξ) := by linarith
          have hAB : ((p : ℝ) - 1) * (p : ℝ) ≤ 4 * (((p : ℝ) - 2) * ((p : ℝ) - ξ)) := by nlinarith
          have := mul_le_mul_of_nonneg_left hAB hξ0
          linarith
        have h2 := pow_le_pow_left₀ ht0 h1 2
        have h3 : (4 * ξ / (p : ℝ)) ^ 2 = (4 * ξ) * (4 * ξ / (p : ℝ) ^ 2) := by ring
        rw [h3] at h2
        exact h2.trans (mul_le_of_le_one_left (by positivity) (by linarith))
      have hlog1 := log_one_sub_bounds (u := 1 / (p : ℝ)) (by positivity)
        (one_div_le_one_div_of_le (by norm_num) (by linarith))
      have hlog2 := log_one_add_bounds ht0
      have h1 : ξ * (-(1 / (p : ℝ)) - 2 * (1 / (p : ℝ)) ^ 2) ≤ ξ * Real.log (1 - 1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog1.1 hξ0
      have h2 : ξ * Real.log (1 - 1 / (p : ℝ)) ≤ ξ * -(1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog1.2 hξ0
      have hrew1 : ξ * (-(1 / (p : ℝ)) - 2 * (1 / (p : ℝ)) ^ 2) = -(ξ / (p : ℝ)) - 2 * ξ / (p : ℝ) ^ 2 := by ring
      have hrew2 : ξ * -(1 / (p : ℝ)) = -(ξ / (p : ℝ)) := by ring
      have hrew3 : 4 * ξ / (p : ℝ) ^ 2 = 4 * (ξ / (p : ℝ) ^ 2) := by ring
      have hrew4 : 2 * ξ / (p : ℝ) ^ 2 = 2 * (ξ / (p : ℝ) ^ 2) := by ring
      have hrew5 : 12 * ξ / (p : ℝ) ^ 2 = 12 * (ξ / (p : ℝ) ^ 2) := by ring
      rw [hrew1] at h1; rw [hrew2] at h2
      rw [abs_le]; constructor <;> linarith [show 0 ≤ ξ / (p : ℝ) ^ 2 by positivity]

/-- Bernoulli lower bound `(1 - t) ^ k ≥ 1 - k * t` for `0 ≤ t ≤ 1`. -/
lemma one_sub_pow_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 - (k : ℝ) * t) * (1 - t) ≤ (1 - t) ^ k * (1 - t) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (k : ℝ) * t ^ 2 := by positivity
    nlinarith

/-- Pointwise inequality `piJb j N ≤ piJ j N`. -/
lemma piJb_le_piJ (j N : ℕ) : piJb j N ≤ piJ j N := by
  unfold piJb piJ
  refine Finset.card_le_card fun p hp => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
  refine ⟨hp.1, hp.2.1, ?_⟩
  rw [cardFactors_eq_primeFactors_card_of_squarefree (by omega) hp.2.2.1]
  exact hp.2.2.2


end
end KcOmegaVeryShortAsymptotic.Assembly
