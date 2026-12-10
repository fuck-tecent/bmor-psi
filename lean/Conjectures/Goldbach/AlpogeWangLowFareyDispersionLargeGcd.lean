import Mathlib

/-!
# Large common divisors in the shifted dispersion sum

For the positive shift of Wang, Hexagon §5.1, charge each pair to
its actual gcd. It divides both n and f. We may then discard the
pair condition and sum the resulting majorant over multiples of g.
-/

open Finset

namespace LowFareyDispersion

private lemma short_sum {s : Finset ℕ} {T : ℕ} (hs : s.card ≤ T)
    {F : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ d ∈ s, ‖F d‖ ≤ B) :
    ‖∑ d ∈ s, F d‖ ≤ (T : ℝ) * B := by
  refine (norm_sum_le_of_le s (n := fun _ => B) h).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hB

private lemma multiples {f N g K : ℕ} (hK : 0 < K) (hg : K < g) :
    (((Icc (f+1) N).filter (fun n => g ∣ n)).card : ℝ) ≤ (N : ℝ) / K := by
  have gp : 0 < g := hK.trans hg
  have hcard : ((Icc (f+1) N).filter (fun n => g ∣ n)).card ≤ (Icc 1 (N/g)).card := by
    refine card_le_card_of_injOn (fun n => n / g) ?_ ?_
    · intro n hn
      obtain ⟨h, hd⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp h
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) gp, Nat.div_le_div_right hu⟩
    · intro n hn m hm he
      have hn' := (mem_filter.mp hn).2
      have hm' := (mem_filter.mp hm).2
      change n / g = m / g at he
      exact (Nat.div_mul_cancel hn').symm.trans
        ((congrArg (· * g) he).trans (Nat.div_mul_cancel hm'))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  apply (le_div_iff₀ (by positivity : (0:ℝ) < K)).mpr
  exact_mod_cast (Nat.mul_le_mul hcard hg.le).trans (Nat.div_mul_le_self N g)

end LowFareyDispersion

open LowFareyDispersion

theorem Conjectures.Goldbach.AlpogeWangLowFareyDispersionLargeGcd : (by
  classical
  exact
    ∀ (N D f K T : ℕ) (B : ℝ) (a : ℕ → ℕ → ℂ),
      0 < f → 0 < K → 0 ≤ B →
      (∀ n ∈ Finset.Icc 1 N, n.divisors.card ≤ T) →
      (∀ d n : ℕ, ‖a d n‖ ≤ B) →
      ‖∑ n ∈ Finset.Icc (f+1) N,
        ∑ d₁ ∈ (Finset.Icc 1 D).filter (fun d => d ∣ n),
          ∑ d₂ ∈ (Finset.Icc 1 D).filter
            (fun d => d ∣ n-f ∧ K < Nat.gcd d₁ d),
            a d₁ n * star (a d₂ (n-f))‖ ≤
        (N : ℝ) * (f.divisors.card : ℝ) * (T : ℝ)^2 * B^2 / (K : ℝ)) := by

  classical
  intro N D f K T B a hf hk _ hT ha
  let M (n g : ℕ) := if K < g ∧ g ∣ n then B^2 else 0
  have hM (n g : ℕ) : 0 ≤ M n g := by unfold M; split <;> positivity
  have hrow (g : ℕ) :
      ∑ n ∈ Icc (f+1) N, M n g ≤ (N : ℝ) / K * B^2 := by
    by_cases hg : K < g
    · simp only [M, hg, true_and]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (multiples hk hg) (sq_nonneg _)
    · simp only [M, hg, false_and, ↓reduceIte, sum_const_zero]
      positivity
  refine (norm_sum_le_of_le _ (n := fun n =>
    (T : ℝ) * (T * ∑ g ∈ f.divisors, M n g)) ?_).trans ?_
  · intro n hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn
    have hpos : 0 ≤ ∑ g ∈ f.divisors, M n g := sum_nonneg (fun g _ => hM n g)
    apply short_sum _ (mul_nonneg (Nat.cast_nonneg _) hpos)
    · intro d hd
      have hd' := (mem_filter.mp hd).2
      apply short_sum _ hpos
      · intro e he
        obtain ⟨he', hg⟩ := (mem_filter.mp he).2
        have gn := dvd_trans (Nat.gcd_dvd_left d e) hd'
        have gm := dvd_trans (Nat.gcd_dvd_right d e) he'
        have gf : Nat.gcd d e ∣ f := by
          simpa only [Nat.sub_sub_self (show f ≤ n by omega)] using Nat.dvd_sub gn gm
        have gi := Nat.mem_divisors.mpr ⟨gf, hf.ne'⟩
        refine le_trans ?_ (single_le_sum (f := M n) (fun g _ => hM n g) gi)
        rw [norm_mul, norm_star]
        simp only [M, hg, gn, and_self, ↓reduceIte, sq]
        exact mul_le_mul (ha _ _) (ha _ _) (norm_nonneg _) ((norm_nonneg _).trans (ha d n))
      · refine le_trans (card_le_card ?_) (hT (n-f) (mem_Icc.mpr (by omega)))
        intro e he
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2.1, by omega⟩
    · refine le_trans (card_le_card ?_) (hT n (mem_Icc.mpr (by omega)))
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩
  · rw [← mul_sum, ← mul_sum, sum_comm]
    have h := sum_le_sum (s := f.divisors) (fun g _ => hrow g)
    rw [sum_const, nsmul_eq_mul] at h
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (Nat.cast_nonneg T)) (Nat.cast_nonneg T)).trans_eq ?_
    ring
