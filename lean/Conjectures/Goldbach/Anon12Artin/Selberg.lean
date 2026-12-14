import Conjectures.QuadraticPrimes.FiSwitchedP6AndLargestPrime

namespace Conjectures.Goldbach.Anon12Artin_aux.Selberg

open Finset

noncomputable section

def divisors (U : ℕ) (S : Finset ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun d => d ≤ U) (fun _ => Classical.propDecidable _)
    (Nat.divisors (∏ q ∈ S, q))

def localMass (density : ℕ → ℝ) (d : ℕ) := ∏ q ∈ d.primeFactors, density q

def normalizer (U : ℕ) (S : Finset ℕ) (density : ℕ → ℝ) :=
  ∑ d ∈ divisors U S, ∏ q ∈ d.primeFactors, density q / (1-density q)

lemma mem_divisors {U d : ℕ} {S : Finset ℕ} :
    d ∈ divisors U S ↔ d ∈ Nat.divisors (∏ q ∈ S, q) ∧ d ≤ U := by
  let : DecidablePred (fun d : ℕ => d ≤ U) := fun _ => Classical.propDecidable _
  exact mem_filter

lemma weights {U : ℕ} {S : Finset ℕ} {density : ℕ → ℝ} (hu : 1 ≤ U)
    (hs : ∀ q ∈ S, q.Prime ∧ 0 < density q ∧ density q < 1) :
    ∃ coeff : ℕ → ℝ, coeff 1 = 1 ∧ (∀ d ∈ divisors U S, |coeff d| ≤ 1) ∧
      (∑ d ∈ divisors U S, ∑ e ∈ divisors U S,
        coeff d * coeff e * localMass density (Nat.lcm d e)) = 1 / normalizer U S density := by
  let : ∀ prop : Prop, Decidable prop := Classical.propDecidable
  let coeff := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) /
    ((∏ q ∈ d.primeFactors, (1-density q)) * normalizer U S density) *
      ∑ e ∈ divisors U S, if e ≤ U/d ∧ Nat.Coprime e d then
        ∏ q ∈ e.primeFactors, density q / (1-density q) else 0
  exact ⟨coeff, FI224.selberg U S density hu hs⟩

variable {α : Type*}

def multiples (points : Finset α) (value : α → ℕ) (d : ℕ) : ℝ :=
  ((points.filter (fun point => d ∣ value point)).card : ℝ)

def score (coeff : ℕ → ℝ) (entries : Finset ℕ) (arg : ℕ) : ℝ :=
  ∑ d ∈ entries, if d ∣ arg then coeff d else 0

lemma score_expand (coeff : ℕ → ℝ) (entries : Finset ℕ) (points : Finset α) (value : α → ℕ) :
    (∑ point ∈ points, score coeff entries (value point) ^ 2) =
      ∑ d ∈ entries, ∑ e ∈ entries, coeff d * coeff e * multiples points value (Nat.lcm d e) := by
  simp only [score, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [multiples, ← sum_boole, mul_sum]
  refine sum_congr rfl fun point _ => ?_
  simp only [Nat.lcm_dvd_iff]
  split_ifs <;> simp_all

lemma score_cover {entries : Finset ℕ} {coeff : ℕ → ℝ} (hone : 1 ∈ entries)
    (hcoeff : coeff 1 = 1) (value : α → ℕ) {points survivors : Finset α}
    (hsub : survivors ⊆ points)
    (hrough : ∀ point ∈ survivors, ∀ d ∈ entries, d ∣ value point → d = 1) :
    (survivors.card : ℝ) ≤ ∑ point ∈ points, score coeff entries (value point) ^ 2 := by
  calc
    _ = ∑ _point ∈ survivors, (1 : ℝ) := by simp
    _ ≤ ∑ point ∈ survivors, score coeff entries (value point) ^ 2 := by
      apply sum_le_sum
      intro point hp
      have he : score coeff entries (value point) = 1 := by
        rw [score, sum_eq_single_of_mem 1 hone, ite_eq_left (one_dvd _), hcoeff]
        intro d hd hne
        exact ite_eq_right (fun hdiv => hne (hrough point hp d hd hdiv))
      rw [he, one_pow]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

lemma weight_error {left right actual expected error : ℝ} (hl : |left| ≤ 1)
    (hr : |right| ≤ 1) (he : |actual - expected| ≤ error) :
    left * right * actual ≤ left * right * expected + error := by
  rw [← sub_le_iff_le_add', ← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) hl).trans hr)).trans he

theorem upper {U : ℕ} {S : Finset ℕ} {density : ℕ → ℝ} (hu : 1 ≤ U)
    (hs : ∀ q ∈ S, q.Prime ∧ 0 < density q ∧ density q < 1)
    {points survivors : Finset α} (value : α → ℕ) (hsub : survivors ⊆ points)
    (hrough : ∀ point ∈ survivors, ∀ d ∈ divisors U S, d ∣ value point → d = 1)
    {main error : ℝ} (herr : 0 ≤ error)
    (hlocal : ∀ d ∈ divisors U S, ∀ e ∈ divisors U S,
      |multiples points value (Nat.lcm d e) - localMass density (Nat.lcm d e) * main| ≤ error) :
    (survivors.card : ℝ) ≤ main / normalizer U S density + (U : ℝ)^2 * error := by
  obtain ⟨coeff,hcoeff,hsmall,hdiag⟩ := weights hu hs
  have hprod : 0 < ∏ q ∈ S, q := prod_pos (fun _ hq => (hs _ hq).1.pos)
  have hone : 1 ∈ divisors U S := by
    rw [mem_divisors, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, hprod.ne'⟩, hu⟩
  have hcard : ((divisors U S).card : ℝ) ≤ U := by
    have hsub' : divisors U S ⊆ Icc 1 U := by
      intro d hd
      obtain ⟨hd', hle⟩ := mem_divisors.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd', hle⟩
    exact Nat.cast_le.mpr (by simpa using card_le_card hsub')
  refine (score_cover hone hcoeff value hsub hrough).trans ?_
  rw [score_expand]
  calc
    _ ≤ ∑ d ∈ divisors U S, ∑ e ∈ divisors U S,
        (coeff d * coeff e * (localMass density (Nat.lcm d e) * main) + error) :=
      sum_le_sum fun d hd => sum_le_sum fun e he =>
        weight_error (hsmall d hd) (hsmall e he) (hlocal d hd e he)
    _ = main / normalizer U S density + ((divisors U S).card : ℝ)^2 * error := by
      simp only [sum_add_distrib, ← mul_assoc, ← sum_mul, sum_const, nsmul_eq_mul, hdiag]
      ring
    _ ≤ _ := by gcongr

end

end Conjectures.Goldbach.Anon12Artin_aux.Selberg
