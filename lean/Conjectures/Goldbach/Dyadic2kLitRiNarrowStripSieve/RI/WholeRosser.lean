import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserPointwise

namespace Dyadic2k.RI
noncomputable section

open Finset

def rosserArithmeticWeight (P : Finset ℕ) (D : ℕ) (t : Bool) : ArithmeticFunction ℝ :=
  ⟨mainRosser P D t, by cases t <;> simp [mainRosser, lowerRosserWeight, upperRosserWeight]⟩

private theorem rosserArithmeticWeight_apply (P : Finset ℕ) (D : ℕ) (t : Bool) (n : ℕ) :
    rosserArithmeticWeight P D t n = mainRosser P D t n := rfl

theorem rosserArithmeticWeight_abs_le_one (P : Finset ℕ) (D : ℕ) (t : Bool) (n : ℕ) :
    |rosserArithmeticWeight P D t n| ≤ 1 := by
  rw [rosserArithmeticWeight_apply, rosser_signed_indicator]
  split <;> simp [abs_pow]

theorem rosserArithmeticWeight_support (P : Finset ℕ) (D : ℕ) (t : Bool)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) {n : ℕ} (hn : rosserArithmeticWeight P D t n ≠ 0) :
    n ∈ (∏ p ∈ P, p).divisors ∧ Odd n ∧ n < D ∧ n.primeFactors ⊆ P := by
  have hpos : rosserPermitted P D t n := by
    by_contra h
    exact hn (by rw [rosserArithmeticWeight_apply, rosser_signed_indicator, ite_eq_right h])
  have hp : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod (fun p hp => (hP p hp).1)
  have hdvd := Nat.mem_divisors.mp hpos.1
  have hodd : Odd (∏ p ∈ P, p) := by
    have hP' : ∀ p ∈ P, Odd p := fun p hp => (hP p hp).2
    clear * - hP'
    induction P using Finset.induction_on with
    | empty => simp
    | insert p P hp ih =>
      rw [prod_insert hp]
      exact (hP' p (mem_insert_self _ _)).mul (ih (fun q hq => hP' q (mem_insert_of_mem hq)))
  have hn' : Odd n := by
    obtain ⟨u, hu⟩ := hdvd.1
    rw [hu] at hodd
    exact (Nat.odd_mul.mp hodd).1
  exact ⟨hpos.1, hn', hpos.2.1, hp ▸ Nat.primeFactors_mono hdvd.1 hdvd.2⟩

def rosserExpansionCost (N r : ℕ) : ℝ :=
  (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ r) *
    (4 * (3 + 2 * Real.log (rosserGridModulus N r)) ^ Fintype.card (RosserRow r))

private theorem rosser_weight_eq_sum_ranks {N D R : ℕ} {b : ℝ} (hb : 0 < b)
    (hN : 1 < N) (hD : D ≤ N) (hR : ⌈1 / b⌉₊ ≤ R)
    (P : Finset ℕ) (t : Bool) (hp : ∀ p ∈ P, p.Prime ∧ (N : ℝ) ^ b ≤ p) (n : ℕ) :
    mainRosser P D t n = ∑ r : Fin (R + 1), (-1 : ℝ) ^ r.val * (rosserDegreeCount P r.val D t n).re := by
  classical
  let main := fun r : ℕ => (-1 : ℝ) ^ r * (rosserDegreeCount P r D t n).re
  change _ = ∑ r : Fin (R + 1), main r.val
  rw [Fin.sum_univ_eq_sum_range main]
  have hpr (p : ℕ) (hp' : p ∈ P) := (hp p hp').1
  simp_rw [main, ← rosser_degree_eq_count P D _ n t hpr]
  by_cases hn : rosserPermitted P D t n
  · obtain ⟨x, hx, htx, _⟩ := permitted_tuple_exists hpr hn rfl
    have hcard := (rosser_tuple_rank_le hb hN hD (fun i => (hp _ (hx i)).2) htx).trans hR
    rw [sum_eq_single_of_mem n.primeFactors.card (mem_range.mpr (by omega))]
    · simp
    · exact fun r _ hr => ite_eq_right (fun he => hr he.symm)
  · rw [rosser_signed_indicator, ite_eq_right hn] at *
    simp

/-- A full Rosser coefficient supported on primes bounded below by a fixed
    power of `N` has the finite, real two-factor expansion. The initial seed
    may incorporate a small-prime weight and a switching-prime mark. -/
theorem seeded_rosser_real_split {N D R A B u J : ℕ} {b : ℝ} (hb : 0 < b)
    (hD : 2 ≤ D) (hDN : D ≤ N) (hR : ⌈1 / b⌉₊ ≤ R)
    (t : Bool) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ (N : ℝ) ^ b ≤ p ∧ p ≤ N)
    (hhead : t = false → ∀ p ∈ P, p ^ 2 ≤ D)
    (hlevel : u * (2 ^ (R + 2) * D) ≤ A * B)
    (seed : ArithmeticFunction ℝ) (S : Finset ℕ) (hu : u ≤ A) (hB : 1 ≤ B)
    (hseed : ∀ n, u < n → seed n = 0) (hseedBound : ∀ n, |seed n| ≤ (n.divisors.card : ℝ) ^ J) :
    RealBilinearExpansion S (↑(seed * rosserArithmeticWeight P D t) : ℕ → ℝ) A B (J + R + 1)
      (∑ r : Fin (R + 1), rosserExpansionCost N r.val) := by
  classical
  let seed' : ArithmeticFunction ℂ := ⟨fun n => (seed n : ℂ), by simp⟩
  let c (r : Fin (R + 1)) (n : ℕ) :=
    (∑ d ∈ n.divisors, seed' d * rosserDegreeCount P r.val D t (n / d)).re
  let c' (r : Fin (R + 1)) (n : ℕ) := (-1 : ℝ) ^ r.val * c r n
  have hseed' (n : ℕ) (hn : u < n) : seed' n = 0 := by
    change (seed n : ℂ) = 0
    simp [hseed n hn]
  have hseedBound' (n : ℕ) : ‖seed' n‖ ≤ (n.divisors.card : ℝ) ^ J := by
    change ‖(seed n : ℂ)‖ ≤ _
    simpa [Complex.norm_real, Real.norm_eq_abs] using hseedBound n
  have hbox (r : Fin (R + 1)) : RealBilinearExpansion S (c' r) A B (J + R + 1)
      (rosserExpansionCost N r.val) := by
    have hr : r.val ≤ R := by omega
    have hlevel' : u * (2 ^ (r.val + 2) * D) ≤ A * B := by
      exact (Nat.mul_le_mul_left u (Nat.mul_le_mul_right D
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)))).trans hlevel
    have he := rosser_degree_real_split (r := r.val) t P hD hDN
      (fun p hp' => ⟨(hp p hp').1, (hp p hp').2.2⟩) hhead hlevel' seed' S hu hB hseed' hseedBound'
    change RealBilinearExpansion S (c r) A B (J + r.val + 1) (rosserExpansionCost N r.val) at he
    have he' := he.exponent_mono (by omega : 0 < J + r.val + 1) (by omega : J + r.val + 1 ≤ J + R + 1)
    simpa [c', abs_pow] using he'.scale ((-1 : ℝ) ^ r.val)
  apply (realBilinearExpansion_sum c' (fun r => rosserExpansionCost N r.val) hbox).congr
  intro n _
  rw [convolution_apply]
  simp only [rosserArithmeticWeight_apply, c', c, Complex.re_sum]
  simp_rw [rosser_weight_eq_sum_ranks hb (by omega : 1 < N) hDN hR P t
    (fun p hp' => ⟨(hp p hp').1, (hp p hp').2.1⟩), mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro d _
  change seed d * ((-1 : ℝ) ^ r.val * (rosserDegreeCount P r.val D t (n / d)).re) =
    (-1 : ℝ) ^ r.val * ((seed d : ℂ) * rosserDegreeCount P r.val D t (n / d)).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

end
end Dyadic2k.RI
