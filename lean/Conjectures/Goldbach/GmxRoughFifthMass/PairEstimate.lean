import Conjectures.Goldbach.GmxRoughFifthMass.CharacterTensor

/-!
The charge of a pair of squarefree coordinates

We tensor once at each prime of the union, using the squared local
spectrum on the intersection. A prime belonging to just one support
annihilates the principal coefficient. The level divides `q * d s * d t`.
-/

noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass
open Finset Real Rows

namespace Fourier
open Sieve

/-- Real form of the character estimate for an expansion on units.
Smoothness puts every rough base in the domain of that expansion. -/
theorem Spectrum.pay_real {n m : ℕ} [NeZero m] {f : ℕ → ℝ} {a L : ℝ}
    (h : Spectrum m f a L) (hn : 442414 < n) (hm : smooth n m) :
    |(∑ b ∈ bases n, weight n b * f b) - (n : ℝ) * a| ≤
      L * (31 / 10 * √(n : ℝ) * max 1 (log m)) := by
  obtain ⟨A, hA, hL, hf⟩ := h
  have he := pay hn hm (fun b => (f b : ℂ)) A
    (fun b hb => hf b (smooth_coprime hm (mem_filter.mp hb).2))
  rw [hA] at he
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  exact he.trans (mul_le_mul_of_nonneg_right hL (by positivity))

end Fourier

namespace Sieve
open Conjectures.Goldbach.GmxRoughFifthMass.Fourier

/-- The basis indexed by a set of earlier primes. -/
def basis (n : ℕ) (s : Finset ℕ) (b : ℕ) : ℝ := ∏ p ∈ s, rowFactor n p b

variable {n q b : ℕ} {s t : Finset ℕ}

lemma basis_eq_one (hq : q ∈ moduli n) (hs : s ∈ supports q)
    (h : ∀ p ∈ moduli n, p < q → ¬bad n p b) : basis n s b = 1 :=
  prod_eq_one fun p hp =>
    rowFactor_of_not_bad (h p (mem_moduli_of_mem hq hs hp) (lt_of_mem hs hp))

/-- Both basis values and norm bounds multiply with the same multiplicities. -/
private lemma prod_with_repetitions (s t : Finset ℕ) (f : ℕ → ℝ) :
    (∏ p ∈ s ∪ t, if p ∈ s ∩ t then f p ^ 2 else f p) =
      (∏ p ∈ s, f p) * (∏ p ∈ t, f p) := by
  have he : (s ∪ t).filter (fun p => p ∈ s ∩ t) = s ∩ t := by
    ext p
    simp only [mem_filter, mem_union, mem_inter]
    tauto
  have h := prod_filter (s := s ∪ t) (fun p => p ∈ s ∩ t) f
  rw [he] at h
  rw [← prod_union_inter, h, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  split <;> simp [pow_two]

private lemma prod_principal (s t : Finset ℕ) :
    (∏ p ∈ s ∪ t, if p ∈ s ∩ t then (p : ℝ) - 2 else 0) =
      if s = t then c s else 0 := by
  by_cases hst : s = t
  · subst t
    rw [union_idempotent, inter_self, ite_eq_left rfl, c]
    exact prod_congr rfl fun _ hp => ite_eq_left hp
  have h : ¬s ∪ t ⊆ s ∩ t := by
    rw [union_subset_iff, subset_inter_iff, subset_inter_iff]
    exact fun h => hst (Subset.antisymm h.1.2 h.2.1)
  obtain ⟨p, hp, hp'⟩ := not_subset.mp h
  rw [ite_eq_right hst]
  exact prod_eq_zero hp (ite_eq_right hp')

theorem basis_pair_spectrum (n : ℕ) (hs : s ∈ supports q) (ht : t ∈ supports q) :
    Spectrum (d (s ∪ t)) (fun b => basis n s b * basis n t b)
      (if s = t then c s else 0) (c s * c t) := by
  have hu := union_mem_supports hs ht
  have h := product_expansion (s ∪ t) (fun _ hp => prime_of_mem hu hp)
    (fun p b => if p ∈ s ∩ t then rowFactor n p b ^ 2 else rowFactor n p b)
    (fun p => if p ∈ s ∩ t then (p : ℝ) - 2 else 0)
    (fun p => if p ∈ s ∩ t then ((p : ℝ) - 2) ^ 2 else (p : ℝ) - 2) (by
      intro p hp
      by_cases hpt : p ∈ s ∩ t
      · simp only [ite_eq_left hpt]
        exact local_square_spectrum n (prime_of_mem hu hp) (three_le_of_mem hu hp)
      · simp only [ite_eq_right hpt]
        exact local_single_spectrum n (prime_of_mem hu hp))
  rw [prod_principal, prod_with_repetitions s t (fun p => (p : ℝ) - 2)] at h
  have he (b : ℕ) := prod_with_repetitions s t (fun p => rowFactor n p b)
  simp only [he] at h
  exact h

theorem pair_spectrum (n : ℕ) (hq : q.Prime) (hs : s ∈ supports q) (ht : t ∈ supports q) :
    Spectrum (q * d (s ∪ t)) (fun b => hit n q b * (basis n s b * basis n t b))
      (1 / ((q : ℝ) - 1) * (if s = t then c s else 0)) (c s * c t) := by
  have hu := union_mem_supports hs ht
  let : NeZero q := ⟨hq.ne_zero⟩
  let : NeZero (d (s ∪ t)) := ⟨(d_pos hu).ne'⟩
  have h := tensor_expansion (coprime_d hq hu)
    (local_indicator_spectrum n hq) (basis_pair_spectrum n hs ht)
  rwa [one_mul] at h

private lemma pair_log (hq : 3 ≤ q) (hs : s ∈ supports q) (ht : t ∈ supports q) :
    max 1 (log ((q * d (s ∪ t) : ℕ) : ℝ)) ≤ log ((q : ℝ) * d s * d t) := by
  have hd : q * d (s ∪ t) ∣ q * d s * d t := by
    rw [mul_assoc]
    exact Nat.mul_dvd_mul_left q (d_union_dvd s t)
  have h3 : (3 : ℝ) ≤ ((q * d (s ∪ t) : ℕ) : ℝ) := by
    exact_mod_cast hq.trans (Nat.le_mul_of_pos_right q (d_pos (union_mem_supports hs ht)))
  have hp : (0 : ℝ) < ((q * d (s ∪ t) : ℕ) : ℝ) := by linarith
  rw [max_eq_right ((le_log_iff_exp_le hp).mpr (by linarith [Real.exp_one_lt_d9]))]
  have hq' : 0 < q := by omega
  have hpos := Nat.mul_pos (Nat.mul_pos hq' (d_pos hs)) (d_pos ht)
  exact Real.log_le_log hp (by exact_mod_cast Nat.le_of_dvd hpos hd)

/-- Absolute error, with the level replaced by the (possibly larger) product
`q d e`. This convention permits exact symmetrization in the quadratic sum. -/
theorem pair_error (hn : 442414 < n) (hq : q ∈ moduli n)
    (hs : s ∈ supports q) (ht : t ∈ supports q) :
    |(∑ b ∈ bases n, weight n b * (hit n q b * (basis n s b * basis n t b))) -
      (n : ℝ) * (1 / ((q : ℝ) - 1) * (if s = t then c s else 0))| ≤
    (n : ℝ) * (Tail.principal (log n) * (c s * c t) * log ((q : ℝ) * d s * d t)) := by
  obtain ⟨h3, hp, h5⟩ := mem_moduli_iff.mp hq
  have hu := union_mem_supports hs ht
  let : NeZero (q * d (s ∪ t)) := ⟨(Nat.mul_pos hp.pos (d_pos hu)).ne'⟩
  have hm : smooth n (q * d (s ∪ t)) := by
    intro p hpr hd
    rcases hpr.dvd_mul.mp hd with hd | hd
    · rwa [(Nat.prime_dvd_prime_iff_eq hpr hp).mp hd]
    · exact smooth_d hq hu p hpr hd
  have hn' : 0 < n := by omega
  have hscale : (n : ℝ) * Tail.principal (log n) = 31 / 10 * √(n : ℝ) := by
    rw [Tail.principal, mul_left_comm, ← Source.half_log hn']
    congr 1
    conv_lhs => lhs; rw [← exp_log (by exact_mod_cast hn' : (0 : ℝ) < n)]
    rw [← exp_add]
    congr 1
    ring
  refine ((pair_spectrum n hp hs ht).pay_real hn hm).trans ?_
  calc
    _ ≤ c s * c t * (31 / 10 * √(n : ℝ) * log ((q : ℝ) * d s * d t)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pair_log h3 hs ht) (by positivity))
        (mul_nonneg (c_pos hs).le (c_pos ht).le)
    _ = _ := by rw [← hscale]; ring

/-- Upper bound for one summand of the expanded square, before multiplying
by the two nonnegative vector entries. -/
theorem pair_upper (hn : 442414 < n) (hq : q ∈ moduli n)
    (hs : s ∈ supports q) (ht : t ∈ supports q) :
    (∑ b ∈ bases n, weight n b * (hit n q b * (basis n s b * basis n t b))) ≤
      (n : ℝ) * (1 / ((q : ℝ) - 1) * (if s = t then c s else 0) +
        Tail.principal (log n) * (c s * c t) * log ((q : ℝ) * d s * d t)) := by
  rw [mul_add, ← sub_le_iff_le_add']
  exact (le_abs_self _).trans (pair_error hn hq hs ht)

end Sieve
end Conjectures.Goldbach.GmxRoughFifthMass
