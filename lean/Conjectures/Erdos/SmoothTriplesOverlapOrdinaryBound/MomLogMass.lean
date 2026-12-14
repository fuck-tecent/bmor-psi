import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBasic

namespace OrdinaryPairInput
open Finset

private lemma prime_sum_bound (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d)
    (hp : ∀ p d : ℕ, p.Prime → p ∣ d → g d ≤ g (d/p))
    (Y : ℝ) (hy : 1 ≤ Y) :
    (∑ d ∈ Icc 1 ⌊Y⌋₊, ∑ p ∈ d.primeFactors, g d * Real.log (p:ℝ)) ≤
      ∑ m ∈ Icc 1 ⌊Y⌋₊, ∑ p ∈ primes (Y / m), g m * Real.log (p:ℝ) := by
  rw [sum_sigma', sum_sigma']
  apply sum_le_sum_of_injOn (fun z : Σ _ : ℕ, ℕ => ⟨z.1 / z.2, z.2⟩)
  · rintro ⟨d,p⟩ hd ⟨e,q⟩ he h
    have hdp := Nat.dvd_of_mem_primeFactors (mem_sigma.mp hd).2
    have heq := Nat.dvd_of_mem_primeFactors (mem_sigma.mp he).2
    have hpq : p = q := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) h
    subst q
    have hm : d / p = e / p := congrArg Sigma.fst h
    have hde : d = e := by
      simpa only [Nat.div_mul_cancel hdp, Nat.div_mul_cancel heq] using
        congrArg (fun x => x*p) hm
    subst e
    rfl
  · intro z hz
    obtain ⟨⟨d,p⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hd,hp'⟩ := mem_sigma.mp h
    have hpr := Nat.prime_of_mem_primeFactors hp'
    have hm := Nat.div_pos (Nat.le_of_mem_primeFactors hp') hpr.pos
    have hdY := (mem_Icc.mp hd).2
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm, (Nat.div_le_self _ _).trans hdY⟩, ?_⟩
    change p ∈ primes (Y / ((d / p : ℕ) : ℝ))
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor ?_⟩, hpr⟩
    apply (le_div_iff₀ (by positivity : 0 < ((d / p : ℕ) : ℝ))).mpr
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp')]
    exact (Nat.cast_le.mpr hdY).trans (Nat.floor_le (by linarith))
  · rintro ⟨d,p⟩ h
    have hpf := (mem_sigma.mp h).2
    have hpr := Nat.prime_of_mem_primeFactors hpf
    exact mul_le_mul_of_nonneg_right (hp p d hpr (Nat.dvd_of_mem_primeFactors hpf))
      (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))
  · rintro ⟨m,p⟩ h _
    have hpr := (mem_filter.mp (mem_sigma.mp h).2).2
    exact mul_nonneg (hg m) (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))

theorem log_mass (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d) (hs : ∀ d, ¬Squarefree d → g d = 0)
    (hp : ∀ p d : ℕ, p.Prime → p ∣ d → g d ≤ g (d/p))
    (Y A C : ℝ) (hy : 1 ≤ Y) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (he : ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, g d / d ≤ C)
    (ht : ∀ x : ℝ, 1 ≤ x → ∑ p ∈ primes x, Real.log (p:ℝ) ≤ A*x) :
    ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, g d * Real.log (d:ℝ) ≤ A*C*Y := by
  have hy0 : 0 ≤ Y := by linarith
  calc
    _ = ∑ d ∈ Icc 1 ⌊Y⌋₊, ∑ p ∈ d.primeFactors, g d * Real.log (p:ℝ) := by
      refine sum_congr rfl fun d _ => ?_
      by_cases hd : Squarefree d
      · have hn : ∀ p ∈ d.primeFactors, (p:ℝ) ≠ 0 :=
          fun p h => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero
        rw [← mul_sum, ← Real.log_prod hn, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
      · simp [hs d hd]
    _ ≤ ∑ m ∈ Icc 1 ⌊Y⌋₊, ∑ p ∈ primes (Y/m), g m * Real.log (p:ℝ) :=
      prime_sum_bound g hg hp Y hy
    _ ≤ A * (∑ m ∈ Icc 1 ⌊Y⌋₊, g m / m) * Y := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
      have hdiv : 1 ≤ Y / m :=
        (one_le_div (by positivity : 0 < (m:ℝ))).mpr
          ((Nat.cast_le.mpr hm2).trans (Nat.floor_le hy0))
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (ht _ hdiv) (hg m)).trans (le_of_eq (by ring))
    _ ≤ A*C*Y := by
      apply mul_le_mul_of_nonneg_right _ hy0
      rw [mul_comm A, mul_comm A C]
      exact mul_le_mul he le_rfl ha hc

end OrdinaryPairInput
