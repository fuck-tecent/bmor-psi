import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomMomentDefs

namespace OrdinaryPairInput
open Finset
noncomputable section

def oneCount (k : ℕ) (X : ℝ) :=
  ∑ p ∈ primes X, (u X p)^k * (⌊X / p⌋₊:ℝ) / X

def twoCount (X : ℝ) :=
  ∑ p ∈ primes X, ∑ q ∈ primes (X/p), if p = q then (0:ℝ) else
    (u X p)^2 * (u X q)^2 * (⌊X / (p*q : ℝ)⌋₊:ℝ) / X

private lemma multiples (X c : ℝ) (d : ℕ) :
    (∑ n ∈ Icc 1 ⌊X⌋₊, if d ∣ n then c else 0) = c * (⌊X / d⌋₊ : ℝ) := by
  have he : ((Icc 1 ⌊X⌋₊).filter fun n => d ∣ n) =
      ((range ⌊X⌋₊.succ).filter fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  rw [← sum_filter, sum_const, he, Nat.card_multiples', nsmul_eq_mul,
    Nat.floor_div_natCast, mul_comm]

private lemma expandT {X : ℝ} (hx : 1 < X) {n : ℕ} (hn : n ∈ Icc 1 ⌊X⌋₊) :
    T X n = ∑ p ∈ primes X, if p ∣ n then (u X p)^2 else 0 := by
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have he : n.primeFactors = (primes X).filter fun p => p ∣ n := by
    ext p
    rw [Nat.mem_primeFactors, mem_filter, primes, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hp,hpn,_⟩
      exact ⟨⟨⟨hp.two_le, Nat.le_floor ((Nat.cast_le.mpr ((Nat.le_of_dvd hn1 hpn).trans hn2)).trans
        (Nat.floor_le (by linarith)))⟩,hp⟩,hpn⟩
    · rintro ⟨⟨_,hp⟩,hpn⟩
      exact ⟨hp,hpn,by omega⟩
  rw [T, he, sum_filter]

theorem count_one (X : ℝ) (hx : 1 < X) : avg X (T X) = oneCount 2 X := by
  unfold avg oneCount
  rw [sum_congr rfl (fun n hn => expandT hx hn), sum_comm, sum_div]
  exact sum_congr rfl fun p _ => by rw [multiples]

private lemma squareRow {X : ℝ} {p : ℕ} (hp : p ∈ primes X) (n : ℕ) :
    (if p ∣ n then (u X p)^2 else 0) *
      (∑ q ∈ primes X, if q ∣ n then (u X q)^2 else 0) =
    (if p ∣ n then (u X p)^4 else 0) +
      ∑ q ∈ primes X, if p = q then (0:ℝ) else
        if p*q ∣ n then (u X p)^2 * (u X q)^2 else 0 := by
  rw [mul_sum]
  have hd : (if p ∣ n then (u X p)^4 else 0) =
      ∑ q ∈ primes X, if p = q then (if p ∣ n then (u X p)^4 else 0) else 0 := by
    simp [hp]
  rw [hd, ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  by_cases e : p = q
  · subst q
    by_cases h : p ∣ n <;> simp [h]
    ring
  have he : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => ((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr e).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases h : p ∣ n <;> by_cases j : q ∣ n <;> simp [e, he, h, j]

private lemma offRow {X : ℝ} {p : ℕ} (hp : p ∈ primes X) :
    (∑ n ∈ Icc 1 ⌊X⌋₊, ∑ q ∈ primes X, if p = q then (0:ℝ) else
        if p*q ∣ n then (u X p)^2 * (u X q)^2 else 0) / X =
      ∑ q ∈ primes (X/p), if p = q then (0:ℝ) else
        (u X p)^2 * (u X q)^2 * (⌊X / (p*q : ℝ)⌋₊:ℝ) / X := by
  have hp0 := (mem_filter.mp hp).2.pos
  have sub : primes (X/p) ⊆ primes X := by
    intro q hq
    obtain ⟨h,hq⟩ := mem_filter.mp hq
    rw [mem_Icc, Nat.floor_div_natCast] at h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1,h.2.trans (Nat.div_le_self _ _)⟩, hq⟩
  rw [sum_comm, sum_div]
  symm
  refine (sum_subset sub ?_).trans ?_
  · intro q hq hno
    have hlt : ⌊X⌋₊ / p < q := by
      by_contra! hl
      exact hno (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_filter.mp hq).2.two_le,
        by rwa [Nat.floor_div_natCast]⟩, (mem_filter.mp hq).2⟩)
    have hzero : ⌊X / (p*q : ℝ)⌋₊ = 0 := by
      rw [← Nat.cast_mul, Nat.floor_div_natCast, ← Nat.div_div_eq_div_mul]
      exact Nat.div_eq_of_lt hlt
    simp [hzero]
  · refine sum_congr rfl fun q _ => ?_
    by_cases h : p = q
    · simp [h]
    · simp only [ite_eq_right h, multiples, Nat.cast_mul]

theorem count_two (X : ℝ) (hx : 1 < X) :
    avg X (fun n => T X n ^ 2) = oneCount 4 X + twoCount X := by
  have e (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) :
      T X n ^ 2 = ∑ p ∈ primes X, ((if p ∣ n then (u X p)^4 else 0) +
        ∑ q ∈ primes X, if p = q then (0:ℝ) else
          if p*q ∣ n then (u X p)^2 * (u X q)^2 else 0) := by
    rw [sq, expandT hx hn, sum_mul]
    exact sum_congr rfl fun _ hp => squareRow hp n
  unfold avg oneCount twoCount
  rw [sum_congr rfl e, sum_comm, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_add_distrib, add_div, multiples, offRow hp]

end
end OrdinaryPairInput
