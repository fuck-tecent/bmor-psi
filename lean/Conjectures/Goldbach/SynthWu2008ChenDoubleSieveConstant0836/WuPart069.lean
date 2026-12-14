import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart064
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart066

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLabelledPhysicalSieve

namespace Wu2008DoubleSieve.LabelledPhysical

open Finset

open scoped Classical

open AnalyticNumberTheory.Sieve

open MathlibNt.SieveTheory.SwitchingPrinciple MathlibNt.SieveTheory.LinearSieve

variable {α : Type*}

structure Family (α : Type*) (N : ℕ) where
  labels : Finset α
  weight : α → ℝ
  cofactor : α → ℕ
  lower : α → ℝ
  upper : α → ℝ
  weight_nonneg : ∀ c ∈ labels, 0 ≤ weight c
  geometry : ∀ c ∈ labels, 0 < cofactor c ∧ 2 ≤ lower c ∧
    lower c ≤ upper c ∧ (cofactor c : ℝ) * upper c ≤ N

namespace Family

variable {N : ℕ} (L : Family α N)

noncomputable def primes (c : α) : Finset ℕ :=
  omega3ProfilePrimes N (L.lower c) (L.upper c)

noncomputable def mass : ℝ := ∑ c ∈ L.labels, L.weight c * (L.primes c).card

noncomputable def sifted (Z : ℝ) : ℝ := ∑ c ∈ L.labels, L.weight c *
  (((L.primes c).filter (fun p => Sifted N (N - L.cofactor c * p) Z)).card : ℝ)

noncomputable def weightAt (b : ℕ) : ℝ := ∑ c ∈ L.labels, L.weight c *
  (((L.primes c).filter (fun p => N - L.cofactor c * p = b)).card : ℝ)

noncomputable def apCount (c : α) (q : ℕ) : ℕ :=
  ((L.primes c).filter (fun p => Nat.ModEq q (L.cofactor c * p) N)).card

noncomputable def reduced (q : ℕ) : ℝ :=
  ∑ c ∈ L.labels.filter (fun c => (L.cofactor c).Coprime q),
    L.weight c * omega3ProfileError N q (L.cofactor c) (L.lower c) (L.upper c)

noncomputable def missing (q : ℕ) : ℝ :=
  ∑ c ∈ L.labels.filter (fun c => ¬(L.cofactor c).Coprime q),
    L.weight c * (L.primes c).card

noncomputable def R1 (D : ℕ) (Z : ℝ) : ℝ :=
  ∑ q ∈ omega3SieveModuli N D Z, (3 : ℝ) ^ q.primeFactors.card * |L.reduced q|

noncomputable def R2 (D : ℕ) (Z : ℝ) : ℝ :=
  ∑ q ∈ omega3SieveModuli N D Z,
    ((3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)) * L.missing q

noncomputable def sieve (he : Even N) (Z : ℝ) : BoundingSieve where
  support := range (N + 1)
  prodPrimes := ordinarySievePrimeProduct N Z
  prodPrimes_squarefree := ordinarySievePrimeProduct_squarefree _ _
  weights := L.weightAt
  weights_nonneg := fun _ => sum_nonneg fun c hc =>
    mul_nonneg (L.weight_nonneg c hc) (Nat.cast_nonneg _)
  totalMass := L.mass
  nu := goldbachNu
  nu_mult := goldbachNu_isMultiplicative
  nu_pos_of_prime := fun _ hp _ => goldbachNu_pos_of_prime hp
  nu_lt_one_of_prime := fun _ hp hd => goldbachNu_lt_one_of_prime hp
    (ordinarySievePrimeProduct_prime_gt_two he Z hp hd)

theorem output_test (f : ℕ → ℝ) :
    (∑ b ∈ range (N + 1), L.weightAt b * f b) =
      ∑ c ∈ L.labels, L.weight c * ∑ p ∈ L.primes c, f (N - L.cofactor c * p) := by
  unfold weightAt
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have hb : N - L.cofactor c * p ∈ range (N + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  rw [sum_eq_single (N - L.cofactor c * p)]
  · simp
  · intro b _ hn
    simp [Ne.symm hn]
  · exact fun hn => (hn hb).elim

theorem output_le {c : α} (hc : c ∈ L.labels) {p : ℕ} (hp : p ∈ L.primes c) :
    L.cofactor c * p ≤ N := by
  have hupper := (mem_filter.mp hp).2.2.2
  exact_mod_cast (mul_le_mul_of_nonneg_left hupper
    (Nat.cast_nonneg (L.cofactor c))).trans (L.geometry c hc).2.2.2

theorem apCount_eq_divisible {c : α} (hc : c ∈ L.labels) (q : ℕ) :
    L.apCount c q = ((L.primes c).filter (fun p => q ∣ N - L.cofactor c * p)).card := by
  apply congrArg Finset.card
  exact filter_congr fun p hp => Nat.modEq_iff_dvd' (L.output_le hc hp)

theorem apCount_zero {c : α} (hc : c ∈ L.labels) {q : ℕ}
    (hq : q.Coprime N) (hbad : ¬(L.cofactor c).Coprime q) : L.apCount c q = 0 := by
  rw [L.apCount_eq_divisible hc]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp, hdiv⟩ := mem_filter.mp hp
  have hgN : (L.cofactor c).gcd q ∣ N := by
    have hsub := (Nat.gcd_dvd_right (L.cofactor c) q).trans hdiv
    have hmul := (Nat.gcd_dvd_left (L.cofactor c) q).trans (dvd_mul_right (L.cofactor c) p)
    simpa only [Nat.sub_add_cancel (L.output_le hc hp)] using dvd_add hsub hmul
  have hg1 := Nat.dvd_gcd (Nat.gcd_dvd_right (L.cofactor c) q) hgN
  rw [hq.gcd_eq_one] at hg1
  exact hbad (Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hg1))

theorem sieve_sifted (he : Even N) (Z : ℝ) :
    (L.sieve he Z).siftedSum = L.sifted Z := by
  have h := L.output_test (fun b => if (ordinarySievePrimeProduct N Z).Coprime b then 1 else 0)
  simp only [BoundingSieve.siftedSum, sieve, sifted, sifted_iff_product_coprime,
    card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  convert h using 1
  apply sum_congr rfl
  intro b _
  by_cases hb : (ordinarySievePrimeProduct N Z).Coprime b
  · simp only [ite_eq_left hb, mul_one]
    exact ite_eq_left hb
  · simp only [ite_eq_right hb, mul_zero]
    exact ite_eq_right hb

theorem sieve_multSum (he : Even N) (Z : ℝ) (q : ℕ) :
    (L.sieve he Z).multSum q = ∑ c ∈ L.labels, L.weight c * (L.apCount c q : ℝ) := by
  have h := L.output_test (fun b => if q ∣ b then 1 else 0)
  simp only [BoundingSieve.multSum, sieve, mul_ite, mul_one, mul_zero] at h ⊢
  rw [h]
  apply sum_congr rfl
  intro c hc
  rw [L.apCount_eq_divisible hc]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem sieve_remainder (he : Even N) (Z : ℝ) {q : ℕ}
    (hq : q ∣ ordinarySievePrimeProduct N Z) :
    (L.sieve he Z).rem q = L.reduced q - L.missing q / (Nat.totient q : ℝ) := by
  rw [BoundingSieve.rem, L.sieve_multSum]
  have hnu : (L.sieve he Z).nu q = 1 / (Nat.totient q : ℝ) :=
    goldbachNu_squarefree_eq_inv_totient
      ((ordinarySievePrimeProduct_squarefree N Z).squarefree_of_dvd hq)
  rw [hnu]
  change _ - (1 / (Nat.totient q : ℝ)) * L.mass = _
  rw [one_div_mul_eq_div]
  unfold mass reduced missing omega3ProfileError
  change _ - _ = (∑ c ∈ L.labels.filter (fun c => (L.cofactor c).Coprime q),
    L.weight c * ((L.apCount c q : ℝ) - (L.primes c).card / (Nat.totient q : ℝ))) - _
  simp only [sum_filter, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro c hc
  by_cases hg : (L.cofactor c).Coprime q
  · simp only [ite_eq_left hg, ite_eq_right (not_not.mpr hg), zero_div, sub_zero]
    ring
  · rw [L.apCount_zero hc ((ordinarySievePrimeProduct_coprime N Z).of_dvd_left hq) hg]
    simp [hg]

theorem sieve_main (he : Even N) (D : ℕ) (Z : ℝ) :
    (L.sieve he Z).mainSum (upperRosserWeight (ordinarySievePrimeProduct N Z) D) =
      ordinaryRosserMainSum true N 1 D Z := by
  unfold BoundingSieve.mainSum ordinaryRosserMainSum
  simp only [sieve, one_mul]
  apply sum_congr rfl
  intro q hq
  rw [goldbachNu_squarefree_eq_inv_totient
    ((ordinarySievePrimeProduct_squarefree N Z).squarefree_of_dvd (Nat.mem_divisors.mp hq).1)]
  simp only [ordinaryRosserWeight, ite_true, one_mul, div_eq_mul_inv]

theorem missing_nonneg (q : ℕ) : 0 ≤ L.missing q :=
  sum_nonneg fun c hc => mul_nonneg (L.weight_nonneg c (mem_filter.mp hc).1) (Nat.cast_nonneg _)

theorem upper_finite (he : Even N) (D : ℕ) (Z : ℝ) (hD : 1 < D) (hZ : Z ≤ (D : ℝ)) :
    L.sifted Z ≤ L.mass * ordinaryRosserMainSum true N 1 D Z + L.R1 D Z + L.R2 D Z := by
  have herr : upperErrSum (L.sieve he Z) D
      (upperRosserWeight (ordinarySievePrimeProduct N Z) D) ≤ L.R1 D Z + L.R2 D Z := by
    unfold upperErrSum R1 R2
    change (∑ q ∈ omega3SieveModuli N D Z, _) ≤ _
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    rw [L.sieve_remainder he Z (Nat.mem_divisors.mp (mem_filter.mp hq).1).1]
    have hn : 0 ≤ L.missing q / (Nat.totient q : ℝ) :=
      div_nonneg (L.missing_nonneg q) (Nat.cast_nonneg _)
    have ha : |L.reduced q - L.missing q / (Nat.totient q : ℝ)| ≤
        |L.reduced q| + L.missing q / (Nat.totient q : ℝ) := by
      simpa only [abs_of_nonneg hn] using abs_sub (L.reduced q) (L.missing q / (Nat.totient q : ℝ))
    have hw : |upperRosserWeight (ordinarySievePrimeProduct N Z) D q| ≤
        (3 : ℝ) ^ q.primeFactors.card :=
      (abs_upperRosserWeight_le_one _ _ _).trans (one_le_pow₀ (by norm_num))
    exact (mul_le_mul hw ha (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hprime : ∀ p ∈ (ordinarySievePrimeProduct N Z).primeFactors, p < D := by
    rw [ordinarySievePrimeProduct_primeFactors]
    intro p hp
    exact_mod_cast (mem_primeWindow.mp hp).2.2.2.trans_le hZ
  have hc := upperRosserWeight_certificate (ordinarySievePrimeProduct_squarefree N Z)
    (ordinarySievePrimeProduct_pos N Z).ne' hD hprime
  have hf := siftedSum_le_mainSum_add_upperErrSum_upperRosser (S := L.sieve he Z) D hc
  rw [L.sieve_sifted] at hf
  change L.sifted Z ≤ L.mass * (L.sieve he Z).mainSum
    (upperRosserWeight (ordinarySievePrimeProduct N Z) D) +
    upperErrSum (L.sieve he Z) D (upperRosserWeight (ordinarySievePrimeProduct N Z) D) at hf
  rw [L.sieve_main] at hf
  linarith

noncomputable def primeMass : ℝ := ∑ c ∈ L.labels, L.weight c *
  (((L.primes c).filter (fun p => (N - L.cofactor c * p).Prime)).card : ℝ)

noncomputable def small (Z : ℝ) : ℝ := ∑ c ∈ L.labels, L.weight c *
  (((L.primes c).filter (fun p => (N - L.cofactor c * p).Prime ∧
    ((N - L.cofactor c * p : ℕ) : ℝ) < Z)).card : ℝ)

theorem prime_sifted_or_small (n : ℕ) (Z : ℝ) (hn : n.Prime) :
    Sifted N n Z ∨ (n : ℝ) < Z := by
  by_cases hz : (n : ℝ) < Z
  · exact Or.inr hz
  · left
    intro p hp _ hpZ hdiv
    have hpn : p = n := (Nat.dvd_prime hn).mp hdiv |>.resolve_left hp.ne_one
    subst p
    exact hz hpZ

theorem prime_le_sifted_add_small (Z : ℝ) : L.primeMass ≤ L.sifted Z + L.small Z := by
  unfold primeMass sifted small
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro c hc
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (L.weight_nonneg c hc)
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  by_cases hn : (N - L.cofactor c * p).Prime
  · have h := prime_sifted_or_small (N := N) (N - L.cofactor c * p) Z hn
    by_cases hs : Sifted N (N - L.cofactor c * p) Z <;>
      by_cases hz : ((N - L.cofactor c * p : ℕ) : ℝ) < Z <;> simp_all
    positivity
  · simp [hn]
    positivity

theorem prime_upper_finite (he : Even N) (D : ℕ) (Z : ℝ) (hD : 1 < D) (hZ : Z ≤ (D : ℝ)) :
    L.primeMass ≤ L.mass * ordinaryRosserMainSum true N 1 D Z + L.R1 D Z + L.R2 D Z + L.small Z := by
  have hprime := L.prime_le_sifted_add_small Z
  have hsieve := L.upper_finite he D Z hD hZ
  linarith

end Family

end Wu2008DoubleSieve.LabelledPhysical

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLabelledMissingMass

namespace Wu2008DoubleSieve.LabelledPhysical.Family

open Finset Real

open scoped Classical

universe u

variable {α : Type u} {N : ℕ} (L : Family α N)

theorem cofactor_le {c : α} (hc : c ∈ L.labels) : L.cofactor c ≤ N := by
  have h := L.geometry c hc
  have hA : (0 : ℝ) ≤ L.cofactor c := Nat.cast_nonneg _
  have hb : 1 ≤ L.upper c := by linarith [h.2.1, h.2.2.1]
  exact_mod_cast (le_mul_of_one_le_right hA hb).trans h.2.2.2

theorem primes_card_le {c : α} (hc : c ∈ L.labels) :
    ((L.primes c).card : ℝ) ≤ (N : ℝ) / L.cofactor c := by
  have hsub : L.primes c ⊆ Icc 1 (N / L.cofactor c) := by
    intro p hp
    have hprime := (mem_filter.mp hp).2.1
    exact mem_Icc.mpr ⟨hprime.one_lt.le,
      (Nat.le_div_iff_mul_le (L.geometry c hc).1).mpr (by simpa only [mul_comm] using L.output_le hc hp)⟩
  have hcard : (L.primes c).card ≤ N / L.cofactor c := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  exact (show ((L.primes c).card : ℝ) ≤ (N / L.cofactor c : ℕ) by exact_mod_cast hcard).trans Nat.cast_div_le

theorem missing_le_reciprocal {F : ℝ} (q : ℕ)
    (hfibre : ∀ e, (∑ c ∈ L.labels.filter (fun c => L.cofactor c = e), L.weight c) ≤ F) :
    L.missing q ≤ F * N *
      ∑ e ∈ (L.labels.image L.cofactor).filter (fun e => ¬e.Coprime q), 1 / (e : ℝ) := by
  let E := L.labels.image L.cofactor
  have hinner (e : ℕ) :
      (∑ c ∈ L.labels.filter (fun c => L.cofactor c = e),
        L.weight c * (if ¬(L.cofactor c).Coprime q then ((L.primes c).card : ℝ) else 0)) ≤
        if ¬e.Coprime q then F * N * (1 / (e : ℝ)) else 0 := by
    by_cases hb : ¬e.Coprime q
    · rw [ite_eq_left hb]
      calc
        _ ≤ ∑ c ∈ L.labels.filter (fun c => L.cofactor c = e),
            L.weight c * ((N : ℝ) / e) := by
          apply sum_le_sum
          intro c hc
          obtain ⟨hc, he⟩ := mem_filter.mp hc
          rw [he, ite_eq_left hb]
          apply mul_le_mul_of_nonneg_left _ (L.weight_nonneg c hc)
          simpa only [he] using L.primes_card_le hc
        _ = (∑ c ∈ L.labels.filter (fun c => L.cofactor c = e), L.weight c) * ((N : ℝ) / e) :=
          (sum_mul ..).symm
        _ ≤ F * ((N : ℝ) / e) := mul_le_mul_of_nonneg_right (hfibre e) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hb]
      apply le_of_eq
      apply sum_eq_zero
      intro c hc
      rw [(mem_filter.mp hc).2, ite_eq_right hb, mul_zero]
  calc
    _ = ∑ c ∈ L.labels, L.weight c *
        (if ¬(L.cofactor c).Coprime q then ((L.primes c).card : ℝ) else 0) := by
      simp only [missing, sum_filter, mul_ite, mul_zero]
    _ = ∑ e ∈ E, ∑ c ∈ L.labels.filter (fun c => L.cofactor c = e),
        L.weight c * (if ¬(L.cofactor c).Coprime q then ((L.primes c).card : ℝ) else 0) :=
      (sum_fiberwise_of_maps_to (fun _ hc => mem_image_of_mem _ hc) _).symm
    _ ≤ ∑ e ∈ E, if ¬e.Coprime q then F * N * (1 / (e : ℝ)) else 0 :=
      sum_le_sum (fun e _ => hinner e)
    _ = _ := by
      rw [sum_filter, mul_sum]
      apply sum_congr rfl
      intro e _
      split_ifs <;> ring

theorem missing_le {q : ℕ} {Y F : ℝ} (hY : 0 < Y) (hF : 0 ≤ F)
    (hq : 0 < q) (hqN : q ≤ N)
    (hrough : ∀ c ∈ L.labels, ∀ p, p.Prime → p ∣ L.cofactor c → Y ≤ (p : ℝ))
    (hfibre : ∀ e, (∑ c ∈ L.labels.filter (fun c => L.cofactor c = e), L.weight c) ≤ F) :
    L.missing q ≤ F * N * ((1 + log N) * log N / (Y * log 2)) := by
  let E := L.labels.image L.cofactor
  have hE : ∀ e ∈ E, 0 < e ∧ e ≤ N := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp he
    exact ⟨(L.geometry c hc).1, L.cofactor_le hc⟩
  have hEr : ∀ e ∈ E, ∀ p, p.Prime → p ∣ e → Y ≤ (p : ℝ) := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp he
    exact hrough c hc
  exact (L.missing_le_reciprocal q hfibre).trans (mul_le_mul_of_nonneg_left
    (omega3_rough_non_coprime_reciprocal_le N q E hY hq hqN hE hEr) (by positivity))

theorem R2_euler :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 3 ≤ N →
      ∀ (α : Type u) (L : Family α N) (D : ℕ) (Z Y F : ℝ),
      Z ≤ N → 0 < Y → 0 ≤ F →
      (∀ q ∈ omega3SieveModuli N D Z, q ≤ N) →
      (∀ c ∈ L.labels, ∀ p, p.Prime → p ∣ L.cofactor c → Y ≤ (p : ℝ)) →
      (∀ e, (∑ c ∈ L.labels.filter (fun c => L.cofactor c = e), L.weight c) ≤ F) →
      L.R2 D Z ≤ C * F * N * ((1 + log N) * log N ^ 4 / (Y * log 2)) := by
  obtain ⟨C, hC, hmass⟩ := omega3_sieve_euler_mass
  refine ⟨C, hC, ?_⟩
  intro N hN α L D Z Y F hZ hY hF hqN hrough hfibre
  have hs := sum_le_sum (s := omega3SieveModuli N D Z) (fun q hq =>
    mul_le_mul_of_nonneg_left
      (L.missing_le hY hF (omega3SieveModuli_properties hq).1 (hqN q hq) hrough hfibre)
      (show 0 ≤ (3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ) by positivity))
  rw [← sum_mul] at hs
  have hm : (∑ q ∈ omega3SieveModuli N D Z, (3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)) ≤
      C * log N ^ 3 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (hmass N hN Z hZ)
  have hn : 0 ≤ F * N * ((1 + log N) * log N / (Y * log 2)) := by
    have := log_natCast_nonneg N
    positivity
  exact hs.trans ((mul_le_mul_of_nonneg_right hm hn).trans_eq (by ring))

end Wu2008DoubleSieve.LabelledPhysical.Family

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLabelledRelativeRoughness

namespace Wu2008DoubleSieve.LabelledPhysical.Family

open Finset Real

open scoped Classical

universe u

variable {α : Type u} {N : ℕ} (L : Family α N)

theorem missing_le_relative {q : ℕ} {Y F : ℝ} (hY : 0 < Y) (hF : 0 ≤ F)
    (hq : 0 < q) (hqN : q ≤ N) (hcop : q.Coprime N)
    (hrough : ∀ c ∈ L.labels, ∀ p, p.Prime → p ∣ L.cofactor c → p.Coprime N → Y ≤ (p : ℝ))
    (hfibre : ∀ e, (∑ c ∈ L.labels.filter (fun c => L.cofactor c = e), L.weight c) ≤ F) :
    L.missing q ≤ F * N * ((1 + log N) * log N / (Y * log 2)) := by
  let E := L.labels.image L.cofactor
  have hE : ∀ e ∈ E, 0 < e ∧ e ≤ N := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp he
    exact ⟨(L.geometry c hc).1, L.cofactor_le hc⟩
  have hEr : ∀ e ∈ E, ∀ p, p.Prime → p ∣ e → p.Coprime N → Y ≤ (p : ℝ) := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp he
    exact hrough c hc
  exact (L.missing_le_reciprocal q hfibre).trans (mul_le_mul_of_nonneg_left
    (omega3_relative_rough_non_coprime_reciprocal_le N q E hY hq hqN hcop hE hEr) (by positivity))

theorem R2_euler_relative :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 3 ≤ N →
      ∀ (α : Type u) (L : Family α N) (D : ℕ) (Z Y F : ℝ),
      Z ≤ N → 0 < Y → 0 ≤ F →
      (∀ q ∈ omega3SieveModuli N D Z, q ≤ N) →
      (∀ c ∈ L.labels, ∀ p, p.Prime → p ∣ L.cofactor c → p.Coprime N → Y ≤ (p : ℝ)) →
      (∀ e, (∑ c ∈ L.labels.filter (fun c => L.cofactor c = e), L.weight c) ≤ F) →
      L.R2 D Z ≤ C * F * N * ((1 + log N) * log N ^ 4 / (Y * log 2)) := by
  obtain ⟨C, hC, hmass⟩ := omega3_sieve_euler_mass
  refine ⟨C, hC, ?_⟩
  intro N hN α L D Z Y F hZ hY hF hqN hrough hfibre
  have hs := sum_le_sum (s := omega3SieveModuli N D Z) (fun q hq =>
    mul_le_mul_of_nonneg_left
      (L.missing_le_relative hY hF (omega3SieveModuli_properties hq).1 (hqN q hq)
        (omega3SieveModuli_properties hq).2.2.1 hrough hfibre)
      (show 0 ≤ (3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ) by positivity))
  rw [← sum_mul] at hs
  have hm : (∑ q ∈ omega3SieveModuli N D Z, (3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)) ≤
      C * log N ^ 3 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (hmass N hN Z hZ)
  have hn : 0 ≤ F * N * ((1 + log N) * log N / (Y * log 2)) := by
    have := log_natCast_nonneg N
    positivity
  exact hs.trans ((mul_le_mul_of_nonneg_right hm hn).trans_eq (by ring))

end Wu2008DoubleSieve.LabelledPhysical.Family

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLabelledCoprimeOutputSplit

namespace Wu2008DoubleSieve.LabelledPhysical

open Finset

open scoped Classical

theorem prime_output_dvd_of_not_coprime {N e q : ℕ}
    (hp : (N - e * q).Prime) (he : ¬ e.Coprime N) : N - e * q ∣ N := by
  obtain ⟨r, hr, hre, hrN⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
  have hrd : r ∣ N - e * q := Nat.dvd_sub hrN (hre.trans (dvd_mul_right e q))
  have heq : r = N - e * q := (Nat.dvd_prime hp).mp hrd |>.resolve_left hr.ne_one
  exact heq ▸ hrN

namespace Family

variable {α : Type*} {N : ℕ} (L : Family α N)

noncomputable def coprimePart : Family α N where
  labels := L.labels.filter (fun c => (L.cofactor c).Coprime N)
  weight := L.weight
  cofactor := L.cofactor
  lower := L.lower
  upper := L.upper
  weight_nonneg := fun c hc => L.weight_nonneg c (mem_filter.mp hc).1
  geometry := fun c hc => L.geometry c (mem_filter.mp hc).1

noncomputable def noncoprimePart : Family α N where
  labels := L.labels.filter (fun c => ¬ (L.cofactor c).Coprime N)
  weight := L.weight
  cofactor := L.cofactor
  lower := L.lower
  upper := L.upper
  weight_nonneg := fun c hc => L.weight_nonneg c (mem_filter.mp hc).1
  geometry := fun c hc => L.geometry c (mem_filter.mp hc).1

theorem noncoprimePart_prime_output_mem (hN : 0 < N) {c : α}
    (hc : c ∈ L.noncoprimePart.labels) {q : ℕ}
    (hp : (N - L.noncoprimePart.cofactor c * q).Prime) :
    N - L.noncoprimePart.cofactor c * q ∈ N.primeFactors := by
  exact Nat.mem_primeFactors.mpr ⟨hp,
    prime_output_dvd_of_not_coprime hp (mem_filter.mp hc).2, hN.ne'⟩

theorem noncoprimePart_weightAt_le (b : ℕ) :
    L.noncoprimePart.weightAt b ≤ L.weightAt b := by
  unfold weightAt noncoprimePart primes
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro c hc _
  exact mul_nonneg (L.weight_nonneg c hc) (Nat.cast_nonneg _)

theorem noncoprimePart_primeMass_eq (hN : 0 < N) :
    L.noncoprimePart.primeMass = ∑ b ∈ N.primeFactors, L.noncoprimePart.weightAt b := by
  have ht := L.noncoprimePart.output_test
    (fun b => if b ∈ N.primeFactors then (1 : ℝ) else 0)
  have hs : (range (N + 1)).filter (fun b => b ∈ N.primeFactors) = N.primeFactors := by
    ext b
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    intro hb
    exact Nat.lt_succ_of_le (Nat.le_of_dvd hN (Nat.mem_primeFactors.mp hb).2.1)
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, hs] at ht
  rw [ht]
  unfold primeMass
  apply sum_congr rfl
  intro c hc
  congr 1
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_filter]
  apply sum_congr rfl
  intro q _
  have hi : (N - L.noncoprimePart.cofactor c * q).Prime ↔
      N - L.noncoprimePart.cofactor c * q ∈ N.primeFactors :=
    ⟨L.noncoprimePart_prime_output_mem hN hc, Nat.prime_of_mem_primeFactors⟩
  simp only [hi]

theorem noncoprimePart_primeMass_le_sum (hN : 0 < N) :
    L.noncoprimePart.primeMass ≤ ∑ b ∈ N.primeFactors, L.weightAt b := by
  rw [L.noncoprimePart_primeMass_eq hN]
  exact sum_le_sum fun b _ => L.noncoprimePart_weightAt_le b

theorem noncoprimePart_primeMass_le_log (hN : 0 < N) {F : ℝ} (hF : 0 ≤ F)
    (hlocal : ∀ b ∈ N.primeFactors, L.weightAt b ≤ F) :
    L.noncoprimePart.primeMass ≤ F * Real.log N / Real.log 2 := by
  have hcard : (N.primeFactors.card : ℝ) ≤ Real.log N / Real.log 2 := by
    exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
      (primeFactors_card_mul_log_two_le N hN)
  calc
    _ ≤ ∑ b ∈ N.primeFactors, L.weightAt b := L.noncoprimePart_primeMass_le_sum hN
    _ ≤ ∑ _b ∈ N.primeFactors, F := sum_le_sum hlocal
    _ = F * (N.primeFactors.card : ℝ) := by simp [mul_comm]
    _ ≤ F * (Real.log N / Real.log 2) := mul_le_mul_of_nonneg_left hcard hF
    _ = _ := by ring

end Family

end Wu2008DoubleSieve.LabelledPhysical

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLabelledR1Layers

namespace Wu2008DoubleSieve.LabelledPhysical.Family

open Finset

open scoped Classical

variable {α : Type*} {N : ℕ}

def layerFibre (L : Family α N) (e : ℕ) :
    Finset α :=
  L.labels.filter fun c => L.cofactor c = e

noncomputable def layerRank (L : Family α N) (e B : ℕ)
    (hB : (layerFibre L e).card ≤ B) :
    ↥(layerFibre L e) → Fin B :=
  fun c => Fin.castLE (by simpa only [Fintype.card_coe] using hB)
    (Fintype.equivFin ↥(layerFibre L e) c)

theorem layerRank_injective (L : Family α N) (e B : ℕ)
    (hB : (layerFibre L e).card ≤ B) :
    Function.Injective (layerRank L e B hB) := by
  intro a b hab
  apply (Fintype.equivFin ↥(layerFibre L e)).injective
  apply Fin.ext
  exact congrArg (fun x : Fin B => x.val) hab

noncomputable def layerSupport (L : Family α N) (j : ℕ) :
    Finset ℕ :=
  (L.labels.image L.cofactor).filter fun e => j < (layerFibre L e).card

noncomputable def layerLabel (L : Family α N) (c₀ : α) (j e : ℕ) :
    α :=
  if hj : j < (layerFibre L e).card then
    ((Fintype.equivFin ↥(layerFibre L e)).symm
      ⟨j, by simpa only [Fintype.card_coe] using hj⟩).val
  else c₀

theorem layerLabel_mem_fibre {L : Family α N} (c₀ : α) {j e : ℕ}
    (hj : j < (layerFibre L e).card) :
    layerLabel L c₀ j e ∈ layerFibre L e := by
  simp only [layerLabel, dite_eq_left hj]
  exact Subtype.property _

theorem layerLabel_mem {L : Family α N} (c₀ : α) {j e : ℕ}
    (he : e ∈ layerSupport L j) :
    layerLabel L c₀ j e ∈ L.labels ∧ L.cofactor (layerLabel L c₀ j e) = e :=
  mem_filter.mp (layerLabel_mem_fibre c₀ (mem_filter.mp he).2)

theorem layerLabel_rank {L : Family α N} (c₀ : α) {e B : ℕ}
    (hB : (layerFibre L e).card ≤ B) (c : ↥(layerFibre L e)) :
    layerLabel L c₀ (layerRank L e B hB c).val e = c.val := by
  have hc : (layerRank L e B hB c).val < (layerFibre L e).card := by
    simpa only [layerRank, Fin.val_castLE, Fintype.card_coe] using
      (Fintype.equivFin ↥(layerFibre L e) c).isLt
  rw [layerLabel, dite_eq_left hc]
  change ((Fintype.equivFin ↥(layerFibre L e)).symm
    (Fintype.equivFin ↥(layerFibre L e) c)).val = c.val
  exact congrArg Subtype.val
    ((Fintype.equivFin ↥(layerFibre L e)).symm_apply_apply c)

theorem layer_fibre_sum (L : Family α N) (c₀ : α) (e B : ℕ)
    (hB : (layerFibre L e).card ≤ B) (F : α → ℝ) :
    (∑ c ∈ layerFibre L e, F c) =
      ∑ j ∈ range B, if j < (layerFibre L e).card
        then F (layerLabel L c₀ j e) else 0 := by
  rw [← sum_filter]
  rw [← sum_attach]
  apply sum_bij (fun c _ => (layerRank L e B hB c).val)
  · intro c _
    exact mem_filter.mpr ⟨mem_range.mpr (layerRank L e B hB c).isLt, by
      simpa only [layerRank, Fin.val_castLE, Fintype.card_coe] using
        (Fintype.equivFin ↥(layerFibre L e) c).isLt⟩
  · intro a _ b _ hab
    exact layerRank_injective L e B hB (Fin.ext hab)
  · intro j hj
    obtain ⟨_, hj⟩ := mem_filter.mp hj
    refine ⟨(Fintype.equivFin ↥(layerFibre L e)).symm
      ⟨j, by simpa only [Fintype.card_coe] using hj⟩, mem_attach _ _, ?_⟩
    simp only [layerRank, Equiv.apply_symm_apply, Fin.val_castLE]
  · intro c _
    rw [layerLabel_rank]

theorem layer_sum (L : Family α N) (c₀ : α) (B : ℕ)
    (hB : ∀ e, (layerFibre L e).card ≤ B) (F : α → ℝ) :
    (∑ c ∈ L.labels, F c) =
      ∑ j ∈ range B, ∑ e ∈ layerSupport L j, F (layerLabel L c₀ j e) := by
  calc
    (∑ c ∈ L.labels, F c) =
        ∑ e ∈ L.labels.image L.cofactor, ∑ c ∈ layerFibre L e, F c :=
      (sum_fiberwise_of_maps_to (fun _ hc => mem_image_of_mem _ hc) F).symm
    _ = ∑ e ∈ L.labels.image L.cofactor, ∑ j ∈ range B,
        if j < (layerFibre L e).card then F (layerLabel L c₀ j e) else 0 := by
      apply sum_congr rfl
      intro e _
      exact layer_fibre_sum L c₀ e B (hB e) F
    _ = _ := by
      rw [sum_comm]
      simp only [layerSupport, sum_filter]

theorem layer_weighted_sum (L : Family α N) (c₀ : α) (B : ℕ)
    (hB : ∀ e, (L.layerFibre e).card ≤ B) (F : α → ℝ) :
    (∑ c ∈ L.labels, L.weight c * F c) =
      ∑ j ∈ range B, ∑ e ∈ L.layerSupport j,
        L.weight (L.layerLabel c₀ j e) * F (L.layerLabel c₀ j e) :=
  L.layer_sum c₀ B hB (fun c => L.weight c * F c)

theorem layer_coprime_sum (L : Family α N) (c₀ : α) (B : ℕ)
    (hB : ∀ e, (L.layerFibre e).card ≤ B) (q : ℕ) (F : α → ℝ) :
    (∑ c ∈ L.labels.filter (fun c => (L.cofactor c).Coprime q), L.weight c * F c) =
      ∑ j ∈ range B, ∑ e ∈ (L.layerSupport j).filter (fun e => e.Coprime q),
        L.weight (L.layerLabel c₀ j e) * F (L.layerLabel c₀ j e) := by
  have h := L.layer_weighted_sum c₀ B hB
    (fun c => if (L.cofactor c).Coprime q then F c else 0)
  simp only [mul_ite, mul_zero] at h
  rw [sum_filter, h]
  apply sum_congr rfl
  intro j _
  rw [sum_filter]
  apply sum_congr rfl
  intro e he
  rw [(layerLabel_mem c₀ he).2]

noncomputable def layerReduced (L : Family α N) (c₀ : α) (j q : ℕ) : ℝ :=
  ∑ e ∈ (L.layerSupport j).filter (fun e => e.Coprime q),
    L.weight (L.layerLabel c₀ j e) * omega3ProfileError N q e
      (L.lower (L.layerLabel c₀ j e)) (L.upper (L.layerLabel c₀ j e))

noncomputable def layerR1 (L : Family α N) (c₀ : α) (j D : ℕ) (Z : ℝ) : ℝ :=
  ∑ q ∈ omega3SieveModuli N D Z, (3 : ℝ) ^ q.primeFactors.card * |L.layerReduced c₀ j q|

theorem reduced_eq_layers (L : Family α N) (c₀ : α) (B : ℕ)
    (hB : ∀ e, (L.layerFibre e).card ≤ B) (q : ℕ) :
    L.reduced q = ∑ j ∈ range B, L.layerReduced c₀ j q := by
  rw [reduced, L.layer_coprime_sum c₀ B hB]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro e he
  rw [(layerLabel_mem c₀ (mem_filter.mp he).1).2]

theorem R1_le_layers (L : Family α N) (c₀ : α) (B : ℕ)
    (hB : ∀ e, (L.layerFibre e).card ≤ B) (D : ℕ) (Z : ℝ) :
    L.R1 D Z ≤ ∑ j ∈ range B, L.layerR1 c₀ j D Z := by
  unfold R1 layerR1
  rw [sum_comm]
  apply sum_le_sum
  intro q _
  rw [L.reduced_eq_layers c₀ B hB, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

theorem R1_log_saving_of_card (A η F : ℝ) (B : ℕ) {δ : ℝ}
    (hA : 0 < A) (hη : 0 < η) (hF : 0 ≤ F) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (α : Type*) (L : Family α N),
      (∀ e, (L.layerFibre e).card ≤ B) →
      (∀ c ∈ L.labels, (N : ℝ) ^ η ≤ L.cofactor c ∧
        (L.cofactor c : ℝ) ≤ (N : ℝ) ^ (1-η)) →
      (∀ c ∈ L.labels, L.weight c ≤ F) → ∀ Z : ℝ,
      L.R1 (⌊(N : ℝ) ^ (1/2-δ)⌋₊ + 1) Z ≤ C * N / Real.log (N : ℝ) ^ A := by
  obtain ⟨C, hC, T, hT, hd⟩ := omega3_balanced_interval_distribution A η F hA hη hF hδ
  refine ⟨((B : ℝ)+1)*C, by positivity, T, hT, ?_⟩
  intro N hN α L hB hp hw Z
  by_cases hn : L.labels.Nonempty
  · obtain ⟨c₀, _⟩ := hn
    have hj (j : ℕ) : L.layerR1 c₀ j (⌊(N : ℝ) ^ (1/2-δ)⌋₊+1) Z ≤
        C*N / Real.log (N : ℝ)^A := by
      apply hd N hN (L.layerSupport j) (fun e => L.weight (L.layerLabel c₀ j e))
        (fun e => L.lower (L.layerLabel c₀ j e)) (fun e => L.upper (L.layerLabel c₀ j e))
      · intro e he
        have hm := layerLabel_mem c₀ he
        simpa only [hm.2] using hp _ hm.1
      · intro e he
        have hm := layerLabel_mem c₀ he
        rw [abs_of_nonneg (L.weight_nonneg _ hm.1)]
        exact hw _ hm.1
      · intro e he
        have hm := layerLabel_mem c₀ he
        simpa only [hm.2] using (L.geometry _ hm.1).2
    have hs := (L.R1_le_layers c₀ B hB _ Z).trans (sum_le_sum (fun j _ => hj j))
    simp only [sum_const, card_range, nsmul_eq_mul] at hs
    have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    exact hs.trans (by
      calc
        _ ≤ ((B : ℝ)+1)*(C*N/Real.log (N : ℝ)^A) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring)
  · have hem := not_nonempty_iff_eq_empty.mp hn
    simp only [R1, reduced, hem, filter_empty, sum_empty, abs_zero, mul_zero, sum_const_zero]
    positivity

theorem R1_log_saving (A η F : ℝ) {δ : ℝ}
    (hA : 0 < A) (hη : 0 < η) (hF : 0 ≤ F) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (α : Type*) (L : Family α N),
      (∀ c ∈ L.labels, (N : ℝ)^η ≤ L.cofactor c ∧
        (L.cofactor c : ℝ) ≤ (N : ℝ)^(1-η)) →
      (∀ c ∈ L.labels, 1 ≤ L.weight c) →
      (∀ e, (∑ c ∈ L.layerFibre e, L.weight c) ≤ F) → ∀ Z : ℝ,
      L.R1 (⌊(N : ℝ) ^ (1/2-δ)⌋₊+1) Z ≤ C*N / Real.log (N : ℝ)^A := by
  obtain ⟨C, hC, T, hT, hd⟩ := R1_log_saving_of_card A η F ⌈F⌉₊ hA hη hF hδ
  refine ⟨C, hC, T, hT, ?_⟩
  intro N hN α L hp hw hf Z
  apply hd N hN α L _ hp _ Z
  · intro e
    have hc : ((L.layerFibre e).card : ℝ) ≤ F := by
      calc
        _ = ∑ _c ∈ L.layerFibre e, (1 : ℝ) := by simp
        _ ≤ ∑ c ∈ L.layerFibre e, L.weight c :=
          sum_le_sum (fun c hc => hw c (mem_filter.mp hc).1)
        _ ≤ F := hf e
    exact_mod_cast hc.trans (Nat.le_ceil F)
  · intro c hc
    exact (single_le_sum (fun d hd => L.weight_nonneg d (mem_filter.mp hd).1)
      (show c ∈ L.layerFibre (L.cofactor c) from mem_filter.mpr ⟨hc, rfl⟩)).trans (hf _)

end Wu2008DoubleSieve.LabelledPhysical.Family

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLabelledR1Relative

namespace Wu2008DoubleSieve.LabelledPhysical.Family

open Real Filter Finset

open scoped Classical Topology

theorem R1_theta_relative (k : ℕ) {δ ε η F : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε)
    (hη : 0 < η) (hF : 0 ≤ F) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ (N : ℕ), T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ (α : Type*) (L : Family α N),
      (∀ c ∈ L.labels, (N:ℝ)^η ≤ L.cofactor c ∧
        (L.cofactor c : ℝ) ≤ (N:ℝ)^(1-η)) →
      (∀ c ∈ L.labels, 1 ≤ L.weight c) →
      (∀ e, (∑ c ∈ L.layerFibre e, L.weight c) ≤ F) → ∀ Z : ℝ,
      L.R1 (⌊(N:ℝ)^(1/2-δ)⌋₊+1) Z ≤
        ε * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨C, hC, T1, hT1, hd⟩ := R1_log_saving (5*k+3 : ℕ) η F
    (by positivity) hη hF hδ
  obtain ⟨c, hc, T2, hTheta⟩ := wu_boxTheta_lower k hδ hδhi
  obtain ⟨T3, hlogT⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (C/(ε*c))))
  refine ⟨max T1 (max T2 T3), hT1.trans (le_max_left _ _), ?_⟩
  intro N hN i Δ V hb α L hp hw hf Z
  have hN1 := (le_max_left T1 _).trans hN
  have hN2 := (le_max_left T2 _).trans ((le_max_right T1 _).trans hN)
  have hN3 := (le_max_right T2 _).trans ((le_max_right T1 _).trans hN)
  have hlog := log_pos (by exact_mod_cast
    (show 1 < N by have := hT1.trans hN1; omega) : (1:ℝ) < N)
  have hr := hd N hN1 α L hp hw hf Z
  rw [rpow_natCast] at hr
  have htheta := hTheta N hN2 i hb.1 Δ hb.2.1 hb.2.2.1 V
    hb.2.2.2.2.1 hb.2.2.2.2.2
  have hbudget : C / log (N:ℝ) ≤ ε*c := by
    apply (div_le_iff₀ hlog).mpr
    have h := (div_le_iff₀ (mul_pos hε hc)).mp (hlogT N hN3)
    dsimp only [Function.comp_apply] at h
    nlinarith
  calc
    _ ≤ C*N / log (N:ℝ)^(5*k+3) := hr
    _ = (C/log (N:ℝ))*((N:ℝ)/log (N:ℝ)^(5*k+2)) := by
      rw [show 5*k+3 = (5*k+2)+1 by omega, pow_succ]
      ring
    _ ≤ (ε*c)*((N:ℝ)/log (N:ℝ)^(5*k+2)) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = ε*(c*(N:ℝ)/log (N:ℝ)^(5*k+2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htheta hε.le

end Wu2008DoubleSieve.LabelledPhysical.Family

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLabelledRestriction

namespace Wu2008DoubleSieve.LabelledPhysical.Family

open Finset

open scoped Classical

variable {α : Type*} {N : ℕ} (L : Family α N) (P : α → Prop)

noncomputable def restrictLabels : Family α N where
  labels := L.labels.filter P
  weight := L.weight
  cofactor := L.cofactor
  lower := L.lower
  upper := L.upper
  weight_nonneg := fun c hc => L.weight_nonneg c (mem_filter.mp hc).1
  geometry := fun c hc => L.geometry c (mem_filter.mp hc).1

theorem restrictLabels_sum_le (f : α → ℝ) (hf : ∀ c ∈ L.labels, 0 ≤ f c) :
    (∑ c ∈ (L.restrictLabels P).labels, f c) ≤ ∑ c ∈ L.labels, f c := by
  exact sum_le_sum_of_subset_of_nonneg (filter_subset P _) (fun c hc _ => hf c hc)

theorem restrictLabels_small_le (Z : ℝ) : (L.restrictLabels P).small Z ≤ L.small Z := by
  exact L.restrictLabels_sum_le P _ (fun c hc =>
    mul_nonneg (L.weight_nonneg c hc) (Nat.cast_nonneg _))

theorem restrictLabels_missing_le (q : ℕ) :
    (L.restrictLabels P).missing q ≤ L.missing q := by
  simp only [missing, sum_filter]
  apply L.restrictLabels_sum_le P
  intro c hc
  have hw : 0 ≤ (L.restrictLabels P).weight c := L.weight_nonneg c hc
  split_ifs <;> positivity

theorem restrictLabels_R2_le (D : ℕ) (Z : ℝ) :
    (L.restrictLabels P).R2 D Z ≤ L.R2 D Z := by
  unfold R2
  apply sum_le_sum
  intro q _
  exact mul_le_mul_of_nonneg_left (L.restrictLabels_missing_le P q) (by positivity)

theorem restrictLabels_fibre_le (e : ℕ) :
    (∑ c ∈ (L.restrictLabels P).labels.filter
      (fun c => (L.restrictLabels P).cofactor c = e), (L.restrictLabels P).weight c) ≤
    ∑ c ∈ L.labels.filter (fun c => L.cofactor c = e), L.weight c := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro c hc
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hc).1).1, (mem_filter.mp hc).2⟩
  · intro c hc _
    exact L.weight_nonneg c (mem_filter.mp hc).1

end Wu2008DoubleSieve.LabelledPhysical.Family

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLabelledSquareCofactor

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

namespace LabelledPhysical

def Sq (e : ℕ) (Y : ℝ) : Prop := ∃ r : ℕ, r.Prime ∧ Y ≤ (r : ℝ) ∧ r^2 ∣ e

private theorem wu916_reciprocal_square_step {x : ℝ} (hx : 2 ≤ x) :
    1 / x^2 ≤ 1 / (x-1) - 1/x := by
  have hx0 : 0 < x := by linarith
  have hm : 0 < x-1 := by linarith
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ hm).mpr
  field_simp
  nlinarith

theorem reciprocal_square_tail (N : ℕ) {Y : ℝ} (hY : 2 ≤ Y) :
    (∑ r ∈ Icc ⌈Y⌉₊ N, 1 / (r : ℝ)^2) ≤ 1 / (Y-1) := by
  have hceil : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  have hceil2 : (2 : ℝ) ≤ (⌈Y⌉₊ : ℝ) := hY.trans hceil
  by_cases hN : ⌈Y⌉₊ ≤ N
  · have ht := sum_Icc_sub hN (fun r : ℕ => -(1 / ((r : ℝ)-1)))
    have hs : (∑ r ∈ Icc ⌈Y⌉₊ N, 1 / (r : ℝ)^2) ≤
        ∑ r ∈ Icc ⌈Y⌉₊ N, (-(1 / (((r+1 : ℕ) : ℝ)-1)) - -(1 / ((r : ℝ)-1))) := by
      apply sum_le_sum
      intro r hr
      have hr2 : (2 : ℝ) ≤ r := hceil2.trans (by exact_mod_cast (mem_Icc.mp hr).1)
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      linarith [wu916_reciprocal_square_step hr2]
    rw [ht] at hs
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hs
    have hn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have hd : 1 / ((⌈Y⌉₊ : ℝ)-1) ≤ 1 / (Y-1) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith
  · rw [Icc_eq_empty_of_lt (Nat.lt_of_not_ge hN), sum_empty]
    exact div_nonneg (by norm_num) (by linarith)

theorem square_reciprocal_le (N : ℕ) (E : Finset ℕ) {Y : ℝ} (hY : 2 ≤ Y)
    (hE : ∀ e ∈ E, 0 < e ∧ e ≤ N) :
    (∑ e ∈ E.filter (fun e => Sq e Y), 1 / (e : ℝ)) ≤
      (1 + log N) / (Y-1) := by
  let P := Icc ⌈Y⌉₊ N
  have hlog : 0 ≤ log (N : ℝ) := log_natCast_nonneg N
  have hsum : (∑ e ∈ E.filter (fun e => Sq e Y), 1 / (e : ℝ)) ≤
      ∑ r ∈ P, ∑ e ∈ (Icc 1 N).filter (fun e => r^2 ∣ e), 1 / (e : ℝ) := by
    calc
      _ ≤ ∑ e ∈ E.filter (fun e => Sq e Y),
          ∑ r ∈ P, if r^2 ∣ e then 1 / (e : ℝ) else 0 := by
        apply sum_le_sum
        intro e he
        obtain ⟨he, r, _hr, hYr, hd⟩ := mem_filter.mp he
        have hrN : r ≤ N := (Nat.le_self_pow (by omega : 2 ≠ 0) r).trans
          ((Nat.le_of_dvd (hE e he).1 hd).trans (hE e he).2)
        have hrP : r ∈ P := mem_Icc.mpr ⟨Nat.ceil_le.mpr hYr, hrN⟩
        simpa only [ite_eq_left hd] using
          (single_le_sum (f := fun r : ℕ => if r^2 ∣ e then 1 / (e : ℝ) else 0)
            (fun r _ => by positivity) hrP :
              (if r^2 ∣ e then 1 / (e : ℝ) else 0) ≤
                ∑ r ∈ P, if r^2 ∣ e then 1 / (e : ℝ) else 0)
      _ = ∑ r ∈ P, ∑ e ∈ E.filter (fun e => Sq e Y),
          if r^2 ∣ e then 1 / (e : ℝ) else 0 := sum_comm
      _ ≤ _ := by
        apply sum_le_sum
        intro r _
        rw [← sum_filter]
        apply sum_le_sum_of_subset_of_nonneg
        · intro e he
          obtain ⟨he, hd⟩ := mem_filter.mp he
          have heE := (mem_filter.mp he).1
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hE e heE).1, (hE e heE).2⟩, hd⟩
        · intro e _ _
          positivity
  calc
    _ ≤ ∑ r ∈ P, ∑ e ∈ (Icc 1 N).filter (fun e => r^2 ∣ e), 1 / (e : ℝ) := hsum
    _ ≤ ∑ r ∈ P, (1+log N) / (r : ℝ)^2 := by
      apply sum_le_sum
      intro r hr
      have hYr : Y ≤ (r : ℝ) := Nat.ceil_le.mp (mem_Icc.mp hr).1
      have hr0 : 0 < r := by exact_mod_cast (show (0 : ℝ) < r by linarith)
      simpa only [Nat.cast_pow] using omega3_reciprocal_multiples_le N (r^2) (pow_pos hr0 _)
    _ = (1+log N) * ∑ r ∈ P, 1 / (r : ℝ)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    _ ≤ (1+log N) * (1/(Y-1)) :=
      mul_le_mul_of_nonneg_left (reciprocal_square_tail N hY) (by positivity)
    _ = _ := by ring

namespace Family

universe u

variable {α : Type u} {N : ℕ} (L : Family α N)

noncomputable def squareRawMass (Y : ℝ) : ℝ :=
  ∑ c ∈ L.labels.filter (fun c => Sq (L.cofactor c) Y),
    L.weight c * ((L.primes c).card : ℝ)

theorem squareRawMass_le {Y F : ℝ} (hY : 2 ≤ Y) (hF : 0 ≤ F)
    (hfibre : ∀ e, (∑ c ∈ L.labels.filter (fun c => L.cofactor c = e), L.weight c) ≤ F) :
    L.squareRawMass Y ≤ F * N * (1+log N) / (Y-1) := by
  let E := L.labels.image L.cofactor
  have hE : ∀ e ∈ E, 0 < e ∧ e ≤ N := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp he
    exact ⟨(L.geometry c hc).1, L.cofactor_le hc⟩
  have hinner (e : ℕ) :
      (∑ c ∈ L.labels.filter (fun c => L.cofactor c = e),
        L.weight c * (if Sq (L.cofactor c) Y then ((L.primes c).card : ℝ) else 0)) ≤
        if Sq e Y then F * N * (1 / (e : ℝ)) else 0 := by
    by_cases hb : Sq e Y
    · rw [ite_eq_left hb]
      calc
        _ ≤ ∑ c ∈ L.labels.filter (fun c => L.cofactor c = e),
            L.weight c * ((N : ℝ) / e) := by
          apply sum_le_sum
          intro c hc
          obtain ⟨hc, he⟩ := mem_filter.mp hc
          rw [he, ite_eq_left hb]
          apply mul_le_mul_of_nonneg_left _ (L.weight_nonneg c hc)
          simpa only [he] using L.primes_card_le hc
        _ = (∑ c ∈ L.labels.filter (fun c => L.cofactor c = e), L.weight c) * ((N : ℝ) / e) :=
          (sum_mul ..).symm
        _ ≤ F * ((N : ℝ) / e) := mul_le_mul_of_nonneg_right (hfibre e) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hb]
      apply le_of_eq
      apply sum_eq_zero
      intro c hc
      rw [(mem_filter.mp hc).2, ite_eq_right hb, mul_zero]
  calc
    _ = ∑ c ∈ L.labels, L.weight c *
        (if Sq (L.cofactor c) Y then ((L.primes c).card : ℝ) else 0) := by
      simp only [squareRawMass, sum_filter, mul_ite, mul_zero]
    _ = ∑ e ∈ E, ∑ c ∈ L.labels.filter (fun c => L.cofactor c = e),
        L.weight c * (if Sq (L.cofactor c) Y then ((L.primes c).card : ℝ) else 0) :=
      (sum_fiberwise_of_maps_to (fun _ hc => mem_image_of_mem _ hc) _).symm
    _ ≤ ∑ e ∈ E, if Sq e Y then F * N * (1 / (e : ℝ)) else 0 :=
      sum_le_sum (fun e _ => hinner e)
    _ = F * N * ∑ e ∈ E.filter (fun e => Sq e Y), 1 / (e : ℝ) := by
      rw [sum_filter, mul_sum]
      apply sum_congr rfl
      intro e _
      split_ifs <;> ring
    _ ≤ F * N * ((1+log N)/(Y-1)) :=
      mul_le_mul_of_nonneg_left (square_reciprocal_le N E hY hE) (by positivity)
    _ = _ := by ring

end Family

end LabelledPhysical

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthMainMass

namespace Wu2008DoubleSieve

open Real Filter

open scoped Topology

theorem X9_le_J9_add_epsilon {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      X9 N ≤ (J9 + ε) * N / log N := by
  let η := min 1 (ε / (J9 + 2))
  have hJ : 0 ≤ J9 := J9_nonneg
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηE : η * (J9 + 2) ≤ ε :=
    (le_div_iff₀ (by linarith : 0 < J9 + 2)).mp (min_le_right _ _)
  have hconstant : (1 + η) * (J9 + η) ≤ J9 + ε := by
    nlinarith [mul_le_mul_of_nonneg_left hη1 hη.le]
  have hevent : ∀ᶠ N : ℕ in atTop, 512 ≤ N ∧
      X9 N ≤ (J9 + ε) * N / log N := by
    filter_upwards [X9_sharp_pair_bound hη, ninthMainPairSum_eventually_le hη,
      eventually_ge_atTop (512 : ℕ)] with N hpnt hquad hN
    have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
    refine ⟨hN, ?_⟩
    calc
      X9 N ≤ (1 + η) * ((N : ℝ) / log N) * ninthMainPairSum N := hpnt
      _ ≤ (1 + η) * ((N : ℝ) / log N) * (J9 + η) :=
        mul_le_mul_of_nonneg_left hquad (by positivity)
      _ = ((1 + η) * (J9 + η)) * ((N : ℝ) / log N) := by ring
      _ ≤ (J9 + ε) * ((N : ℝ) / log N) :=
        mul_le_mul_of_nonneg_right hconstant (by positivity)
      _ = _ := by ring
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevent
  exact ⟨max T 512, le_max_right _ _, fun N hN => (hT N ((le_max_left _ _).trans hN)).2⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NinthCoefficientClosure

namespace Wu2008DoubleSieve

open Real Filter

open scoped Topology

private theorem wu1127_ninth_density_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℝ, 0 < z ∧ z < 1 / 2 ∧
      ((1 + z) * (1 + z * exp (-eulerMascheroniConstant)) *
        (8 / (1 - 2 * z))) * (J9 + z) ≤ 8 * J9 + ε := by
  let f : ℝ → ℝ := fun z => ((1 + z) * (1 + z * exp (-eulerMascheroniConstant)) *
    (8 / (1 - 2 * z))) * (J9 + z)
  have hf : ContinuousAt f 0 := by
    dsimp [f]
    fun_prop (disch := norm_num)
  obtain ⟨d, hd, hfd⟩ := Metric.continuousAt_iff.mp hf ε hε
  let z := min (d / 2) (1 / 20)
  have hz : 0 < z := lt_min (by positivity) (by norm_num)
  have hzd : z < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hz20 : z ≤ 1 / 20 := min_le_right _ _
  have hdist : dist z 0 < d := by simpa only [Real.dist_eq, sub_zero, abs_of_pos hz] using hzd
  have h := (abs_lt.mp (show |f z - f 0| < ε by
    simpa only [Real.dist_eq] using hfd hdist)).2
  refine ⟨z, hz, by linarith, ?_⟩
  dsimp [f] at h ⊢
  norm_num at h
  linarith

theorem T9_upper_coefficient_eight {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((T9 N (ninthProfileW N) (ninthProfileU N)).card : ℝ) ≤
        (8 * J9 + ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  have hc : 0 < wuSingularSeries 1 := wuSingularSeries_pos 1 (by norm_num)
  obtain ⟨z, hz, hzhi, hcoef⟩ := wu1127_ninth_density_parameters (show 0 < ε / 2 by positivity)
  obtain ⟨T1, hT1, hupper⟩ := T9_upper_source_error_paid hz hzhi hz
    (show 0 < ε * wuSingularSeries 1 / 2 by positivity)
  obtain ⟨T2, _, hmass⟩ := X9_le_J9_add_epsilon hz
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hNp : 0 < N := by omega
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := wuSingularSeries_pos N hNp
  have hClow := wuSingularSeries_le_of_dvd (by norm_num : 0 < (1 : ℕ)) hNp (one_dvd N)
  let K := (1 + z) * (1 + z * exp (-eulerMascheroniConstant)) * (8 / (1 - 2 * z))
  have hK : 0 ≤ K := by
    have hden : 0 < 1 - 2 * z := by linarith
    dsimp [K]
    positivity
  have hm := mul_le_mul_of_nonneg_left (hmass N hN2)
    (show 0 ≤ K * wuSingularSeries N / log N by positivity)
  have hu := hupper N hN1 he
  change _ ≤ K * wuSingularSeries N / log N * X9 N + _ at hu
  have hc2 := mul_le_mul_of_nonneg_right hcoef
    (show 0 ≤ wuSingularSeries N * N / log N ^ (2 : ℕ) by positivity)
  have herr := mul_le_mul_of_nonneg_left hClow
    (show 0 ≤ ε / 2 * N / log N ^ (2 : ℕ) by positivity)
  calc
    _ ≤ K * wuSingularSeries N / log N * ((J9 + z) * N / log N) +
        (ε * wuSingularSeries 1 / 2) * N / log N ^ (2 : ℕ) := by linarith
    _ = (K * (J9 + z)) * (wuSingularSeries N * N / log N ^ (2 : ℕ)) +
        (ε / 2 * N / log N ^ (2 : ℕ)) * wuSingularSeries 1 := by ring
    _ ≤ (8 * J9 + ε / 2) * (wuSingularSeries N * N / log N ^ (2 : ℕ)) +
        (ε / 2 * N / log N ^ (2 : ℕ)) * wuSingularSeries N := add_le_add hc2 herr
    _ = _ := by ring

theorem variableS3Main_upper_F9 {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (variableS3Main N (ninthProfileW N) (ninthProfileU N) : ℝ) ≤
        (8 * J9 + ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  have hc : 0 < wuSingularSeries 1 := wuSingularSeries_pos 1 (by norm_num)
  obtain ⟨T1, hT1, hT9⟩ := T9_upper_coefficient_eight (show 0 < ε / 2 by positivity)
  obtain ⟨T2, _, hpay⟩ := ninth_power_log_error_budget 0
    (show 0 < 5 / ninthProfileK2 ^ 2 by norm_num [ninthProfileK2])
    (show 0 < ninthProfileK1 by norm_num [ninthProfileK1])
    (show 0 < ε * wuSingularSeries 1 / 2 by positivity)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hN512 := hT1.trans hN1
  have hNp : 0 < N := by omega
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hw := (ninth_fixed_cutoffs_ge hN512).1
  have hfinite := variableS3Main_le_T9_add_error (by omega : 4 ≤ N) he
    (by norm_num [ninthProfileK1] : 1 / 14 ≤ ninthProfileK1)
    (by norm_num [ninthProfileK1] : ninthProfileK1 ≤ 1 / 3)
    (by norm_num [ninthProfileK1, ninthProfileK2] : ninthProfileK1 ≤ ninthProfileK2) hw
  change (variableS3Main N (ninthProfileW N) (ninthProfileU N) : ℝ) ≤
    ((T9 N (ninthProfileW N) (ninthProfileU N)).card : ℝ) +
      (5 / ninthProfileK2 ^ 2) * (N : ℝ) ^ (1 - ninthProfileK1) at hfinite
  have heq : (5 / ninthProfileK2 ^ 2) * (N : ℝ) ^ (1 - ninthProfileK1) =
      (5 / ninthProfileK2 ^ 2) * N * log N ^ (0 : ℕ) / (N : ℝ) ^ ninthProfileK1 := by
    rw [rpow_sub (by positivity : (0 : ℝ) < N), rpow_one, pow_zero]
    ring
  rw [heq] at hfinite
  have hp := hpay N hN2
  have ht := hT9 N hN1 he
  have hClow := wuSingularSeries_le_of_dvd (by norm_num : 0 < (1 : ℕ)) hNp (one_dvd N)
  have herr := mul_le_mul_of_nonneg_left hClow
    (show 0 ≤ ε / 2 * N / log N ^ (2 : ℕ) by positivity)
  have hpaid : (ε * wuSingularSeries 1 / 2) * N / log N ^ (2 : ℕ) ≤
      ε / 2 * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
    calc
      _ = (ε / 2 * N / log N ^ (2 : ℕ)) * wuSingularSeries 1 := by ring
      _ ≤ (ε / 2 * N / log N ^ (2 : ℕ)) * wuSingularSeries N := herr
      _ = _ := by ring
  calc
    _ ≤ (8 * J9 + ε / 2) * wuSingularSeries N * N / log N ^ (2 : ℕ) +
        ε / 2 * wuSingularSeries N * N / log N ^ (2 : ℕ) := by linarith
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthFixedEndpoint

namespace Wu2008DoubleSieve.SeventhEighth

open Finset Real

theorem finite_switching_power {N : ℕ} {k : ℝ} {D : Finset (ℕ × ℕ)}
    (hN : 4 ≤ N) (he : Even N) (hk : 0 < k) (hkhi : k ≤ 1 / 2)
    (hD : PairDomain N k D) (hcut : 2 ≤ (N : ℝ) ^ k)
    (hg : ∀ t ∈ D, Nat.Prime t.1 ∧ Nat.Prime t.2 ∧ N ≤ t.1 * t.2 ^ 3) :
    ((∑ t ∈ D, sieveCount N (t.1 * t.2) (N * t.1) t.2 : ℤ) : ℝ) ≤
      ((physical N D).card : ℝ) + (5 / k ^ 2) * (N : ℝ) ^ (1 - k) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hsqrt : sqrt N ≤ (N : ℝ) ^ (1 - k) := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hone : 1 ≤ (N : ℝ) ^ (1 - k) := one_le_rpow hN1 (by linarith)
  have hb := divisorBad_bound hN he hk hD
  have hs := squareBad_bound hN he hk hD hcut
  have hu := unitBad_bound hN he hk hD
  have hsq := mul_le_mul_of_nonneg_left (add_le_add hsqrt hone)
    (by positivity : 0 ≤ 1 / k ^ 2)
  have hf := finite_switching hN he hg
  have hfR : ((∑ t ∈ D, sieveCount N (t.1 * t.2) (N * t.1) t.2 : ℤ) : ℝ) ≤
      ((physical N D).card : ℝ) + ((divisorBad N D).card : ℝ) +
        ((squareBad N D).card : ℝ) + ((unitBad N D).card : ℝ) := by
    exact_mod_cast hf
  calc
    _ ≤ ((physical N D).card : ℝ) + 1 / k ^ 2 *
        ((N : ℝ) ^ (1 - k) + (N : ℝ) ^ (1 - k)) +
        2 / k ^ 2 * (N : ℝ) ^ (1 - k) + 1 / k ^ 2 * (N : ℝ) ^ (1 - k) := by
      linarith
    _ = _ := by ring

theorem lowerS2_fixed_le_physicalT7 {N : ℕ} (hN : 4 ≤ N) (he : Even N)
    (hz : 2 ≤ z N) :
    (lowerS2 N (w N) (u N) : ℝ) ≤ ((physicalT7 N).card : ℝ) +
      (5 / alpha ^ 2) * (N : ℝ) ^ (1 - alpha) := by
  exact finite_switching_power hN he (by norm_num [alpha]) (by norm_num [alpha])
    (seventh_pairDomain (by omega)) hz (seventh_geometry (by omega))

theorem lowerS3_fixed_le_physicalT8 {N : ℕ} (hN : 4 ≤ N) (he : Even N)
    (hz : 2 ≤ z N) :
    (lowerS3 N (z N) (v N) : ℝ) ≤ ((physicalT8 N).card : ℝ) +
      (5 / alpha ^ 2) * (N : ℝ) ^ (1 - alpha) := by
  exact finite_switching_power hN he (by norm_num [alpha]) (by norm_num [alpha])
    (eighth_pairDomain N) hz (eighth_geometry (by omega))

theorem fixed_weighted_switching_power {N : ℕ} (hN : 4 ≤ N) (he : Even N)
    (hz : 2 ≤ z N) :
    ((2 * lowerS2 N (w N) (u N) + lowerS3 N (z N) (v N) : ℤ) : ℝ) ≤
      2 * ((physicalT7 N).card : ℝ) + ((physicalT8 N).card : ℝ) +
        (15 / alpha ^ 2) * (N : ℝ) ^ (1 - alpha) := by
  have h7 := lowerS2_fixed_le_physicalT7 hN he hz
  have h8 := lowerS3_fixed_le_physicalT8 hN he hz
  push_cast
  calc
    _ ≤ 2 * (((physicalT7 N).card : ℝ) +
        5 / alpha ^ 2 * (N : ℝ) ^ (1 - alpha)) +
        (((physicalT8 N).card : ℝ) + 5 / alpha ^ 2 * (N : ℝ) ^ (1 - alpha)) := by
      linarith
    _ = _ := by ring

theorem exists_fixed_cutoff : ∃ T : ℕ, ∀ N : ℕ, T ≤ N → 2 ≤ z N := by
  obtain ⟨T, hT⟩ := exists_nat_ge ((2 : ℝ) ^ (1 / alpha))
  refine ⟨T, ?_⟩
  intro N hN
  have hbound : (2 : ℝ) ^ (1 / alpha) ≤ N :=
    hT.trans (by exact_mod_cast hN)
  have hp := rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ (1 / alpha)) hbound
    (by norm_num [alpha] : 0 ≤ alpha)
  have heq : ((2 : ℝ) ^ (1 / alpha)) ^ alpha = 2 := by
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [alpha]
  rw [heq] at hp
  exact hp

theorem fixed_weighted_switching_epsilon {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((2 * lowerS2 N (w N) (u N) + lowerS3 N (z N) (v N) : ℤ) : ℝ) ≤
        2 * ((physicalT7 N).card : ℝ) + ((physicalT8 N).card : ℝ) +
          ε * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  have hC1 : 0 < wuSingularSeries 1 := wuSingularSeries_pos 1 (by norm_num)
  obtain ⟨Tcut, hcut⟩ := exists_fixed_cutoff
  obtain ⟨Tpay, hTpay, hpay⟩ := ninth_power_log_error_budget 0
    (by norm_num [alpha] : 0 < 15 / alpha ^ 2)
    (by norm_num [alpha] : 0 < alpha)
    (show 0 < ε * wuSingularSeries 1 by positivity)
  refine ⟨max Tcut Tpay, hTpay.trans (le_max_right _ _), ?_⟩
  intro N hN he
  have hNc := (le_max_left Tcut Tpay).trans hN
  have hNp := (le_max_right Tcut Tpay).trans hN
  have hN512 := hTpay.trans hNp
  have hpos : 0 < N := by omega
  have hf := fixed_weighted_switching_power (by omega : 4 ≤ N) he (hcut N hNc)
  have herr := hpay N hNp
  have heq : (15 / alpha ^ 2) * (N : ℝ) ^ (1 - alpha) =
      (15 / alpha ^ 2) * N * log N ^ (0 : ℕ) / (N : ℝ) ^ alpha := by
    rw [rpow_sub (by positivity : (0 : ℝ) < N), rpow_one, pow_zero]
    ring
  rw [← heq] at herr
  have hClow := wuSingularSeries_le_of_dvd (by norm_num : 0 < (1 : ℕ)) hpos (one_dvd N)
  have hCpay := mul_le_mul_of_nonneg_left hClow
    (show 0 ≤ ε * N / log N ^ (2 : ℕ) by positivity)
  have hpaid : ε * wuSingularSeries 1 * N / log N ^ (2 : ℕ) ≤
      ε * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
    calc
      _ = (ε * N / log N ^ (2 : ℕ)) * wuSingularSeries 1 := by ring
      _ ≤ (ε * N / log N ^ (2 : ℕ)) * wuSingularSeries N := hCpay
      _ = _ := by ring
  linarith

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthClassicalGeometry

namespace Wu2008DoubleSieve.SeventhEighth

open Real Set Finset

theorem classical_pair_log_geometry {N a b : ℕ} {s u : ℝ}
    (hN : 1 < N) (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hsa : (N : ℝ) ^ s ≤ a) (hub : (N : ℝ) ^ u ≤ b)
    (hsize : a * b ^ 2 < N) :
    s ≤ ninthMainCoordinate N a ∧ u ≤ ninthMainCoordinate N b ∧
      ninthMainCoordinate N a < ninthMainCoordinate N b ∧
      ninthMainCoordinate N a + 2 * ninthMainCoordinate N b < 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.pos
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.pos
  have hlo := log_le_log (rpow_pos_of_pos hN0 s) hsa
  have hu := log_le_log (rpow_pos_of_pos hN0 u) hub
  rw [log_rpow hN0] at hlo hu
  have horder := log_lt_log ha0 (show (a : ℝ) < b by exact_mod_cast hab)
  have hs : (a : ℝ) * (b : ℝ) ^ (2 : ℕ) < N := by exact_mod_cast hsize
  have hlogs := log_lt_log (mul_pos ha0 (sq_pos_of_pos hb0)) hs
  rw [log_mul ha0.ne' (sq_pos_of_pos hb0).ne', log_pow] at hlogs
  norm_num only [Nat.cast_ofNat] at hlogs
  refine ⟨(le_div_iff₀ hL).mpr hlo, (le_div_iff₀ hL).mpr hu,
    (div_lt_div_iff_of_pos_right hL).mpr horder, ?_⟩
  unfold ninthMainCoordinate
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hL, one_mul]
  exact hlogs

theorem seventh_pair_log_domain {N : ℕ} (hN : 1 < N) {a b : ℕ}
    (hp : (a, b) ∈ seventhPairs N) :
    sigma ≤ ninthMainCoordinate N a ∧ ninthMainCoordinate N a < 1 / 3 ∧
      ninthMainCoordinate N a < ninthMainCoordinate N b ∧
      ninthMainCoordinate N b < (1 - ninthMainCoordinate N a) / 2 := by
  obtain ⟨hm, hu⟩ := mem_filter.mp hp
  obtain ⟨ha, hb, _, _, _, hub, hab, hs⟩ := lowerPairs_data hm
  obtain ⟨hlo, _, hab', hs'⟩ := classical_pair_log_geometry hN ha hb hab hu hub hs
  exact ⟨hlo, by linarith, hab', by linarith⟩

theorem eighth_pair_log_domain {N : ℕ} (hN : 1 < N) {a b : ℕ}
    (hp : (a, b) ∈ eighthPairs N) :
    alpha ≤ ninthMainCoordinate N a ∧ ninthMainCoordinate N a < 1 / 3 ∧
      (1 / 3 : ℝ) ≤ ninthMainCoordinate N b ∧
      ninthMainCoordinate N b < (1 - ninthMainCoordinate N a) / 2 := by
  obtain ⟨hm, _⟩ := mem_filter.mp hp
  obtain ⟨ha, hb, _, _, hza, hvb, hab, hs⟩ := lowerPairs_data hm
  obtain ⟨hlo, hv, hab', hs'⟩ := classical_pair_log_geometry hN ha hb hab hza hvb hs
  exact ⟨hlo, by linarith, hv, by linarith⟩

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthClassicalDistribution

namespace Wu2008DoubleSieve.SeventhEighth

open Finset Real

open scoped Classical

def ClassicalPairGeometry (N : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, p.1.Prime ∧ p.2.Prime ∧ p.1 < p.2 ∧
    (N : ℝ) ^ alpha ≤ p.1 ∧ p.1 * p.2 ^ 2 < N ∧ 3 ≤ p.2

noncomputable def classicalPairRepresentative (S : Finset (ℕ × ℕ)) (m : ℕ) : ℕ × ℕ :=
  if h : ∃ p ∈ S, ninthPairProduct p = m then h.choose else (0, 0)

noncomputable def classicalPairLower (S : Finset (ℕ × ℕ)) (m : ℕ) : ℝ :=
  ((classicalPairRepresentative S m).2 : ℝ) - 1

noncomputable def classicalPairR1 (N : ℕ) (S : Finset (ℕ × ℕ)) (D : ℕ) (Z : ℝ) : ℝ :=
  ∑ q ∈ omega3SieveModuli N D Z, (3 : ℝ) ^ q.primeFactors.card *
    |∑ p ∈ S.filter (fun p => (ninthPairProduct p).Coprime q),
      omega3ProfileError N q (ninthPairProduct p) ((p.2 : ℝ) - 1)
        (ninthProfileUpper N (ninthPairProduct p))|

theorem classicalPair_injective {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) : Set.InjOn ninthPairProduct S := by
  intro p hp p' hp' he
  obtain ⟨ha, hb, hab, _⟩ := hS p hp
  obtain ⟨ha', hb', hab', _⟩ := hS p' hp'
  exact ninth_ordered_prime_product_injective ha hb ha' hb' hab hab' he

theorem classicalPairRepresentative_eq {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {p : ℕ × ℕ} (hp : p ∈ S) :
    classicalPairRepresentative S (ninthPairProduct p) = p := by
  have h : ∃ p' ∈ S, ninthPairProduct p' = ninthPairProduct p := ⟨p, hp, rfl⟩
  rw [classicalPairRepresentative, dite_eq_left h]
  exact classicalPair_injective hS h.choose_spec.1 hp h.choose_spec.2

theorem classicalPair_balanced {N : ℕ} (hN : 1 < N) {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {p : ℕ × ℕ} (hp : p ∈ S) :
    (N : ℝ) ^ alpha ≤ ninthPairProduct p ∧
      (ninthPairProduct p : ℝ) ≤ (N : ℝ) ^ (1 - alpha) := by
  obtain ⟨ha, hb, hab, hlow, hsize, _⟩ := hS p hp
  have ha0 : (0 : ℝ) < p.1 := by exact_mod_cast ha.pos
  have hb0 : (0 : ℝ) < p.2 := by exact_mod_cast hb.pos
  have hb1 : (1 : ℝ) ≤ p.2 := by exact_mod_cast hb.one_lt.le
  have habR : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast hab.le
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm0 : (0 : ℝ) ≤ ninthPairProduct p := by positivity
  have hs : (ninthPairProduct p : ℝ) * p.2 < N := by
    have : ninthPairProduct p * p.2 < N := by
      simpa only [ninthPairProduct, pow_two, mul_assoc] using hsize
    exact_mod_cast this
  constructor
  · exact hlow.trans (by simpa only [ninthPairProduct, Nat.cast_mul] using
      le_mul_of_one_le_right ha0.le hb1)
  · have hmul : (ninthPairProduct p : ℝ) * (N : ℝ) ^ alpha ≤ N :=
      (mul_le_mul_of_nonneg_left (hlow.trans habR) hm0).trans hs.le
    rw [rpow_sub hNR, rpow_one]
    exact (le_div_iff₀ (rpow_pos_of_pos hNR alpha)).mpr hmul

theorem classicalPair_interval {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {p : ℕ × ℕ} (hp : p ∈ S) :
    2 ≤ (p.2 : ℝ) - 1 ∧
      (p.2 : ℝ) - 1 ≤ ninthProfileUpper N (ninthPairProduct p) ∧
      (ninthPairProduct p : ℝ) * ninthProfileUpper N (ninthPairProduct p) ≤ N := by
  obtain ⟨ha, hb, _, _, hsize, hb3⟩ := hS p hp
  have hm : 0 < ninthPairProduct p := Nat.mul_pos ha.pos hb.pos
  have hN : 0 < N := by omega
  have hs : ninthPairProduct p * p.2 < N := by
    simpa only [ninthPairProduct, pow_two, mul_assoc] using hsize
  have hu := (ninthProfileUpper_nat_iff hN hm).mpr hs
  have hbR : (3 : ℝ) ≤ p.2 := by exact_mod_cast hb3
  refine ⟨by linarith, by linarith, ?_⟩
  have hmR : (ninthPairProduct p : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [ninthProfileUpper, mul_div_cancel₀ _ hmR]
  linarith

theorem classicalPair_error_sum {N q : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) :
    (∑ m ∈ (S.image ninthPairProduct).filter (fun m => m.Coprime q),
      omega3ProfileError N q m (classicalPairLower S m) (ninthProfileUpper N m)) =
    ∑ p ∈ S.filter (fun p => (ninthPairProduct p).Coprime q),
      omega3ProfileError N q (ninthPairProduct p) ((p.2 : ℝ) - 1)
        (ninthProfileUpper N (ninthPairProduct p)) := by
  rw [sum_filter, sum_image (classicalPair_injective hS), sum_filter]
  apply sum_congr rfl
  intro p hp
  simp only [classicalPairLower, classicalPairRepresentative_eq hS hp]

theorem classicalPair_balanced_distribution (A : ℝ) {δ : ℝ}
    (hA : 0 < A) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ S : Finset (ℕ × ℕ), ClassicalPairGeometry N S → ∀ Z : ℝ,
        classicalPairR1 N S (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1) Z ≤
          C * N / log (N : ℝ) ^ A := by
  obtain ⟨C, hC, T, hT, hdist⟩ := omega3_balanced_interval_distribution A alpha 1
    hA (by norm_num [alpha]) (by norm_num) hδ
  refine ⟨C, hC, T, hT, ?_⟩
  intro N hN S hS Z
  have hN1 : 1 < N := by omega
  have h := hdist N hN (S.image ninthPairProduct) (fun _ => 1)
    (classicalPairLower S) (ninthProfileUpper N)
    (by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
      exact classicalPair_balanced hN1 hS hp)
    (by intro m _; norm_num)
    (by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
      simpa only [classicalPairLower, classicalPairRepresentative_eq hS hp] using
        classicalPair_interval hS hp) Z
  simpa only [one_mul, classicalPair_error_sum hS, classicalPairR1] using h

theorem seventh_classicalPairGeometry {N : ℕ} (hN : 512 ≤ N) :
    ClassicalPairGeometry N (seventhPairs N) := by
  intro p hp
  obtain ⟨hm, _⟩ := mem_filter.mp hp
  obtain ⟨ha, hb, _, _, hwa, hub, hab, hsize⟩ := lowerPairs_data hm
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlow : (N : ℝ) ^ alpha ≤ p.1 :=
    (rpow_le_rpow_of_exponent_le hN1 (by norm_num [alpha, beta] : alpha ≤ beta)).trans hwa
  have hu : 4 ≤ u N := (ninth_fixed_cutoffs_ge hN).2
  have hb3 : (3 : ℝ) ≤ p.2 := by linarith
  exact ⟨ha, hb, hab, hlow, hsize, by exact_mod_cast hb3⟩

theorem eighth_classicalPairGeometry {N : ℕ} (hN : 512 ≤ N) :
    ClassicalPairGeometry N (eighthPairs N) := by
  intro p hp
  obtain ⟨hm, _⟩ := mem_filter.mp hp
  obtain ⟨ha, hb, _, _, hza, hvb, hab, hsize⟩ := lowerPairs_data hm
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hu : 4 ≤ u N := (ninth_fixed_cutoffs_ge hN).2
  have huv : u N ≤ v N := rpow_le_rpow_of_exponent_le hN1
    (by norm_num [sigma, alpha] : sigma ≤ (1 / 3 : ℝ))
  have hb3 : (3 : ℝ) ≤ p.2 := by linarith
  exact ⟨ha, hb, hab, hza, hsize, by exact_mod_cast hb3⟩

theorem classicalPair_lower_nat_iff (b r : ℕ) :
    (b : ℝ) - 1 < (r : ℝ) ↔ b ≤ r := by
  have h : (b : ℤ) - 1 < (r : ℤ) ↔ b ≤ r := by omega
  exact_mod_cast h

theorem classicalPair_physical_fibre {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {p : ℕ × ℕ} (hp : p ∈ S) :
    ((range (N + 1)).filter (fun r : ℕ => r.Prime ∧ p.2 ≤ r ∧
      p.1 * p.2 * r < N ∧ (N - p.1 * p.2 * r).Prime)) =
    (omega3ProfilePrimes N ((p.2 : ℝ) - 1) (ninthProfileUpper N (ninthPairProduct p))).filter
      (fun r => (N - ninthPairProduct p * r).Prime) := by
  obtain ⟨ha, hb, _, _, hs, _⟩ := hS p hp
  have hN : 0 < N := by omega
  have hm : 0 < ninthPairProduct p := Nat.mul_pos ha.pos hb.pos
  ext r
  simp only [omega3ProfilePrimes, mem_filter, classicalPair_lower_nat_iff,
    ninthPairProduct, ninthProfileUpper_nat_iff hN (show 0 < p.1 * p.2 from hm)]
  tauto

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthClassicalMass

namespace Wu2008DoubleSieve.SeventhEighth

open Finset Set Real Filter LiLiuPrereqBuchstab

open scoped Classical Topology

noncomputable def classicalProfile (N : ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  omega3ProfilePrimes N ((p.2 : ℝ) - 1) (ninthProfileUpper N (ninthPairProduct p))

noncomputable def classicalMass (N : ℕ) (S : Finset (ℕ × ℕ)) : ℝ :=
  ∑ p ∈ S, ((classicalProfile N p).card : ℝ)

noncomputable def classicalPairSum (N : ℕ) (S : Finset (ℕ × ℕ)) : ℝ :=
  ∑ p ∈ S,
    (1 / (1 - ninthMainCoordinate N p.1 - ninthMainCoordinate N p.2)) /
      ((p.1 : ℝ) * p.2)

theorem classicalProfile_card_le_primePi {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {p : ℕ × ℕ} (hp : p ∈ S) :
    ((classicalProfile N p).card : ℝ) ≤ primePi ((N : ℝ) / ninthPairProduct p) := by
  obtain ⟨ha, hb, _, _, hs, _⟩ := hS p hp
  have hN : 0 < N := by omega
  have hm : 0 < ninthPairProduct p := Nat.mul_pos ha.pos hb.pos
  have hm0 : (0 : ℝ) < ninthPairProduct p := by exact_mod_cast hm
  have hsub : classicalProfile N p ⊆
      (Finset.Icc 0 ⌊(N : ℝ) / ninthPairProduct p⌋₊).filter Nat.Prime := by
    intro r hr
    obtain ⟨_, hrp, _, hru⟩ := mem_filter.mp hr
    have hsize := (ninthProfileUpper_nat_iff hN hm).mp hru
    have hsR : (ninthPairProduct p : ℝ) * r ≤ N := by exact_mod_cast hsize.le
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor
      ((le_div_iff₀ hm0).mpr (by simpa only [mul_comm] using hsR))⟩, hrp⟩
  calc
    _ ≤ (((Finset.Icc 0 ⌊(N : ℝ) / ninthPairProduct p⌋₊).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ = _ := by
      rw [primePi_eq_sum_indicator]
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem classicalPair_prefix_lower {N : ℕ} (hN : 1 < N) {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {p : ℕ × ℕ} (hp : p ∈ S) :
    (N : ℝ) ^ alpha ≤ (N : ℝ) / ninthPairProduct p := by
  obtain ⟨ha, hb, _⟩ := hS p hp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm0 : (0 : ℝ) < ninthPairProduct p := by exact_mod_cast Nat.mul_pos ha.pos hb.pos
  apply (le_div_iff₀ hm0).mpr
  calc
    (N : ℝ) ^ alpha * ninthPairProduct p ≤
        (N : ℝ) ^ alpha * (N : ℝ) ^ (1 - alpha) :=
      mul_le_mul_of_nonneg_left (classicalPair_balanced hN hS hp).2 (rpow_nonneg hN0.le _)
    _ = N := by rw [← rpow_add hN0, add_sub_cancel, rpow_one]

theorem classicalProfile_sharp_prefix_uniform {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset (ℕ × ℕ), ClassicalPairGeometry N S →
      ∀ p ∈ S, ((classicalProfile N p).card : ℝ) ≤
        (1 + τ) * ((N : ℝ) / ninthPairProduct p / log ((N : ℝ) / ninthPairProduct p)) := by
  have hwTop : Tendsto (fun N : ℕ => (N : ℝ) ^ alpha) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [alpha] : 0 < alpha)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hwTop.eventually (eventually_ge_atTop primeErrorStart),
    hwTop.eventually (eventually_ge_atTop (2 : ℝ)),
    (tendsto_primeErrorEnvelope.comp hwTop).eventually (gt_mem_nhds hτ)]
    with N hN hstart htwo henv
  intro S hS p hp
  have hx := classicalPair_prefix_lower (by omega) hS hp
  have hx2 := htwo.trans hx
  have hx0 : 0 < (N : ℝ) / ninthPairProduct p := by linarith
  have hlog : 0 < log ((N : ℝ) / ninthPairProduct p) := log_pos (by linarith)
  have hpnt := primePi_error_le hstart hx
  have he := (le_abs_self _).trans hpnt
  have herr := mul_le_mul_of_nonneg_right henv.le (div_nonneg hx0.le hlog.le)
  have hprefix := classicalProfile_card_le_primePi hS hp
  dsimp only [Function.comp_apply] at herr
  nlinarith

theorem classical_pair_prefix_normalization {N a b : ℕ} (hN : 1 < N)
    (ha : a.Prime) (hb : b.Prime) :
    (N : ℝ) / (a * b : ℕ) / log ((N : ℝ) / (a * b : ℕ)) =
      ((N : ℝ) / log N) *
        ((1 / (1 - ninthMainCoordinate N a - ninthMainCoordinate N b)) /
          ((a : ℝ) * b)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hN)).ne'
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.pos
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.pos
  have he : log ((N : ℝ) / (a * b : ℕ)) =
      log N * (1 - ninthMainCoordinate N a - ninthMainCoordinate N b) := by
    simp only [Nat.cast_mul]
    rw [log_div hN0.ne' (mul_pos ha0 hb0).ne', log_mul ha0.ne' hb0.ne']
    unfold ninthMainCoordinate
    field_simp
    ring
  rw [he]
  simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

theorem classicalMass_sharp_pair_bound {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset (ℕ × ℕ), ClassicalPairGeometry N S →
      classicalMass N S ≤ (1 + τ) * ((N : ℝ) / log N) * classicalPairSum N S := by
  filter_upwards [classicalProfile_sharp_prefix_uniform hτ,
    eventually_ge_atTop (2 : ℕ)] with N hpnt hN
  intro S hS
  unfold classicalMass
  calc
    _ ≤ ∑ p ∈ S, (1 + τ) * ((N : ℝ) / log N) *
        ((1 / (1 - ninthMainCoordinate N p.1 - ninthMainCoordinate N p.2)) /
          ((p.1 : ℝ) * p.2)) := by
      apply sum_le_sum
      intro p hp
      have h := hpnt S hS p hp
      obtain ⟨ha, hb, _⟩ := hS p hp
      change _ ≤ (1 + τ) * ((N : ℝ) / (p.1 * p.2 : ℕ) /
        log ((N : ℝ) / (p.1 * p.2 : ℕ))) at h
      rw [classical_pair_prefix_normalization (by omega) ha hb] at h
      simpa only [mul_assoc] using h
    _ = _ := by rw [← mul_sum]; rfl

theorem seventh_eighth_mass_sharp_pair_bound {τ : ℝ} (hτ : 0 < τ) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      classicalMass N (seventhPairs N) ≤
        (1 + τ) * ((N : ℝ) / log N) * classicalPairSum N (seventhPairs N) ∧
      classicalMass N (eighthPairs N) ≤
        (1 + τ) * ((N : ℝ) / log N) * classicalPairSum N (eighthPairs N) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (classicalMass_sharp_pair_bound hτ)
  refine ⟨max T 512, le_max_right _ _, ?_⟩
  intro N hN
  have h512 := (le_max_right T 512).trans hN
  have h := hT N ((le_max_left T 512).trans hN)
  exact ⟨h _ (seventh_classicalPairGeometry h512), h _ (eighth_classicalPairGeometry h512)⟩

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ClassicalPairSieveCore

namespace Wu2008DoubleSieve.SeventhEighth

open Finset

open scoped Classical

open AnalyticNumberTheory.Sieve

open MathlibNt.SieveTheory.SwitchingPrinciple

open MathlibNt.SieveTheory.LinearSieve

noncomputable def classicalOutputWeight (N : ℕ) (S : Finset (ℕ × ℕ)) (b : ℕ) : ℝ :=
  ∑ p ∈ S, (((classicalProfile N p).filter
    (fun r => N - ninthPairProduct p * r = b)).card : ℝ)

noncomputable def classicalDivisible (N : ℕ) (S : Finset (ℕ × ℕ)) (q : ℕ) : ℝ :=
  ∑ p ∈ S, (((classicalProfile N p).filter
    (fun r => q ∣ N - ninthPairProduct p * r)).card : ℝ)

noncomputable def classicalResidual (N : ℕ) (S : Finset (ℕ × ℕ)) (q : ℕ) : ℝ :=
  ∑ p ∈ S.filter (fun p => (ninthPairProduct p).Coprime q),
    omega3ProfileError N q (ninthPairProduct p) ((p.2 : ℝ) - 1)
      (ninthProfileUpper N (ninthPairProduct p))

noncomputable def classicalMissingMass (N : ℕ) (S : Finset (ℕ × ℕ)) (q : ℕ) : ℝ :=
  ∑ p ∈ S.filter (fun p => ¬(ninthPairProduct p).Coprime q),
    ((classicalProfile N p).card : ℝ)

noncomputable def classicalR2 (N : ℕ) (S : Finset (ℕ × ℕ)) (D : ℕ) (Z : ℝ) : ℝ :=
  ∑ q ∈ omega3SieveModuli N D Z,
    ((3 : ℝ) ^ q.primeFactors.card / (Nat.totient q : ℝ)) * classicalMissingMass N S q

noncomputable def classicalSifted (N : ℕ) (S : Finset (ℕ × ℕ)) (Z : ℝ) : ℝ :=
  ∑ p ∈ S, (((classicalProfile N p).filter
    (fun r => Sifted N (N - ninthPairProduct p * r) Z)).card : ℝ)

noncomputable def classicalBoundingSieve (N : ℕ) (S : Finset (ℕ × ℕ))
    (he : Even N) (Z : ℝ) : BoundingSieve where
  support := range (N + 1)
  prodPrimes := ordinarySievePrimeProduct N Z
  prodPrimes_squarefree := ordinarySievePrimeProduct_squarefree _ _
  weights := classicalOutputWeight N S
  weights_nonneg := fun _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  totalMass := classicalMass N S
  nu := goldbachNu
  nu_mult := goldbachNu_isMultiplicative
  nu_pos_of_prime := fun _ hp _ => goldbachNu_pos_of_prime hp
  nu_lt_one_of_prime := fun _ hp hd => goldbachNu_lt_one_of_prime hp
    (ordinarySievePrimeProduct_prime_gt_two he Z hp hd)

theorem classicalMass_nonneg (N : ℕ) (S : Finset (ℕ × ℕ)) :
    0 ≤ classicalMass N S := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem classicalMissingMass_nonneg (N : ℕ) (S : Finset (ℕ × ℕ)) (q : ℕ) :
    0 ≤ classicalMissingMass N S q := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem classicalProfile_size {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {p : ℕ × ℕ} (hp : p ∈ S)
    {r : ℕ} (hr : r ∈ classicalProfile N p) : ninthPairProduct p * r < N := by
  obtain ⟨ha, hb, _, _, hs, _⟩ := hS p hp
  exact (ninthProfileUpper_nat_iff (by omega) (Nat.mul_pos ha.pos hb.pos)).mp
    (mem_filter.mp hr).2.2.2

theorem classicalProfile_AP {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {p : ℕ × ℕ} (hp : p ∈ S) (q : ℕ) :
    (classicalProfile N p).filter (fun r => Nat.ModEq q (ninthPairProduct p * r) N) =
    (classicalProfile N p).filter (fun r => q ∣ N - ninthPairProduct p * r) := by
  apply filter_congr
  intro r hr
  exact Nat.modEq_iff_dvd' (classicalProfile_size hS hp hr).le

theorem classicalProfile_AP_empty {N q : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {p : ℕ × ℕ} (hp : p ∈ S)
    (hq : q.Coprime N) (hmq : ¬(ninthPairProduct p).Coprime q) :
    (classicalProfile N p).filter (fun r => Nat.ModEq q (ninthPairProduct p * r) N) = ∅ := by
  rw [classicalProfile_AP hS hp q]
  apply eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hr, hd⟩ := mem_filter.mp hr
  have hgN : Nat.gcd (ninthPairProduct p) q ∣ N := by
    have hsub := (Nat.gcd_dvd_right (ninthPairProduct p) q).trans hd
    have hmul := (Nat.gcd_dvd_left (ninthPairProduct p) q).trans (dvd_mul_right _ r)
    simpa only [Nat.sub_add_cancel (classicalProfile_size hS hp hr).le] using dvd_add hsub hmul
  have hg1 := Nat.dvd_gcd (Nat.gcd_dvd_right (ninthPairProduct p) q) hgN
  rw [hq.gcd_eq_one] at hg1
  exact hmq (Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hg1))

theorem classical_remainder_identity {N q : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) (hq : q.Coprime N) :
    classicalDivisible N S q - classicalMass N S / (Nat.totient q : ℝ) =
      classicalResidual N S q - classicalMissingMass N S q / (Nat.totient q : ℝ) := by
  unfold classicalDivisible classicalMass classicalResidual classicalMissingMass
  simp only [sum_filter, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  rw [← classicalProfile_AP hS hp q]
  by_cases hmq : (ninthPairProduct p).Coprime q
  · simp only [ite_eq_left hmq, ite_eq_right (not_not.mpr hmq), zero_div, sub_zero]
    rfl
  · rw [classicalProfile_AP_empty hS hp hq hmq]
    simp [hmq]

theorem classicalOutputWeight_test (N : ℕ) (S : Finset (ℕ × ℕ)) (f : ℕ → ℝ) :
    (∑ b ∈ range (N + 1), classicalOutputWeight N S b * f b) =
      ∑ p ∈ S, ∑ r ∈ classicalProfile N p, f (N - ninthPairProduct p * r) := by
  unfold classicalOutputWeight
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  have hb : N - ninthPairProduct p * r ∈ range (N + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  rw [sum_eq_single (N - ninthPairProduct p * r)]
  · simp
  · intro b _ hne
    simp [Ne.symm hne]
  · exact fun hn => (hn hb).elim

theorem classicalBoundingSieve_multSum (N : ℕ) (S : Finset (ℕ × ℕ))
    (he : Even N) (Z : ℝ) (q : ℕ) :
    (classicalBoundingSieve N S he Z).multSum q = classicalDivisible N S q := by
  simpa only [BoundingSieve.multSum, classicalBoundingSieve, classicalDivisible,
    card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_ite, mul_one, mul_zero] using
    classicalOutputWeight_test N S (fun b => if q ∣ b then 1 else 0)

theorem classicalBoundingSieve_siftedSum (N : ℕ) (S : Finset (ℕ × ℕ)) (he : Even N) (Z : ℝ) :
    (classicalBoundingSieve N S he Z).siftedSum = classicalSifted N S Z := by
  have h := classicalOutputWeight_test N S
    (fun b => if (ordinarySievePrimeProduct N Z).Coprime b then 1 else 0)
  simp only [BoundingSieve.siftedSum, classicalBoundingSieve, classicalSifted,
    sifted_iff_product_coprime, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  convert h using 1
  apply sum_congr rfl
  intro b _
  by_cases hb : (ordinarySievePrimeProduct N Z).Coprime b
  · simp only [ite_eq_left hb, mul_one]; exact ite_eq_left hb
  · simp only [ite_eq_right hb, mul_zero]; exact ite_eq_right hb

theorem classicalBoundingSieve_rem {N q : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) (he : Even N) (Z : ℝ)
    (hq : q ∣ ordinarySievePrimeProduct N Z) :
    (classicalBoundingSieve N S he Z).rem q =
      classicalResidual N S q - classicalMissingMass N S q / (Nat.totient q : ℝ) := by
  rw [BoundingSieve.rem, classicalBoundingSieve_multSum]
  have hnu : (classicalBoundingSieve N S he Z).nu q = 1 / (Nat.totient q : ℝ) :=
    goldbachNu_squarefree_eq_inv_totient
      ((ordinarySievePrimeProduct_squarefree N Z).squarefree_of_dvd hq)
  rw [hnu]
  change classicalDivisible N S q - (1 / (Nat.totient q : ℝ)) * classicalMass N S = _
  rw [one_div_mul_eq_div]
  exact classical_remainder_identity hS ((ordinarySievePrimeProduct_coprime N Z).of_dvd_left hq)

theorem classicalBoundingSieve_mainSum (N D : ℕ) (S : Finset (ℕ × ℕ)) (he : Even N) (Z : ℝ) :
    (classicalBoundingSieve N S he Z).mainSum
      (upperRosserWeight (ordinarySievePrimeProduct N Z) D) =
        ordinaryRosserMainSum true N 1 D Z := by
  unfold BoundingSieve.mainSum ordinaryRosserMainSum
  simp only [classicalBoundingSieve, one_mul]
  apply sum_congr rfl
  intro q hq
  rw [goldbachNu_squarefree_eq_inv_totient
    ((ordinarySievePrimeProduct_squarefree N Z).squarefree_of_dvd (Nat.mem_divisors.mp hq).1)]
  simp only [ordinaryRosserWeight, ite_true, one_mul, div_eq_mul_inv]

theorem classicalBoundingSieve_error {N D : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) (he : Even N) (Z : ℝ) :
    upperErrSum (classicalBoundingSieve N S he Z) D
      (upperRosserWeight (ordinarySievePrimeProduct N Z) D) ≤
        classicalPairR1 N S D Z + classicalR2 N S D Z := by
  unfold upperErrSum classicalPairR1 classicalR2
  change (∑ q ∈ omega3SieveModuli N D Z, _) ≤ _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hd := (Nat.mem_divisors.mp (mem_filter.mp hq).1).1
  rw [classicalBoundingSieve_rem hS he Z hd]
  have hmissing : 0 ≤ classicalMissingMass N S q / (Nat.totient q : ℝ) :=
    div_nonneg (classicalMissingMass_nonneg N S q) (Nat.cast_nonneg _)
  have habs := abs_sub (classicalResidual N S q)
    (classicalMissingMass N S q / (Nat.totient q : ℝ))
  rw [abs_of_nonneg hmissing] at habs
  have hw : |upperRosserWeight (ordinarySievePrimeProduct N Z) D q| ≤
      (3 : ℝ) ^ q.primeFactors.card :=
    (abs_upperRosserWeight_le_one _ _ _).trans (one_le_pow₀ (by norm_num))
  calc
    _ ≤ (3 : ℝ) ^ q.primeFactors.card *
        (|classicalResidual N S q| + classicalMissingMass N S q / (Nat.totient q : ℝ)) :=
      mul_le_mul hw habs (abs_nonneg _) (by positivity)
    _ = _ := by unfold classicalResidual; ring

theorem classical_sifted_upper_finite {N D : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) (he : Even N) (Z : ℝ)
    (hD : 1 < D) (hZ : Z ≤ (D : ℝ)) :
    classicalSifted N S Z ≤ classicalMass N S * ordinaryRosserMainSum true N 1 D Z +
      classicalPairR1 N S D Z + classicalR2 N S D Z := by
  have hprime : ∀ p ∈ (ordinarySievePrimeProduct N Z).primeFactors, p < D := by
    rw [ordinarySievePrimeProduct_primeFactors]
    intro p hp
    exact_mod_cast (mem_primeWindow.mp hp).2.2.2.trans_le hZ
  have hcert := upperRosserWeight_certificate (ordinarySievePrimeProduct_squarefree N Z)
    (ordinarySievePrimeProduct_pos N Z).ne' hD hprime
  have hf := siftedSum_le_mainSum_add_upperErrSum_upperRosser
    (S := classicalBoundingSieve N S he Z) D hcert
  rw [classicalBoundingSieve_siftedSum] at hf
  change classicalSifted N S Z ≤ classicalMass N S *
    (classicalBoundingSieve N S he Z).mainSum
      (upperRosserWeight (ordinarySievePrimeProduct N Z) D) +
        upperErrSum (classicalBoundingSieve N S he Z) D
          (upperRosserWeight (ordinarySievePrimeProduct N Z) D) at hf
  rw [classicalBoundingSieve_mainSum] at hf
  have herr := classicalBoundingSieve_error hS he (D := D) Z
  linarith

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ClassicalPairSmallOutput

namespace Wu2008DoubleSieve.SeventhEighth

open Finset Real

open scoped Classical

noncomputable def classicalSmallLabels (N : ℕ) (S : Finset (ℕ × ℕ)) (Z : ℝ) :
    Finset NinthLabel := (physical N S).filter (fun x => (ninthOutput N x : ℝ) < Z)

noncomputable def classicalSmallBudget (Z : ℝ) : ℝ :=
  (1 / alpha ^ 2) * (⌊max Z 0⌋₊ + 1 : ℕ)

theorem classicalPhysical_data {N : ℕ} {S : Finset (ℕ × ℕ)} {x : NinthLabel}
    (hx : x ∈ physical N S) : x.1 ∈ S ∧ x.2.Prime ∧
      x.1.2 ≤ x.2 ∧ x.1.1 * x.1.2 * x.2 < N ∧ (ninthOutput N x).Prime := by
  obtain ⟨ht, hr⟩ := mem_sigma.mp hx
  obtain ⟨_, hp, hbr, hs, hout⟩ := mem_filter.mp hr
  exact ⟨ht, hp, hbr, hs, hout⟩

theorem classicalPhysical_complement {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {x : NinthLabel} (hx : x ∈ physical N S) :
    N - ninthOutput N x = x.1.1 * x.1.2 * x.2 ∧ 0 < N - ninthOutput N x := by
  obtain ⟨ht, hr, _, hs, _⟩ := classicalPhysical_data hx
  obtain ⟨ha, hb, _⟩ := hS x.1 ht
  have heq : N - ninthOutput N x = x.1.1 * x.1.2 * x.2 := Nat.sub_sub_self hs.le
  exact ⟨heq, heq.symm ▸ Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hr.pos⟩

theorem classicalOutput_pair_injective {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) :
    Set.InjOn (fun x : NinthLabel =>
      (⟨ninthOutput N x, x.1⟩ : Sigma (fun _ : ℕ => ℕ × ℕ))) (physical N S) := by
  intro x hx y hy h
  have hr := congrArg Sigma.fst h
  have ht := congrArg (fun z : Sigma (fun _ : ℕ => ℕ × ℕ) => z.2) h
  have hprod : x.1.1 * x.1.2 * x.2 = y.1.1 * y.1.2 * y.2 := by
    rw [← (classicalPhysical_complement hS hx).1, ← (classicalPhysical_complement hS hy).1]
    exact congrArg (fun r => N - r) hr
  obtain ⟨ha, hb, _⟩ := hS x.1 (classicalPhysical_data hx).1
  have hpos := Nat.mul_pos ha.pos hb.pos
  change x.1 = y.1 at ht
  rw [← ht] at hprod
  have hc : x.2 = y.2 := by nlinarith
  exact Sigma.ext ht (heq_of_eq hc)

theorem classicalOutput_pair_divisors {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {x : NinthLabel} (hx : x ∈ physical N S) :
    x.1 ∈ largePrimeDivisors (N - ninthOutput N x) ((N : ℝ) ^ alpha) ×ˢ
      largePrimeDivisors (N - ninthOutput N x) ((N : ℝ) ^ alpha) := by
  obtain ⟨ha, hb, hab, hwa, _⟩ := hS x.1 (classicalPhysical_data hx).1
  obtain ⟨heq, hn⟩ := classicalPhysical_complement hS hx
  have hd : x.1.1 * x.1.2 ∣ N - ninthOutput N x := heq.symm ▸ dvd_mul_right _ _
  exact mem_product.mpr
    ⟨mem_largePrimeDivisors.mpr
      ⟨ha, (dvd_mul_right _ _).trans hd, hn.ne', hwa⟩,
     mem_largePrimeDivisors.mpr
      ⟨hb, (dvd_mul_left _ _).trans hd, hn.ne',
        hwa.trans (by exact_mod_cast hab.le)⟩⟩

theorem classicalSmallLabels_card_le {N : ℕ} (hN : 1 < N) {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) (Z : ℝ) :
    ((classicalSmallLabels N S Z).card : ℝ) ≤ classicalSmallBudget Z := by
  let I := (range (⌊max Z 0⌋₊ + 1)).filter (fun r => 0 < N - r)
  let F := fun r => largePrimeDivisors (N - r) ((N : ℝ) ^ alpha)
  have hinj : (classicalSmallLabels N S Z).card ≤ (I.sigma (fun r => F r ×ˢ F r)).card := by
    apply card_le_card_of_injOn (fun x : NinthLabel =>
      (⟨ninthOutput N x, x.1⟩ : Sigma (fun _ : ℕ => ℕ × ℕ)))
    · intro x hx
      obtain ⟨hx, hZ⟩ := mem_filter.mp hx
      have hrsmall : ninthOutput N x ≤ ⌊max Z 0⌋₊ :=
        Nat.le_floor (hZ.le.trans (le_max_left _ _))
      exact mem_sigma.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hrsmall),
          (classicalPhysical_complement hS hx).2⟩, classicalOutput_pair_divisors hS hx⟩
    · exact (classicalOutput_pair_injective hS).mono (filter_subset _ _)
  calc
    _ ≤ ((I.sigma (fun r => F r ×ˢ F r)).card : ℝ) := by exact_mod_cast hinj
    _ = ∑ r ∈ I, ((F r ×ˢ F r).card : ℝ) := by rw [card_sigma, Nat.cast_sum]
    _ ≤ ∑ _r ∈ I, (1 / alpha ^ 2 : ℝ) := by
      apply sum_le_sum
      intro r hr
      exact ninth_pair_budget hN (mem_filter.mp hr).2 (Nat.sub_le N r)
        (by norm_num [alpha])
    _ = (1 / alpha ^ 2) * I.card := by simp only [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ classicalSmallBudget Z := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hc : I.card ≤ ⌊max Z 0⌋₊ + 1 := by
        simpa only [card_range] using (card_le_card (filter_subset _ _) : I.card ≤
          (range (⌊max Z 0⌋₊ + 1)).card)
      exact_mod_cast hc

theorem classicalPhysical_large_le_sifted {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) (Z : ℝ) :
    (((physical N S).filter (fun x => ¬(ninthOutput N x : ℝ) < Z)).card : ℝ) ≤
      classicalSifted N S Z := by
  let G := S.sigma (fun p => (classicalProfile N p).filter
    (fun r => Sifted N (N - ninthPairProduct p * r) Z))
  have hsub : (physical N S).filter (fun x => ¬(ninthOutput N x : ℝ) < Z) ⊆ G := by
    intro x hx
    obtain ⟨hx, hZ⟩ := mem_filter.mp hx
    have ht := (classicalPhysical_data hx).1
    have hcf := (mem_sigma.mp hx).2
    rw [classicalPair_physical_fibre hS ht] at hcf
    exact mem_sigma.mpr ⟨ht, mem_filter.mpr ⟨(mem_filter.mp hcf).1,
      ninth_prime_sifted (classicalPhysical_data hx).2.2.2.2 (le_of_not_gt hZ)⟩⟩
  have hcard : (G.card : ℝ) = classicalSifted N S Z := by
    simp only [G, card_sigma, Nat.cast_sum, classicalSifted]
  exact (by exact_mod_cast card_le_card hsub : (_ : ℝ) ≤ (G.card : ℝ)).trans_eq hcard

theorem classicalPhysical_upper_finite {N D : ℕ} (hN : 1 < N) {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) (he : Even N) (Z : ℝ)
    (hD : 1 < D) (hZ : Z ≤ (D : ℝ)) :
    ((physical N S).card : ℝ) ≤
      classicalMass N S * ordinaryRosserMainSum true N 1 D Z +
        classicalPairR1 N S D Z + classicalR2 N S D Z + classicalSmallBudget Z := by
  have hsplit := card_filter_add_card_filter_not (s := physical N S)
    (fun x => (ninthOutput N x : ℝ) < Z)
  have hsplitR : ((classicalSmallLabels N S Z).card : ℝ) +
      (((physical N S).filter (fun x => ¬(ninthOutput N x : ℝ) < Z)).card : ℝ) =
      (physical N S).card := by exact_mod_cast hsplit
  have hs := classicalSmallLabels_card_le hN hS Z
  have hl := classicalPhysical_large_le_sifted hS Z
  have hu := classical_sifted_upper_finite hS he Z hD hZ
  linarith

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ClassicalPairErrorPayment

namespace Wu2008DoubleSieve.SeventhEighth

open Finset Real Filter

open scoped Classical Topology

theorem classicalPair_product_rough {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {p : ℕ × ℕ} (hp : p ∈ S)
    {l : ℕ} (hl : l.Prime) (hd : l ∣ ninthPairProduct p) : (N : ℝ) ^ alpha ≤ l := by
  obtain ⟨ha, hb, hab, hwa, _⟩ := hS p hp
  rcases hl.dvd_mul.mp hd with hla | hlb
  · have h : l = p.1 := ((Nat.dvd_prime ha).mp hla).resolve_left hl.ne_one
    simpa only [h] using hwa
  · have h : l = p.2 := ((Nat.dvd_prime hb).mp hlb).resolve_left hl.ne_one
    rw [h]
    exact hwa.trans (by exact_mod_cast hab.le)

theorem classicalPair_product_range {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {p : ℕ × ℕ} (hp : p ∈ S) :
    0 < ninthPairProduct p ∧ ninthPairProduct p ≤ N := by
  obtain ⟨ha, hb, _, _, hs, _⟩ := hS p hp
  refine ⟨Nat.mul_pos ha.pos hb.pos, ?_⟩
  have hb1 := hb.one_lt
  change p.1 * p.2 ≤ N
  nlinarith

theorem classicalProfile_card_le_div {N : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) {p : ℕ × ℕ} (hp : p ∈ S) :
    ((classicalProfile N p).card : ℝ) ≤ (N : ℝ) / ninthPairProduct p := by
  have hmR : (0 : ℝ) < ninthPairProduct p := by
    exact_mod_cast (classicalPair_product_range hS hp).1
  have hsub : classicalProfile N p ⊆ Icc 1 ⌊(N : ℝ) / ninthPairProduct p⌋₊ := by
    intro r hr
    have hs : (ninthPairProduct p : ℝ) * r ≤ N := by
      exact_mod_cast (classicalProfile_size hS hp hr).le
    have hrN : (r : ℝ) ≤ (N : ℝ) / ninthPairProduct p :=
      (le_div_iff₀ hmR).mpr (by simpa only [mul_comm] using hs)
    exact mem_Icc.mpr ⟨(mem_filter.mp hr).2.1.one_lt.le, Nat.le_floor hrN⟩
  calc
    _ ≤ ((Icc 1 ⌊(N : ℝ) / ninthPairProduct p⌋₊).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    _ ≤ _ := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
        Nat.floor_le (div_nonneg (Nat.cast_nonneg N) hmR.le)

theorem classicalMissingMass_bound {N q : ℕ} (hN : 0 < N) {S : Finset (ℕ × ℕ)}
    (hS : ClassicalPairGeometry N S) (hq : 0 < q) (hqN : q ≤ N) :
    classicalMissingMass N S q ≤
      (N : ℝ) * ((1 + log N) * log N / ((N : ℝ) ^ alpha * log 2)) := by
  have hw : 0 < (N : ℝ) ^ alpha := rpow_pos_of_pos (by exact_mod_cast hN) _
  have hr := omega3_rough_non_coprime_reciprocal_le N q (S.image ninthPairProduct)
    hw hq hqN
    (by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
      exact classicalPair_product_range hS hp)
    (by
      intro m hm l hl hd
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
      exact classicalPair_product_rough hS hp hl hd)
  have heq :
      (∑ m ∈ (S.image ninthPairProduct).filter (fun m => ¬m.Coprime q), 1 / (m : ℝ)) =
      ∑ p ∈ S.filter (fun p => ¬(ninthPairProduct p).Coprime q),
        1 / (ninthPairProduct p : ℝ) := by
    rw [sum_filter, sum_image (classicalPair_injective hS), sum_filter]
  rw [heq] at hr
  calc
    _ ≤ ∑ p ∈ S.filter (fun p => ¬(ninthPairProduct p).Coprime q),
        (N : ℝ) / ninthPairProduct p := by
      apply sum_le_sum
      intro p hp
      exact classicalProfile_card_le_div hS (mem_filter.mp hp).1
    _ = (N : ℝ) * ∑ p ∈ S.filter (fun p => ¬(ninthPairProduct p).Coprime q),
        1 / (ninthPairProduct p : ℝ) := by rw [mul_sum]; simp only [mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N)

theorem classicalR2_finite_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 512 ≤ N → ∀ S : Finset (ℕ × ℕ),
      ClassicalPairGeometry N S → ∀ D : ℕ, ∀ Z : ℝ,
      Z ≤ N → (∀ q ∈ omega3SieveModuli N D Z, q ≤ N) →
      classicalR2 N S D Z ≤
        C * N * ((1 + log N) * log N ^ 4 / ((N : ℝ) ^ alpha * log 2)) := by
  obtain ⟨C, hC, hmass⟩ := omega3_sieve_euler_mass
  refine ⟨C, hC, ?_⟩
  intro N hN S hS D Z hZ hqN
  have hnonneg : 0 ≤ (N : ℝ) *
      ((1 + log N) * log N / ((N : ℝ) ^ alpha * log 2)) := by
    have := log_natCast_nonneg N
    positivity
  calc
    _ ≤ ∑ q ∈ omega3SieveModuli N D Z,
        ((3 : ℝ) ^ q.primeFactors.card / Nat.totient q) *
          ((N : ℝ) * ((1 + log N) * log N / ((N : ℝ) ^ alpha * log 2))) := by
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left
        (classicalMissingMass_bound (by omega) hS
          (omega3SieveModuli_properties hq).1 (hqN q hq)) (by positivity)
    _ = (∑ q ∈ omega3SieveModuli N D Z,
        (3 : ℝ) ^ q.primeFactors.card / Nat.totient q) *
          ((N : ℝ) * ((1 + log N) * log N / ((N : ℝ) ^ alpha * log 2))) :=
      (sum_mul ..).symm
    _ ≤ (C * log N ^ 3) *
        ((N : ℝ) * ((1 + log N) * log N / ((N : ℝ) ^ alpha * log 2))) := by
      apply mul_le_mul_of_nonneg_right _ hnonneg
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun q _ _ => by positivity)).trans (hmass N (by omega) Z hZ)
    _ = _ := by ring

theorem classicalR2_source_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 512 ≤ N → ∀ S : Finset (ℕ × ℕ),
      ClassicalPairGeometry N S → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      classicalR2 N S (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
        (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤
      C * N * ((1 + log N) * log N ^ 4 / ((N : ℝ) ^ alpha * log 2)) := by
  obtain ⟨C, hC, hb⟩ := classicalR2_finite_bound
  refine ⟨C, hC, ?_⟩
  intro N hN S hS δ hδ hδhi
  have hg := omega3_source_sieve_geometry (by omega : 2 ≤ N) hδ hδhi
  apply hb N hN S hS _ _ hg.2.2.2.1
  intro q hq
  have hqD := (omega3SieveModuli_properties hq).2.2.2
  have hDN := hg.2.2.2.2.2.2.1
  omega

theorem classicalR2_error_paid {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ S : Finset (ℕ × ℕ),
      ClassicalPairGeometry N S → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      classicalR2 N S (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
        (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤ ε * N / log N ^ 2 := by
  obtain ⟨C, hC, hf⟩ := classicalR2_source_bound
  obtain ⟨T1, hT1, hpay⟩ := ninth_power_log_error_budget 5
    (show 0 < 2 * C / log 2 by positivity) (by norm_num [alpha] : 0 < alpha) hε
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T2, hlogT⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN S hS δ hδ hδhi
  have hN1 := (le_max_left T1 T2).trans hN
  have hlog1 := hlogT N ((le_max_right _ _).trans hN)
  calc
    _ ≤ C * N * ((1 + log N) * log N ^ 4 / ((N : ℝ) ^ alpha * log 2)) :=
      hf N (hT1.trans hN1) S hS δ hδ hδhi
    _ ≤ C * N * ((2 * log N) * log N ^ 4 / ((N : ℝ) ^ alpha * log 2)) := by
      gcongr
      linarith
    _ = (2 * C / log 2) * N * log N ^ 5 / (N : ℝ) ^ alpha := by ring
    _ ≤ _ := hpay N hN1

theorem classicalSmallBudget_source_bound {N : ℕ} (hN : 512 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    classicalSmallBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤
      (2 / alpha ^ 2) * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hZ : sqrt ((N : ℝ) ^ (1 / 2 - δ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_mul (Nat.cast_nonneg N)]
    exact rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    simpa only [rpow_zero] using
      rpow_le_rpow_of_exponent_le hN1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hfloor := Nat.floor_le (sqrt_nonneg ((N : ℝ) ^ (1 / 2 - δ)))
  unfold classicalSmallBudget
  rw [max_eq_left (sqrt_nonneg _), Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (1 / alpha ^ 2) * (2 * (N : ℝ) ^ (1 / 4 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by ring

theorem classicalSmall_error_paid {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ δ : ℝ, 0 < δ →
      classicalSmallBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤ ε * N / log N ^ 2 := by
  have hk : 0 < alpha := by norm_num [alpha]
  obtain ⟨T, hT, hp⟩ := ninth_power_log_error_budget 0
    (show 0 < 2 / alpha ^ 2 by positivity) (show (0 : ℝ) < 3 / 4 by norm_num) hε
  refine ⟨T, hT, ?_⟩
  intro N hN δ hδ
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    _ ≤ (2 / alpha ^ 2) * (N : ℝ) ^ (1 / 4 : ℝ) :=
      classicalSmallBudget_source_bound (hT.trans hN) hδ
    _ = (2 / alpha ^ 2) * N * log N ^ (0 : ℕ) / (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) = 1 - 3 / 4 by norm_num, rpow_sub hNR, rpow_one, pow_zero]
      ring
    _ ≤ _ := hp N hN

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthPhysicalSieveEndpoint

namespace Wu2008DoubleSieve.SeventhEighth

open Finset Real Filter

open scoped Classical Topology

noncomputable def classicalDensityCoefficient (δ ρ : ℝ) : ℝ :=
  (1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) * (8 / (1 - 2 * δ))

theorem classicalR1_error_paid {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ S : Finset (ℕ × ℕ),
      ClassicalPairGeometry N S → ∀ Z : ℝ,
      classicalPairR1 N S (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1) Z ≤
        ε * N / log N ^ (2 : ℕ) := by
  obtain ⟨C, hC, T1, _, hR1⟩ := classicalPair_balanced_distribution 3 (by norm_num) hδ
  obtain ⟨T2, hT2, hpay⟩ := ninth_log_cube_error_budget hC hε
  refine ⟨max T1 T2, hT2.trans (le_max_right _ _), ?_⟩
  intro N hN S hS Z
  have h := hR1 N ((le_max_left _ _).trans hN) S hS Z
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast] at h
  exact h.trans (hpay N ((le_max_right _ _).trans hN))

theorem classical_all_errors_paid {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ S : Finset (ℕ × ℕ),
      ClassicalPairGeometry N S →
      classicalPairR1 N S (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        classicalR2 N S (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        classicalSmallBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤
          ε * N / log N ^ (2 : ℕ) := by
  obtain ⟨T1, hT1, h1⟩ := classicalR1_error_paid hδ (show 0 < ε / 3 by positivity)
  obtain ⟨T2, _, h2⟩ := classicalR2_error_paid (show 0 < ε / 3 by positivity)
  obtain ⟨T3, _, h3⟩ := classicalSmall_error_paid (show 0 < ε / 3 by positivity)
  refine ⟨max T1 (max T2 T3), hT1.trans (le_max_left _ _), ?_⟩
  intro N hN S hS
  have hp1 := h1 N ((le_max_left _ _).trans hN) S hS (sqrt ((N : ℝ) ^ (1 / 2 - δ)))
  have hp2 := h2 N ((le_max_left T2 T3).trans ((le_max_right _ _).trans hN)) S hS δ hδ hδhi
  have hp3 := h3 N ((le_max_right T2 T3).trans ((le_max_right _ _).trans hN)) δ hδ
  calc
    _ ≤ ε / 3 * N / log N ^ 2 + ε / 3 * N / log N ^ 2 +
        ε / 3 * N / log N ^ 2 := add_le_add (add_le_add hp1 hp2) hp3
    _ = _ := by ring

theorem classicalPhysical_source_density {δ ρ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ S : Finset (ℕ × ℕ), ClassicalPairGeometry N S →
      ((physical N S).card : ℝ) ≤
        (classicalDensityCoefficient δ ρ * wuSingularSeries N / log N) * classicalMass N S +
        classicalPairR1 N S (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        classicalR2 N S (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        classicalSmallBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) := by
  obtain ⟨T, _, hT⟩ := omega3_source_rosser_density hδ hδhi hρ
  refine ⟨max T 512, le_max_right _ _, ?_⟩
  intro N hN he S hS
  have hN512 := (le_max_right T 512).trans hN
  have hg := omega3_source_sieve_geometry (by omega : 2 ≤ N) hδ hδhi
  have hf := classicalPhysical_upper_finite (by omega) hS he
    (sqrt ((N : ℝ) ^ (1 / 2 - δ))) hg.2.2.2.2.1 hg.2.2.2.2.2.1
  have hd := mul_le_mul_of_nonneg_left
    (hT N ((le_max_left _ _).trans hN) he) (classicalMass_nonneg N S)
  change classicalMass N S * _ ≤ classicalMass N S *
    (classicalDensityCoefficient δ ρ * wuSingularSeries N / log N) at hd
  calc
    _ ≤ classicalMass N S *
        (classicalDensityCoefficient δ ρ * wuSingularSeries N / log N) +
        classicalPairR1 N S (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        classicalR2 N S (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        classicalSmallBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) := by linarith
    _ = _ := by ring

theorem classicalPhysical_source_error_paid {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ S : Finset (ℕ × ℕ), ClassicalPairGeometry N S →
      ((physical N S).card : ℝ) ≤
        (classicalDensityCoefficient δ ρ * wuSingularSeries N / log N) * classicalMass N S +
          ε * N / log N ^ (2 : ℕ) := by
  obtain ⟨T1, hT1, hu⟩ := classicalPhysical_source_density hδ hδhi hρ
  obtain ⟨T2, _, he⟩ := classical_all_errors_paid hδ hδhi hε
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN heven S hS
  have hupper := hu N ((le_max_left _ _).trans hN) heven S hS
  have herror := he N ((le_max_right _ _).trans hN) S hS
  linarith

theorem classical_density_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1 / 2 ∧ classicalDensityCoefficient d d ≤ 8 + ε := by
  have hf : ContinuousAt (fun d => classicalDensityCoefficient d d) 0 := by
    unfold classicalDensityCoefficient
    fun_prop (disch := norm_num)
  obtain ⟨r, hr, hfr⟩ := Metric.continuousAt_iff.mp hf ε hε
  let d := min (r / 2) (1 / 20)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hdr : d < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd20 : d ≤ 1 / 20 := min_le_right _ _
  have hdist : dist d 0 < r := by simpa only [Real.dist_eq, sub_zero, abs_of_pos hd] using hdr
  have h := (abs_lt.mp (show |classicalDensityCoefficient d d - classicalDensityCoefficient 0 0| < ε by
    simpa only [Real.dist_eq] using hfr hdist)).2
  refine ⟨d, hd, by linarith, ?_⟩
  norm_num [classicalDensityCoefficient] at h
  unfold classicalDensityCoefficient
  linarith

theorem classicalPhysical_upper_coefficient_eight {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ S : Finset (ℕ × ℕ), ClassicalPairGeometry N S →
      ((physical N S).card : ℝ) ≤
        ((8 + ε) * wuSingularSeries N / log N) * classicalMass N S +
          ε * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  have hc : 0 < wuSingularSeries 1 := wuSingularSeries_pos 1 (by norm_num)
  obtain ⟨d, hd, hdhi, hcoef⟩ := classical_density_parameters hε
  obtain ⟨T, hT, hupper⟩ := classicalPhysical_source_error_paid hd hdhi hd
    (show 0 < ε * wuSingularSeries 1 by positivity)
  refine ⟨T, hT, ?_⟩
  intro N hN he S hS
  have hNp : 0 < N := by omega
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := wuSingularSeries_pos N hNp
  have hClow := wuSingularSeries_le_of_dvd (by norm_num : 0 < (1 : ℕ)) hNp (one_dvd N)
  have hmain :
      (classicalDensityCoefficient d d * wuSingularSeries N / log N) * classicalMass N S ≤
      ((8 + ε) * wuSingularSeries N / log N) * classicalMass N S := by
    apply mul_le_mul_of_nonneg_right _ (classicalMass_nonneg N S)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hC.le) hlog.le
  have herr : (ε * wuSingularSeries 1) * N / log N ^ (2 : ℕ) ≤
      ε * wuSingularSeries N * N / log N ^ (2 : ℕ) := by gcongr
  exact (hupper N hN he S hS).trans (add_le_add hmain herr)

theorem seventh_eighth_physical_upper_classicalMass {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((physicalT7 N).card : ℝ) ≤
        ((8 + ε) * wuSingularSeries N / log N) * classicalMass N (seventhPairs N) +
          ε * wuSingularSeries N * N / log N ^ (2 : ℕ) ∧
      ((physicalT8 N).card : ℝ) ≤
        ((8 + ε) * wuSingularSeries N / log N) * classicalMass N (eighthPairs N) +
          ε * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  obtain ⟨T, hT, hu⟩ := classicalPhysical_upper_coefficient_eight hε
  refine ⟨T, hT, ?_⟩
  intro N hN he
  exact ⟨hu N hN he _ (seventh_classicalPairGeometry (hT.trans hN)),
    hu N hN he _ (eighth_classicalPairGeometry (hT.trans hN))⟩

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9RemainderMajorantCounting

noncomputable section

open Finset

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem fouvryG9RemainderMajorant_divCount {ι : Type*} (S : Finset ι)
    (a : ι → ℕ) (w : ι → ℝ) (L d : ℕ) (hd : 0 < d) (J : ℝ)
    (ha : ∀ x ∈ S, a x ≤ L)
    (hf : ∀ r ≤ L, (∑ x ∈ S, if a x = r then w x else 0) ≤ J) :
    (∑ x ∈ S, if d ∣ a x then w x else 0) ≤ J*((L/d : ℕ)+1 : ℕ) := by
  classical
  have heq : ∀ x ∈ S, (if d ∣ a x then w x else 0) =
      ∑ j ∈ range (L/d+1), if a x = j*d then w x else 0 := by
    intro x hx
    by_cases hdiv : d ∣ a x
    · rw [ite_eq_left hdiv]
      symm
      rw [sum_eq_single (a x/d)]
      · rw [Nat.div_mul_cancel hdiv, ite_eq_left rfl]
      · intro j _ hj
        apply ite_eq_right
        intro he
        apply hj
        rw [he, Nat.mul_div_cancel _ hd]
      · intro h
        exact False.elim (h (mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (ha x hx)))))
    · rw [ite_eq_right hdiv]
      symm
      apply sum_eq_zero
      intro j _
      apply ite_eq_right
      intro he
      exact hdiv (he ▸ dvd_mul_left d j)
  calc
    _ = ∑ x ∈ S, ∑ j ∈ range (L/d+1), if a x = j*d then w x else 0 :=
      sum_congr rfl heq
    _ = ∑ j ∈ range (L/d+1), ∑ x ∈ S, if a x = j*d then w x else 0 := sum_comm
    _ ≤ ∑ _j ∈ range (L/d+1), J := by
      apply sum_le_sum
      intro j hj
      apply hf
      exact (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp [mul_comm]

theorem fouvryG9RemainderMajorant_multipleCount {N d : ℕ} (hd : 0 < d)
    (hdN : d ≤ N) : (((4*N)/d : ℕ)+1 : ℕ) ≤ 5*(N : ℝ)/d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  apply (le_div_iff₀ hdR).mpr
  have hq : (((4*N)/d : ℕ) : ℝ)*(d : ℝ) ≤ 4*(N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (4*N) d
  have hdn : (d : ℝ) ≤ N := by exact_mod_cast hdN
  push_cast
  nlinarith

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end
