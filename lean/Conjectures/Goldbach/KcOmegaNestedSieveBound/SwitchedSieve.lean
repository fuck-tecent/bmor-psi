import Conjectures.Goldbach.PandingEndpointBound

namespace KcNestedSieve

open Finset Filter GoldbachRoughFifth MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open scoped BigOperators Classical

noncomputable section

def shiftOffset (b : ℤ) (P : ℕ) : ℕ :=
  (b + ((b.natAbs * P : ℕ) : ℤ)).toNat

def shiftEmbedding (b : ℤ) (d P : ℕ) (hd : 0 < d) : ℕ ↪ ℕ where
  toFun n := d * n + shiftOffset b P
  inj' := by
    intro i j h
    apply Nat.eq_of_mul_eq_mul_left hd
    exact Nat.add_right_cancel h

lemma shiftOffset_cast (b : ℤ) {P : ℕ} (hP : 0 < P) :
    (shiftOffset b P : ℤ) = b + ((b.natAbs * P : ℕ) : ℤ) := by
  unfold shiftOffset
  apply Int.toNat_of_nonneg
  have hm : b.natAbs ≤ b.natAbs * P := by
    simpa using Nat.mul_le_mul_left b.natAbs (show 1 ≤ P by omega)
  have h : -((b.natAbs : ℕ) : ℤ) ≤ b := by
    rcases Int.natAbs_eq b with h | h <;> omega
  linarith [show (b.natAbs : ℤ) ≤ ((b.natAbs * P : ℕ) : ℤ) by exact_mod_cast hm]

lemma dvd_shiftEmbedding (b : ℤ) {d P q : ℕ} (hd : 0 < d) (hP : 0 < P)
    (hq : q ∣ P) (n : ℕ) :
    q ∣ shiftEmbedding b d P hd n ↔ (q : ℤ) ∣ b + (d : ℤ) * (n : ℤ) := by
  rw [← Int.natCast_dvd_natCast]
  change (q : ℤ) ∣ ((d * n + shiftOffset b P : ℕ) : ℤ) ↔ _
  push_cast
  rw [shiftOffset_cast b hP]
  have hbonus : (q : ℤ) ∣ ((b.natAbs * P : ℕ) : ℤ) := by
    exact_mod_cast dvd_mul_of_dvd_right hq b.natAbs
  have heq : (d : ℤ) * n + (b + ((b.natAbs * P : ℕ) : ℤ)) =
      (b + (d : ℤ) * n) + ((b.natAbs * P : ℕ) : ℤ) := by ring
  rw [heq, dvd_add_left hbonus]

def switchedSieve (b : ℤ) (d z : ℕ) (hd : 0 < d)
    (I : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) : BoundingSieve where
  support := I.map (shiftEmbedding b d (pan_oddProd (b.natAbs * d) z) hd)
  prodPrimes := pan_oddProd (b.natAbs * d) z
  prodPrimes_squarefree := pan_oddProd_squarefree (b.natAbs * d) z
  weights n := w ((n - shiftOffset b (pan_oddProd (b.natAbs * d) z)) / d)
  weights_nonneg := fun n => hw _
  totalMass := ∑ n ∈ I, w n
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime := by
    intro p hp _
    rw [progressionDensity_prime hp]
    have h : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    positivity
  nu_lt_one_of_prime := by
    intro p hp hP
    have hm : p ∈ (pan_oddProd (b.natAbs * d) z).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hP, (pan_oddProd_squarefree _ _).ne_zero⟩
    rw [pan_oddProd_factors] at hm
    have h : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (pan_mem_oddPrimes hm).2.1
    rw [progressionDensity_prime hp]
    exact (div_lt_one (by linarith)).mpr (by linarith)

lemma switchedSieve_weight (b : ℤ) (d z : ℕ) (hd : 0 < d) (I : Finset ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (n : ℕ) :
    (switchedSieve b d z hd I w hw).weights
      (shiftEmbedding b d (pan_oddProd (b.natAbs * d) z) hd n) = w n := by
  change w ((d * n + shiftOffset b _ - shiftOffset b _) / d) = w n
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hd]

lemma switchedSieve_multSum (b : ℤ) (d z : ℕ) (hd : 0 < d) (I : Finset ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {q : ℕ}
    (hq : q ∣ pan_oddProd (b.natAbs * d) z) :
    (switchedSieve b d z hd I w hw).multSum q =
      ∑ n ∈ I.filter (fun n : ℕ => (q : ℤ) ∣ b + (d : ℤ) * (n : ℤ)), w n := by
  unfold BoundingSieve.multSum
  simp only [Finset.sum_filter]
  change (∑ n ∈ I.map (shiftEmbedding b d (pan_oddProd (b.natAbs * d) z) hd),
    if q ∣ n then (switchedSieve b d z hd I w hw).weights n else 0) = _
  rw [Finset.sum_map]
  exact sum_congr rfl fun n _ => by
    simp only [switchedSieve_weight, dvd_shiftEmbedding b hd
      (Nat.pos_of_ne_zero (pan_oddProd_squarefree _ _).ne_zero) hq]

lemma switchedSieve_accepted_mass (b : ℤ) (d z : ℕ) (hd : 0 < d) (I : Finset ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {A : Finset ℕ} (hA : A ⊆ I)
    (hprime : ∀ n ∈ A, 0 ≤ b + (d : ℤ) * (n : ℤ) ∧
      Nat.Prime ((b + (d : ℤ) * (n : ℤ)).toNat) ∧ (z : ℤ) ≤ b + (d : ℤ) * (n : ℤ)) :
    (∑ n ∈ A, w n) ≤ (switchedSieve b d z hd I w hw).siftedSum := by
  let P := pan_oddProd (b.natAbs * d) z
  have hP : 0 < P := Nat.pos_of_ne_zero (pan_oddProd_squarefree _ _).ne_zero
  rw [BoundingSieve.siftedSum_eq_sum_support_mul_ite]
  change _ ≤ ∑ n ∈ I.map (shiftEmbedding b d P hd),
    (switchedSieve b d z hd I w hw).weights n * (if P.Coprime n then 1 else 0)
  rw [sum_map]
  have hW (n : ℕ) :
      (switchedSieve b d z hd I w hw).weights (shiftEmbedding b d P hd n) = w n :=
    switchedSieve_weight b d z hd I w hw n
  simp only [hW, mul_ite, mul_one, mul_zero, ← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => hw _)
  intro n hn
  apply mem_filter.mpr
  refine ⟨hA hn, ?_⟩
  by_contra hnc
  obtain ⟨p, hp, hpP, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpP, hP.ne'⟩
  have hlt : p < z := by
    have hh := hmem
    rw [show P = pan_oddProd (b.natAbs * d) z from rfl, pan_oddProd_factors] at hh
    exact (pan_mem_oddPrimes hh).2.2.1
  rcases hprime n hn with ⟨h0, hpr, hz⟩
  have hdiv := (dvd_shiftEmbedding b hd hP hpP n).mp hpn
  rw [← Int.toNat_of_nonneg h0] at hdiv hz
  have hpnat : p ∣ (b + (d : ℤ) * (n : ℤ)).toNat := by exact_mod_cast hdiv
  have hge : z ≤ (b + (d : ℤ) * (n : ℤ)).toNat := by exact_mod_cast hz
  have heq := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hpnat
  omega

end
end KcNestedSieve

