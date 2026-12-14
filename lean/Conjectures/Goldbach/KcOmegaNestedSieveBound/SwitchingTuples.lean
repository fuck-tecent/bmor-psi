import Conjectures.Goldbach.KcOmegaNestedSieveBound.Definitions
import Conjectures.Goldbach.KcOmegaNestedSieveBound.TripleCount

namespace KcNestedSieve

open Finset
open scoped BigOperators Classical

noncomputable section

def bandFactors (X : ℝ) (n : ℕ) : Finset ℕ := n.primeFactors ∩ band X

lemma chen_count_exact (n : ℕ) :
    (if n = 0 then 2 else 0) + n ≤ 2 + (n - 2) := by
  split_ifs <;> omega

structure SwitchTriple (X : ℝ) (n p₁ p₂ p₃ k : ℕ) : Prop where
  first : p₁ ∈ band X
  second : p₂ ∈ band X
  third : p₃ ∈ band X
  first_lt : p₁ < p₂
  second_lt : p₂ < p₃
  cofactor_pos : 0 < k
  cofactor_rough : ∀ p ∈ k.primeFactors, p₁ = p ∨ p₂ ≤ p
  product_eq : p₁ * p₂ * p₃ * k = n

lemma mem_band_prime {X : ℝ} {p : ℕ} (hp : p ∈ band X) :
    p.Prime ∧ zLower X ≤ (p : ℝ) ∧ (p : ℝ) < zUpper X :=
  (mem_filter.mp hp).2

lemma bandFactors_min_pair {X : ℝ} {n : ℕ}
    (hcard : 2 ≤ (bandFactors X n).card) :
    ∃ p₁ ∈ bandFactors X n, ∃ p₂ ∈ (bandFactors X n).erase p₁,
      p₁ < p₂ ∧ ∀ q ∈ (bandFactors X n).erase p₁, p₂ ≤ q := by
  let A := bandFactors X n
  change 2 ≤ A.card at hcard
  have hA : A.Nonempty := card_pos.mp (by omega : 0 < A.card)
  let p₁ := A.min' hA
  have hp₁ : p₁ ∈ A := min'_mem A hA
  have hcard' := card_erase_of_mem hp₁
  have hB : (A.erase p₁).Nonempty := card_pos.mp (by omega)
  let p₂ := (A.erase p₁).min' hB
  have hp₂ : p₂ ∈ A.erase p₁ := min'_mem _ hB
  have hlt : p₁ < p₂ := lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hp₂))
    ((mem_erase.mp hp₂).1.symm)
  refine ⟨p₁, hp₁, p₂, hp₂, hlt, ?_⟩
  exact fun q hq => min'_le _ q hq

lemma switchTriple_cofactor {X : ℝ} {n p₁ p₂ p₃ : ℕ}
    (hn : 0 < n) (hrough : rough (zLower X) n)
    (hp₁ : p₁ ∈ bandFactors X n) (hp₂ : p₂ ∈ (bandFactors X n).erase p₁)
    (hp₃ : p₃ ∈ ((bandFactors X n).erase p₁).erase p₂)
    (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃)
    (h₁₂min : ∀ p ∈ (bandFactors X n).erase p₁, p₂ ≤ p) :
    ∃ k : ℕ, SwitchTriple X n p₁ p₂ p₃ k := by
  have hm₁ := mem_inter.mp hp₁
  have hm₂ := mem_inter.mp (mem_of_mem_erase hp₂)
  have hm₃ := mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hp₃))
  have hd₁ := Nat.dvd_of_mem_primeFactors hm₁.1
  have hd₂ := Nat.dvd_of_mem_primeFactors hm₂.1
  have hd₃ := Nat.dvd_of_mem_primeFactors hm₃.1
  have pr₁ := (mem_band_prime hm₁.2).1
  have pr₂ := (mem_band_prime hm₂.2).1
  have pr₃ := (mem_band_prime hm₃.2).1
  have hc₁ : (p₁ * p₂).Coprime p₃ := (Nat.coprime_mul_iff_left).mpr
    ⟨(Nat.coprime_primes pr₁ pr₃).mpr (ne_of_lt (h₁₂.trans h₂₃)),
      (Nat.coprime_primes pr₂ pr₃).mpr h₂₃.ne⟩
  have hc₂ : p₁.Coprime p₂ := (Nat.coprime_primes pr₁ pr₂).mpr h₁₂.ne
  obtain ⟨k, hk⟩ := hc₁.mul_dvd_of_dvd_of_dvd (hc₂.mul_dvd_of_dvd_of_dvd hd₁ hd₂) hd₃
  have hkpos : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hk, hz, mul_zero] at hn
    omega
  refine ⟨k, hm₁.2, hm₂.2, hm₃.2, h₁₂, h₂₃, hkpos, ?_, hk.symm⟩
  intro p hp
  by_cases heq : p₁ = p
  · exact Or.inl heq
  · refine Or.inr ?_
    by_contra h
    have hpn : p ∈ n.primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, ?_, hn.ne'⟩
      rw [hk]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
    have hpz : (p : ℝ) < zUpper X :=
      (by exact_mod_cast (lt_of_not_ge h) : (p : ℝ) < p₂).trans (mem_band_prime hm₂.2).2.2
    have hpband : p ∈ band X := by
      refine mem_filter.mpr ⟨?_, Nat.prime_of_mem_primeFactors hp, hrough p hpn, hpz⟩
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpz.le))
    exact h (h₁₂min p (mem_erase.mpr ⟨Ne.symm heq, mem_inter.mpr ⟨hpn, hpband⟩⟩))

lemma switchTriple_first_least {X : ℝ} {n p₁ p₂ p₃ k : ℕ}
    (h : SwitchTriple X n p₁ p₂ p₃ k) {p : ℕ} (hp : p.Prime) (hd : p ∣ n) :
    p₁ ≤ p ∧ (p₁ = p ∨ p₂ ≤ p) := by
  have hs : p₁ = p ∨ p₂ ≤ p := by
    rw [← h.product_eq] at hd
    rcases hp.dvd_or_dvd hd with hd | hd
    · rcases hp.dvd_or_dvd hd with hd | hd
      · rcases hp.dvd_or_dvd hd with hd | hd
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (mem_band_prime h.first).1).mp hd).symm
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (mem_band_prime h.second).1).mp hd ▸ le_rfl)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (mem_band_prime h.third).1).mp hd ▸ h.second_lt.le)
    · exact h.cofactor_rough p (Nat.mem_primeFactors.mpr ⟨hp, hd, h.cofactor_pos.ne'⟩)
  refine ⟨?_, hs⟩
  rcases hs with rfl | hl
  · exact le_rfl
  · exact h.first_lt.le.trans hl

structure SwitchCoefficient (X : ℝ) (l e : ℕ) : Prop where
  factors : ∃ p₁ p₂ k : ℕ,
    p₁ ∈ band X ∧ p₂ ∈ band X ∧ p₁ < p₂ ∧ p₂ < l ∧
    0 < k ∧ (∀ p ∈ k.primeFactors, p₁ = p ∨ p₂ ≤ p) ∧ p₁ * p₂ * k = e

def switchAlpha (X : ℝ) (l m e : ℕ) : ℝ :=
  if e ∈ Icc 1 m ∧ SwitchCoefficient X l e then 1 else 0

lemma switchAlpha_nonneg (X : ℝ) (l m e : ℕ) : 0 ≤ switchAlpha X l m e := by
  unfold switchAlpha
  split_ifs <;> norm_num

lemma switchAlpha_abs_le (X : ℝ) (l m e : ℕ) : |switchAlpha X l m e| ≤ 1 := by
  unfold switchAlpha
  split_ifs <;> norm_num

lemma switchAlpha_zero {X : ℝ} {l m e : ℕ} (he : m < e) : switchAlpha X l m e = 0 := by
  unfold switchAlpha
  rw [if_neg]
  exact fun h => he.not_ge (mem_Icc.mp h.1).2

lemma switchAlpha_one {X : ℝ} {l m e : ℕ}
    (he : e ∈ Icc 1 m) (hf : SwitchCoefficient X l e) : switchAlpha X l m e = 1 := by
  unfold switchAlpha
  rw [if_pos ⟨he, hf⟩]

lemma switchAlpha_positive {X : ℝ} {l m e : ℕ} (h : 0 < switchAlpha X l m e) :
    e ∈ Icc 1 m ∧ SwitchCoefficient X l e := by
  unfold switchAlpha at h
  split_ifs at h with hf
  · exact hf
  · linarith

lemma switchCofactor_rough {X : ℝ} {p₁ p₂ k : ℕ}
    (hp₁ : p₁ ∈ band X) (hp₂ : p₂ ∈ band X)
    (hk : ∀ p ∈ k.primeFactors, p₁ = p ∨ p₂ ≤ p) : rough (zLower X) k := by
  intro p hp
  rcases hk p hp with rfl | h
  · exact (mem_band_prime hp₁).2.1
  · exact (mem_band_prime hp₂).2.1.trans (by exact_mod_cast h)

lemma switchAlpha_factor_unique {X : ℝ} {e p₁ p₂ k p₁' p₂' k' : ℕ}
    (h₁ : p₁ ∈ band X) (h₂ : p₂ ∈ band X) (h₁' : p₁' ∈ band X) (h₂' : p₂' ∈ band X)
    (hp : p₁ < p₂) (hp' : p₁' < p₂')
    (hk : ∀ p ∈ k.primeFactors, p₁ = p ∨ p₂ ≤ p)
    (hk' : ∀ p ∈ k'.primeFactors, p₁' = p ∨ p₂' ≤ p)
    (hkp : 0 < k) (hkp' : 0 < k')
    (he : p₁ * p₂ * k = e) (he' : p₁' * p₂' * k' = e) :
    p₁ = p₁' ∧ p₂ = p₂' ∧ k = k' := by
  have pp := (mem_band_prime h₁).1
  have pq := (mem_band_prime h₂).1
  have pp' := (mem_band_prime h₁').1
  have pq' := (mem_band_prime h₂').1
  have hfirst : p₁ = p₁' := by
    have hlo (s : ℕ) (hs : s.Prime) (hd : s ∣ k) : p₁ ≤ s := by
      rcases hk s (Nat.mem_primeFactors.mpr ⟨hs, hd, hkp.ne'⟩) with h | h
      · exact h.le
      · exact hp.le.trans h
    have hlo' (s : ℕ) (hs : s.Prime) (hd : s ∣ k') : p₁' ≤ s := by
      rcases hk' s (Nat.mem_primeFactors.mpr ⟨hs, hd, hkp'.ne'⟩) with h | h
      · exact h.le
      · exact hp'.le.trans h
    have hd : p₁ ∣ e := he ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hd' : p₁' ∣ e := he' ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact le_antisymm (least_of_prime_dvd_factor pp' pp pq hp.le hlo (he.symm ▸ hd'))
      (least_of_prime_dvd_factor pp pp' pq' hp'.le hlo' (he'.symm ▸ hd))
  subst p₁'
  have hpair := he.trans he'.symm
  simp only [mul_assoc] at hpair
  have hr := Nat.eq_of_mul_eq_mul_left pp.pos hpair
  have hleft : p₂ ≤ p₂' := by
    have hd : p₂' ∣ p₂ * k := hr ▸ dvd_mul_right p₂' k'
    rcases pq'.dvd_or_dvd hd with hd | hd
    · rw [(Nat.prime_dvd_prime_iff_eq pq' pq).mp hd]
    · exact (hk p₂' (Nat.mem_primeFactors.mpr ⟨pq', hd, hkp.ne'⟩)).resolve_left hp'.ne
  have hright : p₂' ≤ p₂ := by
    have hd : p₂ ∣ p₂' * k' := hr ▸ dvd_mul_right p₂ k
    rcases pq.dvd_or_dvd hd with hd | hd
    · rw [(Nat.prime_dvd_prime_iff_eq pq pq').mp hd]
    · exact (hk' p₂ (Nat.mem_primeFactors.mpr ⟨pq, hd, hkp'.ne'⟩)).resolve_left hp.ne
  have hsecond := le_antisymm hleft hright
  subst p₂'
  exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left pq.pos hr⟩

end
end KcNestedSieve

