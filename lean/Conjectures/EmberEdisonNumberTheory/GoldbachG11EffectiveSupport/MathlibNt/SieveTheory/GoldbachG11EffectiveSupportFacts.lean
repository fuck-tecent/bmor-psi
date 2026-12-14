import Conjectures.EmberEdisonNumberTheory.GoldbachG11EffectiveSupport.MathlibNt.SieveTheory.LiLiuGoldbachG11EffectiveProductSupport

open Finset

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem goldbachG11EffectiveProductSupport_primeFactors {N m : ℕ} {ε : ℝ}
    (hm : m ∈ goldbachG11EffectiveProductSupport N ε) :
    (∀ p ∈ m.primeFactors, (N : ℝ) ^ (4 / 53 : ℝ) ≤ (p : ℝ)) ∧
      m.primeFactors = largePrimeDivisors m ((N : ℝ) ^ (4 / 53 : ℝ)) ∧
      m.primeFactors.card ≤ 20 := by
  obtain ⟨hm0, hmN, _, hz⟩ := goldbachG11ProductSupport_data (mem_filter.mp hm).1
  have hf : ∀ p ∈ m.primeFactors, (N : ℝ) ^ (4 / 53 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    obtain ⟨hpp, hpm, _⟩ := Nat.mem_primeFactors.mp hp
    exact hz.trans (by exact_mod_cast Nat.minFac_le_of_dvd hpp.two_le hpm)
  have heq : m.primeFactors = largePrimeDivisors m ((N : ℝ) ^ (4 / 53 : ℝ)) := by
    symm
    exact filter_eq_self.mpr hf
  refine ⟨hf, heq, ?_⟩
  rw [heq]
  exact largePrimeDivisors_card_le_twenty hm0 hmN
    (by norm_num : (1 : ℝ) / 21 < 4 / 53)

theorem goldbachG11_effectiveProduct_mul_prime_factors {N m p : ℕ} {ε : ℝ}
    (hm : m ∈ goldbachG11EffectiveProductSupport N ε) (hp : p.Prime)
    (hzp : (N : ℝ)^(4/53 : ℝ) ≤ (p : ℝ)) :
    0 < m*p ∧ (∀ q ∈ (m*p).primeFactors, (N : ℝ)^(4/53 : ℝ) ≤ (q : ℝ)) ∧
      (m*p).primeFactors.card ≤ 21 := by
  have hm0 := (goldbachG11ProductSupport_data (mem_filter.mp hm).1).1
  obtain ⟨hf, _heq, hk⟩ := goldbachG11EffectiveProductSupport_primeFactors hm
  refine ⟨Nat.mul_pos hm0 hp.pos, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    rcases hqp.dvd_mul.mp hqd with hqm | hqp'
    · exact hf q (Nat.mem_primeFactors.mpr ⟨hqp, hqm, hm0.ne'⟩)
    · rcases (Nat.dvd_prime hp).mp hqp' with hq1 | hqpEq
      · exact False.elim (hqp.ne_one hq1)
      · simpa only [hqpEq] using hzp
  · rw [Nat.primeFactors_mul hm0.ne' hp.ne_zero]
    have hcard := card_union_le m.primeFactors p.primeFactors
    have hpcard : p.primeFactors.card = 1 := by simp [hp]
    omega

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig
