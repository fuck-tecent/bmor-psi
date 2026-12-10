import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Rosser
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Transfer

open Finset Filter
namespace IwaniecShift

def inertPrimes (z : ℕ) := (range z).filter fun q => q.Prime ∧ q % 4 = 3

def modulus (z : ℕ) : ℕ := ∏ q ∈ inertPrimes z, q

theorem modulus_ne_zero (z : ℕ) : modulus z ≠ 0 :=
  prod_ne_zero_iff.mpr fun _q hq => (mem_filter.mp hq).2.1.ne_zero

theorem prime_dvd_modulus {z q : ℕ} (hq : q.Prime) :
    q ∣ modulus z ↔ q < z ∧ q % 4 = 3 := by
  unfold modulus
  rw [hq.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨r,hr,hqr⟩
    obtain ⟨hrz,hrp,hr3⟩ := mem_filter.mp hr
    have he := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr
    exact he ▸ And.intro (mem_range.mp hrz) hr3
  · rintro ⟨hz,h3⟩
    exact ⟨q,mem_filter.mpr ⟨mem_range.mpr hz,hq,h3⟩,dvd_rfl⟩

private def moduli (D z : ℕ) := (modulus z).divisors.filter (· ≤ D)

noncomputable def lowerMain (D z : ℕ) : ℝ :=
  ∑ d ∈ moduli D z, Rosser.betaSieveLower 1 D d / (d.totient : ℝ)

private theorem minorant {D z p N : ℕ} (hD : 1 < D) (hz : z ≤ D)
    (hpp : p.Prime) (hpN : p ≤ N) (hp8 : p % 8 = 3) :
    (∑ d ∈ moduli D z, if d ∣ (p-1)/2 then Rosser.betaSieveLower 1 D d else 0) ≤
      (if p ∈ survivors N z then (1:ℝ) else 0) := by
  classical
  let m := (p-1)/2
  let g := Nat.gcd m (modulus z)
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero (modulus_ne_zero z) (Nat.gcd_dvd_right ..)
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hset : (moduli D z).filter (fun d => d ∣ m) = g.divisors.filter (· ≤ D) := by
    ext d
    simp only [moduli,mem_filter,Nat.mem_divisors,modulus_ne_zero, hg,ne_eq,not_false_eq_true,
      and_true,g,Nat.dvd_gcd_iff]
    tauto
  have hsupp : ∑ d ∈ g.divisors.filter (· ≤ D), Rosser.betaSieveLower 1 D d =
      ∑ d ∈ g.divisors, Rosser.betaSieveLower 1 D d := by
    apply sum_subset (filter_subset ..)
    intro d hd hdnot
    have hgt : D < d := by simpa [hd] using hdnot
    apply Rosser.betaSieveLower_eq_zero_of_le (le_refl 1) (by exact_mod_cast hD)
    · intro q hq
      have hdiv : q ∣ modulus z := (Nat.dvd_of_mem_primeFactors hq).trans
        ((Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_right ..))
      exact_mod_cast ((prime_dvd_modulus (Nat.prime_of_mem_primeFactors hq)).mp hdiv).1.trans_le hz
    · exact_mod_cast hgt.le
  have hsurv : g = 1 ↔ p ∈ survivors N z := by
    simp only [survivors,mem_filter,mem_Icc]
    constructor
    · intro h
      refine ⟨⟨hpp.two_le,hpN⟩,hpp,hp8,?_⟩
      intro q hq h3
      by_contra! hz'
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hgq : q ∣ g := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq)
        ((prime_dvd_modulus hqp).mpr ⟨hz',h3⟩)
      exact hqp.not_dvd_one (h ▸ hgq)
    · intro h
      by_contra hg1
      obtain ⟨q,hq,hqm,hqP⟩ := Nat.Prime.not_coprime_iff_dvd.mp
        (show ¬ Nat.Coprime m (modulus z) from hg1)
      obtain ⟨hlt,h3⟩ := (prime_dvd_modulus hq).mp hqP
      exact hlt.not_ge (h.2.2.2 q (Nat.mem_primeFactors.mpr ⟨hq,hqm,hm⟩) h3)
  change (∑ d ∈ moduli D z, if d ∣ m then _ else _) ≤ _
  rw [← sum_filter, hset, hsupp]
  simpa only [← hsurv] using Rosser.betaSieveLower_isLowerSieveWeights 1 D g

/-- The explicit semilinear lower main term controls the actual shifted primes,
uniformly over all cutoffs up to every fixed level below one half. -/
theorem lowerMain_transfer {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ D z : ℕ, 1 < D → z ≤ D → (D : ℝ) ≤ (N : ℝ) ^ (1/2-δ) →
      (N:ℝ)/4 * lowerMain D z - η*N / Real.sqrt (Real.log N) ≤ weighted (survivors N z) := by
  filter_upwards [remainder_at_level hδ hη] with N hN
  intro D z hD hz hlevel
  have hS : moduli D z ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨hd,hD'⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1
      (Nat.pos_of_ne_zero (modulus_ne_zero _)),hD'⟩
  have hc : ∀ d ∈ moduli D z, Nat.Coprime 8 d := by
    intro d hd
    by_contra hc
    obtain ⟨q,hq,hq8,hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hqP := hqd.trans (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have h3 := ((prime_dvd_modulus hq).mp hqP).2
    have hq2 : q = 2 := by
      have hpow : q ∣ 2^3 := hq8
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hpow)
    omega
  have hb := weighted_lower_transfer N z (moduli D z) (Rosser.betaSieveLower 1 D)
    (fun d _ => Rosser.abs_rosserWeightsMinus_le_one _ d)
    (fun _ hp _ hpN h8 => minorant hD hz hp hpN h8)
  exact (sub_le_sub_left (hN D hlevel _ hS hc) _).trans hb

end IwaniecShift
