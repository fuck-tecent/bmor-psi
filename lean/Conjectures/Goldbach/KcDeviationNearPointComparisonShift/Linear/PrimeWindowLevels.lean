import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Support.P12Compat
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Linear.ShiftedSifted

/- Finite prime-window consequence of the original P12 sieve mass and dual bounds.
Original goldbach-frontier authors and contributors; Apache-2.0. -/
namespace KcNpcShift

open Finset Erdos12Proof

noncomputable section

noncomputable def primeWindowSieve (D : ℝ) : Finset ℕ :=
  progressionSievePrimes D ∅

noncomputable def primeWindowSieveMap (D : ℝ) (p : primeWindowSieve D) : ℕ := p

noncomputable def linearSieveDensity : ℝ :=
  (fullSieveDensityConstant / 8) / smallPrimeSieveCost

theorem linearSieveDensity_pos : 0 < linearSieveDensity := by
  unfold linearSieveDensity
  exact div_pos (div_pos fullSieveDensityConstant_pos (by norm_num)) smallPrimeSieveCost_pos

theorem primeWindowSieve_properties {D : ℝ} (hD : 0 ≤ D) (p : primeWindowSieve D) :
    (primeWindowSieveMap D p).Prime ∧ 25 ≤ primeWindowSieveMap D p ∧
      (primeWindowSieveMap D p : ℝ) ≤ D := by
  have hp := progressionSievePrimes_properties hD (∅ : Finset ℕ) p.property
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

theorem primeWindowSieve_coprime {D : ℝ} (hD : 0 ≤ D) :
    ∀ p q : primeWindowSieve D, p ≠ q →
      (primeWindowSieveMap D p).Coprime (primeWindowSieveMap D q) := by
  intro p q hpq
  apply (Nat.coprime_primes (primeWindowSieve_properties hD p).1
    (primeWindowSieve_properties hD q).1).mpr
  exact fun h => hpq (Subtype.ext h)

theorem primeWindowSieve_sifted {D : ℝ} (hD : 0 ≤ D) {n : ℤ}
    (hn : 0 ≤ n) (hp : n.toNat.Prime) (hDn : D < (n : ℝ)) :
    ∀ p : primeWindowSieve D, (n : ZMod (primeWindowSieveMap D p)) ≠ 0 := by
  intro p hzero
  have hprops := primeWindowSieve_properties hD p
  have hd : (primeWindowSieveMap D p : ℤ) ∣ n :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd n (primeWindowSieveMap D p)).mp hzero
  have hncast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
  rw [← hncast] at hd
  have hdn : primeWindowSieveMap D p ∣ n.toNat := Int.natCast_dvd_natCast.mp hd
  have heq : primeWindowSieveMap D p = n.toNat :=
    (Nat.prime_dvd_prime_iff_eq hprops.1 hp).mp hdn
  have hnr : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast hncast
  have hle := hprops.2.2
  rw [heq, hnr] at hle
  linarith

theorem primeWindowSieve_mass_lower {D N : ℝ}
    (hD : roughSieveThreshold ≤ D) (hDN : D ≤ N) :
    linearSieveDensity * Real.log D ≤
      sieveMass (primeWindowSieveMap D) (restrictionSieveLevel D N) := by
  change linearSieveDensity * Real.log D ≤
    sieveMass (fun p : progressionSievePrimes D ∅ => (p : ℕ)) (restrictionSieveLevel D N)
  rw [finitePrimeSieveMass_eq]
  have hm := progression_sieve_mass_lower D N hD hDN (∅ : Finset ℕ)
    (by intro p hp; simp at hp)
  simp only [primeSieveEulerCost, prod_empty, mul_one] at hm
  convert hm using 1
  unfold linearSieveDensity
  ring

noncomputable def linearPrimeRestrictionConstant : ℝ :=
  (2 * dualRestrictionConstant * translatedSieveCardinalityConstant) / linearSieveDensity ^ 2

theorem linearPrimeRestrictionConstant_pos : 0 < linearPrimeRestrictionConstant := by
  unfold linearPrimeRestrictionConstant
  have h1 := dualRestrictionConstant_pos
  have h2 := translatedSieveCardinalityConstant_pos
  have h3 := linearSieveDensity_pos
  positivity

set_option maxHeartbeats 4000000 in
theorem prime_window_level_set_bound {κ : Type*} (S : Finset κ) (a : κ → ℝ)
    (T : Finset ℤ) (b : ℤ → ℂ) (D N L δ B v : ℝ)
    (hD : roughSieveThreshold ≤ D) (hDN : D ≤ N)
    (hδ : 0 < δ) (hB : 0 ≤ B) (hv : 0 < v) (hS : S.Nonempty)
    (hinterval : ∀ n ∈ T, L ≤ (n : ℝ) ∧ (n : ℝ) ≤ L + N)
    (hpositive : ∀ n ∈ T, 0 ≤ n)
    (hprime : ∀ n ∈ T, n.toNat.Prime)
    (habove : ∀ n ∈ T, D < (n : ℝ))
    (hcoeff : ∀ n ∈ T, ‖b n‖ ≤ B)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      δ ≤ dist (a i : UnitAddCircle) (a j : UnitAddCircle))
    (hlevel : ∀ i ∈ S, v ≤ ‖finiteFourierSum T b (a i)‖) :
    v ^ 2 * S.card ≤
      linearPrimeRestrictionConstant * (N + δ⁻¹) * N * (B / Real.log D) ^ 2 *
        Real.log (2 * (S.card : ℝ)) := by
  classical
  have hDpos : 0 < D := roughSieveThreshold_pos.trans_le hD
  have hNpos : 0 < N := hDpos.trans_le hDN
  have hlogD : 16 ≤ Real.log D := (roughSieveThreshold_log hD).1
  have hlogDp : 0 < Real.log D := by linarith
  obtain ⟨hz, -, hzN, -⟩ := restrictionSieveLevel_properties D N hDpos hDN hlogD
  let m := primeWindowSieveMap D
  have hmp : ∀ p : primeWindowSieve D, (m p).Prime :=
    fun p => (primeWindowSieve_properties hDpos.le p).1
  have hm25 : ∀ p : primeWindowSieve D, 25 ≤ m p :=
    fun p => (primeWindowSieve_properties hDpos.le p).2.1
  have hcop := primeWindowSieve_coprime hDpos.le
  have hsift : ∀ n ∈ T, ∀ p : primeWindowSieve D, (n : ZMod (m p)) ≠ 0 :=
    fun n hn => primeWindowSieve_sifted hDpos.le (hpositive n hn) (hprime n hn) (habove n hn)
  let G := sieveMass m (restrictionSieveLevel D N)
  have hGp : 0 < G := sieveMass_pos (fun p => (hmp p).one_lt) hz
  have hGlow : linearSieveDensity * Real.log D ≤ G := primeWindowSieve_mass_lower hD hDN
  have hcard := translated_sifted_cardinality_linear m hm25 hcop T N
    (restrictionSieveLevel D N) L hz hzN hinterval hsift
  change (T.card : ℝ) ≤ 2 * translatedSieveCardinalityConstant * N / G at hcard
  have he : coefficientEnergy T b ≤ B ^ 2 * (T.card : ℝ) := by
    unfold coefficientEnergy
    calc
      _ ≤ ∑ _n ∈ T, B ^ 2 := sum_le_sum fun n hn =>
        pow_le_pow_left₀ (norm_nonneg _) (hcoeff n hn) 2
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  have he2 : coefficientEnergy T b ≤
      B ^ 2 * (2 * translatedSieveCardinalityConstant * N / G) :=
    he.trans (mul_le_mul_of_nonneg_left hcard (sq_nonneg B))
  have hlevel0 := fourier_level_set_bound_shifted m S a T b hmp hcop
    N δ (restrictionSieveLevel D N) L v hδ hz hzN hv hS hinterval hsift hsep hlevel
  have hlogS : 0 ≤ Real.log (2 * (S.card : ℝ)) := by
    apply Real.log_nonneg
    have hc : 1 ≤ (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
    linarith
  have hCpos := dualRestrictionConstant_pos
  have hCardpos := translatedSieveCardinalityConstant_pos
  have hDensity := linearSieveDensity_pos
  have hfactor : 0 ≤ dualRestrictionConstant * ((N + δ⁻¹) / G) *
      Real.log (2 * (S.card : ℝ)) := by positivity
  have hfirst := hlevel0.trans (mul_le_mul_of_nonneg_left he2 hfactor)
  change v ^ 2 * (S.card : ℝ) ≤
    dualRestrictionConstant * ((N + δ⁻¹) / G) * Real.log (2 * (S.card : ℝ)) *
      (B ^ 2 * (2 * translatedSieveCardinalityConstant * N / G)) at hfirst
  have hr : B / G ≤ B / (linearSieveDensity * Real.log D) :=
    div_le_div_of_nonneg_left hB (mul_pos hDensity hlogDp) hGlow
  have hr2 := pow_le_pow_left₀ (div_nonneg hB hGp.le) hr 2
  calc
    _ ≤ (2 * dualRestrictionConstant * translatedSieveCardinalityConstant) *
        (N + δ⁻¹) * N * Real.log (2 * (S.card : ℝ)) * (B / G) ^ 2 :=
      hfirst.trans_eq (by ring)
    _ ≤ (2 * dualRestrictionConstant * translatedSieveCardinalityConstant) *
        (N + δ⁻¹) * N * Real.log (2 * (S.card : ℝ)) *
          (B / (linearSieveDensity * Real.log D)) ^ 2 :=
      mul_le_mul_of_nonneg_left hr2 (by positivity)
    _ = _ := by
      unfold linearPrimeRestrictionConstant
      field_simp [hDensity.ne', hlogDp.ne']
      <;> ring

end
end KcNpcShift
