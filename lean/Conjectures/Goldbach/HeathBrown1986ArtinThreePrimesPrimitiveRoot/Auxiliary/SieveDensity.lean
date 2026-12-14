import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SupportLevels
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveBlocks
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveCharacter
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveLayers
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveRegions
import Conjectures.Goldbach.ReflectedLowerTailDensity

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/SieveDensity.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Presieving and the normalized Euler product

Adapted from logtrusoul, Dyadic2kLitRiNarrowStripSieve (Apache-2.0).
These excerpts use the shared Fourier and character lemmas from
Dyadic2kLitHighModulusGhClosure to avoid duplicate declarations.
-/

/- PresievedRosser -/
section
namespace Dyadic2k.RI.ForBaseTwo
noncomputable section

open Finset

def HasPrimeSupport (P : Finset ℕ) (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n, f n ≠ 0 → n.primeFactors ⊆ P

theorem coprime_of_disjoint_prime_support {P Q : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hPQ : Disjoint P Q) (hf : HasPrimeSupport P f) (hg : HasPrimeSupport Q g)
    {n m : ℕ} (hn : f n ≠ 0) (hm : g m ≠ 0) : n.Coprime m := by
  have hn' : n ≠ 0 := fun h => hn (by simp [h])
  have hm' : m ≠ 0 := fun h => hm (by simp [h])
  apply Nat.coprime_of_dvd
  intro p hp hpn hpm
  exact disjoint_left.mp hPQ (hf n hn (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn'⟩))
    (hg m hm (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm'⟩))

def presievedUpper (smallUpper largeUpper : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  smallUpper * largeUpper

def presievedLower (smallLower smallUpper largeLower largeUpper : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ := smallUpper * largeLower + (smallLower - smallUpper) * largeUpper

private theorem sieveSetIndicator_union (P Q : Finset ℕ) (m : ℕ) :
    sieveSetIndicator P m * sieveSetIndicator Q m = sieveSetIndicator (P ∪ Q) m := by
  classical
  have h (p : ℕ) : p ∈ P ∪ Q ↔ p ∈ P ∨ p ∈ Q := mem_union
  have he : (∀ p ∈ P ∪ Q, ¬p ∣ m) ↔ (∀ p ∈ P, ¬p ∣ m) ∧ (∀ p ∈ Q, ¬p ∣ m) := by
    simp only [h, or_imp, forall_and]
  unfold sieveSetIndicator
  by_cases hP : ∀ p ∈ P, ¬p ∣ m <;> by_cases hQ : ∀ p ∈ Q, ¬p ∣ m
  · rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left (he.mpr ⟨hP, hQ⟩), one_mul]
  · rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_right (fun h' => hQ (he.mp h').2), mul_zero]
  · rw [ite_eq_right hP, ite_eq_left hQ, ite_eq_right (fun h' => hP (he.mp h').1), zero_mul]
  · rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_right (fun h' => hP (he.mp h').1), zero_mul]

private theorem sieveSetIndicator_nonneg (P : Finset ℕ) (m : ℕ) : 0 ≤ sieveSetIndicator P m := by
  unfold sieveSetIndicator
  split <;> norm_num

private theorem primeSupport_sub {P : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : HasPrimeSupport P f) (hg : HasPrimeSupport P g) : HasPrimeSupport P (f - g) := by
  intro n hn p hp
  by_cases h : f n = 0
  · apply hg n _ hp
    intro hgn
    exact hn (by simp [sub_apply, h, hgn])
  · exact hf n h hp

/-- An auxiliary sieve on the small primes and a Rosser sieve on the remaining
    primes combine pointwise when their prime sets are disjoint. -/
theorem presievedRosser_pointwise {P Q : Finset ℕ} (hPQ : Disjoint P Q)
    (smallLower smallUpper largeLower largeUpper : ArithmeticFunction ℝ)
    (hsl : HasPrimeSupport P smallLower) (hsu : HasPrimeSupport P smallUpper)
    (hll : HasPrimeSupport Q largeLower) (hlu : HasPrimeSupport Q largeUpper)
    {m : ℕ} (hm : m ≠ 0)
    (hs : divisorSum smallLower m ≤ sieveSetIndicator P m ∧
      sieveSetIndicator P m ≤ divisorSum smallUpper m)
    (hl : divisorSum largeLower m ≤ sieveSetIndicator Q m ∧
      sieveSetIndicator Q m ≤ divisorSum largeUpper m) :
    divisorSum (presievedLower smallLower smallUpper largeLower largeUpper) m ≤
      sieveSetIndicator (P ∪ Q) m ∧
    sieveSetIndicator (P ∪ Q) m ≤ divisorSum (presievedUpper smallUpper largeUpper) m := by
  have h₁ := divisorSum_convolution_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hsu hll) hm
  have h₂ := divisorSum_convolution_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support hPQ (primeSupport_sub hsl hsu) hlu) hm
  have h₃ := divisorSum_convolution_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hsu hlu) hm
  have hadd : divisorSum (presievedLower smallLower smallUpper largeLower largeUpper) m =
      divisorSum smallUpper m * divisorSum largeLower m +
        (divisorSum smallLower m - divisorSum smallUpper m) * divisorSum largeUpper m := by
    unfold presievedLower
    change (∑ d ∈ m.divisors, ((smallUpper * largeLower) + (smallLower - smallUpper) * largeUpper) d) = _
    simp only [add_apply, sum_add_distrib]
    change divisorSum (↑(smallUpper * largeLower) : ℕ → ℝ) m +
      divisorSum (↑((smallLower - smallUpper) * largeUpper) : ℕ → ℝ) m = _
    rw [h₁, h₂]
    simp only [divisorSum, sub_apply, sum_sub_distrib]
  rw [hadd, presievedUpper, h₃, ← sieveSetIndicator_union]
  constructor
  · simpa only [mul_comm] using vector_sieve_lower (sieveSetIndicator_nonneg Q m)
      (sieveSetIndicator_nonneg P m) hl.1 hl.2 hs.1 hs.2
  · exact vector_sieve_upper (sieveSetIndicator_nonneg P m) (sieveSetIndicator_nonneg Q m) hs.2 hl.2

private theorem oddTotientMass_add (D : ℕ) (f g : ArithmeticFunction ℝ) :
    oddTotientMass D (f + g) = oddTotientMass D f + oddTotientMass D g := by
  simp only [oddTotientMass, add_apply, add_div, sum_add_distrib]

private theorem oddTotientMass_sub (D : ℕ) (f g : ArithmeticFunction ℝ) :
    oddTotientMass D (f - g) = oddTotientMass D f - oddTotientMass D g := by
  simp only [oddTotientMass, sub_apply, sub_div, sum_sub_distrib]

theorem presievedRosser_totient_mass {P Q : Finset ℕ} (hPQ : Disjoint P Q)
    (smallLower smallUpper largeLower largeUpper : ArithmeticFunction ℝ)
    (hsl : HasPrimeSupport P smallLower) (hsu : HasPrimeSupport P smallUpper)
    (hll : HasPrimeSupport Q largeLower) (hlu : HasPrimeSupport Q largeUpper)
    {A B D : ℕ} (hD : A * B ≤ D)
    (hslA : ∀ n, ¬ (Odd n ∧ n ≤ A) → smallLower n = 0)
    (hsuA : ∀ n, ¬ (Odd n ∧ n ≤ A) → smallUpper n = 0)
    (hllB : ∀ n, ¬ (Odd n ∧ n ≤ B) → largeLower n = 0)
    (hluB : ∀ n, ¬ (Odd n ∧ n ≤ B) → largeUpper n = 0) :
    oddTotientMass D (presievedLower smallLower smallUpper largeLower largeUpper) =
      oddTotientMass A smallUpper * oddTotientMass B largeLower +
        (oddTotientMass A smallLower - oddTotientMass A smallUpper) * oddTotientMass B largeUpper ∧
    oddTotientMass D (presievedUpper smallUpper largeUpper) =
      oddTotientMass A smallUpper * oddTotientMass B largeUpper := by
  have hdiff : ∀ n, ¬ (Odd n ∧ n ≤ A) → (smallLower - smallUpper) n = 0 := by
    intro n hn
    rw [sub_apply, hslA n hn, hsuA n hn, sub_zero]
  have h₁ := oddTotientMass_convolution hD hsuA hllB
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hsu hll)
  have h₂ := oddTotientMass_convolution hD hdiff hluB
    (fun _ _ => coprime_of_disjoint_prime_support hPQ (primeSupport_sub hsl hsu) hlu)
  have h₃ := oddTotientMass_convolution hD hsuA hluB
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hsu hlu)
  refine ⟨?_, h₃⟩
  rw [presievedLower, oddTotientMass_add, h₁, h₂, oddTotientMass_sub]

theorem presievedRosser_density_bounds {V W e f F aL aU bL bU : ℝ}
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hf : 0 ≤ f) (hF : 0 ≤ F)
    (haL : V * (1 - e * Real.exp e) ≤ aL) (haU : aU ≤ V * Real.exp e)
    (ha : V ≤ aU) (haLU : aL ≤ aU) (hbL : W * f ≤ bL) (hbU : bU ≤ W * F) :
    V * W * (f - (Real.exp e - 1 + e * Real.exp e) * F) ≤ aU * bL + (aL - aU) * bU ∧
    aU * bU ≤ V * W * (Real.exp e * F) := by
  have ha0 : 0 ≤ aU := hV.trans ha
  have hb0 : 0 ≤ W * F := mul_nonneg hW hF
  have hgap : aU - aL ≤ V * (Real.exp e - 1 + e * Real.exp e) := by
    calc
      _ ≤ V * Real.exp e - V * (1 - e * Real.exp e) := sub_le_sub haU haL
      _ = _ := by ring
  have herr : (aU - aL) * bU ≤ V * (Real.exp e - 1 + e * Real.exp e) * (W * F) := by
    calc
      _ ≤ (aU - aL) * (W * F) := mul_le_mul_of_nonneg_left hbU (sub_nonneg.mpr haLU)
      _ ≤ _ := mul_le_mul_of_nonneg_right hgap hb0
  have hmain : V * (W * f) ≤ aU * bL := mul_le_mul ha hbL (mul_nonneg hW hf) ha0
  constructor
  · calc
      _ = V * (W * f) - V * (Real.exp e - 1 + e * Real.exp e) * (W * F) := by ring
      _ ≤ aU * bL - (aU - aL) * bU := sub_le_sub hmain herr
      _ = _ := by ring
  · calc
      _ ≤ aU * (W * F) := mul_le_mul_of_nonneg_left hbU ha0
      _ ≤ V * Real.exp e * (W * F) := mul_le_mul_of_nonneg_right haU hb0
      _ = _ := by ring

theorem presievedRosser_support (smallLower smallUpper largeLower largeUpper : ArithmeticFunction ℝ)
    {A B D : ℕ} (hD : A * B ≤ D)
    (hsl : ∀ n, ¬ (Odd n ∧ n ≤ A) → smallLower n = 0)
    (hsu : ∀ n, ¬ (Odd n ∧ n ≤ A) → smallUpper n = 0)
    (hll : ∀ n, ¬ (Odd n ∧ n ≤ B) → largeLower n = 0)
    (hlu : ∀ n, ¬ (Odd n ∧ n ≤ B) → largeUpper n = 0) :
    ∀ n, ¬ (Odd n ∧ n ≤ D) → presievedLower smallLower smallUpper largeLower largeUpper n = 0 ∧
      presievedUpper smallUpper largeUpper n = 0 := by
  intro n hn
  have hdiff (d : ℕ) (hd : ¬ (Odd d ∧ d ≤ A)) : (smallLower - smallUpper) d = 0 := by
    rw [sub_apply, hsl _ hd, hsu _ hd, sub_zero]
  refine ⟨?_, oddSupport_convolution hD hsu hlu n hn⟩
  rw [presievedLower, add_apply, oddSupport_convolution hD hsu hll n hn,
    oddSupport_convolution hD hdiff hlu n hn, zero_add]

theorem presievedRosser_abs_bounds (smallLower smallUpper largeLower largeUpper : ArithmeticFunction ℝ)
    (hsl : ∀ n, |smallLower n| ≤ 1) (hsu : ∀ n, |smallUpper n| ≤ 1)
    (hll : ∀ n, |largeLower n| ≤ 1) (hlu : ∀ n, |largeUpper n| ≤ 1) (n : ℕ) :
    |presievedLower smallLower smallUpper largeLower largeUpper n| ≤ 3 * (n.divisors.card : ℝ) ∧
      |presievedUpper smallUpper largeUpper n| ≤ (n.divisors.card : ℝ) := by
  have hc {f g : ArithmeticFunction ℝ} (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1) :
      |(f * g) n| ≤ (n.divisors.card : ℝ) := by
    simpa using convolution_abs_le_divisors_pow (J := 0) (K := 0)
      (fun m => by simpa using hf m) (fun m => by simpa using hg m) n
  have hu := hc hsu hlu
  refine ⟨?_, hu⟩
  unfold presievedLower
  rw [sub_mul, add_apply, sub_apply]
  have h₁ := abs_add_le ((smallUpper * largeLower) n)
    (((smallLower * largeUpper) n) - ((smallUpper * largeUpper) n))
  have h₂ : |(smallLower * largeUpper) n - (smallUpper * largeUpper) n| ≤
      |(smallLower * largeUpper) n| + |(smallUpper * largeUpper) n| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((smallLower * largeUpper) n) (- (smallUpper * largeUpper) n)
  linarith only [h₁, h₂, hc hsu hll, hc hsl hlu, hu]

end
end Dyadic2k.RI.ForBaseTwo
end

/- FullDensity -/
section
namespace Dyadic2k.RI.ForBaseTwo
noncomputable section

open Filter Finset
open scoped Topology

open Dyadic2k.P3star.ForBaseTwo (twinDefect twinFactor twinConstant twinFactor_multipliable)
open GoldbachReflectedMertens (oddPrimeProduct all_prime_mertens scaled_limit)

def goldbachEulerProduct (z : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesUpTo z, (1 - 1 / ((p : ℝ) - 1))

theorem goldbachEulerProduct_factorization (z : ℕ) :
    goldbachEulerProduct z = oddPrimeProduct z * ∏ p ∈ range (z + 1), twinFactor p := by
  classical
  have hset : ((range (z + 1)).filter Nat.Prime).erase 2 = oddPrimesUpTo z := by
    ext p
    simp only [oddPrimesUpTo, mem_erase, mem_filter, mem_range]
    constructor
    · intro h
      exact ⟨h.2.1, h.2.2, Nat.odd_iff.mpr (h.2.2.eq_two_or_odd.resolve_left h.1)⟩
    · intro h
      refine ⟨?_, h.1, h.2.1⟩
      intro he
      exact (by decide : ¬ Odd (2 : ℕ)) (he ▸ h.2.2)
  have htw : (∏ p ∈ oddPrimesUpTo z, twinFactor p) = ∏ p ∈ range (z + 1), twinFactor p := by
    apply prod_subset (filter_subset _ _)
    intro p hp hnot
    have hno : ¬ (p.Prime ∧ 2 < p) := by
      rintro ⟨hpr, hgt⟩
      exact hnot (mem_filter.mpr ⟨hp, hpr, Nat.odd_iff.mpr (hpr.eq_two_or_odd.resolve_left (by omega))⟩)
    simp [twinFactor, twinDefect, hno]
  rw [oddPrimeProduct, hset, ← htw, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  obtain ⟨_, hpr, hodd⟩ := mem_filter.mp hp
  have hp2 : 2 < p := by
    obtain ⟨m, hm⟩ := hodd
    have h := hpr.two_le
    omega
  have hr : (2 : ℝ) < p := by exact_mod_cast hp2
  rw [twinFactor, twinDefect, ite_eq_left ⟨hpr, hp2⟩]
  field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
  ring

theorem goldbachEulerProduct_log_tendsto :
    Tendsto (fun z : ℕ => Real.log (z : ℝ) * goldbachEulerProduct z) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) * twinConstant)) := by
  have hOdd := (scaled_limit all_prime_mertens (K := 1) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hOdd' : Tendsto (fun z : ℕ => Real.log (z : ℝ) * oddPrimeProduct z) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant))) := by
    change Tendsto (fun z : ℕ => Real.log (z : ℝ) * oddPrimeProduct ⌊1 * (z : ℝ)⌋₊) atTop _ at hOdd
    simpa only [one_mul, Nat.floor_natCast] using hOdd
  have hRange : Tendsto (fun z : ℕ => range (z + 1)) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun _ _ h => range_mono (Nat.succ_le_succ h)) (fun p => ⟨p, mem_range.mpr (by omega)⟩)
  have hTw : Tendsto (fun z : ℕ => ∏ p ∈ range (z + 1), twinFactor p) atTop (𝓝 twinConstant) :=
    twinFactor_multipliable.hasProd.comp hRange
  simpa only [goldbachEulerProduct_factorization, ← mul_assoc] using hOdd'.mul hTw

end
end Dyadic2k.RI.ForBaseTwo
end

/- RosserDesign -/
section
namespace Dyadic2k.RI.ForBaseTwo
noncomputable section

open Finset

def largeRosserPrimes (z z₀ : ℕ) : Finset ℕ := oddPrimesUpTo (z₀ - 1) \ oddPrimesUpTo z

end
end Dyadic2k.RI.ForBaseTwo
end

/- PresievedMassBasics -/
section
/-! Density and normalization for the two disjoint sets of sieving primes. -/

open Filter Finset
open scoped Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace Dyadic2k.RI.ForBaseTwo
noncomputable section

open Dyadic2k.P3star.ForBaseTwo (twinConstant)

theorem rosserDensityProduct_nonneg (P : Finset ℕ) (hP : ∀ p ∈ P, 2 < p) :
    0 ≤ rosserDensityProduct P := by
  unfold rosserDensityProduct
  apply prod_nonneg
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast hP p hp
  exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith))

theorem goldbachEulerProduct_nonneg (z : ℕ) : 0 ≤ goldbachEulerProduct z := by
  change 0 ≤ rosserDensityProduct (oddPrimesUpTo z)
  apply rosserDensityProduct_nonneg
  intro p hp
  obtain ⟨_, hP, hodd⟩ := mem_filter.mp hp
  have h := hP.two_le
  exact lt_of_le_of_ne h fun he => by subst p; exact (by decide : ¬ Odd (2 : ℕ)) hodd

theorem largeRosserPrimes_mem {z z₀ p : ℕ} (hp : p ∈ largeRosserPrimes z z₀) :
    p.Prime ∧ 2 < p ∧ p < z₀ := by
  obtain ⟨hrange, hP, hodd⟩ := mem_filter.mp (mem_sdiff.mp hp).1
  have h₂ := hP.two_le
  have hlt : 2 < p := lt_of_le_of_ne h₂ fun he => by subst p; exact (by decide : ¬ Odd (2 : ℕ)) hodd
  exact ⟨hP, hlt, by have := mem_range.mp hrange; omega⟩

theorem goldbachEulerProduct_mul_large {z z₀ : ℕ} (hz : z < z₀) :
    goldbachEulerProduct z * rosserDensityProduct (largeRosserPrimes z z₀) =
      goldbachEulerProduct (z₀ - 1) := by
  classical
  have hsub : oddPrimesUpTo z ⊆ oddPrimesUpTo (z₀ - 1) := by
    intro p hp
    obtain ⟨hr, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega), hpr⟩
  unfold goldbachEulerProduct rosserDensityProduct largeRosserPrimes
  rw [mul_comm, prod_sdiff hsub]

end
end Dyadic2k.RI.ForBaseTwo
end

/- DesignedBilinear -/
section
namespace Dyadic2k.RI.ForBaseTwo
noncomputable section

open Finset

def wholeRosserCost (k R : ℕ) : ℝ := ∑ r : Fin (R + 1), rosserExpansionCost (2 ^ k) r.val

theorem presievedLower_real_expansion {k D u R A B : ℕ} {η : ℝ}
    (hη : 0 < η) (hD : 2 ≤ D) (hDN : D ≤ 2 ^ k) (hR : ⌈1 / η⌉₊ ≤ R)
    (Q : Finset ℕ) (hPr : ∀ p ∈ Q, p.Prime ∧ (((2 ^ k : ℕ) : ℝ) ^ η) ≤ p ∧ p ≤ 2 ^ k)
    (hhead : ∀ p ∈ Q, p ^ 2 ≤ D) (hlevel : u * (2 ^ (R + 2) * D) ≤ A * B)
    (sL sU : ArithmeticFunction ℝ) (S : Finset ℕ) (hu : u ≤ A) (hB : 1 ≤ B)
    (hsL : ∀ n, u < n → sL n = 0) (hsU : ∀ n, u < n → sU n = 0)
    (hbL : ∀ n, |sL n| ≤ 1) (hbU : ∀ n, |sU n| ≤ 1) :
    RealBilinearExpansion S (presievedLower sL sU (rosserArithmeticWeight Q D false)
      (rosserArithmeticWeight Q D true)) A B (R + 1) (3 * wholeRosserCost k R) := by
  have h₁ := seeded_rosser_real_split (J := 0) hη hD hDN hR false Q hPr (fun _ => hhead)
    hlevel sU S hu hB hsU (fun n => by simpa using hbU n)
  have h₂ := seeded_rosser_real_split (J := 0) hη hD hDN hR true Q hPr (by simp)
    hlevel sL S hu hB hsL (fun n => by simpa using hbL n)
  have h₃ := seeded_rosser_real_split (J := 0) hη hD hDN hR true Q hPr (by simp)
    hlevel sU S hu hB hsU (fun n => by simpa using hbU n)
  have h := (h₁.add h₂).add (h₃.scale (-1))
  simp only [Nat.zero_add] at h
  refine (h.cost_mono ?_).congr ?_
  · simp only [wholeRosserCost, abs_neg, abs_one, one_mul]
    ring_nf
    rfl
  · intro n _
    rw [presievedLower, sub_mul, add_apply, sub_apply]
    ring

theorem presievedFirstSwitchCoeff_real_expansion {k u R A B : ℕ} {η : ℝ}
    (hη : 0 < η) (hR : ⌈1 / η⌉₊ ≤ R)
    (Q : Finset ℕ) (hPr : ∀ p ∈ Q, p.Prime ∧ (((2 ^ k : ℕ) : ℝ) ^ η) ≤ p ∧ p ≤ 2 ^ k)
    (hD : ∀ j ∈ firstSwitchBins k, 2 ≤ firstSwitchLevel k j ∧ firstSwitchLevel k j ≤ 2 ^ k)
    (hlevel : ∀ j ∈ firstSwitchBins k,
      (binEnd j * u) * (2 ^ (R + 2) * firstSwitchLevel k j) ≤ A * B)
    (sU : ArithmeticFunction ℝ) (S : Finset ℕ) (hLeft : ∀ j ∈ firstSwitchBins k, binEnd j * u ≤ A)
    (hB : 1 ≤ B) (hsU : ∀ n, u < n → sU n = 0) (hbU : ∀ n, |sU n| ≤ 1) :
    let w := fun j => presievedUpper sU (rosserArithmeticWeight Q (firstSwitchLevel k j) true)
    RealBilinearExpansion S (switchCoeff (cutoffLo k) (cutoffMid k) (firstSwitchUpper k w))
      A B (R + 2) ((firstSwitchBins k).card * wholeRosserCost k R) := by
  classical
  intro w
  let F := firstSwitchBins k
  let c (j : F) (n : ℕ) := (mark (firstSwitchBin k j.val) * w j.val) n
  have hc (j : F) : RealBilinearExpansion S (c j) A B (R + 2) (wholeRosserCost k R) := by
    let seed := mark (firstSwitchBin k j.val) * sU
    have hseed (n : ℕ) (hn : binEnd j.val * u < n) : seed n = 0 :=
      mark_convolution_support (fun q hq => by
        rw [← hq.2.2]
        exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le) hsU hn
    have hseedB (n : ℕ) : |seed n| ≤ (n.divisors.card : ℝ) ^ 1 := by
      simpa [seed] using mark_convolution_abs_le_divisors (firstSwitchBin k j.val) sU hbU n
    have h := seeded_rosser_real_split hη (hD j.val j.property).1 (hD j.val j.property).2 hR
      true Q hPr (by simp) (hlevel j.val j.property) seed S (hLeft j.val j.property) hB hseed hseedB
    apply (show RealBilinearExpansion S (↑(seed * rosserArithmeticWeight Q (firstSwitchLevel k j.val) true) : ℕ → ℝ)
      A B (R + 2) (wholeRosserCost k R) from by
        simpa [wholeRosserCost, Nat.add_comm 1 R, Nat.add_assoc] using h).congr
    intro n _
    change (mark (firstSwitchBin k j.val) *
      (sU * rosserArithmeticWeight Q (firstSwitchLevel k j.val) true)) n =
      ((mark (firstSwitchBin k j.val) * sU) * rosserArithmeticWeight Q (firstSwitchLevel k j.val) true) n
    rw [mul_assoc]
  have hsum := realBilinearExpansion_sum c (fun _ => wholeRosserCost k R) hc
  have hC : (∑ _ : F, wholeRosserCost k R) = (F.card : ℝ) * wholeRosserCost k R := by
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe]
  rw [hC] at hsum
  apply hsum.congr
  intro n _
  rw [firstSwitchCoeff_eq_sum]
  rw [← sum_attach F]
  rfl

end
end Dyadic2k.RI.ForBaseTwo
end
