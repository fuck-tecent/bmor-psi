import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SmallPrimeSieve

namespace Dyadic2k.RI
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
end Dyadic2k.RI
