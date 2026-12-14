import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Harmonic

open GaussianChen Finset
open scoped Classical
noncomputable section

abbrev Zsqrtd.primeFactors (z : GaussianInt) := gPrimeFactors z

namespace GaussianChen.IsPrimaryPrime

variable {p : GaussianInt}

theorem ne_zero (hp : IsPrimaryPrime p) : p ≠ 0 := hp.2.ne_zero
theorem ne_one (hp : IsPrimaryPrime p) : p ≠ 1 :=
  fun he => hp.2.not_isUnit (he.symm ▸ isUnit_one)
theorem pos (hp : IsPrimaryPrime p) : 0 < gnorm p :=
  (gnorm_pos_iff p).mpr hp.ne_zero
theorem one_lt (hp : IsPrimaryPrime p) : 1 < gnorm p :=
  lt_of_le_of_ne hp.pos (fun he => hp.2.not_isUnit ((isUnit_iff_gnorm_eq_one p).mpr he.symm))
theorem two_le (hp : IsPrimaryPrime p) : 2 ≤ gnorm p := hp.one_lt

theorem not_dvd_mul (hp : IsPrimaryPrime p) {x y : GaussianInt}
    (hx : ¬p ∣ x) (hy : ¬p ∣ y) : ¬p ∣ x*y :=
  fun h => hy ((hp.2.dvd_or_dvd h).resolve_left hx)

theorem dvd_finset_prod_iff (hp : IsPrimaryPrime p) {α : Type*} {s : Finset α}
    {f : α → GaussianInt} : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i :=
  hp.2.dvd_finsetProd_iff f

end GaussianChen.IsPrimaryPrime

namespace GaussTrace

theorem mem_primeFactors {p z : G} :
    p ∈ z.primeFactors ↔ IsPrimaryPrime p ∧ p ∣ z ∧ z ≠ 0 := by
  rw [Zsqrtd.primeFactors, mem_gPrimeFactors]; tauto
theorem prime_of_mem_primeFactors {p z : G} (hp : p ∈ z.primeFactors) :
    IsPrimaryPrime p := (mem_primeFactors.mp hp).1

theorem dvd_of_mem_primeFactors {p z : G} (hp : p ∈ z.primeFactors) :
    p ∣ z := (mem_primeFactors.mp hp).2.1

theorem prime_dvd_prime_iff_eq {p q : G} (hp : IsPrimaryPrime p) (hq : IsPrimaryPrime q) :
    p ∣ q ↔ p = q :=
  ⟨fun h => by_contra fun hn => primaryPrime_not_dvd_of_ne hp hq hn h, fun h => h ▸ dvd_refl _⟩

theorem disjoint_primeFactors {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) :
    Disjoint x.primeFactors y.primeFactors ↔ IsCoprime x y := by
  rw [← gCoprime_iff_isCoprime hx hy]
  exact ⟨fun h => ⟨hx, hy, h⟩, fun h => h.2.2⟩

theorem coprime_primes {p q : G} (hp : IsPrimaryPrime p) (hq : IsPrimaryPrime q) :
    IsCoprime p q ↔ p ≠ q := by
  rw [← disjoint_primeFactors hp.ne_zero hq.ne_zero, Zsqrtd.primeFactors,
    Zsqrtd.primeFactors, gPrimeFactors_prime hp, gPrimeFactors_prime hq]
  simp

theorem primeFactors_mul {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x*y).primeFactors = x.primeFactors ∪ y.primeFactors := gPrimeFactors_mul hx hy

/- Products include exactly the indicated representatives, with no extra unit. -/
def Canonical (x : G) : Prop := ∏ p ∈ x.primeFactors, p = x

theorem Canonical.ne_zero {x : G} (h : Canonical x) : x ≠ 0 := by
  have hp : (∏ p ∈ x.primeFactors, p) ≠ 0 := prod_ne_zero_iff.mpr
    (fun p hp => (prime_of_mem_primeFactors hp).ne_zero)
  rwa [show (∏ p ∈ x.primeFactors, p) = x from h] at hp

theorem canonical_one : Canonical 1 := by
  simp [Canonical, Zsqrtd.primeFactors, gPrimeFactors_one]

theorem canonical_prod {s : Finset G} (hs : ∀ p ∈ s, IsPrimaryPrime p) :
    Canonical (∏ p ∈ s, p) := by
  rw [Canonical, Zsqrtd.primeFactors, gPrimeFactors_prod_of_primaryPrimes hs]

theorem canonical_mul {x y : G} (hc : IsCoprime x y) (h : Canonical x) (k : Canonical y) :
    Canonical (x*y) := by
  rw [Canonical, primeFactors_mul h.ne_zero k.ne_zero,
    prod_union ((disjoint_primeFactors h.ne_zero k.ne_zero).mpr hc), h, k]

theorem prod_primeFactors_of_squarefree {x : G} (h : Canonical x) :
    ∏ p ∈ x.primeFactors, p = x := h

theorem gnorm_prod {α : Type*} (s : Finset α) (f : α → G) :
    gnorm (∏ i ∈ s, f i) = ∏ i ∈ s, gnorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [gnorm_one]
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, gnorm_mul, ih]

theorem gnorm_prod_factor {x : G} (h : Canonical x) :
    ∏ p ∈ x.primeFactors, gnorm p = gnorm x := by
  rw [← gnorm_prod x.primeFactors (fun p => p), prod_primeFactors_of_squarefree h]
