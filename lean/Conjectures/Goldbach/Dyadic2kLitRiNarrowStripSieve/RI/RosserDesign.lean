import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.PresievedRosser
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.WholeRosser

namespace Dyadic2k.RI
noncomputable section

open Finset

def largeRosserPrimes (z z₀ : ℕ) : Finset ℕ := oddPrimesUpTo (z₀ - 1) \ oddPrimesUpTo z

theorem roughIndicator_eq_oddPrimesUpTo {z₀ m : ℕ} (hz₀ : 0 < z₀) (hm : Odd m) :
    roughIndicator z₀ m = sieveSetIndicator (oddPrimesUpTo (z₀ - 1)) m := by
  classical
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Odd (0 : ℕ)) hm
  have hiff : (∀ p : ℕ, p.Prime → p ∣ m → z₀ ≤ p) ↔
      ∀ p ∈ oddPrimesUpTo (z₀ - 1), ¬ p ∣ m := by
    constructor
    · intro h p hp hd
      obtain ⟨hr, hpr, _⟩ := mem_filter.mp hp
      have hpz : p < z₀ := by
        have hh := mem_range.mp hr
        omega
      exact hpz.not_ge (h p hpr hd)
    · intro h p hpr hd
      by_contra! hlt
      have hpodd : Odd p := by
        obtain ⟨c, hc⟩ := hd
        rw [hc] at hm
        exact (Nat.odd_mul.mp hm).1
      exact h p (mem_filter.mpr ⟨mem_range.mpr (by omega), hpr, hpodd⟩) hd
  unfold roughIndicator sieveSetIndicator
  by_cases h : ∀ p : ℕ, p.Prime → p ∣ m → z₀ ≤ p
  · rw [ite_eq_left ⟨hm0, h⟩, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right (fun hh => h hh.2), ite_eq_right (fun hh => h (hiff.mpr hh))]

/-- For a fixed auxiliary support and an ordinary Rosser level, construct
    the two combined weights and verify their pointwise and coefficient bounds. -/
theorem narrowPresievedRosser_weights (z z₀ A B D : ℕ) (hz₀ : 0 < z₀) (hz : z < z₀)
    (hB : z₀ ≤ B) (hB1 : 1 < B) (hD : A * B ≤ D)
    (sL sU : ArithmeticFunction ℝ)
    (hsL : HasPrimeSupport (oddPrimesUpTo z) sL) (hsU : HasPrimeSupport (oddPrimesUpTo z) sU)
    (hss : ∀ n, ¬ (Odd n ∧ n ≤ A) → sL n = 0 ∧ sU n = 0)
    (hsb : ∀ n, |sL n| ≤ 1 ∧ |sU n| ≤ 1)
    (hsp : ∀ m, m ≠ 0 → divisorSum sL m ≤ sieveSetIndicator (oddPrimesUpTo z) m ∧
      sieveSetIndicator (oddPrimesUpTo z) m ≤ divisorSum sU m) :
    let Q := largeRosserPrimes z z₀
    let rL := rosserArithmeticWeight Q B false
    let rU := rosserArithmeticWeight Q B true
    let lower := presievedLower sL sU rL rU
    let upper := presievedUpper sU rU
    (∀ n, ¬ (Odd n ∧ n ≤ D) → lower n = 0 ∧ upper n = 0) ∧
    (∀ n, |lower n| ≤ 3 * (n.divisors.card : ℝ) ∧ |upper n| ≤ (n.divisors.card : ℝ)) ∧
    (∀ m, Odd m → divisorSum lower m ≤ roughIndicator z₀ m ∧ roughIndicator z₀ m ≤ divisorSum upper m) ∧
    oddTotientMass D lower = oddTotientMass A sU * oddTotientMass B rL +
      (oddTotientMass A sL - oddTotientMass A sU) * oddTotientMass B rU ∧
    oddTotientMass D upper = oddTotientMass A sU * oddTotientMass B rU := by
  let Q := largeRosserPrimes z z₀
  let rL := rosserArithmeticWeight Q B false
  let rU := rosserArithmeticWeight Q B true
  have hd : Disjoint (oddPrimesUpTo z) Q :=
    disjoint_left.mpr (fun p hp hq => (mem_sdiff.mp hq).2 hp)
  have hsub : oddPrimesUpTo z ⊆ oddPrimesUpTo (z₀ - 1) := by
    intro p hp
    obtain ⟨hr, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega), hpr⟩
  have hunion : oddPrimesUpTo z ∪ Q = oddPrimesUpTo (z₀ - 1) := union_sdiff_of_subset hsub
  have hPr (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ Odd p := (mem_filter.mp (mem_sdiff.mp hp).1).2
  have hPrLevel (p : ℕ) (hp : p ∈ Q) : p < B := by
    have hpz := mem_range.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
    omega
  have hrs (t : Bool) (n : ℕ) (hn : ¬ (Odd n ∧ n ≤ B)) : rosserArithmeticWeight Q B t n = 0 := by
    by_contra h
    obtain ⟨_, hod, hlt, _⟩ := rosserArithmeticWeight_support Q B t hPr h
    exact hn ⟨hod, hlt.le⟩
  have hr (t : Bool) : HasPrimeSupport Q (rosserArithmeticWeight Q B t) :=
    fun _ hn => (rosserArithmeticWeight_support Q B t hPr hn).2.2.2
  refine ⟨presievedRosser_support sL sU rL rU hD (fun n hn => (hss n hn).1)
    (fun n hn => (hss n hn).2) (hrs false) (hrs true),
    presievedRosser_abs_bounds sL sU rL rU (fun n => (hsb n).1) (fun n => (hsb n).2)
      (rosserArithmeticWeight_abs_le_one Q B false) (rosserArithmeticWeight_abs_le_one Q B true), ?_, ?_⟩
  · intro m hm
    have hm0 : m ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd (0 : ℕ)) hm
    have hl := rosser_divisor_sum_sandwich Q B hm0 (fun p hp => (hPr p hp).1) hPrLevel hB1
    have h := presievedRosser_pointwise hd sL sU rL rU hsL hsU (hr false) (hr true) hm0 (hsp m hm0) hl
    rwa [hunion, ← roughIndicator_eq_oddPrimesUpTo hz₀ hm] at h
  · exact presievedRosser_totient_mass hd sL sU rL rU hsL hsU (hr false) (hr true) hD
      (fun n hn => (hss n hn).1) (fun n hn => (hss n hn).2) (hrs false) (hrs true)

end
end Dyadic2k.RI
