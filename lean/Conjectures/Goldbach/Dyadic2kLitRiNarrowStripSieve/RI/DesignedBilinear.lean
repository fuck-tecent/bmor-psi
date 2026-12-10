import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.PresievedRosser
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.DyadicSwitchDesign
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserCost

namespace Dyadic2k.RI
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
end Dyadic2k.RI
