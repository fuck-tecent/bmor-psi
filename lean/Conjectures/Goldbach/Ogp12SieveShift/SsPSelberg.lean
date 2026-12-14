import Conjectures.Goldbach.Ogp12SieveShift.SsPSieve
import Conjectures.Goldbach.Ogp12SieveShift.SsLocal
import Conjectures.QuadraticPrimes.FiSwitchedP6AndLargestPrime

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset
open scoped Classical
noncomputable section
variable {α : Type*}

theorem ssSelberg {A : Finset ℕ} {U : ℕ} (hU : 1 ≤ U) (H : ℕ → ℝ)
    (hs : ∀ p ∈ A, Nat.Prime p ∧ 0 < H p ∧ H p < 1)
    (B : Finset α) (a : α → ℝ) (ha : ∀ x ∈ B, 0 ≤ a x)
    (event : α → ℕ → Prop) (M : ℝ) (R : ℕ → ℝ)
    (hr : ∀ m ∈ ssD A (U^2), |ssSelbergCount B a event m - M*(∏ p ∈ m.primeFactors,H p)| ≤ R m) :
    ssSelbergSift B a event A ≤ M/ssNorm A H U + ssErrorSum A R U := by
  have hw := FI224.selberg U A H hU hs
  dsimp only at hw
  let l := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) /
    ((∏ p ∈ d.primeFactors, (1-H p))*ssNorm A H U) *
      ∑ e ∈ ssD A U, if e ≤ U/d ∧ Nat.Coprime e d then
        (∏ p ∈ e.primeFactors, H p/(1-H p)) else 0
  apply SComp.sieve_estimate (fun p hp => (hs p hp).1) hU H l _ _ _ B a ha event M R hr
  · unfold l ssNorm ssD
    convert! hw.1
  · unfold l ssNorm ssD
    convert! hw.2.1
  · unfold l ssNorm ssD
    convert! hw.2.2

lemma ssDenomRestricted {S : Finset ℕ} {U : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hu : ∀ p : ℕ, p.Prime → p ≤ U → p ∈ S)
    (H : ℕ → ℝ) (A : Finset ℕ) (ha : A ⊆ S)
    (hh : ∀ p ∈ A, H p ∈ Set.Ioo (0:ℝ) 1)
    (g : ℕ → ℝ) (hg : ∀ p ∈ S, g p ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ p ∈ A, H p ≤ ssH0 p + (1-ssH0 p)*g p) :
    (Real.log ((U:ℝ)+1) - ∑ p ∈ S, g p*Real.log p - ssDenomError) *
      (∏ p ∈ S, (1-1/(p:ℝ))) ≤ ssNorm A H U * ∏ p ∈ A, (1-H p) := by
  let K := fun p => if p ∈ A then H p else 0
  have hk : ∀ p ∈ S, K p ∈ Set.Ico (0:ℝ) 1 := by
    intro p _
    unfold K
    split
    · next h => exact ⟨(hh p h).1.le,(hh p h).2⟩
    · exact ⟨le_refl _,zero_lt_one⟩
  have hke : ∀ p ∈ S, K p ≤ 1/((p:ℝ)-1) + (1-1/((p:ℝ)-1))*g p := by
    intro p hp
    apply le_trans _ (ssDenomProb (hs p hp) (ssChi p).2 (hg p hp).2)
    unfold K
    split
    · next h => exact he p h
    · obtain ⟨h₁,h₂⟩ := ssH0_mem (hs p hp)
      exact add_nonneg h₁.le (mul_nonneg (sub_nonneg.mpr h₂.le) (hg p hp).1)
  have hz : ∀ p ∈ S, p ∉ A → K p = 0 := fun p _ h => by simp [K,h]
  have hc : ∀ p ∈ A, K p = H p := fun p hp => by simp [K,hp]
  have hsA : ∀ p ∈ A, Nat.Prime p := fun p hp => hs p (ha hp)
  apply le_trans (ssDenomShift hs hu K hk A ha hz g hg hke)
  apply le_of_eq
  change ssNorm A K U * _ = _
  unfold ssNorm ssD
  rw [← SComp.odds_eq hsA,← SComp.odds_eq hsA]
  exact SComp.mass_congr hc U

theorem ssSelbergShift {S : Finset ℕ} {U : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hu : ∀ p : ℕ, p.Prime → p ≤ U → p ∈ S) (hU : 1 ≤ U)
    (H : ℕ → ℝ) (A : Finset ℕ) (ha : A ⊆ S)
    (hh : ∀ p ∈ A, H p ∈ Set.Ioo (0:ℝ) 1)
    (g : ℕ → ℝ) (hg : ∀ p ∈ S, g p ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ p ∈ A, H p ≤ ssH0 p + (1-ssH0 p)*g p)
    (hcut : 0 < Real.log ((U:ℝ)+1) - ∑ p ∈ S, g p*Real.log p - ssDenomError)
    (B : Finset α) (a : α → ℝ) (ha' : ∀ x ∈ B, 0 ≤ a x)
    (event : α → ℕ → Prop) (M : ℝ) (hM : 0 ≤ M) (R : ℕ → ℝ)
    (hr : ∀ m ∈ ssD A (U^2), |ssSelbergCount B a event m - M*(∏ p ∈ m.primeFactors,H p)| ≤ R m) :
    ssSelbergSift B a event A ≤ M * (∏ p ∈ A, (1-H p)) /
      ((Real.log ((U:ℝ)+1) - ∑ p ∈ S, g p*Real.log p - ssDenomError) *
        (∏ p ∈ S, (1-1/(p:ℝ)))) + ssErrorSum A R U := by
  have h := ssDenomRestricted hs hu H A ha hh g hg he
  have h₀ : 0 < ∏ p ∈ S, (1-1/(p:ℝ)) :=
    prod_pos (fun p hp => sub_pos.mpr (SComp.basic_mem (hs p hp)).2)
  have h₁ : 0 < ∏ p ∈ A, (1-H p) := prod_pos (fun p hp => sub_pos.mpr (hh p hp).2)
  have h₂ : 0 < ssNorm A H U := pos_of_mul_pos_left ((mul_pos hcut h₀).trans_le h) h₁.le
  refine (ssSelberg hU H (fun p hp => ⟨hs p (ha hp),hh p hp⟩) B a ha' event M R hr).trans ?_
  apply add_le_add_left
  apply (div_le_div_iff₀ h₂ (mul_pos hcut h₀)).mpr
  rw [mul_assoc M, mul_comm (∏ p ∈ A, (1-H p))]
  exact mul_le_mul_of_nonneg_left h hM

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
