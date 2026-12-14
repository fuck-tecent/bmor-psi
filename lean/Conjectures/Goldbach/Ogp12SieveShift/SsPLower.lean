import Conjectures.Goldbach.Ogp12SieveShift.SsPShift

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset
noncomputable section
namespace SComp

variable {S A : Finset ℕ} {H : ℕ → ℝ}

lemma mass_restrict (ha : A ⊆ S) (hz : ∀ p ∈ S, p ∉ A → H p = 0) (T : ℕ) :
    mass H S T = mass H A T := by
  have he : odds H A T = odds H S T := by
    apply sum_subset (powerset_mono.mpr ha)
    intro J hJ hJa
    have hJa' : ¬ J ⊆ A := fun h => hJa (mem_powerset.mpr h)
    obtain ⟨p,hp,hpa⟩ := not_subset.mp hJa'
    split
    · apply prod_eq_zero hp
      rw [hz p (mem_powerset.mp hJ hp) hpa,zero_div]
    · rfl
  have hp : (∏ p ∈ A, (1 - H p)) = ∏ p ∈ S, (1 - H p) := by
    apply prod_subset ha
    intro p hp hpa
    rw [hz p hp hpa,sub_zero]
  unfold mass
  rw [he,hp]

lemma odds_eq (hs : ∀ p ∈ S, Nat.Prime p) (H : ℕ → ℝ) (T : ℕ) :
    odds H S T =
      ∑ d ∈ (Nat.divisors (∏ p ∈ S,p)).filter (fun d => d ≤ T),
        ∏ p ∈ d.primeFactors, H p / (1 - H p) := by
  have hsq : Squarefree (∏ p ∈ S,p) := by
    have h := Nat.squarefree_prod_primeFactors (∏ p ∈ S,p)
    rwa [Nat.primeFactors_prod hs] at h
  have hf (J : Finset ℕ) (hJ : J ∈ S.powerset) :
      Nat.primeFactors (∏ p ∈ J,p) = J :=
    Nat.primeFactors_prod (fun p hp => hs p (mem_powerset.mp hJ hp))
  unfold odds
  rw [← sum_filter]
  apply sum_bij (fun J _ => ∏ p ∈ J,p)
  · intro J hJ
    obtain ⟨hJ,hT⟩ := mem_filter.mp hJ
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨prod_dvd_prod_of_subset J S (fun p => p) (mem_powerset.mp hJ),hsq.ne_zero⟩,hT⟩
  · intro J hJ K hK he
    exact (hf J (mem_filter.mp hJ).1).symm.trans
      ((congrArg Nat.primeFactors he).trans (hf K (mem_filter.mp hK).1))
  · intro d hd
    obtain ⟨hd,hT⟩ := mem_filter.mp hd
    obtain ⟨hd',hn⟩ := Nat.mem_divisors.mp hd
    have hf' := Nat.primeFactors_mono hd' hn
    rw [Nat.primeFactors_prod hs] at hf'
    have he := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hd')
    exact ⟨d.primeFactors,mem_filter.mpr
      ⟨mem_powerset.mpr hf',he.le.trans hT⟩,he⟩
  · intro J hJ
    rw [hf J (mem_filter.mp hJ).1]

end SComp
open SComp

/-- A comparison with the harmonic sum, allowing the exclusion of any
primes at which the event has probability zero. The sum is in the form used
by the Selberg quadratic form in FI224.selberg. -/
theorem ssDenom {S : Finset ℕ} {U : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hu : ∀ p : ℕ, p.Prime → p ≤ U → p ∈ S)
    (H : ℕ → ℝ) (hh : ∀ p ∈ S, H p ∈ Set.Ico (0:ℝ) 1)
    (A : Finset ℕ) (ha : A ⊆ S) (hz : ∀ p ∈ S, p ∉ A → H p = 0)
    (C : ℕ → ℝ) (hc : ∀ p ∈ S, 0 ≤ C p)
    (he : ∀ p ∈ S, H p ≤ 1/(p:ℝ) + (1-1/(p:ℝ))*C p) :
    (Real.log ((U:ℝ)+1) - ∑ p ∈ S, C p*Real.log p) * (∏ p ∈ S, (1-1/(p:ℝ))) ≤
      (∑ d ∈ (Nat.divisors (∏ p ∈ A,p)).filter (fun d => d ≤ U),
        ∏ p ∈ d.primeFactors, H p/(1-H p)) * ∏ p ∈ A, (1-H p) := by
  let c := fun p => min (C p) 1
  have hc' : ∀ p ∈ S, c p ∈ Set.Icc (0:ℝ) 1 :=
    fun p hp => ⟨le_min (hc p hp) zero_le_one,min_le_right _ _⟩
  have he' : ∀ p ∈ S, H p ≤ basic p + (1-basic p)*c p := by
    intro p hp
    rcases le_total (C p) 1 with h | h
    · unfold c
      rw [min_eq_left h]
      exact he p hp
    · unfold c
      rw [min_eq_right h,mul_one,add_sub_cancel]
      exact (hh p hp).2.le
  have hm : ∀ p ∈ S, mixed H S p = H p := fun p hp => by simp [mixed,hp]
  have hb := mixed_bound hs hu hh c hc' he' S (Subset.refl _) (le_refl U)
  rw [mass_congr hm,mass_restrict ha hz,mass,odds_eq (fun p hp => hs p (ha hp))] at hb
  apply le_trans _ hb
  apply mul_le_mul_of_nonneg_right _ (std_prod hs)
  apply sub_le_sub_left
  apply sum_le_sum
  intro p hp
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (hs p hp).one_lt.le
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.log_nonneg hp')

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
