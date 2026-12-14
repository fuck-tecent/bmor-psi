import Conjectures.Goldbach.Ogp05Divisor.DvBase

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05

lemma block {M k : ℕ} (hk : 1 ≤ k) (hm : M ≤ 2*k) :
    (∑ p ∈ gPrimaryPrimes M \ gPrimaryPrimes k, 1 / (N p)^2) ≤ (94:ℝ) / k := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hsub : gPrimaryPrimes M \ gPrimaryPrimes k ⊆ disk (2*k:ℝ) := by
    intro p hp
    rw [mem_disk,N_nat]
    exact_mod_cast (mem_gPrimaryPrimes.mp (mem_sdiff.mp hp).1).2.trans hm
  have hc := (Nat.cast_le.mpr (card_le_card hsub)).trans (disk_le (by
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith))
  have h : ∀ p ∈ gPrimaryPrimes M \ gPrimaryPrimes k, 1/(N p)^2 ≤ 1/(k:ℝ)^2 := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    have hlt : k < gnorm p := lt_of_not_ge fun he =>
      h₂ (mem_gPrimaryPrimes.mpr ⟨(mem_gPrimaryPrimes.mp h₁).1,he⟩)
    rw [N_nat]
    gcongr
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/(k:ℝ)^2)).trans_eq
    (by field_simp; ring)

theorem sq_tail (M k : ℕ) (hk : 1 ≤ k) :
    (∑ p ∈ gPrimaryPrimes M \ gPrimaryPrimes k, 1 / (N p)^2) ≤ (188:ℝ) / k := by
  suffices ∀ n k : ℕ, 1 ≤ k → M ≤ k+n →
      (∑ p ∈ gPrimaryPrimes M \ gPrimaryPrimes k, 1 / (N p)^2) ≤ (188:ℝ) / k from
    this M k hk (by omega)
  intro n
  induction n with
  | zero =>
    intro k hk hm
    exact (block hk (show M ≤ 2*k by omega)).trans (by gcongr;norm_num)
  | succ n ih =>
    intro k hk hm
    have hsub : gPrimaryPrimes k ⊆ gPrimaryPrimes (2*k) := by
      intro p hp
      obtain ⟨hp,h⟩ := mem_gPrimaryPrimes.mp hp
      exact mem_gPrimaryPrimes.mpr ⟨hp,by omega⟩
    by_cases h : M ≤ 2*k
    · exact (block hk h).trans (by gcongr;norm_num)
    have hsub' : gPrimaryPrimes (2*k) ⊆ gPrimaryPrimes M := by
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_gPrimaryPrimes.mp hp
      exact mem_gPrimaryPrimes.mpr ⟨hp,by omega⟩
    have hi := ih (2*k) (by omega) (by omega)
    have hh := block (M:=2*k) hk le_rfl
    rw [sum_sdiff_eq_sub hsub'] at hi
    rw [sum_sdiff_eq_sub hsub] at hh
    rw [sum_sdiff_eq_sub (hsub.trans hsub')]
    push_cast at hi
    rw [show (188:ℝ)/(2*k) = 94/k by ring] at hi
    rw [show (188:ℝ)/k = 94/k + 94/k by ring]
    linarith only [hh,hi]

end Dv05
