import Conjectures.Goldbach.GmxRoughFifthMass.SieveBridge

/-! Linear Fourier estimates on the rough bases, and the single-prime factor. -/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Fourier
open Finset Real Sieve

variable {n m : ℕ} [NeZero m]

theorem pay (hn : 442414 < n) (hm : smooth n m)
    (f : ℕ → ℂ) (a : DirichletCharacter ℂ m → ℂ)
    (hexp : ∀ b ∈ bases n, f b = ∑ χ, a χ * χ (b:ZMod m)) :
    ‖(∑ b ∈ bases n, (weight n b : ℂ) * f b) - (n:ℂ)*a 1‖ ≤
      (∑ χ, ‖a χ‖)*(31/10*√(n:ℝ)*max 1 (log m)) := by
  classical
  have h1 : (∑ b ∈ bases n, (weight n b : ℂ) * f b) = ∑ χ, a χ * Source.rough n χ := by
    simp only [Source.rough, mul_sum]
    rw [sum_comm (s := univ)]
    apply sum_congr rfl
    intro b hb
    rw [hexp b hb, mul_sum]
    apply sum_congr rfl
    intro χ _
    rw [Source.term, weight]
    ring
  have h2 : (n:ℂ)*a 1 = ∑ χ, a χ * (if χ = 1 then (n:ℂ) else 0) := by
    simp [mul_ite,mul_comm]
  rw [h1,h2,← sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro χ _
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (character χ hn hm) (norm_nonneg _)

theorem local_factor {a b : ZMod m} (ha : IsUnit a) (hb : IsUnit b) :
    (1:ℂ) - (if a = b then (m.totient:ℂ) else 0) =
      -∑ χ ∈ (univ : Finset (DirichletCharacter ℂ m)).erase 1, χ a⁻¹ * χ b := by
  classical
  have hi : IsUnit a⁻¹ := ⟨⟨a⁻¹,a,ZMod.inv_mul_of_unit _ ha,ZMod.mul_inv_of_unit _ ha⟩,rfl⟩
  have h := sum_erase_add univ (fun χ : DirichletCharacter ℂ m => χ a⁻¹ * χ b) (mem_univ 1)
  rw [MulChar.one_apply hi,MulChar.one_apply hb,one_mul,
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b] at h
  rw [← h]
  ring

theorem local_l1 (hp : m.Prime) (a : ZMod m) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ m)).erase 1, ‖χ a⁻¹‖) ≤ (m:ℝ) - 2 := by
  classical
  have hcard := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
  rw [Nat.card_eq_fintype_card,Nat.totient_prime hp] at hcard
  calc
    _ ≤ ∑ _χ ∈ (univ : Finset (DirichletCharacter ℂ m)).erase 1, (1:ℝ) := by
      apply sum_le_sum
      intro χ _
      simpa using AlcDirectBridge.norm_dirichletChar_le_one χ (a⁻¹).val
    _ = _ := by
      rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,hcard,nsmul_eq_mul,mul_one,
        Nat.sub_sub,Nat.cast_sub (by have := hp.two_le; omega)]
      norm_num

end Conjectures.Goldbach.GmxRoughFifthMass.Fourier
