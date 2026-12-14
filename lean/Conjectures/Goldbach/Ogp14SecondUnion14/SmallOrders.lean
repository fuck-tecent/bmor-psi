import Conjectures.Goldbach.Ogp14SecondUnion14.Comparison

open OAI.NumberTheory.Transcendence Arith.Prime.PIT WeierstrassCurve Affine FiniteLevel ArtinTwo Finset
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

lemma small_model_count (prime : ℕ) [Fact prime.Prime] (good : (red model prime).Δ ≠ 0) :
    Nat.card (Pt model prime) = ((univ : Finset (ZMod prime × ZMod prime)).filter fun pair =>
      pair.2^2 + pair.2 = pair.1^3 - 1387 * pair.1 + 68046).card + 1 := by
  rw [Nat.card_congr (coordsEquiv prime),Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_subtype]
  congr 2
  ext pair
  simp only [mem_filter,mem_univ,true_and,← equation_iff_nonsingular_of_Δ_ne_zero good,equation_iff]
  simp [red,model,toAffine,WeierstrassCurve.map,sub_eq_add_neg]

lemma count_two : Nat.card (Pt model 2) = 5 := by
  rw [small_model_count 2 (by rw [red,toAffine,map_Δ,discriminant]; norm_num; decide +kernel)]
  decide +kernel

lemma count_three : Nat.card (Pt model 3) = 7 := by
  rw [small_model_count 3 (by rw [red,toAffine,map_Δ,discriminant]; norm_num; decide +kernel)]
  decide +kernel

theorem small_order_witness (ell : ℕ) [he : Fact ell.Prime] :
    ∃ prime : Nat.Primes, prime.val ∉ badSet ell ∧ ¬ ell ∣ Nat.card (Pt model prime.val) := by
  by_cases skip : ell = 2 ∨ ell = 5
  · refine ⟨⟨3,Nat.prime_three⟩,?_,?_⟩
    · intro mem
      change 3 ∈ badSet ell at mem
      rcases mem_insert.mp mem with eq | bad
      · omega
      have hd := Nat.dvd_of_mem_primeFactors bad
      rw [discriminant] at hd
      exact (by decide : ¬ 3 ∣ (-3527 * 518717629 : ℤ).natAbs) hd
    · change ¬ ell ∣ Nat.card (Pt model 3)
      rw [count_three]
      rcases skip with rfl | rfl <;> decide
  · refine ⟨⟨2,Nat.prime_two⟩,?_,?_⟩
    · intro mem
      change 2 ∈ badSet ell at mem
      rcases mem_insert.mp mem with eq | bad
      · exact skip (.inl eq.symm)
      have hd := Nat.dvd_of_mem_primeFactors bad
      rw [discriminant] at hd
      exact (by decide : ¬ 2 ∣ (-3527 * 518717629 : ℤ).natAbs) hd
    · change ¬ ell ∣ Nat.card (Pt model 2)
      rw [count_two,Nat.prime_dvd_prime_iff_eq he.out (by decide : Nat.Prime 5)]
      exact fun eq => skip (.inr eq)

theorem no_universal_eigenvalue (ell : ℕ) [Fact ell.Prime] :
    ∃ elem : GQ, ∀ vec : Vec ell, (linearRep ell elem).val.mulVec vec = vec → vec = 0 := by
  obtain ⟨prime,out,away⟩ := small_order_witness ell
  refine ⟨Cyclic.F prime,fun vec eq => ?_⟩
  by_contra nz
  exact away ((linear_test out).mpr ((rows_iff _).mpr ⟨vec,nz,eq⟩))

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
