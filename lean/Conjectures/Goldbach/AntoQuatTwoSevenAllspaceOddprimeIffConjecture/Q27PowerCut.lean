import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Base

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25PowerCut.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).
-- Short character sums adapted from goldbach-proofs 7e36bd867,
-- SingleNGeneral2sEnergyGrh (SelbergExplicitCore, SelbergGrhMeanSquare) and
-- alexivy, KcOmegaVeryShortAsymptotic (MinorArcsChar, MinorArcs).

namespace Q27
open Finset ArithmeticFunction
open scoped Classical

lemma primePower_slice {I : Finset ℕ} {V : ℕ} (b : ℕ → ℤ)
    (hi : Set.InjOn b I) (hb : ∀ n ∈ I, 0 < b n ∧ b n ≤ V) :
    (∑ n ∈ I, ‖(θ (b n) : ℂ) - (vonMangoldt (b n).toNat : ℂ)‖) ≤
      Chebyshev.psi V - Chebyshev.theta V := by
  let f := fun n => (b n).toNat
  have inj : Set.InjOn f I := by
    intro n hn m hm he
    have h1 := (hb n hn).1
    have h2 := (hb m hm).1
    apply hi hn hm
    unfold f at he
    omega
  have sub : I.image f ⊆ Ioc 0 V := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    have h := hb n hn
    rw [mem_Ioc]
    unfold f
    omega
  let g (k : ℕ) : ℝ := if ¬k.Prime then vonMangoldt k else 0
  have hg : ∀ k, 0 ≤ g k := by
    intro k
    unfold g
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  change _ ≤ ∑ k ∈ Ioc 0 V, g k
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := g) (fun k _ _ => hg k))
  rw [Finset.sum_image inj]
  apply sum_congr rfl
  intro n hn
  have hx := (hb n hn).1
  have he : (b n).natAbs = (b n).toNat := by omega
  unfold θ g f
  rw [he]
  by_cases h : (b n).toNat.Prime
  · simp [h,vonMangoldt_apply_prime h]
  · simp [h, Complex.norm_real, abs_of_nonneg vonMangoldt_nonneg]

lemma primePower_cut {I J : Finset ℕ} {V : ℕ} (u : ℕ → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hu : ∀ n ∈ I, ‖u n‖ ≤ B)
    (b : ℕ → ℕ → ℤ) (hi : ∀ t ∈ J, Set.InjOn (fun n => b n t) I)
    (hb : ∀ t ∈ J, ∀ n ∈ I, 0 < b n t ∧ b n t ≤ V) :
    ‖∑ n ∈ I, u n * ((∑ t ∈ J, (θ (b n t) : ℂ)) -
       ((∑ t ∈ J, vonMangoldt (b n t).toNat : ℝ) : ℂ))‖ ≤
       (J.card : ℝ)* (B * (Chebyshev.psi V - Chebyshev.theta V)) := by
  simp only [Complex.ofReal_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro t ht
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (primePower_slice (fun n => b n t)
    (hi t ht) (hb t ht)) hB)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hu n hn) (norm_nonneg _)

end Q27
