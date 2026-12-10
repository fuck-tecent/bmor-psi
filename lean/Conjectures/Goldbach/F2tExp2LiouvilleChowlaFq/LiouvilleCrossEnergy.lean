import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleGram
import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part29bTDualSubBoxAndCRTFq

namespace LiouvilleCrossEnergy
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part29b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (m : ℕ) : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
noncomputable local instance (m : ℕ) : Fintype (MonicDegK K m) := fintypeMonicDegK K m

/-- In even degree all columns are monic, so every good pair can be used. -/
theorem even {L m k : ℕ} (u : Fin L → K[X]) (hu : ∀ i, (u i).natDegree < m)
    (G : Finset (MonicDegK K m)) (M : degreeLT K m → MonicDegK K m → ℤ)
    (eps : ℝ) (he : 0 ≤ eps) (hM : ∀ x y, |(M x y : ℝ)| ≤ 1)
    (hg : ∀ y ∈ G, ∀ z ∈ G, ¬ HasBadCrossGcdK u k y.val z.val →
      (∑ x, (M x y:ℝ)*(M x z:ℝ)) ≤ (qK K:ℝ)^m * eps) :
    (∑ x, (∑ y ∈ G, (M x y:ℝ))^2) ≤ (qK K:ℝ)^m * ((qK K:ℝ)^m)^2 *
      (2*(L:ℝ)^2/(qK K:ℝ)^(k+1) + eps) := by
  classical
  let bad (p : MonicDegK K m × MonicDegK K m) := HasBadCrossGcdK u k p.1.1 p.2.1
  let Y := (qK K:ℝ)^m
  have hY : 0 < Y := pow_pos (qK_cast_pos (K := K)) _
  let b := 2*(L:ℝ)^2/(qK K:ℝ)^(k+1)*Y^2
  have hb : (((G×ˢG).filter bad).card:ℝ) ≤ b := by
    have hi : (G×ˢG).filter bad ⊆ univ.filter bad := filter_subset_filter _ (subset_univ _)
    refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
    exact (div_le_iff₀ (sq_pos_of_pos hY)).mp (card_badCrossGcd_even_le hu (D_cr := k))
  have H := LiouvilleGram.from_pairs univ G univ (subset_univ _) M bad (Y*eps) b
    (mul_nonneg hY.le he) (fun x _ y _ => hM x y) hb hg
  simp only [card_univ,card_degreeLTK,card_monicDegK,Nat.cast_pow] at H
  refine H.trans_eq ?_
  dsimp only [b,Y]
  ring

/-- In odd degree split columns by their leading coefficient before the Gram
expansion. Each cell uses the verified cross-gcd estimate for nonzero translates. -/
theorem odd {L m k : ℕ} (u : Fin L → K[X]) (hu : ∀ i, (u i).natDegree ≤ m)
    (G : Finset (degreeLT K (m+1))) (hne : ∀ y ∈ G, ∀ i, y.val + u i ≠ 0)
    (M : MonicDegK K m → degreeLT K (m+1) → ℤ) (eps : ℝ) (he : 0 ≤ eps)
    (hM : ∀ x y, |(M x y : ℝ)| ≤ 1)
    (hg : ∀ y ∈ G, ∀ z ∈ G, y.val.leadingCoeff = z.val.leadingCoeff → ¬ HasBadCrossGcdK u k y.val z.val →
      (∑ x, (M x y:ℝ)*(M x z:ℝ)) ≤ (qK K:ℝ)^m * eps) :
    (∑ x, (∑ y ∈ G, (M x y:ℝ))^2) ≤ (qK K:ℝ)^2 * (qK K:ℝ)^m * ((qK K:ℝ)^(m+1))^2 *
      (2*(L:ℝ)^2/(qK K:ℝ)^(k+1) + eps) := by
  classical
  let bad (p : degreeLT K (m+1) × degreeLT K (m+1)) := HasBadCrossGcdK u k p.1.1 p.2.1
  let X := (qK K:ℝ)^m
  let Y := (qK K:ℝ)^(m+1)
  have hX : 0 < X := pow_pos (qK_cast_pos (K := K)) _
  have hY : 0 < Y := pow_pos (qK_cast_pos (K := K)) _
  let b := 2*(L:ℝ)^2/(qK K:ℝ)^(k+1)*Y^2
  have hb : (((G×ˢG).filter bad).card:ℝ) ≤ b := by
    have hi : (G×ˢG).filter bad ⊆ univ.filter (fun p => p.1∈G ∧ p.2∈G ∧ bad p) := by
      intro p hp
      obtain ⟨hprod,hb⟩ := mem_filter.mp hp
      obtain ⟨hy,hz⟩ := mem_product.mp hprod
      exact mem_filter.mpr ⟨mem_univ _,hy,hz,hb⟩
    refine (Nat.cast_le.mpr (card_le_card hi)).trans ?_
    apply (div_le_iff₀ (sq_pos_of_pos hY)).mp
    convert! (card_badCrossGcd_odd_of_pred_le hu (·∈G) hne (D_cr := k)) using 5
  let lc (p : degreeLT K (m+1)) := p.val.leadingCoeff
  have H := LiouvilleGram.from_same_label univ G univ (subset_univ _) (univ:Finset K) lc
    (fun _ _ => mem_univ _) M bad (X*eps) b (mul_nonneg hX.le he) (fun x _ y _ => hM x y) hb hg
  simp only [card_univ,card_degreeLTK,card_monicDegK,Nat.cast_pow] at H
  refine H.trans_eq ?_
  dsimp only [b,X,Y,qK]
  ring

end LiouvilleCrossEnergy
