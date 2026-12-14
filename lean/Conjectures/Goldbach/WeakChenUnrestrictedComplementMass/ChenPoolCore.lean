import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenTriples
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenI3Cubic
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPoolMass

/-!
Adapted from Goldbach-Proofs, Chen1973SwitchedP3IntegralUpperBound/ChenP3PoolSplit.lean
and Chen1973SwitchedP3IntegralUpperBound/ChenStrictDiagonalMass.lean.
Revision c6a5a42cd0b842eec733443a0beacaa839792dba, Apache-2.0.
Modified by Tazocin to count ordered triples directly, with the two strict
orders separated and the diagonal counted only once.
-/

noncomputable section
namespace ChenMass

open Finset Filter ChenP3 ChenP3Mass
open scoped Classical Topology

private theorem pool_strict_diag (N : ℕ) :
    (pool N).card ≤ 2 * (∑ p ∈ primeBlock (N:ℝ) (1/10) (1/3),
      (strictPairs (N/p) ((N:ℝ)^(1/3:ℝ))).card) + (diagonalTriples N).card := by
  let S := (primeBlock (N:ℝ) (1/10) (1/3)).sigma
    fun p => strictPairs (N/p) ((N:ℝ)^(1/3:ℝ))
  let f : (Σ _ : ℕ, ℕ × ℕ) → Triple := fun v => (v.1,v.2)
  let g : (Σ _ : ℕ, ℕ × ℕ) → Triple := fun v => (v.1,v.2.2,v.2.1)
  have hs : pool N ⊆ (S.image f ∪ S.image g) ∪ diagonalTriples N := by
    rintro ⟨p,q,r⟩ hv
    obtain ⟨_,hp,hq,hr,hlo,hhi,hqlo,hrlo,hprod⟩ := mem_filter.mp hv
    change p*q*r < N at hprod
    have hp' : p ∈ primeBlock (N:ℝ) (1/10) (1/3) := mem_primeBlock.mpr ⟨hp,hlo,hhi⟩
    have hqr : q*r ≤ N/p := by
      apply (Nat.le_div_iff_mul_le hp.pos).mpr
      rw [mul_comm _ p,← mul_assoc]
      exact hprod.le
    have hq' := mem_Icc.mpr ⟨hq.two_le,(Nat.le_mul_of_pos_right q hr.pos).trans hqr⟩
    have hr' := mem_Icc.mpr ⟨hr.two_le,(Nat.le_mul_of_pos_left r hq.pos).trans hqr⟩
    rcases lt_trichotomy q r with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨⟨p,(q,r)⟩,mem_sigma.mpr ⟨hp',mem_filter.mpr
          ⟨mem_product.mpr ⟨hq',hr'⟩,hq,hr,hqlo,h,hqr⟩⟩,rfl⟩))
    · subst r
      exact mem_union_right _ (mem_diagonalTriples hp.pos hq.pos hhi.le hprod.le)
    · rw [mul_comm] at hqr
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨⟨p,(r,q)⟩,mem_sigma.mpr ⟨hp',mem_filter.mpr
          ⟨mem_product.mpr ⟨hr',hq'⟩,hr,hq,hrlo,h,hqr⟩⟩,rfl⟩))
  have hh : (S.image f ∪ S.image g).card ≤ S.card + S.card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  refine (card_le_card hs).trans ((card_union_le ..).trans ?_)
  rw [two_mul,← show S.card = _ from card_sigma ..]
  exact Nat.add_le_add_right hh _

theorem pool_bound_sharp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((pool N).card:ℝ) ≤ (0.983 + ε) * (N:ℝ) / Real.log N := by
  have he : 0 < ε/3 := by positivity
  have hi : I3 ≤ 4915/10000 := switched_integral_upper
  filter_upwards [normalized_outer_eventually he,diagonal_vanish.eventually_le_const he,
    eventually_ge_atTop (2:ℕ)] with N hpair hdiag hN
  have hN₁ : (1:ℝ) < N := by exact_mod_cast hN
  have hN₀ : 0 < (N:ℝ) := by linarith
  have hlog := Real.log_pos hN₁
  have hs : ((pool N).card : ℝ) ≤ 2 * rawOuter N (1/10) (1/3) + ((diagonalTriples N).card:ℝ) := by
    unfold rawOuter
    exact_mod_cast pool_strict_diag N
  have h := mul_le_mul_of_nonneg_left hs (div_nonneg hlog.le hN₀.le)
  have hn : (Real.log N / N) * ((pool N).card : ℝ) ≤ 0.983 + ε := by
    linarith
  apply (le_div_iff₀ hlog).mpr
  calc
    _ = ((Real.log N/N)*((pool N).card : ℝ)) * N := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hN₀.le

end ChenMass
end
