import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.WeylVaughan
import Mathlib

/- HuaLinearWeyl. Adapted from Hua1938WaringGoldbachFivePrimeSquares, including a linear phase. -/
section
namespace Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate

noncomputable section

lemma weyl_quad_linear_sum_sq_le (A B : ℕ) (β γ : ℝ) :
    ‖∑ k ∈ Icc A B, ePhase (β * (k : ℝ) ^ 2 + γ * (k : ℝ))‖ ^ 2 ≤
      ((Icc A B).card : ℝ) +
        2 * ∑ h ∈ Icc 1 (B - A), distBound ((Icc A B).card : ℝ) (2 * β * (h : ℝ)) := by
  let S : ℂ := ∑ k ∈ Icc A B, ePhase (β * (k : ℝ) ^ 2 + γ * (k : ℝ))
  have hS_sq : ((‖S‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₁ ∈ Icc A B, ∑ k₂ ∈ Icc A B,
        ePhase (β * ((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) + γ * ((k₁ : ℝ) - (k₂ : ℝ))) := by
    have h1 : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * conj S := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
    rw [h1]
    have hconj : conj S = ∑ k ∈ Icc A B, ePhase (-(β * (k : ℝ) ^ 2 + γ * (k : ℝ))) := by
      dsimp only [S]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun k _ => star_ePhase _)
    rw [hconj]
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k₂ _ => ?_)
    rw [← ePhase_add]
    congr 1
    ring
  have hS_re : ‖S‖ ^ 2 = (∑ p ∈ Icc A B ×ˢ Icc A B,
      ePhase (β * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) + γ * ((p.1 : ℝ) - (p.2 : ℝ)))).re := by
    have hprod : (∑ p ∈ Icc A B ×ˢ Icc A B, ePhase (β * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) + γ * ((p.1 : ℝ) - (p.2 : ℝ)))) =
        ∑ k₁ ∈ Icc A B, ∑ k₂ ∈ Icc A B, ePhase (β * ((k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2) + γ * ((k₁ : ℝ) - (k₂ : ℝ))) :=
      Finset.sum_product _ _ _
    have h := congrArg Complex.re (hS_sq.trans hprod.symm)
    rw [Complex.ofReal_re] at h
    exact h
  let D := (Icc A B ×ˢ Icc A B).filter (fun p => p.1 = p.2)
  let G := (Icc A B ×ˢ Icc A B).filter (fun p => p.2 < p.1)
  let L := (Icc A B ×ˢ Icc A B).filter (fun p => p.1 < p.2)
  let f : ℕ × ℕ → ℂ := fun p => ePhase (β * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2) + γ * ((p.1 : ℝ) - (p.2 : ℝ)))
  have hpart : (∑ p ∈ Icc A B ×ˢ Icc A B, f p) =
      (∑ p ∈ D, f p) + (∑ p ∈ G, f p) + (∑ p ∈ L, f p) := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Icc A B ×ˢ Icc A B) (fun p => p.1 = p.2) f
    have hrest : (Icc A B ×ˢ Icc A B).filter (fun p => ¬ p.1 = p.2) = G ∪ L := by
      ext p
      simp only [mem_filter, mem_union, G, L]
      constructor
      · rintro ⟨hp, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hp, hlt⟩
        · exact Or.inl ⟨hp, hgt⟩
      · rintro (⟨hp, hgt⟩ | ⟨hp, hlt⟩)
        · exact ⟨hp, by omega⟩
        · exact ⟨hp, by omega⟩
    have hdisj : Disjoint G L := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_filter.mp hp1).2
      have h2 := (mem_filter.mp hp2).2
      omega
    rw [← h1, hrest, Finset.sum_union hdisj, add_assoc]
  have hD_val : (∑ p ∈ D, f p).re = ((Icc A B).card : ℝ) := by
    have h1 : ∀ p ∈ D, f p = 1 := fun p hp => by
      have heq : p.1 = p.2 := (mem_filter.mp hp).2
      dsimp only [f]
      simp [heq,ePhase_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.natCast_re]
    have hcard : D.card = (Icc A B).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; exact (mem_product.mp (mem_filter.mp hp).1).1
      · intro p hp q hq heq
        have hp' := (mem_filter.mp hp).2
        have hq' := (mem_filter.mp hq).2
        exact Prod.ext heq (hp'.symm.trans (heq.trans hq'))
      · intro k hk
        exact ⟨(k, k), mem_filter.mpr ⟨mem_product.mpr ⟨hk, hk⟩, rfl⟩, rfl⟩
    rw [hcard]
  have hL_eq_conj : (∑ p ∈ L, f p) = conj (∑ p ∈ G, f p) := by
    rw [map_sum]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpr, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpr
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · intro p _ q _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      obtain ⟨hpr, hgt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpr
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hgt⟩, rfl⟩
    · intro p _
      dsimp only [f]
      rw [star_ePhase]
      congr 1
      ring
  have hG_bound : ‖∑ p ∈ G, f p‖ ≤
      ∑ h ∈ Icc 1 (B - A), distBound ((Icc A B).card : ℝ) (2 * β * (h : ℝ)) := by
    have hfib : (∑ p ∈ G, f p) =
        ∑ h ∈ Icc 1 (B - A), ∑ k ∈ Icc A (B - h),
          ePhase (β * (h : ℝ) ^ 2 + γ * (h : ℝ)) * ePhase ((2 * β * (h : ℝ)) * (k : ℝ)) := by
      have hsig : (∑ h ∈ Icc 1 (B - A), ∑ k ∈ Icc A (B - h),
            ePhase (β * (h : ℝ) ^ 2 + γ * (h : ℝ)) * ePhase ((2 * β * (h : ℝ)) * (k : ℝ))) =
          ∑ x ∈ (Icc 1 (B - A)).sigma (fun h => Icc A (B - h)),
            ePhase (β * (x.1 : ℝ) ^ 2 + γ * (x.1 : ℝ)) * ePhase ((2 * β * (x.1 : ℝ)) * (x.2 : ℝ)) :=
        (Finset.sum_sigma (Icc 1 (B - A)) (fun h => Icc A (B - h))
          (fun x => ePhase (β * (x.1 : ℝ) ^ 2 + γ * (x.1 : ℝ)) * ePhase ((2 * β * (x.1 : ℝ)) * (x.2 : ℝ)))).symm
      rw [hsig]
      refine Finset.sum_bij (fun p _ => (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpr, hlt⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hpr
        obtain ⟨hA1, h1B⟩ := mem_Icc.mp h1
        obtain ⟨hA2, h2B⟩ := mem_Icc.mp h2
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
          mem_Icc.mpr ⟨hA2, by dsimp only; omega⟩⟩
      · intro p hp q hq heq
        have hp' := (mem_filter.mp hp).2
        have hq' := (mem_filter.mp hq).2
        have h2 : p.2 = q.2 := congrArg Sigma.snd heq
        have h1 : p.1 - p.2 = q.1 - q.2 := congrArg Sigma.fst heq
        exact Prod.ext (by omega) h2
      · intro x hx
        obtain ⟨hh, hk⟩ := mem_sigma.mp hx
        obtain ⟨h1, hBA⟩ := mem_Icc.mp hh
        obtain ⟨hAk, hkB⟩ := mem_Icc.mp hk
        refine ⟨(x.2 + x.1, x.2), ?_, ?_⟩
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
            mem_Icc.mpr ⟨hAk, by omega⟩⟩, by omega⟩
        · ext
          · change x.2 + x.1 - x.2 = x.1; omega
          · rfl
      · intro p hp
        have hlt : p.2 < p.1 := (mem_filter.mp hp).2
        dsimp only [f]
        rw [← ePhase_add]
        congr 1
        have hsub : ((p.1 - p.2 : ℕ) : ℝ) = (p.1 : ℝ) - (p.2 : ℝ) := Nat.cast_sub hlt.le
        rw [hsub]
        ring
    rw [hfib]
    calc ‖∑ h ∈ Icc 1 (B - A), ∑ k ∈ Icc A (B - h),
            ePhase (β * (h : ℝ) ^ 2 + γ * (h : ℝ)) * ePhase ((2 * β * (h : ℝ)) * (k : ℝ))‖
        ≤ ∑ h ∈ Icc 1 (B - A), ‖∑ k ∈ Icc A (B - h),
            ePhase (β * (h : ℝ) ^ 2 + γ * (h : ℝ)) * ePhase ((2 * β * (h : ℝ)) * (k : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ Icc 1 (B - A), distBound ((Icc A B).card : ℝ) (2 * β * (h : ℝ)) := by
          refine Finset.sum_le_sum (fun h _ => ?_)
          rw [← Finset.mul_sum, norm_mul, norm_ePhase, one_mul]
          refine norm_sum_ePhase_linear_le A (B - h) (2 * β * (h : ℝ)) ((Icc A B).card : ℝ) ?_
          exact_mod_cast card_le_card (Icc_subset_Icc le_rfl (Nat.sub_le B h))
  rw [hS_re, hpart, Complex.add_re, Complex.add_re, hD_val, hL_eq_conj, Complex.conj_re]
  have hre_le : (∑ p ∈ G, f p).re ≤ ‖∑ p ∈ G, f p‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  linarith

end
end Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
end
