import Mathlib

namespace Conjectures.Goldbach.SynthB47ErdosTetaliKfoldVsCauchyEnergyFloorAux

theorem card_inst (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → Prop) (h1 h2 : DecidablePred p) :
    (@Finset.filter _ p h1 s).card = (@Finset.filter _ p h2 s).card := by
  have h : h1 = h2 := Subsingleton.elim _ _
  subst h
  rfl

theorem energy (A : Finset ℕ) (i : DecidableEq ℕ)
    (j : ∀ s : ℕ, DecidablePred (fun p : ℕ × ℕ => p.1 + p.2 = s)) :
    (∑ s ∈ @Finset.biUnion ℕ ℕ i A (fun a => @Finset.image ℕ ℕ i (fun b => a + b) A),
        (@Finset.filter _ (fun p : ℕ × ℕ => p.1 + p.2 = s) (j s) (A ×ˢ A)).card = A.card ^ 2) ∧
    ((A.card : ℝ) ^ 4 ≤
      ((@Finset.biUnion ℕ ℕ i A (fun a => @Finset.image ℕ ℕ i (fun b => a + b) A)).card : ℝ) *
        ∑ s ∈ @Finset.biUnion ℕ ℕ i A (fun a => @Finset.image ℕ ℕ i (fun b => a + b) A),
          ((@Finset.filter _ (fun p : ℕ × ℕ => p.1 + p.2 = s) (j s) (A ×ˢ A)).card : ℝ) ^ 2) := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (show ∀ p ∈ A ×ˢ A, (fun p : ℕ × ℕ => p.1 + p.2) p ∈
        @Finset.biUnion ℕ ℕ i A (fun a => @Finset.image ℕ ℕ i (fun b => a + b) A) from
      fun p hp => Finset.mem_biUnion.mpr ⟨p.1, (Finset.mem_product.mp hp).1,
        Finset.mem_image.mpr ⟨p.2, (Finset.mem_product.mp hp).2, rfl⟩⟩)
  have h1 : ∑ s ∈ @Finset.biUnion ℕ ℕ i A (fun a => @Finset.image ℕ ℕ i (fun b => a + b) A),
      (@Finset.filter _ (fun p : ℕ × ℕ => p.1 + p.2 = s) (j s) (A ×ˢ A)).card = A.card ^ 2 := by
    rw [sq, ← Finset.card_product, hfib]
    exact Finset.sum_congr rfl (fun s _ => card_inst _ _ _ _)
  refine ⟨h1, ?_⟩
  have hc := sq_sum_le_card_mul_sum_sq
    (s := @Finset.biUnion ℕ ℕ i A (fun a => @Finset.image ℕ ℕ i (fun b => a + b) A))
    (f := fun s : ℕ =>
      ((@Finset.filter _ (fun p : ℕ × ℕ => p.1 + p.2 = s) (j s) (A ×ˢ A)).card : ℝ))
  have h1' : (∑ s ∈ @Finset.biUnion ℕ ℕ i A (fun a => @Finset.image ℕ ℕ i (fun b => a + b) A),
      ((@Finset.filter _ (fun p : ℕ × ℕ => p.1 + p.2 = s) (j s) (A ×ˢ A)).card : ℝ)) =
      (A.card : ℝ) ^ 2 := by
    exact_mod_cast h1
  rw [h1'] at hc
  calc (A.card : ℝ) ^ 4 = ((A.card : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ _ := hc

end Conjectures.Goldbach.SynthB47ErdosTetaliKfoldVsCauchyEnergyFloorAux

theorem Conjectures.Goldbach.SynthB47ErdosTetaliKfoldVsCauchyEnergyFloor : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (C X : ℝ),
  A.Nonempty → 0 < C → 1 < X →
  let S : Finset ℕ := A.biUnion (fun a => A.image (fun b => a + b));
  let r (n : ℕ) : ℕ := ((A.product A).filter (fun p => p.1 + p.2 = n)).card;
  (∀ n ∈ S, (r n : ℝ) ≤ C * Real.log X) →
  let E : ℝ := Finset.sum S (fun n => ((r n : ℝ) ^ 2));
  (Finset.sum S (fun n => r n) = A.card ^ 2) ∧
  ((A.card : ℝ) ^ 4 / (S.card : ℝ) ≤ E) ∧
  (E ≤ C * Real.log X * (A.card : ℝ) ^ 2) ∧
  ((A.card : ℝ) ^ 2 / (C * Real.log X) ≤ (S.card : ℝ))) := by
  intro A C X hA hC hX S r hr E
  have h1 : ∑ n ∈ S, r n = A.card ^ 2 := (Conjectures.Goldbach.SynthB47ErdosTetaliKfoldVsCauchyEnergyFloorAux.energy A _ _).1
  have h2 : (A.card : ℝ) ^ 4 ≤ (S.card : ℝ) * E := (Conjectures.Goldbach.SynthB47ErdosTetaliKfoldVsCauchyEnergyFloorAux.energy A _ _).2
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hCL : 0 < C * Real.log X := mul_pos hC hlog
  have hS0 : (0 : ℝ) < S.card := by
    by_contra hneg
    have hz : (S.card : ℝ) = 0 := le_antisymm (not_lt.mp hneg) (Nat.cast_nonneg _)
    rw [hz, zero_mul] at h2
    have h4 : 0 < (A.card : ℝ) ^ 4 := by positivity
    linarith
  have h1r : (∑ n ∈ S, (r n : ℝ)) = (A.card : ℝ) ^ 2 := by exact_mod_cast h1
  have h3 : E ≤ C * Real.log X * (A.card : ℝ) ^ 2 := by
    show Finset.sum S (fun n => ((r n : ℝ) ^ 2)) ≤ C * Real.log X * (A.card : ℝ) ^ 2
    rw [← h1r, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hrn := hr n hn
    have h0 : (0 : ℝ) ≤ r n := Nat.cast_nonneg _
    have h5 := mul_le_mul_of_nonneg_right hrn h0
    nlinarith
  refine ⟨h1, ?_, h3, ?_⟩
  · rw [div_le_iff₀ hS0]
    linarith
  · rw [div_le_iff₀ hCL, ← h1r]
    calc ∑ n ∈ S, (r n : ℝ) ≤ ∑ n ∈ S, C * Real.log X := Finset.sum_le_sum hr
      _ = S.card * (C * Real.log X) := by rw [Finset.sum_const, nsmul_eq_mul]
