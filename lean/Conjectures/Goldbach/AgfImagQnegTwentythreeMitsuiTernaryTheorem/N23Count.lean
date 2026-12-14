import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMBasic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField Filter
open scoped Classical Topology
noncomputable section
namespace CMGold.NP

theorem card_idealBall_le (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, ((idealBall K X).card : ℝ) ≤ C * X := by
  have h := (NumberField.Ideal.tendsto_norm_le_div_atTop K).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨C,hC⟩ := h.bddAbove_range
  refine ⟨max 1 C, le_max_left _ _, fun X => ?_⟩
  by_cases he : X = 0
  · have hz : idealBall K X = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr (fun I hI => ?_)
      obtain ⟨h0, hn⟩ := mem_idealBall.mp hI
      exact h0 (Ideal.absNorm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hn.trans_eq he)))
    rw [hz,he];simp
  have hc : ((Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ X} : ℝ) / X) ≤ C :=
    hC (Set.mem_range_self X)
  have hpos : (0:ℝ)<X := by exact_mod_cast (Nat.pos_of_ne_zero he)
  refine le_trans ?_ ((div_le_iff₀ hpos).mp (hc.trans (le_max_right 1 C)))
  rw [show (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ≤ X) =
      (fun I : Ideal (𝓞 K) => Ideal.absNorm I ≤ X) by funext I; exact propext Nat.cast_le]
  let S : Finset (Ideal (𝓞 K)) := (Ring.HasFiniteQuotients.finite_absNorm_le X).toFinset
  have eq : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ X} = S.card := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    apply Equiv.subtypeEquivProp
    funext I; simp [S]
  rw [eq]
  exact Nat.cast_le.mpr (Finset.card_filter_le S (fun I => I ≠ 0))
end CMGold.NP
end
