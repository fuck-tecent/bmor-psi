import Mathlib

section
namespace ProofMesh.Node_p837_uniform_density_bounds
theorem goal : (
  (
  letI := Classical.propDecidable;
  let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
    (H.card : ℝ) / (n.choose r : ℝ);
  let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
    ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
      ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
        (∀ n, ∀ e ∈ G n, e.card = r) →
        (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
          else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
        ∃ S : (n : ℕ) → Finset (Fin (v n)),
          Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
          β < Filter.atTop.liminf
            (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
              ((S n).card.choose r : ℝ));
  ∀ (n r : ℕ) (H : Finset (Finset (Fin n))),
    (∀ e ∈ H, e.card = r) → 0 ≤ density r H ∧ density r H ≤ 1
  )
) :=
  by
    intro density _jump n r H hH
    dsimp only [density]
    refine ⟨by positivity, ?_⟩
    have hsub : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := by
      intro e he
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ e, hH e he⟩
    have hcard : H.card ≤ n.choose r := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_powersetCard, Finset.card_fin] at h1
      exact h1
    by_cases hc : n.choose r = 0
    · rw [hc]
      simp
    · have hpos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have hle_real : (H.card : ℝ) ≤ (n.choose r : ℝ) := by exact_mod_cast hcard
      have hinv : (0 : ℝ) ≤ ((n.choose r : ℝ))⁻¹ := by positivity
      calc (H.card : ℝ) / (n.choose r : ℝ)
        _ = (H.card : ℝ) * ((n.choose r : ℝ))⁻¹ := div_eq_mul_inv _ _
        _ ≤ (n.choose r : ℝ) * ((n.choose r : ℝ))⁻¹ := mul_le_mul_of_nonneg_right hle_real hinv
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
end ProofMesh.Node_p837_uniform_density_bounds
end

section
namespace ProofMesh.Node_p837_jump_false_imp_true
theorem goal : (
  (
  letI := Classical.propDecidable;
  let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
    (H.card : ℝ) / (n.choose r : ℝ);
  let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
    ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
      ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
        (∀ n, ∀ e ∈ G n, e.card = r) →
        (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
          else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
        ∃ S : (n : ℕ) → Finset (Fin (v n)),
          Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
          β < Filter.atTop.liminf
            (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
              ((S n).card.choose r : ℝ));
  ∀ (r : ℕ) (α β : ℝ), jump r α β false → jump r α β true
  )
) :=
  by
    intro density jump r α β hfalse v hv G hG hstrict
    have hlt : α < Filter.atTop.liminf (fun n ↦ density r (G n)) := by simpa using hstrict
    exact hfalse v hv G hG (by simpa using le_of_lt hlt)
end ProofMesh.Node_p837_jump_false_imp_true
end

section
namespace ProofMesh.Node_p837_jump_anti_beta
theorem goal : (
  (
  letI := Classical.propDecidable;
  let density {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
    (H.card : ℝ) / (n.choose r : ℝ);
  let jump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
    ∀ v : ℕ → ℕ, Filter.Tendsto v Filter.atTop Filter.atTop →
      ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
        (∀ n, ∀ e ∈ G n, e.card = r) →
        (if strict then α < Filter.atTop.liminf (fun n ↦ density r (G n))
          else α ≤ Filter.atTop.liminf (fun n ↦ density r (G n))) →
        ∃ S : (n : ℕ) → Finset (Fin (v n)),
          Filter.Tendsto (fun n ↦ (S n).card) Filter.atTop Filter.atTop ∧
          β < Filter.atTop.liminf
            (fun n ↦ (((G n).filter (fun e ↦ e ⊆ S n)).card : ℝ) /
              ((S n).card.choose r : ℝ));
  ∀ (r : ℕ) (α β₁ β₂ : ℝ) (strict : Bool), β₁ ≤ β₂ → jump r α β₂ strict → jump r α β₁ strict
  )
) :=
  by
    intro _density jump r α β₁ β₂ strict hβ h2 v hv G hG hα
    rcases h2 v hv G hG hα with ⟨S, hScard, hβ2⟩
    exact ⟨S, hScard, lt_of_le_of_lt hβ hβ2⟩
end ProofMesh.Node_p837_jump_anti_beta
end
