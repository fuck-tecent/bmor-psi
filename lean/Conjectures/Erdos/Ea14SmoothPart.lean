import Mathlib

theorem Conjectures.Erdos.Ea14SmoothPart : (by
  classical
  exact
    ∀ (G : Type) [CommGroup G] [Finite G],
    ∀ T : ℝ, 1 ≤ T →
    ∃ H : Subgroup G,
    (∀ B : Subgroup G, B ≤ H ↔ (∀ p : ℕ, p.Prime → p ∣ Nat.card B → (p : ℝ) ≤ T)) ∧
    (H ≠ ⊤ → ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ T < (p : ℝ))) := by
  classical
  intro G _ _ T hT
  let P (B : Subgroup G) := ∀ p : ℕ, p.Prime → p ∣ Nat.card B → (p : ℝ) ≤ T
  have h0 : P ⊥ := by
    intro p hp hd
    exact (hp.not_dvd_one (by simpa using hd)).elim
  obtain ⟨H,hH,hmax⟩ := Set.exists_max_image {B | P B}
    (fun B : Subgroup G => Nat.card B) (Set.toFinite _) ⟨⊥, h0⟩
  have hiff (B : Subgroup G) : B ≤ H ↔ P B := by
    refine ⟨fun h p hp hd => hH p hp (hd.trans (Subgroup.card_dvd_of_le h)), fun h => ?_⟩
    have hs : P (H ⊔ B) := by
      intro p hp hd
      rw [← H.relIndex_mul_card (H ⊔ B), inf_eq_left.mpr le_sup_left,
        Subgroup.relIndex_sup_left] at hd
      rcases hp.dvd_mul.mp hd with hd | hd
      · exact h p hp (hd.trans (H.relIndex_dvd_card B))
      · exact hH p hp hd
    exact sup_le_iff.mp (Subgroup.eq_of_le_of_card_ge le_sup_left (hmax (H ⊔ B) hs)).ge |>.2
  refine ⟨H,hiff,fun hn => ?_⟩
  by_contra! h
  exact hn (top_unique ((hiff ⊤).mpr (fun p hp hd => h p hp (by simpa using hd))))
