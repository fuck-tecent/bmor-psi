import Mathlib

/-
L-goldbach-alpoge-route-ratios-sqrt-concentrated-eta-window-crossings.

For a positive shift eta the inequality |gamma| <= H + U/eta^2 with |gamma| > H is
equivalent to eta <= sqrt(U/(|gamma|-H)).  A change of the selected set between
eta <= xi therefore forces a crossing value in [eta, xi).  Only Mathlib is used.
-/

namespace Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaWindowCrossingsAux

theorem key (H U η γ : ℝ) (hU : 0 < U) (hη : 0 < η) :
    |γ| ≤ H + U / η ^ 2 ↔ |γ| ≤ H ∨ (H < |γ| ∧ η ≤ Real.sqrt (U / (|γ| - H))) := by
  have hη2 : 0 < η ^ 2 := by positivity
  constructor
  · intro h
    by_cases h1 : |γ| ≤ H
    · exact Or.inl h1
    · have h1' : H < |γ| := not_le.mp h1
      have hd : 0 < |γ| - H := by linarith
      refine Or.inr ⟨h1', ?_⟩
      rw [Real.le_sqrt' hη, le_div_iff₀ hd]
      have h2 : |γ| - H ≤ U / η ^ 2 := by linarith
      rw [le_div_iff₀ hη2] at h2
      nlinarith
  · rintro (h1 | ⟨h1, h2⟩)
    · have h0 : 0 ≤ U / η ^ 2 := by positivity
      linarith
    · have hd : 0 < |γ| - H := by linarith
      rw [Real.le_sqrt' hη, le_div_iff₀ hd] at h2
      have h3 : |γ| - H ≤ U / η ^ 2 := by
        rw [le_div_iff₀ hη2]
        nlinarith
      linarith

end Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaWindowCrossingsAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaWindowCrossings : (by
  classical
  exact
    ∀ (G : Finset ℝ) (H U l h : ℝ), 0 < U → 0 < l → l ≤ h →
      let R := fun η : ℝ => H+U/η^2
      let crossing := fun γ : ℝ => Real.sqrt (U/(|γ|-H))
      let cuts := (G.filter (fun γ => H < |γ|)).image crossing
      (∀ γ ∈ G, ∀ η ∈ Set.Icc l h,
        |γ| ≤ R η ↔ |γ| ≤ H ∨ (H < |γ| ∧ η ≤ crossing γ)) ∧
      (∀ η ξ : ℝ, l ≤ η → η ≤ ξ → ξ ≤ h →
        Disjoint (↑cuts : Set ℝ) (Set.Ico η ξ) →
        G.filter (fun γ => |γ| ≤ R η) = G.filter (fun γ => |γ| ≤ R ξ))) := by
  intro G H U l h hU hl hlh R crossing cuts
  have key' : ∀ γ η : ℝ, 0 < η →
      (|γ| ≤ R η ↔ |γ| ≤ H ∨ (H < |γ| ∧ η ≤ crossing γ)) := fun γ η hη =>
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaWindowCrossingsAux.key H U η γ hU hη
  refine ⟨fun γ _ η hη => key' γ η (lt_of_lt_of_le hl hη.1), ?_⟩
  intro η ξ hlη hηξ hξh hdisj
  apply Finset.filter_congr
  intro γ hγ
  rw [key' γ η (lt_of_lt_of_le hl hlη), key' γ ξ (lt_of_lt_of_le hl (hlη.trans hηξ))]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      by_contra hc
      have hmem : crossing γ ∈ (↑cuts : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ, h1⟩, rfl⟩)
      exact Set.disjoint_left.mp hdisj hmem ⟨h2, not_le.mp hc⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, hηξ.trans h2⟩
