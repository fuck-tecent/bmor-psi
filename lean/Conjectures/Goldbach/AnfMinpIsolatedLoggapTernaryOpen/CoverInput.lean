import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverEdges
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverScaleVerification

namespace Goldbach.IsolatedLoggap

open Filter Finset
open scoped BigOperators Classical Topology



structure CoverLaw where
  vertices : Finset ℤ
  steps : Finset ℕ
  startCount : ℕ
  edge : ℕ → ℕ → Finset ℤ
  mass : ℕ → ℕ → ℝ

noncomputable def CoverLaw.probability (L : CoverLaw) (q : ℕ) (event : Finset ℤ → Prop) : ℝ :=
  ∑ u ∈ (range L.startCount).filter (fun u => event (L.edge q u)), L.mass q u

noncomputable def CoverLaw.uncovered (L : CoverLaw) (u : ℕ → ℕ) : Finset ℤ :=
  L.vertices \ L.steps.biUnion (fun q => L.edge q (u q))

def CoverLaw.selects (L : CoverLaw) (u : ℕ → ℕ) : Prop :=
  ∀ q ∈ L.steps, u q ∈ range L.startCount ∧ 0 < L.mass q (u q)



structure CoverInput (L : CoverLaw) (y δ K C₂ η : ℝ) : Prop where
  vertexCount : (L.vertices.card:ℝ) ≤ y
  stepCount : (L.steps.card:ℝ) ≤ y
  stepsNonempty : L.vertices.Nonempty → L.steps.Nonempty
  mass_nonneg : ∀ q ∈ L.steps, ∀ u ∈ range L.startCount, 0 ≤ L.mass q u
  mass_sum : ∀ q ∈ L.steps, ∑ u ∈ range L.startCount, L.mass q u = 1
  edge_subset : ∀ q ∈ L.steps, ∀ u ∈ range L.startCount, L.edge q u ⊆ L.vertices
  edge_size : ∀ q ∈ L.steps, ∀ u ∈ range L.startCount,
    ((L.edge q u).card:ℝ) ≤ K*Real.sqrt (Real.log y)/Real.log (Real.log y)
  point : ∀ q ∈ L.steps, ∀ v ∈ L.vertices,
    L.probability q (fun e => v ∈ e) ≤ y^(-1/2-1/100:ℝ)
  pair : ∀ v ∈ L.vertices, ∀ w ∈ L.vertices, v ≠ w →
    (∑ q ∈ L.steps, L.probability q (fun e => v ∈ e ∧ w ∈ e)) ≤ y^(-1/2:ℝ)
  degree : ∀ v ∈ L.vertices, |(∑ q ∈ L.steps, L.probability q (fun e => v ∈ e))-C₂| ≤ η
  center_lower : (10:ℝ)^(2*δ) ≤ C₂
  center_upper : C₂ ≤ 100
  tolerance_lower : 1/((Real.log y)^δ*Real.log (Real.log y)) ≤ η



def HypergraphCoveringAt (C₃ δ K : ℝ) : Prop :=
  ∃ y₀ : ℝ, ∀ (y C₂ η : ℝ) (L : CoverLaw), y₀ ≤ y → L.vertices.Nonempty →
    CoverInput L y δ K C₂ η →
    ∃ u : ℕ → ℕ, L.selects u ∧ ((L.uncovered u).card:ℝ) ≤ C₃*η*L.vertices.card

noncomputable def progressionCoverLaw (V : Finset ℤ) (Q : Finset ℕ)
    (P₁ P₂ : ℕ → Finset ℕ) (Y : ℕ) (l : ℤ) (J : ℕ → ℕ)
    (a₁ : ∀ q, ResidueChoices (P₁ q)) (a₂ : ∀ q, ResidueChoices (P₂ q)) : CoverLaw where
  vertices := V
  steps := Q
  startCount := Y
  edge q u := coverEdge V q (J q) (l+u)
  mass q u :=
    weight (P₂ q) (a₂ q) (retained (P₁ q) (a₁ q) q (l+u) (J q)) /
      stepWeightSum (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q

theorem progressionCoverLaw_probability (V : Finset ℤ) (Q : Finset ℕ)
    (P₁ P₂ : ℕ → Finset ℕ) (Y : ℕ) (l : ℤ) (J : ℕ → ℕ)
    (a₁ : ∀ q, ResidueChoices (P₁ q)) (a₂ : ∀ q, ResidueChoices (P₂ q))
    (q : ℕ) (event : Finset ℤ → Prop) :
    (progressionCoverLaw V Q P₁ P₂ Y l J a₁ a₂).probability q event =
      coverProbability V (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q event := by
  unfold CoverLaw.probability
  dsimp only [progressionCoverLaw]
  rw [← sum_div]
  rfl



theorem eventually_progressionCoverInput {δ ξ K : ℝ}
    (hδ : 0 < δ) (hξ : 1 < ξ) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop,
      let y := ⌈x*(Real.log x)^δ⌉₊
      ∀ (V : Finset ℤ) (Q : Finset ℕ) (P₁ P₂ : ℕ → Finset ℕ) (Y : ℕ) (l : ℤ)
        (J : ℕ → ℕ) (a₁ : ∀ q, ResidueChoices (P₁ q)) (a₂ : ∀ q, ResidueChoices (P₂ q))
        (i : ℕ) (C₂ η : ℝ),
        0 < y → (V.card:ℝ) ≤ y →
        (∀ v ∈ V, -(y:ℤ) ≤ v ∧ v ≤ y) →
        (∀ q ∈ Q, ∃ j ∈ coverScaleIndices δ ξ x,
          (J q:ℝ) ≤ K*ξ^j ∧ q ∈ coverWindowPrimes ξ (coverScaleY δ x) (ξ^j) i) →
        (∀ q ∈ Q, ∀ p ∈ P₂ q, p.Prime ∧ p ≤ y) →
        (∀ q ∈ Q, ∀ v ∈ V, anchorSurvives (P₁ q) (P₂ q) (a₁ q) (a₂ q) v) →
        (∀ q ∈ Q, CoversStarts V {q} (J q) Y l) →
        (∀ q ∈ Q, (y:ℝ)/2 ≤ stepWeightSum (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q) →
        (∀ v ∈ V, |(∑ q ∈ Q, coverProbability V (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q)
          q (fun e => v ∈ e))-C₂| ≤ η) →
        (10:ℝ)^(2*δ) ≤ C₂ → C₂ ≤ 100 → η < C₂ →
        1/((Real.log (y:ℝ))^δ*Real.log (Real.log (y:ℝ))) ≤ η →
        CoverInput (progressionCoverLaw V Q P₁ P₂ Y l J a₁ a₂) y δ K C₂ η := by
  filter_upwards [eventually_paper_cover_edge_hypotheses hδ hK hξ] with x hx
  dsimp only
  intro V Q P₁ P₂ Y l J a₁ a₂ i C₂ η hy hV hv hwindow hP₂ hs hstarts hT hdegree hC₁ hC₂ hη ht
  obtain ⟨hQc,hedge,hpoint,hpair⟩ :=
    hx V Q P₁ P₂ Y l J a₁ a₂ i hv hwindow hP₂ hs hstarts hT
  have hTpos (q : ℕ) (hq : q ∈ Q) :
      0 < stepWeightSum (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q :=
    ((half_pos (Nat.cast_pos.mpr hy)).trans_le (hT q hq))
  refine ⟨hV,by exact_mod_cast hQc,?_,?_,?_,?_,?_,?_,?_,?_,hC₁,hC₂,ht⟩
  · rintro ⟨v,hv'⟩
    exact coverSteps_nonempty_of_degree Q (fun q =>
      coverProbability V (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q (fun e => v ∈ e)) hη
      (hdegree v hv')
  · intro q hq u _
    obtain ⟨hσ,hσ'⟩ := sieveDensity_pos_le_one (P₂ q) (fun p hp => (hP₂ q hq p hp).1)
    exact div_nonneg (weight_bounds (P₂ q) (a₂ q) _
      ((card_filter_le _ _).trans (progression_card_le q (l+u) (J q))) hσ hσ').1 (hTpos q hq).le
  · intro q hq
    change (∑ u ∈ range Y, weight (P₂ q) (a₂ q) (retained (P₁ q) (a₁ q) q (l+u) (J q)) /
      stepWeightSum (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q) = 1
    rw [← sum_div]
    exact div_self (hTpos q hq).ne'
  · intro q _ u _
    exact coverEdge_subset V q (J q) (l+u)
  · intro q hq u _
    simpa only [progressionCoverLaw,Real.sqrt_eq_rpow] using hedge q hq (l+u)
  · intro q hq v hV'
    rw [progressionCoverLaw_probability]
    exact hpoint q hq v hV'
  · intro v hv' w hw' hne
    simp_rw [progressionCoverLaw_probability]
    exact hpair v hv' w hw' hne
  · intro v hv'
    simp_rw [progressionCoverLaw_probability]
    exact hdegree v hv'



theorem cover_with_residual_le {C₃ y δ K C₂ η target : ℝ} (L : CoverLaw)
    (hin : CoverInput L y δ K C₂ η)
    (hcover : L.vertices.Nonempty → ∃ u : ℕ → ℕ, L.selects u ∧
      ((L.uncovered u).card:ℝ) ≤ C₃*η*L.vertices.card)
    (htarget : 0 ≤ target) (hbudget : C₃*η*L.vertices.card ≤ target) :
    ∃ u : ℕ → ℕ, L.selects u ∧ ((L.uncovered u).card:ℝ) ≤ target := by
  classical
  by_cases hv : L.vertices.Nonempty
  · obtain ⟨u,hu,hbound⟩ := hcover hv
    exact ⟨u,hu,hbound.trans hbudget⟩
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hv
    have hex (q : ℕ) (hq : q ∈ L.steps) : ∃ u ∈ range L.startCount, 0 < L.mass q u := by
      by_contra! h
      have hnon := sum_nonpos h
      rw [hin.mass_sum q hq] at hnon
      norm_num at hnon
    let pick (q : ℕ) := if hq : q ∈ L.steps then Classical.choose (hex q hq) else 0
    refine ⟨pick,?_,?_⟩
    · intro q hq
      simpa only [pick,dite_eq_left hq] using Classical.choose_spec (hex q hq)
    · simpa only [CoverLaw.uncovered,hz,empty_sdiff,card_empty,Nat.cast_zero] using htarget

end Goldbach.IsolatedLoggap
