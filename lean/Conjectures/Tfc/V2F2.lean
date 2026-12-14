import Mathlib.Topology.MetricSpace.Contracting

theorem Conjectures.Tfc.V2F2 : (by
    classical
    exact
      ∀ (P H : Type) [MetricSpace H] [CompleteSpace H] [Nonempty H]
        (T : P → H → H) (γ : ℝ), 0 ≤ γ → γ < 1 →
        (∀ c x y, dist (T c x) (T c y) ≤ γ * dist x y) →
        ∃ h : P → H, (∀ c, T c (h c) = h c) ∧
          (∀ c z, T c z = z → z = h c) ∧
          (∀ c z, dist z (h c) ≤ dist z (T c z)/(1-γ)) ∧
          (∀ c d, dist (h c) (h d) ≤ dist (T c (h d)) (T d (h d))/(1-γ))) := by
  intro P H _ _ _ T γ hγ₀ hγ₁ hT
  let K : NNReal := ⟨γ, hγ₀⟩
  have hctr (c : P) : ContractingWith K (T c) :=
    ⟨by exact hγ₁, LipschitzWith.of_dist_le_mul (hT c)⟩
  let h : P → H := fun c => ContractingWith.fixedPoint (T c) (hctr c)
  have hh (c : P) : T c (h c) = h c := (hctr c).fixedPoint_isFixedPt
  refine ⟨h, hh, fun c z hz => (hctr c).fixedPoint_unique hz,
    fun c z => (hctr c).dist_fixedPoint_le z, ?_⟩
  intro c d
  calc
    dist (h c) (h d) = dist (h d) (h c) := dist_comm _ _
    _ ≤ dist (h d) (T c (h d)) / (1 - γ) := (hctr c).dist_fixedPoint_le _
    _ = dist (T c (h d)) (T d (h d)) / (1 - γ) := by
      rw [hh d, dist_comm (h d) (T c (h d))]
