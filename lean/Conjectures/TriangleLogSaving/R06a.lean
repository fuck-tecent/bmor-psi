import Mathlib

theorem Conjectures.TriangleLogSaving.R06a : (∀ (Φ Ψ : ℝ → ℝ) (G : ℝ → ℂ) (L : ℝ),
  StrictMono Φ →
  (∀ τ : ℝ, Ψ (Φ τ) = τ) →
  (∀ u : ℝ, Φ (Ψ u) = u) →
  ContDiff ℝ ⊤ Ψ →
  ContDiff ℝ ⊤ G →
  HasCompactSupport G →
  let F : ℝ → ℂ := fun u =>
    G (Ψ (Real.pi / 2 + Real.pi * u)) *
      Complex.exp (Complex.I * (L : ℂ) *
        (Ψ (Real.pi / 2 + Real.pi * u) : ℂ))
  ContDiff ℝ ⊤ F ∧ HasCompactSupport F ∧
  (∀ k : ℤ,
    F (k : ℝ) =
      G (Ψ (Real.pi / 2 + Real.pi * (k : ℝ))) *
        Complex.exp (Complex.I * (L : ℂ) *
          (Ψ (Real.pi / 2 + Real.pi * (k : ℝ)) : ℂ))) ∧
  (∀ k : ℤ, ∀ τ : ℝ,
    Φ τ = Real.pi / 2 + Real.pi * (k : ℝ) →
      τ = Ψ (Real.pi / 2 + Real.pi * (k : ℝ)))) := by
  intro Φ Ψ G L hΦ hleft hright hΨ hG hc
  dsimp only
  have hs : ContDiff ℝ ⊤ (fun u : ℝ => Ψ (Real.pi / 2 + Real.pi * u)) := by
    exact hΨ.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hg : ContDiff ℝ ⊤ (fun u : ℝ => G (Ψ (Real.pi / 2 + Real.pi * u))) := hG.comp hs
  have hz : ContDiff ℝ ⊤ (fun u : ℝ => (Ψ (Real.pi / 2 + Real.pi * u) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hs
  refine ⟨hg.mul ((contDiff_const.mul hz).cexp), ?_, fun _ => rfl, ?_⟩
  · let e : ℝ ≃o ℝ := StrictMono.orderIsoOfRightInverse Φ hΦ Ψ hright
    let a : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ Real.pi (ne_of_gt Real.pi_pos)).trans
      (Homeomorph.addLeft (Real.pi / 2))
    have hp := hc.comp_homeomorph (a.trans e.symm.toHomeomorph)
    exact hp.mul_right
  · intro k τ ht
    rw [← ht, hleft]
