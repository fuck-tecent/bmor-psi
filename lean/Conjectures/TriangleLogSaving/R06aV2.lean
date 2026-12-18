import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith

theorem Conjectures.TriangleLogSaving.R06aV2 :
∀ (Φ Ψ : ℝ → ℝ) (G : ℝ → ℂ) (L : ℝ),
  StrictMono Φ →
  (∀ τ : ℝ, Ψ (Φ τ) = τ) →
  (∀ u : ℝ, Φ (Ψ u) = u) →
  (∀ order : ℕ, ContDiff ℝ order Ψ) →
  (∀ order : ℕ, ContDiff ℝ order G) →
  HasCompactSupport G →
  let F : ℝ → ℂ := fun u =>
    G (Ψ (Real.pi / 2 + Real.pi * u)) *
      Complex.exp (Complex.I * (L : ℂ) *
        (Ψ (Real.pi / 2 + Real.pi * u) : ℂ))
  (∀ order : ℕ, ContDiff ℝ order F) ∧ HasCompactSupport F ∧
  (∀ k : ℤ,
    F (k : ℝ) =
      G (Ψ (Real.pi / 2 + Real.pi * (k : ℝ))) *
        Complex.exp (Complex.I * (L : ℂ) *
          (Ψ (Real.pi / 2 + Real.pi * (k : ℝ)) : ℂ))) ∧
  (∀ k : ℤ, ∀ τ : ℝ,
    Φ τ = Real.pi / 2 + Real.pi * (k : ℝ) →
      τ = Ψ (Real.pi / 2 + Real.pi * (k : ℝ))) := by
  intro Φ Ψ G L hΦ hleft hright hΨ hG hK F
  refine ⟨?_, ?_, fun _ => rfl, ?_⟩
  · intro order
    have ha : ContDiff ℝ order (fun x : ℝ => Real.pi / 2 + Real.pi * x) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hb := (hΨ order).comp ha
    have hc : ContDiff ℝ order (fun u : ℝ =>
        (Ψ (Real.pi / 2 + Real.pi * u) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hb
    exact ((hG order).comp hb).mul ((contDiff_const.mul hc).cexp)
  · obtain ⟨a, ha⟩ := hK.isCompact.bddBelow
    obtain ⟨b, hb⟩ := hK.isCompact.bddAbove
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc
      (a := (Φ a - Real.pi / 2) / Real.pi) (b := (Φ b - Real.pi / 2) / Real.pi))
    intro x hx
    have h : Ψ (Real.pi / 2 + Real.pi * x) ∈ tsupport G := by
      apply subset_closure
      change G (Ψ (Real.pi / 2 + Real.pi * x)) ≠ 0
      intro he
      apply hx
      dsimp [F]
      rw [he, zero_mul]
    have h₁ := hΦ.monotone (ha h)
    have h₂ := hΦ.monotone (hb h)
    rw [hright] at h₁ h₂
    exact ⟨(div_le_iff₀ Real.pi_pos).mpr (by linarith),
      (le_div_iff₀ Real.pi_pos).mpr (by linarith)⟩
  · intro k τ ht
    rw [← ht, hleft]

