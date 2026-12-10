import Mathlib

namespace CountTransfer
open Set Filter Complex

-- The compact-zero argument is adapted from `WindowFinite.finite` in
-- Conjectures/Goldbach/AlpogeRouteRatiosSqrtAnchoredZeroWindow.lean.
theorem finite_zeros {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (R : ℝ) :
    {γ : ℝ | χ.completedLFunction
      (((1/2+(0:ℝ) : ℝ) : ℂ)+(γ : ℂ)*Complex.I) = 0 ∧ |γ| ≤ R}.Finite := by
  have hχ : χ ≠ 1 := by
    intro h
    rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at hp
    omega
  let line := fun γ : ℝ => (((1/2+(0:ℝ) : ℝ):ℂ)+(γ:ℂ)*Complex.I)
  let K := line '' Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.image (by dsimp [line]; fun_prop)
  have han : AnalyticOnNhd ℂ χ.completedLFunction univ := fun z _ =>
    (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt z
  have htwo : χ.completedLFunction 2 ≠ 0 :=
    χ.completedLFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
  have hd := han.preimage_zero_mem_codiscreteWithin htwo (mem_univ _) isConnected_univ
  have hf : {z ∈ K | χ.completedLFunction z = 0}.Finite :=
    (hK.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono (subset_univ K) hd)).subset
      (fun z hz => ⟨hz.1,by simp [hz.2]⟩)
  apply (hf.image Complex.im).subset
  intro γ hγ
  obtain ⟨hz,hu⟩ := hγ
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  refine ⟨line γ, ⟨⟨γ, ⟨hl, hr⟩, rfl⟩, hz⟩, ?_⟩
  simp [line]

end CountTransfer
