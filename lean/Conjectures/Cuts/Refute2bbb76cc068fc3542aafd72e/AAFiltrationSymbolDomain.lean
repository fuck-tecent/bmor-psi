import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAFiltrationGradedSymbol

-- Derived from itpplasma/algebraic-analysis, Apache-2.0, revision 22b3946.

namespace AlgebraicAnalysis

namespace RingFiltration

namespace GradedSymbol

variable {R A G : Type*} [CommRing R] [Ring A] [Algebra R A] [CommRing G] [Algebra R G]
variable {φ : RingFiltration R A} {𝒜 : ℕ → Submodule R G} (S : GradedSymbol φ 𝒜)

theorem grAt_order_ne_zero {a : A} (ha : a ≠ 0) : S.grAt (φ.order ha) a ≠ 0 := by
  rw [Ne, S.grAt_eq_zero_iff (φ.mem_order ha)]
  intro h
  rcases hi : φ.order ha with _ | i
  · rw [hi, below_zero, Submodule.mem_bot] at h
    exact ha h
  · rw [hi, below_succ] at h
    have := φ.order_le ha h
    omega

include S in

theorem noZeroDivisors [NoZeroDivisors G] : NoZeroDivisors A where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_contra h
    push Not at h
    obtain ⟨ha, hb⟩ := h
    have hmul := S.grAt_mul (φ.mem_order ha) (φ.mem_order hb)
    have h0 : S.grAt (φ.order ha + φ.order hb) (0 : A) = 0 := by
      rw [S.grAt_of_mem (zero_mem _)]
      exact congrArg Subtype.val (map_zero (S.gr _))
    rw [hab, h0] at hmul
    exact mul_ne_zero (S.grAt_order_ne_zero ha) (S.grAt_order_ne_zero hb) hmul.symm

include S in

theorem nontrivial [Nontrivial G] (h1 : (1 : G) ∈ 𝒜 0) : Nontrivial A := by
  obtain ⟨u, hu, hsymb⟩ := S.exists_grAt_eq h1
  refine ⟨⟨u, 0, fun hu0 => one_ne_zero (α := G) ?_⟩⟩
  rw [← hsymb, S.grAt_eq_zero_iff hu, below_zero, Submodule.mem_bot]
  exact hu0

include S in

theorem isDomain [IsDomain G] (h1 : (1 : G) ∈ 𝒜 0) : IsDomain A :=
  haveI := S.noZeroDivisors
  haveI := S.nontrivial h1
  NoZeroDivisors.to_isDomain A

end GradedSymbol

end RingFiltration

end AlgebraicAnalysis
