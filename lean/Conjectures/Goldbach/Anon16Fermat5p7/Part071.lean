import Mathlib.RingTheory.Filtration
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic

namespace F57Lattice
noncomputable section

variable {R V W : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W] [Module.Finite R W]



theorem exactOfAdicApprox (A : V →ₗ[R] W) (J : Ideal R) (hJ : J ≠ ⊤) (b : W)
    (h : ∀ n : ℕ, ∃ x : V, ∃ e : W, b = A x + e ∧
      e ∈ (J^n • (⊤ : Submodule R W))) : ∃ x : V, A x = b := by
  let Q := A.range.mkQ
  have hmem : Q b ∈ ⨅ n : ℕ, J^n • (⊤ : Submodule R (W ⧸ A.range)) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨x,e,he,hm⟩ := h n
    have hx : Q (A x) = 0 := (Submodule.Quotient.mk_eq_zero A.range).2 ⟨x,rfl⟩
    rw [he,map_add,hx,zero_add]
    have hs : Q e ∈ (J^n • (⊤ : Submodule R W)).map Q := Submodule.mem_map_of_mem hm
    rw [Submodule.map_smul''] at hs
    change Q e ∈ J^n • (⊤ : Submodule R W).map A.range.mkQ at hs
    rw [Submodule.map_top, Submodule.range_mkQ] at hs
    exact hs
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing J hJ,Submodule.mem_bot] at hmem
  exact (Submodule.Quotient.mk_eq_zero A.range).1 hmem

theorem exactOfScalarApprox (A : V →ₗ[R] W) (t : R)
    (ht : Ideal.span {t} ≠ ⊤) (b : W)
    (h : ∀ n : ℕ, ∃ x : V, ∃ e : W, b = A x + t^n • e) :
    ∃ x : V, A x = b := by
  apply exactOfAdicApprox A _ ht b
  intro n
  obtain ⟨x,e,he⟩ := h n
  exact ⟨x,t^n • e,he,Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton t)) n) (by trivial)⟩

end
end F57Lattice
