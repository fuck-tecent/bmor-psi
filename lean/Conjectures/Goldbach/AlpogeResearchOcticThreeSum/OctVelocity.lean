import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part025VectorField
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part026MarkCount

noncomputable section

namespace Goldbach.Octic

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence.FieldDerivation
open LowGenus
open scoped IntermediateField

variable {F : Type} [Field F] [Algebra K F]

structure Flow (F : Type) [Field F] [Algebra K F] where
  D : Derivation K F F
  reg (P : Place F) {x : F} : P.Reg x → P.Reg (D x)
  active : ∃ x, D x ≠ 0

variable [IsCurve F]

theorem Flow.kernel (δ : Flow F) {x : F} (h : δ.D x = 0) :
    ∃ a : K, algebraMap K F a = x := by
  by_contra nc
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Module.Finite K⟮x⟯ F := Nonconstant.finite nc
  obtain ⟨y, hy⟩ := δ.active
  exact hy (deriv_zero_of_isAlgebraic_adjoin
    (Algebra.IsAlgebraic.isAlgebraic (R := K⟮x⟯) y) (by rintro _ rfl; exact h))

variable [RiemannRochBounds]

theorem flow_of_genus (hg : genus F ≤ 1) : Nonempty (Flow F) := by
  obtain ⟨O⟩ := nonempty_place F
  by_cases g : genus F = 1
  · obtain ⟨δ, hδ⟩ := exists_velocity g
    obtain ⟨x, hx, -⟩ := (hδ O).drop
    exact ⟨δ, fun P => (hδ P).reg, x, hx⟩
  obtain ⟨a, b, ⟨M⟩⟩ := exists_model (g := 0) (by decide) (by omega : genus F = 0) O
  have l (j : ℕ) : Leading O j (M.x ^ j) := by
    simpa [term] using M.leading j (.inl rfl)
  have tr : Nonconstant M.x := by simpa using (l 1).nonconstant (by decide)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨δ, hδ⟩ := derivation_of_independent
    (algebraicIndependent_unique_type_iff.mpr tr.transcendental :
      AlgebraicIndependent K (fun _ : Unit => M.x)) (fun _ => 1)
  have dx : δ M.x = 1 := hδ ()
  refine ⟨δ, ?_, M.x, by rw [dx]; exact one_ne_zero⟩
  have filtered {n f} (hf : Below O n f) : Below O (n+1) (δ f) := by
    let S := Submodule.comap δ.toLinearMap (space (Finsupp.single O (↑(n+1 : ℕ))))
    refine below_iff.mpr (M.spans S ?_ hf)
    intro j hj _
    change δ (term 0 j M.x M.y) ∈ space (Finsupp.single O (↑(n+1 : ℕ)))
    simp only [term, ite_true, δ.leibniz_pow, dx, smul_eq_mul, mul_one, nsmul_eq_mul]
    rw [← map_natCast (algebraMap K F)]
    exact below_iff.mp (((l (j-1)).toBelow.mono (by omega : j-1 ≤ n+1)).cmul j)
  exact fun _ _ hf => regular_of_filtered filtered hf

end Goldbach.Octic
