import Conjectures.Goldbach.FctCube15.CloseAB
import Conjectures.Goldbach.FctCube15.CDAssembly
import Conjectures.Goldbach.FctCube15.QFinish

theorem Conjectures.Goldbach.FctCube15 : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    cut 3 15) := by
  dsimp only
  intro x y z hx _hy hz _hxy _hxz hyz he
  exfalso
  rcases FctCube15.signed hx hz hyz he with ⟨s,t,σ,h,u,ha⟩|⟨s,t,u,hc⟩
  · exact FctCube15.excludeAB ha
  · exact FctCube15.excludeCDSquare FctCube15.Quintic.irr_curve
      FctCube15.Quintic.global_square hc
