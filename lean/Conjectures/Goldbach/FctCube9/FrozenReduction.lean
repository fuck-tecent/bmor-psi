import Conjectures.Goldbach.FctCube9.Orientation

namespace FctCube9

theorem frozen_of_signed_core (hc : SignedCore) : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    cut 3 9) := by
  dsimp only
  intro x y z hx hy hz hxy hxz hyz h
  have hv := sharp_bound_conditional hc x y z hx hy hz hxy hxz hyz h
  rw [hv]
  decide +kernel

end FctCube9

