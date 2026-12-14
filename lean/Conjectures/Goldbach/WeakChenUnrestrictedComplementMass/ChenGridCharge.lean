import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenGrid

namespace ChenMass.Grid
noncomputable def charge (N : ℕ) (c : Row) : ℝ :=
  markCount N (unit c.z) (unit c.x) (unit c.y)
end ChenMass.Grid
