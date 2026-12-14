import Mathlib

theorem Conjectures.Goldbach.PortCharTwoFrobeniusCubicTrace : (by
  classical
  exact
    ∀ (E F : Type) [Field E] [CharP E 2] [AddCommGroup F]
        (σ b D u : E), u ≠ 0 → D ≠ 0 → ∀ Tr : E →+ F, (∀ z : E, Tr (z^2) = Tr z) →
        Tr (b^3/(D^2*u)+σ^2*b/u+(σ^2*b^4+σ^6*D^4)/(D^2*u^2)) =
          Tr ((b+σ*D)^3/(D^2*u))) := by
  intro E F _ _ _ σ b D u hu hD Tr hTr
  have h2 : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have key : b^3/(D^2*u)+σ^2*b/u+(σ^2*b^4+σ^6*D^4)/(D^2*u^2) =
      (b+σ*D)^3/(D^2*u) + ((σ*b^2/(D*u))^2 - σ*b^2/(D*u)) + ((σ^3*D/u)^2 - σ^3*D/u)
        - 2*(b*σ^2/u + b^2*σ/(D*u)) := by
    field_simp
    ring
  rw [key, h2, zero_mul, sub_zero]
  simp only [map_add, map_sub, hTr, sub_self, add_zero]
