import Conjectures.Goldbach.FctCube9.C9CubicUnits
open NumberField
namespace FctCube9.PureCubic

theorem extract_associated {x : 𝓞 K} (h : ∃ t : 𝓞 K, Associated (t^2) x)
    (hn : 0 ≤ Algebra.norm ℤ x) : ∃ z : 𝓞 K, x=z^2 ∨ x=e*z^2 := by
  by_cases hx : x=0
  · exact ⟨0,.inl (by simp [hx])⟩
  have hpos : 0 < Algebra.norm ℤ x := lt_of_le_of_ne hn (Ne.symm (Algebra.norm_ne_zero_iff.mpr hx))
  obtain ⟨t,u,hu⟩ := h
  rw [← hu,map_mul,map_pow] at hpos
  have hp : 0 < Algebra.norm ℤ (u:𝓞 K) :=
    pos_of_mul_pos_right hpos (sq_nonneg _)
  rcases unit_cases _ u.isUnit hp with ⟨z,hz⟩|⟨z,hz⟩
  · exact ⟨t*z,.inl (by rw [← hu,hz,mul_pow])⟩
  · exact ⟨t*z,.inr (by rw [← hu,hz]; ring)⟩

theorem extract_sq {x y : 𝓞 K} {w : ℤ} (hc : IsCoprime x y) (hxy : x*y=(w:𝓞 K)^2)
    (hn : Algebra.norm ℤ x=w^2) : ∃ z : 𝓞 K, x=z^2 ∨ x=e*z^2 := by
  letI : IsPrincipalIdealRing (𝓞 K) := cubic_pid
  exact extract_associated (exists_associated_pow_of_mul_eq_pow' hc hxy) (hn.symm ▸ sq_nonneg w)


end FctCube9.PureCubic
