import Conjectures.Goldbach.Anon16Fermat7p11.Part10LocalD4

noncomputable section
namespace F711.J4
open Polynomial LocalC
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem seventh_poly {f : k[X]} (h : derivative f = 0) :
    ∃ g : k[X], f = g^7 := by
  refine ⟨contract 7 f, ?_⟩
  have he : frobenius k 7 = RingHom.id k := by
    ext a
    exact ZMod.pow_card a
  rw [← map_frobenius_expand 7,expand_contract 7 h (by decide),he,Polynomial.map_id]

theorem seventh_odd {b : k[X]} (h : p₀ * derivative b + 4 * derivative p₀ * b = 0) :
    ∃ d : k[X], b = p₀^3 * d^7 := by
  have he : derivative (p₀^4 * b) = 0 := by
    rw [derivative_mul,derivative_pow]
    norm_num
    rw [map_ofNat]
    linear_combination p₀^3 * h
  obtain ⟨g,hg⟩ := seventh_poly he
  have hd : p₀ ∣ g := by
    apply (sf0.dvd_pow_iff_dvd (by decide : 7 ≠ 0)).mp
    rw [← hg]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 4 ≠ 0)) _
  obtain ⟨d,rfl⟩ := hd
  refine ⟨d, mul_left_cancel₀ (pow_ne_zero 4 sf0.ne_zero) ?_⟩
  rw [hg]
  ring

/-- On the special fibre a section with zero differential is a seventh
power. The factor p₀ to the fourth power clears the odd coordinate,
and squarefreeness puts its root back in the affine ring. -/
theorem seventh_root (z : A₀) (ha : derivative z.re = 0)
    (hb : p₀ * derivative z.im + 4 * derivative p₀ * z.im = 0) :
    ∃ w : A₀, z = w^7 := by
  let : CharP A₀ 7 := charP_of_injective_ringHom
    (show Function.Injective (alg p₀) from QuadraticAlgebra.algebraMap_injective) 7
  obtain ⟨a,ha'⟩ := seventh_poly ha
  obtain ⟨b,hb'⟩ := seventh_odd hb
  refine ⟨alg p₀ a + om p₀ * alg p₀ b, ?_⟩
  have hw : om p₀ ^ 7 = om p₀ * alg p₀ (p₀^3) := by
    rw [← om_even]
    exact pow_succ' _ 6
  rw [add_pow_char,mul_pow,hw,← map_pow,← map_pow]
  apply QuadraticAlgebra.ext <;> simp [alg,om,ha',hb',-map_pow]

end F711.J4
end
