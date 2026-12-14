import Conjectures.Goldbach.FctCube9.C9CubicPID
import Conjectures.Goldbach.FctCube9.QuadBridge
import Conjectures.Goldbach.FctCube9.CubicUnitMod4

open NumberField FctCube9.PureCubic

namespace FctCube9.Quad

noncomputable def expr (x y z : ℤ) : 𝓞 K := (x:𝓞 K)+(y:𝓞 K)*A+(z:𝓞 K)*A^2

theorem expr_unique {x y z x' y' z' : ℤ} (h : expr x y z = expr x' y' z') :
    x=x' ∧ y=y' ∧ z=z' := by
  have he : expr (x-x') (y-y') (z-z') = 0 := by
    unfold expr at *
    push_cast
    linear_combination h
  have := coordinates_unique A_relation he
  omega

noncomputable def adj (x y z : ℤ) : 𝓞 K :=
  expr (x^2-3*x*y+9*x*z-6*y*z+18*z^2) (6*z^2-y*(x-3*y+9*z)) (y*(y-3*z)-x*z)

theorem prod_adj (x y z : ℤ) : expr x y z * adj x y z = ((FctCube9.PureCubic.N x y z:ℤ):𝓞 K) := by
  unfold adj expr FctCube9.PureCubic.N
  push_cast
  linear_combination ((z:𝓞 K)*(y*(y-3*z)-x*z)*A +
    (y*(y-3*z)-x*z)*(y-3*z)+z*(6*z^2-y*(x-3*y+9*z))) * A_relation

theorem expr_cop_A (x y z : ℤ) (hx : IsCoprime x 6) :
    IsCoprime (expr x y z) A := by
  have h : IsCoprime (x:𝓞 K) 6 := by simpa using hx.map (Int.castRingHom (𝓞 K))
  have h' : IsCoprime (x:𝓞 K) A := h.of_isCoprime_of_dvd_right
    ⟨A*(A+3),by linear_combination -A_relation⟩
  convert h'.add_mul_right_left ((y:𝓞 K)+z*A) using 1
  unfold expr; ring

theorem expr_cop_adj {x y z r s : ℤ} (hx : IsCoprime x 6) (hrs : IsCoprime r s)
    (δ d : 𝓞 K) (hδ : δ * expr x y z = expr r s 0)
    (hd : d * adj x y z = adj r s 0) : IsCoprime (expr x y z) (adj x y z) := by
  have hs : IsCoprime (expr x y z) (s:𝓞 K) := by
    have H : IsCoprime (r:𝓞 K) (s:𝓞 K) := hrs.map (Int.castRingHom (𝓞 K))
    apply (H.add_mul_left_left A).of_isCoprime_of_dvd_left
    refine ⟨δ,?_⟩
    rw [mul_comm _ δ, hδ]
    simp [expr]
  have hA := expr_cop_A x y z hx
  have h3 : IsCoprime (expr x y z) 3 := (hA.pow_right (n:=3)).of_isCoprime_of_dvd_right
    ⟨2-A^2,by linear_combination A_relation⟩
  have h2 : IsCoprime (expr x y z) (A+2) := hA.of_isCoprime_of_dvd_right
    ⟨3-A-A^2,by linear_combination A_relation⟩
  have hp := ((h3.mul_right hA).mul_right h2).mul_right (hs.pow_right (n:=2))
  let m := (r:𝓞 K)-(3+2*A)*s
  have key : d*adj x y z - m*(δ*expr x y z) = 3*A*(A+2)*(s:𝓞 K)^2 := by
    rw [hd,hδ]
    unfold m adj expr
    push_cast
    ring
  obtain ⟨b,c,hbc⟩ := hp
  refine ⟨b-c*m*δ,c*d,?_⟩
  linear_combination hbc + c*key



end FctCube9.Quad
