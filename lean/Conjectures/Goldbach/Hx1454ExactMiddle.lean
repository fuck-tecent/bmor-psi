import Mathlib

theorem Conjectures.Goldbach.Hx1454ExactMiddle : (by
  classical
  exact
    ∀ s l t f x y q j k : ℤ, (IsCoprime (s * l) (t * f)) → (IsCoprime x q) → (IsCoprime y q) → (s * l * x - t * f * y = q * (l * j + t * k)) → ∃! z : ℤ, s * x - t * z = q * j ∧ l * z - f * y = q * k ∧ IsCoprime z q) := by
  intro s l t f x y q j k h hx hy e
  obtain ⟨u,v,h⟩ := h
  obtain ⟨a,b,hx⟩ := hx
  obtain ⟨c,d,hy⟩ := hy
  let z := u*s*(f*y+q*k) + v*f*(s*x-q*j)
  have h₁ : s*x-t*z = q*j := by
    unfold z
    linear_combination u*s*e - (s*x-q*j)*h
  have h₂ : l*z-f*y = q*k := by
    unfold z
    linear_combination v*f*e + (f*y+q*k)*h
  refine ⟨z,⟨h₁,h₂,?_⟩,?_⟩
  · refine ⟨u*l*a*t + v*t*c*l, u*s*l*b + v*t*f*d + u*l*a*j - v*t*c*k, ?_⟩
    linear_combination u*s*l*hx + v*t*f*hy + h - u*l*a*h₁ + v*t*c*h₂
  · rintro w ⟨hw,hw',_⟩
    unfold z
    linear_combination u*s*hw' - v*f*hw - w*h
