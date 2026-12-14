import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.LogScales

namespace TijdemanApproximation.ShiftData

def form₁ (d : ShiftData) : ℚ :=
  (d.q : ℚ)^(d.q : ℤ) * (d.p : ℚ)^(-(d.p : ℤ)) *
    ((d.r : ℚ)/d.s)^((d.p*d.q : ℕ) : ℤ)

def form₂ (d : ShiftData) : ℚ :=
  (d.q : ℚ)^(d.q : ℤ) * (1:ℚ)^(0:ℤ) * ((d.x : ℚ)/(d.s : ℚ)^d.q)^(d.p : ℤ)

def form₃ (d : ShiftData) : ℚ :=
  (1:ℚ)^(0:ℤ) * (d.p : ℚ)^(-(d.p : ℤ)) * (((d.r : ℚ)^d.p)/(d.y : ℚ))^(d.q : ℤ)

theorem forms (d : ShiftData) :
    (d.form₁ : ℝ) = ((d.x:ℝ)-1)^d.p / ((d.y:ℝ)+1)^d.q ∧
    (d.form₂ : ℝ) = (d.x:ℝ)^d.p / ((d.y:ℝ)+1)^d.q ∧
    (d.form₃ : ℝ) = ((d.x:ℝ)-1)^d.p / (d.y:ℝ)^d.q := by
  obtain ⟨p,q,x,y,r,s,hp,hq,hx,hy,hr,hs,he,hl,hright⟩ := d
  simp only [form₁,form₂,form₃, zpow_natCast, zpow_neg, one_zpow, one_mul, mul_one]
  push_cast
  have hp₀ : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq₀ : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hx₀ : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hy₀ : (0:ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hs₀ : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hl' : (r:ℝ)^q = (p:ℝ)*((x:ℝ)-1) := by
    have hh := congrArg (Nat.cast (R := ℝ)) hl
    push_cast [Nat.cast_sub (by omega : 1 ≤ x)] at hh
    exact hh.symm
  have hr' : (s:ℝ)^p = (q:ℝ)*((y:ℝ)+1) := by exact_mod_cast hright.symm
  have h₁ : (r:ℝ)^(p*q) = (p:ℝ)^p*((x:ℝ)-1)^p := by
    rw [Nat.mul_comm, pow_mul, hl', mul_pow]
  have h₂ : (s:ℝ)^(p*q) = (q:ℝ)^q*((y:ℝ)+1)^q := by
    rw [pow_mul, hr', mul_pow]
  have hY : (y:ℝ)+1 ≠ 0 := by linarith
  constructor
  · rw [div_pow,h₁,h₂]
    field_simp
  constructor
  · rw [div_pow, ← pow_mul, Nat.mul_comm q p, h₂]
    field_simp
  · rw [div_pow, ← pow_mul, h₁]
    field_simp

end TijdemanApproximation.ShiftData
