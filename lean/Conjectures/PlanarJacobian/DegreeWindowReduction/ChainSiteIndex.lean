import Conjectures.PlanarJacobian.DegreeWindowReduction.Chains
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace DegreeWindow.Chain
variable {s : State} {dx dy g : ℕ}

def width (dx dy : ℕ) : ℕ := dy/Nat.gcd dx dy
def offset (dx dy : ℕ) : ℕ := dx/Nat.gcd dx dy

def centerWeight (s : State) (dx dy : ℕ) : ℕ := s.a*width dx dy - s.b*offset dx dy

def centerSlope (s : State) (dx dy : ℕ) : ℤ :=
  (s.ell:ℤ)*width dx dy - offset dx dy - 1

theorem width_pos (dx : ℕ) (hy : 0 < dy) : 0 < width dx dy := by
  rw [width, Nat.gcd_comm]
  exact Nat.div_gcd_pos_of_pos_left dx hy

theorem width_cross (dx dy : ℕ) :
    dy * offset dx dy = width dx dy * dx := by
  have e : width dx dy * Nat.gcd dx dy = dy := Nat.div_mul_cancel (Nat.gcd_dvd_right dx dy)
  have f : Nat.gcd dx dy * offset dx dy = dx := Nat.mul_div_cancel' (Nat.gcd_dvd_left dx dy)
  calc
    _ = width dx dy * Nat.gcd dx dy * offset dx dy := by rw [e]
    _ = _ := by rw [Nat.mul_assoc, f]

private theorem scale_diff (u v dx dy : ℕ) :
    Nat.gcd dx dy * (u * width dx dy - v * offset dx dy) = u*dy - v*dx := by
  rw [Nat.mul_sub, Nat.mul_left_comm _ u, Nat.mul_left_comm (Nat.gcd dx dy) v,
    width, offset, Nat.mul_div_cancel' (Nat.gcd_dvd_right dx dy),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left dx dy)]

theorem centerWeight_pos (det : 0 < s.a*dy-s.b*dx) : 0 < centerWeight s dx dy := by
  have h : 0 < Nat.gcd dx dy * centerWeight s dx dy := by
    rwa [centerWeight, scale_diff]
  exact Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at h; omega

theorem centerWeight_mul (s : State) (dx dy m : ℕ) :
    (dy:ℤ)*((m * centerWeight s dx dy : ℕ):ℤ) =
      (width dx dy:ℤ)*((m*(s.a*dy-s.b*dx):ℕ):ℤ) := by
  have eq : Nat.gcd dx dy * centerWeight s dx dy = s.a*dy-s.b*dx :=
    scale_diff s.a s.b dx dy
  have wd : width dx dy * Nat.gcd dx dy = dy := Nat.div_mul_cancel (Nat.gcd_dvd_right dx dy)
  have key : dy * (m*centerWeight s dx dy) = width dx dy * (m*(s.a*dy-s.b*dx)) := by
    rw [← eq, ← Nat.mul_assoc m, Nat.mul_comm m (Nat.gcd dx dy), Nat.mul_assoc (Nat.gcd dx dy),
      ← Nat.mul_assoc (width dx dy), wd]
  exact_mod_cast key

theorem centerSlope_transform (s : State) (dx dy : ℕ) :
    (dy:ℤ)*centerSlope s dx dy =
      (width dx dy:ℤ)*(((s.ell:ℤ)-1)*dy-dx)+(width dx dy-1:ℤ)*dy := by
  have e : (dy:ℤ) * offset dx dy = (width dx dy:ℤ) * dx := by exact_mod_cast width_cross dx dy
  unfold centerSlope
  linear_combination -e

theorem centerSlope_total (yx : dx < s.ell*dy) :
    1+centerSlope s dx dy = ((s.ell*width dx dy - offset dx dy:ℕ):ℤ) := by
  have e := scale_diff s.ell 1 dx dy
  rw [Nat.one_mul, Nat.one_mul] at e
  have lt : offset dx dy < s.ell*width dx dy := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad, Nat.mul_zero] at e
    omega
  rw [Nat.cast_sub lt.le, Nat.cast_mul, centerSlope]
  ring

theorem shift_abscissa (det : 0 < s.a*dy-s.b*dx) (hb : g ≤ s.b) :
    (shift s dx dy g).a = centerWeight s dx dy + g * offset dx dy := by
  have pos := centerWeight_pos det
  change s.a*width dx dy - (s.b-g)*offset dx dy = _
  unfold centerWeight at pos ⊢
  have h := Nat.mul_le_mul_right (offset dx dy) hb
  rw [Nat.sub_mul]
  omega

theorem shift_above (det : 0 < s.a*dy-s.b*dx) (hb : g ≤ s.b)
    (big : s.a*dy-s.b*dx < (s.ell*dy-dx)*g) :
    (shift s dx dy g).a < (shift s dx dy g).ell*g := by
  have num := scale_diff s.ell 1 dx dy
  rw [Nat.one_mul, Nat.one_mul] at num
  have den : Nat.gcd dx dy * centerWeight s dx dy = s.a*dy-s.b*dx :=
    scale_diff s.a s.b dx dy
  rw [← den, ← num, Nat.mul_assoc] at big
  have less := Nat.lt_of_mul_lt_mul_left big
  rw [Nat.sub_mul] at less
  rw [shift_abscissa det hb, Nat.mul_comm g]
  change centerWeight s dx dy + offset dx dy * g < s.ell * width dx dy * g
  omega

theorem shift_weight (det : 0 < s.a*dy-s.b*dx) (hb : g ≤ s.b) :
    let z := shift s dx dy g
    1*((z.a:ℤ)+(1-(z.ell:ℤ))*z.b)+centerSlope s dx dy*z.b = centerWeight s dx dy := by
  dsimp only
  rw [shift_abscissa det hb]
  change 1*(((centerWeight s dx dy+g*offset dx dy:ℕ):ℤ)+
    (1-((s.ell*width dx dy:ℕ):ℤ))*g)+centerSlope s dx dy*g = _
  rw [centerSlope]
  push_cast
  ring

theorem shift_slope (s : State) (dx dy g : ℕ) :
    let z := shift s dx dy g
    (1+centerSlope s dx dy)*z.y=1*(z.ell:ℤ)*((z.y:ℤ)-z.x) := by
  have e : (dy:ℤ) * offset dx dy = (width dx dy:ℤ) * dx := by exact_mod_cast width_cross dx dy
  change (1+centerSlope s dx dy)*((s.ell*dy:ℕ):ℤ) =
    1*((s.ell*width dx dy:ℕ):ℤ)*(((s.ell*dy:ℕ):ℤ)-dx)
  rw [centerSlope]
  push_cast
  linear_combination -(s.ell:ℤ)*e

end DegreeWindow.Chain
