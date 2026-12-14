import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightLead
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Connections
import Mathlib.Tactic.FieldSimp

/-!
## The two leading terms of the rank-eight differential operator

Scale the coordinates of weight j by u^j. In the resulting space use
the columns 1, U, W, UW, l UV+VW, l t^5 V+R, VW, R and weight their
successive pairs by 1,d,d²,d². The derivative of the sixth column must
be included. We record the exact transformed operator, retaining all
terms which will disappear under reduction.
-/

noncomputable section
namespace Dwork.FKM.Reduction
open Matrix

section Remainder
variable {K : Type*} [CommRing K]

/-- After the constant and linear terms are removed, the remainder is
d times this vector. Here v is 1/(ud) and w is 1/(l t^5). -/
def residual (t l d v w : K) (y : Fin 8 → K) : Fin 8 → K :=
  ![0, -3*t^3*l*d*v*(y 5+y 7), 3*t^3*d*(y 4+y 6),
    3*t^3*d*(1-l)*(y 5+y 7), 3*w*t^5*d*y 1,
    3*w*d*y 0 - 5*v*y 7, -3*w*t^5*d*y 1,
    -3*w*d*y 0 + 5*v*y 7]

lemma residual_zero (t l w : K) (y : Fin 8 → K) : residual t l 0 0 w y = 0 := by
  funext i
  fin_cases i <;> simp [residual]

lemma map_residual {K' : Type*} [CommRing K'] (f : K →+* K') (t l d v w : K)
    (y : Fin 8 → K) :
    f ∘ residual t l d v w y = residual (f t) (f l) (f d) (f v) (f w) (f ∘ y) := by
  funext i
  fin_cases i <;> simp [residual, map_ofNat]

end Remainder

section Transform

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private def restore (t l d u : K) (y : Fin 8 → K) : Fin 8 → K :=
  ![y 0, y 1/u, l*t^5*y 5/(u*d^2), y 2/(u*d),
    l*y 4/(u^2*d^2), y 3/(u^2*d), (y 4+y 6)/(u^2*d^2), (y 5+y 7)/(u^3*d^2)]

private def scale (t l d u : K) (x : Fin 8 → K) : Fin 8 → K :=
  ![x 0, u*x 1, d*u*x 3, d*u^2*x 5, d^2*u^2*x 4/l,
    d^2*u*x 2/(l*t^5), d^2*u^2*x 6 - d^2*u^2*x 4/l,
    d^2*u^3*x 7 - d^2*u*x 2/(l*t^5)]

variable {t l d u : K}

set_option maxHeartbeats 1500000 in
def transform (ht : t ≠ 0) (hl : l ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0) :
    (Fin 8 → K) ≃ₗ[K] (Fin 8 → K) where
  toFun := restore t l d u
  invFun := scale t l d u
  map_add' x y := by
    funext i
    fin_cases i <;> simp [restore] <;> ring
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [restore] <;> ring
  left_inv y := by
    funext i
    fin_cases i <;> simp [scale, restore] <;> field_simp <;> ring
  right_inv x := by
    funext i
    fin_cases i <;> simp [scale, restore] <;> field_simp

def scaled (D : Derivation F K K) (t l d u : K) (y : Fin 8 → K) : Fin 8 → K :=
  ((first t l + d • next t l) *ᵥ y) +
    d • (residual t l d (u*d)⁻¹ (l*t^5)⁻¹ y + (u*d)⁻¹ • (D ∘ y))

set_option maxHeartbeats 5000000 in
theorem transform_scaled (D : Derivation F K K)
    (ht : t ≠ 0) (hl : l ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0)
    (htD : D t = t) (hlD : D l = 0) (hdD : D d = 0) (huD : D u = 0)
    (y : Fin 8 → K) :
    let e := transform ht hl hd hu
    e (scaled D t l d u y) = u⁻¹ •
      ((D ∘ (e y)) + G8 (u^2*t^5) (u^2*d^3*t^3) l *ᵥ e y) := by
  change restore t l d u (scaled D t l d u y) = u⁻¹ •
      ((D ∘ restore t l d u y) + G8 (u^2*t^5) (u^2*d^3*t^3) l *ᵥ restore t l d u y)
  funext i
  fin_cases i <;>
    simp [restore, scaled, residual, first, next, G8, Matrix.vecHead, Matrix.vecTail, dotProduct,
      Fin.sum_univ_succ, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow,
      htD, hlD, hdD, huD, nsmul_eq_mul] <;> field_simp <;> ring

end Transform
end Dwork.FKM.Reduction
