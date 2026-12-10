import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.Kernel
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity

namespace TruncatedExterior
open Complex
open scoped Classical
noncomputable section

def pt (u y : ℝ) : ℂ := ((1/2+u : ℝ) : ℂ)+(y : ℂ)*I
def multiplicity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) :=
  (analyticOrderAt χ.completedLFunction (pt 0 γ)).toNat
def parity {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := if χ (-1 : ZMod q) = 1 then 0 else 1
def mass (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (y : ℝ) : ℝ :=
  (deriv χ.LFunction (pt (5/2) y) / χ.LFunction (pt (5/2) y)).re +
  Real.log ((q:ℝ)/Real.pi)/2 + (digamma ((pt (5/2) y + parity χ)/2)).re/2

theorem restricted_zero_bound
    (grh : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2)
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (R a y : ℝ) (ha : 0 < a) (hab : a ≤ 5/2) :
    ‖∑' t : ℝ, if χ.completedLFunction (pt 0 t) = 0 ∧ |t| ≤ R then
      (multiplicity χ t : ℂ)*((pt a y-pt 0 t)⁻¹-(pt (5/2) y-pt 0 t)⁻¹) else 0‖
      ≤ ((5/2)/a-1)*mass q χ y := by
  obtain ⟨_,_,hs,he⟩ := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    grh q hq χ hp (5/2) y (by norm_num)
  let keep := {t : ℝ | χ.completedLFunction (pt 0 t) = 0 ∧ |t| ≤ R}
  have hk := restricted_kernel_sum (multiplicity χ) keep a (5/2) y ha hab hs
  have hpt (v t : ℝ) : pt v y - pt 0 t = (v:ℂ) + ((y-t:ℝ):ℂ)*I := by
    unfold pt; push_cast; ring
  change (∑' t, (multiplicity χ t : ℝ) * (5/2) / ((5/2)^2 + (y-t)^2)) = mass q χ y at he
  rw [← he]
  simpa only [hpt,keep,Set.mem_setOf_eq] using hk
end
end TruncatedExterior
