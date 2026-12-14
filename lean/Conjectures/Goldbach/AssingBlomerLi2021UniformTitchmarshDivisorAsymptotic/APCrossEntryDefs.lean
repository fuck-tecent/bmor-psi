import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeomBase
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomExtra

/-! Filtered signed moduli and the two factors of the unfolded orbital integral.
We use the coordinate and exponential conventions of Goldbach-Proofs contributors,
task 2711, GeomDefs and GeomMod (Apache-2.0). -/
noncomputable section
open Dwork.Tau.Mean.Geom MeasureTheory Finset
open scoped Classical ComplexConjugate

namespace TDAP.Geo

def crossSet (R s H : ℕ) (A : ZMod H → Prop) (C : ℝ) : Finset ℤ :=
  (crossMods R C).filter (fun c => (s : ℤ) ∣ c ∧ A (c : ZMod H))

def K (R : ℕ) (l n c : ℤ) : ℂ :=
  ∑ d ∈ units c.natAbs, expo (((l:ℝ) * d + (n:ℝ) * ((d*R).gcdA c.natAbs : ℝ)) / c)

def profile (β₁ β₂ : Beta) (T Y : ℝ) (l n : ℤ) (z : ℝ) : ℂ :=
  ∫ u : ℝ, ∫ u' : ℝ, ∫ y : ℝ,
    β₁ (u,y) * conj (β₂ (u',y-z/(u*u'))) *
      expo (-(l:ℝ)*u'/(T*z*u) - (n:ℝ)*u/(Y*z*u'))

end TDAP.Geo
