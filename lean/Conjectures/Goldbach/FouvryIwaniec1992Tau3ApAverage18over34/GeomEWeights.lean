import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.EnergyDefs
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomMod

/-! Coefficients formed by differencing the two copies of the short sum. -/
noncomputable section
open MeasureTheory Finset ComplexConjugate
namespace Dwork.Tau.Mean.Geom

def shifted (a : ℤ) (c d U H : ℕ) (α : ℕ → ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ h ∈ Icc 1 H, ∑ x ∈ Recip.units c (U/2) U,
    α h x * wave a c d h x * expo (-(a:ℝ)*h*t/x)

def pairs (U H : ℕ) : Finset (ℕ × ℕ) := (Icc 1 H) ×ˢ (Ioc (U / 2) U)

def freq (a : ℤ) (p q : ℕ × ℕ) : ℤ :=
  a * ((p.1:ℤ) * q.2 - (q.1:ℤ) * p.2)

def rows (U : ℕ) : Finset ℕ := (Icc 1 (U^2)).filter (fun r => U^2 ≤ 4*r)

def ns (a : ℤ) (U H : ℕ) : Finset ℤ :=
  (Icc (-(a.natAbs * U * H : ℕ) : ℤ) ((a.natAbs * U * H : ℕ) : ℤ)).erase 0

def fibre (a : ℤ) (U H r : ℕ) (n : ℤ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((pairs U H) ×ˢ (pairs U H)).filter (fun z =>
    z.1.2 * z.2.2 = r ∧ freq a z.1 z.2 = n)

def cSum (a : ℤ) (U H : ℕ) (α : ℕ → ℕ → ℂ) (r : ℕ) (n : ℤ) : ℂ :=
  ∑ z ∈ fibre a U H r n, α z.1.1 z.1.2 * conj (α z.2.1 z.2.2)

end Dwork.Tau.Mean.Geom
