import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomMixed

/-! Moduli and orbital weights for the two-cusp large sieve. -/
noncomputable section
open MeasureTheory Finset ComplexConjugate
namespace Dwork.Tau.Mean.Geom

def mods (T : ℝ) (r : ℕ) : Finset ℤ :=
  (Finset.Icc (-⌊200000*T⌋₊:ℤ) ⌊200000*T⌋₊).filter
    (fun c => c ≠ 0 ∧ (r:ℤ) ∣ c)

def off (M T : ℝ) (r : ℕ) (β₁ β₂ : Beta) : ℂ :=
  ∑ c ∈ mods T r, (((M/|(c:ℝ)|)* lam M c : ℝ) : ℂ) * J β₁ β₂ (c/T)

def crossMods (r : ℕ) (C : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌊200000*C⌋₊:ℤ) ⌊200000*C⌋₊).filter
    (fun c => c ≠ 0 ∧ r.Coprime c.natAbs)

def β₀ (t : ℝ × ℝ) : ℂ :=
  if 1 / 8 ≤ t.1 ∧ t.1 ≤ 8 ∧ |t.2| ≤ 1000 then 1 else 0

def crossX (r : ℕ) (C : ℝ) (c : ℤ) (d : ℕ) (u u' : ℝ) : ℝ :=
  -((d*r).gcdA c.natAbs:ℝ)/(c:ℝ)+C*u'/((c:ℝ)*r*u)

def crossY (C : ℝ) (c : ℤ) (d : ℕ) (u u' : ℝ) : ℝ :=
  (d:ℝ)/(c:ℝ)-u/((c:ℝ)*C*u')

def crossed (r : ℕ) (C : ℝ) (β₁ β₂ : Beta) (φ₁ φ₂ : ℝ → ℂ) : ℂ :=
  ∑ c ∈ crossMods r C, ∑ d ∈ units c.natAbs,
    ((C / |(c:ℝ)|:ℝ):ℂ) * mixed β₁ β₂ φ₁ φ₂ ((c:ℝ)/C) (crossX r C c d) (crossY C c d)

def expo (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x:ℂ))

def trig (s : Finset ℤ) (b : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ s, b n * expo (- (n:ℝ) * x)

def mainCross (r : ℕ) (C M : ℝ) (φ : ℝ → ℂ) : ℂ :=
  ∑ c ∈ crossMods r C, ∑ d ∈ units c.natAbs,
    ((C / |(c:ℝ)|:ℝ):ℂ) * mixed β₀ β₀ φ (fun _ => (g M ((d:ℝ)/c) : ℂ))
      ((c:ℝ)/C) (crossX r C c d) (crossY C c d)

end Dwork.Tau.Mean.Geom
