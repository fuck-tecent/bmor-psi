import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchDefs.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
The two-factor cubic Birch family and its even moments.  Keeping the twist
parameter in the prime field lets us evaluate the entire sum over twists
with an integer-valued weight on affine points.
-/

noncomputable section

namespace Dwork.Birch

section
variable {K F : Type*} [Field K] [Fintype Kˣ] [Field F]

def B (ψ : AddChar K F) (a b : Kˣ) : F :=
  ∑ j : Kˣ, ψ (j : K) * ψ.hyperKloostermanSum 3 (a * j) *
    ψ.hyperKloostermanSum 3 (b * j)

def C [Fintype K] (ψ : AddChar K F) (a b : Kˣ) : F :=
  B ψ a b + 1 + (Fintype.card K : F) + (Fintype.card K : F) ^ 2

end

def BAt (p r : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) (s : (FqSubfield p 1 r)ˣ)
    {F : Type*} [Field F] (ω : F) (hω : ω ^ p = 1) : F :=
  B (canonicalAddChar p 1 r ω hω) (zmodUnitInFq p 1 r a * s ^ 3)
    (zmodUnitInFq p 1 r b * s)

def CAt (p r : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) (s : (FqSubfield p 1 r)ˣ)
    {F : Type*} [Field F] (ω : F) (hω : ω ^ p = 1) : F :=
  C (canonicalAddChar p 1 r ω hω) (zmodUnitInFq p 1 r a * s ^ 3)
    (zmodUnitInFq p 1 r b * s)

abbrev Raw (K : Type*) [Field K] := Kˣ × Kˣ × Kˣ × Kˣ × Kˣ
abbrev Atom (K : Type*) [Field K] := Raw K ⊕ Unit ⊕ K ⊕ K × K
abbrev Pt (K : Type*) [Field K] (k : ℕ) := Kˣ × (Fin (2 * k) → Atom K)

def rawPhase {K : Type*} [Field K] (a b : Kˣ) (x : Raw K) : K :=
  let (j,u,v,w,t) := x
  (j : K) + (((a * j * u⁻¹ * v⁻¹ : Kˣ) : K) + v + u) +
    (((b * j * w⁻¹ * t⁻¹ : Kˣ) : K) + t + w)

def phase {K : Type*} [Field K] (a b : Kˣ) : Atom K → K
  | .inl x => rawPhase a b x
  | .inr _ => 0

def total {K : Type*} [Field K] {k : ℕ} (a b : Kˣ) (x : Pt K k) : K :=
  ∑ i, phase (a * x.1 ^ 3) (b * x.1) (x.2 i)

def traceValue {p : ℕ} [Fact p.Prime] (t : ZMod p) : ℤ :=
  (if t = 0 then (p : ℤ) else 0) - 1

def MM (p : ℕ) [Fact p.Prime] (a b : (ZMod p)ˣ) (k r : ℕ) : ℤ :=
  if r = 0 then 0 else
    ∑ x : Pt (FqSubfield p 1 r) k,
      traceValue (fqTrace p 1 r (total (zmodUnitInFq p 1 r a) (zmodUnitInFq p 1 r b) x))

end Dwork.Birch
