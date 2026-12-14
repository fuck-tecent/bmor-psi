import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.FiniteFieldModel

/-! The Laurent family obtained by expanding the two Kloosterman sums
and replacing the shifted projective coordinate by a product. -/

noncomputable section
namespace Dwork.FKM

def S {K F : Type*} [Field K] [Fintype Kˣ] [Field F]
    (ψ : AddChar K F) (a b c : K) : F :=
  ∑ x : Kˣ, ∑ y : Kˣ, ∑ z : Kˣ,
    ψ ((x : K) + (y : K) + (z : K) + a/(x : K) + b/(y : K) +
      c/((x : K)*(y : K)*(z : K)))

def SAt (p m r s : ℕ) [Fact p.Prime] (a b c : ZMod p) (t : (FqSubfield p 1 m)ˣ)
    {F : Type*} [Field F] (ω : F) (hω : ω^p = 1) : F :=
  S (canonicalAddChar p 1 m ω hω)
    (zmodInFq p 1 m a * (t : FqSubfield p 1 m)^r)
    (zmodInFq p 1 m b * (t : FqSubfield p 1 m)^s)
    (zmodInFq p 1 m c * (t : FqSubfield p 1 m)^(r+s))

end Dwork.FKM
