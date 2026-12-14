import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LiuCore

/-! Adapted from the Goldbach-Proofs contributors’ #2753,
BlueLinnikSubpowerTripleVariance.AliasReduction (Apache-2.0).
The two-sided walk and the local characters used by its Fourier expansion.
-/

noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators ComplexConjugate
open Classical

def walk {q : ℕ} [NeZero q] (h a b : ℕ) (F : ZMod q → ℝ) (x : ZMod q) : ℝ :=
  𝔼 u : Fin a → Fin h, 𝔼 v : Fin b → Fin h,
    F (x + (∑ i, (2 : ZMod q)^(u i).val) - (∑ i, (2 : ZMod q)^(v i).val))

def baseWeight (q : ℕ) [NeZero q] (x : ZMod q) : ℝ :=
  if IsUnit x then (q:ℝ)/(q.totient:ℝ) else 0

def orbitChar (d q a : ℕ) (t : Fin d) : ℂ :=
  phase ((2:ℝ)^t.val * ((a:ℝ)/q))

def kernelCoeff (q a r : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q:ℂ) / (q.totient:ℂ)) * phase ((r:ℝ)*((a:ℝ)/q))

def aliasD (Q : ℕ) [NeZero Q] (d j r : ℕ) : ℝ :=
  walk d j j (baseWeight Q) r

end GBLin.Alias
