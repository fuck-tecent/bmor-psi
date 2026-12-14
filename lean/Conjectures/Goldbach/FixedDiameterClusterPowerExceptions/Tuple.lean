import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.GeometricDefs
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Poly

/-! A squarefree tuple, its Ramanujan monomial and the coefficients
obtained by specializing one coordinate at a large prime. -/

namespace FixedCluster
open Finset
noncomputable section

variable {K : ℕ}

def tprod (d : Fin K → ℕ) : ℕ := ∏ i, d i

def tdom (W R K : ℕ) : Finset (Fin K → ℕ) :=
  (Fintype.piFinset fun _ : Fin K => gDomain W R).filter
    (fun d => Squarefree (tprod d) ∧ tprod d ≤ R)

def tmon (h : Fin K → ℤ) (d : Fin K → ℕ) (t : ℤ) : ℝ :=
  ∏ i, mon (d i) (fun _ => h i) t

def y (g : ℕ → ℝ) (d : Fin K → ℕ) : ℝ := ∏ i, g (d i)

def yj (W R : ℕ) (g : ℕ → ℝ) (j : Fin K) (d : Fin K → ℕ) : ℝ :=
  if d j = 1 then
    ∑ a ∈ gDomain W R,
      if Function.update d j a ∈ tdom W R K then
        y g (Function.update d j a) / (a.totient : ℝ)
      else 0
  else 0

def sieveP (W R : ℕ) (f : (Fin K → ℕ) → ℝ) (h : Fin K → ℤ) (t : ℤ) : ℝ :=
  ∑ d ∈ tdom W R K, f d * tmon h d t

def sieveA (W R : ℕ) (f : (Fin K → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ tdom W R K, (f d)^2 / ((tprod d).totient : ℝ)

def nu (W R : ℕ) (f : (Fin K → ℕ) → ℝ) (h : Fin K → ℤ) (t : ℤ) : ℝ :=
  (sieveP W R f h t)^2 / sieveA W R f

theorem sieveA_nonneg (W R : ℕ) (f : (Fin K → ℕ) → ℝ) : 0 ≤ sieveA W R f :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem nu_nonneg (W R : ℕ) (f : (Fin K → ℕ) → ℝ) (h : Fin K → ℤ) (t : ℤ) :
    0 ≤ nu W R f h t :=
  div_nonneg (sq_nonneg _) (sieveA_nonneg W R f)

end
end FixedCluster
