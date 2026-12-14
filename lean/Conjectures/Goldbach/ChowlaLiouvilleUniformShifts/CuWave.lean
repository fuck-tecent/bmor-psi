import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWt

open Finset ArithmeticFunction ChowlaMajor
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU.MA

-- Multiplicative version of ChowlaMajor.G_dyad.
def G {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (h Q M N' Z : ℕ)
    (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω t : ℝ) (β' : ℕ → ℂ) (r'' : ℕ) : ℂ :=
  ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n' ∈ Ioc N' (2 * N'),
    if (b * m * n') % Q = r'' then
      (GoldbachVaughan.jv j b : ℂ) *
        GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
        ((if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z m) *
        β' n' *
        ((b : ℂ) * (m : ℂ) * (n' : ℂ)) ^ ((t : ℂ) * Complex.I)
    else 0

def Pwr {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (h Q M N' Z : ℕ)
    (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω t : ℝ) (β' : ℕ → ℂ) : ℝ :=
  ∑ r ∈ range Q, ‖G P h Q M N' Z j q j_arc ω t β' r‖ ^ 2

def UnitPwr {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (h Q M N' Z : ℕ)
    (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω t : ℝ) (β' : ℕ → ℂ) : ℝ :=
  ∑ r ∈ (range Q).filter (fun r => r.Coprime Q), ‖G P h Q M N' Z j q j_arc ω t β' r‖ ^ 2

def BChar {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (h Q M N' Z : ℕ)
    (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω t : ℝ) (β' : ℕ → ℂ) : ℝ :=
  (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
    ‖Anorm P (∏ i : Fin k, P.V i) j q j_arc ω Q χ t‖ ^ 2 *
      ‖GoldbachQuasiRh.q2w M h Z 0 Q χ t * GoldbachQuasiRh.q30 N' β' Q χ t‖ ^ 2

end CU.MA
