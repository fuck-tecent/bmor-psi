import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpSignalDefs

noncomputable section
namespace Dwork.FKM

def ampH (p : ℕ) (C L T : ℝ) (D : ℕ) : ℝ :=
  10^6 * Real.sqrt p * C * L * T * p * C * (1 + Real.log D)

def ampL1 (G : ℝ) (p : ℕ) (C L M T : ℝ) (D : ℕ) : ℝ :=
  Real.sqrt (10^20 * G * (1 + Real.log ((p:ℝ)*(2*C)^2 + D))^3 *
    ((p:ℝ)*Real.sqrt p * C * (L*T)^2 * (p*C) * (M+p) +
     (p:ℝ)^2 * C * (L*T) * (p*C) * M))

def ampL2 (G : ℝ) (p : ℕ) (C L M T : ℝ) (D : ℕ) : ℝ :=
  Real.sqrt (10^20 * G * (1 + Real.log ((p:ℝ)*(2*C)^2 + D))^3 *
    ((p:ℝ)^2 * Real.sqrt p * C^4 * (L*T)^2 * (M+p)^2))

end Dwork.FKM
