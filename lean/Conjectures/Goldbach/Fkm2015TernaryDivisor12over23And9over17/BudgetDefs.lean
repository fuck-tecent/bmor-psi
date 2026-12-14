import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TaperedDefs

noncomputable section
namespace Dwork.FKM

def ampCost (p : ℕ) (L M T : ℝ) : ℝ :=
  (2*M*L + M)*T*Real.sqrt p +
  p*Real.sqrt (Real.sqrt p)*T*Real.sqrt (M+p) +
  p*Real.sqrt p*Real.sqrt (M*T/L) +
  Real.sqrt (Real.sqrt p)*T*(M+p)*Real.sqrt (M*L) +
  p*M*T/L

namespace OuterBudget

structure Paid (X p : ℕ) (P R T L C Z E : ℝ) (D : ℕ) (B K : ℝ) : Prop where
  hP : 1 ≤ P
  hR : 1 ≤ R
  hT : 1 ≤ T
  hM : 1 ≤ P*R
  hL : 1 ≤ L
  hC : 1 ≤ C
  hZ : 1 ≤ Z
  hE : 1 ≤ E
  hB : 1 ≤ B
  hD : 1 ≤ D
  hpC : (p:ℝ) < C
  hLT : 8*L*T < (p:ℝ)
  hML : 32*(P*R)*L < C
  hTR : T ≤ R
  hRP : R ≤ P
  hPm : P ≤ (X:ℝ)^(3064/10000:ℝ)
  hRm : R ≤ (X:ℝ)^(3064/10000:ℝ)
  hTm : T ≤ (X:ℝ)^(894/10000:ℝ)
  hMm : P*R ≤ (X:ℝ)^(5258/10000:ℝ)
  exit : 4*L^4 > 8*R
  bound : K*Z^3*B^4*E^4*ampCost p L (P*R) T ≤ (p:ℝ)^2*(X:ℝ)^(-(1/1000:ℝ))

end OuterBudget

end Dwork.FKM
