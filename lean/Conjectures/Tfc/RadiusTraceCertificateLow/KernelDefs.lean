import Conjectures.Tfc.RadiusRationalBoxCheckerSound

namespace LowKernel
open CertBox

def piL : ℚ := 314159265358/100000000000
def piH : ℚ := 31415926536/10000000000
def ratio (x b : ℚ) := (b+x)/(b-x)
def normArg (x b : ℚ) (i : ℕ) := ratio x b / 2^i
def lo (r : ℚ) (i : ℕ) := series r+(i : ℚ)*series 2
def hi (r : ℚ) (i : ℕ) := series r+error r+(i : ℚ)*(series 2+error 2)
def gl (a b : ℚ) (i : ℕ) :=
  if a=0 then 1/(piH*b^2) else lo (normArg a b i) i/(2*piH*a*b)
def gh (c : ℚ) (j : ℕ) := hi (normArg c 1 j) j/(2*piL*c*1)
def check (a c bM L H kl kh : ℚ) (i j : ℕ) : Bool :=
  decide (1 ≤ normArg a bM i ∧ 1 ≤ normArg c 1 j ∧
    kl ≤ L*gl a bM i ∧ H*gh c j ≤ kh)
end LowKernel
