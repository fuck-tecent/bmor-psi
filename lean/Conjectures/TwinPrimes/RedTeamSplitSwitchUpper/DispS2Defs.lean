import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispConductors
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwoDefs
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.EOneSmooth

open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

def dispLow (I : Finset ℕ) (L d m : ℕ) : ℂ :=
  if hd : d = 0 then 0
  else
    letI : NeZero d := ⟨hd⟩
    lowRow I L d m

def proj (I : Finset ℕ) (L q i : ℕ) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    classPartial I (· ≤ L) (i : ZMod q)

lemma dispLow_eq (I : Finset ℕ) (L d m : ℕ) [NeZero d] :
    dispLow I L d m = lowRow I L d m := by
  rw [dispLow,dite_eq_right (NeZero.ne d)]

lemma proj_eq (I : Finset ℕ) (L q i : ℕ) [NeZero q] :
    proj I L q i = classPartial I (· ≤ L) (i : ZMod q) := by
  rw [proj,dite_eq_right (NeZero.ne q)]

def s2Coeff (I : Finset ℕ) (L q s i : ℕ) : ℂ :=
  ((q.totient : ℂ) / ((q*s).totient : ℂ)) * conj (proj I L q i)

def mixedTwo (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ m ∈ Icc 1 (3*M), bumpC ((m : ℝ)/M) *
      ((∑ r ∈ T, β r * countRow I (q*r) m) *
        conj (∑ s ∈ T, β s * dispLow I L (q*s) m))

def zeroTwo (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) *
      ((M : ℂ) / (q*r) * bumpHat 0 * ((q.totient : ℂ) / ((q*s).totient : ℂ)) *
        ∑ i ∈ I, conj (proj I L q i))

def fixedZero2 (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then
      β r * conj (β s) *
        ((M : ℂ) / (q*r*s) * bumpHat 0 * ∑ i ∈ I, conj (proj I L q i))
      else 0

end
end TwinSwitch.Disp
