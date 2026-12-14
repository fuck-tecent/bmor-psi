import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixSum

/-! A row covers one interval of possible least labels. Its list of interior
endpoints divides the interval from its left endpoint to the upper cutoff. -/

namespace Wang2.Tail.Six

def mkBins (a : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(a,161820)]
  | b :: bs => (a,b) :: mkBins b bs

def validBins (a : ℕ) : List ℕ → Bool
  | [] => decide (a ≤ 161820)
  | b :: bs => decide (a ≤ b) && validBins b bs

def validRows (a : ℕ) : List (ℕ × ℕ × List ℕ) → Bool
  | [] => a == 72510
  | (l,h,bs) :: rs => (a == l) && decide (l ≤ h) && decide (h ≤ 72510) &&
      validBins l bs && validRows h rs

def rowCost (C : ℕ → ℕ → List (ℕ × ℕ) → ℕ) : ℕ × ℕ × List ℕ → ℕ
  | (a,b,ls) => rate a b * sumNat 4 (mkBins a ls) (fun xs => factorZ a b (C a b xs))

end Wang2.Tail.Six
