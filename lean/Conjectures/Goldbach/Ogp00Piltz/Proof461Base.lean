import Mathlib
import Main
import Conjectures.Goldbach.Ogp00Additive
import Conjectures.Goldbach.Ogp00Piltz.ShiftedPiltzDivisorEPS

open AllScalesEPSElliott Finset Filter
noncomputable section
namespace CL461
open scoped Classical
abbrev AC (l h : ℕ) := (badPrimes l h → ℕ) × (badPrimes l h → ℕ)
def period (l m : ℕ) := l*(Nat.factorial m)^m
def norm (m n : ℕ) := ∀ p : ℕ, p.Prime → p ≤ m → ¬ p^m ∣ n
def ok (l : ℕ) (b : ℤ) (n : ℕ) := Int.ModEq (l:ℤ) n b
def pat (l h n : ℕ) : AC l h := (fun p => n.factorization p.val, fun p => (n+h).factorization p.val)
def block (l h m : ℕ) (b : ℤ) : Finset ℕ :=
  (Icc 1 (period l m)).filter (fun n => ok l b n ∧ norm m n ∧ norm m (n+h))
def raw (k m n : ℕ) := ∏ p ∈ (Icc 2 m).filter Nat.Prime,
  Nat.choose ((if p^m ∣ n then m else n.factorization p) + k - 1) (k - 1)
def core (k z : ℕ) := z / k^(padicValNat k z)
def emp (N l h m : ℕ) (b : ℤ) (a : AC l h) (j : ℕ × ℕ) : Finset ℕ :=
  (Ico N (2*N)).filter (fun n => ok l b n ∧ pat l h n = a ∧ shiftedSmoothPair m l h n = j)
def cell (l h m : ℕ) (b : ℤ) (a : AC l h) (j : ℕ × ℕ) : Finset ℕ :=
  (block l h m b).filter (fun n => pat l h n = a ∧ shiftedSmoothPair m l h n = j)
end CL461
end
