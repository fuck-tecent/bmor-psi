import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriData

/- TriOrig -/
section

/-! The two prime coefficient arrays and the discrepancy in a progression. -/
namespace Tri
open Finset
noncomputable section

def height (x p : ℕ) : ℝ := Real.log (p:ℝ) / Real.log (x:ℝ)
def primes (a b : ℕ) : Finset ℕ := (Ico a b).filter Nat.Prime
def side (x a b : ℕ) : Finset ℕ :=
  (primes a b).filter fun p => 676/10000 ≤ height x p
def tuples (x : ℕ) {k : ℕ} (a b : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun c => side x (a c) (b c))
def val {k : ℕ} (u : Fin k → ℕ) := ∏ c, u c
def coeff (x k : ℕ) (a b : Fin k → ℕ) (z : ℕ) : ℝ :=
  ((tuples x a b).filter (fun u => val u = z)).card

def delta (x q n m : ℕ) : ℂ :=
  hit (2*x) q n m - (if (m*n).Coprime q then 1/(q.totient:ℂ) else 0)

def region (x y U : ℕ) (b c : ℕ → ℝ) (g : ℕ → ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ico U (2*U), ∑ m ∈ Icc 1 (2*x),
    if x ≤ m*n ∧ m*n < y then (b n:ℂ) * (c m:ℂ) * g n m else 0

structure SmallCoeffs (x : ℕ) (b : ℕ → ℝ) : Prop where
  bound : ∀ z ∈ Icc 1 (2*x), |b z| ≤ L x
  supp : ∀ z ∈ Icc 1 (2*x), b z ≠ 0 → rough x z

structure Window (x y : ℕ) : Prop where
  lo : x ≤ y
  hi : 2*y ≤ 3*x

def LowAt (x Q U y : ℕ) (b c : ℕ → ℝ) : Prop :=
  ∀ q ∈ qset x Q, ‖region x y U b c (delta x q)‖ ≤ (x:ℝ) / (Q * (L x)^40)

def DiffAt (x D Q U y : ℕ) (b c : ℕ → ℝ) : Prop :=
  ∀ q ∈ qset x Q, ∀ s ∈ sset x D, q.Coprime s →
    ‖region x y U b c (delta x (q*s)) - region x y U b c (row (2*x) q s)‖ ≤
      (x:ℝ) / ((Q:ℝ)*D*(L x)^35)

def JointAt (x D Q U y h : ℕ) (b c : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℕ → ℂ) : Prop :=
  ∀ (T : Finset ℕ), T ⊆ qset x Q → ∀ (w : ℕ → ℂ) (cut : ℕ → ℕ),
    (∀ q ∈ T, ‖w q‖ ≤ 1) → (∀ q ∈ T, cut q ≤ q) →
    (∀ q ∈ T, ∀ s ∈ sset x D, s < cut q → q.Coprime s) →
    ‖∑ q ∈ T, ∑ s ∈ sset x D,
      if s < cut q then w q * region x y U b c (g q s) else 0‖ ≤ (x:ℝ) / (L x)^h

end
end Tri

end
