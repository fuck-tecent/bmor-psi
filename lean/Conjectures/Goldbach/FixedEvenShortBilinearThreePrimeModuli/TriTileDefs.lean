import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOrig

/- TriTileDefs -/
section

/-! Multiplicative tiling to separate all prime variables at the smaller modulus.
Only boxes meeting the original region are used. -/
namespace Tri
open Finset
noncomputable section
open scoped Classical

def label (x p : ℕ) : ℕ := ⌊(L x)^100 * Real.log (p:ℝ)⌋₊
def tag (x : ℕ) {k : ℕ} (u : Fin k → ℕ) : Fin k → ℕ := fun i => label x (u i)
def tile (x : ℕ) {k : ℕ} (a b r : Fin k → ℕ) :=
  (tuples x a b).filter (fun u => tag x u = r)
def inside (x y U n m : ℕ) : Prop :=
  n ∈ Ico U (2*U) ∧ m ∈ Icc 1 (2*x) ∧ x ≤ m*n ∧ m*n < y

def active (x y U : ℕ) {i j : ℕ} (a b : Fin i → ℕ) (c d : Fin j → ℕ)
    (r : Fin i → ℕ) (s : Fin j → ℕ) : Prop :=
  ∃ u ∈ tile x a b r, ∃ v ∈ tile x c d s, inside x y U (val u) (val v)

def edge (x y U n m : ℕ) : Prop :=
  n ∈ Icc 1 (2*x) ∧ m ∈ Icc 1 (2*x) ∧ (U:ℝ)/2 ≤ n ∧ (n:ℝ) ≤ 3*U ∧
  (m:ℝ) ≤ 4*M x U ∧
  (|(n:ℝ)-U| ≤ U/(L x)^80 ∨ |(n:ℝ)-2*U| ≤ U/(L x)^80 ∨
   |(m:ℝ)*n-x| ≤ x/(L x)^80 ∨ |(m:ℝ)*n-y| ≤ x/(L x)^80)

def edgeMass (x y U q : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (2*x), ∑ m ∈ Icc 1 (2*x),
    if edge x y U n m then ‖delta x q n m‖ else 0

def rect (x q : ℕ) {i j : ℕ} (a b : Fin i → ℕ) (c d : Fin j → ℕ)
    (r : Fin i → ℕ) (s : Fin j → ℕ) : ℂ :=
  ∑ u ∈ tile x a b r, ∑ v ∈ tile x c d s, delta x q (val u) (val v)

def labels (x : ℕ) {i j : ℕ} (a b : Fin i → ℕ) (c d : Fin j → ℕ) :=
  ((tuples x a b).image (tag x)) ×ˢ ((tuples x c d).image (tag x))

def cells (x y U : ℕ) {i j : ℕ} (a b : Fin i → ℕ) (c d : Fin j → ℕ) :=
  (labels x a b c d).filter (fun z => active x y U a b c d z.1 z.2)

def allRect (x y U q : ℕ) {i j : ℕ} (a b : Fin i → ℕ) (c d : Fin j → ℕ) :=
  ∑ z ∈ cells x y U a b c d, rect x q a b c d z.1 z.2

end
end Tri

end
