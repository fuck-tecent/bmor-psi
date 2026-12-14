import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriData
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriStripe
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOne
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriPrime
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriZero
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriSquare
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFront

/- TriFirstDefs -/
section

/-! The diagonal and ordered non-diagonal inputs to the first dispersion. -/
namespace Tri
open Finset

def DiagAt (x D Q U : ℕ) : Prop :=
  ∀ {R : ℝ}, ValidR x U R → ∀ {T S N : Finset ℕ},
  T ⊆ qset x Q → S ⊆ sset x D → N ⊆ Ico U (2*U) →
  ∀ (a : ℕ → ℂ), (∀ s ∈ S, ‖a s‖ ≤ 1) →
  (∑ q ∈ T, ∑ n ∈ N, ‖pair x q S a n n R‖) ≤ budget x Q U / (L x)^1000

def OffAt (x D Q U : ℕ) : Prop :=
  ∀ {R : ℝ}, ValidR x U R → ∀ {T S N : Finset ℕ},
  T ⊆ qset x Q → S ⊆ sset x D → N ⊆ Ico U (2*U) →
  (∀ n ∈ N, rough x n) →
  ∀ (a : ℕ → ℂ), (∀ s ∈ S, ‖a s‖ ≤ 1) →
  (∑ q ∈ T, ∑ n ∈ N, ∑ y ∈ N.filter (fun y => y < n ∧ Nat.ModEq q n y),
    ‖pair x q S a n y R‖) ≤ budget x Q U / (L x)^120

end Tri

end

/- TriRowDefs -/
section

/-! Decompose the off-diagonal according to the positive shift f and
the common factor p of n and n - q f. -/
namespace Tri
open Finset
noncomputable section

def extra (x f : ℕ) := f.gcd ((2*x)^f)
def badPart (x f p : ℕ) := if p = 1 then extra x f else 1
def shiftPart (x f p : ℕ) := f / p / badPart x f p

def ringRow (x q t n y : ℕ) (R : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) : ℂ :=
  ∑ s ∈ S.erase t, a s * corr x q s t n y R

open scoped Classical in
def rowSet (x Q U f t : ℕ) : Finset (ℕ × ℕ) :=
  (qset x Q ×ˢ Ico U (2*U)).filter fun z =>
    let y := z.2-z.1*f
    U ≤ y ∧ rough x z.2 ∧ rough x y ∧ z.2.Coprime z.1 ∧ y.Coprime (z.1*t)

structure Ready (x D Q U f t q n p : ℕ) : Prop where
  cl : Cluster x D Q U (badPart x f p) p t (shiftPart x f p)
  mem : (q,n) ∈ rowSet x Q U f t
  stripe_mem : (q,n/p) ∈ stripe Q U p t (shiftPart x f p)
  dn : n = p*(n/p)
  dy : n-q*f = p*((n-q*f)/p)
  df : f = p*(badPart x f p * shiftPart x f p)
  cv : p.Coprime (n/p*t)
  cw : ((n-q*f)/p).Coprime (n/p*t)

def RowAt (x D Q U f t : ℕ) : Prop :=
  ∀ {R : ℝ}, ValidR x U R → ∀ {S : Finset ℕ}, S ⊆ sset x D →
  ∀ (a : ℕ → ℂ), (∀ s ∈ S, ‖a s‖ ≤ 1) →
  (∑ z ∈ rowSet x Q U f t, ‖ringRow x z.1 t z.2 (z.2-z.1*f) R S a‖) ≤
    (M x U * U / D) * ((extra x f:ℝ) + 1) / (L x)^145

def ExtraAt (x : ℕ) : Prop :=
  ∀ N : ℕ, N ≤ x → (∑ f ∈ Icc 1 N, ((extra x f:ℝ) + 1)) ≤ (N:ℝ)*(L x)^5

def FrontAll (x D Q U : ℕ) : Prop :=
  ∀ {E p t j : ℕ}, Cluster x D Q U E p t j → FrontAt x D Q U E p t j

def RowAll (x D Q U : ℕ) : Prop :=
  ∀ {f t : ℕ}, 0 < f → (f:ℝ) ≤ F Q U → t ∈ sset x D → RowAt x D Q U f t

end
end Tri

end

/- TriFrontAll -/
section

/-! All common factors, including one, satisfy the required first moment. -/
namespace Tri
open Filter

theorem front_all : ∀ᶠ x : ℕ in atTop, ∀ {D Q U : ℕ}, FrontAll x D Q U := by
  filter_upwards [fiber_one, fiber_prime, fiber_zero, square_at, front_at] with x h1 hp h0 hs hf
  intro D Q U E p t j hc
  apply hf hc
  apply hs hc (h0 hc)
  by_cases h : p = 1
  · exact h1 hc h
  · exact hp hc h

end Tri

end
