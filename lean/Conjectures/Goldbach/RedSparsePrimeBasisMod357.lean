import Conjectures.Goldbach.RedSparsePrimeBasisMod357.Seven
import Conjectures.Goldbach.RedSparsePrimeBasisMod357.GenericSeven
import Conjectures.Goldbach.RedSparsePrimeBasisMod357.Sieve

/- Source of the moduli and constant: F1Justin, section 1,
https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10099
We use a real-part square estimate for the five Fourier coefficients.
The formal definitions, counts, and proof are our own. -/
namespace Sparse
open Finset

theorem stability (B : Finset ℕ)
    (hb : ∀ p ∈ B, (p : ZMod 5) ≠ 0 ∧ (p : ZMod 7) ≠ 0)
    (L D : ℝ) (e : ZMod 5 → ZMod 7 → ℝ) (he : ∀ a b, 0 ≤ e a b)
    (hd : (∑ a, ∑ b, e a b) ≤ D)
    (hv : ∀ a b, L ≤ F B a b + e a b) :
    1728*(7*L-D) ≤ 323*(B.card:ℝ)^2 := by
  have h := five B hb (7*L-D) (mass_row B L D e he hd hv)
  obtain ⟨k,hk,hv0⟩ := choose_seven (X B 0) B.card (by positivity)
    (by push_cast; exact xzero B) (xcol B hb)
  have hc := pow_le_pow_left₀ (by positivity) hv0 2
  have hx := odd_five (fun j => X B j k) (Y B 0 k) _ (xrow B hb k)
    (fun j => (diff_bound B k j).trans (all_gap B L D e he hd hv k hk))
  linarith only [h,hc,hx]

theorem finish (x s m q : ℕ) (hs : 2*s ≤ m)
    (h : 1728*(7*((x:ℝ)/105-2)-(2*q+s)) ≤ 323*(s:ℝ)^2) :
    2304*x ≤ 1615*m^2+34560*(14+2*q)+17280*m := by
  have hs' : 2*(s:ℝ) ≤ (m:ℝ) := by exact_mod_cast hs
  have hq := pow_le_pow_left₀ (by positivity) hs' 2
  have hr : 2304*(x:ℝ) ≤ 1615*(m:ℝ)^2+34560*(14+2*(q:ℝ))+17280*m := by
    linarith only [h,hs',hq]
  exact_mod_cast hr

end Sparse

theorem Conjectures.Goldbach.RedSparsePrimeBasisMod357 : (by
  classical
  exact
    ∀ X : ℕ, 16 ≤ X → ∀ A : Finset ℕ,
      (∀ p ∈ A, p.Prime ∧ X < p ∧ p ≤ 2*X) →
      let sums := (A.product A).image (fun pq => pq.1 + pq.2)
      let exceptions := (Finset.range (4*X+1)).filter (fun N =>
        Even N ∧ 5*X ≤ 2*N ∧ 2*N ≤ 7*X ∧ N ∉ sums)
      2304 * X ≤ 1615 * A.card^2 + 34560 * (14 + 2*exceptions.card) + 17280 * A.card) := by
  intro x hx A hA sums exceptions
  obtain ⟨B,hs,hb,e,he,hd,hv⟩ := Sparse.sieve x hx A hA
  exact Sparse.finish x B.card A.card exceptions.card hs
    (Sparse.stability B hb _ _ e he hd hv)
