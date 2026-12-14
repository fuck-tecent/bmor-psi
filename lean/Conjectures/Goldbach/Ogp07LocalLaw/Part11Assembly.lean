import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent
import Conjectures.Goldbach.Ogp07LocalLaw.Part3Trim
import Conjectures.Goldbach.Ogp07LocalLaw.Part4Moments
import Conjectures.Goldbach.Ogp07LocalLaw.Part5Gaussian
import Conjectures.Goldbach.Ogp07LocalLaw.Part10Outer
import Conjectures.Goldbach.Ogp07LocalLaw.Part9Integral

open Filter OgpLaw Conjectures.Goldbach.Ogp07.Common

namespace OgpLaw
open scoped Classical

variable {k : ℕ} {P : Fin (k+1) → Polynomial ℤ}

def LocalLaw (P : Fin (k+1) → Polynomial ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (b : Fin (k+1) → Bool) (a : Fin (k+1) → ℤ),
    |(L N)^(((k : ℝ)+1)/2) *
      (((polyValid P N).filter (fun z => ∀ i, counts P b z i = a i)).card : ℝ) /
      (polyValid P N).card - Real.exp (-(∑ i, ((a i : ℝ)-L N)^2)/(2*L N)) /
      (2*Real.pi)^(((k : ℝ)+1)/2)| ≤ C/(L N)^(1/3 : ℝ)

theorem local_of_outer (h : Family P)
    (hout : ∀ᶠ N : ℕ in atTop, ∀ (b : Fin (k+1) → Bool) (t : Fin (k+1) → ℝ),
      t ∈ cube k (radius (L N)) → t ∉ cube k (window k (L N)) →
      ‖phi (polyValid P N) (counts P b) (L N) t‖ ≤ farErr k (L N)) : LocalLaw P := by
  obtain ⟨C,hC,hintegral⟩ := integrate_errors k
  refine ⟨C,hC,?_⟩
  apply eventually_atTop.1
  filter_upwards [trim h, transfer h, model_gaussian h,
    hout, hintegral]
    with N htrim htransfer hgauss houter hint
  intro b a
  refine hint (polyValid P N) (counts P b) ?_ (houter b) a
  intro t ht
  have ht₁ := htrim b t ht
  have ht₂ := htransfer t ht
  have ht₃ := hgauss t ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cf (polyValid P N) (truncSum P N t)) _).trans ?_
  refine (add_le_add ht₁ ((norm_sub_le_norm_sub_add_norm_sub _
    (cf (model P N) (truncSum P N t)) _).trans (add_le_add ht₂ ht₃))).trans ?_
  exact le_of_eq (by ring)

theorem local_distinct (h : Family P) (hg : DistinctDegCond P) : LocalLaw P :=
  local_of_outer h (outer_of_slots h fun j _ hc =>
    distinct_slot Conjectures.Goldbach.Ogp07CancellationDifferent h hg j hc)

theorem local_full (h : Family P) (hf : FullDegree P) (hg : ¬ DistinctDegCond P)
    (hs : ShortPhase) : LocalLaw P :=
  local_of_outer h (outer_of_slots h fun j _ hc => full_slot hs h hf hg j hc)


end OgpLaw
