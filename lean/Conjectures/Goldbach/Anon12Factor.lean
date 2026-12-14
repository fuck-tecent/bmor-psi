import Mathlib
import Main
import Conjectures.Goldbach.Ogp12SieveShift.SsInput
import Conjectures.Goldbach.Ogp12SieveShift.SsARay
import Conjectures.Goldbach.Anon12Factor.AfCombine
import Conjectures.Goldbach.Anon12Factor.AfAFixed
import Conjectures.Goldbach.Anon12Factor.AfSSmall
import Conjectures.Goldbach.Anon12Factor.AfPSplit

/- Corollary 3 of OurGoldbachProofs/fouvry-iwaniec-bv-and-artin at
c2efbcab, Section 7.3. The shifted logarithm is split over small prime
divisors, prime powers, and a middle range bounded by the Gaussian sieve.
The strict inequality in the exponent allows all cutoffs to be chosen
before the limit in X. Uses and adapts Ogp12SieveShift, Apache-2.0. -/

namespace Conjectures.Goldbach.Anon12Factor_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

lemma afFinal (h : SsVolume) (hbv : SsBV) (hray : SsRay) (a : ℕ) (c : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hu : c < 1/2 - (3/8)*Real.exp (-7/8)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in atTop,
      d * (afS X).card ≤ ((afS X).filter (afGood a c)).card := by
  obtain ⟨η,b,ε,hη,hη',hηb,hcb,hb,he,he',hm⟩ := afChoose hu
  obtain ⟨δ,hd,hd',hf⟩ := afFixed h hray a ha he
  exact ⟨ε,he,afCombine h hbv a ha hc hη hηb hcb hb he he' hm hd hd' hf
    (afHigher h hbv a ha he) (afSmall h hbv a ha hη hη' he)⟩

end
end Conjectures.Goldbach.Anon12Factor_aux

open Conjectures.Goldbach.Anon12Factor_aux Conjectures.Goldbach.Ogp12SieveShift_aux

theorem Conjectures.Goldbach.Anon12Factor : (by
  classical
  exact
    let F := fun p : ℕ => Nat.Prime p ∧ ∃ l m : ℕ, Nat.Prime l ∧ p = l^2+m^2
    ∀ (a : ℕ) (c : ℝ), 0 < a → 0 < c → c < 1/2 - (3/8)*Real.exp (-7/8) →
    ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let S := (Finset.Icc 1 X).filter F
    d * S.card ≤ ((S.filter (fun p => ∃ q ∈ (p+a).primeFactors, (p : ℝ)^c < q)).card : ℝ)) := by
  classical
  intro F a c ha hc hu
  obtain ⟨d,hd,h⟩ := afFinal ssVolume ssBV ss_ray a c ha hc hu
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨d,hd,N,?_⟩
  intro X hX
  have h' := hN X hX
  rw [afS_eq] at h'
  refine h'.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro p hp
  obtain ⟨hs,hw⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨?_,hw⟩
  obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hi,hf⟩
