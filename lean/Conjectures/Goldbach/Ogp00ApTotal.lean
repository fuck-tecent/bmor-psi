import Mathlib
import Main
import Conjectures.Goldbach.Ogp00Additive
import Conjectures.Goldbach.Ogp00ApTotal.ShiftedBigOmegaLLT

-- From OurGoldbachProofs/anon-manuscript, project 00 at aeb26a667 (Apache-2.0).
-- Adapted to the published community inputs in Ogp00Additive and the fixed AP statement.

theorem Conjectures.Goldbach.Ogp00ApTotal : (by
  classical
  exact
    ∀ (l : ℕ) (b : ℤ), 1 ≤ l →
    ∀ h : ℕ, 1 ≤ h → ∃ K N : ℝ, 0 < K ∧ ∀ X : ℝ, N ≤ X →
    let U := Real.log (Real.log X)
    let F := fun n : ℕ => (n.primeFactorsList.length : ℤ)
    ∀ m : ℤ,
    let S := (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => Int.ModEq (l : ℤ) n b ∧ F (n+h)-F n = m)
    |(l : ℝ)*S.card/X - Real.exp (-((m : ℝ)^2)/(4*U))/(2*Real.sqrt (Real.pi*U))| ≤ K/U^(5/8 : ℝ)) := by
  intro l b hl h hh
  obtain ⟨K, hK, hlim⟩ :=
    AllScalesEPSElliott.all_scales_shifted_ap_bigOmega_llt
      (AllScalesEPSElliott.Community.modFiveThetaInput_of_community
        Conjectures.Erdos.EpsModFiveTheta)
      (AllScalesEPSElliott.Community.colemanVKPrimeSumInput_of_community
        Conjectures.Erdos.EpsColemanVkPrimeSum)
      (AllScalesEPSElliott.Community.mrtShortExponentialInput_of_community
        Conjectures.Erdos.EpsMrtShortExponential)
      (AllScalesEPSElliott.Community.oai007Input_of_wordwiseTrace
        Conjectures.Erdos.EpsOai007WordwiseTrace)
      h l hh hl b
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hlim
  refine ⟨K, N, hK, ?_⟩
  intro X hX U F m S
  have he := hN X hX m
  rw [div_mul_eq_mul_div] at he
  exact he
