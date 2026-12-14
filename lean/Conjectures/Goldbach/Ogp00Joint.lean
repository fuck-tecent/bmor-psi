import Mathlib
import Main
import Conjectures.Goldbach.Ogp00Additive
import Conjectures.Goldbach.Ogp00Joint.Joint2DPrefixLLT

-- Based on OurGoldbachProofs/anon-manuscript, project 00, revision aeb26a667.
-- Apache-2.0. Joint2DPrefixLLT specialized to the two Boolean count modes.

open AllScalesEPSElliott

theorem Conjectures.Goldbach.Ogp00Joint : (by
  classical
  exact
    ∀ i j : Bool, ∃ K N : ℝ, 0 < K ∧ ∀ X : ℝ, N ≤ X → ∀ a b : ℤ,
    let U := Real.log (Real.log X)
    let F := fun (v : Bool) (n : ℕ) => ((if v then n.primeFactors.card else n.primeFactorsList.length) : ℤ)
    let S := (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => F i n = a ∧ F j (n+1) = b)
    |(S.card : ℝ)/X - Real.exp (-(((a : ℝ)-U)^2+((b : ℝ)-U)^2)/(2*U))/(2*Real.pi*U)| ≤ K/U^(9/8 : ℝ)) := by
  classical
  intro i j
  let mode : Bool → PrimeCountMode := fun v => if v then .distinct else .total
  obtain ⟨K, hK, hlim⟩ := AllScalesEPSElliott.all_scales_2d_joint_llt
      (AllScalesEPSElliott.Community.modFiveThetaInput_of_community
        Conjectures.Erdos.EpsModFiveTheta)
      (AllScalesEPSElliott.Community.colemanVKPrimeSumInput_of_community
        Conjectures.Erdos.EpsColemanVkPrimeSum)
      (AllScalesEPSElliott.Community.mrtShortExponentialInput_of_community
        Conjectures.Erdos.EpsMrtShortExponential)
      (AllScalesEPSElliott.Community.oai007Input_of_wordwiseTrace
        Conjectures.Erdos.EpsOai007WordwiseTrace)
      (mode i) (mode j)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hlim
  refine ⟨K, max N (Real.exp 2), hK, ?_⟩
  intro X hX a b U F S
  have hU : 0 < Real.log (Real.log X) := by
    have h := Real.log_le_log (Real.exp_pos 2) ((le_max_right _ _).trans hX)
    rw [Real.log_exp] at h
    exact Real.log_pos (by linarith)
  have hF (v : Bool) (n : ℕ) : (primeCountVal (mode v) n : ℤ) = F v n := by
    cases v <;> rfl
  have hs : countJointPrimeCount (mode i) (mode j) X a b = S.card := by
    unfold countJointPrimeCount S
    congr 1
    ext n
    simp only [Finset.mem_filter, hF]
  have h := hN X ((le_max_left _ _).trans hX) a b
  rw [hs, gaussian2D_eq_exp_div hU] at h
  exact h
