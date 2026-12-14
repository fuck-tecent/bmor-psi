import Conjectures.Goldbach.Ogp00Additive.SignPatternsAndModQ
import Conjectures.Goldbach.Ogp00Additive.Oai007CutAndSiteBridge
import Conjectures.Erdos.EpsMrtShortExponential
import Conjectures.Erdos.EpsOai007WordwiseTrace
import Conjectures.Erdos.EpsModFiveTheta
import Conjectures.Erdos.EpsColemanVkPrimeSum

-- Based on OurGoldbachProofs/anon-manuscript, project 00, revision aeb26a667.
-- Apache-2.0. Adapted to the two interval choices and the community inputs.

theorem Conjectures.Goldbach.Ogp00Additive : (by
  classical
  exact
    ∀ (q r : ℕ) (s t : ℤ) (w : ℝ), 2 ≤ q → 2 ≤ r → Nat.Coprime s.natAbs q → Nat.Coprime t.natAbs r →
    let ok := fun (F : ℕ → ℤ) (m : ℕ) (z : ℤ) =>
      (∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y → F (x*y) = F x + F y) ∧
      ∀ p : ℕ, Nat.Prime p → w < p → Int.ModEq (m : ℤ) (F p) z
    ∃ a d u c B N : ℝ, 0 < a ∧ 0 < d ∧ 0 < u ∧ 0 < c ∧ 0 < B ∧ ∀ X : ℝ, N ≤ X →
    let L := Real.log X
    ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ L^a → 1 ≤ l → (l : ℝ) ≤ L^d →
    ∀ A Y : ℝ, ((A = 1 ∧ Y = X) ∨ (A = X ∧ X*L^(-u) ≤ Y ∧ Y ≤ X)) →
    let S := (Finset.Icc ⌈A⌉₊ ⌊if A = 1 then X else X+Y⌋₊).filter (fun n : ℕ => Int.ModEq (l : ℤ) n b)
    ∀ (F G : ℕ → ℤ) (i j : ℤ), ok F q s → ok G r t →
    let T := S.filter (fun n => Int.ModEq (q : ℤ) (F n) i ∧ Int.ModEq (r : ℤ) (G (n+h)) j)
    |(l : ℝ)*T.card/Y - 1/((q : ℝ)*r)| ≤ B*L^(-c)) := by
  intro q r s t w hq hr hs ht ok
  obtain ⟨a, ha, d, hd, u, hu, c, hc, B, hB, hlim⟩ :=
    AllScalesEPSElliott.all_scales_joint_mod_q_equidistribution
      (AllScalesEPSElliott.Community.modFiveThetaInput_of_community
        Conjectures.Erdos.EpsModFiveTheta)
      (AllScalesEPSElliott.Community.colemanVKPrimeSumInput_of_community
        Conjectures.Erdos.EpsColemanVkPrimeSum)
      (AllScalesEPSElliott.Community.mrtShortExponentialInput_of_community
        Conjectures.Erdos.EpsMrtShortExponential)
      (AllScalesEPSElliott.Community.oai007Input_of_wordwiseTrace
        Conjectures.Erdos.EpsOai007WordwiseTrace)
      q r hq hr w s t hs ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hlim
  refine ⟨a, d, u, c, B, max N 2, ha, hd, hu, hc, hB, ?_⟩
  intro X hX L h l b hh hha hl hld A Y hI S F G i j hF hG T
  have hadd : ∀ (K : ℕ → ℤ) (m : ℕ) (z : ℤ), ok K m z →
      AllScalesEPSElliott.IsAdditiveInt K := by
    intro K m z hK
    refine ⟨?_, hK.1⟩
    have he := hK.1 1 1 one_pos one_pos (by decide)
    rw [one_mul] at he
    omega
  have hx : X ≠ 1 := by linarith [le_trans (le_max_right N (2 : ℝ)) hX]
  have hbound := hN X ((le_max_left _ _).trans hX) F G (hadd F q s hF) (hadd G r t hG)
    hF.2 hG.2 i j h l b hh hha hl hld
  dsimp only [T, S, L]
  rw [Finset.filter_filter, mul_div_right_comm]
  rcases hI with ⟨rfl, rfl⟩ | ⟨rfl, hlow, hhigh⟩
  · rw [if_pos rfl, Nat.ceil_one]
    exact hbound.1
  · rw [if_neg hx]
    exact hbound.2 Y hlow hhigh
