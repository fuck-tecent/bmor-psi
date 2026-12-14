import Mathlib
import Conjectures.Goldbach.Ogp00ElliottMoving.MainTheorem
import Conjectures.Goldbach.Ogp00ElliottMoving.HarvestGlue
import Conjectures.Erdos.EpsModFiveTheta
import Conjectures.Erdos.EpsMrtShortExponential
import Conjectures.Erdos.EpsOai007WordwiseTrace
import Conjectures.Erdos.EpsOai007DeletedEnvelope
import Conjectures.Erdos.EpsOai007TruncatedSiteWeight

-- Based on OurGoldbachProofs/anon-manuscript, project 00, aeb26a667, Apache 2.0.
-- Convert the joint theorem to the moving modulus statement.
open AllScalesEPSElliott

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.Ogp00ElliottMoving : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    let m := fun (X T : ℝ) (f : ℕ → ℂ) => sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
        r = ∑ p ∈ (Finset.Icc 2 ⌊X/2⌋₊).filter Nat.Prime, (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)}
    ∃ A l : ℝ, 1000 ≤ A ∧ 0 < l ∧ ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (f g : ℕ → ℂ) (b : ℤ), 3 ≤ X → B f → B g →
    let d := m X (X^2) f
    let L := min (Real.log X ^ (1/A)) (Real.exp (d/40))
    ∀ h q : ℕ, 1 ≤ h → (h : ℝ) ≤ L^(1/100 : ℝ) → 1 ≤ q → (q : ℝ) ≤ L^(l/4) → let r := l/2
    (q : ℝ) * ‖∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)]), f n * g (n+h)‖/X ≤ C * (Real.exp (-r*d/40) + Real.log X ^ (-r/A))) := by
  classical
  intro B m
  obtain ⟨A,hA,l,hl,C,hC,H⟩ := uniform_quantitative_binary_elliott_joint
    (Community.modFiveThetaInput_of_community Conjectures.Erdos.EpsModFiveTheta)
    (Community.mrtShortExponentialInput_of_community Conjectures.Erdos.EpsMrtShortExponential)
    (Community.oai007Input_of_community Conjectures.Erdos.EpsOai007WordwiseTrace
      Conjectures.Erdos.EpsOai007DeletedEnvelope Conjectures.Erdos.EpsOai007TruncatedSiteWeight)
  refine ⟨A,l,hA,hl,C,hC,?_⟩
  intro X f g b hX hf hg d L h q hh hhL hq hqL r
  have hd : d = elliottMStar f X := by
    have hs : (Finset.Icc 2 ⌊X/2⌋₊).filter Nat.Prime = Nat.primesLE ⌊X/2⌋₊ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
      exact ⟨fun a => ⟨a.1.2,a.2⟩, fun a => ⟨⟨a.2.two_le,a.1⟩,a.2⟩⟩
    have hc : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ),
        f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p) =
        f p * star (twistedChar χ t p) := by
      intro q χ t p
      unfold twistedChar archPhase
      rw [star_mul', Complex.star_def, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul, mul_assoc]
      rw [show -Complex.I * (t : ℂ) * Real.log p =
        ((t : ℂ) * Real.log p) * -Complex.I by ring]
    dsimp only [d, m, elliottMStar, squaredDistance]
    simp only [hs, hc, Nat.lt_iff_add_one_le, zero_add]
  have hL : L = elliottScaleL A (1/40) f X := by
    unfold L elliottScaleL
    rw [hd, show elliottMStar f X / 40 = (1 / 40) * elliottMStar f X by ring]
  rw [hL] at hhL hqL
  have hhf := elliottMultiplicative_of_coprime_mul hf.1 hf.2
  have hhg := elliottMultiplicative_of_coprime_mul hg.1 hg.2
  have hbound := (H X hX f g hhf hhg h q b hh hhL hq).2 hqL
  unfold elliottProgressionSum elliottError at hbound
  rw [Finset.sum_filter, hd, show -r * elliottMStar f X / 40 =
      -(1/40) * (l/2) * elliottMStar f X by unfold r; ring, mul_div_right_comm]
  exact hbound
