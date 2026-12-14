import Mathlib
import Conjectures.Goldbach.Ogp00ElliottAll.Part14
import Conjectures.Goldbach.Ogp00ElliottAll.Part15
import Conjectures.Goldbach.Ogp00ElliottAll.Mrt56
import Conjectures.Goldbach.Ogp00ElliottAll.Trace35
import Conjectures.Erdos.EpsOai007DeletedEnvelope
import Conjectures.Erdos.EpsModFiveTheta

-- Adapted from OurGoldbachProofs/anon-manuscript project 00 at aeb26a667.
-- Apache-2.0, see the accompanying repository LICENSE.
open AllScalesEPSElliott AllScalesEPSElliott.Community

private theorem prime_sum_agrees (X : ℝ) (f : ℕ → ℂ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    squaredDistance f (twistedChar χ t) (X/2) =
      ∑ p ∈ (Finset.Icc 2 ⌊X/2⌋₊).filter Nat.Prime,
        (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ) := by
  unfold squaredDistance
  rw [Nat.primesLE_eq_filter_Icc_two]
  refine Finset.sum_congr rfl ?_
  intro p _
  have ht : star (archPhase t p) = Complex.exp (-Complex.I * t * Real.log p) := by
    unfold archPhase
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_mul]
    congr 1
    ring
  rw [twistedChar, star_mul, ht, mul_comm (Complex.exp _), ← mul_assoc]

private theorem infimum_agrees (X : ℝ) (f : ℕ → ℂ) :
    elliottMStar f X =
    sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X^2 ∧
        r = ∑ p ∈ (Finset.Icc 2 ⌊X/2⌋₊).filter Nat.Prime, (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)} := by
  unfold elliottMStar
  simp_rw [prime_sum_agrees]
  rfl

private theorem error_agrees (A r X : ℝ) (f : ℕ → ℂ) :
    elliottError A (1/40) r f X =
    Real.exp (-r * elliottMStar f X / 40) + Real.log X ^ (-r/A) := by
  unfold elliottError
  rw [show -(1/40 : ℝ) * r * elliottMStar f X = -r * elliottMStar f X / 40 by ring]

theorem Conjectures.Goldbach.Ogp00ElliottAll : (by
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
    ∀ h q : ℕ, 1 ≤ h → (h : ℝ) ≤ L^(1/100 : ℝ) → 1 ≤ q → let r := l
    ‖∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)]), f n * g (n+h)‖/X ≤ C * (Real.exp (-r*d/40) + Real.log X ^ (-r/A))) := by
  classical
  obtain ⟨A,hA,l,hl,C,hC,H⟩ := uniform_quantitative_binary_elliott_unnormalized
    (modFiveThetaInput_of_community Conjectures.Erdos.EpsModFiveTheta)
    (mrtShortExponentialInput_of_community Conjectures.Erdos.EpsMrtShortExponential)
    (oai007Input_of_community Conjectures.Erdos.EpsOai007WordwiseTrace
      Conjectures.Erdos.EpsOai007DeletedEnvelope Conjectures.Erdos.EpsOai007TruncatedSiteWeight)
  refine ⟨A,l,hA,hl,C,hC,?_⟩
  intro X f g b hX hf hg d L h q hh hL hq r
  have hd : elliottMStar f X = d := infimum_agrees X f
  have he : elliottScaleL A (1/40) f X = L := by
    unfold elliottScaleL
    rw [hd, show (1/40:ℝ) * d = d/40 by ring]
  have hs := H X hX f g (elliottMultiplicative_of_coprime_mul hf.1 hf.2)
    (elliottMultiplicative_of_coprime_mul hg.1 hg.2) h q b hh (by rw [he]; exact hL) hq
  rw [error_agrees, hd, one_div, mul_comm X⁻¹, ← div_eq_mul_inv] at hs
  rw [Finset.sum_filter]
  exact hs
