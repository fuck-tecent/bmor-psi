import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledSelectorPrincipalFloor
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledPrincipalAnchorDeletions
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledPrincipalAbelBudget

/-!
# The normalized coprime principal term

Apply the degree-six sinc minorant from `AlpogeRouteRatiosSqrtDoubledSelectorPrincipalFloor`
(4c119c130) and subtract the Abel error
(`AlpogeRouteRatiosSqrtDoubledPrincipalAbelBudget`, 73a74b6a4) and the anchor/deletion loss
(`AlpogeRouteRatiosSqrtDoubledPrincipalAnchorDeletions`, 22c76bdce).
All three estimates use the same weight after collecting the powers of u.
-/

open Conjectures.Goldbach

private lemma normalize_floor {x φ I A B : ℝ} (hx : 0 < x) (hφ : 0 < φ)
    (hi : 2/5 ≤ I) (ha : |A - x^2 * I| / (x * φ) ≤ 1/1024)
    (hd : (A - B) / (x * φ) ≤ 1/16777216) :
    (2/5)*x/φ - 1/512 ≤ B/(x * φ) := by
  have h : -(A - x^2 * I) / (x * φ) ≤ 1/1024 :=
    (div_le_div_of_nonneg_right (neg_le_abs _) (by positivity)).trans ha
  have hf : (2/5) * x / φ ≤ x^2 * I / (x * φ) := by
    rw [show x^2 * I / (x * φ) = I*x/φ by field_simp]
    gcongr
  rw [neg_div, sub_div] at h
  rw [sub_div] at hd
  linarith only [hf, h, hd]

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledCoprimePrincipalLower : (by
  classical
  exact
    let w := fun u : ℝ =>
      u^64*Real.exp (84*(1-u))*(Real.sinc (2*Real.pi*(u-1)))^2
    let Λ := ArithmeticFunction.vonMangoldt
    let integralMain := (Real.pi/8)*(∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*w u)
    let count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N*((p.2 : ℝ)/N))*Λ p.1*Λ p.2*
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)
    let anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)
    let coprimeCount := fun (N : ℕ) (η : ℝ) (p : ℕ × ℕ) =>
      if N.Coprime (p.1*p.2) then count N p*anchor η p.1*anchor η p.2 else 0
    (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      ∀ η : ℝ, 0 < η → η ≤ 1/16 →
        Summable (coprimeCount N η) ∧
        (2/5 : ℝ)*(N : ℝ)/(N.totient : ℝ)-1/512 ≤
          (∑' p : ℕ × ℕ, coprimeCount N η p)/((N : ℝ)*(N.totient : ℝ))) := by
  intro w Λ integralMain count anchor coprimeCount hRH N hN η hη hη'
  have hpos : 0 < N := by omega
  have hmain : 2/5 ≤ integralMain := by
    have he : (fun u : ℝ => u^2*w u) =
        fun u : ℝ => u^66*Real.exp (84*(1-u))*Real.sinc (Real.pi*2*(u-1))^2 := by
      funext u
      dsimp only [w]
      ring
    dsimp only [integralMain]
    rw [he]
    simpa only [Nat.cast_ofNat] using AlpogeRouteRatiosSqrtDoubledSelectorPrincipalFloor
  obtain ⟨_, hs, _, hd⟩ :=
    AlpogeRouteRatiosSqrtDoubledPrincipalAnchorDeletions N hN η hη hη'
  have ha := (AlpogeRouteRatiosSqrtDoubledPrincipalAbelBudget hRH N hN).2
  exact ⟨hs, normalize_floor (by exact_mod_cast hpos)
    (by exact_mod_cast Nat.totient_pos.mpr hpos) hmain ha hd⟩
