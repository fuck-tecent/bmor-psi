import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledCoprimePrincipalLower
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtStretchedAnchorMassToPrimes

/-!
# Large prime summands from the fixed residual estimate

Use the doubled coprime projection (698022edb), its principal lower
bound (a19bc74a8) and the stretched anchor mass criterion (745cb2e1f).  The Riemann hypothesis
and the lower bound on the signed residual remain hypotheses.
-/

open Conjectures.Goldbach

private lemma even_totient_bound (n : ℕ) (he : Even n) : 2 * n.totient ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨m, rfl⟩ := he.two_dvd
    rcases Nat.even_or_odd m with hm | hm
    · rw [Nat.totient_two_mul_of_even hm]
      exact Nat.mul_le_mul_left 2 (ih m (by omega) hm)
    · rw [Nat.totient_two_mul_of_odd hm]
      exact Nat.mul_le_mul_left 2 (Nat.totient_le m)

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledResidualParityToPrimes : (by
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
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let P0 := fun (N : ℕ) (η : ℝ) =>
      (∑' p : ℕ × ℕ, coprimeCount N η p)/((N : ℝ)*(N.totient : ℝ))
    let coeff := fun (N j n : ℕ) (η : ℝ) =>
      if N.Coprime n then
        Λ n/Real.sqrt (n : ℝ)*anchor η n*((n : ℝ)/(N : ℝ))^(j+1)*
          Real.exp (-84*(n : ℝ)/(N : ℝ))
      else 0
    let F := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η θ : ℝ) =>
      ∑' n : ℕ, (coeff N j n η : ℂ)*χ (n : ZMod q)*
        Complex.exp (((2*Real.pi*θ*(n : ℝ)/(N : ℝ) : ℝ) : ℂ)*Complex.I)
    let spectrum := fun (q N : ℕ) [NeZero q] (η : ℝ) =>
      ∫ θ : ℝ in Set.Icc (-2 : ℝ) 2,
        ((1-|θ|/2)/2)*(Complex.exp (-((2*Real.pi*θ : ℝ) : ℂ)*Complex.I)*
          (∑ χ ∈ prim q, χ (-1 : ZMod q)*∑ j ∈ Finset.range 65,
            (Nat.choose 64 j : ℂ)*F q N j χ η θ*star (F q N (64-j) χ η (-θ)))).re
    let remaining := fun (N : ℕ) (η : ℝ) =>
      Real.exp 84/(N.totient : ℝ)*(∑ q ∈ (N/2).divisors.filter (fun q => 2 ≤ q),
        if hq : q = 0 then 0 else @spectrum q N ⟨hq⟩ η)
    let mass := fun (N : ℕ) (η : ℝ) =>
      ∑ n ∈ Finset.range (N+1),
        if N.Coprime n then
          Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2*
            Λ n*Λ (N-n)*anchor η n*anchor η (N-n)
        else 0
    (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
    ∀ (N : ℕ), 4000000000000000000 ≤ N → Even N →
      ∀ η : ℝ, 0 < η → η ≤ 1/16 →
        -(3/4 : ℝ) ≤ remaining N η →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N ∧
          (N : ℝ)^(3/5 : ℝ) < (p : ℝ) ∧ (N : ℝ)^(3/5 : ℝ) < (q : ℝ)) := by
  intro w Λ integralMain count anchor coprimeCount prim P0 coeff F spectrum remaining mass
    hRH N hN hEven η hη hη' hres
  have hpos : 0 < N := by omega
  have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hpos
  have hratio : (2 : ℝ) ≤ (N : ℝ)/N.totient := by
    rw [le_div_iff₀ hφ]
    exact_mod_cast even_totient_bound N hEven
  have hdiv : N/2 ∣ N := Nat.div_dvd_of_dvd hEven.two_dvd
  have hsmall : ((N/2).totient : ℝ) / (N.totient : ℝ) ≤ 1 := by
    rw [div_le_one hφ]
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hpos) (Nat.totient_dvd_of_dvd hdiv)
  have hmain : (2/5 : ℝ)*N/(N.totient : ℝ)-1/512 ≤ P0 N η :=
    (AlpogeRouteRatiosSqrtDoubledCoprimePrincipalLower hRH N hN η hη hη').2
  have heq : P0 N η + remaining N η = ((N/2).totient : ℝ)/N.totient * mass N η :=
    AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection N (by omega) hEven η hη hη'
  apply AlpogeRouteRatiosSqrtStretchedAnchorMassToPrimes N hN hEven η hη hη'
  change 1/4096 < mass N η
  by_contra! h
  have hh := (mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ ((N/2).totient : ℝ)/N.totient by positivity)).trans
    (mul_le_mul_of_nonneg_right hsmall (by norm_num))
  rw [mul_div_assoc] at hmain
  linarith only [heq, hmain, hres, hratio, hh]
