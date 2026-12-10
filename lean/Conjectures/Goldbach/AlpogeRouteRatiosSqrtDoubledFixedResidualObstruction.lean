import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledCoprimePrincipalLower
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFixedModulusGoldbachMassMean

/-!
# An obstruction to a uniform fixed residual bound

Use the fixed-modulus mass mean (879c65bd4), the exact projection
(698022edb) and the principal estimate (a19bc74a8).  Both RH and
the prime number theorem in progressions are explicit hypotheses.
-/

open Conjectures.Goldbach

private lemma totient_scale (k m : ℕ) : (k*m).totient ≤ k*m.totient := by
  induction k using Nat.recOnMul generalizing m with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases h : p ∣ m
    · rw [Nat.totient_mul_of_dvd h]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  | mul a b ha hb =>
    rw [mul_assoc, mul_assoc]
    exact (ha _).trans (Nat.mul_le_mul_left a (hb _))

private lemma ratio_dvd {Q N : ℕ} (hq : 0 < Q) (hn : 0 < N) (hd : Q ∣ N) :
    (Q:ℝ)/Q.totient ≤ (N:ℝ)/N.totient := by
  have hq' : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hn' : (0:ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [div_le_div_iff₀ hq' hn']
  suffices Q * N.totient ≤ N * Q.totient by exact_mod_cast this
  obtain ⟨k, rfl⟩ := hd
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by rw [mul_comm Q k]; exact totient_scale k Q)

private lemma modulus_totient : Nat.totient 446185740 = 72990720 := by
  rw [show 446185740 = 2 * (2 * (3 * (5 * (7 * (11 * (13 * (17 * (19 * 23)))))))) by norm_num,
    Nat.totient_two_mul_of_even (by norm_num)]
  repeat' rw [Nat.totient_mul_of_prime_of_not_dvd (by norm_num) (by norm_num)]
  norm_num [Nat.totient_prime]

private lemma half_ratio {N : ℕ} (hn : 0 < N) (h : 4 ∣ N) :
    ((N/2).totient:ℝ) / (N.totient:ℝ) = 1/2 := by
  have hp : (0:ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have he : N.totient = 2 * (N/2).totient := by
    have h₂ : 2 ∣ N := dvd_trans (by decide : 2 ∣ 4) h
    have ht := Nat.mul_div_cancel' h₂
    have hh : Even (N/2) := by
      obtain ⟨k,hk⟩ := h
      exact ⟨k, by omega⟩
    exact (congrArg Nat.totient ht.symm).trans (Nat.totient_two_mul_of_even hh)
  rw [div_eq_div_iff hp.ne' (by norm_num : (2:ℝ) ≠ 0), one_mul, mul_comm]
  exact_mod_cast he.symm

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledFixedResidualObstruction : (by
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
    let apLimit := fun Q : ℕ =>
      ∀ r : (ZMod Q)ˣ,
        Filter.Tendsto (fun x : ℝ =>
          (∑ n ∈ (Finset.range (⌊x⌋₊+1)).filter (fun n : ℕ => (n : ZMod Q) = (r : ZMod Q)),
             ArithmeticFunction.vonMangoldt n)/x)
          Filter.atTop (nhds (1/(Q.totient : ℝ)))
    (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
    apLimit 446185740 →
      ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ 4000000000000000000 ≤ N ∧ 4 ∣ N ∧
        ∀ η : ℝ, (2 : ℝ)^(-24 : ℝ) ≤ η → η ≤ 1/16 →
          remaining N η < -(3/4 : ℝ)) := by
  intro w Λ integralMain count anchor coprimeCount prim P0 coeff F spectrum remaining mass apLimit
    hRH hAP B
  obtain ⟨N, hB, hN, hd, hu⟩ :=
    AlpogeRouteRatiosSqrtFixedModulusGoldbachMassMean 446185740 (by decide) hAP
      (max B 4000000000000000000)
  obtain ⟨hBN, hbig⟩ := max_le_iff.mp hB
  have h4 : 4 ∣ N := dvd_trans (by decide : 4 ∣ 446185740) hd
  have hEven : Even N := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  refine ⟨N, hBN, hbig, h4, ?_⟩
  intro η hη hη'
  have hpos : 0 < η := lt_of_lt_of_le (by positivity) hη
  have ha (n : ℕ) : 0 ≤ anchor η n ∧ anchor η n ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn,anchor]
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    simp only [anchor, ite_eq_right hn]
    exact ⟨sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)),
      sub_le_self _ (by positivity)⟩
  have hm : mass N η ≤ (1/2 : ℝ)*(446185740 : ℕ)/((446185740 : ℕ).totient:ℝ) := by
    refine le_trans ?_ hu
    apply Finset.sum_le_sum
    intro n _
    split
    · dsimp only [Λ]
      exact (mul_le_of_le_one_right
        (mul_nonneg (by positivity) (ha n).1) (ha (N-n)).2).trans
        (mul_le_of_le_one_right (by positivity) (ha n).2)
    · exact le_rfl
  have heq : P0 N η + remaining N η = ((N/2).totient:ℝ)/N.totient * mass N η :=
    AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection N (by omega) hEven η hpos hη'
  rw [half_ratio hN h4] at heq
  have hl : (2/5:ℝ)*N/N.totient - 1/512 ≤ P0 N η :=
    (AlpogeRouteRatiosSqrtDoubledCoprimePrincipalLower hRH N hbig η hpos hη').2
  have hr := ratio_dvd (by decide : 0 < 446185740) hN hd
  rw [mul_div_assoc] at hl
  rw [modulus_totient] at hr hm
  norm_num at hr hm
  linarith only [hm, heq, hl, hr]
