import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesTotientRatio
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledTargetDensityDeletions
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtHalfPowerMoment
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledSelectorPrincipalUpper
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledPrincipalAbelBudget

open Finset Filter Real

namespace DoubledResidualHalfPowerCount

private lemma totient_scale (k m : ℕ) : (k * m).totient ≤ k * m.totient := by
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

private lemma even_totient_ratio {N : ℕ} (hN : 0 < N) (hev : Even N) :
    (2 : ℝ) ≤ (N : ℝ) / (N.totient : ℝ) ∧
      (1 / 2 : ℝ) ≤ ((N / 2).totient : ℝ) / (N.totient : ℝ) := by
  have hφ : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN
  obtain ⟨k, hk⟩ := hev.two_dvd
  have h1 : N.totient ≤ k := by
    have hs := totient_scale k 2
    rw [mul_comm k 2, ← hk, show Nat.totient 2 = 1 by decide, mul_one] at hs
    exact hs
  have h2 : N.totient ≤ 2 * (N / 2).totient := by
    have hd := Nat.mul_div_cancel' hev.two_dvd
    calc N.totient = (2 * (N / 2)).totient := congrArg Nat.totient hd.symm
      _ ≤ 2 * (N / 2).totient := totient_scale 2 (N / 2)
  constructor
  · rw [le_div_iff₀ hφ]
    have hN_eq : (N : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
    have h1r : (N.totient : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    linarith
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hφ]
    have h2r : (N.totient : ℝ) ≤ 2 * ((N / 2).totient : ℝ) := by exact_mod_cast h2
    linarith

end DoubledResidualHalfPowerCount

open DoubledResidualHalfPowerCount in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledResidualHalfPowerCount : (by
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
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
    (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ε < 1/8 →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        (((Finset.Icc X (2*X)).filter (fun N => Even N ∧
          remaining N (1/32) < -(1/3 : ℝ)*(N : ℝ)/(N.totient : ℝ))).card : ℝ) ≤
          C*(X : ℝ)^(1/2+ε)) := by
  classical
  intro w Λ integralMain count anchor coprimeCount prim P0 coeff F spectrum remaining mass
    hGRH hRH ε hε hε8
  have hint_le : integralMain ≤ 43 / 100 := by
    have heq : (fun u : ℝ => u ^ 2 * w u) =
        (fun u : ℝ => u ^ 66 * Real.exp (84 * (1 - u)) * Real.sinc (2 * Real.pi * (u - 1)) ^ 2) := by
      ext u; dsimp only [w]; ring
    dsimp only [integralMain]; rw [heq]
    exact Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledSelectorPrincipalUpper
  have ha (n : ℕ) : 0 ≤ anchor (1 / 32) n ∧ anchor (1 / 32) n ≤ 1 := by
    by_cases hn : n = 0
    · simp [anchor, hn]
    · have hx : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      simp only [anchor, if_neg hn]
      exact ⟨sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)),
        sub_le_self _ (by positivity)⟩
  have hP0 (N : ℕ) (hNbig : 4000000000000000000 ≤ N) :
      P0 N (1 / 32) ≤ (43 / 100 : ℝ) * (N : ℝ) / (N.totient : ℝ) + 1 / 1024 := by
    have hNpos : 0 < N := by omega
    have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hφr : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hNpos
    have hden : 0 < (N : ℝ) * (N.totient : ℝ) := mul_pos hNr hφr
    have hcnt0 (p : ℕ × ℕ) : 0 ≤ count N p := by
      dsimp only [count, w]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        ArithmeticFunction.vonMangoldt_nonneg) ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
    have hcop_le (p : ℕ × ℕ) :
        0 ≤ coprimeCount N (1 / 32) p ∧ coprimeCount N (1 / 32) p ≤ count N p := by
      dsimp only [coprimeCount]
      split_ifs
      · refine ⟨mul_nonneg (mul_nonneg (hcnt0 p) (ha p.1).1) (ha p.2).1, ?_⟩
        exact (mul_le_of_le_one_right (mul_nonneg (hcnt0 p) (ha p.1).1) (ha p.2).2).trans
          (mul_le_of_le_one_right (hcnt0 p) (ha p.1).2)
      · exact ⟨le_rfl, hcnt0 p⟩
    obtain ⟨hsum_cnt, habs_cnt⟩ :=
      Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledPrincipalAbelBudget hRH N hNbig
    have hsum_cop : Summable (coprimeCount N (1 / 32)) :=
      hsum_cnt.of_nonneg_of_le (fun p => (hcop_le p).1) (fun p => (hcop_le p).2)
    have htsum_le : (∑' p : ℕ × ℕ, coprimeCount N (1 / 32) p) ≤ ∑' p : ℕ × ℕ, count N p :=
      hsum_cop.tsum_le_tsum (fun p => (hcop_le p).2) hsum_cnt
    have h1 : ((∑' p : ℕ × ℕ, count N p) - (N : ℝ) ^ 2 * integralMain) /
        ((N : ℝ) * (N.totient : ℝ)) ≤ 1 / 1024 :=
      (div_le_div_of_nonneg_right (le_abs_self _) hden.le).trans habs_cnt
    have h2 : ((N : ℝ) ^ 2 * integralMain) / ((N : ℝ) * (N.totient : ℝ)) =
        ((N : ℝ) / (N.totient : ℝ)) * integralMain := by field_simp
    rw [sub_div, h2] at h1
    have h3 : P0 N (1 / 32) ≤ (∑' p : ℕ × ℕ, count N p) / ((N : ℝ) * (N.totient : ℝ)) :=
      div_le_div_of_nonneg_right htsum_le hden.le
    have h4 : ((N : ℝ) / (N.totient : ℝ)) * integralMain ≤
        (43 / 100 : ℝ) * (N : ℝ) / (N.totient : ℝ) := by
      rw [mul_div_assoc, mul_comm (43 / 100 : ℝ)]
      exact mul_le_mul_of_nonneg_left hint_le (by positivity)
    linarith
  let C₀ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  let SS := fun N : ℕ => 2 * C₀ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
    ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let U := fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
    Real.sqrt ((n : ℝ) * ((N - n : ℕ) : ℝ)) / (N : ℝ) ^ 2 *
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)
  have hdel : Tendsto (fun N : ℕ => U N - mass N (1 / 32)) atTop (nhds 0) :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledTargetDensityDeletions
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hdel.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)))
  obtain ⟨Cm, hCm, hmom⟩ :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtHalfPowerMoment hGRH ε hε hε8
  have hmom' : ∀ X : ℕ, 2 ≤ X →
      (∑ N ∈ (Finset.Icc X (2 * X)).filter (fun N => Even N),
        (SS N * (Real.pi / 8) - U N) ^ 2) / (X : ℝ) ≤ Cm * (X : ℝ) ^ (-1 / 2 + ε) := hmom
  let X₀ : ℕ := max N₀ 4000000000000000000
  refine ⟨1024 * Cm + 2 * (X₀ : ℝ) + 2, by positivity, ?_⟩
  intro X hX2
  have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  let bad := (Finset.Icc X (2 * X)).filter (fun N => Even N ∧
    remaining N (1 / 32) < -(1 / 3 : ℝ) * (N : ℝ) / (N.totient : ℝ))
  let evens := (Finset.Icc X (2 * X)).filter (fun N => Even N)
  change (bad.card : ℝ) ≤ (1024 * Cm + 2 * (X₀ : ℝ) + 2) * (X : ℝ) ^ (1 / 2 + ε)
  by_cases hXbig : X₀ ≤ X
  · have hsub : bad ⊆ evens := fun N hN =>
      mem_filter.mpr ⟨(mem_filter.mp hN).1, (mem_filter.mp hN).2.1⟩
    have hpt (N : ℕ) (hN : N ∈ bad) :
        (1 / 1024 : ℝ) ≤ (SS N * (Real.pi / 8) - U N) ^ 2 := by
      have hNX : X ≤ N := (mem_Icc.mp (mem_filter.mp hN).1).1
      have hN0 : N₀ ≤ N := (le_max_left _ _).trans (hXbig.trans hNX)
      have hNbig : 4000000000000000000 ≤ N := (le_max_right _ _).trans (hXbig.trans hNX)
      obtain ⟨hev, hrem⟩ := (mem_filter.mp hN).2
      have hss : (1 / 4 : ℝ) * (N : ℝ) / (N.totient : ℝ) ≤ SS N * (Real.pi / 8) :=
        Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesTotientRatio N (by omega) hev
      have hproj : P0 N (1 / 32) + remaining N (1 / 32) =
          ((N / 2).totient : ℝ) / (N.totient : ℝ) * mass N (1 / 32) :=
        Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection N (by omega) hev
          (1 / 32) (by norm_num) (by norm_num)
      obtain ⟨hr2, hhalf⟩ := even_totient_ratio (by omega : 0 < N) hev
      have hdelN : U N - mass N (1 / 32) < 1 / 32 := hN₀ N hN0
      have hP0N := hP0 N hNbig
      have hdef : (1 / 32 : ℝ) ≤ SS N * (Real.pi / 8) - U N := by
        by_contra! hlt
        let r : ℝ := (N : ℝ) / (N.totient : ℝ)
        have hr_ge : 2 ≤ r := hr2
        have hss' : (1 / 4 : ℝ) * r ≤ SS N * (Real.pi / 8) := by
          simpa only [r, mul_div_assoc] using hss
        have hP0' : P0 N (1 / 32) ≤ (43 / 100 : ℝ) * r + 1 / 1024 := by
          simpa only [r, mul_div_assoc] using hP0N
        have hrem' : remaining N (1 / 32) < -(1 / 3 : ℝ) * r := by
          simpa only [r, mul_div_assoc] using hrem
        have hmass_lo : (1 / 4 : ℝ) * r - 1 / 16 ≤ mass N (1 / 32) := by linarith
        have hmass_nn : 0 ≤ mass N (1 / 32) := by linarith
        have hprod_lo : (1 / 2 : ℝ) * mass N (1 / 32) ≤
            ((N / 2).totient : ℝ) / (N.totient : ℝ) * mass N (1 / 32) :=
          mul_le_mul_of_nonneg_right hhalf hmass_nn
        linarith
      calc (1 / 1024 : ℝ) = (1 / 32 : ℝ) ^ 2 := by norm_num
        _ ≤ (SS N * (Real.pi / 8) - U N) ^ 2 := pow_le_pow_left₀ (by norm_num) hdef 2
    have hsum_bad : (bad.card : ℝ) * (1 / 1024 : ℝ) ≤
        ∑ N ∈ evens, (SS N * (Real.pi / 8) - U N) ^ 2 := by
      calc (bad.card : ℝ) * (1 / 1024 : ℝ) = ∑ _ ∈ bad, (1 / 1024 : ℝ) := by simp
        _ ≤ ∑ N ∈ bad, (SS N * (Real.pi / 8) - U N) ^ 2 := sum_le_sum hpt
        _ ≤ ∑ N ∈ evens, (SS N * (Real.pi / 8) - U N) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    have hsum_ev : ∑ N ∈ evens, (SS N * (Real.pi / 8) - U N) ^ 2 ≤
        Cm * (X : ℝ) ^ (1 / 2 + ε) := by
      have hm1 := (div_le_iff₀ hXr).mp (hmom' X hX2)
      calc (∑ N ∈ evens, (SS N * (Real.pi / 8) - U N) ^ 2)
          ≤ Cm * (X : ℝ) ^ (-1 / 2 + ε) * (X : ℝ) := hm1
        _ = Cm * ((X : ℝ) ^ (-1 / 2 + ε) * (X : ℝ) ^ (1 : ℝ)) := by rw [rpow_one]; ring
        _ = Cm * (X : ℝ) ^ (1 / 2 + ε) := by rw [← rpow_add hXr]; congr 2; ring
    have hcard_le : (bad.card : ℝ) ≤ 1024 * Cm * (X : ℝ) ^ (1 / 2 + ε) := by linarith
    have hpow_nn : 0 ≤ (X : ℝ) ^ (1 / 2 + ε) := rpow_nonneg hXr.le _
    have hX0_nn : 0 ≤ (X₀ : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hcard1 : bad.card ≤ (Finset.Icc X (2 * X)).card := card_le_card (filter_subset _ _)
    have hcard2 : (Finset.Icc X (2 * X)).card ≤ 2 * X₀ := by rw [Nat.card_Icc]; omega
    have hcard_r : (bad.card : ℝ) ≤ 2 * (X₀ : ℝ) := by exact_mod_cast hcard1.trans hcard2
    have hpow1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 + ε) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by linarith)
    have hX0_nn : 0 ≤ (X₀ : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hCm.le (le_trans zero_le_one hpow1)]
