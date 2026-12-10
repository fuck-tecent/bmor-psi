import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledPrincipalAnchorDeletions
open Real Finset MeasureTheory
namespace DoubledFixedShiftBracket
set_option maxHeartbeats 900000 in
theorem assemble (stability : (by
  classical
  exact
    let Λ := ArithmeticFunction.vonMangoldt
    let anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)
    let mass := fun (N : ℕ) (η : ℝ) =>
      ∑ n ∈ Finset.range (N+1),
        if N.Coprime n then
          Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2*
            Λ n*Λ (N-n)*anchor η n*anchor η (N-n)
        else 0
    ∀ (N : ℕ), 4 ≤ N →
      ∀ η ξ : ℝ, 0 < η → η ≤ 1/16 → 0 < ξ → ξ ≤ 1/16 →
        |mass N η - mass N ξ| ≤ 64/(N : ℝ))) : (by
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
    ∀ (N : ℕ), 4000000000000000000 ≤ N → Even N →
      let threshold := -(1/3 : ℝ)*(N : ℝ)/(N.totient : ℝ)
      (threshold ≤ remaining N (1/32) →
        ∃ η : ℝ, (2 : ℝ)^(-24 : ℝ) ≤ η ∧ η ≤ 1/16 ∧ threshold ≤ remaining N η) ∧
      ((∃ η : ℝ, (2 : ℝ)^(-24 : ℝ) ≤ η ∧ η ≤ 1/16 ∧ threshold ≤ remaining N η) →
        threshold-1/8388608 ≤ remaining N (1/32))) := by
  classical
  intro w vm J count A cop prim P0 coeff F spec rem mass N hN he t
  have h32 : (2:ℝ)^(-24:ℝ) ≤ 1/32 := by norm_num
  refine ⟨fun h=>⟨1/32,h32,by norm_num,h⟩,?_⟩
  rintro ⟨η,hηL,hηU,hη⟩
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hηL
  have ht : 0 < (N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (show 0 < N by omega)
  have hn : (4000000000000000000:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by linarith only [hn]
  let c := ((N/2).totient:ℝ)/N.totient
  have hc : 0 ≤ c := by dsimp only [c];positivity
  have hc1 : c ≤ 1 := by
    apply (div_le_one ht).mpr
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (show 0 < N by omega)) (Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd he.two_dvd))
  have hm := stability N (by omega) η (1/32) hη0 hηU (by norm_num) (by norm_num)
  change |mass N η-mass N (1/32)| ≤ 64/(N:ℝ) at hm
  have h64 : 64/(N:ℝ) ≤ 1/16777216 := (div_le_iff₀ hn0).mpr (by linarith only [hn])
  have hdiff := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hm.trans h64)) hc).trans
    (mul_le_mul_of_nonneg_right hc1 (by norm_num : (0:ℝ) ≤ 1/16777216))
  have hproj (z:ℝ) (hz : 0 < z) (hz' : z ≤ 1/16) :
      P0 N z+rem N z = c*mass N z := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection N (by omega) he z hz hz'
  have hdel (z:ℝ) (hz : 0 < z) (hz' : z ≤ 1/16) :
      0 ≤ (∑' p,count N p)/((N:ℝ)*N.totient)-P0 N z ∧
      (∑' p,count N p)/((N:ℝ)*N.totient)-P0 N z ≤ 1/16777216 := by
    obtain ⟨_,_,h0,hb⟩ := Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledPrincipalAnchorDeletions N hN z hz hz'
    change 0 ≤ (∑' p,count N p)-(∑' p,cop N z p) at h0
    change ((∑' p,count N p)-(∑' p,cop N z p))/((N:ℝ)*N.totient) ≤ 1/16777216 at hb
    dsimp only [P0]
    rw [←sub_div];exact ⟨div_nonneg h0 (by positivity),hb⟩
  linarith only [hη,hdiff,hproj η hη0 hηU,hproj (1/32) (by norm_num) (by norm_num),
    (hdel η hη0 hηU).2,(hdel (1/32) (by norm_num) (by norm_num)).1]
end DoubledFixedShiftBracket