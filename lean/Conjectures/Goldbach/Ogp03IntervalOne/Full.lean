import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuFull
import Conjectures.Goldbach.Anon03Single.AsHybrid
import Conjectures.Goldbach.Ogp03IntervalOne.Hybrid
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsFull.
Use the larger smoothness parameter made possible by the refined Rankin estimate.
-/

/-!
Adapted from Goldbach-Proofs contributors, Apache-2.0,
ChowlaLiouvilleUniformShifts/CuFull.lean, itself adapted from
ChowlaTypicalLiouvilleCancellation. The gcd decomposition is unchanged.
For small shifts the hybrid estimate applies to arbitrary prime subpools.
-/
open Finset ArithmeticFunction ChowlaMajor Filter CU.MA
open scoped ArithmeticFunction.Moebius BigOperators Classical
open private CU.MA.full_at from Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuFull
open private CU.MA.fit from Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuFull
noncomputable section
namespace Ogp.MA

theorem full (hGRH : GoldbachQuasiRh.q7f (1/2:ℝ))
    {ε A0 C_beta D A1 : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hA1 : 1 ≤ A1) {k : ℕ} (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∀ (h q M N Z : ℕ), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → q ≤ N →
    1 ≤ M → 1 ≤ N → Real.exp (L/100) ≤ (M:ℝ) → M*N ≤ H →
    8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1-ε/8)) →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k), (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (1/8:ℝ) ≤ P.V ⟨0,hk⟩ → (h:ℝ) ≤ L^B →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime (q*h) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
    (∀ b ∈ prodSet P, b.Coprime (q*h)) →
    (∀ m ∈ Ioc M (2*M), m.Coprime h → GoldbachQuasiRh.q25 Z m ≠ 0 → m.Coprime (q*h)) →
    ∀ (β : ℕ → ℂ) (j a : ℤ) (ω R : ℝ), (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) →
    |ω| ≤ 2*L^A0 → 1 ≤ R → R = (M:ℝ)*N/h →
    let F := fun t => Pwr P h (q*h) M N Z j q a ω t β
    let K := ((2:ℝ)^j * (∏ i : Fin k, P.V i))^2 * ((M:ℝ)*N)
    (∀ T : ℝ, R ≤ T → on F T ≤ K * L^(2*C_beta+A0+20)*T) ∧
    on F (R * L^A1) ≤ K * L^(-D)*R := by
  have hhy := Ogp.MA.hybrid hGRH hε hε' hA hCb
    (by linarith : 1 ≤ D + A0 + 10) hA1 hk B hB
  have ht : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hhy, ht.eventually_ge_atTop 8] with H hb hL
  intro L h q M N Z hhH hh hq hql hNq hM _ hMe hMN hZ hZ' P hV hv hhB hpc hcop_b hcop_m
    β j a ω R hβ hβ_cop hω hR he
  have hl : 8 ≤ L := hL
  have hw (s : ℕ) (hs : s ∣ q) (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2*N) (b : ℕ → ℂ)
      (hbn : ∀ i ∈ Ioc n (2*n), ‖b i‖ ≤ L^C_beta) :
      let f := fun t => BChar P h (s*h) M n Z j q a ω t b
      (∀ T : ℝ, R ≤ T → on f T ≤ L^(2*C_beta+10)*T/((M:ℝ)*n)) ∧
      on f (R * L^A1) ≤ L^(-(D + A0 + 10))*R/((M:ℝ)*n) := by
    obtain ⟨hmn, hRH, hsq⟩ := CU.MA.fit hh hq hMN hs hnN hR he
    exact hb h q s M n Z hhH hh hq hql hs hM hn hMe hmn hZ hZ'
      P hV hv hhB hpc b j a ω R hbn hω hR hRH hsq
  constructor
  · intro T hT
    have ht' : 0 ≤ T := by linarith
    rw [show 2*C_beta+A0+20 = (2*C_beta+10)+A0+10 by ring]
    exact CU.MA.full_at P hV hh hq hM hNq hl hql ht' (by positivity) hcop_b hcop_m
      β j a ω hβ hβ_cop (fun s hs n hn hnN b hbn => (hw s hs n hn hnN b hbn).1 T hT)
  · rw [show -D = (-(D + A0 + 10))+A0+10 by ring]
    exact CU.MA.full_at P hV hh hq hM hNq hl hql (zero_le_one.trans hR) (by positivity)
      hcop_b hcop_m β j a ω hβ hβ_cop (fun s hs n hn hnN b hbn => (hw s hs n hn hnN b hbn).2)

end Ogp.MA
end
