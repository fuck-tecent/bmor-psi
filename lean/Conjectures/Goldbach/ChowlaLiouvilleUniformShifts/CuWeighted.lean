import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuKernel
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuTails
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuFull
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuPwr

open Finset ArithmeticFunction ChowlaMajor
open scoped ArithmeticFunction.Moebius BigOperators Classical

/- At radius R times L to the power B+D+1, the dyadic tail and the
central interval both cost one extra inverse power of L. This absorbs
the two absolute constants, uniformly in all the wave parameters. -/

noncomputable section
namespace CU.MA

private theorem weighted_reduction :
    ∃ C : ℝ, ∀ L R K B D : ℝ, 1 ≤ L → C ≤ L → 1 ≤ R → 0 ≤ K → 0 ≤ B → 1 ≤ D →
    ∀ F : ℝ → ℝ, Continuous F → (∀ t, 0 ≤ F t) → (∃ b : ℝ, ∀ t, F t ≤ b) →
    (∀ T : ℝ, R ≤ T → on F T ≤ K * L^B*T) →
    on F (R * L^(B+D+1)) ≤ K * L^(-(D+1))*R →
    (∫ u : ℝ, ∫ t : ℝ, w R t * w 1 u * (F t + F (t-u))) ≤ K * L^(-D)*R := by
  obtain ⟨c,hc,hk⟩ := kernel
  obtain ⟨d,_,ht⟩ := tails
  refine ⟨c*(1+d),?_⟩
  intro L R K B D hL hC hR hK hB hD F hFc hFn hFb hcoarse hstrong
  have hp := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le hR
  have hU : R ≤ R * L^(B+D+1) :=
    le_mul_of_one_le_right hr.le (Real.one_le_rpow hL (by linarith))
  have hu := ht F hFc hFn hFb R (R * L^(B+D+1)) (K * L^B) (K * L^(-(D+1))*R)
    hR hU (by positivity) (by positivity) hcoarse hstrong
  have hs : d*(K * L^B)*R^2/(R * L^(B+D+1)) = d*(K * L^(-(D+1))*R) := by
    rw [add_assoc B D 1, Real.rpow_add hp B (D+1), Real.rpow_neg hp.le]
    field_simp
  rw [hs] at hu
  calc
    _ ≤ c * ∫ t : ℝ, w R t * F t := hk R hR F hFc hFn hFb
    _ ≤ c * (K * L^(-(D+1))*R + d*(K * L^(-(D+1))*R)) :=
      mul_le_mul_of_nonneg_left hu hc.le
    _ = c*(1+d) * (K * L^(-(D+1))*R) := by ring
    _ ≤ L * (K * L^(-(D+1))*R) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = K * L^(-D)*R := by
      rw [show -(D+1) = -D-1 by ring,Real.rpow_sub hp,Real.rpow_one]
      field_simp

theorem weighted (hGRH : GoldbachQuasiRh.q7f (1/2:ℝ))
    {ε A0 C_beta D : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∀ (h q M N Z : ℕ), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → q ≤ N →
    1 ≤ M → 1 ≤ N → Real.exp (L/100) ≤ (M:ℝ) → M*N ≤ H →
    8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1/2 - ε/16)) →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k), (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (1/8:ℝ) ≤ P.V ⟨0,hk⟩ → (∃ j₀, P.pool ⟨0,hk⟩ = ChowlaPoolTypeI.poolH ε H j₀) →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime (q*H) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
    (∀ b ∈ prodSet P, b.Coprime (q*h)) →
    (∀ m ∈ Ioc M (2*M), m.Coprime h → GoldbachQuasiRh.q25 Z m ≠ 0 → m.Coprime (q*h)) →
    ∀ (β : ℕ → ℂ) (j a : ℤ) (ω R : ℝ), (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) →
    |ω| ≤ 2*L^A0 → 1 ≤ R → R = (M:ℝ)*N/h →
    let F := fun t => Pwr P h (q*h) M N Z j q a ω t β
    let K := ((2:ℝ)^j * (∏ i : Fin k, P.V i))^2 * ((M:ℝ)*N)
    (∫ u : ℝ, ∫ t : ℝ, w R t * w 1 u * (F t + F (t-u))) ≤ K * L^(-D)*R := by
  let B := 2*C_beta+A0+20
  have hB : 0 ≤ B := by unfold B; linarith
  obtain ⟨C,hred⟩ := weighted_reduction
  have hlog : Filter.Tendsto (fun H : ℕ => Real.log (H:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hf := full hGRH (D := D+1) (A1 := B+D+1) hε hε' hA hCb
    (by linarith) (by linarith) hk
  filter_upwards [hf,hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop C] with H hf hL hC
  intro L h q M N Z hh hp hq hqL hqN hM hN hm hMN hZ hz P hV h₀ hpool hpr hprod hunit
    β j a ω R hβ hβ' hω hR hreq F K
  have hb := hf h q M N Z hh hp hq hqL hqN hM hN hm hMN hZ hz P hV h₀ hpool hpr
    hprod hunit β j a ω R hβ hβ' hω hR hreq
  exact hred L R K B D hL hC hR (by unfold K; positivity) hB hD F
    (pwr_continuous P h (q*h) M N Z j q a ω β)
    (pwr_nonneg P h (q*h) M N Z j q a ω β)
    (pwr_bounded P h (q*h) M N Z j q a ω β)
    hb.1 hb.2

end CU.MA
end
