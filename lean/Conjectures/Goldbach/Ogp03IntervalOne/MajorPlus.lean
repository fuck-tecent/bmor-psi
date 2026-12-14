import Conjectures.Goldbach.Anon03Double.Residue
import Conjectures.Goldbach.Anon03Single.AsMajor
import Conjectures.Goldbach.Ogp03IntervalOne.MajorMinus
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Double.Major.
Use the larger smoothness parameter made possible by the refined Rankin estimate.
-/

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsMajor.
For the positive translate we reverse the two frequencies of the pool variable.
The kernel acting on the difference of products keeps its original sign.
-/

open Finset ArithmeticFunction ChowlaMajor Filter
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace Ogp.Fwd
open ADouble.MA
open CU.ShortMajor

theorem major_arc_short (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {ε A0 C_beta A_maj : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (hCb : 0 ≤ C_beta) (hAmaj : 1 ≤ A_maj) {k : ℕ} (hk : 1 ≤ k) (B : ℝ) (hB : 0 < B) :
    ∃ H₀ : ℕ, 100 ≤ H₀ ∧
      ∀ (H X h M N : ℕ) (P : GoldbachQuasiRh.PrimePoolData k) (β : ℕ → ℂ) (j : ℤ),
        H₀ ≤ H → h ∣ H → 1 ≤ h → h ≤ X → X ≤ H →
        (H : ℝ) * Real.exp (-((Real.log (H : ℝ)) ^ (3 / 5 : ℝ))) ≤ (X : ℝ) →
        1 ≤ M → 1 ≤ N → M * N ≤ X →
        (X : ℝ) / (Real.log (H : ℝ)) ^ (A_maj + 5) ≤ ((M * N : ℕ) : ℝ) →
        h ≤ M * N →
        (X : ℝ) ^ (1 / 50 : ℝ) ≤ (M : ℝ) →
        (X : ℝ) ^ (1 / 50 : ℝ) ≤ (N : ℝ) →
        (h:ℝ) ≤ (Real.log (H:ℝ))^B →
        (∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) →
        (∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i) →
        (∀ i : Fin k, ∀ p ∈ P.pool i,
          p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        ‖ADouble.MA.majSum P h M N ⌊Real.exp ((Real.log (H : ℝ)) ^ (1-ε/8))⌋₊ j A0 (Real.log (H : ℝ)) β‖ ≤
          (X : ℝ) * (2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (-A_maj) := by
  let D := A_maj + 8*A0 + 2
  have hD : 1 ≤ D := by dsimp [D]; linarith
  obtain ⟨C,_,hherm⟩ := ADouble.MA.hermitian_major_bound
  have he := Ogp.MA.weighted hGRH hε0 hε1 hA0 hCb hD hk B hB
  obtain ⟨H₀,h₀⟩ := eventually_atTop.mp ((eventually_limits hε0 A0 C).and he)
  refine ⟨max 100 H₀,le_max_left _ _,?_⟩
  intro H X h M N P β j hH hhdvd hh hhX hXH hX hM hN hMN _hlarge hhMN hMge hNge
    hhB hVeq hVlo hpool hβ hβcop
  obtain ⟨hl,hweight⟩ := h₀ H ((le_max_right 100 _).trans hH)
  have hHpos : 0 < (H:ℝ) := Nat.cast_pos.mpr (hh.trans (hhX.trans hXH))
  set L := Real.log (H:ℝ)
  set Y := (2:ℝ)^j
  let V := ∏ i : Fin k, P.V i
  set Z := ⌊Real.exp (L^(1-ε/8))⌋₊
  have hv : 0 < V := Finset.prod_pos fun i _ => P.V_pos i
  have hy : 0 < Y := by dsimp [Y]; positivity
  have hLpos : 0 < L := zero_lt_one.trans_le hl.one
  by_cases hex_jv : ∃ b ∈ prodSet P, GoldbachVaughan.jv j b ≠ 0
  swap
  · push Not at hex_jv
    have h0 : ADouble.MA.majSum P h M N Z j A0 L β = 0 := by
      unfold ADouble.MA.majSum
      rw [mul_eq_zero]
      right
      refine sum_eq_zero fun a ha => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ?_
      rw [hex_jv a ha]
      simp
    rw [h0,norm_zero]
    positivity
  have hY := active hk P hl (fun i p hp => (hpool i p hp).2.1) hex_jv
  have hxl := hl.x_lower (X := (X:ℝ)) (by rw [Real.exp_log hHpos]; exact hX)
  let R := (M:ℝ)*N/h
  have hr : 1 ≤ R := (one_le_div (Nat.cast_pos.mpr hh)).mpr (by exact_mod_cast hhMN)
  let cost := (Y*V)^2 * ((M:ℝ)*N) * L^(-D) * R
  have hcost : 0 ≤ cost := by unfold cost; positivity
  refine le_trans (hherm P (Z := Z) hh hM hN j (A0 := A0) (L_maj := L) (R := R)
    (Real.one_le_rpow hl.one (by linarith)) hY rfl hr β cost hcost ?_)
    (pay (D := A_maj) (T := (M:ℝ)*N) (X := (X:ℝ)) hl hv hy hr
      (by positivity) (by exact_mod_cast hMN))
  intro q hq a _ha ω hω
  have hq1 := (mem_Icc.mp hq).1
  have hqle : (q:ℝ) ≤ L^A0 := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans
    (Nat.floor_le (by positivity))
  have hqN : q ≤ N := by exact_mod_cast hqle.trans (hl.column.trans (hxl.trans hNge))
  obtain ⟨hz8,hsmall,hz⟩ := hl.z_bounds hε1 hA0
  have zmono : Real.exp (L^(1/2-ε/16)) ≤ Real.exp (L^(1-ε/8)) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hl.one (by linarith))
  have hz8 := hz8.trans (Nat.floor_mono zmono)
  have hz := hz.trans zmono
  have hqZ : q ≤ Z := Nat.le_floor ((hqle.trans hsmall.le).trans hz)
  have hpc : ∀ i : Fin k, ∀ p ∈ P.pool i,
      p.Coprime (q*h) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H := by
    intro i p hp
    obtain ⟨hph,hlo,hhi⟩ := hpool i p hp
    have hpq : q < p := by exact_mod_cast (hqle.trans_lt hsmall).trans hlo
    have hc := (P.prime_mem i p hp).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq1 hpq)
    refine ⟨hc.mul_right hph,hlo,?_⟩
    have hupper := (Real.rpow_le_rpow_of_exponent_le hl.one
      (by linarith : 1/2-ε/8 ≤ 1)).trans_eq (Real.rpow_one L)
    exact_mod_cast (hhi.trans (Real.exp_le_exp.mpr hupper)).trans_eq (Real.exp_log hHpos)
  have hcop_b : ∀ b ∈ prodSet P, b.Coprime (q*h) := fun _ hb =>
    (prodSet_mem_props P (fun i p hp => (hpc i p hp).1) hb).2
  have hω' : |ω| ≤ 2*L^A0 := abs_le.mpr ⟨by linarith only [hω.1], hω.2⟩
  exact hweight h q M N Z hhdvd hh hq1 hqle hqN hM hN (hxl.trans hMge) (hMN.trans hXH)
    hz8 (Nat.floor_le (Real.exp_nonneg _)) P hVeq (hVlo ⟨0,hk⟩) hhB
    hpc hcop_b (fun _ hm hmh hw =>
      coprime_m hq1 hqZ (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1) hmh hw)
    β j (-(a:ℤ)) (-ω) R hβ hβcop (by rw [abs_neg]; exact hω') hr rfl

end Ogp.Fwd
end
