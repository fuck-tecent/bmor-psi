import Conjectures.Goldbach.Anon01Shift.Hybrid
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuShortMajor

/- SPDX-License-Identifier: Apache-2.0
Adapted from Ogp03IntervalOne.Full and MajorMinus by Goldbach-Proofs contributors.
Use the uniform hybrid estimate for arbitrary prime subpools. -/
open Finset ArithmeticFunction ChowlaMajor Filter CU.MA
open scoped ArithmeticFunction.Moebius BigOperators Classical
open private CU.MA.full_at from Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuFull
open private CU.MA.fit from Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuFull
noncomputable section
namespace DeltaShift.MA

theorem full (hGRH : GoldbachQuasiRh.q7f (1/2:ℝ))
    {ε A0 C_beta D A1 : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 1 ≤ A0)
    (hCb : 0 ≤ C_beta) (hD : 1 ≤ D) (hA1 : 1 ≤ A1) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∀ (h q M N Z : ℕ), h ∣ H → 1 ≤ h → 1 ≤ q → (q:ℝ) ≤ L^A0 → q ≤ N →
    1 ≤ M → 1 ≤ N → Real.exp (L/100) ≤ (M:ℝ) → M*N ≤ H →
    8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1-ε/8)) →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k), (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (1/8:ℝ) ≤ P.V ⟨0,hk⟩ →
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
  have hhy := DeltaShift.MA.hybrid hGRH hε hε' hA hCb
    (by linarith : 1 ≤ D + A0 + 10) hA1 hk
  have ht : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hhy, ht.eventually_ge_atTop 8] with H hb hL
  intro L h q M N Z hhH hh hq hql hNq hM _ hMe hMN hZ hZ' P hV hv hpc hcop_b hcop_m
    β j a ω R hβ hβ_cop hω hR he
  have hl : 8 ≤ L := hL
  have hw (s : ℕ) (hs : s ∣ q) (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ 2*N) (b : ℕ → ℂ)
      (hbn : ∀ i ∈ Ioc n (2*n), ‖b i‖ ≤ L^C_beta) :
      let f := fun t => BChar P h (s*h) M n Z j q a ω t b
      (∀ T : ℝ, R ≤ T → on f T ≤ L^(2*C_beta+10)*T/((M:ℝ)*n)) ∧
      on f (R * L^A1) ≤ L^(-(D + A0 + 10))*R/((M:ℝ)*n) := by
    obtain ⟨hmn, hRH, hsq⟩ := CU.MA.fit hh hq hMN hs hnN hR he
    exact hb h q s M n Z hhH hh hq hql hs hM hn hMe hmn hZ hZ'
      P hV hv hpc b j a ω R hbn hω hR hRH hsq
  constructor
  · intro T hT
    have ht' : 0 ≤ T := by linarith
    rw [show 2*C_beta+A0+20 = (2*C_beta+10)+A0+10 by ring]
    exact CU.MA.full_at P hV hh hq hM hNq hl hql ht' (by positivity) hcop_b hcop_m
      β j a ω hβ hβ_cop (fun s hs n hn hnN b hbn => (hw s hs n hn hnN b hbn).1 T hT)
  · rw [show -D = (-(D + A0 + 10))+A0+10 by ring]
    exact CU.MA.full_at P hV hh hq hM hNq hl hql (zero_le_one.trans hR) (by positivity)
      hcop_b hcop_m β j a ω hβ hβ_cop (fun s hs n hn hnN b hbn => (hw s hs n hn hnN b hbn).2)

end DeltaShift.MA
end

open Finset ArithmeticFunction ChowlaMajor Filter
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace DeltaShift
namespace MA
open CU.MA

private theorem weighted_reduction :
    ∃ C : ℝ, ∀ L R K B D : ℝ, 1 ≤ L → C ≤ L → 1 ≤ R → 0 ≤ K → 0 ≤ B → 1 ≤ D →
    ∀ F : ℝ → ℝ, Continuous F → (∀ t, 0 ≤ F t) → (∃ b : ℝ, ∀ t, F t ≤ b) →
    (∀ T : ℝ, R ≤ T → on F T ≤ K * L^B*T) →
    on F (R * L^(B+D+1)) ≤ K * L^(-(D+1))*R →
    (∫ u : ℝ, ∫ t : ℝ, w R t * w 1 u * (F t + F (t-u))) ≤ K * L^(-D)*R := by
  obtain ⟨c,hc,hk⟩ := CU.MA.kernel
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
    8 ≤ Z → (Z:ℝ) ≤ Real.exp (L ^ (1-ε/8)) →
    ∀ (P : GoldbachQuasiRh.PrimePoolData k), (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) →
    (1/8:ℝ) ≤ P.V ⟨0,hk⟩ →
    (∀ i, ∀ p ∈ P.pool i, p.Coprime (q*h) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
    (∀ b ∈ prodSet P, b.Coprime (q*h)) →
    (∀ m ∈ Ioc M (2*M), m.Coprime h → GoldbachQuasiRh.q25 Z m ≠ 0 → m.Coprime (q*h)) →
    ∀ (β : ℕ → ℂ) (j a : ℤ) (ω R : ℝ), (∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ L^C_beta) →
    (∀ n ∈ Ioc N (2*N), β n ≠ 0 → n.Coprime h) →
    |ω| ≤ 2*L^A0 → 1 ≤ R → R = (M:ℝ)*N/h →
    let F := fun t => Pwr P h (q*h) M N Z j q a ω t β
    let K := ((2:ℝ)^j * (∏ i : Fin k, P.V i))^2 * ((M:ℝ)*N)
    (∫ u : ℝ, ∫ t : ℝ, w R t * w 1 u * (F t + F (t-u))) ≤ K * L^(-D)*R := by
  let U := 2*C_beta+A0+20
  have hU : 0 ≤ U := by unfold U; linarith
  obtain ⟨C,hred⟩ := weighted_reduction
  have hlog : Filter.Tendsto (fun H : ℕ => Real.log (H:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hf := DeltaShift.MA.full hGRH (D := D+1) (A1 := U+D+1) hε hε' hA hCb
    (by linarith) (by linarith) hk
  filter_upwards [hf,hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop C] with H hf hL hC
  intro L h q M N Z hh hp hq hqL hqN hM hN hm hMN hZ hz P hV h₀ hpr hprod hunit
    β j a ω R hβ hβ' hω hR hreq F K
  have hb := hf h q M N Z hh hp hq hqL hqN hM hN hm hMN hZ hz P hV h₀ hpr
    hprod hunit β j a ω R hβ hβ' hω hR hreq
  exact hred L R K U D hL hC hR (by unfold K; positivity) hU hD F
    (pwr_continuous P h (q*h) M N Z j q a ω β)
    (pwr_nonneg P h (q*h) M N Z j q a ω β)
    (pwr_bounded P h (q*h) M N Z j q a ω β)
    hb.1 hb.2

end MA
open CU.ShortMajor

theorem major_arc_short (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {ε A0 C_beta A_maj : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hA0 : 1 ≤ A0) (hCb : 0 ≤ C_beta) (hAmaj : 1 ≤ A_maj) {k : ℕ} (hk : 1 ≤ k) :
    ∃ H₀ : ℕ, 100 ≤ H₀ ∧
      ∀ (H X h M N : ℕ) (P : GoldbachQuasiRh.PrimePoolData k) (β : ℕ → ℂ) (j : ℤ),
        H₀ ≤ H → h ∣ H → 1 ≤ h → h ≤ X → X ≤ H →
        (H : ℝ) * Real.exp (-((Real.log (H : ℝ)) ^ (3 / 5 : ℝ))) ≤ (X : ℝ) →
        1 ≤ M → 1 ≤ N → M * N ≤ X →
        (X : ℝ) / (Real.log (H : ℝ)) ^ (A_maj + 5) ≤ ((M * N : ℕ) : ℝ) →
        h ≤ M * N →
        (X : ℝ) ^ (1 / 50 : ℝ) ≤ (M : ℝ) →
        (X : ℝ) ^ (1 / 50 : ℝ) ≤ (N : ℝ) →
        (∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) →
        (∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i) →
        (∀ i : Fin k, ∀ p ∈ P.pool i,
          p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        ‖majSum P h M N ⌊Real.exp ((Real.log (H : ℝ)) ^ (1-ε/8))⌋₊ j A0 (Real.log (H : ℝ)) β‖ ≤
          (X : ℝ) * (2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (-A_maj) := by
  let D := A_maj + 8*A0 + 2
  have hD : 1 ≤ D := by dsimp [D]; linarith
  obtain ⟨C,_,hherm⟩ := CU.MA.hermitian_major_bound
  have he := MA.weighted hGRH hε0 hε1 hA0 hCb hD hk
  obtain ⟨H₀,h₀⟩ := eventually_atTop.mp ((eventually_limits hε0 A0 C).and he)
  refine ⟨max 100 H₀,le_max_left _ _,?_⟩
  intro H X h M N P β j hH hhdvd hh hhX hXH hX hM hN hMN _hlarge hhMN hMge hNge
    hVeq hVlo hpool hβ hβcop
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
    have h0 : majSum P h M N Z j A0 L β = 0 := by
      unfold majSum
      rw [mul_eq_zero]
      right
      refine sum_eq_zero fun a ha => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ?_
      rw [hex_jv a ha]
      simp
    rw [h0,norm_zero]
    positivity
  have hY := CU.ShortMajor.active hk P hl (fun i p hp => (hpool i p hp).2.1) hex_jv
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
    hz8 (Nat.floor_le (Real.exp_nonneg _)) P hVeq (hVlo ⟨0,hk⟩)
    hpc hcop_b (fun _ hm hmh hw =>
      coprime_m hq1 hqZ (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1) hmh hw)
    β j (a:ℤ) ω R hβ hβcop hω' hr rfl

end DeltaShift
end
