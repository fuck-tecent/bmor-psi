import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuShortMajorAux
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWeighted
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuResidue

/-!
Adapted from Goldbach-Proofs contributors, Apache-2.0,
ChowlaTypicalLiouvilleCancellation.lean, ChowlaMajor.major_arc_chowla_bound.
Here the modulus h divides H. We use membership in the original pools at H
to obtain coprimality with q * H for the weighted estimate.
-/

open Finset ArithmeticFunction ChowlaMajor Filter
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU
namespace ShortMajor

lemma active {k : ℕ} (hk : 1 ≤ k) (P : GoldbachQuasiRh.PrimePoolData k)
    {ε A C L : ℝ} {j : ℤ} (hl : Limits ε A C L)
    (hlo : ∀ i : Fin k, ∀ p ∈ P.pool i, Real.exp (L^(ε/8)) < (p:ℝ))
    (hj : ∃ b ∈ prodSet P, GoldbachVaughan.jv j b ≠ 0) :
    8 * (L ^ A) ^ 3 < (2:ℝ)^j := by
  obtain ⟨b,hb,hjv⟩ := hj
  have h0v := GoldbachVaughan.q0v hjv
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hb
  have hf' : ∀ i, f i ∈ P.pool i := Fintype.mem_piFinset.mp hf
  have hd : f ⟨0,hk⟩ ∣ ∏ i : Fin k, f i := Finset.dvd_prod_of_mem f (mem_univ _)
  have hp : 0 < ∏ i : Fin k, f i := Finset.prod_pos fun i _ => (P.prime_mem i _ (hf' i)).pos
  have hb0 := (hlo ⟨0,hk⟩ _ (hf' ⟨0,hk⟩)).trans_le (Nat.cast_le.mpr (Nat.le_of_dvd hp hd))
  have hLpos := zero_lt_one.trans_le hl.one
  have hpow3 : (L ^ A) ^ 3 * L = L ^ (3 * A + 1) := by
    rw [← Real.rpow_natCast (L ^ A), ← Real.rpow_mul hLpos.le, ← Real.rpow_add_one hLpos.ne']
    congr 1
    push_cast
    ring
  have h32 : 32 * (L ^ A) ^ 3 < 64 * L ^ (3 * A + 1) := by
    rw [← hpow3]
    nlinarith only [pow_pos (Real.rpow_pos_of_pos hLpos A) 3, hl.one]
  linarith only [h0v.2.2,hb0,hl.prime,h32]

lemma pool_coprime {k q H : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) {ε L : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hLH : Real.exp L = H) (hq : 1 ≤ q)
    (hsmall : (q:ℝ) < Real.exp (L^(ε/8)))
    (hpools : ∀ i : Fin k, ∃ j₀, P.pool i = ChowlaPoolTypeI.poolH ε H j₀)
    (hpool : ∀ i : Fin k, ∀ p ∈ P.pool i, Real.exp (L^(ε/8)) < (p:ℝ) ∧
      (p:ℝ) ≤ Real.exp (L^(1/2-ε/8))) :
    ∀ i : Fin k, ∀ p ∈ P.pool i,
      p.Coprime (q*H) ∧ Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H := by
  intro i p hp
  obtain ⟨hlo,hhi⟩ := hpool i p hp
  have hpr := P.prime_mem i p hp
  have hpq : q < p := by exact_mod_cast hsmall.trans hlo
  have hpcq := hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hpq)
  obtain ⟨j₀,hj₀⟩ := hpools i
  have hpj : p ∈ ChowlaPoolTypeI.poolH ε H j₀ := by rw [← hj₀]; exact hp
  have hpcH := hpr.coprime_iff_not_dvd.mpr (mem_filter.mp hpj).2.2
  refine ⟨hpcq.mul_right hpcH,hlo,?_⟩
  have hupper := (Real.rpow_le_rpow_of_exponent_le hL
    (by linarith : 1/2-ε/8 ≤ 1)).trans_eq (Real.rpow_one L)
  exact_mod_cast (hhi.trans (Real.exp_le_exp.mpr hupper)).trans_eq hLH

end ShortMajor
open ShortMajor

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
        (∀ i : Fin k, ∃ j₀, P.pool i = ChowlaPoolTypeI.poolH ε H j₀) →
        (∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1 : ℝ) / (p : ℝ)) →
        (∀ i : Fin k, (1 / 8 : ℝ) ≤ P.V i) →
        (∀ i : Fin k, ∀ p ∈ P.pool i,
          p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ (Real.log (H : ℝ)) ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        ‖majSum P h M N ⌊Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 16))⌋₊ j A0 (Real.log (H : ℝ)) β‖ ≤
          (X : ℝ) * (2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (-A_maj) := by
  let D := A_maj + 8*A0 + 2
  have hD : 1 ≤ D := by dsimp [D]; linarith
  obtain ⟨C,_,hherm⟩ := MA.hermitian_major_bound
  have he := MA.weighted hGRH hε0 hε1 hA0 hCb hD hk
  obtain ⟨H₀,h₀⟩ := eventually_atTop.mp ((eventually_limits hε0 A0 C).and he)
  refine ⟨max 100 H₀,le_max_left _ _,?_⟩
  intro H X h M N P β j hH hhdvd hh hhX hXH hX hM hN hMN _hlarge hhMN hMge hNge
    hpools hVeq hVlo hpool hβ hβcop
  obtain ⟨hl,hweight⟩ := h₀ H ((le_max_right 100 _).trans hH)
  have hHpos : 0 < (H:ℝ) := Nat.cast_pos.mpr (hh.trans (hhX.trans hXH))
  set L := Real.log (H:ℝ)
  set Y := (2:ℝ)^j
  let V := ∏ i : Fin k, P.V i
  set Z := ⌊Real.exp (L^(1/2-ε/16))⌋₊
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
  have hY := active hk P hl (fun i p hp => (hpool i p hp).2.1) hex_jv
  have hxl := hl.x_lower (X := (X:ℝ)) (by rw [Real.exp_log hHpos]; exact hX)
  let R := (M:ℝ)*N/h
  have hr : 1 ≤ R := (one_le_div (Nat.cast_pos.mpr hh)).mpr (by exact_mod_cast hhMN)
  let B := (Y*V)^2 * ((M:ℝ)*N) * L^(-D) * R
  have hB : 0 ≤ B := by unfold B; positivity
  refine le_trans (hherm P (Z := Z) hh hM hN j (A0 := A0) (L_maj := L) (R := R)
    (Real.one_le_rpow hl.one (by linarith)) hY rfl hr β B hB ?_)
    (pay (D := A_maj) (T := (M:ℝ)*N) (X := (X:ℝ)) hl hv hy hr
      (by positivity) (by exact_mod_cast hMN))
  intro q hq a _ha ω hω
  have hq1 := (mem_Icc.mp hq).1
  have hqle : (q:ℝ) ≤ L^A0 := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans
    (Nat.floor_le (by positivity))
  have hqN : q ≤ N := by exact_mod_cast hqle.trans (hl.column.trans (hxl.trans hNge))
  obtain ⟨hz8,hsmall,hz⟩ := hl.z_bounds hε1 hA0
  have hqZ : q ≤ Z := Nat.le_floor ((hqle.trans hsmall.le).trans hz)
  have hpc := pool_coprime P hε0 hl.one (Real.exp_log hHpos) hq1
    (hqle.trans_lt hsmall) hpools (fun i p hp => (hpool i p hp).2)
  have hcop_b : ∀ b ∈ prodSet P, b.Coprime (q*h) := fun _ hb =>
    (prodSet_mem_props P (fun i p hp =>
      Nat.Coprime.of_dvd_right (Nat.mul_dvd_mul_left q hhdvd) (hpc i p hp).1) hb).2
  have hω' : |ω| ≤ 2*L^A0 := abs_le.mpr ⟨by linarith only [hω.1], hω.2⟩
  exact hweight h q M N Z hhdvd hh hq1 hqle hqN hM hN (hxl.trans hMge) (hMN.trans hXH)
    hz8 (Nat.floor_le (Real.exp_nonneg _)) P hVeq (hVlo ⟨0,hk⟩) (hpools ⟨0,hk⟩)
    hpc hcop_b (fun _ hm hmh hw =>
      coprime_m hq1 hqZ (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1) hmh hw)
    β j (a:ℤ) ω R hβ hβcop hω' hr rfl

end CU
end
