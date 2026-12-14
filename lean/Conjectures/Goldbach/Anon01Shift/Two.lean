import Conjectures.Goldbach.Anon01Shift.One
import Conjectures.Goldbach.Anon01Shift.Short
import Conjectures.Goldbach.Anon01Shift.Long
import Conjectures.Goldbach.Ogp03IntervalOne.TwoMinus

/- SPDX-License-Identifier: Apache-2.0
Adapted from Ogp03IntervalOne.TwoMinus by Goldbach-Proofs contributors.
Split according to the shift relative to the product of the two lengths. -/
open Finset Filter ArithmeticFunction ChowlaPoolTypeI Ogp ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
open ASingle.TI (Zed)
namespace DeltaShift

lemma arcs_two {ε A_pos C_beta : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hApos : 1 ≤ A_pos) (hCb : 0 ≤ C_beta) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ A0 : ℝ, ∀ᶠ H : ℕ in atTop,
    ∀ X h : ℕ, Moves H X h →
    let W₀ := ⌈(X : ℝ) ^ (1 / 50 : ℝ)⌉₊
    ∀ (P : GoldbachQuasiRh.PrimePoolData k) (lam : Fin k → ℝ),
      (∀ i : Fin k, ∀ p ∈ P.pool i,
        p.Coprime h ∧ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 2 - ε / 8))) →
      (∀ i : Fin k, (Real.log (H : ℝ)) ^ (ε / 8) ≤ lam i) →
      (∀ i1 i2 : Fin k, i1 < i2 → 8 * lam i1 ≤ lam i2) →
      (∀ i : Fin k, ((P.pool i).card : ℝ) ≤ Real.exp (2 * lam i)) →
      (∀ i : Fin k, ∀ p ∈ P.pool i, Real.exp (lam i) ≤ (p : ℝ)) →
    (∀ Q, SubPool Q P →
      let L : ℝ := Real.log (H : ℝ)
      ∀ (M N : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W₀ ≤ M → W₀ ≤ N → M * N ≤ X →
        (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ L ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ChowlaMajor.majSum Q h M N (bigZ ε H) j A0 L β‖ ≤ (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) ∧
    (∀ Q, SubPool Q P →
      let L : ℝ := Real.log (H : ℝ)
      let α : ℕ → ℂ := fun m =>
        (if m.Coprime h then (1 : ℂ) else 0) * ((moebius m : ℤ) : ℂ) * GoldbachQuasiRh.q25 (bigZ ε H) m
      ∀ (M N : ℕ) (β : ℕ → ℂ) (j : ℤ),
        W₀ ≤ M → W₀ ≤ N → M * N ≤ X →
        (X : ℝ) / L ^ (A_pos + 5) ≤ ((M * N : ℕ) : ℝ) →
        (∀ n ∈ Ioc N (2 * N), ‖β n‖ ≤ L ^ C_beta) →
        (∀ n ∈ Ioc N (2 * N), β n ≠ 0 → n.Coprime h) →
        j ∈ Icc (-1 : ℤ) ((⌊2 * L⌋₊ + 1 : ℕ) : ℤ) →
        ‖ChowlaMinor.minorSum Q h M N α β j A0 L‖ ≤ ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) := by
  have hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := fun q _ χ z _ hpos hlt hzero =>
    (New.zeros_on_line New.grh q χ z hpos hlt hzero).le
  obtain ⟨k,hk,A0,hA0,H₁,_,hmin⟩ := CU.minor_arc_chowla_bound
    hε0 hε1 (zero_lt_one.trans_le hApos) zero_le_one hCb
  obtain ⟨H₂,_,hmaj⟩ := DeltaShift.major_arc_short hGRH hε0 hε1 hA0 hCb hApos hk
  obtain ⟨H₃,_,hlong⟩ := DeltaShift.major_arc_long hGRH hε0 hε1 hA0 hCb hApos hk
  refine ⟨k,hk,A0,?_⟩
  filter_upwards [eventually_ge_atTop H₁, eventually_ge_atTop H₂, eventually_ge_atTop H₃,
    Ogp.big_lower hε0 hε1]
    with H hH₁ hH₂ hH₃ ⟨_,hsub,_⟩
  intro X h hvalid W₀ P lam hpool hlo hsep hcard hlam
  obtain ⟨hh,hdiv,hhX,hX,hXH⟩ := hvalid
  have hW : (X : ℝ) ^ (1 / 50 : ℝ) ≤ (W₀ : ℝ) := Nat.le_ceil _
  have hX0 := hh.trans hhX
  have hWpos : 1 ≤ W₀ := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact (Nat.ceil_pos.mpr (by positivity : 0 < (X : ℝ) ^ (1 / 50 : ℝ))).ne'
  constructor
  · intro Q hQ L M N β j hM hN hMN hlarge hβ hcβ _
    rcases le_total h (M*N) with hmn|hmn
    · exact hmaj H X h M N Q β j hH₂ hdiv hh hhX hXH hX
        (hWpos.trans hM) (hWpos.trans hN) hMN hlarge hmn
        (hW.trans (Nat.cast_le.mpr hM)) (hW.trans (Nat.cast_le.mpr hN))
        hQ.val (fun i => (hQ.bd i).1) (fun i p hp => hpool i p (hQ.sub i hp)) hβ hcβ
    · exact hlong H X h M N Q β j hH₃ hdiv hh hhX hXH hX
        (hWpos.trans hM) (hWpos.trans hN) hMN hlarge hmn
        (hW.trans (Nat.cast_le.mpr hM)) (hW.trans (Nat.cast_le.mpr hN))
        hQ.val (fun i => (hQ.bd i).1) (fun i p hp => hpool i p (hQ.sub i hp)) hβ hcβ
  · intro Q hQ L α M N β j hM hN hMN hlarge hβ hcβ _
    refine hmin H X h M N Q lam α β j hH₁ hh hhX hXH hX
      (hWpos.trans hM) (hWpos.trans hN) hlarge (by omega)
      (hW.trans (Nat.cast_le.mpr hM)) (hW.trans (Nat.cast_le.mpr hN))
      hQ.val hQ.bd (fun i p hp => hpool i p (hQ.sub i hp)) hlo hsep
      (fun i => (Nat.cast_le.mpr (card_le_card (hQ.sub i))).trans (hcard i))
      (fun i p hp => hlam i p (hQ.sub i hp)) ?_ ?_ hβ hcβ
    · intro m _
      dsimp only [α]
      rw [norm_mul, norm_mul]
      have hm : ‖((moebius m : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
      unfold GoldbachQuasiRh.q25
      split_ifs <;> simp only [norm_zero, norm_one, zero_mul, mul_zero, one_mul, mul_one] <;>
        first | exact hm | exact zero_le_one
    · intro m _ hm
      dsimp only [α] at hm
      constructor
      · by_contra hnc
        simp [hnc] at hm
      · change ∀ p ∈ m.primeFactors, Zed ε H < p
        suffices hn : ∀ p ∈ m.primeFactors, bigZ ε H < p from
          fun p hp => hsub.trans_lt (hn p hp)
        by_contra hrough
        rw [GoldbachQuasiRh.q25, ite_eq_right hrough, mul_zero] at hm
        exact hm rfl

end DeltaShift
end

open Finset Filter ArithmeticFunction ChowlaPoolTypeI Ogp ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
open ASingle.TI (Zed Cut Wall absorb_two scales_two)
open private Ogp.Bwd.pool_mass_two from Conjectures.Goldbach.Ogp03IntervalOne.TwoMinus
open private Ogp.Bwd.pool_sizes_two from Conjectures.Goldbach.Ogp03IntervalOne.TwoMinus
namespace DeltaShift

theorem type_two {ε A : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hA : 0 < A) :
    ∃ k : ℕ, 1 ≤ k ∧ MoveTest (@Ogp.second false) ε A k := by
  let C_beta := A + 15
  let A_box := 2 * C_beta + 2 * A + 30
  let A_pos := 2 * A_box + 2 * A + 40
  have hCb : 1 ≤ C_beta := by dsimp only [C_beta]; linarith
  have hAbox : 1 ≤ A_box := by dsimp only [A_box]; linarith
  have hApos : 1 ≤ A_pos := by dsimp only [A_pos]; linarith
  have hCb₀ := zero_le_one.trans hCb
  obtain ⟨k, hk, A0, harcs⟩ := arcs_two hε hε' hApos hCb₀
  refine ⟨k, hk, ?_⟩
  have hcost := absorb_two hε hε' zero_lt_one hA k hk
  dsimp only at hcost
  have hlog : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp hlog
  have hpow := (tendsto_rpow_atTop (by positivity : 0 < ε / 8)).comp hlog
  filter_upwards [eventually_ge_atTop 100, Ogp.Bwd.pool_mass_two hε hε',
    scales_two hε hε' zero_lt_one hApos hAbox, harcs, hcost, hlog.eventually_ge_atTop 4,
    hlim.eventually_ge_atTop (200 + (k : ℝ)), hpow.eventually_ge_atTop 3]
    with H hH hm hsc har hc hL4 hlarge hLε
  intro ρ X h hv F σ hF _ J hJ Avoid _ hdisj
  let L := Real.log (H : ℝ)
  let W₀ := ⌈(X : ℝ) ^ (1 / 50 : ℝ)⌉₊
  have hscale := hv.scales (by linarith)
  have hhX := hv.2.2.1
  obtain ⟨hX, _, hS, hW4, hWW, hW0W, hprod, hκW, hXL, _⟩ := hsc X 1 hscale
  obtain ⟨P, lam, J_ram, _, _, hVeq, hV, hpool, hlo, hsep, hcard, hlam, hex⟩ :=
    ASingle.build_pool_data_of_3k hε hε' (by omega) hv.2.1 hk J hJ hm
  obtain ⟨hMaj, hMin⟩ := har X h hv P lam hpool hlo hsep hcard hlam
  have hL : 1 ≤ L := le_trans (by norm_num : (1:ℝ) ≤ 4) hL4
  have hWge : (X : ℝ) ^ (1 / 50 : ℝ) ≤ (W₀ : ℝ) := Nat.le_ceil _
  obtain ⟨hp2, ha⟩ := Ogp.Bwd.pool_sizes_two hε hL hlarge (hXL.trans hWge) P
    (fun i p hp => (hpool i p hp).2.2)
  have hT : 2 ≤ ⌊L ^ C_beta⌋₊ := by
    apply Nat.le_floor
    calc
      ((2 : ℕ) : ℝ) ≤ L := (by norm_num : ((2:ℕ):ℝ) ≤ 4).trans hL4
      _ ≤ L ^ C_beta := (Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le hL hCb)
  have h4 : 4 ≤ Real.exp (L ^ (ε / 8)) := by
    change 3 ≤ L ^ (ε / 8) at hLε
    linarith only [hLε, Real.add_one_le_exp (L ^ (ε / 8))]
  exact (Ogp.Bwd.typeII_total_bound (A0 := A0) (z := bigZ ε H)
    hε hH hX hv.1 hhX hv.2.2.2.2 hS hW4 hWW hWge hW0W hprod
    (zero_lt_one.trans_le hApos) hCb₀ hAbox hL4 hT hκW rfl P hVeq hV
    (fun i p hp => ⟨(hpool i p hp).1, (hpool i p hp).2.1, hp2 i p hp⟩)
    h4 ha (masked ε H F J Avoid) σ (masked ε H F (J \ J_ram) Avoid)
    (hex F σ hF Avoid hdisj) hMaj hMin).trans (hc X 1 hscale)

end DeltaShift
end
