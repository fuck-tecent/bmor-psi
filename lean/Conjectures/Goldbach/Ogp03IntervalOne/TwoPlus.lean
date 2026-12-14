import Conjectures.Goldbach.Anon03Double.Defs
import Conjectures.Goldbach.Anon03Double.Major
import Conjectures.Goldbach.Anon03Double.Minor
import Conjectures.Goldbach.Anon03Single.AsSub
import Conjectures.Goldbach.Anon03Double.Total
import Conjectures.Goldbach.Anon03Single.AsTwoAbsorb
import Conjectures.Goldbach.Anon03Single.AsTwoScales
import Conjectures.Goldbach.Anon03Single.AsPool
import Conjectures.Goldbach.Anon03Single.AsMertens
import Conjectures.Goldbach.Ogp03IntervalOne.Terms
import Conjectures.Goldbach.Ogp03IntervalOne.MajorPlus
import Conjectures.Goldbach.Ogp03IntervalOne.TotalPlus
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Double.Two.
On the minor arcs use the inclusion of the rough supports.
-/

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors,
Anon03Single.AsTwoArcs,
Anon03Single.AsTwo.

In the positive translate the quotient contributes at +q. The dyadic range
can reach 2X, and the resulting interpolation factor remains bounded by 3.
-/

section
open ASingle
open Finset Filter ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace Ogp.Fwd
open ASingle
open ASingle.TI (Valid Zed Cut Wall absorb_two scales_two)
open ASingle.TI (Valid Zed)

lemma arcs_two {ε B A_pos C_beta : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hB : 0 < B)
    (hApos : 1 ≤ A_pos) (hCb : 0 ≤ C_beta) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ A0 : ℝ, ∀ᶠ H : ℕ in atTop,
    ∀ X h : ℕ, Valid B H X h →
    let W₀ := ⌈(X : ℝ) ^ (1 / 50 : ℝ)⌉₊
    h ≤ W₀ → h ≤ X →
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
        ‖ADouble.MA.majSum Q h M N (bigZ ε H) j A0 L β‖ ≤ (X : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) ∧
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
        ‖ADouble.Min.minorSum Q h M N α β j A0 L‖ ≤ ((M * N : ℕ) : ℝ) * (2 : ℝ) ^ j * L ^ (-A_pos)) := by
  have hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := fun q _ χ z _ hpos hlt hzero =>
    (New.zeros_on_line New.grh q χ z hpos hlt hzero).le
  obtain ⟨k,hk,A0,hA0,H₁,_,hmin⟩ := ADouble.minor_arc_chowla_bound
    hε0 hε1 (zero_lt_one.trans_le hApos) zero_le_one hCb
  obtain ⟨H₂,_,hmaj⟩ := Ogp.Fwd.major_arc_short hGRH hε0 hε1 hA0 hCb hApos hk B hB
  refine ⟨k,hk,A0,?_⟩
  filter_upwards [eventually_ge_atTop H₁, eventually_ge_atTop H₂, big_lower hε0 hε1]
    with H hH₁ hH₂ ⟨_,hsub,_⟩
  intro X h hvalid W₀ hhW hhX P lam hpool hlo hsep hcard hlam
  obtain ⟨hh,hdiv,hhB,hX,hXH⟩ := hvalid
  have hW : (X : ℝ) ^ (1 / 50 : ℝ) ≤ (W₀ : ℝ) := Nat.le_ceil _
  have hWpos : 1 ≤ W₀ := hh.trans hhW
  constructor
  · intro Q hQ L M N β j hM hN hMN hlarge hβ hcβ _
    have hmn : h ≤ M * N := (hhW.trans hM).trans
      (Nat.le_mul_of_pos_right M (hWpos.trans hN))
    exact hmaj H X h M N Q β j hH₂ hdiv hh hhX hXH hX
      (hWpos.trans hM) (hWpos.trans hN) hMN hlarge hmn
      (hW.trans (Nat.cast_le.mpr hM)) (hW.trans (Nat.cast_le.mpr hN))
      hhB hQ.val (fun i => (hQ.bd i).1) (fun i p hp => hpool i p (hQ.sub i hp)) hβ hcβ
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

end Ogp.Fwd
end
end

section
open ASingle
open Finset Filter ArithmeticFunction ChowlaPoolTypeI
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace Ogp.Fwd
open ASingle
open ASingle.TI (Valid Zed Cut Wall absorb_two scales_two)
open ASingle.TI (Valid Zed Cut Wall absorb_two scales_two)

private lemma pool_sizes_two {L ε : ℝ} {k W₀ : ℕ} (hε : 0 < ε) (hL : 1 ≤ L)
    (hlarge : 200 + (k : ℝ) ≤ L ^ (1 / 2 : ℝ))
    (hW : Real.exp (L / 100) ≤ W₀)
    (P : GoldbachQuasiRh.PrimePoolData k)
    (hpool : ∀ i, ∀ p ∈ P.pool i, (p : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 8))) :
    (∀ i, ∀ p ∈ P.pool i, p ^ 2 ≤ W₀) ∧
    (∀ a ∈ ChowlaMinor.prodSet P, a < 2 ^ (⌊2 * L⌋₊ + 1)) := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hB : (200 + (k : ℝ)) * L ^ (1 / 2 - ε / 8) ≤ L := by
    calc
      _ ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 - ε / 8) :=
        mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ ≤ L ^ (1 : ℝ) := by
        rw [← Real.rpow_add hLpos]
        exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      _ = _ := Real.rpow_one _
  have hnonneg : 0 ≤ L ^ (1 / 2 - ε / 8) := by positivity
  constructor
  · intro i p hp
    have hs : 2 * L ^ (1 / 2 - ε / 8) ≤ L / 100 := by
      linarith only [hB, mul_nonneg (Nat.cast_nonneg k) hnonneg]
    have hp' : (p : ℝ) ^ 2 ≤ W₀ := by
      calc
        _ ≤ (Real.exp (L ^ (1 / 2 - ε / 8))) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg p) (hpool i p hp) 2
        _ = Real.exp (2 * L ^ (1 / 2 - ε / 8)) := by
          rw [← Real.exp_nat_mul]
          push_cast
          rfl
        _ ≤ _ := (Real.exp_le_exp.mpr hs).trans hW
    exact_mod_cast hp'
  intro a ha
  rcases mem_image.mp ha with ⟨tup, htup, rfl⟩
  have hmem := Fintype.mem_piFinset.mp htup
  have hprod : ((∏ i : Fin k, tup i : ℕ) : ℝ) ≤ Real.exp L := by
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _i : Fin k, Real.exp (L ^ (1 / 2 - ε / 8)) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hpool i _ (hmem i))
      _ ≤ _ := by
        rw [prod_const, card_fin, ← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by linarith only [hB, hnonneg])
  have hgt : 2 * L < ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
  have hmul : L < ((⌊2 * L⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 := by
    nlinarith only [hgt, Real.log_two_gt_d9, hLpos]
  rw [← Real.log_pow (2 : ℝ) (⌊2 * L⌋₊ + 1)] at hmul
  have hexp := Real.exp_lt_exp.mpr hmul
  rw [Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (⌊2 * L⌋₊ + 1))] at hexp
  exact_mod_cast hprod.trans_lt hexp

private lemma pool_mass_two {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ j, (1 / 4 : ℝ) ≤ (∑ p ∈ poolH ε H j, (1 : ℝ) / p) ∧
      (∑ p ∈ poolH ε H j, (1 : ℝ) / p) ≤ 3 := by
  have hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := fun Q _ χ z _ hpos hlt hzero =>
    (New.zeros_on_line New.grh Q χ z hpos hlt hzero).le
  obtain ⟨H₀, _, hu⟩ := poolH_mertens hGRH he
  filter_upwards [ASingle.mertens he he', eventually_ge_atTop H₀] with H h hl j
  exact ⟨h j, (hu H hl j).2⟩

theorem typeTwo : Ogp.TypeTwo true := by
  intro ε B A hε hε' hB hA
  let C_beta := A + 15
  let A_box := 2 * C_beta + 2 * A + 30
  let A_pos := 2 * A_box + 2 * A + 40
  have hCb : 1 ≤ C_beta := by dsimp only [C_beta]; linarith
  have hAbox : 1 ≤ A_box := by dsimp only [A_box]; linarith
  have hApos : 1 ≤ A_pos := by dsimp only [A_pos]; linarith
  have hCb₀ := zero_le_one.trans hCb
  obtain ⟨k, hk, A0, harcs⟩ := Ogp.Fwd.arcs_two hε hε' hB hApos hCb₀
  refine ⟨k, hk, ?_⟩
  have hcost := absorb_two hε hε' hB hA k hk
  dsimp only at hcost
  have hlog : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp hlog
  have hpow := (tendsto_rpow_atTop (by positivity : 0 < ε / 8)).comp hlog
  filter_upwards [eventually_ge_atTop 100, pool_mass_two hε hε',
    scales_two hε hε' hB hApos hAbox, harcs, hcost, hlog.eventually_ge_atTop 4,
    hlim.eventually_ge_atTop (200 + (k : ℝ)), hpow.eventually_ge_atTop 3]
    with H hH hm hsc har hc hL4 hlarge hLε
  intro ρ X h hv F σ hF _ J hJ Avoid _ hdisj
  let L := Real.log (H : ℝ)
  let W₀ := ⌈(X : ℝ) ^ (1 / 50 : ℝ)⌉₊
  obtain ⟨hX, hhX, hS, hW4, hWW, hW0W, hprod, hκW, hXL, hhW⟩ := hsc X h hv
  obtain ⟨P, lam, J_ram, _, _, hVeq, hV, hpool, hlo, hsep, hcard, hlam, hex⟩ :=
    ASingle.build_pool_data_of_3k hε hε' (by omega) hv.2.1 hk J hJ hm
  obtain ⟨hMaj, hMin⟩ := har X h hv hhW hhX P lam hpool hlo hsep hcard hlam
  have hL : 1 ≤ L := le_trans (by norm_num : (1:ℝ) ≤ 4) hL4
  have hWge : (X : ℝ) ^ (1 / 50 : ℝ) ≤ (W₀ : ℝ) := Nat.le_ceil _
  obtain ⟨hp2, ha⟩ := pool_sizes_two hε hL hlarge (hXL.trans hWge) P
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
  exact (Ogp.Fwd.typeII_total_bound (A0 := A0) (z := bigZ ε H)
    hε hH hX hv.1 hhX hv.2.2.2.2 hS hW4 hWW hWge hW0W hprod
    (zero_lt_one.trans_le hApos) hCb₀ hAbox hL4 hT hκW rfl P hVeq hV
    (fun i p hp => ⟨(hpool i p hp).1, (hpool i p hp).2.1, hp2 i p hp⟩)
    h4 ha (masked ε H F J Avoid) σ (masked ε H F (J \ J_ram) Avoid)
    (hex F σ hF Avoid hdisj) hMaj hMin).trans (hc X h hv)

end Ogp.Fwd
end
end
