import Conjectures.Goldbach.Anon03Single.AsTwoAbsorb
import Conjectures.Goldbach.Anon03Single.AsTwoArcs
import Conjectures.Goldbach.Anon03Single.AsTwoScales
import Conjectures.Goldbach.Anon03Single.AsInner
import Conjectures.Goldbach.Anon03Single.AsPool
import Conjectures.Goldbach.Anon03Single.AsMertens
import Conjectures.Goldbach.Anon03Single.AsTotal

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, ChowlaLiouvilleUniformShifts.CuTypicalCore
and ChowlaTypicalLiouvilleCancellation. The two arcs here apply on every subpool.
-/

open Finset Filter ArithmeticFunction ChowlaPoolTypeI
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ASingle.TI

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

theorem typeTwo : TypeTwo := by
  intro ε B A hε hε' hB hA
  let C_beta := A + 15
  let A_box := 2 * C_beta + 2 * A + 30
  let A_pos := 2 * A_box + 2 * A + 40
  have hCb : 1 ≤ C_beta := by dsimp only [C_beta]; linarith
  have hAbox : 1 ≤ A_box := by dsimp only [A_box]; linarith
  have hApos : 1 ≤ A_pos := by dsimp only [A_pos]; linarith
  have hCb₀ := zero_le_one.trans hCb
  obtain ⟨k, hk, A0, harcs⟩ := arcs_two hε hε' hB hApos hCb₀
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
  intro X h hv F σ hF _ J hJ Avoid _ hdisj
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
  exact (ASingle.typeII_total_bound (A0 := A0) (z := Zed ε H)
    hε hH hX hv.1 hhX hv.2.2.2.2 hS hW4 hWW hWge hW0W hprod
    (zero_lt_one.trans_le hApos) hCb₀ hAbox hL4 hT hκW rfl P hVeq hV
    (fun i p hp => ⟨(hpool i p hp).1, (hpool i p hp).2.1, hp2 i p hp⟩)
    h4 ha (masked ε H F J Avoid) σ (masked ε H F (J \ J_ram) Avoid)
    (hex F σ hF Avoid hdisj) hMaj hMin).trans (hc X h hv)

end ASingle.TI
