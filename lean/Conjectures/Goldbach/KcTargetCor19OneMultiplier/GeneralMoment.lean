import Mathlib
import Conjectures.Goldbach.KcTargetCor110ShortList.SubsetMoment
import Conjectures.Goldbach.KcTargetCor19OneMultiplier.GeneralGram

namespace GoldbachCor19

open Classical Finset Filter KcThm26 ChowlaRMC ChowlaRUON
open GoldbachAppendixC GoldbachAppendixC.Pure GoldbachCor110
open KcThm26.CM (VV Vj ScaleConditions)

noncomputable section

local instance (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

def kBinn (k : ℕ) (ι : ℝ) : ℝ :=
  400 * (k : ℝ) + 400 * ((k : ℝ) * ι / 2 + 1) + 2000

private theorem k_unlinked_scale_unif {A0 Binn L Y : ℝ} (hA0 : 1 ≤ A0)
    (hB : 10 * A0 + 4 ≤ Binn) (hL : 2 ≤ L) (hY : L ^ Binn ≤ 4 * Y) :
    2 * L ^ A0 ≤ Y ∧ Y ^ (-(1 : ℝ) / 10) ≤ L ^ (-A0) := by
  have hL1 : 1 ≤ L := by linarith
  have hpos : 0 < L := by linarith
  have hYbig : L ^ (10 * A0 + 2) ≤ Y := by
    have aux : 4 * L ^ (10 * A0 + 2) ≤ L ^ Binn := calc
      4 * L ^ (10 * A0 + 2) ≤ L ^ (2 : ℝ) * L ^ (10 * A0 + 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Real.rpow_two]; nlinarith
      _ = L ^ (2 + (10 * A0 + 2)) := (Real.rpow_add hpos _ _).symm
      _ ≤ L ^ Binn := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    linarith
  refine ⟨?_, ?_⟩
  · calc 2 * L ^ A0 ≤ L ^ (1 : ℕ) * L ^ A0 := by rw [pow_one]; gcongr
      _ = L ^ (1 + A0) := by rw [Real.rpow_add hpos, Real.rpow_one, pow_one]
      _ ≤ L ^ (10 * A0 + 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ ≤ Y := hYbig
  · have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hpos (10 * A0 + 2)) hYbig
      (by norm_num : -(1 : ℝ) / 10 ≤ 0)
    rw [← Real.rpow_mul hpos.le] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))

set_option maxHeartbeats 1800000 in
theorem sharp_unlinked_k_unif {k : ℕ} {θ₂ ι : ℝ} (hk : 7 ≤ k) (hθ0 : 0 < θ₂) (hθ1 : θ₂ ≤ 1 / 2)
    (hι0 : 0 < ι) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsupp : ∀ u, 5 ≤ |u| → ψ u = 0) :
    let rawExp := (k : ℝ) * ι / 2
    let A0 := rawExp + 1
    let Binn := kBinn k ι
    ∃ C : ℝ, 0 < C ∧ ∀ (P : KcThm26.CM.MomentParams),
      (∀ u, 0 ≤ P.η u ∧ P.η u ≤ 1) → P.ψ = ψ → P.k = k → P.A = A0 → 4 ≤ P.H →
      ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r →
      (∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) → 2 ≤ LL P.H →
      LL P.H ^ Binn ≤ 4 * (P.Y : ℝ) →
      Real.log (P.Y : ℝ) ≤ 4 * LL P.H ^ θ₂ →
      ∀ m, weightedBound P.weight (restrictKernel (sharpSource P) (P.diagMatrix m))
        (C * LL P.H ^ (-rawExp)) := by
  intro rawExp A0 Binn
  have hA0_ge1 : 1 ≤ A0 := by dsimp [A0, rawExp]; linarith [show (0 : ℝ) ≤ (k : ℝ) * ι / 2 by positivity]
  obtain ⟨C, hC, hbase⟩ := unlinked_main_unif (A₀ := A0) (by linarith) k ψ hψ hsupp
  refine ⟨10 * C, by positivity, ?_⟩
  intro P hηP hψP hpk hA hH sc hv hL hY hlog m
  let L := LL P.H
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hB : 10 * A0 + 4 ≤ Binn := by dsimp [Binn, kBinn, A0, rawExp]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨hbig, hsmall⟩ := k_unlinked_scale_unif hA0_ge1 hB hL hY
  have hV : 0 < VV P.lam P.H P.Jp := Finset.prod_pos fun j hj => by linarith [hv j hj]
  have hn : 0 ≤ 10 * C * L ^ (-rawExp) := by positivity
  refine restrict_weightedBound _ _ P.weight_nonneg _ hn ?_
  apply P.global_unlinked_bound m hH sc.dOne sc.card hV hn
  intro d _ hd _ v hv'
  have hyp := hbase P.η hηP P.lam P.H hH P.Jp (sc.card.trans hpk) hv P.M P.N₀ P.Y P.D
    sc.yOne (Real.one_le_rpow hL1 (by linarith)) hbig sc.dOne P.s sc.sRange P.t P.r
    sc.rRange d hd v hv'
  apply OpBound.mono (N := C * (L ^ (-A0) + (P.Y : ℝ) ^ (-(1 : ℝ) / 10)) *
    (Real.log (P.Y : ℝ) + 1))
  · intro f g
    simpa only [KcThm26.CM.unlinkKernel, hA, hψP, ChowlaRMC.det, Finset.sum_filter, mul_ite,
      mul_zero, mul_assoc, neg_sub] using hyp f g
  · have hy1 : (1 : ℝ) ≤ P.Y := by exact_mod_cast sc.yOne
    have h1 := Real.one_le_rpow hL1 hθ0.le
    have hlog' : Real.log (P.Y : ℝ) + 1 ≤ 5 * L ^ θ₂ := by
      change _ ≤ 5 * LL P.H ^ θ₂; linarith
    calc _ ≤ C * (L ^ (-A0) + L ^ (-A0)) * (5 * L ^ θ₂) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hC.le) hlog'
            (by linarith [Real.log_nonneg hy1]) (by positivity)
      _ = 10 * C * L ^ (-A0 + θ₂) := by rw [Real.rpow_add hLp]; ring
      _ ≤ 10 * C * L ^ (-rawExp) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [A0]; linarith)) (by positivity)

structure KModelDataUnif (k : ℕ) (θ₂ ι ϱ L : ℝ) (P : KcThm26.CM.MomentParams) : Prop where
  logEq : L = ChowlaRUON.LL P.H
  marks : P.k = k
  markRange : P.Jp = range k
  window : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1
  cutoff : P.ψ = KcThm26.cutoff0
  arc : P.A = (k : ℝ) * ι / 2 + 1
  hFour : 4 ≤ P.H
  scales : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r
  primeMass : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j
  yCap : 4 * P.Y ≤ P.H
  yLower : L ^ kBinn k ι ≤ 4 * (P.Y : ℝ)
  logY : Real.log (P.Y : ℝ) ≤ 4 * L ^ θ₂
  firstLower : kBinn k ι * Real.log L ≤ P.firstScale
  separation : ∀ j < k - 1, 7 * P.logScale j ≤ P.logScale (j + 1)
  jLow : L ^ ι ≤ (P.Jn : ℝ) + 1
  jHigh : (P.Jn : ℝ) ≤ L ^ ι
  memory : ((P.k * (2 * P.R) : ℕ) : ℝ) ≤ L
  rHigh : (P.R : ℝ) ≤ L ^ ϱ
  rLow : L ^ ϱ / 2 ≤ (P.R : ℝ)

private theorem k_raw_rows_budget_unif {k : ℕ} {θ₂ ι ϱ : ℝ} (hk : 7 ≤ k)
    (hι_lo : 98 / 100 ≤ ι) (hι_hi : ι ≤ 1) :
    let M0 := (k : ℝ) * ι / 2 + 1
    let Mmix := 2 * M0 + 2
    ∀ᶠ L : ℝ in atTop, ∀ (P : KcThm26.CM.MomentParams),
      KModelDataUnif k θ₂ ι ϱ L P →
      let m := P.k * (2 * P.R)
      (180 : ℝ) ^ P.k * P.rawSaving m ≤ L ^ (-M0) ∧
      (60 : ℝ) ^ P.k * (((m : ℝ) + 1) ^ P.k * (3 ^ P.k * ((10 : ℝ) ^ 14 * 30 ^ P.k *
        (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5))))) ≤ L ^ (-Mmix) ∧
      (180 : ℝ) ^ P.k * max 33 (P.rawSaving m) ≤ L ^ (2 : ℝ) := by
  intro M0 Mmix
  let Binn := kBinn k ι
  let K : ℝ := 60 ^ k * (2 : ℝ) ^ k * (3 ^ k * (10 ^ 14 * 30 ^ k * 2))
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (35 * (180 : ℝ) ^ k),
    eventually_ge_atTop (100 * (2 : ℝ) ^ k), eventually_ge_atTop (4 : ℝ)] with L hK hA hl h4
  intro P D m
  have hkr : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hm : (m : ℝ) ≤ L := D.memory
  have hmk : ((m : ℝ) + 1) ^ P.k ≤ (2 : ℝ) ^ k * L ^ (k : ℝ) := by
    rw [D.marks]
    calc ((m : ℝ) + 1) ^ k ≤ (2 * L) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = (2 : ℝ) ^ k * L ^ (k : ℝ) := by rw [mul_pow, Real.rpow_natCast]
  have hslot : L ^ ((k : ℝ) * ι) ≤ (P.slotNumber : ℝ) := by
    rw [KcThm26.CM.MomentParams.slotNumber, D.marks, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    calc L ^ ((k : ℝ) * ι) = (L ^ ι) ^ k := by
          rw [← Real.rpow_natCast (L ^ ι) k, ← Real.rpow_mul hp.le, mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) D.jLow k
  have hki : (686 / 100 : ℝ) ≤ (k : ℝ) * ι := by nlinarith
  have hms : (m : ℝ) / (P.slotNumber : ℝ) ≤ L ^ (-(M0 + 1)) := by
    calc (m : ℝ) / (P.slotNumber : ℝ) ≤ L / L ^ ((k : ℝ) * ι) :=
          div_le_div₀ hp.le hm (by positivity) hslot
      _ = L ^ (1 - (k : ℝ) * ι) := by rw [Real.rpow_sub hp, Real.rpow_one]
      _ ≤ L ^ (-(M0 + 1)) := Real.rpow_le_rpow_of_exponent_le h1 (by dsimp [M0]; linarith)
  have hexp : Real.exp (-P.firstScale / 4) ≤ L ^ (-(Binn / 4)) := by
    rw [Real.rpow_def_of_pos hp]
    exact Real.exp_le_exp.mpr (by linarith only [D.firstLower])
  have htail : 100 * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale / 4) ≤ L ^ (-(M0 + 1)) := by
    calc 100 * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale / 4)
        ≤ 100 * ((2 : ℝ) ^ k * L ^ (k : ℝ)) * L ^ (-(Binn / 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmk (by norm_num)) hexp (Real.exp_pos _).le (by positivity)
      _ = (100 * (2 : ℝ) ^ k) * (L ^ (k : ℝ) * L ^ (-(Binn / 4))) := by ring
      _ ≤ L * (L ^ (k : ℝ) * L ^ (-(Binn / 4))) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ ≤ L ^ (-(M0 + 1)) := by
          conv_lhs => lhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hp, ← Real.rpow_add hp]
          exact Real.rpow_le_rpow_of_exponent_le h1 (by dsimp [Binn, kBinn, M0]; linarith)
  have hsave : P.rawSaving m ≤ 2 * L ^ (-(M0 + 1)) := by
    unfold KcThm26.CM.MomentParams.rawSaving; linarith only [hms, htail]
  have hM0pos : 0 < M0 := by dsimp [M0]; linarith
  have hneg : L ^ (-(M0 + 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  have hy : L ^ (Binn - 1) ≤ (P.Y : ℝ) := by
    have hh := calc 4 * L ^ (Binn - 1) ≤ L * L ^ (Binn - 1) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = L ^ Binn := by
        conv_lhs => lhs; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hp]; ring_nf
    linarith only [hh, D.yLower]
  have hMexp : (k : ℝ) + 1 + Mmix ≤ (Binn - 1) / 5 := by
    dsimp [Binn, kBinn, Mmix, M0]; linarith
  have hry : (P.Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ L ^ (-((k : ℝ) + 1 + Mmix)) := by
    calc (P.Y : ℝ) ^ (-(1 : ℝ) / 5)
        ≤ (L ^ (Binn - 1)) ^ (-(1 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp _) hy (by norm_num)
      _ = L ^ ((Binn - 1) * (-(1 : ℝ) / 5)) := (Real.rpow_mul hp.le _ _).symm
      _ ≤ L ^ (-((k : ℝ) + 1 + Mmix)) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hre : Real.exp (-P.firstScale) ≤ L ^ (-((k : ℝ) + 1 + Mmix)) := by
    have hs : Real.exp (-P.firstScale) ≤ L ^ (-Binn) := by
      rw [Real.rpow_def_of_pos hp]
      exact Real.exp_le_exp.mpr (by linarith only [D.firstLower])
    exact hs.trans (Real.rpow_le_rpow_of_exponent_le h1 (by dsimp [Binn, kBinn, Mmix, M0]; linarith))
  refine ⟨?_, ?_, ?_⟩
  · rw [D.marks]
    calc (180 : ℝ) ^ k * P.rawSaving m
        ≤ 180 ^ k * (2 * L ^ (-(M0 + 1))) := mul_le_mul_of_nonneg_left hsave (by positivity)
      _ = (2 * 180 ^ k) * L ^ (-(M0 + 1)) := by ring
      _ ≤ L * L ^ (-(M0 + 1)) := mul_le_mul_of_nonneg_right (by linarith only [hA, show (0 : ℝ) ≤ 180 ^ k by positivity]) (by positivity)
      _ = L ^ (-M0) := by
          conv_lhs => lhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hp]; ring_nf
  · have hs : Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ 2 * L ^ (-((k : ℝ) + 1 + Mmix)) := by
      linarith only [hry, hre]
    rw [D.marks] at hmk ⊢
    calc (60 : ℝ) ^ k * (((m : ℝ) + 1) ^ k * (3 ^ k * ((10 : ℝ) ^ 14 * 30 ^ k *
            (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5)))))
        ≤ 60 ^ k * (((2 : ℝ) ^ k * L ^ (k : ℝ)) * (3 ^ k * (10 ^ 14 * 30 ^ k * (2 * L ^ (-((k : ℝ) + 1 + Mmix)))))) := by
          gcongr
      _ = K * (L ^ (k : ℝ) * L ^ (-((k : ℝ) + 1 + Mmix))) := by dsimp [K]; ring
      _ ≤ L * (L ^ (k : ℝ) * L ^ (-((k : ℝ) + 1 + Mmix))) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = L ^ (-Mmix) := by
          conv_lhs => lhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hp, ← Real.rpow_add hp]; ring_nf
  · rw [D.marks]
    have hr : P.rawSaving m ≤ 33 := by linarith only [hsave, hneg]
    rw [max_eq_left hr]
    calc (180 : ℝ) ^ k * 33 ≤ L := by linarith only [hA, show (0 : ℝ) ≤ 180 ^ k by positivity]
      _ ≤ L ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith

private theorem k_raw_schur_absorb_unif {k : ℕ} {rawExp L A M U D C : ℝ} (hL : 1 ≤ L)
    (hA : A ≤ L ^ (-(rawExp + 1))) (hM : M ≤ L ^ (-(2 * (rawExp + 1) + 2))) (hU : U ≤ L ^ (2 : ℝ))
    (hD : D ≤ 4 ^ k * C * L ^ (-rawExp)) :
    A + 2 * (Real.sqrt M * Real.sqrt U) + 2 * D ≤ (3 + 2 * 4 ^ k * C) * L ^ (-rawExp) := by
  have hp := zero_lt_one.trans_le hL
  have hr : Real.sqrt M * Real.sqrt U ≤ L ^ (-(rawExp + 1)) := by
    calc Real.sqrt M * Real.sqrt U
        ≤ Real.sqrt (L ^ (-(2 * (rawExp + 1) + 2))) * Real.sqrt (L ^ (2 : ℝ)) :=
          mul_le_mul (Real.sqrt_le_sqrt hM) (Real.sqrt_le_sqrt hU) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = L ^ (-(rawExp + 1)) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
          congr 1; ring
  have hz := Real.rpow_le_rpow_of_exponent_le hL (by linarith : -(rawExp + 1) ≤ -rawExp)
  linarith only [hA, hr, hD, hz]

private def KRawBoundUnif (k : ℕ) (θ₂ ι ϱ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (P : KcThm26.CM.MomentParams),
    KModelDataUnif k θ₂ ι ϱ L P → weightedBound P.weight (restrictKernel (sharpSource P)
      (P.offMatrix (rawKernel P.ψ P.Y) (P.k * (2 * P.R)))) (C * L ^ (-((k : ℝ) * ι / 2)))

private theorem k_raw_bound_unif {k : ℕ} {θ₂ ι ϱ : ℝ} (hk : 7 ≤ k)
    (hι_lo : 98 / 100 ≤ ι) (hι_hi : ι ≤ 1) : KRawBoundUnif k θ₂ ι ϱ := by
  have hBinn : 400 * (k : ℝ) + 400 ≤ kBinn k ι := by dsimp [kBinn]; nlinarith [show (7 : ℝ) ≤ k by exact_mod_cast hk]
  obtain ⟨C, hC, hpure⟩ := k_pure_contraction (by omega : 1 ≤ k) (by linarith) hι_hi hBinn
  refine ⟨3 + 2 * 4 ^ k * C, by positivity, ?_⟩
  filter_upwards [hpure, k_raw_rows_budget_unif (θ₂ := θ₂) (ϱ := ϱ) hk hι_lo hι_hi,
    eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with L hg hrows hL hlog
  intro P D
  let m := P.k * (2 * P.R)
  obtain ⟨_, _, _, he, hψ⟩ := KcThm26.isCutoff_cutoff0
  have hbound := hg P m D.hFour D.yCap D.scales.dOne (lt_of_lt_of_le zero_lt_one D.scales.sRange.1)
    D.marks D.markRange D.separation D.yLower D.firstLower D.memory D.jHigh D.jLow D.window
    (D.cutoff ▸ hψ) (D.cutoff ▸ he) D.primeMass
  have h40 : 40 ≤ P.firstScale := by
    have hb40 : (40 : ℝ) ≤ kBinn k ι := by linarith
    have : 40 ≤ kBinn k ι * Real.log L := by nlinarith
    linarith [D.firstLower]
  have hnon : P.Jp.Nonempty := D.markRange ▸ ⟨0, mem_range.mpr (by omega)⟩
  have hb := GoldbachAppendixC.Pure.raw_off_bound P m (sharpSource P) (fun _ _ h => h) D.hFour D.scales
    hnon D.window (D.cutoff ▸ hψ) (D.cutoff ▸ he) D.yCap h40 D.primeMass (fun z hz => (hbound z hz).1)
  obtain ⟨hA, hM, hU⟩ := hrows P D
  apply P.weighted_bound_mono _ hb
  refine k_raw_schur_absorb_unif (k := k) (rawExp := (k : ℝ) * ι / 2) hL hA ?_ hU ?_
  · simpa only [mixedRowBound, mixedSaving, neg_div] using hM
  · rw [D.markRange, card_range]; exact le_of_eq (by ring)

private theorem k_off_schur_absorb {L M0 c R C : ℝ} (hL : 6 ≤ L) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (hR : R ≤ L ^ (-2 * M0 - c - 4)) (hC : C ≤ L ^ c) :
    2 * (Real.sqrt R * Real.sqrt C) ≤ L ^ (-M0) / 3 := by
  have hp : 0 < L := by linarith
  have hsq : Real.sqrt R * Real.sqrt C ≤ L ^ (-M0 - 2) := by
    calc Real.sqrt R * Real.sqrt C
        ≤ Real.sqrt (L ^ (-2 * M0 - c - 4)) * Real.sqrt (L ^ c) :=
          mul_le_mul (Real.sqrt_le_sqrt hR) (Real.sqrt_le_sqrt hC) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = L ^ (-M0 - 2) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
          congr 1; ring
  have hL2 : (6 : ℝ) ≤ L ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  have hinv : L ^ (-M0 - 2) = L ^ (-M0) / L ^ (2 : ℝ) := by
    rw [Real.rpow_sub hp]
  have hnn : 0 ≤ L ^ (-M0) := Real.rpow_nonneg hp.le _
  have hdiv : L ^ (-M0) / L ^ (2 : ℝ) ≤ L ^ (-M0) / 6 :=
    div_le_div_of_nonneg_left hnn (by norm_num) hL2
  linarith

set_option maxHeartbeats 2400000 in
private theorem k_off_major_unif {k : ℕ} {θ₂ ι ϱ : ℝ} (hk : 7 ≤ k) (hι0 : 0 < ι) :
    let M0 := (k : ℝ) * ι / 2 + 1
    ∀ᶠ L : ℝ in atTop, ∀ (P : KcThm26.CM.MomentParams),
      KModelDataUnif k θ₂ ι ϱ L P →
      weightedBound P.weight (restrictKernel (sharpSource P)
        (P.offMatrix (majorKernel P.ψ P.level P.Y) (P.k * (2 * P.R))))
        (L ^ (-M0) / 3) := by
  intro M0
  let Binn := kBinn k ι
  filter_upwards [eventually_ge_atTop (16 * 10 ^ 13 * (180 : ℝ) ^ k), eventually_ge_atTop (6 : ℝ)] with L hC hL
  intro P D
  let m := P.k * (2 * P.R)
  let c := 1 + 3 * M0 + 2 * (k : ℝ)
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hM0pos : 0 < M0 := by dsimp [M0]; positivity
  have hP : 1 ≤ P.level := by
    change 1 ≤ (LL P.H) ^ P.A
    rw [← D.logEq, D.arc]
    exact Real.one_le_rpow hL1 hM0pos.le
  have he : 2 * Real.exp (-P.firstScale) ≤ L ^ (-2 * M0 - 2 * c - 5) := by
    calc 2 * Real.exp (-P.firstScale)
        ≤ L * L ^ (-Binn) := by
          apply mul_le_mul (by linarith) _ (Real.exp_pos _).le hLp.le
          rw [Real.rpow_def_of_pos hLp]
          exact Real.exp_le_exp.mpr (by linarith only [D.firstLower])
      _ = L ^ (1 + (-Binn)) := by rw [Real.rpow_add hLp, Real.rpow_one]
      _ ≤ L ^ (-2 * M0 - 2 * c - 5) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [Binn, kBinn, c, M0]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hy : L ^ (5 * (2 * M0 + 2 * c + 5)) ≤ (P.Y : ℝ) := by
    calc L ^ (5 * (2 * M0 + 2 * c + 5))
        ≤ L ^ (Binn - 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [Binn, kBinn, c, M0]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
      _ ≤ (P.Y : ℝ) := by
          have h := calc 4 * L ^ (Binn - 1) ≤ L * L ^ (Binn - 1) := by gcongr; linarith
            _ = L ^ Binn := by
              conv_lhs => lhs; rw [← Real.rpow_one L]
              rw [← Real.rpow_add hLp]; ring_nf
          linarith only [h, D.yLower]
  have hs := P.numeric_major M0 c D.hFour (by rw [← D.logEq]; linarith)
    (by rw [D.arc, D.marks]) (by rw [← D.logEq, D.marks]; exact hC) m
    (D.logEq ▸ D.memory) (D.logEq ▸ he) (D.logEq ▸ hy)
  let Q := 16 * 10 ^ 13 * (180 : ℝ) ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k
  have hQ : 0 ≤ Q := by have hh : 0 ≤ P.level := zero_le_one.trans hP; dsimp [Q]; positivity
  have hMs : 0 ≤ P.majorSaving := by unfold KcThm26.CM.MomentParams.majorSaving; positivity
  obtain ⟨_, _, _, heven, hψ⟩ := KcThm26.isCutoff_cutoff0
  have hmaj := P.off_schur (major_symmetry (D.cutoff ▸ heven) P.level P.Y) m D.hFour
    (R := Q * P.majorSaving) (C := Q) (mul_nonneg hQ hMs) hQ
    (fun x => P.major_rows m x D.hFour D.scales D.window (D.cutoff ▸ hψ) D.yCap hP D.primeMass
      Finset.Nonempty _ hMs (Or.inr ⟨fun _ h => h, le_rfl⟩))
    (fun x => by
      have hall := P.major_rows m x D.hFour D.scales D.window (D.cutoff ▸ hψ) D.yCap hP D.primeMass
        (fun _ => True) 1 zero_le_one (Or.inl le_rfl)
      rw [mul_one] at hall
      apply le_trans _ hall
      apply sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf; exact (hf trivial).elim)
  rw [← D.logEq] at hs
  exact restrict_weightedBound _ _ P.weight_nonneg _ (by positivity)
    (P.weighted_bound_mono _ hmaj (k_off_schur_absorb hL (mul_nonneg hQ hMs) hQ hs.1 hs.2))

private def KKernelBoundUnif (k : ℕ) (θ₂ ι ϱ ε : ℝ) : Prop :=
  ∀ᶠ L : ℝ in Filter.atTop, ∀ (P : KcThm26.CM.MomentParams),
    KModelDataUnif k θ₂ ι ϱ L P → ChowlaRMC.weightedBound P.weight
      (restrictKernel (sharpSource P) (P.matrix (P.k * (2 * P.R)))) (L ^ (-((k : ℝ) * ι / 2 - ε)))

set_option maxHeartbeats 2400000 in
private theorem k_kernel_of_raw_unif {k : ℕ} {θ₂ ι ϱ ε : ℝ} (hk : 7 ≤ k)
    (hθ0 : 0 < θ₂) (hθ1 : θ₂ ≤ 1 / 2) (hι0 : 0 < ι) (hε0 : 0 < ε)
    (hraw : KRawBoundUnif k θ₂ ι ϱ) : KKernelBoundUnif k θ₂ ι ϱ ε := by
  let rawExp := (k : ℝ) * ι / 2
  obtain ⟨C, hC, hr⟩ := hraw
  obtain ⟨hψ, _, hψ0, _, _⟩ := KcThm26.isCutoff_cutoff0
  obtain ⟨U, hU, hu⟩ := sharp_unlinked_k_unif hk hθ0 hθ1 hι0 KcThm26.cutoff0 hψ hψ0
  filter_upwards [hr, k_off_major_unif (θ₂ := θ₂) (ϱ := ϱ) hk hι0, eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop hε0).eventually_ge_atTop (U + C + 1)] with L hrawL hmajorL hL hlarge
  intro P D
  let m := P.k * (2 * P.R)
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hdiag := hu P D.window D.cutoff D.marks D.arc D.hFour D.scales D.primeMass
    (D.logEq ▸ hL) (D.logEq ▸ D.yLower) (D.logEq ▸ D.logY) m
  rw [← D.logEq] at hdiag
  have hs := bound_sum (bound_sum hdiag (hrawL P D)) (bound_neg (hmajorL P D))
  have hmat : restrictKernel (sharpSource P) (P.matrix m) = fun x y =>
      restrictKernel (sharpSource P) (P.diagMatrix m) x y +
      restrictKernel (sharpSource P) (P.offMatrix (rawKernel P.ψ P.Y) m) x y +
        -restrictKernel (sharpSource P) (P.offMatrix (majorKernel P.ψ P.level P.Y) m) x y := by
    funext x y
    by_cases h : sharpSource P x ∧ sharpSource P y
    · simp only [restrictKernel, ite_eq_left h]
      by_cases hxy : x.2 = y.2
      · simp [KcThm26.CM.MomentParams.diagMatrix, KcThm26.CM.MomentParams.offMatrix, hxy]
      · simpa only [KcThm26.CM.MomentParams.diagMatrix, KcThm26.CM.MomentParams.offMatrix,
          ite_eq_right hxy, zero_add, sub_eq_add_neg] using P.matrix_as_split m x y
    · simp [restrictKernel, h]
  change weightedBound _ (restrictKernel _ (P.matrix m)) _
  rw [hmat]
  apply P.weighted_bound_mono _ hs
  have h2' := Real.rpow_le_rpow_of_exponent_le h1 (by linarith : -(rawExp + 1) ≤ -rawExp)
  calc U * L ^ (-rawExp) + C * L ^ (-rawExp) + L ^ (-(rawExp + 1)) / 3
      ≤ (U + C + 1) * L ^ (-rawExp) := by
        have hz := Real.rpow_nonneg hp.le (-(rawExp + 1))
        linarith only [h2', hz]
    _ ≤ L ^ ε * L ^ (-rawExp) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = L ^ (-(rawExp - ε)) := by rw [← Real.rpow_add hp]; congr 1; ring

private theorem weak_from_sharp_k (P : KcThm26.CM.MomentParams) (hY : 1 ≤ P.Y) (c : ℕ) (ρ : ℝ)
    (h : ∀ b ∈ P.divisors c, ∀ l ∈ Icc 1 ⌊(P.Y : ℝ) ^ (49 / 100 : ℝ)⌋₊,
      (P.Y : ℝ) ^ (-(51 / 100) : ℝ) < ChowlaRUON.distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * ρ)) :
    ∀ b ∈ P.divisors c, ∀ l ∈ Icc 1 ⌊(P.Y : ℝ) ^ (1 / 5 : ℝ)⌋₊,
      (P.Y : ℝ) ^ (-(7 : ℝ) / 10) < ChowlaRUON.distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * ρ) := by
  intro b hb l hl
  have hy : 1 ≤ (P.Y : ℝ) := by exact_mod_cast hY
  apply lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (-(7 : ℝ) / 10) ≤ -(51 / 100 : ℝ)))
  exact h b hb l (mem_Icc.mpr ⟨(mem_Icc.mp hl).1, (mem_Icc.mp hl).2.trans
    (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hy (by norm_num)))⟩)

set_option maxHeartbeats 4000000 in
theorem kMoment_unif {k : ℕ} {ε B0 : ℝ} (hk : 7 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (hB0 : kBinn k (1 - 2 * ε) + 2 ≤ B0) :
    SharpMomentAtUnif (ε / 2) (1 - ε) (1 - 2 * ε) (1 - ε)
      ((k : ℝ) * (1 - 2 * ε) / 2 - 2 * ε) ((k : ℝ) * (1 - 2 * ε) / 2 + 1) B0 k KcThm26.cutoff0 := by
  let θ₂ : ℝ := ε / 2
  let ι : ℝ := 1 - 2 * ε
  let ϱ : ℝ := 1 - ε
  let A0 : ℝ := (k : ℝ) * ι / 2 + 1
  let E0 : ℝ := (k : ℝ) * ι / 2 - 2 * ε
  have hθ0 : 0 < θ₂ := by dsimp [θ₂]; linarith
  have hθ1 : θ₂ ≤ 1 / 2 := by dsimp [θ₂]; linarith
  have hι_lo : 98 / 100 ≤ ι := by dsimp [ι]; linarith
  have hι_hi : ι ≤ 1 := by dsimp [ι]; linarith
  have hϱ0 : 0 < ϱ := by dsimp [ϱ]; linarith
  have hϱ1 : 0 < 1 - ϱ := by dsimp [ϱ]; linarith
  have hθ1' : 0 < 1 - θ₂ := by dsimp [θ₂]; linarith
  have hk1 : 1 ≤ k := by omega
  have hb : KKernelBoundUnif k θ₂ ι ϱ ε :=
    k_kernel_of_raw_unif hk hθ0 hθ1 (by linarith) hε0 (k_raw_bound_unif hk hι_lo hι_hi)
  have hBinn_pos : 2 ≤ kBinn k ι := by dsimp [kBinn]; nlinarith [show (7 : ℝ) ≤ k by exact_mod_cast hk]
  have hB2 : (2 : ℝ) ≤ B0 := by linarith
  have hBpos : 0 < B0 := by linarith
  intro δ _hδ _hδ'
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hevx : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 20 ≤ x ∧ 2 * (k : ℝ) ≤ x ^ (1 - ϱ) ∧ 8 ≤ x ^ (1 - θ₂) :=
    (Filter.eventually_ge_atTop _).and (((tendsto_rpow_atTop hϱ1).eventually_ge_atTop _).and
      ((tendsto_rpow_atTop hθ1').eventually_ge_atTop _))
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp (hLt.eventually (hevx.and hb))
  refine ⟨1, one_pos, max Ne 4, le_max_right .., ?_⟩
  intro N hN η hη01 lam hF
  have hN4 : 4 ≤ N := (le_max_right ..).trans hN
  have hN3 : 3 ≤ N := by omega
  obtain ⟨⟨hL20, hLϱ, hLθ⟩, hkernel⟩ := hNe N ((le_max_left ..).trans hN)
  obtain ⟨h40, hlamk, hHsub⟩ := MinRed.family_large hF hB2 (by linarith) hL20
  intro L J R P V_i V isProdCard M1 M2 Y D hM1 hM2 hMN hY1 hNY hAYne hD1 hDlo hDhi s hs t0 ht0 r hr
    A_Y m_arc H_min_rel κ_J distInt isProdOn goodState W_bound C_set r_rel W_box relStates
    validLoop M_R
  have hLbig : (1296 : ℝ) ≤ L := le_trans MinRed.exp_twenty_ge hL20
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlam1 := MinRed.lam_one_pos hF hBpos hN3
  have hle1 := MinRed.lam_one_le hF hBpos hN3
  have h7 := MinRed.lam_seven_le hF hBpos hN3
  have hmono := MinRed.lam_mono hF hBpos hN3
  have hlamk' : lam k ≤ L ^ θ₂ := hF.2.1
  have hNexp : Real.exp L = (N : ℝ) := Real.exp_log (by positivity)
  have hg : KcThm26.CM.GoodScale N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hcond : ∀ i < j, 2 * lam (i + 1) ≤ lam (j + 1) := by
        intro i hi
        have h7' := h7 (i + 1) (j + 1) (by omega) (by omega) (by omega)
        have hpos := lt_of_lt_of_le hlam1 (hle1 (i + 1) (by omega) (by omega))
        linarith
      unfold KcThm26.CM.sc
      exact ite_eq_left hcond
    · rw [← hNexp]
      apply Real.exp_le_exp.mpr
      have := hmono (j + 1) k (by omega) (by omega) le_rfl
      linarith
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => MinRed.markSet_disjoint hF hBpos hN3 hij
  have hv : ∀ j ∈ Finset.range k, (1 : ℝ) / 30 ≤ Vj lam N j := by
    intro j hj
    have hjk := Finset.mem_range.mp hj
    have h := ((MinRed.Vi_bounds hF hBpos hN4 h40 hlamk hHsub).1 ⟨j, hjk⟩).1
    have h2 := KcThm26.CM.Vj_eq hg ⟨j, hjk⟩
    simp only at h2
    rw [h2]
    exact h
  have hR : (R : ℝ) ≤ L ^ ϱ := KcThm26.CM.R_le hL1 hϱ0.le
  have hsplitϱ : L ^ (1 - ϱ) * L ^ ϱ = L := by rw [← Real.rpow_add hLpos]; simp
  have hm : ((k * (2 * R) : ℕ) : ℝ) ≤ L := by
    push_cast
    calc (k : ℝ) * (2 * R) = 2 * k * R := by ring
      _ ≤ 2 * k * L ^ ϱ := by gcongr
      _ ≤ L ^ (1 - ϱ) * L ^ ϱ := by gcongr
      _ = L := hsplitϱ
  have hJ1 : L ^ ι ≤ (J : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  let PP : KcThm26.CM.MomentParams := ⟨lam, J, R, A0, k, η, KcThm26.cutoff0, N, range k, M1, M2, Y, D, s, t0, r⟩
  have hfs : lam 1 ≤ PP.firstScale := by
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    unfold KcThm26.CM.MomentParams.firstScale
    rw [dite_eq_left hne]
    apply Finset.le_inf'
    intro j hj
    have hjk := Finset.mem_range.mp hj
    show lam 1 ≤ KcThm26.CM.sc lam j
    rw [hg.1 j hjk]
    exact hle1 (j + 1) (by omega) (by omega)
  have hfsB : B0 * Real.log L ≤ PP.firstScale := hF.1.trans hfs
  obtain ⟨a, ha⟩ := hAYne
  have haY := Finset.mem_filter.mp ha
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := (MinRed.inA_iff_prod hdisj a).mp haY.2
  have hfm : ∀ i : Fin k, (1 ≤ f i ∧ f i ≤ N) ∧ Nat.Prime (f i) ∧ ¬ (f i ∣ N) ∧
      Real.exp (lam ((i : ℕ) + 1)) < (f i : ℝ) ∧ (f i : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) :=
    fun i => MinRed.mem_markSet.mp (hf i)
  have hapos : 0 < a := by rw [hfa]; exact Finset.prod_pos (fun i _ => (hfm i).2.1.pos)
  have hYlow : L ^ (B0 - 2) ≤ (Y : ℝ) := by
    let i0 : Fin k := ⟨0, by omega⟩
    have hdvd : f i0 ∣ a := by rw [hfa]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ _)
    have hle : (f i0 : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd hapos hdvd
    have hlt : Real.exp (lam 1) < (f i0 : ℝ) := by simpa using (hfm i0).2.2.2.1
    have hexp : L ^ B0 ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      exact Real.exp_le_exp.mpr (by linarith [hF.1])
    have ha4 : (a : ℝ) ≤ 4 * Y := by exact_mod_cast haIcc.2
    have hsq : L ^ B0 = L ^ (B0 - 2) * L ^ (2 : ℝ) := by rw [← Real.rpow_add hLpos]; ring_nf
    have hL2 : (4 : ℝ) ≤ L ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
    have h4m := mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hLpos.le (B0 - 2))
    linarith
  have hYup : (Y : ℝ) ≤ Real.exp (4 * L ^ θ₂) := by
    have hYa : (Y : ℝ) ≤ a := by exact_mod_cast haIcc.1
    have hprod : (a : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) := by
      rw [hfa]; push_cast
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (hfm i).2.2.2.2)
    rw [← Real.exp_sum, Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum] at hprod
    have hsum := KcThm26.CM.lam_sum_le hlam1.le hF.2.2 k hk1 le_rfl
    calc (Y : ℝ) ≤ a := hYa
      _ ≤ _ := hprod
      _ ≤ Real.exp (4 * L ^ θ₂) := Real.exp_le_exp.mpr (by linarith)
  have hθsplit : L ^ (1 - θ₂) * L ^ θ₂ = L := by rw [← Real.rpow_add hLpos]; simp
  have hθ8 : 8 * L ^ θ₂ ≤ L := by
    calc 8 * L ^ θ₂ ≤ L ^ (1 - θ₂) * L ^ θ₂ := by gcongr
      _ = L := hθsplit
  have hYH : 4 * Y ≤ N := by
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have : (4 : ℝ) * Y ≤ N := calc (4 : ℝ) * Y ≤ Real.exp 2 * Real.exp (4 * L ^ θ₂) := by gcongr
      _ = Real.exp (2 + 4 * L ^ θ₂) := (Real.exp_add _ _).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = N := hNexp
    exact_mod_cast this
  have hsc : ScaleConditions lam N k (Finset.range k) M1 M2 Y D s t0 r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht0, hr⟩
  have hYlarge : L ^ kBinn k ι ≤ 4 * (Y : ℝ) := by
    have hy := (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : kBinn k ι ≤ B0 - 2)).trans hYlow
    linarith
  have hfirst : kBinn k ι * Real.log L ≤ PP.firstScale :=
    (mul_le_mul_of_nonneg_right (by linarith : kBinn k ι ≤ B0) (Real.log_nonneg hL1)).trans hfsB
  have hsep (j : ℕ) (hj : j < k - 1) : 7 * PP.logScale j ≤ PP.logScale (j + 1) := by
    change 7 * KcThm26.CM.sc lam j ≤ KcThm26.CM.sc lam (j + 1)
    rw [hg.1 j (by omega), hg.1 (j + 1) (by omega)]
    exact hF.2.2 _ (by omega) (by omega)
  have hpower : L ^ ϱ / 2 ≤ (R : ℝ) := by
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hfr := Nat.lt_floor_add_one (ϱ * Real.log L / Real.log 2)
    have hreal : L ^ ϱ = (2 : ℝ) ^ (ϱ * Real.log L / Real.log 2) := by
      rw [Real.rpow_def_of_pos hLpos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; field_simp
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [hreal]
    calc _ ≤ (2 : ℝ) ^ ((⌊ϱ * Real.log L / Real.log 2⌋₊ : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hfr.le
      _ = (R : ℝ) * 2 := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast]; norm_cast
  have hlogY : Real.log (Y : ℝ) ≤ 4 * L ^ θ₂ := by
    have hh := Real.log_le_log (by exact_mod_cast hY1 : 0 < (Y : ℝ)) hYup
    rwa [Real.log_exp] at hh
  have hdata : KModelDataUnif k θ₂ ι ϱ L PP := ⟨rfl, rfl, rfl, hη01, rfl, rfl, hN4, hsc, hv, hYH,
    hYlarge, hlogY, hfirst, hsep, hJ1, Nat.floor_le (Real.rpow_nonneg hLpos.le _), hm, hR, hpower⟩
  have hbound := hkernel PP hdata
  have hAY : A_Y = PP.active := KcThm26.CM.AY_eq hg hdisj Y
  have hVV : V = VV lam N (Finset.range k) := (KcThm26.CM.VV_eq hg).symm
  have hκ : κ_J = PP.κ := by simp only [κ_J, KcThm26.CM.MomentParams.κ]; rw [hVV]
  have hZ : ∀ U : Finset (Fin k), (Finset.Icc 1 N).filter (isProdOn U) =
      PP.productsOn (U.map Fin.valEmbedding) := by
    intro U; ext n
    simp only [Finset.mem_filter, KcThm26.CM.MomentParams.productsOn]
    exact and_congr_right (fun _ => KcThm26.CM.prodOn_iff hg U n)
  have hgood : ∀ cc ρ, goodState cc ρ ↔ PP.good cc ρ ∧
      (∀ b ∈ PP.divisors cc, ∀ l ∈ Icc 1 ⌊(PP.Y : ℝ) ^ (49 / 100 : ℝ)⌋₊,
       (PP.Y : ℝ) ^ (-(51 / 100) : ℝ) < ChowlaRUON.distInt ((l : ℝ) * ((cc / b : ℕ) : ℝ) * ρ)) := by
    intro cc ρ
    simp only [goodState, KcThm26.CM.MomentParams.good]
    rw [hAY]
    simp only [neg_div]
    refine (and_congr Iff.rfl ?_).trans (show (_ ∧ _) ↔ (_ ∧ _) ∧ _ from
      ⟨fun h => ⟨⟨by simpa only [neg_div] using weak_from_sharp_k PP hY1 cc ρ h.1, h.2⟩, h.1⟩,
        fun h => ⟨h.2, h.1.2⟩⟩)
    refine Iff.trans ?_ (KcThm26.CM.forall_fin_subsets _)
    refine forall_congr' (fun I => forall_congr' (fun hI => ?_))
    have hmax := KcThm26.CM.max'_map_val I hI hI.map
    have hlamI : lam ((I.max' hI : ℕ) + 1) = PP.logScale ((I.max' hI : Fin k) : ℕ) :=
      (hg.1 _ (I.max' hI).2).symm
    have hsd : PP.Jp \ I.map Fin.valEmbedding = (Finset.univ \ I).map Fin.valEmbedding :=
      (KcThm26.CM.sdiff_map I).symm
    have hVo : VV PP.lam PP.H ((Finset.univ \ I).map Fin.valEmbedding) =
        ∏ i ∈ Finset.univ \ I, V_i i := KcThm26.CM.VV_map hg _
    have her : (I.map Fin.valEmbedding).erase ((I.max' hI : ℕ)) =
        (I.erase (I.max' hI)).map Fin.valEmbedding := (KcThm26.CM.erase_map I _).symm
    rw [hmax, hsd, hVo, ← hlamI]
    apply iff_of_eq
    congr 2
    rw [hZ, hZ]
    ext T
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    rw [KcThm26.CM.MomentParams.exceptional, her, ← hlamI]
    exact Iff.rfl
  have hcset : ∀ cc, cc ∈ C_set ↔ cc ∈ PP.cset := by
    intro cc
    simp only [C_set, KcThm26.CM.MomentParams.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => KcThm26.CM.prodCard_iff hg (J + 1) cc)
  have hstates : relStates = sharpStates PP := by
    ext u
    simp only [relStates, sharpStates, KcThm26.CM.MomentParams.states, Finset.mem_filter, Finset.mem_product]
    rw [hcset u.2, hgood]
    exact and_assoc.symm
  have hmoment : M_R = sharpMoment PP (2 * R) := by
    unfold M_R sharpMoment
    apply Finset.sum_congr
    · ext γ
      rw [Finset.mem_filter, Finset.mem_filter, hstates]
      refine and_congr_right (fun _ => ?_)
      simp only [validLoop, KcThm26.CM.MomentParams.allowed, hAY]
      have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * R + 1)) = 0 := Fin.ext (by simp)
      rw [hzero]
      exact Iff.rfl
    intro γ _
    rw [hκ]
    apply congrArg (fun a : ℂ => (PP.κ : ℂ) *
      (∏ p ∈ ChowlaRMC.pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [KcThm26.CM.MomentParams.edge, hVV]
    rfl
  have hRn : 0 < R := by dsimp [R]; positivity
  have hV : 0 < VV PP.lam PP.H PP.Jp := prod_pos fun j hj => lt_of_lt_of_le (by norm_num) (hv _ hj)
  have hcardK : PP.Jp.card = k := Finset.card_range k
  have hκenergy := PP.boundary_energy hN4 hcardK hV
  rw [one_mul, hmoment, sharp_moment_pairing PP hN4 hcardK (2 * R) (by omega)]
  have hpair := ChowlaRMC.pairing_iterate_bound PP.weight_nonneg
    (Real.rpow_nonneg hLpos.le (-((k : ℝ) * ι / 2 - ε))) hbound PP.boundary (2 * R)
  apply (hpair.trans (mul_le_mul_of_nonneg_left hκenergy (by positivity))).trans
  rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
  apply Real.rpow_le_rpow_of_exponent_le hL1
  push_cast
  nlinarith only [Nat.cast_nonneg (α := ℝ) R, hε0]

end

end GoldbachCor19
