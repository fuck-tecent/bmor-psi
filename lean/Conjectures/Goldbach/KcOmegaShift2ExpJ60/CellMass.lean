import Mathlib
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18

/-!
# Block-aligned 13-cell prime partition, Mertens cell masses, and canonical chain bijection

Defines the dyadic-log prime blocks `Blk x m = {p prime : exp(2^m L₂^2) < p ≤ exp(2^(m+1) L₂^2)}`
for `m ∈ [0, lastM L g]`, groups them into 13 disjoint cells matching the `Beta18` thresholds
`thetaR r` (`r : Fin 12`), proves Mertens reciprocal mass asymptotics for every cell, bad-profile
set, colliding-block tail, and separated good-profile set `E_good_sep`, and establishes the exact
canonical disjoint bijection `E_good_sep ≃ ⨆ v good, ⨆ J valid(v), Aset71 (lamJ J) × Bset v J`.
-/

noncomputable section

open scoped BigOperators
open Finset Filter

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.CellMass

open KcShiftP71 Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18

/-! ### 1. Dyadic-log prime blocks and 13-cell partition -/

def blkLam (L₂ : ℝ) (m : ℕ) : ℝ := (2 : ℝ) ^ m * L₂ ^ 2

open Classical in
def Blk (x : ℝ) (m : ℕ) : Finset ℕ :=
  let L₂ := Real.log (Real.log x)
  (Finset.Icc 1 (Nat.floor x)).filter (fun p =>
    Nat.Prime p ∧ Real.exp (blkLam L₂ m) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * blkLam L₂ m))

def cutM (L : ℝ) (r : Fin 12) : ℕ :=
  Nat.floor (Real.log (L ^ (thetaR r) / (Real.log L) ^ 2) / Real.log 2)

def lastM (L g : ℝ) : ℕ :=
  Nat.floor (Real.log (L ^ (1 - 2 * g) / (Real.log L) ^ 2) / Real.log 2) - 1

def zMin (x : ℝ) : ℝ := Real.exp ((Real.log (Real.log x)) ^ 2)

def zHi (x g : ℝ) : ℝ :=
  Real.exp (2 * blkLam (Real.log (Real.log x)) (lastM (Real.log x) g))

def cellBlocks (L g : ℝ) (i : Fin 13) : Finset ℕ :=
  if h0 : i.val = 0 then Finset.Icc 0 (cutM L ⟨0, by decide⟩)
  else if h12 : i.val < 12 then Finset.Ioc (cutM L ⟨i.val - 1, by omega⟩) (cutM L ⟨i.val, h12⟩)
  else Finset.Ioc (cutM L ⟨11, by decide⟩) (lastM L g)

open Classical in
def CellPrimes (x g : ℝ) (i : Fin 13) : Finset ℕ :=
  (cellBlocks (Real.log x) g i).biUnion (Blk x)

open Classical in
def allCellPrimes (x g : ℝ) : Finset ℕ :=
  (Finset.Icc 0 (lastM (Real.log x) g)).biUnion (Blk x)

def cellMass (x g : ℝ) (i : Fin 13) : ℝ :=
  ∑ p ∈ CellPrimes x g i, (1 : ℝ) / (p : ℝ)

/-- Large-`x` cutoff regularity bundled once for all downstream lemmas. -/
structure GoodCutoff (x g : ℝ) : Prop where
  hx : 100 ≤ x
  hL2 : 10 ≤ Real.log (Real.log x)
  hcut0 : 0 < cutM (Real.log x) ⟨0, by decide⟩
  hcutMono : ∀ r : Fin 11, cutM (Real.log x) r.castSucc < cutM (Real.log x) r.succ
  hcutLast : cutM (Real.log x) ⟨11, by decide⟩ < lastM (Real.log x) g
  hcutBnd : ∀ r : Fin 12,
    (Real.log x) ^ (thetaR r) / 2 < blkLam (Real.log (Real.log x)) (cutM (Real.log x) r) ∧
    blkLam (Real.log (Real.log x)) (cutM (Real.log x) r) ≤ (Real.log x) ^ (thetaR r)
  hlastBnd :
    (Real.log x) ^ (1 - 2 * g) / 4 < blkLam (Real.log (Real.log x)) (lastM (Real.log x) g) ∧
    2 * blkLam (Real.log (Real.log x)) (lastM (Real.log x) g) ≤ (Real.log x) ^ (1 - 2 * g)
  hpowHalf : (Real.log x) ^ (1 - 2 * g) < Real.log x / 2
  hlastLe : (lastM (Real.log x) g : ℝ) + 1 ≤ 2 * Real.log (Real.log x)

lemma GoodCutoff.hL_pos {x g : ℝ} (hc : GoodCutoff x g) : 0 < Real.log x := by
  have hx0 : 0 < x := by linarith [hc.hx]
  exact Real.log_pos (by linarith [hc.hx])

lemma GoodCutoff.hL_ge {x g : ℝ} (hc : GoodCutoff x g) : Real.exp 10 ≤ Real.log x := by
  exact (Real.le_log_iff_exp_le hc.hL_pos).mp hc.hL2

lemma GoodCutoff.hL2_pos {x g : ℝ} (hc : GoodCutoff x g) : 0 < Real.log (Real.log x) := by
  linarith [hc.hL2]

lemma GoodCutoff.hcutStrict {x g : ℝ} (hc : GoodCutoff x g) :
    StrictMono (cutM (Real.log x)) := by
  intro a b hab
  have hstep : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d < 12) →
      cutM (Real.log x) ⟨i, by omega⟩ ≤ cutM (Real.log x) ⟨i + d, hi⟩ := by
    intro d
    induction d with
    | zero => intro i hi; exact le_rfl
    | succ d ih =>
      intro i hi
      have h1 := ih i (by omega)
      have h2 := hc.hcutMono ⟨i + d, by omega⟩
      exact le_trans h1 h2.le
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  have h1 := hc.hcutMono ⟨a.val, by omega⟩
  have h2 := hstep d (a.val + 1) (by omega)
  have hb : b = ⟨a.val + 1 + d, by omega⟩ := Fin.ext (by simp; omega)
  rw [hb]
  exact lt_of_lt_of_le h1 h2

lemma GoodCutoff.hblk_exp_le_x {x g : ℝ} (hc : GoodCutoff x g) {m : ℕ}
    (hm : m ≤ lastM (Real.log x) g) :
    Real.exp (2 * blkLam (Real.log (Real.log x)) m) ≤ x := by
  have hL2 := hc.hL2_pos
  have h1 : blkLam (Real.log (Real.log x)) m ≤
      blkLam (Real.log (Real.log x)) (lastM (Real.log x) g) := by
    unfold blkLam
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (sq_nonneg _)
  have h2 : 2 * blkLam (Real.log (Real.log x)) m ≤ Real.log x := by
    linarith [h1, hc.hlastBnd.2, hc.hpowHalf, hc.hL_pos]
  calc Real.exp (2 * blkLam (Real.log (Real.log x)) m) ≤ Real.exp (Real.log x) :=
        Real.exp_le_exp.mpr h2
    _ = x := Real.exp_log (by linarith [hc.hx])

lemma GoodCutoff.hzMin_gt_three {x g : ℝ} (hc : GoodCutoff x g) : 3 < zMin x := by
  unfold zMin
  have h1 : (100 : ℝ) ≤ (Real.log (Real.log x)) ^ 2 := by nlinarith [hc.hL2]
  have h2 := Real.add_one_le_exp ((Real.log (Real.log x)) ^ 2)
  linarith

lemma GoodCutoff.hzHi_le_exp {x g : ℝ} (hc : GoodCutoff x g) :
    zHi x g ≤ Real.exp ((Real.log x) ^ (1 - 2 * g)) :=
  Real.exp_le_exp.mpr hc.hlastBnd.2

lemma GoodCutoff.hzHi_ge_exp {x g : ℝ} (hc : GoodCutoff x g) :
    Real.exp ((Real.log x) ^ (1 - 2 * g) / 2) ≤ zHi x g := by
  unfold zHi
  exact Real.exp_le_exp.mpr (by linarith [hc.hlastBnd.1])

lemma GoodCutoff.hzHi_le_sqrt {x g : ℝ} (hc : GoodCutoff x g) :
    zHi x g ≤ x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith [hc.hx]
  rw [Real.rpow_def_of_pos hx0]
  exact hc.hzHi_le_exp.trans (Real.exp_le_exp.mpr (by linarith [hc.hpowHalf]))

private lemma log_div_log2_floor_bounds {u : ℝ} (hu : 2 ≤ u) :
    u / 2 < (2 : ℝ) ^ (Nat.floor (Real.log u / Real.log 2)) ∧
    (2 : ℝ) ^ (Nat.floor (Real.log u / Real.log 2)) ≤ u := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu0 : 0 < u := by linarith
  have hq0 : 0 ≤ Real.log u / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  set n := Nat.floor (Real.log u / Real.log 2) with hn
  have hle : (n : ℝ) ≤ Real.log u / Real.log 2 := Nat.floor_le hq0
  have hgt : Real.log u / Real.log 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : (n : ℝ) * Real.log 2 ≤ Real.log u := (le_div_iff₀ hlog2).mp hle
  have h2 : Real.log u < ((n : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hgt
  have hpow : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  constructor
  · have h3 : Real.log (u / 2) < (n : ℝ) * Real.log 2 := by
      rw [Real.log_div hu0.ne' (by norm_num)]; linarith
    have h4 := Real.exp_lt_exp.mpr h3
    rw [Real.exp_log (by positivity), ← hpow] at h4
    exact h4
  · have h4 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hu0, ← hpow] at h4
    exact h4

/-- Every `g ∈ (0, 1/2000000]` admits `X₀ ≥ 3` beyond which `GoodCutoff x g` holds. -/
theorem eventually_goodCutoff {g : ℝ} (hg0 : 0 < g) (hg : g ≤ 1 / 2000000) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → GoodCutoff x g := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  -- Helper: `C * (log L)^2 ≤ L^α` eventually for any `α > 0`.
  have hlogsq : ∀ (α C : ℝ), 0 < α → ∀ᶠ L : ℝ in atTop, C * (Real.log L) ^ 2 ≤ L ^ α := by
    intro α C hα
    have hA : ∀ᶠ L : ℝ in atTop, Real.log L ≤ L ^ (α / 3) / (α / 3) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
      exact Real.log_le_rpow_div (by linarith) (by positivity)
    have hB : ∀ᶠ L : ℝ in atTop, (|C| + 1) / (α / 3) ^ 2 ≤ L ^ (α / 3) :=
      (tendsto_rpow_atTop (show 0 < α / 3 by positivity)).eventually_ge_atTop _
    filter_upwards [hA, hB, eventually_ge_atTop (1 : ℝ)] with L h1 h2 hL
    have hL0 : 0 < L := by linarith
    have hsq : (Real.log L) ^ 2 ≤ L ^ (2 * α / 3) / (α / 3) ^ 2 := by
      calc (Real.log L) ^ 2 ≤ (L ^ (α / 3) / (α / 3)) ^ 2 :=
            pow_le_pow_left₀ (Real.log_nonneg hL) h1 2
        _ = (L ^ (α / 3) * L ^ (α / 3)) / (α / 3) ^ 2 := by ring
        _ = L ^ (2 * α / 3) / (α / 3) ^ 2 := by
            rw [← Real.rpow_add hL0]; congr 2; ring
    have h3 : (|C| + 1) * (Real.log L) ^ 2 ≤ L ^ α := by
      calc (|C| + 1) * (Real.log L) ^ 2
          ≤ (|C| + 1) * (L ^ (2 * α / 3) / (α / 3) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ((|C| + 1) / (α / 3) ^ 2) * L ^ (2 * α / 3) := by ring
        _ ≤ L ^ (α / 3) * L ^ (2 * α / 3) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = L ^ α := by rw [← Real.rpow_add hL0]; congr 1; ring
    have h4 : C * (Real.log L) ^ 2 ≤ (|C| + 1) * (Real.log L) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (sq_nonneg _)
    linarith
  have hθ0_pos : (0 : ℝ) < thetaR ⟨0, by decide⟩ := by
    unfold thetaR thetaQ thetaN; norm_num
  have hgap_step : ∀ r : Fin 11, 0 < thetaR r.succ - thetaR r.castSucc := by
    intro r
    rw [thetaR_wR_step r]
    exact wR_pos _
  have hθ11_lt : thetaR ⟨11, by decide⟩ < 1 - 2 * g := by
    have h1 : thetaR ⟨11, by decide⟩ = 599 / 2000 := by unfold thetaR thetaQ thetaN; norm_num
    linarith
  have hev_base : ∀ᶠ L : ℝ in atTop,
      Real.exp 10 ≤ L ∧
      4 * (Real.log L) ^ 2 ≤ L ^ (thetaR ⟨0, by decide⟩) ∧
      8 * (Real.log L) ^ 2 ≤ L ^ (1 - 2 * g) ∧
      3 ≤ L ^ (2 * g) ∧
      4 ≤ L ^ ((1 - 2 * g) - thetaR ⟨11, by decide⟩) := by
    have e1 := eventually_ge_atTop (Real.exp 10)
    have e2 := hlogsq (thetaR ⟨0, by decide⟩) 4 hθ0_pos
    have e3 := hlogsq (1 - 2 * g) 8 (by linarith)
    have e4 := (tendsto_rpow_atTop (show 0 < 2 * g by linarith)).eventually_ge_atTop 3
    have e5 := (tendsto_rpow_atTop (show 0 < (1 - 2 * g) - thetaR ⟨11, by decide⟩ by linarith)).eventually_ge_atTop 4
    filter_upwards [e1, e2, e3, e4, e5] with L a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  have hev_steps : ∀ᶠ L : ℝ in atTop,
      ∀ r : Fin 11, 2 ≤ L ^ (thetaR r.succ - thetaR r.castSucc) := by
    rw [eventually_all]
    intro r
    exact (tendsto_rpow_atTop (hgap_step r)).eventually_ge_atTop 2
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hev_base.and hev_steps)
  refine ⟨max 100 (Real.exp (max L₀ 10)), by linarith [le_max_left (100 : ℝ) (Real.exp (max L₀ 10))], ?_⟩
  intro x hx
  have hx100 : 100 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hLge : max L₀ 10 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hx0]; exact (le_max_right _ _).trans hx
  obtain ⟨⟨hLe10, hθ0L, hlastL, h2gL, h11lastL⟩, hstepsL⟩ := hL₀ L ((le_max_left _ _).trans hLge)
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 10) hLe10
  have hL1 : 1 ≤ L := by linarith [Real.add_one_le_exp (10 : ℝ)]
  set L₂ := Real.log L with hL2def
  have hL2_10 : 10 ≤ L₂ := by rw [hL2def, Real.le_log_iff_exp_le hLpos]; exact hLe10
  have hL2_pos : 0 < L₂ := by linarith
  have hL2sq_pos : 0 < L₂ ^ 2 := by positivity
  have hθ_ge0 : ∀ r : Fin 12, thetaR ⟨0, by decide⟩ ≤ thetaR r := by
    intro r; by_cases hr : r = ⟨0, by decide⟩
    · rw [hr]
    · exact (thetaR_strictMono (show (⟨0, by decide⟩ : Fin 12) < r from
        lt_of_le_of_ne (Fin.zero_le r) (Ne.symm hr))).le
  have hcutBnd : ∀ r : Fin 12,
      L ^ (thetaR r) / 2 < blkLam L₂ (cutM L r) ∧ blkLam L₂ (cutM L r) ≤ L ^ (thetaR r) := by
    intro r
    have hu : 2 ≤ L ^ (thetaR r) / L₂ ^ 2 := by
      rw [le_div_iff₀ hL2sq_pos]
      have hmono := Real.rpow_le_rpow_of_exponent_le hL1 (hθ_ge0 r)
      linarith
    have hb := log_div_log2_floor_bounds hu
    unfold blkLam cutM
    rw [← hL2def]
    constructor
    · have := mul_lt_mul_of_pos_right hb.1 hL2sq_pos
      have heq : L ^ thetaR r / L₂ ^ 2 / 2 * L₂ ^ 2 = L ^ thetaR r / 2 := by field_simp
      linarith
    · have := mul_le_mul_of_nonneg_right hb.2 hL2sq_pos.le
      have heq : L ^ thetaR r / L₂ ^ 2 * L₂ ^ 2 = L ^ thetaR r := by field_simp
      linarith
  have hcut0 : 0 < cutM L ⟨0, by decide⟩ := by
    have h1 : 4 ≤ L ^ (thetaR ⟨0, by decide⟩) / L₂ ^ 2 := by
      rw [le_div_iff₀ hL2sq_pos]; linarith
    have h2 : 1 ≤ Real.log (L ^ (thetaR ⟨0, by decide⟩) / L₂ ^ 2) / Real.log 2 := by
      rw [le_div_iff₀ hlog2, one_mul]
      exact Real.log_le_log (by norm_num) (by linarith)
    unfold cutM
    rw [← hL2def]
    exact Nat.floor_pos.mpr h2
  have hcutMono : ∀ r : Fin 11, cutM L r.castSucc < cutM L r.succ := by
    intro r
    by_contra hle
    have hle' : cutM L r.succ ≤ cutM L r.castSucc := by omega
    have h1 : blkLam L₂ (cutM L r.succ) ≤ blkLam L₂ (cutM L r.castSucc) := by
      unfold blkLam
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle') hL2sq_pos.le
    have h2 := (hcutBnd r.succ).1
    have h3 := (hcutBnd r.castSucc).2
    have h4 : 2 * L ^ (thetaR r.castSucc) ≤ L ^ (thetaR r.succ) := by
      have hm := mul_le_mul_of_nonneg_right (hstepsL r) (Real.rpow_nonneg hLpos.le (thetaR r.castSucc))
      rw [← Real.rpow_add hLpos, sub_add_cancel] at hm
      exact hm
    linarith
  have hlast_raw : 2 ≤ L ^ (1 - 2 * g) / L₂ ^ 2 := by
    rw [le_div_iff₀ hL2sq_pos]; linarith
  have hlast_pos : 1 ≤ Nat.floor (Real.log (L ^ (1 - 2 * g) / L₂ ^ 2) / Real.log 2) := by
    apply Nat.floor_pos.mpr
    rw [le_div_iff₀ hlog2, one_mul]
    have h4 : (4 : ℝ) ≤ L ^ (1 - 2 * g) / L₂ ^ 2 := by rw [le_div_iff₀ hL2sq_pos]; linarith
    exact Real.log_le_log (by norm_num) (by linarith)
  have hlastBnd : L ^ (1 - 2 * g) / 4 < blkLam L₂ (lastM L g) ∧
      2 * blkLam L₂ (lastM L g) ≤ L ^ (1 - 2 * g) := by
    have hb := log_div_log2_floor_bounds hlast_raw
    set N0 := Nat.floor (Real.log (L ^ (1 - 2 * g) / L₂ ^ 2) / Real.log 2) with hN0
    have hlm : lastM L g + 1 = N0 := by unfold lastM; rw [← hL2def, ← hN0]; omega
    have h2eq : (2 : ℝ) * (2 : ℝ) ^ (lastM L g) = (2 : ℝ) ^ N0 := by
      rw [← hlm, pow_succ, mul_comm]
    unfold blkLam
    constructor
    · have h1 := mul_lt_mul_of_pos_right hb.1 hL2sq_pos
      have heq : L ^ (1 - 2 * g) / L₂ ^ 2 / 2 * L₂ ^ 2 = L ^ (1 - 2 * g) / 2 := by field_simp
      rw [heq, ← h2eq] at h1
      linarith
    · have h1 := mul_le_mul_of_nonneg_right hb.2 hL2sq_pos.le
      have heq : L ^ (1 - 2 * g) / L₂ ^ 2 * L₂ ^ 2 = L ^ (1 - 2 * g) := by field_simp
      rw [heq, ← h2eq] at h1
      linarith
  have hcutLast : cutM L ⟨11, by decide⟩ < lastM L g := by
    by_contra hle
    have hle' : lastM L g ≤ cutM L ⟨11, by decide⟩ := by omega
    have h1 : blkLam L₂ (lastM L g) ≤ blkLam L₂ (cutM L ⟨11, by decide⟩) := by
      unfold blkLam
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle') hL2sq_pos.le
    have h2 : 4 * L ^ (thetaR ⟨11, by decide⟩) ≤ L ^ (1 - 2 * g) := by
      have hm := mul_le_mul_of_nonneg_right h11lastL
        (Real.rpow_nonneg hLpos.le (thetaR ⟨11, by decide⟩))
      rw [← Real.rpow_add hLpos, sub_add_cancel] at hm
      exact hm
    linarith [hlastBnd.1, (hcutBnd ⟨11, by decide⟩).2]
  have hpowHalf : L ^ (1 - 2 * g) < L / 2 := by
    have hm := mul_le_mul_of_nonneg_left h2gL (Real.rpow_nonneg hLpos.le (1 - 2 * g))
    rw [← Real.rpow_add hLpos, show (1 - 2 * g) + 2 * g = 1 by ring, Real.rpow_one] at hm
    have hp : 0 < L ^ (1 - 2 * g) := Real.rpow_pos_of_pos hLpos _
    linarith
  have hlastLe : (lastM L g : ℝ) + 1 ≤ 2 * L₂ := by
    set N0 := Nat.floor (Real.log (L ^ (1 - 2 * g) / L₂ ^ 2) / Real.log 2) with hN0
    have hlm : lastM L g + 1 = N0 := by unfold lastM; rw [← hL2def, ← hN0]; omega
    have hN0R : (lastM L g : ℝ) + 1 = (N0 : ℝ) := by exact_mod_cast hlm
    rw [hN0R]
    have hq0 : 0 ≤ Real.log (L ^ (1 - 2 * g) / L₂ ^ 2) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
    have hfl : (N0 : ℝ) ≤ Real.log (L ^ (1 - 2 * g) / L₂ ^ 2) / Real.log 2 := Nat.floor_le hq0
    have hlog_le : Real.log (L ^ (1 - 2 * g) / L₂ ^ 2) ≤ L₂ := by
      have hsub : L ^ (1 - 2 * g) / L₂ ^ 2 ≤ L := by
        have h1 : L ^ (1 - 2 * g) ≤ L := by
          calc L ^ (1 - 2 * g) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
            _ = L := Real.rpow_one L
        exact (div_le_self (by positivity) (by nlinarith)).trans h1
      exact Real.log_le_log (by positivity) hsub
    have hdiv : Real.log (L ^ (1 - 2 * g) / L₂ ^ 2) / Real.log 2 ≤ L₂ / (1 / 2) := by
      calc _ ≤ L₂ / Real.log 2 := div_le_div_of_nonneg_right hlog_le hlog2.le
        _ ≤ L₂ / (1 / 2) := div_le_div_of_nonneg_left hL2_pos.le (by norm_num) hlog2_ge
    linarith
  exact ⟨hx100, hL2_10, hcut0, hcutMono, hcutLast, hcutBnd, hlastBnd, hpowHalf, hlastLe⟩

/-! ### 2. Disjointness and exact block/cell unions -/

lemma blkLam_strictMono {L₂ : ℝ} (hL₂ : 0 < L₂) : StrictMono (blkLam L₂) := by
  intro a b hab
  unfold blkLam
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) hab) (by positivity)

lemma blkLam_succ (L₂ : ℝ) (m : ℕ) : blkLam L₂ (m + 1) = 2 * blkLam L₂ m := by
  unfold blkLam; rw [pow_succ]; ring

lemma blkLam_step_three {L₂ : ℝ} {a b : ℕ} (hab : a + 3 ≤ b) :
    7 * blkLam L₂ a ≤ blkLam L₂ b := by
  unfold blkLam
  have h1 : (8 : ℝ) * (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := by
    calc (8 : ℝ) * (2 : ℝ) ^ a = (2 : ℝ) ^ (a + 3) := by rw [pow_add]; norm_num; ring
      _ ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
  have hsq : 0 ≤ L₂ ^ 2 := sq_nonneg L₂
  have h7 : (7 : ℝ) * (2 : ℝ) ^ a ≤ (8 : ℝ) * (2 : ℝ) ^ a := by
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) a]
  have hmul := mul_le_mul_of_nonneg_right (h7.trans h1) hsq
  linarith

lemma Blk_disjoint {x : ℝ} (hL₂ : 0 < Real.log (Real.log x)) {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (Blk x m₁) (Blk x m₂) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := (Finset.mem_filter.mp hp1).2
  have h2 := (Finset.mem_filter.mp hp2).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : 2 * blkLam (Real.log (Real.log x)) m₁ ≤ blkLam (Real.log (Real.log x)) m₂ := by
      rw [← blkLam_succ]
      exact (blkLam_strictMono hL₂).monotone (by omega)
    have := Real.exp_le_exp.mpr hle
    linarith [h1.2.2, h2.2.1]
  · have hle : 2 * blkLam (Real.log (Real.log x)) m₂ ≤ blkLam (Real.log (Real.log x)) m₁ := by
      rw [← blkLam_succ]
      exact (blkLam_strictMono hL₂).monotone (by omega)
    have := Real.exp_le_exp.mpr hle
    linarith [h2.2.2, h1.2.1]

lemma Blk_biUnion_Icc {x : ℝ} (hL₂ : 0 < Real.log (Real.log x)) {a b : ℕ} (hab : a ≤ b) :
    (Finset.Icc a b).biUnion (Blk x) =
      (Finset.Icc 1 (Nat.floor x)).filter (fun p =>
        Nat.Prime p ∧
        Real.exp (blkLam (Real.log (Real.log x)) a) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * blkLam (Real.log (Real.log x)) b)) := by
  set L₂ := Real.log (Real.log x)
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Blk]
  constructor
  · rintro ⟨m, ⟨hma, hmb⟩, hpI, hpr, hlo, hhi⟩
    refine ⟨hpI, hpr, ?_, ?_⟩
    · exact lt_of_le_of_lt (Real.exp_le_exp.mpr ((blkLam_strictMono hL₂).monotone hma)) hlo
    · exact le_trans hhi (Real.exp_le_exp.mpr (by
        have := (blkLam_strictMono hL₂).monotone hmb; linarith))
  · rintro ⟨hpI, hpr, hlo, hhi⟩
    -- Pick the largest `m ∈ [a, b]` with `Real.exp (blkLam L₂ m) < p`
    set S := (Finset.Icc a b).filter (fun m => Real.exp (blkLam L₂ m) < (p : ℝ))
    have hSne : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, hlo⟩⟩
    set m := S.max' hSne
    have hmS : m ∈ S := Finset.max'_mem S hSne
    have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1
    have hmlo : Real.exp (blkLam L₂ m) < (p : ℝ) := (Finset.mem_filter.mp hmS).2
    refine ⟨m, hmI, hpI, hpr, hmlo, ?_⟩
    by_cases hmb : m = b
    · rw [hmb]; exact hhi
    · have hm1 : m + 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hnot : m + 1 ∉ S := by
        intro hmem
        have := Finset.le_max' S (m + 1) hmem
        omega
      rw [← blkLam_succ]
      by_contra hgt
      exact hnot (Finset.mem_filter.mpr ⟨hm1, not_le.mp hgt⟩)

lemma cellBlocks_disjoint {x g : ℝ} (hc : GoodCutoff x g) {i j : Fin 13} (hij : i ≠ j) :
    Disjoint (cellBlocks (Real.log x) g i) (cellBlocks (Real.log x) g j) := by
  have hst := hc.hcutStrict
  have hcl := hc.hcutLast
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  unfold cellBlocks at hm1 hm2
  split_ifs at hm1 hm2 <;> simp only [Finset.mem_Icc, Finset.mem_Ioc] at hm1 hm2
  · exact hij (Fin.ext (by omega))
  · have hle : cutM (Real.log x) ⟨0, by decide⟩ ≤ cutM (Real.log x) ⟨j.val - 1, by omega⟩ :=
      hst.monotone (show (⟨0, by decide⟩ : Fin 12) ≤ ⟨j.val - 1, by omega⟩ from Fin.zero_le _)
    omega
  · have hle : cutM (Real.log x) ⟨0, by decide⟩ ≤ cutM (Real.log x) ⟨11, by decide⟩ :=
      hst.monotone (show (⟨0, by decide⟩ : Fin 12) ≤ ⟨11, by decide⟩ from Fin.zero_le _)
    omega
  · have hle : cutM (Real.log x) ⟨0, by decide⟩ ≤ cutM (Real.log x) ⟨i.val - 1, by omega⟩ :=
      hst.monotone (show (⟨0, by decide⟩ : Fin 12) ≤ ⟨i.val - 1, by omega⟩ from Fin.zero_le _)
    omega
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : cutM (Real.log x) ⟨i.val, by omega⟩ ≤ cutM (Real.log x) ⟨j.val - 1, by omega⟩ :=
        hst.monotone (Fin.mk_le_mk.mpr (by omega))
      omega
    · have hle : cutM (Real.log x) ⟨j.val, by omega⟩ ≤ cutM (Real.log x) ⟨i.val - 1, by omega⟩ :=
        hst.monotone (Fin.mk_le_mk.mpr (by omega))
      omega
  · have hle : cutM (Real.log x) ⟨i.val, by omega⟩ ≤ cutM (Real.log x) ⟨11, by decide⟩ :=
      hst.monotone (Fin.mk_le_mk.mpr (by omega))
    omega
  · have hle : cutM (Real.log x) ⟨0, by decide⟩ ≤ cutM (Real.log x) ⟨11, by decide⟩ :=
      hst.monotone (Fin.zero_le _)
    omega
  · have hle : cutM (Real.log x) ⟨j.val, by omega⟩ ≤ cutM (Real.log x) ⟨11, by decide⟩ :=
      hst.monotone (Fin.mk_le_mk.mpr (by omega))
    omega
  · exact hij (Fin.ext (by omega))

lemma cellBlocks_biUnion_prefix {x g : ℝ} (hc : GoodCutoff x g) (r : Fin 12) :
    (Finset.univ.filter (fun i : Fin 13 => i.val ≤ r.val)).biUnion (cellBlocks (Real.log x) g) =
      Finset.Icc 0 (cutM (Real.log x) r) := by
  have hst := hc.hcutStrict
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hir, hm⟩
    unfold cellBlocks at hm
    have hi12 : i.val < 12 := by omega
    split_ifs at hm with h0
    · simp only [Finset.mem_Icc] at hm
      have hle : cutM (Real.log x) ⟨0, by decide⟩ ≤ cutM (Real.log x) r :=
        hst.monotone (Fin.zero_le _)
      omega
    · simp only [Finset.mem_Ioc] at hm
      have hle : cutM (Real.log x) ⟨i.val, hi12⟩ ≤ cutM (Real.log x) r :=
        hst.monotone (Fin.mk_le_mk.mpr hir)
      omega
  · rintro ⟨_, hmr⟩
    by_cases hm0 : m ≤ cutM (Real.log x) ⟨0, by decide⟩
    · refine ⟨⟨0, by decide⟩, Nat.zero_le _, ?_⟩
      unfold cellBlocks
      simp only [Fin.val_mk, ↓reduceDIte, Finset.mem_Icc]
      exact ⟨Nat.zero_le _, hm0⟩
    · set S := (Finset.univ : Finset (Fin 12)).filter (fun t => m ≤ cutM (Real.log x) t)
      have hSne : S.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmr⟩⟩
      set t := S.min' hSne
      have htS : t ∈ S := Finset.min'_mem S hSne
      have hmt : m ≤ cutM (Real.log x) t := (Finset.mem_filter.mp htS).2
      have htr : t ≤ r := Finset.min'_le S r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmr⟩)
      have ht0 : t.val ≠ 0 := by
        intro h0; have : t = ⟨0, by decide⟩ := Fin.ext h0; rw [this] at hmt; exact hm0 hmt
      have hprev : cutM (Real.log x) ⟨t.val - 1, by omega⟩ < m := by
        by_contra hle
        have hmem : (⟨t.val - 1, by omega⟩ : Fin 12) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
        have := Finset.min'_le S _ hmem
        have : t.val ≤ t.val - 1 := this
        omega
      refine ⟨⟨t.val, by omega⟩, by exact htr, ?_⟩
      unfold cellBlocks
      rw [dif_neg ht0, dif_pos t.isLt]
      exact Finset.mem_Ioc.mpr ⟨hprev, hmt⟩

lemma cellBlocks_biUnion_univ {x g : ℝ} (hc : GoodCutoff x g) :
    Finset.univ.biUnion (cellBlocks (Real.log x) g) = Finset.Icc 0 (lastM (Real.log x) g) := by
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hm⟩
    by_cases hi : i.val ≤ 11
    · have hm' : m ∈ (Finset.univ.filter (fun j : Fin 13 => j.val ≤ (⟨11, by decide⟩ : Fin 12).val)).biUnion
          (cellBlocks (Real.log x) g) :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hm⟩
      rw [cellBlocks_biUnion_prefix hc ⟨11, by decide⟩, Finset.mem_Icc] at hm'
      have := hc.hcutLast; omega
    · have hi12 : i = ⟨12, by decide⟩ := Fin.ext (by simp; omega)
      rw [hi12] at hm; unfold cellBlocks at hm
      simp only [show ¬(12 : ℕ) = 0 by decide, show ¬(12 : ℕ) < 12 by decide, ↓reduceDIte,
        Finset.mem_Ioc] at hm
      omega
  · rintro ⟨_, hml⟩
    by_cases hm11 : m ≤ cutM (Real.log x) ⟨11, by decide⟩
    · have hm' : m ∈ Finset.Icc 0 (cutM (Real.log x) ⟨11, by decide⟩) :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm11⟩
      rw [← cellBlocks_biUnion_prefix hc ⟨11, by decide⟩, Finset.mem_biUnion] at hm'
      obtain ⟨i, _, hi⟩ := hm'
      exact ⟨i, hi⟩
    · refine ⟨⟨12, by decide⟩, ?_⟩
      unfold cellBlocks
      simp only [show ¬(12 : ℕ) = 0 by decide, show ¬(12 : ℕ) < 12 by decide, ↓reduceDIte,
        Finset.mem_Ioc]
      omega

lemma CellPrimes_disjoint {x g : ℝ} (hc : GoodCutoff x g) {i j : Fin 13} (hij : i ≠ j) :
    Disjoint (CellPrimes x g i) (CellPrimes x g j) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨m₁, hm1, hp1'⟩ := Finset.mem_biUnion.mp hp1
  obtain ⟨m₂, hm2, hp2'⟩ := Finset.mem_biUnion.mp hp2
  have hne : m₁ ≠ m₂ := by
    intro heq; subst heq
    exact Finset.disjoint_left.mp (cellBlocks_disjoint hc hij) hm1 hm2
  exact Finset.disjoint_left.mp (Blk_disjoint hc.hL2_pos hne) hp1' hp2'

lemma CellPrimes_biUnion_univ {x g : ℝ} (hc : GoodCutoff x g) :
    Finset.univ.biUnion (CellPrimes x g) = allCellPrimes x g := by
  unfold CellPrimes allCellPrimes
  rw [← Finset.biUnion_biUnion, cellBlocks_biUnion_univ hc]

lemma allCellPrimes_eq {x g : ℝ} (hc : GoodCutoff x g) :
    allCellPrimes x g = (Finset.Icc 1 (Nat.floor x)).filter (fun p =>
      Nat.Prime p ∧ zMin x < (p : ℝ) ∧ (p : ℝ) ≤ zHi x g) := by
  unfold allCellPrimes zMin zHi
  rw [Blk_biUnion_Icc hc.hL2_pos (Nat.zero_le _)]
  ext p
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [blkLam, pow_zero, one_mul]

lemma allCellPrimes_mem_iff {x g : ℝ} (hc : GoodCutoff x g) {p : ℕ} :
    p ∈ allCellPrimes x g ↔ Nat.Prime p ∧ zMin x < (p : ℝ) ∧ (p : ℝ) ≤ zHi x g := by
  rw [allCellPrimes_eq hc, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hpr, hlo, hhi⟩
    have hpx : (p : ℝ) ≤ x := hhi.trans (hc.hblk_exp_le_x le_rfl)
    exact ⟨⟨hpr.one_le, Nat.le_floor hpx⟩, hpr, hlo, hhi⟩

lemma CellPrimes_eq_interval {x g : ℝ} (hc : GoodCutoff x g) (i : Fin 13) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ lastM (Real.log x) g ∧
      cellBlocks (Real.log x) g i = Finset.Icc a b ∧
      CellPrimes x g i = (Finset.Icc 1 (Nat.floor x)).filter (fun p =>
        Nat.Prime p ∧
        Real.exp (blkLam (Real.log (Real.log x)) a) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * blkLam (Real.log (Real.log x)) b)) := by
  have hst := hc.hcutStrict
  have hcl := hc.hcutLast
  unfold CellPrimes cellBlocks
  split_ifs with h0 h12
  · refine ⟨0, cutM (Real.log x) ⟨0, by decide⟩, Nat.zero_le _,
      le_trans (hst.monotone (Fin.zero_le _)) hcl.le, rfl,
      Blk_biUnion_Icc hc.hL2_pos (Nat.zero_le _)⟩
  · have hlt : cutM (Real.log x) ⟨i.val - 1, by omega⟩ < cutM (Real.log x) ⟨i.val, h12⟩ :=
      hst (Fin.mk_lt_mk.mpr (by omega))
    have heq : Finset.Ioc (cutM (Real.log x) ⟨i.val - 1, by omega⟩) (cutM (Real.log x) ⟨i.val, h12⟩) =
        Finset.Icc (cutM (Real.log x) ⟨i.val - 1, by omega⟩ + 1) (cutM (Real.log x) ⟨i.val, h12⟩) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    refine ⟨cutM (Real.log x) ⟨i.val - 1, by omega⟩ + 1, cutM (Real.log x) ⟨i.val, h12⟩, by omega,
      le_trans (hst.monotone (Fin.mk_le_mk.mpr (by omega))) hcl.le, heq, ?_⟩
    rw [heq]; exact Blk_biUnion_Icc hc.hL2_pos (by omega)
  · have heq : Finset.Ioc (cutM (Real.log x) ⟨11, by decide⟩) (lastM (Real.log x) g) =
        Finset.Icc (cutM (Real.log x) ⟨11, by decide⟩ + 1) (lastM (Real.log x) g) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    refine ⟨cutM (Real.log x) ⟨11, by decide⟩ + 1, lastM (Real.log x) g, by omega, le_rfl, heq, ?_⟩
    rw [heq]; exact Blk_biUnion_Icc hc.hL2_pos (by omega)

/-! ### 3. Mertens reciprocal mass estimates -/

lemma prime_inv_interval_mertens :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |∑ p ∈ (Finset.Icc 1 (Nat.floor b)).filter (fun p => Nat.Prime p ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b),
          (1 : ℝ) / (p : ℝ) - (Real.log (Real.log b) - Real.log (Real.log a))| ≤ C_M := by
  obtain ⟨C, hC⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨2 * |C| + 1, by positivity, fun a b ha hab => ?_⟩
  have hb : 2 ≤ b := le_trans ha hab
  have hSa := hC a ha
  have hSb := hC b hb
  have hfa : Nat.floor a ≤ Nat.floor b := Nat.floor_mono hab
  have hdiff : (Finset.Icc 1 (Nat.floor b)).filter (fun p => Nat.Prime p ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b) =
      ((Finset.Ioc 0 (Nat.floor b)).filter Nat.Prime) \ ((Finset.Ioc 0 (Nat.floor a)).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hp1, hpb⟩, hpr, hpa, _⟩
      refine ⟨⟨⟨by omega, hpb⟩, hpr⟩, ?_⟩
      rintro ⟨⟨_, hpa'⟩, _⟩
      have : (p : ℝ) ≤ a := le_trans (by exact_mod_cast hpa') (Nat.floor_le (by linarith))
      linarith
    · rintro ⟨⟨⟨hp0, hpb⟩, hpr⟩, hnot⟩
      have hpbR : (p : ℝ) ≤ b := le_trans (by exact_mod_cast hpb) (Nat.floor_le (by linarith))
      have hpa : a < (p : ℝ) := by
        by_contra hle
        exact hnot ⟨⟨hp0, Nat.le_floor (not_lt.mp hle)⟩, hpr⟩
      exact ⟨⟨by omega, hpb⟩, hpr, hpa, hpbR⟩
  have hsub : (Finset.Ioc 0 (Nat.floor a)).filter Nat.Prime ⊆
      (Finset.Ioc 0 (Nat.floor b)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hfa⟩, hp.2⟩
  rw [hdiff, Finset.sum_sdiff_eq_sub hsub]
  have htri : |((∑ p ∈ (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
      (∑ p ∈ (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime, (1 : ℝ) / p)) -
      (Real.log (Real.log b) - Real.log (Real.log a))| ≤
      |(∑ p ∈ (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log b)| +
      |(∑ p ∈ (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log a)| := by
    have heq : ((∑ p ∈ (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
        (∑ p ∈ (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime, (1 : ℝ) / p)) -
        (Real.log (Real.log b) - Real.log (Real.log a)) =
        ((∑ p ∈ (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log b)) -
        ((∑ p ∈ (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log a)) := by ring
    rw [heq]
    exact abs_sub _ _
  have hCa : C ≤ |C| := le_abs_self C
  linarith

lemma blk_inv_sum_le :
    ∃ C_blk : ℝ, 1 ≤ C_blk ∧ ∀ x g : ℝ, GoodCutoff x g →
      ∀ m : ℕ, m ≤ lastM (Real.log x) g →
        ∑ p ∈ Blk x m, (1 : ℝ) / (p : ℝ) ≤ C_blk := by
  obtain ⟨C_M, hCM, hMert⟩ := prime_inv_interval_mertens
  refine ⟨C_M + 2, by linarith, fun x g hc m hm => ?_⟩
  set L₂ := Real.log (Real.log x)
  set a := Real.exp (blkLam L₂ m)
  set b := Real.exp (2 * blkLam L₂ m)
  have hbx : b ≤ x := hc.hblk_exp_le_x hm
  have hlam1 : 1 ≤ blkLam L₂ m := by
    unfold blkLam
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h2 : (100 : ℝ) ≤ L₂ ^ 2 := by nlinarith [hc.hL2]
    nlinarith
  have ha2 : 2 ≤ a := by linarith [Real.add_one_le_exp (blkLam L₂ m)]
  have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  have hblk_eq : Blk x m = (Finset.Icc 1 (Nat.floor b)).filter (fun p =>
      Nat.Prime p ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b) := by
    ext p; simp only [Blk, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1, _⟩, hpr, hlo, hhi⟩
      exact ⟨⟨hp1, Nat.le_floor hhi⟩, hpr, hlo, hhi⟩
    · rintro ⟨⟨hp1, _⟩, hpr, hlo, hhi⟩
      exact ⟨⟨hp1, Nat.le_floor (hhi.trans hbx)⟩, hpr, hlo, hhi⟩
  rw [hblk_eq]
  have hmert := hMert a b ha2 hab
  have hlogab : Real.log (Real.log b) - Real.log (Real.log a) = Real.log 2 := by
    rw [Real.log_exp, Real.log_exp, Real.log_mul (by norm_num) (by linarith)]
    ring
  rw [hlogab] at hmert
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith [(abs_le.mp hmert).2]

lemma cellMass_approx :
    ∃ C_cell : ℝ, 0 < C_cell ∧ ∀ x g : ℝ, 0 < g → g ≤ 1 / 2000000 → GoodCutoff x g →
      ∀ i : Fin 13,
        |cellMass x g i - (if i.val = 12 then wR i - 2 * g else wR i) * Real.log (Real.log x)| ≤
          2 * Real.log (Real.log (Real.log x)) + C_cell := by
  obtain ⟨C_M, hCM, hMert⟩ := prime_inv_interval_mertens
  refine ⟨C_M + 10, by linarith, fun x g hg0 hg hc i => ?_⟩
  set L := Real.log x
  set L₂ := Real.log L
  have hL_pos := hc.hL_pos
  have hL2_10 := hc.hL2
  have hL2_pos : 0 < L₂ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog4_le2 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hlogL2_nn : 0 ≤ Real.log L₂ := Real.log_nonneg (by linarith)
  obtain ⟨a, b, hab, hblast, hcb, hcp⟩ := CellPrimes_eq_interval hc i
  set A := Real.exp (blkLam L₂ a)
  set B := Real.exp (2 * blkLam L₂ b)
  have hBx : B ≤ x := hc.hblk_exp_le_x hblast
  have hlama : 1 ≤ blkLam L₂ a := by
    unfold blkLam
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
    have h2 : (100 : ℝ) ≤ L₂ ^ 2 := by nlinarith
    nlinarith
  have hA2 : 2 ≤ A := by linarith [Real.add_one_le_exp (blkLam L₂ a)]
  have hAB : A ≤ B := Real.exp_le_exp.mpr (by
    have := (blkLam_strictMono hL2_pos).monotone hab; linarith)
  have hcp' : CellPrimes x g i = (Finset.Icc 1 (Nat.floor B)).filter (fun p =>
      Nat.Prime p ∧ A < (p : ℝ) ∧ (p : ℝ) ≤ B) := by
    rw [hcp]; ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1, _⟩, hpr, hlo, hhi⟩; exact ⟨⟨hp1, Nat.le_floor hhi⟩, hpr, hlo, hhi⟩
    · rintro ⟨⟨hp1, _⟩, hpr, hlo, hhi⟩; exact ⟨⟨hp1, Nat.le_floor (hhi.trans hBx)⟩, hpr, hlo, hhi⟩
  have hmert := hMert A B hA2 hAB
  rw [Real.log_exp, Real.log_exp] at hmert
  change |cellMass x g i - _| ≤ _
  unfold cellMass; rw [hcp']
  -- Helper: for any `r : Fin 12`, `|log(2 * blkLam L₂ (cutM L r)) - thetaR r * L₂| ≤ 1`
  have hlog_cut : ∀ r : Fin 12,
      |Real.log (2 * blkLam L₂ (cutM L r)) - thetaR r * L₂| ≤ 1 := by
    intro r
    have ⟨hlo, hhi⟩ := hc.hcutBnd r
    have h1 : L ^ (thetaR r) < 2 * blkLam L₂ (cutM L r) := by linarith
    have h2 : 2 * blkLam L₂ (cutM L r) ≤ 2 * L ^ (thetaR r) := by linarith
    have hl1 := Real.log_le_log (Real.rpow_pos_of_pos hL_pos _) h1.le
    have hl2 := Real.log_le_log (by linarith [Real.rpow_pos_of_pos hL_pos (thetaR r)]) h2
    rw [Real.log_rpow hL_pos] at hl1
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL_pos _).ne', Real.log_rpow hL_pos] at hl2
    rw [abs_le]; constructor <;> linarith
  -- Now split by `i = 0`, `1 ≤ i ≤ 11`, `i = 12`
  have hlog_diff : |Real.log (2 * blkLam L₂ b) - Real.log (blkLam L₂ a) -
      (if i.val = 12 then wR i - 2 * g else wR i) * L₂| ≤ 2 * Real.log L₂ + 4 := by
    unfold cellBlocks at hcb
    split_ifs at hcb with h0 h12
    · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h0
      have ha0 : a = 0 := by
        have hmem : 0 ∈ Finset.Icc a b := hcb ▸ Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
        have := (Finset.mem_Icc.mp hmem).1; omega
      have hb0 : b = cutM L ⟨0, by decide⟩ := by
        have h1 : b ∈ Finset.Icc 0 (cutM L ⟨0, by decide⟩) :=
          hcb ▸ Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
        have h2 : cutM L ⟨0, by decide⟩ ∈ Finset.Icc a b :=
          hcb ▸ Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).2; omega
      rw [ha0, hb0, hi0]
      simp only [show ¬(0 : ℕ) = 12 by decide, ↓reduceIte]
      have hw0 : wR ⟨0, by decide⟩ = thetaR ⟨0, by decide⟩ := by
        unfold wR wQ wN thetaR thetaQ thetaN; norm_num
      rw [hw0]
      have hlogA : Real.log (blkLam L₂ 0) = 2 * Real.log L₂ := by
        unfold blkLam; rw [pow_zero, one_mul, Real.log_pow]; push_cast; ring
      rw [hlogA]
      have hc0 := hlog_cut ⟨0, by decide⟩
      rw [abs_le] at hc0 ⊢
      constructor <;> linarith
    · have hne12 : i.val ≠ 12 := by omega
      simp only [hne12, ↓reduceIte]
      have hlt : cutM L ⟨i.val - 1, by omega⟩ < cutM L ⟨i.val, h12⟩ := by
        dsimp only [L]
        exact hc.hcutStrict (show (⟨i.val - 1, by omega⟩ : Fin 12) < ⟨i.val, h12⟩ from
          Fin.mk_lt_mk.mpr (by omega))
      have ha_eq : a = cutM L ⟨i.val - 1, by omega⟩ + 1 := by
        have h1 : a ∈ Finset.Ioc (cutM L ⟨i.val - 1, by omega⟩) (cutM L ⟨i.val, h12⟩) := by
          dsimp only [L] at *; exact hcb ▸ Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
        have h2 : cutM L ⟨i.val - 1, by omega⟩ + 1 ∈ Finset.Icc a b := by
          dsimp only [L] at *; exact hcb ▸ Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        have := (Finset.mem_Ioc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
      have hb_eq : b = cutM L ⟨i.val, h12⟩ := by
        have h1 : b ∈ Finset.Ioc (cutM L ⟨i.val - 1, by omega⟩) (cutM L ⟨i.val, h12⟩) := by
          dsimp only [L] at *; exact hcb ▸ Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
        have h2 : cutM L ⟨i.val, h12⟩ ∈ Finset.Icc a b := by
          dsimp only [L] at *; exact hcb ▸ Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩
        have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Icc.mp h2).2; omega
      rw [ha_eq, hb_eq, blkLam_succ]
      have hc1 := hlog_cut ⟨i.val - 1, by omega⟩
      have hc2 := hlog_cut ⟨i.val, h12⟩
      have hw : wR i = thetaR ⟨i.val, h12⟩ - thetaR ⟨i.val - 1, by omega⟩ := by
        have hr := thetaR_wR_step ⟨i.val - 1, by omega⟩
        have hi_eq : (⟨(i.val - 1) + 1, by omega⟩ : Fin 13) = i := Fin.ext (by simp; omega)
        have h1' : (⟨i.val - 1, by omega⟩ : Fin 11).succ = ⟨i.val, h12⟩ := Fin.ext (by simp; omega)
        have h2' : (⟨i.val - 1, by omega⟩ : Fin 11).castSucc = ⟨i.val - 1, by omega⟩ := Fin.ext rfl
        rw [hi_eq, h1', h2'] at hr
        exact hr.symm
      rw [hw]
      rw [abs_le] at hc1 hc2 ⊢
      constructor <;> linarith
    · have hi12 : i.val = 12 := by omega
      simp only [hi12, ↓reduceIte]
      have hcl : cutM L ⟨11, by decide⟩ < lastM L g := by dsimp only [L]; exact hc.hcutLast
      have ha_eq : a = cutM L ⟨11, by decide⟩ + 1 := by
        have h1 : a ∈ Finset.Ioc (cutM L ⟨11, by decide⟩) (lastM L g) := by
          dsimp only [L] at *; exact hcb ▸ Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
        have h2 : cutM L ⟨11, by decide⟩ + 1 ∈ Finset.Icc a b := by
          dsimp only [L] at *; exact hcb ▸ Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        have := (Finset.mem_Ioc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
      have hb_eq : b = lastM L g := by
        have h1 : b ∈ Finset.Ioc (cutM L ⟨11, by decide⟩) (lastM L g) := by
          dsimp only [L] at *; exact hcb ▸ Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
        have h2 : lastM L g ∈ Finset.Icc a b := by
          dsimp only [L] at *; exact hcb ▸ Finset.mem_Ioc.mpr ⟨hcl, le_rfl⟩
        have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Icc.mp h2).2; omega
      rw [ha_eq, hb_eq, blkLam_succ]
      have hc11 := hlog_cut ⟨11, by decide⟩
      have hlast_log : |Real.log (2 * blkLam L₂ (lastM L g)) - (1 - 2 * g) * L₂| ≤ 1 := by
        have ⟨hlo, hhi⟩ := hc.hlastBnd
        have h1 : L ^ (1 - 2 * g) / 2 < 2 * blkLam L₂ (lastM L g) := by linarith
        have hl1 := Real.log_le_log (by positivity) h1.le
        have hl2 := Real.log_le_log (by linarith [Real.rpow_pos_of_pos hL_pos (1 - 2 * g)]) hhi
        rw [Real.log_div (Real.rpow_pos_of_pos hL_pos _).ne' (by norm_num), Real.log_rpow hL_pos] at hl1
        rw [Real.log_rpow hL_pos] at hl2
        rw [abs_le]; constructor <;> linarith
      have hw12 : wR i = 1 - thetaR ⟨11, by decide⟩ := by
        have hi_eq : i = ⟨12, by decide⟩ := Fin.ext hi12
        rw [hi_eq]; unfold wR wQ wN thetaR thetaQ thetaN; norm_num
      rw [hw12]
      rw [abs_le] at hc11 hlast_log ⊢
      constructor <;> linarith
  have htri := abs_add_le
    ((∑ p ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun p => Nat.Prime p ∧ A < (p : ℝ) ∧ (p : ℝ) ≤ B),
        (1 : ℝ) / p) - (Real.log (2 * blkLam L₂ b) - Real.log (blkLam L₂ a)))
    ((Real.log (2 * blkLam L₂ b) - Real.log (blkLam L₂ a)) -
      (if i.val = 12 then wR i - 2 * g else wR i) * L₂)
  have heq : ((∑ p ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun p => Nat.Prime p ∧ A < (p : ℝ) ∧ (p : ℝ) ≤ B),
      (1 : ℝ) / p) - (Real.log (2 * blkLam L₂ b) - Real.log (blkLam L₂ a))) +
      ((Real.log (2 * blkLam L₂ b) - Real.log (blkLam L₂ a)) -
        (if i.val = 12 then wR i - 2 * g else wR i) * L₂) =
      (∑ p ∈ (Finset.Icc 1 ⌊B⌋₊).filter (fun p => Nat.Prime p ∧ A < (p : ℝ) ∧ (p : ℝ) ≤ B),
        (1 : ℝ) / p) - (if i.val = 12 then wR i - 2 * g else wR i) * L₂ := by ring
  rw [heq] at htri
  linarith

lemma tail_hi_inv_sum :
    ∃ C_t : ℝ, 0 < C_t ∧ ∀ x g : ℝ, 0 < g → g ≤ 1 / 2000000 → GoodCutoff x g →
      ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ zHi x g < (p : ℝ)),
        (1 : ℝ) / (p : ℝ) ≤ 2 * g * Real.log (Real.log x) + C_t := by
  obtain ⟨C_M, hCM, hMert⟩ := prime_inv_interval_mertens
  refine ⟨C_M + 2, by linarith, fun x g hg0 hg hc => ?_⟩
  have hLpos := hc.hL_pos
  have hL2 := hc.hL2
  have hzHi2 : 2 ≤ zHi x g := by
    have h1 := hc.hzHi_ge_exp
    have h2 : (1 : ℝ) ≤ (Real.log x) ^ (1 - 2 * g) / 2 := by
      have hLge := hc.hL_ge
      have h10 : (10 : ℝ) ≤ Real.log x := by linarith [Real.add_one_le_exp (10 : ℝ)]
      have hpow : (10 : ℝ) ^ (1 / 2 : ℝ) ≤ (Real.log x) ^ (1 - 2 * g) := by
        calc (10 : ℝ) ^ (1 / 2 : ℝ) ≤ (10 : ℝ) ^ (1 - 2 * g) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ ≤ (Real.log x) ^ (1 - 2 * g) := Real.rpow_le_rpow (by norm_num) h10 (by linarith)
      have hsq : (2 : ℝ) ≤ (10 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    linarith [Real.add_one_le_exp ((Real.log x) ^ (1 - 2 * g) / 2)]
  have hzHix : zHi x g ≤ x := hc.hblk_exp_le_x le_rfl
  have hfilt : (Finset.Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ zHi x g < (p : ℝ)) =
      (Finset.Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ zHi x g < (p : ℝ) ∧ (p : ℝ) ≤ x) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr, hlo⟩
      exact ⟨⟨h1, h2⟩, hpr, hlo, le_trans (by exact_mod_cast h2) (Nat.floor_le (by linarith [hc.hx]))⟩
    · rintro ⟨hI, hpr, hlo, _⟩; exact ⟨hI, hpr, hlo⟩
  rw [hfilt]
  have hm := hMert (zHi x g) x hzHi2 hzHix
  have hlog_zHi : (1 - 2 * g) * Real.log (Real.log x) - 1 ≤ Real.log (Real.log (zHi x g)) := by
    have h1 : (Real.log x) ^ (1 - 2 * g) / 2 ≤ Real.log (zHi x g) := by
      have := Real.log_le_log (Real.exp_pos _) hc.hzHi_ge_exp
      rwa [Real.log_exp] at this
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (Real.rpow_pos_of_pos hLpos _).ne' (by norm_num), Real.log_rpow hLpos] at h2
    linarith [Real.log_two_lt_d9]
  linarith [(abs_le.mp hm).2]

lemma tail_lo_inv_sum :
    ∃ C_t : ℝ, 0 < C_t ∧ ∀ x g : ℝ, GoodCutoff x g →
      ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ (p : ℝ) ≤ zMin x),
        (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (Real.log x)) + C_t := by
  obtain ⟨C, hC⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨|C| + 1, by positivity, fun x g hc => ?_⟩
  have hzMin2 : 2 ≤ zMin x := by linarith [hc.hzMin_gt_three]
  have hzMinx : zMin x ≤ x := by
    have h1 : blkLam (Real.log (Real.log x)) 0 ≤ 2 * blkLam (Real.log (Real.log x)) 0 := by
      unfold blkLam; linarith [sq_nonneg (Real.log (Real.log x))]
    have h2 : zMin x = Real.exp (blkLam (Real.log (Real.log x)) 0) := by
      unfold zMin blkLam; simp
    rw [h2]
    exact (Real.exp_le_exp.mpr h1).trans (hc.hblk_exp_le_x (Nat.zero_le _))
  have hfilt : (Finset.Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ (p : ℝ) ≤ zMin x) =
      (Finset.Ioc 0 (Nat.floor (zMin x))).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, hpr, hle⟩; exact ⟨⟨by omega, Nat.le_floor hle⟩, hpr⟩
    · rintro ⟨⟨h1, h2⟩, hpr⟩
      have hle : (p : ℝ) ≤ zMin x := le_trans (by exact_mod_cast h2) (Nat.floor_le (by linarith))
      exact ⟨⟨by omega, Nat.le_floor (hle.trans hzMinx)⟩, hpr, hle⟩
  rw [hfilt]
  have hm := hC (zMin x) hzMin2
  have hlog : Real.log (Real.log (zMin x)) = 2 * Real.log (Real.log (Real.log x)) := by
    unfold zMin; rw [Real.log_exp, Real.log_pow]; push_cast; ring
  rw [hlog] at hm
  linarith [(abs_le.mp hm).2, le_abs_self C]

/-! ### 4. Product sets `E_all`, `E_prof`, `E_bad`, `E_good_sep`, and mass formulas -/

open Classical in
def blkOf (x g : ℝ) (p : ℕ) : ℕ :=
  if h : ∃ m ∈ Finset.Icc 0 (lastM (Real.log x) g), p ∈ Blk x m then Classical.choose h else 0

lemma blkOf_spec {x g : ℝ} {p : ℕ} (hp : p ∈ allCellPrimes x g) :
    blkOf x g p ∈ Finset.Icc 0 (lastM (Real.log x) g) ∧ p ∈ Blk x (blkOf x g p) := by
  have h : ∃ m ∈ Finset.Icc 0 (lastM (Real.log x) g), p ∈ Blk x m := Finset.mem_biUnion.mp hp
  unfold blkOf
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma blkOf_eq_of_mem {x g : ℝ} (hc : GoodCutoff x g) {m p : ℕ}
    (hm : m ∈ Finset.Icc 0 (lastM (Real.log x) g)) (hp : p ∈ Blk x m) :
    blkOf x g p = m := by
  have hall : p ∈ allCellPrimes x g := Finset.mem_biUnion.mpr ⟨m, hm, hp⟩
  have hsp := blkOf_spec hall
  by_contra hne
  exact Finset.disjoint_left.mp (Blk_disjoint hc.hL2_pos hne) hsp.2 hp

lemma blkOf_mem_cellBlocks_iff {x g : ℝ} (hc : GoodCutoff x g) {p : ℕ} (hp : p ∈ allCellPrimes x g)
    (i : Fin 13) :
    p ∈ CellPrimes x g i ↔ blkOf x g p ∈ cellBlocks (Real.log x) g i := by
  constructor
  · intro hi
    obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hi
    have hm_all : m ∈ Finset.Icc 0 (lastM (Real.log x) g) := by
      rw [← cellBlocks_biUnion_univ hc]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩
    rw [blkOf_eq_of_mem hc hm_all hpm]
    exact hm
  · intro hm
    exact Finset.mem_biUnion.mpr ⟨blkOf x g p, hm, (blkOf_spec hp).2⟩

open Classical in
def profOf (x g : ℝ) (e : ℕ) : Fin 13 → ℕ :=
  fun i => (e.primeFactors.filter (fun p => p ∈ CellPrimes x g i)).card

def IsSep (x g : ℝ) (e : ℕ) : Prop :=
  ∀ p ∈ e.primeFactors, ∀ q ∈ e.primeFactors, p ≠ q →
    3 ≤ Nat.dist (blkOf x g p) (blkOf x g q)

open Classical in
def E_all (x g : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor x)).filter (fun e =>
    Squarefree e ∧ e.primeFactors.card = n ∧ e.primeFactors ⊆ allCellPrimes x g)

open Classical in
def E_prof (x g : ℝ) (n : ℕ) (v : Fin 13 → ℕ) : Finset ℕ :=
  (E_all x g n).filter (fun e => profOf x g e = v)

open Classical in
def E_bad (x g : ℝ) (n : ℕ) : Finset ℕ :=
  (E_all x g n).filter (fun e => ¬ isGoodVec (profOf x g e))

open Classical in
def E_good_sep (x g : ℝ) (n : ℕ) : Finset ℕ :=
  (E_all x g n).filter (fun e => isGoodVec (profOf x g e) ∧ IsSep x g e)

open Classical in
def E_coll (x g : ℝ) (n : ℕ) : Finset ℕ :=
  (E_all x g n).filter (fun e => ¬ IsSep x g e)

lemma profOf_mem_Vec {x g : ℝ} (hc : GoodCutoff x g) {n e : ℕ} (he : e ∈ E_all x g n) :
    profOf x g e ∈ Vec n := by
  obtain ⟨_, _, hcard, hsub⟩ := Finset.mem_filter.mp he
  have hsum : ∑ i : Fin 13, profOf x g e i = n := by
    unfold profOf
    rw [← Finset.card_biUnion]
    · have heq : Finset.univ.biUnion (fun i : Fin 13 =>
          e.primeFactors.filter (fun p => p ∈ CellPrimes x g i)) = e.primeFactors := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨_, hp, _⟩; exact hp
        · intro hp
          have hp' : p ∈ Finset.univ.biUnion (CellPrimes x g) := by
            rw [CellPrimes_biUnion_univ hc]; exact hsub hp
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp'
          exact ⟨i, hp, hi⟩
      rw [heq, hcard]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact Finset.disjoint_left.mp (CellPrimes_disjoint hc hij)
        (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hsum⟩
  have hle : profOf x g e i ≤ ∑ j : Fin 13, profOf x g e j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Exact identity relating `m! * ∑_{T ∈ S.powersetCard m} ∏_{p ∈ T} (1/p)` to injective tuples. -/
private lemma factorial_mul_sum_powersetCard_inv_eq (S : Finset ℕ) (m : ℕ) :
    (Nat.factorial m : ℝ) * ∑ T ∈ S.powersetCard m, (∏ p ∈ T, (1 : ℝ) / (p : ℝ)) =
      ∑ t ∈ (Fintype.piFinset (fun _ : Fin m => S)).filter (fun t : Fin m → ℕ => Function.Injective t),
        ∏ a : Fin m, (1 : ℝ) / (t a : ℝ) := by
  classical
  set Inj := (Fintype.piFinset (fun _ : Fin m => S)).filter (fun t : Fin m → ℕ => Function.Injective t)
  have hmaps : ∀ t ∈ Inj, Finset.univ.image t ∈ S.powersetCard m := by
    intro t ht
    obtain ⟨hmem, hinj⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
      exact Fintype.mem_piFinset.mp hmem a
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT' := Finset.mem_powersetCard.mp hT
  have hterm : ∀ t ∈ Inj.filter (fun t => Finset.univ.image t = T),
      (∏ a : Fin m, (1 : ℝ) / (t a : ℝ)) = ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := by
    intro t ht
    obtain ⟨htI, himg⟩ := Finset.mem_filter.mp ht
    have hinj := (Finset.mem_filter.mp htI).2
    rw [← himg, Finset.prod_image (fun a _ b _ h => hinj h)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  obtain ⟨eT⟩ : Nonempty (Fin m ≃ T) := by
    have hcard : Fintype.card (Fin m) = Fintype.card T := by
      rw [Fintype.card_fin, Fintype.card_coe, hT'.2]
    exact ⟨Fintype.equivOfCardEq hcard⟩
  have hcard_eq : (Inj.filter (fun t => Finset.univ.image t = T)).card =
      Fintype.card (Equiv.Perm (Fin m)) := by
    refine Finset.card_bij (fun (t : Fin m → ℕ) ht =>
      Equiv.ofBijective (fun a => eT.symm ⟨t a, by
        have himg := (Finset.mem_filter.mp ht).2
        rw [← himg]; exact Finset.mem_image_of_mem t (Finset.mem_univ a)⟩)
        (by
          have hinj := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
          refine (Finite.injective_iff_bijective).mp fun a b hab => ?_
          have h1 := eT.symm.injective hab
          exact hinj (congrArg Subtype.val h1)))
      (fun _ _ => Finset.mem_univ _)
      (fun t₁ ht₁ t₂ ht₂ h => by
        funext a
        have h1 := congrArg (fun σ : Equiv.Perm (Fin m) => (eT (σ a)).val) h
        simpa using h1)
      (fun σ _ => by
        refine ⟨fun a => (eT (σ a)).val, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => hT'.1 (eT (σ a)).2, ?_⟩, ?_⟩
          · intro a b hab
            exact σ.injective (eT.injective (Subtype.ext hab))
          · ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨a, rfl⟩; exact (eT (σ a)).2
            · intro hp; exact ⟨σ.symm (eT.symm ⟨p, hp⟩), by simp⟩
        · ext a; simp)
  rw [hcard_eq, Fintype.card_perm, Fintype.card_fin]

private lemma sum_union_le_add {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ (∑ a ∈ s, f a) + (∑ a ∈ t, f a) := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

private lemma sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_add _ _ f hf).trans (add_le_add le_rfl ih)

private lemma pow_sum_eq_sum_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ S, f p) ^ Fintype.card ι =
      ∑ t ∈ Fintype.piFinset (fun _ : ι => S), ∏ a : ι, f (t a) := by
  have h1 := Finset.prod_univ_sum (t := fun _ : ι => S) (f := fun (_ : ι) (p : ℕ) => f p)
  rw [Finset.prod_const, Finset.card_univ] at h1
  exact h1

/-- Elementary subset-product reciprocal sum upper bound:
`∑_{T ∈ S.powersetCard m} ∏_{p ∈ T} (1 / p) ≤ (∑_{p ∈ S} 1/p)^m / m!`. -/
lemma sum_powersetCard_inv_le (S : Finset ℕ) (m : ℕ) :
    ∑ T ∈ S.powersetCard m, (∏ p ∈ T, (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ m / (Nat.factorial m : ℝ) := by
  classical
  have hfac : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [le_div_iff₀ hfac, mul_comm, factorial_mul_sum_powersetCard_inv_eq]
  have hpow : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ m =
      ∑ t ∈ Fintype.piFinset (fun _ : Fin m => S), ∏ a : Fin m, (1 : ℝ) / (t a : ℝ) := by
    simpa [Fintype.card_fin] using pow_sum_eq_sum_piFinset (ι := Fin m) S (fun p => (1 : ℝ) / (p : ℝ))
  rw [hpow]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity

set_option maxHeartbeats 600000 in
/-- Elementary subset-product reciprocal sum lower bound: subtracting non-injective tuples. -/
lemma sum_powersetCard_inv_ge (S : Finset ℕ) (m : ℕ) {M : ℝ} (hM : 0 < M)
    (hS : ∀ p ∈ S, M ≤ (p : ℝ)) :
    (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ m / (Nat.factorial m : ℝ) -
      (m : ℝ) ^ 2 * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ (m - 1) / M ≤
      ∑ T ∈ S.powersetCard m, (∏ p ∈ T, (1 : ℝ) / (p : ℝ)) := by
  classical
  set s := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => by positivity
  have hfac : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hfac1 : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos m)
  set All := Fintype.piFinset (fun _ : Fin m => S)
  set Inj := All.filter (fun t : Fin m → ℕ => Function.Injective t)
  set NonInj := All.filter (fun t : Fin m → ℕ => ¬ Function.Injective t)
  have hpow : s ^ m = ∑ t ∈ All, ∏ a : Fin m, (1 : ℝ) / (t a : ℝ) := by
    simpa [Fintype.card_fin, s, All] using pow_sum_eq_sum_piFinset (ι := Fin m) S (fun p => (1 : ℝ) / (p : ℝ))
  have hsplit : ∑ t ∈ All, (∏ a : Fin m, (1 : ℝ) / (t a : ℝ)) =
      (∑ t ∈ Inj, ∏ a : Fin m, (1 : ℝ) / (t a : ℝ)) +
      (∑ t ∈ NonInj, ∏ a : Fin m, (1 : ℝ) / (t a : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not All (fun t : Fin m → ℕ => Function.Injective t)]
  -- Bound `∑ t ∈ NonInj` by summing over unordered/ordered distinct pairs `(i, j) : Fin m × Fin m`.
  have hnoninj_le : ∑ t ∈ NonInj, (∏ a : Fin m, (1 : ℝ) / (t a : ℝ)) ≤
      (m : ℝ) ^ 2 * s ^ (m - 1) / M := by
    by_cases hm2 : m < 2
    · have hempty : NonInj = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        have hnot := (Finset.mem_filter.mp ht).2
        apply hnot
        intro a b _
        exact Fin.ext (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
    · push_neg at hm2
      set Pairs := (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)
      have hsub : NonInj ⊆ Pairs.biUnion (fun ij => All.filter (fun t => t ij.1 = t ij.2)) := by
        intro t ht
        obtain ⟨htA, hnot⟩ := Finset.mem_filter.mp ht
        rw [Function.Injective] at hnot
        push_neg at hnot
        obtain ⟨i, j, hij, hne⟩ := hnot
        exact Finset.mem_biUnion.mpr ⟨(i, j),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩,
          Finset.mem_filter.mpr ⟨htA, hij⟩⟩
      have hpair_bd : ∀ ij ∈ Pairs,
          ∑ t ∈ All.filter (fun t => t ij.1 = t ij.2), (∏ a : Fin m, (1 : ℝ) / (t a : ℝ)) ≤
            s ^ (m - 1) / M := by
        intro ij hij
        have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
        set Rest : Finset (Fin m) := Finset.univ.erase ij.2
        have hRest_card : Rest.card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hi_mem : ij.1 ∈ Rest := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        set Rest' : Finset (Fin m) := Rest.erase ij.1
        have hRest'_card : Rest'.card = m - 2 := by
          rw [Finset.card_erase_of_mem hi_mem, hRest_card]; omega
        -- Map `t` with `t ij.1 = t ij.2` bijectively to `(t ij.1, fun a : Rest' => t a.val)`.
        let fMap : (Fin m → ℕ) → ℕ × (Rest' → ℕ) := fun t => (t ij.1, fun a => t a.val)
        set Tgt := S ×ˢ Fintype.piFinset (fun _ : Rest' => S)
        have hbij : ∑ t ∈ All.filter (fun t => t ij.1 = t ij.2), (∏ a : Fin m, (1 : ℝ) / (t a : ℝ)) =
            ∑ u ∈ Tgt, ((1 : ℝ) / (u.1 : ℝ) ^ 2) * ∏ a : Rest', (1 : ℝ) / (u.2 a : ℝ) := by
          refine Finset.sum_bij (fun t _ => fMap t) ?_ ?_ ?_ ?_
          · intro t ht
            have htA := (Finset.mem_filter.mp ht).1
            exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp htA ij.1,
              Fintype.mem_piFinset.mpr fun a => Fintype.mem_piFinset.mp htA a.val⟩
          · intro t₁ ht₁ t₂ ht₂ heq
            have h1 := (Finset.mem_filter.mp ht₁).2
            have h2 := (Finset.mem_filter.mp ht₂).2
            have heq1 : t₁ ij.1 = t₂ ij.1 := congrArg Prod.fst heq
            have heq2 : (fun a : Rest' => t₁ a.val) = (fun a : Rest' => t₂ a.val) := congrArg Prod.snd heq
            funext a
            by_cases ha2 : a = ij.2
            · rw [ha2, ← h1, ← h2, heq1]
            · by_cases ha1 : a = ij.1
              · rw [ha1, heq1]
              · have haR : a ∈ Rest' :=
                  Finset.mem_erase.mpr ⟨ha1, Finset.mem_erase.mpr ⟨ha2, Finset.mem_univ _⟩⟩
                exact congrFun heq2 ⟨a, haR⟩
          · intro u hu
            obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu
            let t : Fin m → ℕ := fun a =>
              if h : a ∈ Rest' then u.2 ⟨a, h⟩ else u.1
            have ht1 : t ij.1 = u.1 := by
              have hnot : ij.1 ∉ Rest' := Finset.notMem_erase _ _
              simp [t, hnot]
            have ht2 : t ij.2 = u.1 := by
              have hnot : ij.2 ∉ Rest' := fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
              simp [t, hnot]
            refine ⟨t, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => ?_, ?_⟩, ?_⟩
            · dsimp [t]
              split_ifs with h
              · exact Fintype.mem_piFinset.mp hu2 ⟨a, h⟩
              · exact hu1
            · rw [ht1, ht2]
            · ext
              · exact ht1
              · simp [fMap, t]
          · intro t ht
            have heqt := (Finset.mem_filter.mp ht).2
            rw [← Finset.mul_prod_erase Finset.univ (fun a => (1 : ℝ) / (t a : ℝ)) (Finset.mem_univ ij.2)]
            change ((1 : ℝ) / (t ij.2 : ℝ)) * (∏ a ∈ Rest, (1 : ℝ) / (t a : ℝ)) = _
            rw [← Finset.mul_prod_erase Rest (fun a => (1 : ℝ) / (t a : ℝ)) hi_mem]
            change ((1 : ℝ) / (t ij.2 : ℝ)) * (((1 : ℝ) / (t ij.1 : ℝ)) *
              ∏ a ∈ Rest', (1 : ℝ) / (t a : ℝ)) = _
            rw [← heqt, ← Finset.prod_coe_sort Rest' (fun a => (1 : ℝ) / (t a : ℝ))]
            dsimp [fMap]; ring
        rw [hbij, Finset.sum_product]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
        have hsum_rest' : ∑ g ∈ Fintype.piFinset (fun _ : Rest' => S),
            ∏ a : Rest', (1 : ℝ) / (g a : ℝ) = s ^ (m - 2) := by
          have h1 := (pow_sum_eq_sum_piFinset (ι := Rest') S (fun p => (1 : ℝ) / (p : ℝ))).symm
          simpa [Fintype.card_coe, hRest'_card, s] using h1
        rw [hsum_rest']
        have hsq : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ s / M := by
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun p hp => ?_
          have hpM : M ≤ (p : ℝ) := hS p hp
          have hp0 : 0 < (p : ℝ) := lt_of_lt_of_le hM hpM
          calc (1 : ℝ) / (p : ℝ) ^ 2 = ((1 : ℝ) / (p : ℝ)) / (p : ℝ) := by ring
            _ ≤ ((1 : ℝ) / (p : ℝ)) / M := div_le_div_of_nonneg_left (by positivity) hM hpM
        calc (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) * s ^ (m - 2)
            ≤ (s / M) * s ^ (m - 2) := mul_le_mul_of_nonneg_right hsq (pow_nonneg hs0 _)
          _ = s ^ (m - 1) / M := by
              rw [div_mul_eq_mul_div, ← pow_succ']
              congr 2; omega
      calc ∑ t ∈ NonInj, (∏ a : Fin m, (1 : ℝ) / (t a : ℝ))
          ≤ ∑ t ∈ Pairs.biUnion (fun ij => All.filter (fun t => t ij.1 = t ij.2)),
              ∏ a : Fin m, (1 : ℝ) / (t a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
        _ ≤ ∑ ij ∈ Pairs, ∑ t ∈ All.filter (fun t => t ij.1 = t ij.2),
              ∏ a : Fin m, (1 : ℝ) / (t a : ℝ) := by
            apply sum_biUnion_le_sum_sum
            intro _; exact Finset.prod_nonneg fun _ _ => by positivity
        _ ≤ ∑ _ij ∈ Pairs, (s ^ (m - 1) / M) := Finset.sum_le_sum hpair_bd
        _ = (Pairs.card : ℝ) * (s ^ (m - 1) / M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) ^ 2 * (s ^ (m - 1) / M) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard : Pairs.card ≤ m * m := by
              calc Pairs.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).card :=
                    Finset.card_filter_le _ _
                _ = m * m := by simp
            exact_mod_cast (by simpa [sq] using hcard : Pairs.card ≤ m ^ 2)
        _ = (m : ℝ) ^ 2 * s ^ (m - 1) / M := by ring
  have hmain : s ^ m - (m : ℝ) ^ 2 * s ^ (m - 1) / M ≤
      (Nat.factorial m : ℝ) * ∑ T ∈ S.powersetCard m, (∏ p ∈ T, (1 : ℝ) / (p : ℝ)) := by
    rw [factorial_mul_sum_powersetCard_inv_eq]
    linarith [hpow, hsplit, hnoninj_le]
  have hdiv : (s ^ m - (m : ℝ) ^ 2 * s ^ (m - 1) / M) / (Nat.factorial m : ℝ) ≤
      ∑ T ∈ S.powersetCard m, (∏ p ∈ T, (1 : ℝ) / (p : ℝ)) :=
    (div_le_iff₀ hfac).mpr (by linarith)
  have hfac_red : ((m : ℝ) ^ 2 * s ^ (m - 1) / M) / (Nat.factorial m : ℝ) ≤
      (m : ℝ) ^ 2 * s ^ (m - 1) / M :=
    div_le_self (by positivity) hfac1
  rw [sub_div] at hdiv
  linarith

lemma sum_inv_E_prof_le {x g : ℝ} (hc : GoodCutoff x g) (n : ℕ) (v : Fin 13 → ℕ) :
    ∑ e ∈ E_prof x g n v, (1 : ℝ) / (e : ℝ) ≤
      ∏ i : Fin 13, (cellMass x g i) ^ (v i) / (Nat.factorial (v i) : ℝ) := by
  classical
  have hle_prod : ∑ e ∈ E_prof x g n v, (1 : ℝ) / (e : ℝ) ≤
      ∏ i : Fin 13, ∑ T ∈ (CellPrimes x g i).powersetCard (v i), ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.prod_univ_sum]
    let phi : ℕ → Fin 13 → Finset ℕ :=
      fun e i => e.primeFactors.filter (fun p => p ∈ CellPrimes x g i)
    have hmaps : ∀ e ∈ E_prof x g n v,
        phi e ∈ Fintype.piFinset (fun i : Fin 13 => (CellPrimes x g i).powersetCard (v i)) := by
      intro e he
      obtain ⟨_, hprof⟩ := Finset.mem_filter.mp he
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_powersetCard]
      exact ⟨fun p hp => (Finset.mem_filter.mp hp).2, congrFun hprof i⟩
    have hinj : ∀ a ∈ E_prof x g n v, ∀ b ∈ E_prof x g n v, phi a = phi b → a = b := by
      intro e₁ he₁ e₂ he₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2
      have hpf : e₁.primeFactors = e₂.primeFactors := by
        ext p
        constructor
        · intro hp
          have hp' : p ∈ Finset.univ.biUnion (CellPrimes x g) := by
            rw [CellPrimes_biUnion_univ hc]; exact h1.2.2 hp
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp'
          have hm1 : p ∈ phi e₁ i := Finset.mem_filter.mpr ⟨hp, hi⟩
          rw [congrFun heq i] at hm1
          exact (Finset.mem_filter.mp hm1).1
        · intro hp
          have hp' : p ∈ Finset.univ.biUnion (CellPrimes x g) := by
            rw [CellPrimes_biUnion_univ hc]; exact h2.2.2 hp
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp'
          have hm2 : p ∈ phi e₂ i := Finset.mem_filter.mpr ⟨hp, hi⟩
          rw [← congrFun heq i] at hm2
          exact (Finset.mem_filter.mp hm2).1
      rw [← Nat.prod_primeFactors_of_squarefree h1.1, ← Nat.prod_primeFactors_of_squarefree h2.1, hpf]
    have hval : ∀ e ∈ E_prof x g n v,
        (1 : ℝ) / (e : ℝ) = ∏ i : Fin 13, ∏ p ∈ phi e i, (1 : ℝ) / (p : ℝ) := by
      intro e he
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hbiU : Finset.univ.biUnion (phi e) = e.primeFactors := by
        ext p; simp only [phi, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨_, hp, _⟩; exact hp
        · intro hp
          have hp' : p ∈ Finset.univ.biUnion (CellPrimes x g) := by
            rw [CellPrimes_biUnion_univ hc]; exact h1.2.2 hp
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp'
          exact ⟨i, hp, hi⟩
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 13)) (phi e) := by
        intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact Finset.disjoint_left.mp (CellPrimes_disjoint hc hij)
          (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
      have hprod_eq : e = ∏ i : Fin 13, ∏ p ∈ phi e i, p := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree h1.1, ← hbiU]
        exact Finset.prod_biUnion hdisj
      conv_lhs => rw [hprod_eq]
      rw [Nat.cast_prod]
      simp_rw [Nat.cast_prod]
      rw [one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => (one_div _).symm
    let Q := (Fintype.piFinset (fun i : Fin 13 => (CellPrimes x g i).powersetCard (v i))).filter
      (fun F => ∃ e ∈ E_prof x g n v, phi e = F)
    have hbij : ∑ e ∈ E_prof x g n v, (1 : ℝ) / (e : ℝ) =
        ∑ F ∈ Q, ∏ i : Fin 13, ∏ p ∈ F i, (1 : ℝ) / (p : ℝ) := by
      refine Finset.sum_bij (fun e _ => phi e) ?_ ?_ ?_ ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨hmaps e he, e, he, rfl⟩
      · intro a ha b hb h; exact hinj a ha b hb h
      · intro F hF; obtain ⟨_, e, he, rfl⟩ := Finset.mem_filter.mp hF; exact ⟨e, he, rfl⟩
      · intro e he; exact hval e he
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  exact hle_prod.trans <|
    Finset.prod_le_prod₀
      (fun i _ => Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      (fun i _ => sum_powersetCard_inv_le (CellPrimes x g i) (v i))

private lemma squarefree_and_primeFactors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert q S hq ih =>
    have hq_pr : Nat.Prime q := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    obtain ⟨hsqS, hpfS⟩ := ih hS'
    have hcop : Nat.Coprime q (∏ p ∈ S, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (hq_pr.coprime_iff_not_dvd).mpr fun hd =>
          hq ((Nat.prime_dvd_prime_iff_eq hq_pr (hS' p hp)).mp hd ▸ hp)
    rw [Finset.prod_insert hq]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hq_pr.squarefree, hsqS⟩, ?_⟩
    have hprod_ne : (∏ p ∈ S, p) ≠ 0 := by
      exact (Finset.prod_pos fun p hp => (hS' p hp).pos).ne'
    rw [Nat.primeFactors_mul hq_pr.ne_zero hprod_ne, hq_pr.primeFactors, hpfS]
    ext p; simp [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]

lemma sum_inv_E_prof_eq {x g : ℝ} (hc : GoodCutoff x g) {n : ℕ} {v : Fin 13 → ℕ}
    (hv : v ∈ Vec n) (hzn : (zHi x g) ^ n ≤ x) :
    ∑ e ∈ E_prof x g n v, (1 : ℝ) / (e : ℝ) =
      ∏ i : Fin 13, ∑ T ∈ (CellPrimes x g i).powersetCard (v i), ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := by
  classical
  have hsum_v : ∑ i : Fin 13, v i = n := (Finset.mem_filter.mp hv).2
  set P := Fintype.piFinset (fun i : Fin 13 => (CellPrimes x g i).powersetCard (v i))
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij (fun e _ => fun i : Fin 13 => e.primeFactors.filter (fun p => p ∈ CellPrimes x g i))
    ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨_, hprof⟩ := Finset.mem_filter.mp he
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_powersetCard]
    exact ⟨fun p hp => (Finset.mem_filter.mp hp).2, congrFun hprof i⟩
  · intro e₁ he₁ e₂ he₂ heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2
    have hpf : e₁.primeFactors = e₂.primeFactors := by
      ext p
      constructor
      · intro hp
        have hp' : p ∈ Finset.univ.biUnion (CellPrimes x g) := by
          rw [CellPrimes_biUnion_univ hc]; exact h1.2.2 hp
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp'
        have hm1 : p ∈ e₁.primeFactors.filter (fun q => q ∈ CellPrimes x g i) :=
          Finset.mem_filter.mpr ⟨hp, hi⟩
        rw [congrFun heq i] at hm1
        exact (Finset.mem_filter.mp hm1).1
      · intro hp
        have hp' : p ∈ Finset.univ.biUnion (CellPrimes x g) := by
          rw [CellPrimes_biUnion_univ hc]; exact h2.2.2 hp
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp'
        have hm2 : p ∈ e₂.primeFactors.filter (fun q => q ∈ CellPrimes x g i) :=
          Finset.mem_filter.mpr ⟨hp, hi⟩
        rw [← congrFun heq i] at hm2
        exact (Finset.mem_filter.mp hm2).1
    rw [← Nat.prod_primeFactors_of_squarefree h1.1, ← Nat.prod_primeFactors_of_squarefree h2.1, hpf]
  · intro F hF
    have hFi : ∀ i : Fin 13, F i ⊆ CellPrimes x g i ∧ (F i).card = v i :=
      fun i => Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hF i)
    set S := Finset.univ.biUnion F
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 13)) F := by
      intro i _ j _ hij
      exact Disjoint.mono (hFi i).1 (hFi j).1 (CellPrimes_disjoint hc hij)
    have hS_sub : S ⊆ allCellPrimes x g := by
      intro p hp
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
      rw [← CellPrimes_biUnion_univ hc]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hFi i).1 hpi⟩
    have hS_pr : ∀ p ∈ S, Nat.Prime p := fun p hp =>
      (allCellPrimes_mem_iff hc).mp (hS_sub hp) |>.1
    have hS_card : S.card = n := by
      rw [Finset.card_biUnion hdisj]
      simp_rw [(hFi _).2, hsum_v]
    set e := ∏ p ∈ S, p
    obtain ⟨hsq, hpf⟩ := squarefree_and_primeFactors_prod_primes S hS_pr
    have he1 : 1 ≤ e := Finset.one_le_prod' fun p hp => (hS_pr p hp).one_le
    have hex : (e : ℝ) ≤ x := by
      calc (e : ℝ) = ∏ p ∈ S, (p : ℝ) := by dsimp [e]; exact Nat.cast_prod _ _
        _ ≤ ∏ _p ∈ S, zHi x g := Finset.prod_le_prod₀ (fun _ _ => by positivity)
              (fun p hp => ((allCellPrimes_mem_iff hc).mp (hS_sub hp)).2.2)
        _ = (zHi x g) ^ S.card := by rw [Finset.prod_const]
        _ = (zHi x g) ^ n := by rw [hS_card]
        _ ≤ x := hzn
    have hfilt : ∀ i : Fin 13, e.primeFactors.filter (fun p => p ∈ CellPrimes x g i) = F i := by
      intro i
      rw [hpf]
      ext p; dsimp only [S]
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, hpj⟩, hpi⟩
        have hij : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (CellPrimes_disjoint hc hne) ((hFi j).1 hpj) hpi
        exact hij ▸ hpj
      · intro hpi
        exact ⟨⟨i, hpi⟩, (hFi i).1 hpi⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1, Nat.le_floor hex⟩,
      hsq, by rw [hpf, hS_card], by rw [hpf]; exact hS_sub⟩, ?_⟩, ?_⟩
    · funext i; unfold profOf; rw [hfilt i, (hFi i).2]
    · funext i; exact hfilt i
  · intro e he
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    have hbiU : Finset.univ.biUnion (fun i : Fin 13 =>
        e.primeFactors.filter (fun p => p ∈ CellPrimes x g i)) = e.primeFactors := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, hp, _⟩; exact hp
      · intro hp
        have hp' : p ∈ Finset.univ.biUnion (CellPrimes x g) := by
          rw [CellPrimes_biUnion_univ hc]; exact h1.2.2 hp
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp'
        exact ⟨i, hp, hi⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 13))
        (fun i : Fin 13 => e.primeFactors.filter (fun p => p ∈ CellPrimes x g i)) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact Finset.disjoint_left.mp (CellPrimes_disjoint hc hij)
        (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hprod_eq : e = ∏ i : Fin 13, ∏ p ∈ e.primeFactors.filter (fun p => p ∈ CellPrimes x g i), p := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree h1.1, ← hbiU]
      exact Finset.prod_biUnion hdisj
    conv_lhs => rw [hprod_eq]
    rw [Nat.cast_prod]
    simp_rw [Nat.cast_prod]
    rw [one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => (one_div _).symm

/-- Reciprocal sum of all primes in `allCellPrimes x g` is bounded by `L₂ + C`. -/
lemma sum_inv_allCellPrimes_le :
    ∃ C_all : ℝ, 0 < C_all ∧ ∀ x g : ℝ, 0 < g → g ≤ 1 / 2000000 → GoodCutoff x g →
      ∑ p ∈ allCellPrimes x g, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log x) + C_all := by
  obtain ⟨C_M, hCM, hMert⟩ := prime_inv_interval_mertens
  refine ⟨C_M + 1, by linarith, fun x g hg0 hg hc => ?_⟩
  have hLpos := hc.hL_pos
  have hL2 := hc.hL2
  have hzMin2 : 2 ≤ zMin x := by linarith [hc.hzMin_gt_three]
  have hzHi_x : zHi x g ≤ x := hc.hblk_exp_le_x le_rfl
  have hzMin_le_Hi : zMin x ≤ zHi x g := by
    unfold zMin zHi blkLam
    apply Real.exp_le_exp.mpr
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (lastM (Real.log x) g) := one_le_pow₀ (by norm_num)
    have hsq : 0 ≤ (Real.log (Real.log x)) ^ 2 := sq_nonneg _
    nlinarith
  have hsub : allCellPrimes x g ⊆
      (Finset.Icc 1 (Nat.floor (zHi x g))).filter (fun p =>
        Nat.Prime p ∧ zMin x < (p : ℝ) ∧ (p : ℝ) ≤ zHi x g) := by
    intro p hp
    obtain ⟨hpr, hlo, hhi⟩ := (allCellPrimes_mem_iff hc).mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor hhi⟩, hpr, hlo, hhi⟩
  have hsum_le : ∑ p ∈ allCellPrimes x g, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Finset.Icc 1 (Nat.floor (zHi x g))).filter (fun p =>
        Nat.Prime p ∧ zMin x < (p : ℝ) ∧ (p : ℝ) ≤ zHi x g), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hm := hMert (zMin x) (zHi x g) hzMin2 hzMin_le_Hi
  have hlog_hi : Real.log (Real.log (zHi x g)) ≤ Real.log (Real.log x) := by
    have h1 : Real.log (zHi x g) ≤ Real.log x := Real.log_le_log (by linarith) hzHi_x
    exact Real.log_le_log (Real.log_pos (by linarith)) h1
  have hlog_lo : 0 ≤ Real.log (Real.log (zMin x)) := by
    unfold zMin; rw [Real.log_exp]
    exact Real.log_nonneg (by nlinarith)
  linarith [(abs_le.mp hm).2]

/-- Colliding-block reciprocal sum bound: `∑_{e ∈ E_coll x g n} 1/e = O_n(L₂^(n - 1))`. -/
lemma sum_inv_E_coll_le :
    ∃ C_c : ℝ, 0 < C_c ∧ ∀ x g : ℝ, 0 < g → g ≤ 1 / 2000000 → GoodCutoff x g →
      ∀ n : ℕ, 2 ≤ n →
        ∑ e ∈ E_coll x g n, (1 : ℝ) / (e : ℝ) ≤
          C_c * (Real.log (Real.log x) + C_c) ^ (n - 1) / (Nat.factorial (n - 2) : ℝ) := by
  classical
  obtain ⟨C_b, hCb, hblk⟩ := blk_inv_sum_le
  obtain ⟨C_all, hCall, hall⟩ := sum_inv_allCellPrimes_le
  refine ⟨max (5 * C_b) C_all + 1, by positivity, fun x g hg0 hg hc n hn => ?_⟩
  set L := Real.log x
  set L₂ := Real.log L
  set S_all := ∑ p ∈ allCellPrimes x g, (1 : ℝ) / (p : ℝ)
  have hS_nn : 0 ≤ S_all := Finset.sum_nonneg fun _ _ => by positivity
  have hS_le : S_all ≤ L₂ + C_all := hall x g hg0 hg hc
  set M_set := Finset.Icc 0 (lastM L g)
  -- For each `e ∈ E_coll x g n`, pick an ordered colliding pair `(p, q)` of distinct prime factors
  -- with `Nat.dist (blkOf x g p) (blkOf x g q) ≤ 2`, and `T = (e.primeFactors.erase p).erase q`.
  set CollTriples : Finset ((ℕ × ℕ) × Finset ℕ) :=
    M_set.biUnion fun m =>
      (M_set.filter (fun m' => Nat.dist m m' ≤ 2)).biUnion fun m' =>
        (Blk x m ×ˢ Blk x m') ×ˢ (allCellPrimes x g).powersetCard (n - 2)
  have hcover : ∀ e ∈ E_coll x g n,
      ∃ t ∈ CollTriples, e = t.1.1 * t.1.2 * (∏ u ∈ t.2, u) := by
    intro e he
    obtain ⟨heAll, hnotSep⟩ := Finset.mem_filter.mp he
    obtain ⟨_, hsq, hcard, hsub⟩ := Finset.mem_filter.mp heAll
    unfold IsSep at hnotSep
    push_neg at hnotSep
    obtain ⟨p, hp, q, hq, hpq, hdist⟩ := hnotSep
    have hpm : blkOf x g p ∈ M_set ∧ p ∈ Blk x (blkOf x g p) := blkOf_spec (hsub hp)
    have hqm : blkOf x g q ∈ M_set ∧ q ∈ Blk x (blkOf x g q) := blkOf_spec (hsub hq)
    set T := (e.primeFactors.erase p).erase q
    have hq_mem : q ∈ e.primeFactors.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    have hT_sub : T ⊆ allCellPrimes x g :=
      (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hsub)
    have hT_card : T.card = n - 2 := by
      rw [Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem hp, hcard]; omega
    refine ⟨((p, q), T), ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨blkOf x g p, hpm.1, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨blkOf x g q, Finset.mem_filter.mpr ⟨hqm.1, by omega⟩, ?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hpm.2, hqm.2⟩,
        Finset.mem_powersetCard.mpr ⟨hT_sub, hT_card⟩⟩
    · have hprod : ∏ u ∈ e.primeFactors, u = e := Nat.prod_primeFactors_of_squarefree hsq
      rw [← hprod, ← Finset.mul_prod_erase e.primeFactors (fun u => u) hp,
        ← Finset.mul_prod_erase (e.primeFactors.erase p) (fun u => u) hq_mem]
      simp [T, mul_assoc]
  -- Map `CollTriples` via `t ↦ t.1.1 * t.1.2 * ∏ u ∈ t.2, u` so `E_coll` is a subset of the image.
  let prodOf : (ℕ × ℕ) × Finset ℕ → ℕ := fun t => t.1.1 * t.1.2 * ∏ u ∈ t.2, u
  have hE_sub : E_coll x g n ⊆ CollTriples.image prodOf := by
    intro e he
    obtain ⟨t, ht, hte⟩ := hcover e he
    exact Finset.mem_image.mpr ⟨t, ht, hte.symm⟩
  -- Bound `∑ e ∈ CollTriples.image prodOf, 1/e ≤ ∑ t ∈ CollTriples, 1 / prodOf t`.
  have hsum_img : ∑ e ∈ E_coll x g n, (1 : ℝ) / (e : ℝ) ≤
      ∑ t ∈ CollTriples, (1 : ℝ) / (prodOf t : ℝ) := by
    calc ∑ e ∈ E_coll x g n, (1 : ℝ) / (e : ℝ)
        ≤ ∑ e ∈ CollTriples.image prodOf, (1 : ℝ) / (e : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun _ _ _ => by positivity
      _ ≤ ∑ t ∈ CollTriples, (1 : ℝ) / (prodOf t : ℝ) := by
          have h1 := Finset.sum_fiberwise_of_maps_to (s := CollTriples) (t := CollTriples.image prodOf)
            (g := prodOf) (fun t ht => Finset.mem_image_of_mem prodOf ht)
            (fun t => (1 : ℝ) / (prodOf t : ℝ))
          rw [← h1]
          refine Finset.sum_le_sum fun e he => ?_
          obtain ⟨t₀, ht₀, ht₀e⟩ := Finset.mem_image.mp he
          have hmem : t₀ ∈ CollTriples.filter (fun t => prodOf t = e) :=
            Finset.mem_filter.mpr ⟨ht₀, ht₀e⟩
          have hle := Finset.single_le_sum (f := fun t => (1 : ℝ) / (prodOf t : ℝ))
            (fun _ _ => by positivity) hmem
          simpa [ht₀e] using hle
  -- Bound `∑ t ∈ CollTriples, 1 / prodOf t` by union bound over `m`, `m'`.
  have htriples_le : ∑ t ∈ CollTriples, (1 : ℝ) / (prodOf t : ℝ) ≤
      (5 * C_b) * S_all * (S_all ^ (n - 2) / (Nat.factorial (n - 2) : ℝ)) := by
    have hu1 : ∑ t ∈ CollTriples, (1 : ℝ) / (prodOf t : ℝ) ≤
        ∑ m ∈ M_set, ∑ m' ∈ M_set.filter (fun m' => Nat.dist m m' ≤ 2),
          ∑ t ∈ (Blk x m ×ˢ Blk x m') ×ˢ (allCellPrimes x g).powersetCard (n - 2),
            (1 : ℝ) / (prodOf t : ℝ) := by
      refine (sum_biUnion_le_sum_sum M_set _ _ (fun _ => by positivity)).trans ?_
      exact Finset.sum_le_sum fun m _ => sum_biUnion_le_sum_sum _ _ _ (fun _ => by positivity)
    have hinner : ∀ m ∈ M_set, ∀ m' ∈ M_set.filter (fun m' => Nat.dist m m' ≤ 2),
        ∑ t ∈ (Blk x m ×ˢ Blk x m') ×ˢ (allCellPrimes x g).powersetCard (n - 2),
          (1 : ℝ) / (prodOf t : ℝ) =
        (∑ p ∈ Blk x m, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ Blk x m', (1 : ℝ) / (q : ℝ)) *
          (∑ T ∈ (allCellPrimes x g).powersetCard (n - 2), ∏ u ∈ T, (1 : ℝ) / (u : ℝ)) := by
      intro m _ m' _
      have hterm : ∀ t : (ℕ × ℕ) × Finset ℕ,
          (1 : ℝ) / (prodOf t : ℝ) =
            ((1 : ℝ) / (t.1.1 : ℝ) * ((1 : ℝ) / (t.1.2 : ℝ))) *
              ∏ u ∈ t.2, (1 : ℝ) / (u : ℝ) := by
        intro t
        dsimp [prodOf]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, one_div, mul_inv, mul_inv,
          ← Finset.prod_inv_distrib]
        simp_rw [one_div]
      simp_rw [hterm, Finset.sum_product]
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      congr 1
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hsum_m : ∑ m ∈ M_set, ∑ p ∈ Blk x m, (1 : ℝ) / (p : ℝ) = S_all := by
      have hdisj : Set.PairwiseDisjoint (M_set : Set ℕ) (Blk x) :=
        fun _ _ _ _ hne => Blk_disjoint hc.hL2_pos hne
      rw [← Finset.sum_biUnion hdisj]
      rfl
    have hcard_dist : ∀ m : ℕ, (M_set.filter (fun m' => Nat.dist m m' ≤ 2)).card ≤ 5 := by
      intro m
      have hsub : M_set.filter (fun m' => Nat.dist m m' ≤ 2) ⊆ Finset.Icc (m - 2) (m + 2) := by
        intro m' hm'
        have hd := (Finset.mem_filter.mp hm').2
        rw [Nat.dist] at hd
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hCb0 : 0 ≤ C_b := by linarith
    calc ∑ t ∈ CollTriples, (1 : ℝ) / (prodOf t : ℝ)
        ≤ ∑ m ∈ M_set, ∑ m' ∈ M_set.filter (fun m' => Nat.dist m m' ≤ 2),
            (∑ p ∈ Blk x m, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ Blk x m', (1 : ℝ) / (q : ℝ)) *
              (∑ T ∈ (allCellPrimes x g).powersetCard (n - 2), ∏ u ∈ T, (1 : ℝ) / (u : ℝ)) := by
          refine hu1.trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun m' hm' => hinner m hm m' hm'
      _ ≤ ∑ m ∈ M_set, ∑ _m' ∈ M_set.filter (fun m' => Nat.dist m m' ≤ 2),
            (∑ p ∈ Blk x m, (1 : ℝ) / (p : ℝ)) * C_b *
              (S_all ^ (n - 2) / (Nat.factorial (n - 2) : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun m' hm' => ?_
          have hm'_le : m' ≤ lastM L g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).2
          have h1 : ∑ q ∈ Blk x m', (1 : ℝ) / (q : ℝ) ≤ C_b := hblk x g hc m' hm'_le
          have h2 := sum_powersetCard_inv_le (allCellPrimes x g) (n - 2)
          have hnn1 : 0 ≤ ∑ p ∈ Blk x m, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          have hnn2 : 0 ≤ ∑ q ∈ Blk x m', (1 : ℝ) / (q : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          have hnn3 : 0 ≤ ∑ T ∈ (allCellPrimes x g).powersetCard (n - 2), ∏ u ∈ T, (1 : ℝ) / (u : ℝ) :=
            Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hnn1) h2 hnn3 (mul_nonneg hnn1 hCb0)
      _ = ∑ m ∈ M_set, ((M_set.filter (fun m' => Nat.dist m m' ≤ 2)).card : ℝ) *
            ((∑ p ∈ Blk x m, (1 : ℝ) / (p : ℝ)) * C_b *
              (S_all ^ (n - 2) / (Nat.factorial (n - 2) : ℝ))) := by
          refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ M_set, (5 : ℝ) *
            ((∑ p ∈ Blk x m, (1 : ℝ) / (p : ℝ)) * C_b *
              (S_all ^ (n - 2) / (Nat.factorial (n - 2) : ℝ))) := by
          refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right ?_ (by
            have hnn1 : 0 ≤ ∑ p ∈ Blk x m, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
            exact mul_nonneg (mul_nonneg hnn1 hCb0) (by positivity))
          exact_mod_cast hcard_dist m
      _ = (5 * C_b) * (∑ m ∈ M_set, ∑ p ∈ Blk x m, (1 : ℝ) / (p : ℝ)) *
            (S_all ^ (n - 2) / (Nat.factorial (n - 2) : ℝ)) := by
          rw [← Finset.mul_sum]
          have hpull : ∑ m ∈ M_set, (∑ p ∈ Blk x m, (1 : ℝ) / (p : ℝ)) * C_b *
              (S_all ^ (n - 2) / (Nat.factorial (n - 2) : ℝ)) =
              (∑ m ∈ M_set, ∑ p ∈ Blk x m, (1 : ℝ) / (p : ℝ)) *
                (C_b * (S_all ^ (n - 2) / (Nat.factorial (n - 2) : ℝ))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull]; ring
      _ = (5 * C_b) * S_all * (S_all ^ (n - 2) / (Nat.factorial (n - 2) : ℝ)) := by rw [hsum_m]
  set C_c := max (5 * C_b) C_all + 1
  have h5Cb : 5 * C_b ≤ C_c := by linarith [le_max_left (5 * C_b) C_all]
  have hS_Cc : S_all ≤ L₂ + C_c := by linarith [le_max_right (5 * C_b) C_all]
  have hpow_eq : S_all * S_all ^ (n - 2) = S_all ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc ∑ e ∈ E_coll x g n, (1 : ℝ) / (e : ℝ)
      ≤ (5 * C_b) * S_all * (S_all ^ (n - 2) / (Nat.factorial (n - 2) : ℝ)) := hsum_img.trans htriples_le
    _ = (5 * C_b) * S_all ^ (n - 1) / (Nat.factorial (n - 2) : ℝ) := by
        rw [← hpow_eq]; ring
    _ ≤ C_c * (L₂ + C_c) ^ (n - 1) / (Nat.factorial (n - 2) : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul h5Cb (pow_le_pow_left₀ hS_nn hS_Cc _) (pow_nonneg hS_nn _) (by positivity)

private lemma wR_ge_inv_100 (i : Fin 13) : (1 : ℝ) / 100 ≤ wR i := by
  fin_cases i <;> unfold wR wQ wN <;> norm_num

private lemma wR_last_ge_half : (1 : ℝ) / 2 ≤ wR ⟨12, by decide⟩ := by
  unfold wR wQ wN; norm_num

private lemma one_add_pow_le_three_pow {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    (1 + y) ^ n ≤ 1 + (3 : ℝ) ^ n * y := by
  induction n with
  | zero => simp [hy0]
  | succ k ih =>
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc (1 + y) ^ (k + 1) = (1 + y) ^ k * (1 + y) := pow_succ _ _
      _ ≤ (1 + (3 : ℝ) ^ k * y) * (1 + y) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + ((3 : ℝ) ^ k + 1 + (3 : ℝ) ^ k * y) * y := by ring
      _ ≤ 1 + ((3 : ℝ) ^ k + (3 : ℝ) ^ k + (3 : ℝ) ^ k) * y := by
          have hky : (3 : ℝ) ^ k * y ≤ (3 : ℝ) ^ k := by nlinarith
          nlinarith
      _ = 1 + (3 : ℝ) ^ (k + 1) * y := by rw [pow_succ]; ring

private lemma prod_scaled_wR {n : ℕ} {v : Fin 13 → ℕ} (hv : v ∈ Vec n) (c : ℝ) :
    ∏ i : Fin 13, (c * wR i) ^ (v i) / (Nat.factorial (v i) : ℝ) =
      c ^ n * multWeightR n v / (Nat.factorial n : ℝ) := by
  have hsum : ∑ i : Fin 13, v i = n := (Finset.mem_filter.mp hv).2
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hmw : multWeightR n v = (Nat.factorial n : ℝ) *
      ∏ i : Fin 13, (wR i) ^ (v i) / (Nat.factorial (v i) : ℝ) := by
    unfold multWeightR wR
    rw [multWeightQ_eq_div]
    push_cast; rfl
  rw [hmw]
  have hprod : ∏ i : Fin 13, (c * wR i) ^ (v i) / (Nat.factorial (v i) : ℝ) =
      (∏ i : Fin 13, c ^ (v i)) * ∏ i : Fin 13, (wR i) ^ (v i) / (Nat.factorial (v i) : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [mul_pow, mul_div_assoc]
  rw [hprod, Finset.prod_pow_eq_pow_sum, hsum]
  field_simp

/-- Upper bound on the reciprocal sum over bad-profile products `E_bad x g n`. -/
theorem sum_inv_E_bad_le {n : ℕ} {g δ : ℝ} (hg0 : 0 < g) (hg : g ≤ 1 / 2000000) (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      GoodCutoff x g ∧
      ∑ e ∈ E_bad x g n, (1 : ℝ) / (e : ℝ) ≤
        (badMassR n + δ) * (Real.log (Real.log x)) ^ n / (Nat.factorial n : ℝ) := by
  classical
  obtain ⟨X₁, hX₁3, hgc⟩ := eventually_goodCutoff hg0 hg
  obtain ⟨C_cell, hCc, happrox⟩ := cellMass_approx
  -- Choose `η > 0` small enough that `(1 + 100 * η)^n - 1 ≤ δ`.
  set η : ℝ := min (1 / 200) (δ / (100 * (3 : ℝ) ^ n + 1))
  have hη0 : 0 < η := by positivity
  have h100η1 : 100 * η ≤ 1 := by
    have : η ≤ 1 / 200 := min_le_left _ _
    linarith
  have hpow_bd : (1 + 100 * η) ^ n ≤ 1 + δ := by
    have h1 := one_add_pow_le_three_pow (by positivity : 0 ≤ 100 * η) h100η1 n
    have h2 : η ≤ δ / (100 * (3 : ℝ) ^ n + 1) := min_le_right _ _
    have h3 : (3 : ℝ) ^ n * (100 * η) ≤ δ := by
      have hden : 0 < 100 * (3 : ℝ) ^ n + 1 := by positivity
      have hmul := (le_div_iff₀ hden).mp h2
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n]
    linarith
  -- Choose `L2_0` so large that `2 * log L₂ + C_cell ≤ η * L₂` for all `L₂ ≥ L2_0`.
  have hev_L2 : ∀ᶠ L₂ : ℝ in atTop, 2 * Real.log L₂ + C_cell ≤ η * L₂ := by
    have h1 : ∀ᶠ L₂ : ℝ in atTop, Real.log L₂ ≤ L₂ ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with L₂ hL₂
      exact Real.log_le_rpow_div (by linarith) (by norm_num)
    have h2 : ∀ᶠ L₂ : ℝ in atTop, (4 + C_cell) / η ≤ L₂ ^ (1 / 2 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop _
    filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with L₂ hlog hpow hL₂1
    have hL₂0 : 0 < L₂ := by linarith
    have hsq : L₂ ^ (1 / 2 : ℝ) * L₂ ^ (1 / 2 : ℝ) = L₂ := by
      rw [← Real.rpow_add hL₂0]; norm_num
    have hpow_ge1 : 1 ≤ L₂ ^ (1 / 2 : ℝ) := Real.one_le_rpow hL₂1 (by norm_num)
    have hmul : 4 + C_cell ≤ η * L₂ ^ (1 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hpow hη0.le
      rwa [mul_div_cancel₀ _ hη0.ne'] at this
    have hmul2 : (4 + C_cell) * L₂ ^ (1 / 2 : ℝ) ≤ η * L₂ := by
      calc (4 + C_cell) * L₂ ^ (1 / 2 : ℝ)
          ≤ (η * L₂ ^ (1 / 2 : ℝ)) * L₂ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = η * L₂ := by rw [mul_assoc, hsq]
    nlinarith
  obtain ⟨L2_0, hL2_0⟩ := eventually_atTop.mp hev_L2
  set X₀ := max X₁ (Real.exp (Real.exp (max L2_0 10)))
  refine ⟨X₀, le_trans hX₁3 (le_max_left _ _), fun x hx => ?_⟩
  have hc : GoodCutoff x g := hgc x ((le_max_left _ _).trans hx)
  refine ⟨hc, ?_⟩
  set L := Real.log x
  set L₂ := Real.log L
  have hx0 : 0 < x := by linarith [hc.hx]
  have hLpos := hc.hL_pos
  have hL₂_ge : max L2_0 10 ≤ L₂ := by
    have h1 : Real.exp (Real.exp (max L2_0 10)) ≤ x := (le_max_right _ _).trans hx
    have h2 : Real.exp (max L2_0 10) ≤ L := (Real.le_log_iff_exp_le hx0).mpr h1
    exact (Real.le_log_iff_exp_le hLpos).mpr h2
  have hL₂_pos : 0 < L₂ := by linarith [hc.hL2]
  have herr : 2 * Real.log L₂ + C_cell ≤ η * L₂ := hL2_0 L₂ ((le_max_left _ _).trans hL₂_ge)
  -- Partition `E_bad x g n` by profile `v ∈ (Vec n).filter (¬ isGoodVec ·)`.
  set BadV := (Vec n).filter (fun v => ¬ isGoodVec v)
  have hbad_eq : E_bad x g n = BadV.biUnion (E_prof x g n) := by
    ext e; simp only [E_bad, E_prof, BadV, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨he, hnot⟩
      exact ⟨profOf x g e, ⟨profOf_mem_Vec hc he, hnot⟩, he, rfl⟩
    · rintro ⟨v, ⟨_, hnot⟩, he, rfl⟩
      exact ⟨he, hnot⟩
  have hdisj : Set.PairwiseDisjoint (BadV : Set (Fin 13 → ℕ)) (E_prof x g n) := by
    intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcell_hi : ∀ i : Fin 13, cellMass x g i ≤ ((1 + 100 * η) * L₂) * wR i := by
    intro i
    have h1 := (abs_le.mp (happrox x g hg0 hg hc i)).2
    have h2 : (if i.val = 12 then wR i - 2 * g else wR i) ≤ wR i := by
      split_ifs <;> linarith
    have h3 : cellMass x g i ≤ (wR i + η) * L₂ := by
      have : (if i.val = 12 then wR i - 2 * g else wR i) * L₂ ≤ wR i * L₂ :=
        mul_le_mul_of_nonneg_right h2 hL₂_pos.le
      nlinarith
    have hw := wR_ge_inv_100 i
    have h4 : η ≤ 100 * η * wR i := by nlinarith [hη0]
    have h5 : (wR i + η) * L₂ ≤ ((1 + 100 * η) * wR i) * L₂ :=
      mul_le_mul_of_nonneg_right (by linarith) hL₂_pos.le
    linarith
  have hbm_le1 : badMassR n ≤ 1 := by
    have h1 : badMassR n + goodMassR n = 1 := by linarith [goodMassR_add_badMassR n]
    have hg0' : 0 ≤ goodMassR n := by
      unfold goodMassR goodMassQ; push_cast
      refine Finset.sum_nonneg fun v _ => ?_
      unfold multWeightQ; push_cast
      refine mul_nonneg (div_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
        (Finset.prod_nonneg fun i _ => pow_nonneg (by have := wR_ge_inv_100 i; unfold wR at this; linarith) _)
    linarith
  calc ∑ e ∈ E_bad x g n, (1 : ℝ) / (e : ℝ)
      = ∑ v ∈ BadV, ∑ e ∈ E_prof x g n v, (1 : ℝ) / (e : ℝ) := by
          rw [hbad_eq, Finset.sum_biUnion hdisj]
    _ ≤ ∑ v ∈ BadV, ∏ i : Fin 13, (cellMass x g i) ^ (v i) / (Nat.factorial (v i) : ℝ) :=
          Finset.sum_le_sum fun v _ => sum_inv_E_prof_le hc n v
    _ ≤ ∑ v ∈ BadV, ∏ i : Fin 13, (((1 + 100 * η) * L₂) * wR i) ^ (v i) / (Nat.factorial (v i) : ℝ) := by
          refine Finset.sum_le_sum fun v _ => Finset.prod_le_prod₀
            (fun i _ => div_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) (by positivity))
            (fun i _ => div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (hcell_hi i) _) (by positivity))
    _ = ∑ v ∈ BadV, (((1 + 100 * η) * L₂) ^ n * multWeightR n v / (Nat.factorial n : ℝ)) := by
          refine Finset.sum_congr rfl fun v hv => prod_scaled_wR (Finset.mem_filter.mp hv).1 _
    _ = (1 + 100 * η) ^ n * badMassR n * L₂ ^ n / (Nat.factorial n : ℝ) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
          have hbm : ∑ v ∈ BadV, multWeightR n v = badMassR n := by
            unfold badMassR badMassQ multWeightR; push_cast; rfl
          rw [hbm, mul_pow]; ring
    _ ≤ (1 + δ) * badMassR n * L₂ ^ n / (Nat.factorial n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow_bd (badMassR_nonneg n)) (pow_nonneg hL₂_pos.le _)
    _ ≤ (badMassR n + δ) * L₂ ^ n / (Nat.factorial n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h1 : (1 + δ) * badMassR n ≤ badMassR n + δ := by nlinarith [badMassR_nonneg n]
          exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hL₂_pos.le _)

set_option maxHeartbeats 800000 in
/-- Two-sided reciprocal mass asymptotic for the separated good-profile product set `E_good_sep x g n`. -/
theorem sum_inv_E_good_sep_approx {n : ℕ} {g δ : ℝ} (hg0 : 0 < g) (hg : g ≤ 1 / 2000000) (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      GoodCutoff x g ∧
      (goodMassR n - 4 * (n : ℝ) * g - δ) * (Real.log (Real.log x)) ^ n / (Nat.factorial n : ℝ) ≤
        ∑ e ∈ E_good_sep x g n, (1 : ℝ) / (e : ℝ) ∧
      ∑ e ∈ E_good_sep x g n, (1 : ℝ) / (e : ℝ) ≤
        (goodMassR n + δ) * (Real.log (Real.log x)) ^ n / (Nat.factorial n : ℝ) := by
  classical
  obtain ⟨X₁, hX₁3, hgc⟩ := eventually_goodCutoff hg0 hg
  obtain ⟨C_cell, hCc, happrox⟩ := cellMass_approx
  obtain ⟨C_c, hCc_pos, hcoll⟩ := sum_inv_E_coll_le
  -- Choose `η > 0` small enough for upper, lower, and non-injective scaling errors.
  set η : ℝ := min (1 / 1000) (δ / (400 * (3 : ℝ) ^ n + 400 * (n : ℝ) + 1))
  have hη0 : 0 < η := by positivity
  have hη_small : η ≤ 1 / 1000 := min_le_left _ _
  have hη_δ : η ≤ δ / (400 * (3 : ℝ) ^ n + 400 * (n : ℝ) + 1) := min_le_right _ _
  have hpow_hi : (1 + 100 * η) ^ n ≤ 1 + δ := by
    have h1 := one_add_pow_le_three_pow (by positivity : 0 ≤ 100 * η) (by linarith) n
    have hden : 0 < 400 * (3 : ℝ) ^ n + 400 * (n : ℝ) + 1 := by positivity
    have hmul := (le_div_iff₀ hden).mp hη_δ
    have h3 : (3 : ℝ) ^ n * (100 * η) ≤ δ := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n]
    linarith
  have hpow_lo : 1 - 4 * (n : ℝ) * g - 2 * δ / 3 ≤ ((1 - η) * (1 - 4 * g - 100 * η)) ^ n := by
    have hprod_ge : 1 - 4 * g - 101 * η ≤ (1 - η) * (1 - 4 * g - 100 * η) := by nlinarith
    have hbase_nn : 0 ≤ 1 - 4 * g - 101 * η := by linarith
    have harg : -2 ≤ -(4 * g + 101 * η) := by linarith
    have hbern := one_add_mul_le_pow harg n
    have heq : 1 + -(4 * g + 101 * η) = 1 - 4 * g - 101 * η := by ring
    rw [heq] at hbern
    have hden : 0 < 400 * (3 : ℝ) ^ n + 400 * (n : ℝ) + 1 := by positivity
    have hmul := (le_div_iff₀ hden).mp hη_δ
    have h3 : (n : ℝ) * (101 * η) ≤ 2 * δ / 3 := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n]
    calc 1 - 4 * (n : ℝ) * g - 2 * δ / 3
        ≤ 1 + (n : ℝ) * -(4 * g + 101 * η) := by linarith
      _ ≤ (1 - 4 * g - 101 * η) ^ n := hbern
      _ ≤ ((1 - η) * (1 - 4 * g - 100 * η)) ^ n := pow_le_pow_left₀ hbase_nn hprod_ge n
  -- Thresholds in `L` and `L₂`.
  have hev_L : ∀ᶠ L : ℝ in atTop,
      Real.exp 10 ≤ L ∧
      (n : ℝ) * L ^ (1 - 2 * g) ≤ L ∧
      2 * Real.log (Real.log L) + C_cell ≤ η * Real.log L ∧
      20 * (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) / η + 1 ≤ Real.log L ∧
      (2 ≤ n → C_c * (Real.log L + C_c) ^ (n - 1) * (Nat.factorial n : ℝ) ≤
        (δ / 3) * (Real.log L) ^ n * (Nat.factorial (n - 2) : ℝ)) := by
    have e1 := eventually_ge_atTop (Real.exp 10)
    have e2 : ∀ᶠ L : ℝ in atTop, (n : ℝ) * L ^ (1 - 2 * g) ≤ L := by
      have h1 := (tendsto_rpow_atTop (show 0 < 2 * g by linarith)).eventually_ge_atTop (n : ℝ)
      filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with L hL hL1
      have hL0 : 0 < L := by linarith
      calc (n : ℝ) * L ^ (1 - 2 * g) ≤ L ^ (2 * g) * L ^ (1 - 2 * g) :=
            mul_le_mul_of_nonneg_right hL (by positivity)
        _ = L ^ (2 * g + (1 - 2 * g)) := (Real.rpow_add hL0 _ _).symm
        _ = L := by norm_num
    have e3 : ∀ᶠ L : ℝ in atTop, 2 * Real.log (Real.log L) + C_cell ≤ η * Real.log L := by
      have hA : ∀ᶠ L₂ : ℝ in atTop, 2 * Real.log L₂ + C_cell ≤ η * L₂ := by
        have h1 : ∀ᶠ L₂ : ℝ in atTop, Real.log L₂ ≤ L₂ ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with L₂ hL₂
          exact Real.log_le_rpow_div (by linarith) (by norm_num)
        have h2 : ∀ᶠ L₂ : ℝ in atTop, (4 + C_cell) / η ≤ L₂ ^ (1 / 2 : ℝ) :=
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop _
        filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with L₂ hlog hpow hL₂1
        have hL₂0 : 0 < L₂ := by linarith
        have hsq : L₂ ^ (1 / 2 : ℝ) * L₂ ^ (1 / 2 : ℝ) = L₂ := by
          rw [← Real.rpow_add hL₂0]; norm_num
        have hpow_ge1 : 1 ≤ L₂ ^ (1 / 2 : ℝ) := Real.one_le_rpow hL₂1 (by norm_num)
        have hmul : 4 + C_cell ≤ η * L₂ ^ (1 / 2 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hpow hη0.le
          rwa [mul_div_cancel₀ _ hη0.ne'] at this
        have hmul2 : (4 + C_cell) * L₂ ^ (1 / 2 : ℝ) ≤ η * L₂ := by
          calc (4 + C_cell) * L₂ ^ (1 / 2 : ℝ)
              ≤ (η * L₂ ^ (1 / 2 : ℝ)) * L₂ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hmul (by positivity)
            _ = η * L₂ := by rw [mul_assoc, hsq]
        nlinarith
      exact Real.tendsto_log_atTop.eventually hA
    have e4 : ∀ᶠ L : ℝ in atTop, 20 * (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) / η + 1 ≤ Real.log L :=
      Real.tendsto_log_atTop.eventually_ge_atTop _
    have e5 : ∀ᶠ L : ℝ in atTop,
        2 ≤ n → C_c * (Real.log L + C_c) ^ (n - 1) * (Nat.factorial n : ℝ) ≤
          (δ / 3) * (Real.log L) ^ n * (Nat.factorial (n - 2) : ℝ) := by
      have hA : ∀ᶠ L₂ : ℝ in atTop,
          2 ≤ n → C_c * (L₂ + C_c) ^ (n - 1) * (Nat.factorial n : ℝ) ≤
            (δ / 3) * L₂ ^ n * (Nat.factorial (n - 2) : ℝ) := by
        set K : ℝ := C_c * (2 : ℝ) ^ (n - 1) * (Nat.factorial n : ℝ) /
          ((δ / 3) * (Nat.factorial (n - 2) : ℝ))
        filter_upwards [eventually_ge_atTop (max (max C_c K) 1)] with L₂ hL₂ hn2
        have hL₂_Cc : C_c ≤ L₂ := (le_max_left C_c K).trans ((le_max_left _ _).trans hL₂)
        have hL₂_K : K ≤ L₂ := (le_max_right C_c K).trans ((le_max_left _ _).trans hL₂)
        have hL₂_1 : 1 ≤ L₂ := (le_max_right _ _).trans hL₂
        have hden : 0 < (δ / 3) * (Nat.factorial (n - 2) : ℝ) := by positivity
        have hK_mul : C_c * (2 : ℝ) ^ (n - 1) * (Nat.factorial n : ℝ) ≤
            (δ / 3) * (Nat.factorial (n - 2) : ℝ) * L₂ := by
          have := mul_le_mul_of_nonneg_left hL₂_K hden.le
          have heq : ((δ / 3) * (Nat.factorial (n - 2) : ℝ)) * K =
              C_c * (2 : ℝ) ^ (n - 1) * (Nat.factorial n : ℝ) := by dsimp [K]; field_simp
          linarith
        have hpow_le : (L₂ + C_c) ^ (n - 1) ≤ (2 * L₂) ^ (n - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
        have hpow_eq : L₂ ^ (n - 1) * L₂ = L₂ ^ n := by
          rw [← pow_succ]; congr 1; omega
        calc C_c * (L₂ + C_c) ^ (n - 1) * (Nat.factorial n : ℝ)
            ≤ C_c * (2 * L₂) ^ (n - 1) * (Nat.factorial n : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCc_pos.le) (by positivity)
          _ = (C_c * (2 : ℝ) ^ (n - 1) * (Nat.factorial n : ℝ)) * L₂ ^ (n - 1) := by rw [mul_pow]; ring
          _ ≤ ((δ / 3) * (Nat.factorial (n - 2) : ℝ) * L₂) * L₂ ^ (n - 1) :=
              mul_le_mul_of_nonneg_right hK_mul (by positivity)
          _ = (δ / 3) * (L₂ ^ (n - 1) * L₂) * (Nat.factorial (n - 2) : ℝ) := by ring
          _ = (δ / 3) * L₂ ^ n * (Nat.factorial (n - 2) : ℝ) := by rw [hpow_eq]
      exact Real.tendsto_log_atTop.eventually hA
    filter_upwards [e1, e2, e3, e4, e5] with L a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev_L
  set X₀ := max X₁ (Real.exp (max L₀ 10))
  refine ⟨X₀, le_trans hX₁3 (le_max_left _ _), fun x hx => ?_⟩
  have hc : GoodCutoff x g := hgc x ((le_max_left _ _).trans hx)
  refine ⟨hc, ?_⟩
  set L := Real.log x
  set L₂ := Real.log L
  have hx0 : 0 < x := by linarith [hc.hx]
  have hLpos := hc.hL_pos
  have hL_ge : max L₀ 10 ≤ L := (Real.le_log_iff_exp_le hx0).mpr ((le_max_right _ _).trans hx)
  obtain ⟨_, hzn_L, herr, hzMin_bd, hcoll_L⟩ := hL₀ L ((le_max_left _ _).trans hL_ge)
  have hL₂_10 : 10 ≤ L₂ := hc.hL2
  have hL₂_pos : 0 < L₂ := by linarith
  have hzn : (zHi x g) ^ n ≤ x := by
    calc (zHi x g) ^ n ≤ (Real.exp (L ^ (1 - 2 * g))) ^ n :=
          pow_le_pow_left₀ (Real.exp_pos _).le hc.hzHi_le_exp n
      _ = Real.exp ((n : ℝ) * L ^ (1 - 2 * g)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr hzn_L
      _ = x := Real.exp_log hx0
  have hgm_nn : 0 ≤ goodMassR n := by
    unfold goodMassR goodMassQ; push_cast
    refine Finset.sum_nonneg fun v _ => ?_
    unfold multWeightQ; push_cast
    refine mul_nonneg (div_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
      (Finset.prod_nonneg fun i _ => pow_nonneg (by have := wR_ge_inv_100 i; unfold wR at this; linarith) _)
  have hgm_le1 : goodMassR n ≤ 1 := by
    linarith [goodMassR_add_badMassR n, badMassR_nonneg n]
  set GoodV := (Vec n).filter isGoodVec
  set E_good := (E_all x g n).filter (fun e => isGoodVec (profOf x g e))
  have hgood_eq : E_good = GoodV.biUnion (E_prof x g n) := by
    ext e; simp only [E_good, E_prof, GoodV, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨he, hgv⟩
      exact ⟨profOf x g e, ⟨profOf_mem_Vec hc he, hgv⟩, he, rfl⟩
    · rintro ⟨v, ⟨_, hgv⟩, he, rfl⟩
      exact ⟨he, hgv⟩
  have hdisj : Set.PairwiseDisjoint (GoodV : Set (Fin 13 → ℕ)) (E_prof x g n) := by
    intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcell_hi : ∀ i : Fin 13, cellMass x g i ≤ ((1 + 100 * η) * L₂) * wR i := by
    intro i
    have h1 := (abs_le.mp (happrox x g hg0 hg hc i)).2
    have h2 : (if i.val = 12 then wR i - 2 * g else wR i) ≤ wR i := by split_ifs <;> linarith
    have h3 : cellMass x g i ≤ (wR i + η) * L₂ := by
      have := mul_le_mul_of_nonneg_right h2 hL₂_pos.le
      nlinarith
    have hw := wR_ge_inv_100 i
    have h4 : η ≤ 100 * η * wR i := by nlinarith [hη0]
    have h5 : (wR i + η) * L₂ ≤ ((1 + 100 * η) * wR i) * L₂ :=
      mul_le_mul_of_nonneg_right (by linarith) hL₂_pos.le
    linarith
  have hcell_lo : ∀ i : Fin 13, ((1 - 4 * g - 100 * η) * L₂) * wR i ≤ cellMass x g i := by
    intro i
    have h1 := (abs_le.mp (happrox x g hg0 hg hc i)).1
    have h2 : (1 - 4 * g) * wR i ≤ (if i.val = 12 then wR i - 2 * g else wR i) := by
      split_ifs with h12
      · have hi12 : i = ⟨12, by decide⟩ := Fin.ext h12
        rw [hi12]; have := wR_last_ge_half; nlinarith
      · have := wR_ge_inv_100 i; nlinarith
    have h3 : ((1 - 4 * g) * wR i - η) * L₂ ≤ cellMass x g i := by
      have := mul_le_mul_of_nonneg_right h2 hL₂_pos.le
      nlinarith
    have hw := wR_ge_inv_100 i
    have h4 : η ≤ 100 * η * wR i := by nlinarith [hη0]
    have h5 : ((1 - 4 * g - 100 * η) * wR i) * L₂ ≤ ((1 - 4 * g) * wR i - η) * L₂ :=
      mul_le_mul_of_nonneg_right (by linarith) hL₂_pos.le
    linarith
  have hcell_ge_half20 : ∀ i : Fin 13, (1 : ℝ) / 20 ≤ cellMass x g i := by
    intro i
    have h1 := hcell_lo i
    have hw := wR_ge_inv_100 i
    have hsc : (1 : ℝ) / 2 ≤ 1 - 4 * g - 100 * η := by linarith
    have hprod1 : (5 : ℝ) ≤ (1 - 4 * g - 100 * η) * L₂ := by nlinarith [hL₂_10]
    have hprod : (1 : ℝ) / 20 ≤ ((1 - 4 * g - 100 * η) * L₂) * wR i := by nlinarith
    linarith
  have hgm_sum : ∑ v ∈ GoodV, multWeightR n v = goodMassR n := by
    unfold goodMassR goodMassQ multWeightR; push_cast; rfl
  constructor
  · -- Lower bound: `E_good ⊆ E_good_sep ∪ E_coll`.
    have hsub_u : E_good ⊆ E_good_sep x g n ∪ E_coll x g n := by
      intro e he
      obtain ⟨heAll, hgv⟩ := Finset.mem_filter.mp he
      by_cases hsep : IsSep x g e
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heAll, hgv, hsep⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heAll, hsep⟩)
    have hgood_le_add : ∑ e ∈ E_good, (1 : ℝ) / (e : ℝ) ≤
        (∑ e ∈ E_good_sep x g n, (1 : ℝ) / (e : ℝ)) + (∑ e ∈ E_coll x g n, (1 : ℝ) / (e : ℝ)) := by
      calc ∑ e ∈ E_good, (1 : ℝ) / (e : ℝ)
          ≤ ∑ e ∈ E_good_sep x g n ∪ E_coll x g n, (1 : ℝ) / (e : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ => by positivity
        _ ≤ (∑ e ∈ E_good_sep x g n, (1 : ℝ) / (e : ℝ)) + (∑ e ∈ E_coll x g n, (1 : ℝ) / (e : ℝ)) :=
            sum_union_le_add _ _ _ (fun _ => by positivity)
    have hcoll_bd : ∑ e ∈ E_coll x g n, (1 : ℝ) / (e : ℝ) ≤
        (δ / 3) * L₂ ^ n / (Nat.factorial n : ℝ) := by
      by_cases hn2 : 2 ≤ n
      · have hc1 := hcoll x g hg0 hg hc n hn2
        have hc2 := hcoll_L hn2
        have hfac_n : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
        have hfac_n2 : (0 : ℝ) < (Nat.factorial (n - 2) : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 2)
        calc ∑ e ∈ E_coll x g n, (1 : ℝ) / (e : ℝ)
            ≤ C_c * (L₂ + C_c) ^ (n - 1) / (Nat.factorial (n - 2) : ℝ) := hc1
          _ ≤ (δ / 3) * L₂ ^ n / (Nat.factorial n : ℝ) := by
              rw [div_le_div_iff₀ hfac_n2 hfac_n]; linarith
      · have hempty : E_coll x g n = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          obtain ⟨heAll, hnot⟩ := Finset.mem_filter.mp he
          have hcard := (Finset.mem_filter.mp heAll).2.2.1
          apply hnot
          intro p hp q hq hpq
          have h2 : 2 ≤ e.primeFactors.card :=
            Finset.one_lt_card.mpr ⟨p, hp, q, hq, hpq⟩
          omega
        rw [hempty, Finset.sum_empty]
        positivity
    -- Lower bound `∑ e ∈ E_good, 1/e` using `sum_inv_E_prof_eq` and `sum_powersetCard_inv_ge`.
    have hzMin_ge : 20 * (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) / η ≤ zMin x := by
      unfold zMin
      have h1 : L₂ ≤ L₂ ^ 2 := by nlinarith
      have h2 := Real.add_one_le_exp (L₂ ^ 2)
      linarith
    have hterm_lo : ∀ v ∈ GoodV, ∀ i : Fin 13,
        (((1 - η) * (1 - 4 * g - 100 * η) * L₂) * wR i) ^ (v i) / (Nat.factorial (v i) : ℝ) ≤
          ∑ T ∈ (CellPrimes x g i).powersetCard (v i), ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := by
      intro v hv i
      have hvi_le : v i ≤ n := by
        have hsum : ∑ j : Fin 13, v j = n := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      by_cases hvi0 : v i = 0
      · simp [hvi0]
      · have hvi1 : 1 ≤ v i := by omega
        have hS_ge : ∀ p ∈ CellPrimes x g i, zMin x ≤ (p : ℝ) := by
          intro p hp
          have hall_p : p ∈ allCellPrimes x g := by
            rw [← CellPrimes_biUnion_univ hc]
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩
          exact ((allCellPrimes_mem_iff hc).mp hall_p).2.1.le
        have hge := sum_powersetCard_inv_ge (CellPrimes x g i) (v i) (Real.exp_pos _) hS_ge
        set s := cellMass x g i
        have hs_ge : (1 : ℝ) / 20 ≤ s := hcell_ge_half20 i
        have hs0 : 0 < s := by linarith
        have hfac_vi : (0 : ℝ) < (Nat.factorial (v i) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hfac_le : (Nat.factorial (v i) : ℝ) ≤ (Nat.factorial n : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le hvi_le)
        have hvi_sq : ((v i : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
          have h1 : (v i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hvi_le
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        have herr_le : (v i : ℝ) ^ 2 * s ^ (v i - 1) / zMin x ≤
            η * (s ^ (v i) / (Nat.factorial (v i) : ℝ)) := by
          have hspow : s ^ (v i) = s * s ^ (v i - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [hspow, div_le_iff₀ (show 0 < zMin x from Real.exp_pos _)]
          have h1 : 20 * (v i : ℝ) ^ 2 * (Nat.factorial (v i) : ℝ) ≤ η * zMin x := by
            have hA : 20 * (v i : ℝ) ^ 2 * (Nat.factorial (v i) : ℝ) ≤
                20 * (n : ℝ) ^ 2 * (Nat.factorial n : ℝ) := by
              have := mul_le_mul hvi_sq hfac_le (by positivity) (by positivity)
              linarith
            have hB := (div_le_iff₀ hη0).mp hzMin_ge
            linarith
          have h2 : (v i : ℝ) ^ 2 * (Nat.factorial (v i) : ℝ) ≤ η * s * zMin x := by
            have hpos_z : 0 < zMin x := Real.exp_pos _
            have hmul := mul_le_mul_of_nonneg_left hs_ge (show 0 ≤ η * zMin x by positivity)
            linarith
          have h3 : (v i : ℝ) ^ 2 * s ^ (v i - 1) * (Nat.factorial (v i) : ℝ) ≤
              η * (s * s ^ (v i - 1)) * zMin x := by
            have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hs0.le (v i - 1))
            linarith
          have h4 := div_le_div_of_nonneg_right h3 hfac_vi.le
          have h5 : (v i : ℝ) ^ 2 * s ^ (v i - 1) * (Nat.factorial (v i) : ℝ) / (Nat.factorial (v i) : ℝ) =
              (v i : ℝ) ^ 2 * s ^ (v i - 1) := by field_simp
          rw [h5] at h4
          have h6 : η * (s * s ^ (v i - 1)) * zMin x / (Nat.factorial (v i) : ℝ) =
              η * (s * s ^ (v i - 1) / (Nat.factorial (v i) : ℝ)) * zMin x := by ring
          linarith
        have h1m_pow : (1 - η) ^ (v i) ≤ 1 - η := by
          calc (1 - η) ^ (v i) ≤ (1 - η) ^ 1 :=
                pow_le_pow_of_le_one (by linarith) (by linarith) hvi1
            _ = 1 - η := pow_one _
        have hbase_le : ((1 - η) * (1 - 4 * g - 100 * η) * L₂) * wR i ≤ (1 - η) * s := by
          have := hcell_lo i
          have h1m0 : 0 ≤ 1 - η := by linarith
          have := mul_le_mul_of_nonneg_left this h1m0
          linarith
        have hbase_nn : 0 ≤ ((1 - η) * (1 - 4 * g - 100 * η) * L₂) * wR i := by
          have := wR_ge_inv_100 i
          have h1 : 0 ≤ 1 - η := by linarith
          have h2 : 0 ≤ 1 - 4 * g - 100 * η := by linarith
          positivity
        calc (((1 - η) * (1 - 4 * g - 100 * η) * L₂) * wR i) ^ (v i) / (Nat.factorial (v i) : ℝ)
            ≤ ((1 - η) * s) ^ (v i) / (Nat.factorial (v i) : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ hbase_nn hbase_le _) hfac_vi.le
          _ = (1 - η) ^ (v i) * (s ^ (v i) / (Nat.factorial (v i) : ℝ)) := by rw [mul_pow]; ring
          _ ≤ (1 - η) * (s ^ (v i) / (Nat.factorial (v i) : ℝ)) :=
              mul_le_mul_of_nonneg_right h1m_pow (by positivity)
          _ = s ^ (v i) / (Nat.factorial (v i) : ℝ) - η * (s ^ (v i) / (Nat.factorial (v i) : ℝ)) := by ring
          _ ≤ s ^ (v i) / (Nat.factorial (v i) : ℝ) - (v i : ℝ) ^ 2 * s ^ (v i - 1) / zMin x := by linarith
          _ ≤ ∑ T ∈ (CellPrimes x g i).powersetCard (v i), ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := hge
    have hgood_lo : (goodMassR n - 4 * (n : ℝ) * g - 2 * δ / 3) * L₂ ^ n / (Nat.factorial n : ℝ) ≤
        ∑ e ∈ E_good, (1 : ℝ) / (e : ℝ) := by
      have hmul_pow_lo : ((1 - η) * (1 - 4 * g - 100 * η) * L₂) ^ n =
          ((1 - η) * (1 - 4 * g - 100 * η)) ^ n * L₂ ^ n := mul_pow _ _ _
      calc (goodMassR n - 4 * (n : ℝ) * g - 2 * δ / 3) * L₂ ^ n / (Nat.factorial n : ℝ)
          ≤ (1 - 4 * (n : ℝ) * g - 2 * δ / 3) * goodMassR n * L₂ ^ n / (Nat.factorial n : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have h1 : goodMassR n - 4 * (n : ℝ) * g - 2 * δ / 3 ≤
                (1 - 4 * (n : ℝ) * g - 2 * δ / 3) * goodMassR n := by
              have hnn : 0 ≤ 4 * (n : ℝ) * g + 2 * δ / 3 := by positivity
              nlinarith [hgm_le1, hnn]
            exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hL₂_pos.le _)
        _ ≤ ((1 - η) * (1 - 4 * g - 100 * η)) ^ n * goodMassR n * L₂ ^ n / (Nat.factorial n : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow_lo hgm_nn) (pow_nonneg hL₂_pos.le _)
        _ = ∑ v ∈ GoodV,
              (((1 - η) * (1 - 4 * g - 100 * η) * L₂) ^ n * multWeightR n v / (Nat.factorial n : ℝ)) := by
            rw [← Finset.sum_div, ← Finset.mul_sum, hgm_sum, hmul_pow_lo]; ring
        _ = ∑ v ∈ GoodV, ∏ i : Fin 13,
              (((1 - η) * (1 - 4 * g - 100 * η) * L₂) * wR i) ^ (v i) / (Nat.factorial (v i) : ℝ) := by
            refine Finset.sum_congr rfl fun v hv => (prod_scaled_wR (Finset.mem_filter.mp hv).1 _).symm
        _ ≤ ∑ v ∈ GoodV, ∏ i : Fin 13,
              ∑ T ∈ (CellPrimes x g i).powersetCard (v i), ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := by
            refine Finset.sum_le_sum fun v hv => Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => hterm_lo v hv i)
            have := wR_ge_inv_100 i
            have h1 : 0 ≤ 1 - η := by linarith
            have h2 : 0 ≤ 1 - 4 * g - 100 * η := by linarith
            positivity
        _ = ∑ v ∈ GoodV, ∑ e ∈ E_prof x g n v, (1 : ℝ) / (e : ℝ) :=
            Finset.sum_congr rfl fun v hv => (sum_inv_E_prof_eq hc (Finset.mem_filter.mp hv).1 hzn).symm
        _ = ∑ e ∈ E_good, (1 : ℝ) / (e : ℝ) := by rw [hgood_eq, Finset.sum_biUnion hdisj]
    have hsplit_num : (goodMassR n - 4 * (n : ℝ) * g - δ) * L₂ ^ n / (Nat.factorial n : ℝ) =
        (goodMassR n - 4 * (n : ℝ) * g - 2 * δ / 3) * L₂ ^ n / (Nat.factorial n : ℝ) -
        (δ / 3) * L₂ ^ n / (Nat.factorial n : ℝ) := by ring
    linarith
  · -- Upper bound: `E_good_sep ⊆ E_good`.
    have hsub_g : E_good_sep x g n ⊆ E_good := fun e he =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
    calc ∑ e ∈ E_good_sep x g n, (1 : ℝ) / (e : ℝ)
        ≤ ∑ e ∈ E_good, (1 : ℝ) / (e : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_g fun _ _ _ => by positivity
      _ = ∑ v ∈ GoodV, ∑ e ∈ E_prof x g n v, (1 : ℝ) / (e : ℝ) := by
          rw [hgood_eq, Finset.sum_biUnion hdisj]
      _ ≤ ∑ v ∈ GoodV, ∏ i : Fin 13, (cellMass x g i) ^ (v i) / (Nat.factorial (v i) : ℝ) :=
          Finset.sum_le_sum fun v _ => sum_inv_E_prof_le hc n v
      _ ≤ ∑ v ∈ GoodV, ∏ i : Fin 13, (((1 + 100 * η) * L₂) * wR i) ^ (v i) / (Nat.factorial (v i) : ℝ) := by
          refine Finset.sum_le_sum fun v _ => Finset.prod_le_prod₀
            (fun i _ => div_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) (by positivity))
            (fun i _ => div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (hcell_hi i) _) (by positivity))
      _ = ∑ v ∈ GoodV, (((1 + 100 * η) * L₂) ^ n * multWeightR n v / (Nat.factorial n : ℝ)) :=
          Finset.sum_congr rfl fun v hv => prod_scaled_wR (Finset.mem_filter.mp hv).1 _
      _ = (1 + 100 * η) ^ n * goodMassR n * L₂ ^ n / (Nat.factorial n : ℝ) := by
          rw [← Finset.sum_div, ← Finset.mul_sum, hgm_sum, mul_pow]; ring
      _ ≤ (1 + δ) * goodMassR n * L₂ ^ n / (Nat.factorial n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow_hi hgm_nn) (pow_nonneg hL₂_pos.le _)
      _ ≤ (goodMassR n + δ) * L₂ ^ n / (Nat.factorial n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h1 : (1 + δ) * goodMassR n ≤ goodMassR n + δ := by nlinarith
          exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hL₂_pos.le _)

end Conjectures.Goldbach.KcOmegaShift2ExpJ60.CellMass
