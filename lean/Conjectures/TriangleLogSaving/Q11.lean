import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.TriangleLogSaving.D02dV2

noncomputable section

namespace Q11Proof

open MeasureTheory Set Finset Complex Real

private def rho (y : ℝ) : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I

private lemma rho_comm (y : ℝ) : (1 / 2 : ℂ) + Complex.I * (y : ℂ) = rho y := by
  unfold rho; ring

private def mult (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta (rho y)

private def full (I : Set ℝ) (Γ : Finset ℝ) : Prop :=
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y

private lemma rho_re (y : ℝ) : (rho y).re = 1 / 2 := by simp [rho]
private lemma rho_im (y : ℝ) : (rho y).im = y := by simp [rho]

private lemma zeta_analytic_rho (y : ℝ) : AnalyticAt ℂ riemannZeta (rho y) := by
  apply analyticOn_riemannZeta
  intro he
  have h := congrArg Complex.re he
  rw [rho_re, Complex.one_re] at h
  norm_num at h

private lemma zeta_eq_zero_of_mult_pos {y : ℝ} (h : 0 < mult y) : riemannZeta (rho y) = 0 := by
  by_contra hne
  have h0 : analyticOrderAt riemannZeta (rho y) = 0 :=
    (zeta_analytic_rho y).analyticOrderAt_eq_zero.mpr hne
  have hm : mult y = 0 := by simp [mult, analyticOrderNatAt, h0]
  omega

-- Zero counts from ZetaZeroCountExplicit under RH
private lemma full_and_count_of_RH (hRH : RiemannHypothesis) {T : ℝ} (hT : 3 ≤ T) :
    ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ ∧
      |((∑ y ∈ Γ, mult y : ℕ) : ℝ) -
        ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤
        0.2 * Real.log T + 5 := by
  obtain ⟨Z, hZmem, hZcnt⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  have hre_half : ∀ s ∈ Z, s.re = 1 / 2 := by
    intro s hs
    have ⟨hre0, hre1, _, _, hzeta⟩ := (hZmem s).mp hs
    apply hRH s hzeta
    · rintro ⟨n, rfl⟩
      have : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      linarith
    · intro h1
      rw [h1, Complex.one_re] at hre1
      linarith
  let Zpos := Z.filter (fun s => 0 < analyticOrderNatAt riemannZeta s)
  let Γ := Zpos.image Complex.im
  have hfull : full (Set.Ioc 0 T) Γ := by
    intro y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      have ⟨hsZ, hspos⟩ := Finset.mem_filter.mp hs
      have ⟨_, _, him0, himT, _⟩ := (hZmem s).mp hsZ
      have hseq : rho s.im = s := Complex.ext (by rw [rho_re, hre_half s hsZ]) (rho_im s.im)
      refine ⟨⟨him0, himT⟩, ?_⟩
      simpa [mult, hseq] using hspos
    · rintro ⟨⟨hy0, hyT⟩, hpos⟩
      have hz0 : riemannZeta (rho y) = 0 := zeta_eq_zero_of_mult_pos hpos
      have hmemZ : rho y ∈ Z := (hZmem (rho y)).mpr ⟨by rw [rho_re]; norm_num,
        by rw [rho_re]; norm_num, by rw [rho_im]; exact hy0, by rw [rho_im]; exact hyT, hz0⟩
      exact Finset.mem_image.mpr ⟨rho y, Finset.mem_filter.mpr ⟨hmemZ, hpos⟩, rho_im y⟩
  have hsum_eq : ∑ y ∈ Γ, mult y = ∑ s ∈ Z, analyticOrderNatAt riemannZeta s := by
    have hinj : Set.InjOn Complex.im (Zpos : Set ℂ) := by
      intro s1 hs1 s2 hs2 him
      have h1 := hre_half s1 (Finset.mem_filter.mp hs1).1
      have h2 := hre_half s2 (Finset.mem_filter.mp hs2).1
      exact Complex.ext (h1.trans h2.symm) him
    rw [Finset.sum_image hinj]
    have hcongr : ∑ s ∈ Zpos, mult s.im = ∑ s ∈ Zpos, analyticOrderNatAt riemannZeta s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hseq : rho s.im = s := Complex.ext (by rw [rho_re]; exact (hre_half s (Finset.mem_filter.mp hs).1).symm) (rho_im s.im)
      simp [mult, hseq]
    rw [hcongr]
    exact Finset.sum_filter_of_ne (fun s _ hne => Nat.pos_of_ne_zero hne)
  refine ⟨Γ, hfull, ?_⟩
  rw [hsum_eq]
  exact hZcnt

private lemma full_eq_of_full {I : Set ℝ} {Γ1 Γ2 : Finset ℝ}
    (h1 : full I Γ1) (h2 : full I Γ2) : Γ1 = Γ2 := by
  ext y; rw [h1 y, h2 y]

private lemma log_ge_one_of_ge_three {u : ℝ} (hu : 3 ≤ u) : 1 ≤ Real.log u := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

private lemma total_mult_bound (hRH : RiemannHypothesis) {T : ℝ} (hT : 3 ≤ T)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 T) Γ) :
    ((∑ y ∈ Γ, mult y : ℕ) : ℝ) ≤ 6 * T * Real.log (T + 3) := by
  obtain ⟨Γ', hΓ', hcnt⟩ := full_and_count_of_RH hRH hT
  rw [full_eq_of_full hΓ hΓ']
  have h1 : ((∑ y ∈ Γ', mult y : ℕ) : ℝ) ≤
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8 +
      (0.2 * Real.log T + 5) := by
    linarith [(abs_le.mp hcnt).2]
  have h2pie : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
    have hpi := Real.pi_gt_three
    have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
    nlinarith
  have hlog1 : Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ Real.log (T + 3) := by
    apply Real.log_le_log (by positivity)
    calc
      T / (2 * Real.pi * Real.exp 1) ≤ T / 1 :=
        div_le_div_of_nonneg_left (by linarith) zero_lt_one h2pie
      _ = T := div_one T
      _ ≤ T + 3 := by linarith
  have hlogT : Real.log T ≤ Real.log (T + 3) := Real.log_le_log (by linarith) (by linarith)
  have hlog_ge1 : 1 ≤ Real.log (T + 3) := log_ge_one_of_ge_three (by linarith)
  have hTdiv : T / (2 * Real.pi) ≤ T := by
    have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc
      T / (2 * Real.pi) ≤ T / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one this
      _ = T := div_one T
  have hterm1 : (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
      T * Real.log (T + 3) := by
    calc
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))
        ≤ (T / (2 * Real.pi)) * Real.log (T + 3) :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ ≤ T * Real.log (T + 3) := mul_le_mul_of_nonneg_right hTdiv (by linarith)
  nlinarith

private lemma bin_mult_bound (hRH : RiemannHypothesis) {U : ℝ} (hU : 3 ≤ U)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 U) Γ) (k : ℕ) (hk : (k : ℝ) ≤ U) :
    ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤ 24 * Real.log (U + 4) := by
  have hlogU_ge1 : 1 ≤ Real.log (U + 4) := log_ge_one_of_ge_three (by linarith)
  by_cases hk4 : k ≤ 3
  · obtain ⟨Γ4, hΓ4, hcnt4⟩ := full_and_count_of_RH hRH (T := 4) (by norm_num)
    have hsub : Γ.filter (fun y => ⌊y⌋₊ = k) ⊆ Γ4 := by
      intro y hy
      have ⟨hyΓ, hfl⟩ := Finset.mem_filter.mp hy
      have ⟨⟨hy0, _⟩, hmpos⟩ := (hΓ y).mp hyΓ
      have hlt : y < (k : ℝ) + 1 := by rw [← hfl]; exact Nat.lt_floor_add_one y
      have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk4
      exact (hΓ4 y).mpr ⟨⟨hy0, by linarith⟩, hmpos⟩
    have hle_sum : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
        ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum_of_subset hsub
    have h4upper : ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) ≤ 24 := by
      have h1 : ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) ≤
          (4 / (2 * Real.pi)) * Real.log (4 / (2 * Real.pi * Real.exp 1)) + 7 / 8 +
          (0.2 * Real.log 4 + 5) := by linarith [(abs_le.mp hcnt4).2]
      have hneg : Real.log (4 / (2 * Real.pi * Real.exp 1)) ≤ 0 := by
        apply Real.log_nonpos (by positivity)
        rw [div_le_one (by positivity)]
        have hpi := Real.pi_gt_three
        have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
        nlinarith
      have hlog4 : Real.log 4 ≤ 4 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
      have hterm0 : (4 / (2 * Real.pi)) * Real.log (4 / (2 * Real.pi * Real.exp 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      linarith
    nlinarith
  · have hk4' : 4 ≤ k := by omega
    have ha3 : (3 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4'
      linarith
    have hb3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    obtain ⟨Γa, hΓa, hcnta⟩ := full_and_count_of_RH hRH ha3
    obtain ⟨Γb, hΓb, hcntb⟩ := full_and_count_of_RH hRH hb3
    have hsub_ab : Γa ⊆ Γb := by
      intro y hy
      have ⟨⟨hy0, hya⟩, hmp⟩ := (hΓa y).mp hy
      exact (hΓb y).mpr ⟨⟨hy0, by linarith⟩, hmp⟩
    have hsub_sdiff : Γ.filter (fun y => ⌊y⌋₊ = k) ⊆ Γb \ Γa := by
      intro y hy
      have ⟨hyΓ, hfl⟩ := Finset.mem_filter.mp hy
      have ⟨⟨hy0, _⟩, hmp⟩ := (hΓ y).mp hyΓ
      have hge : (k : ℝ) ≤ y := by rw [← hfl]; exact Nat.floor_le hy0.le
      have hlt : y < (k : ℝ) + 1 := by rw [← hfl]; exact Nat.lt_floor_add_one y
      refine Finset.mem_sdiff.mpr ⟨(hΓb y).mpr ⟨⟨hy0, hlt.le⟩, hmp⟩, ?_⟩
      intro hmem
      have hya := ((hΓa y).mp hmem).1.2
      linarith
    have hsum_sdiff : (∑ y ∈ Γb \ Γa, mult y) + (∑ y ∈ Γa, mult y) = ∑ y ∈ Γb, mult y :=
      Finset.sum_sdiff hsub_ab
    have hle_diff : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
        ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) := by
      have h1r : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
          ((∑ y ∈ Γb \ Γa, mult y : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_le_sum_of_subset hsub_sdiff
      have h2r : ((∑ y ∈ Γb \ Γa, mult y : ℕ) : ℝ) + ((∑ y ∈ Γa, mult y : ℕ) : ℝ) =
          ((∑ y ∈ Γb, mult y : ℕ) : ℝ) := by exact_mod_cast hsum_sdiff
      linarith
    let a : ℝ := (k : ℝ) - 1
    let b : ℝ := (k : ℝ) + 1
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hb_eq : b = a + 2 := by dsimp only [a, b]; ring
    have hcntb_u := (abs_le.mp hcntb).2
    have hcnta_l := (abs_le.mp hcnta).1
    have hmain_diff :
        (b / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) -
        (a / (2 * Real.pi)) * Real.log (a / (2 * Real.pi * Real.exp 1)) ≤
        Real.log b + 1 := by
      have hratio : Real.log (b / (2 * Real.pi * Real.exp 1)) -
          Real.log (a / (2 * Real.pi * Real.exp 1)) = Real.log (b / a) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have hden : 2 * Real.pi * Real.exp 1 ≠ 0 := by positivity
        congr 1; field_simp [hden, ha_pos.ne']
      have hlog_ba : Real.log (b / a) ≤ 2 / a := by
        have hle := Real.log_le_sub_one_of_pos (show 0 < b / a by positivity)
        have hsub : b / a - 1 = 2 / a := by rw [hb_eq]; field_simp; ring
        linarith
      have hlog_b_le : Real.log (b / (2 * Real.pi * Real.exp 1)) ≤ Real.log b := by
        apply Real.log_le_log (by positivity)
        have h2pie : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
          have hpi := Real.pi_gt_three; have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num); nlinarith
        calc
          b / (2 * Real.pi * Real.exp 1) ≤ b / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one h2pie
          _ = b := div_one b
      have hrew :
          (b / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) -
          (a / (2 * Real.pi)) * Real.log (a / (2 * Real.pi * Real.exp 1)) =
          (2 / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) +
          (a / (2 * Real.pi)) *
            (Real.log (b / (2 * Real.pi * Real.exp 1)) -
             Real.log (a / (2 * Real.pi * Real.exp 1))) := by rw [hb_eq]; ring
      rw [hrew, hratio]
      have hpi3 := Real.pi_gt_three
      have hterm1 : (2 / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) ≤ Real.log b := by
        have hlb_pos : 0 ≤ Real.log b := Real.log_nonneg (by dsimp only [b]; linarith)
        have hc : 2 / (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        calc
          (2 / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1))
            ≤ (2 / (2 * Real.pi)) * Real.log b := mul_le_mul_of_nonneg_left hlog_b_le (by positivity)
          _ ≤ 1 * Real.log b := mul_le_mul_of_nonneg_right hc hlb_pos
          _ = Real.log b := one_mul _
      have hterm2 : (a / (2 * Real.pi)) * Real.log (b / a) ≤ 1 := by
        calc
          (a / (2 * Real.pi)) * Real.log (b / a)
            ≤ (a / (2 * Real.pi)) * (2 / a) := mul_le_mul_of_nonneg_left hlog_ba (by positivity)
          _ = 1 / Real.pi := by field_simp [ha_pos.ne']
          _ ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
      linarith
    have hlog_ab : Real.log a ≤ Real.log b := Real.log_le_log ha_pos (by dsimp only [a, b]; linarith)
    have hlog_bU : Real.log b ≤ Real.log (U + 4) :=
      Real.log_le_log (by dsimp only [b]; linarith) (by dsimp only [b]; linarith)
    have hlog_aU : Real.log a ≤ Real.log (U + 4) := hlog_ab.trans hlog_bU
    have hdiff_final : ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) ≤
        24 * Real.log (U + 4) := by
      have hraw : ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) ≤
          (Real.log b + 1) + 0.2 * Real.log b + 0.2 * Real.log a + 10 := by
        dsimp only [a, b] at hmain_diff ⊢; linarith
      nlinarith
    exact hle_diff.trans hdiff_final

-- Elementary sum helpers
private lemma kernel_bin_le {y z : ℝ} {m : ℕ} (hdist : (m : ℝ) - 1 ≤ |y - z|) :
    4 / (4 + (y - z) ^ 2) ≤ 16 / (1 + (m : ℝ) ^ 2) := by
  have hden1 : (0 : ℝ) < 4 + (y - z) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < 1 + (m : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  by_cases hm : m ≤ 1
  · have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [sq_nonneg (y - z)]
  · have hm2 : 2 ≤ m := by omega
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hsq : ((m : ℝ) - 1) ^ 2 ≤ (y - z) ^ 2 := by
      rw [← sq_abs (y - z)]
      exact pow_le_pow_left₀ hm1 hdist 2
    nlinarith [sq_nonneg ((m : ℝ) - 4 / 3)]

private lemma harmonic_le_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      rw [Real.log_div hk_pos.ne' (by positivity)] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma tail_inv_one_add_sq_le {a b : ℕ} (ha : 2 ≤ a) :
    (∑ m ∈ Finset.Icc a b, (1 : ℝ) / (1 + (m : ℝ) ^ 2)) ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
  by_cases hab : a ≤ b
  · have htele : ∀ n : ℕ, a ≤ n →
        (∑ m ∈ Finset.Icc a n, (1 : ℝ) / (1 + (m : ℝ) ^ 2)) ≤
          1 / ((a - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton]
        have ha1 : 1 ≤ a - 1 := by omega
        have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := Nat.cast_sub (by omega)
        rw [hcast]
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
        have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          linarith
        have hdiff : 1 / ((a : ℝ) - 1) - 1 / (a : ℝ) = 1 / (((a : ℝ) - 1) * (a : ℝ)) := by
          field_simp [ha_pos.ne', ha1_pos.ne']; ring
        rw [hdiff]
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        nlinarith
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hstep : (1 : ℝ) / (1 + ((k + 1 : ℕ) : ℝ) ^ 2) ≤
            1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          have hdiff : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
              1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp; ring
          rw [hdiff]
          apply div_le_div_of_nonneg_left zero_le_one (by positivity)
          push_cast; nlinarith
        linarith
    have h1 := htele b hab
    have hpos : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    positivity

private lemma cube_le_pow_three_halves (j : ℕ) :
    ((j : ℝ) + 2) ^ 3 ≤ 100 * (3 / 2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 10
    · interval_cases k <;> norm_num
    · have hk10n : 10 ≤ k := by omega
      have hk10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10n
      have hratio : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
      rw [hratio, pow_succ]
      have hstep : ((k : ℝ) + 3) ^ 3 ≤ (3 / 2 : ℝ) * ((k : ℝ) + 2) ^ 3 := by
        nlinarith [sq_nonneg (k : ℝ)]
      calc
        ((k : ℝ) + 3) ^ 3 ≤ (3 / 2 : ℝ) * ((k : ℝ) + 2) ^ 3 := hstep
        _ ≤ (3 / 2 : ℝ) * (100 * (3 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 100 * ((3 / 2 : ℝ) ^ k * (3 / 2 : ℝ)) := by ring

private lemma geom_three_fourths_sum_le (K : ℕ) :
    (∑ j ∈ Finset.range K, (3 / 4 : ℝ) ^ j) ≤ 4 := by
  have h : (∑ j ∈ Finset.range K, (3 / 4 : ℝ) ^ j) = 4 * (1 - (3 / 4 : ℝ) ^ K) := by
    induction K with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have hp : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ K := by positivity
  linarith

private lemma geom_half_sum_le (K : ℕ) :
    (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  have h : (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) = 2 * (1 - (1 / 2 : ℝ) ^ K) := by
    induction K with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
  linarith

private lemma log_cube_div_two_pow_sum_le (M : Finset ℕ) :
    (∑ j ∈ M, (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j) ≤ 400 := by
  have hterm : ∀ j : ℕ, (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j ≤
      100 * (3 / 4 : ℝ) ^ j := by
    intro j
    have hlog_le : Real.log (2 * (2 : ℝ) ^ j + 4) ≤ (j : ℝ) + 2 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ j ≤ (Real.exp 1) ^ j := pow_le_pow_left₀ zero_le_two he2 j
      have hexp2 : (6 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      calc
        2 * (2 : ℝ) ^ j + 4 ≤ 6 * (2 : ℝ) ^ j := by linarith
        _ ≤ Real.exp 2 * (Real.exp 1) ^ j := mul_le_mul hexp2 hpow (by positivity) (by positivity)
        _ = Real.exp ((j : ℝ) + 2) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, mul_one, add_comm]
    have hlog_nn : 0 ≤ Real.log (2 * (2 : ℝ) ^ j + 4) := by
      apply Real.log_nonneg; have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); linarith
    have hcb := (pow_le_pow_left₀ hlog_nn hlog_le 3).trans (cube_le_pow_three_halves j)
    have hdiv : (100 * (3 / 2 : ℝ) ^ j) / (2 : ℝ) ^ j = 100 * (3 / 4 : ℝ) ^ j := by
      rw [mul_div_assoc, ← div_pow]; norm_num
    rw [← hdiv]
    exact div_le_div_of_nonneg_right hcb (by positivity)
  let K := M.sup id + 1
  have hsub : M ⊆ Finset.range K := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  calc
    ∑ j ∈ M, (Real.log (2 * (2 : ℝ) ^ j + 4)) ^ 3 / (2 : ℝ) ^ j
      ≤ ∑ j ∈ M, 100 * (3 / 4 : ℝ) ^ j := Finset.sum_le_sum fun j _ => hterm j
    _ ≤ ∑ j ∈ Finset.range K, 100 * (3 / 4 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = 100 * ∑ j ∈ Finset.range K, (3 / 4 : ℝ) ^ j := (Finset.mul_sum ..).symm
    _ ≤ 100 * 4 := mul_le_mul_of_nonneg_left (geom_three_fourths_sum_le K) (by norm_num)
    _ = 400 := by norm_num

-- Cross-cut sum bound (works for S1 <= t1 and t1 <= S2)
private lemma cross_sum_bound (hRH : RiemannHypothesis) {U t1 : ℝ}
    (hU : 3 ≤ U) (ht1_le : t1 ≤ U)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 U) Γ)
    {S1 S2 : Finset ℝ}
    (hS1 : ∀ y ∈ S1, y ∈ Γ ∧ y ≤ t1) (hS2 : ∀ z ∈ S2, z ∈ Γ ∧ t1 ≤ z) :
    (∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
      65000 * (Real.log (U + 4)) ^ 3 := by
  let K : ℕ := ⌊U⌋₊ + 1
  let b0 : ℕ := ⌊t1⌋₊
  have hb0_lt : b0 < K := Nat.lt_succ_of_le (Nat.floor_mono ht1_le)
  let W : ℕ → ℝ := fun b => ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b), mult y : ℕ) : ℝ)
  have hW_bound : ∀ b < K, W b ≤ 24 * Real.log (U + 4) := by
    intro b hb
    have hble : b ≤ ⌊U⌋₊ := Nat.lt_succ_iff.mp hb
    exact bin_mult_bound hRH hU hΓ b ((Nat.cast_le.mpr hble).trans (Nat.floor_le (by linarith)))
  have hS1_sub : S1 ⊆ (Finset.range (b0 + 1)).biUnion (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)) := by
    intro y hy
    have ⟨hyΓ, hyle⟩ := hS1 y hy
    exact Finset.mem_biUnion.mpr ⟨⌊y⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hyle)),
      Finset.mem_filter.mpr ⟨hyΓ, rfl⟩⟩
  have hS2_sub : S2 ⊆ (Finset.Ico b0 K).biUnion (fun b => Γ.filter (fun z => ⌊z⌋₊ = b)) := by
    intro z hz
    have ⟨hzΓ, hzge⟩ := hS2 z hz
    have hzle : z ≤ U := ((hΓ z).mp hzΓ).1.2
    exact Finset.mem_biUnion.mpr ⟨⌊z⌋₊,
      Finset.mem_Ico.mpr ⟨Nat.floor_mono hzge, Nat.lt_succ_of_le (Nat.floor_mono hzle)⟩,
      Finset.mem_filter.mpr ⟨hzΓ, rfl⟩⟩
  have hdisj : ∀ (A : Finset ℕ),
      (A : Set ℕ).PairwiseDisjoint (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)) := by
    intro A b1 _ b2 _ hne
    refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
    exact (Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2
  have hstep1 :
      (∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
      ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
        W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
    calc
      ∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
        ≤ ∑ y ∈ (Finset.range (b0 + 1)).biUnion (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)),
            ∑ z ∈ (Finset.Ico b0 K).biUnion (fun b => Γ.filter (fun z => ⌊z⌋₊ = b)),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hS1_sub (fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by positivity)).trans ?_
          exact Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hS2_sub (fun _ _ _ => by positivity)
      _ = ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          rw [Finset.sum_biUnion (hdisj _)]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          simp_rw [Finset.sum_biUnion (hdisj _)]
          exact Finset.sum_comm
      _ ≤ ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun b1 hb1 => Finset.sum_le_sum fun b2 hb2 => ?_
          have hb1_le : b1 ≤ b0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb1)
          have hb2_ge : b0 ≤ b2 := (Finset.mem_Ico.mp hb2).1
          let c : ℝ := 16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)
          have hp : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
              ∀ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) ≤
                ((mult y * mult z : ℕ) : ℝ) * c := by
            intro y hy z hz
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply kernel_bin_le
            have hy_lt : y < (b1 : ℝ) + 1 := by rw [← (Finset.mem_filter.mp hy).2]; exact Nat.lt_floor_add_one y
            have hz_pos : 0 < z := ((hΓ z).mp (Finset.mem_filter.mp hz).1).1.1
            have hz_ge : (b2 : ℝ) ≤ z := by rw [← (Finset.mem_filter.mp hz).2]; exact Nat.floor_le hz_pos.le
            have hdiff_nat : (b0 - b1) + (b2 - b0) = b2 - b1 := by omega
            have hdiff_cast : (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) = (b2 : ℝ) - (b1 : ℝ) := by
              rw [hdiff_nat, Nat.cast_sub (hb1_le.trans hb2_ge)]
            rw [hdiff_cast, abs_sub_comm]
            exact (show (b2 : ℝ) - (b1 : ℝ) - 1 ≤ z - y by linarith).trans (le_abs_self _)
          calc
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
              ≤ ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                  ((mult y * mult z : ℕ) : ℝ) * c :=
                Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => hp y hy z hz
            _ = W b1 * W b2 * c := by
                have h1 : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
                    (∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2), ((mult y * mult z : ℕ) : ℝ) * c) =
                    (mult y : ℝ) * W b2 * c := by
                  intro y _
                  dsimp only [W]; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_mul]
                dsimp only [W]; push_cast; rfl
  have hlogU_ge1 : 1 ≤ Real.log (U + 4) := log_ge_one_of_ge_three (by linarith)
  have hW2 : ∀ b1 ∈ Finset.range (b0 + 1), ∀ b2 ∈ Finset.Ico b0 K,
      W b1 * W b2 ≤ (24 * Real.log (U + 4)) ^ 2 := by
    intro b1 hb1 b2 hb2
    have h1 := hW_bound b1 ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hb1)).trans_lt hb0_lt)
    have h2 := hW_bound b2 (Finset.mem_Ico.mp hb2).2
    have hW2_nn : 0 ≤ W b2 := by dsimp only [W]; positivity
    rw [sq]; exact mul_le_mul h1 h2 hW2_nn (by positivity)
  have hgrid :
      (∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
        (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) ≤
      112 * Real.log (U + 4) := by
    have hsub_pq :
        (∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) ≤
        ∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K,
          (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2) := by
      have h1 : ∀ b1 ∈ Finset.range (b0 + 1),
          (∑ b2 ∈ Finset.Ico b0 K,
            (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) ≤
          ∑ q ∈ Finset.range K, (16 : ℝ) / (1 + (((b0 - b1) + q : ℕ) : ℝ) ^ 2) := by
        intro b1 _
        let f : ℕ → ℝ := fun q => (16 : ℝ) / (1 + (((b0 - b1) + q : ℕ) : ℝ) ^ 2)
        have hbij : ∑ b2 ∈ Finset.Ico b0 K, f (b2 - b0) = ∑ q ∈ Finset.range (K - b0), f q := by
          refine Finset.sum_nbij (fun b2 => b2 - b0) ?_ ?_ ?_ ?_
          · intro b2 hb2; have ⟨h1, h2⟩ := Finset.mem_Ico.mp hb2; exact Finset.mem_range.mpr (by omega)
          · intro x hx y hy hxy; dsimp only at hxy
            have hx1 := (Finset.mem_Ico.mp hx).1; have hy1 := (Finset.mem_Ico.mp hy).1; omega
          · intro q hq
            refine ⟨b0 + q, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hq; omega⟩,
              by dsimp only; omega⟩
          · intro _ _; rfl
        change ∑ b2 ∈ Finset.Ico b0 K, f (b2 - b0) ≤ ∑ q ∈ Finset.range K, f q
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.sub_le K b0)) (fun _ _ _ => by dsimp only [f]; positivity)
      refine (Finset.sum_le_sum h1).trans ?_
      let g : ℕ → ℝ := fun p => ∑ q ∈ Finset.range K, (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2)
      have hbij2 : ∑ b1 ∈ Finset.range (b0 + 1), g (b0 - b1) =
          ∑ p ∈ Finset.range (b0 + 1), g p := by
        refine Finset.sum_nbij (fun b1 => b0 - b1) ?_ ?_ ?_ ?_
        · intro b1 hb1; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hb1; omega)
        · intro x hx y hy hxy; dsimp only at hxy
          have hx1 := Finset.mem_range.mp hx; have hy1 := Finset.mem_range.mp hy; omega
        · intro p hp
          refine ⟨b0 - p, Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega),
            by dsimp only; have := Finset.mem_range.mp hp; omega⟩
        · intro _ _; rfl
      change ∑ b1 ∈ Finset.range (b0 + 1), g (b0 - b1) ≤ ∑ p ∈ Finset.range K, g p
      rw [hbij2]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hb0_lt) (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    have hdiag : (∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K,
        (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2)) ≤
        ∑ m ∈ Finset.range (2 * K), ((m + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + (m : ℝ) ^ 2)) := by
      have hfib : (∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K,
          (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2)) =
          ∑ m ∈ Finset.range (2 * K),
            ∑ pq ∈ (Finset.range K ×ˢ Finset.range K).filter (fun pq => pq.1 + pq.2 = m),
              (16 : ℝ) / (1 + (m : ℝ) ^ 2) := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun pq : ℕ × ℕ => pq.1 + pq.2)
          (t := Finset.range (2 * K))]
        · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun pq hpq => ?_
          rw [(Finset.mem_filter.mp hpq).2]
        · intro pq hpq
          have ⟨h1, h2⟩ := Finset.mem_product.mp hpq
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega)
      rw [hfib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard : ((Finset.range K ×ˢ Finset.range K).filter
          (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).card ≤ m + 1 := by
        have hinj : Set.InjOn Prod.fst
            (((Finset.range K ×ˢ Finset.range K).filter (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)) : Set (ℕ × ℕ)) := by
          intro a ha b hb hfst
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          exact Prod.ext hfst (by omega)
        have hsub : ((Finset.range K ×ˢ Finset.range K).filter
            (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).image Prod.fst ⊆ Finset.range (m + 1) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨pq, hpq, rfl⟩
          have heq := (Finset.mem_filter.mp hpq).2; exact Finset.mem_range.mpr (by omega)
        calc
          ((Finset.range K ×ˢ Finset.range K).filter (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).card
            = (((Finset.range K ×ˢ Finset.range K).filter
                (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (m + 1)).card := Finset.card_le_card hsub
          _ = m + 1 := Finset.card_range (m + 1)
      exact_mod_cast hcard
    have h2K_pos : 1 ≤ 2 * K := by dsimp only [K]; omega
    have hsplit : (∑ m ∈ Finset.range (2 * K),
        ((m + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + (m : ℝ) ^ 2))) ≤
        16 + 32 * ∑ m ∈ Finset.Icc 1 (2 * K), (1 : ℝ) / (m : ℝ) := by
      have hrange : Finset.range (2 * K) = insert 0 (Finset.Ico 1 (2 * K)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      have h0 : ((0 + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + ((0 : ℕ) : ℝ) ^ 2)) = 16 := by norm_num
      rw [h0]
      have hrest : (∑ m ∈ Finset.Ico 1 (2 * K),
          ((m + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + (m : ℝ) ^ 2))) ≤
          32 * ∑ m ∈ Finset.Icc 1 (2 * K), (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]
        have hsubI : Finset.Ico 1 (2 * K) ⊆ Finset.Icc 1 (2 * K) := by
          intro m hm; simp only [Finset.mem_Ico, Finset.mem_Icc] at hm ⊢; omega
        refine (Finset.sum_le_sum fun m hm => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsubI fun _ _ _ => by positivity)
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        rw [← mul_div_assoc, mul_one_div, div_le_div_iff₀ (by positivity) hm_pos]
        push_cast; nlinarith
      linarith
    have hlog2K : Real.log ((2 * K : ℕ) : ℝ) ≤ 2 * Real.log (U + 4) := by
      have hle : ((2 * K : ℕ) : ℝ) ≤ (U + 4) ^ 2 := by
        have hfl : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le (by linarith)
        dsimp only [K]; push_cast; nlinarith
      calc
        Real.log ((2 * K : ℕ) : ℝ) ≤ Real.log ((U + 4) ^ 2) :=
          Real.log_le_log (by exact_mod_cast h2K_pos) hle
        _ = 2 * Real.log (U + 4) := by rw [Real.log_pow]; norm_num
    have hharm := harmonic_le_log (2 * K) h2K_pos
    calc
      ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)
        ≤ 16 + 32 * (1 + Real.log ((2 * K : ℕ) : ℝ)) := by linarith [hsub_pq, hdiag, hsplit, hharm]
      _ ≤ 112 * Real.log (U + 4) := by linarith
  calc
    ∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
      ≤ ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := hstep1
    _ ≤ ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          (24 * Real.log (U + 4)) ^ 2 *
            (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun b1 hb1 => Finset.sum_le_sum fun b2 hb2 =>
          mul_le_mul_of_nonneg_right (hW2 b1 hb1 b2 hb2) (by positivity)
    _ = (24 * Real.log (U + 4)) ^ 2 *
          (∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ (24 * Real.log (U + 4)) ^ 2 * (112 * Real.log (U + 4)) :=
        mul_le_mul_of_nonneg_left hgrid (by positivity)
    _ ≤ 65000 * (Real.log (U + 4)) ^ 3 := by nlinarith

-- Step 2: Exact integral identity for indicator of Ici v on [T, 2T]
private lemma integral_inv_sq_Icc_gen {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Set.Icc a b, (1 : ℝ) / t ^ 2) = 1 / a - 1 / b := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => -(1 / s)) ((1 : ℝ) / t ^ 2) t := by
    intro t ht
    have htp : 0 < t := by rw [Set.uIcc_of_le hab] at ht; linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv htp.ne'
    have h2 : HasDerivAt (fun s : ℝ => -(s⁻¹)) (-(-(t ^ 2)⁻¹)) t := h1.neg
    simpa [one_div] using h2
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 2) volume a b := by
    have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.uIcc a b) :=
      continuousOn_const.div (continuousOn_pow 2) (fun t ht => by
        rw [Set.uIcc_of_le hab] at ht; exact pow_ne_zero 2 (by linarith [ht.1]))
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_indicator_Ici_div_sq {T v c : ℝ} (hT : 0 < T) :
    (∫ t in Set.Icc T (2 * T), (Set.Ici v).indicator (fun s => c / s ^ 2) t) =
      c * max 0 (1 / max T v - 1 / (2 * T)) := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ici]
  by_cases hv : 2 * T ≤ v
  · have hsub : Set.Icc T (2 * T) ∩ Set.Ici v ⊆ {2 * T} := by
      intro t ⟨⟨_, ht2⟩, htv⟩
      exact Set.mem_singleton_iff.mpr (le_antisymm ht2 (hv.trans htv))
    have hvol0 : volume (Set.Icc T (2 * T) ∩ Set.Ici v) = 0 :=
      measure_mono_null hsub (measure_singleton _)
    rw [MeasureTheory.setIntegral_measure_zero _ hvol0]
    have hmax_le : 1 / max T v - 1 / (2 * T) ≤ 0 := by
      have h1 : 2 * T ≤ max T v := le_trans hv (le_max_right T v)
      have h2 : 1 / max T v ≤ 1 / (2 * T) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) h1
      linarith
    rw [max_eq_left hmax_le, mul_zero]
  · have hv_lt : v < 2 * T := lt_of_not_ge hv
    have hinter : Set.Icc T (2 * T) ∩ Set.Ici v = Set.Icc (max T v) (2 * T) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, max_le_iff]; tauto
    rw [hinter]
    have hmax_pos : 0 < max T v := lt_of_lt_of_le hT (le_max_left T v)
    have hmax_le2T : max T v ≤ 2 * T := max_le (by linarith) hv_lt.le
    have hrew : (fun s : ℝ => c / s ^ 2) = fun s => c * (1 / s ^ 2) := by funext s; ring
    rw [hrew, MeasureTheory.integral_const_mul, integral_inv_sq_Icc_gen hmax_pos hmax_le2T]
    have hnn : 0 ≤ 1 / max T v - 1 / (2 * T) := by
      have h2 : 1 / (2 * T) ≤ 1 / max T v :=
        div_le_div_of_nonneg_left zero_le_one hmax_pos hmax_le2T
      linarith
    rw [max_eq_right hnn]

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {t : Set ℝ} (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) t) :
    MeasureTheory.IntegrableOn (fun u => ∑ i ∈ s, f i u) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun u => ∑ i ∈ insert x s, f i u) = fun u => f x u + ∑ i ∈ s, f i u := by
      funext u; exact Finset.sum_insert hx
    rw [hfun]
    exact h1.add h2

private lemma setIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {t : Set ℝ} (hf : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) t) :
    (∫ u in t, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in t, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 : ∀ i ∈ s, MeasureTheory.IntegrableOn (f i) t :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum := integrableOn_finset_sum_aux s f h2
    have hfun : (fun u => ∑ i ∈ insert x s, f i u) = fun u => f x u + ∑ i ∈ s, f i u := by
      funext u; exact Finset.sum_insert hx
    rw [hfun, MeasureTheory.integral_add h1 hsum, ih h2, Finset.sum_insert hx]

private lemma block_integral_eq (Γ : Finset ℝ) (x T : ℝ) (hT : 0 < T) :
    let F : ℝ → ℝ := fun t =>
      let S := Γ.filter (fun y => y ≤ t)
      ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) *
        (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
    (∫ t in Set.Icc T (2 * T), F t / t ^ 2) =
      ∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) *
        (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x) *
        max 0 (1 / max T (max y z) - 1 / (2 * T)) := by
  intro F
  let c : ℝ → ℝ → ℝ := fun y z =>
    ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
  have heq : (fun t => F t / t ^ 2) = fun t =>
      ∑ y ∈ Γ, ∑ z ∈ Γ, (Set.Ici (max y z)).indicator (fun s => c y z / s ^ 2) t := by
    funext t
    dsimp only [F, c]
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ≤ t
    · rw [ite_eq_left hy, Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ≤ t
      · rw [ite_eq_left hz, Set.indicator_of_mem (Set.mem_Ici.mpr (max_le hy hz))]
      · rw [ite_eq_right hz, zero_div, Set.indicator_of_notMem (by simp [hy, hz])]
    · rw [ite_eq_right hy, zero_div]
      symm
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Set.indicator_of_notMem (by simp [hy])]
  have hint_atom : ∀ y ∈ Γ, ∀ z ∈ Γ,
      MeasureTheory.IntegrableOn
        (fun t => (Set.Ici (max y z)).indicator (fun s => c y z / s ^ 2) t)
        (Set.Icc T (2 * T)) := by
    intro y _ z _
    have hc : ContinuousOn (fun s : ℝ => c y z / s ^ 2) (Set.Icc T (2 * T)) :=
      continuousOn_const.div (continuousOn_pow 2) (fun s hs => pow_ne_zero 2 (by linarith [hs.1]))
    exact hc.integrableOn_Icc.indicator measurableSet_Ici
  rw [heq, setIntegral_finset_sum_aux Γ _ (fun y hy =>
    integrableOn_finset_sum_aux Γ _ (fun z hz => hint_atom y hy z hz))]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [setIntegral_finset_sum_aux Γ _ (fun z hz => hint_atom y hy z hz)]
  refine Finset.sum_congr rfl fun z _ => integral_indicator_Ici_div_sq hT

-- Step 3: Weight W(v) exact upper bound 0 <= W(v) <= 4 / max 1 v
private def Wfn (K : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range K,
    let T := (2 : ℝ) ^ j
    (if v ≤ T then 1 / T else 0) + max 0 (1 / max T v - 1 / (2 * T))

private lemma Wfn_nonneg (K : ℕ) (v : ℝ) : 0 ≤ Wfn K v := by
  unfold Wfn
  refine Finset.sum_nonneg fun j _ => add_nonneg ?_ (le_max_left _ _)
  split_ifs <;> positivity

private lemma Wfn_le (K : ℕ) {v : ℝ} (hv : 0 < v) : Wfn K v ≤ 4 / max 1 v := by
  by_cases hv1 : v ≤ 1
  · rw [max_eq_left hv1, div_one]
    unfold Wfn
    have hterm : ∀ j ∈ Finset.range K,
        (if v ≤ (2 : ℝ) ^ j then 1 / (2 : ℝ) ^ j else 0) +
          max 0 (1 / max ((2 : ℝ) ^ j) v - 1 / (2 * (2 : ℝ) ^ j)) ≤ 2 * (1 / 2 : ℝ) ^ j := by
      intro j _
      have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hv_le : v ≤ (2 : ℝ) ^ j := hv1.trans h2j_ge1
      rw [ite_eq_left hv_le, max_eq_left hv_le]
      have hnn : 0 ≤ 1 / (2 : ℝ) ^ j - 1 / (2 * (2 : ℝ) ^ j) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have : 1 / (2 : ℝ) ^ j - 1 / (2 * (2 : ℝ) ^ j) = 1 / (2 * (2 : ℝ) ^ j) := by
          field_simp [hpos.ne']; ring
        rw [this]; positivity
      rw [max_eq_right hnn, one_div_pow]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have h2 : 1 / (2 : ℝ) ^ j + (1 / (2 : ℝ) ^ j - 1 / (2 * (2 : ℝ) ^ j)) =
          (3 / 2) * (1 / (2 : ℝ) ^ j) := by field_simp [hpos.ne']; ring
      rw [h2]
      have : (1 / (2 : ℝ) ^ j) = ((2 : ℝ) ^ j)⁻¹ := one_div _
      linarith [show (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ by positivity]
    calc
      ∑ j ∈ Finset.range K,
          ((if v ≤ (2 : ℝ) ^ j then 1 / (2 : ℝ) ^ j else 0) +
            max 0 (1 / max ((2 : ℝ) ^ j) v - 1 / (2 * (2 : ℝ) ^ j)))
        ≤ ∑ j ∈ Finset.range K, 2 * (1 / 2 : ℝ) ^ j := Finset.sum_le_sum hterm
      _ = 2 * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := (Finset.mul_sum ..).symm
      _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le K) (by norm_num)
      _ = 4 := by norm_num
  · have hv_gt1 : 1 < v := lt_of_not_ge hv1
    rw [max_eq_right hv_gt1.le]
    let S1 := (Finset.range K).filter (fun j => v ≤ (2 : ℝ) ^ j)
    let S2 := (Finset.range K).filter (fun j => (2 : ℝ) ^ j < v ∧ v < 2 * (2 : ℝ) ^ j)
    let S3 := (Finset.range K).filter (fun j => 2 * (2 : ℝ) ^ j ≤ v)
    let f : ℕ → ℝ := fun j =>
      (if v ≤ (2 : ℝ) ^ j then 1 / (2 : ℝ) ^ j else 0) +
        max 0 (1 / max ((2 : ℝ) ^ j) v - 1 / (2 * (2 : ℝ) ^ j))
    have hsplit : Finset.range K = S1 ∪ (S2 ∪ S3) := by
      ext j; simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hj
        by_cases h1 : v ≤ (2 : ℝ) ^ j
        · exact Or.inl ⟨hj, h1⟩
        · by_cases h2 : v < 2 * (2 : ℝ) ^ j
          · exact Or.inr (Or.inl ⟨hj, lt_of_not_ge h1, h2⟩)
          · exact Or.inr (Or.inr ⟨hj, le_of_not_gt h2⟩)
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hd1 : Disjoint S1 (S2 ∪ S3) := by
      refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
      have a1 := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with h2a | h2b
      · linarith [(Finset.mem_filter.mp h2a).2.1]
      · have := (Finset.mem_filter.mp h2b).2
        linarith [show (0 : ℝ) < (2 : ℝ) ^ j by positivity]
    have hd2 : Disjoint S2 S3 := by
      refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
      linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2]
    have hS3 : ∑ j ∈ S3, f j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have h2j := (Finset.mem_filter.mp hj).2
      have hnot : ¬ (v ≤ (2 : ℝ) ^ j) := by linarith [show (0 : ℝ) < (2 : ℝ) ^ j by positivity]
      have hle : 1 / max ((2 : ℝ) ^ j) v - 1 / (2 * (2 : ℝ) ^ j) ≤ 0 := by
        rw [max_eq_right (le_of_not_ge hnot)]
        have := div_le_div_of_nonneg_left zero_le_one (by positivity) h2j
        linarith
      dsimp only [f]
      rw [ite_eq_right hnot, max_eq_left hle, add_zero]
    have hS2_card : S2.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j1 h1 j2 h2 => ?_
      have ⟨h1a, h1b⟩ := (Finset.mem_filter.mp h1).2
      have ⟨h2a, h2b⟩ := (Finset.mem_filter.mp h2).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hp : (2 : ℝ) ^ (j1 + 1) ≤ (2 : ℝ) ^ j2 :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h12)
        rw [pow_succ] at hp; linarith
      · have hp : (2 : ℝ) ^ (j2 + 1) ≤ (2 : ℝ) ^ j1 :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h21)
        rw [pow_succ] at hp; linarith
    have hS2 : ∑ j ∈ S2, f j ≤ 1 / v := by
      have hterm : ∀ j ∈ S2, f j ≤ 1 / v := by
        intro j hj
        have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        dsimp only [f]
        rw [ite_eq_right (not_le_of_gt h1), zero_add, max_eq_right h1.le]
        have hpos : (0 : ℝ) < 1 / (2 * (2 : ℝ) ^ j) := by positivity
        exact max_le (by positivity) (by linarith)
      calc
        ∑ j ∈ S2, f j ≤ ∑ _j ∈ S2, (1 / v) := Finset.sum_le_sum hterm
        _ = (S2.card : ℝ) * (1 / v) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (1 / v) := mul_le_mul_of_nonneg_right (by exact_mod_cast hS2_card) (by positivity)
        _ = 1 / v := one_mul _
    have hS1 : ∑ j ∈ S1, f j ≤ 3 / v := by
      by_cases hne : S1.Nonempty
      · let j0 := S1.min' hne
        have hj0 : v ≤ (2 : ℝ) ^ j0 := (Finset.mem_filter.mp (Finset.min'_mem S1 hne)).2
        have hterm : ∀ j ∈ S1, f j ≤ (3 / 2) * (1 / v) * (1 / 2 : ℝ) ^ (j - j0) := by
          intro j hj
          have hvj : v ≤ (2 : ℝ) ^ j := (Finset.mem_filter.mp hj).2
          have hj0_le : j0 ≤ j := Finset.min'_le S1 j hj
          dsimp only [f]
          rw [ite_eq_left hvj, max_eq_left hvj]
          have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have hnn : 0 ≤ 1 / (2 : ℝ) ^ j - 1 / (2 * (2 : ℝ) ^ j) := by
            have : 1 / (2 : ℝ) ^ j - 1 / (2 * (2 : ℝ) ^ j) = 1 / (2 * (2 : ℝ) ^ j) := by
              field_simp [h2j_pos.ne']; ring
            rw [this]; positivity
          rw [max_eq_right hnn]
          have hval : 1 / (2 : ℝ) ^ j + (1 / (2 : ℝ) ^ j - 1 / (2 * (2 : ℝ) ^ j)) =
              (3 / 2) * (1 / (2 : ℝ) ^ j) := by field_simp [h2j_pos.ne']; ring
          rw [hval]
          have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ j0 * (2 : ℝ) ^ (j - j0) := by
            rw [← pow_add, Nat.add_sub_of_le hj0_le]
          have hinv : 1 / (2 : ℝ) ^ j ≤ (1 / v) * (1 / 2 : ℝ) ^ (j - j0) := by
            rw [hpow, one_div_pow, mul_one_div, ← div_div]
            exact div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_left zero_le_one hv hj0) (by positivity)
          nlinarith
        have hinj : Set.InjOn (fun j => j - j0) (S1 : Set ℕ) := by
          intro a ha b hb hab; dsimp only at hab
          have ha' := Finset.min'_le S1 a ha; have hb' := Finset.min'_le S1 b hb; omega
        let M0 := (S1.image (fun j => j - j0)).sup id + 1
        have hsub : S1.image (fun j => j - j0) ⊆ Finset.range M0 := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
        calc
          ∑ j ∈ S1, f j ≤ ∑ j ∈ S1, ((3 / 2) * (1 / v)) * (1 / 2 : ℝ) ^ (j - j0) :=
            Finset.sum_le_sum hterm
          _ = ((3 / 2) * (1 / v)) * ∑ j ∈ S1, (1 / 2 : ℝ) ^ (j - j0) := (Finset.mul_sum ..).symm
          _ = ((3 / 2) * (1 / v)) * ∑ k ∈ S1.image (fun j => j - j0), (1 / 2 : ℝ) ^ k := by
              rw [Finset.sum_image (f := fun k => (1 / 2 : ℝ) ^ k) hinj]
          _ ≤ ((3 / 2) * (1 / v)) * ∑ k ∈ Finset.range M0, (1 / 2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
          _ ≤ ((3 / 2) * (1 / v)) * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le M0) (by positivity)
          _ = 3 / v := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    change ∑ j ∈ Finset.range K, f j ≤ 4 / v
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, hS3]
    have h4v : 3 / v + (1 / v + 0) = 4 / v := by ring
    linarith only [hS1, hS2, h4v]

-- Step 4: Dyadic sum of mult y / max 1 y
private lemma sum_mult_div_max_one_le (hRH : RiemannHypothesis) {x : ℝ} (hx : 16 ≤ x)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 (4 * x ^ 2)) Γ) :
    (∑ y ∈ Γ, (mult y : ℝ) / max 1 y) ≤ 1000 * (Real.log x) ^ 2 := by
  have hlogx_gt2 : 2 ≤ Real.log x := by
    have he := Real.exp_one_lt_d9
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by nlinarith)
  let K : ℕ := ⌊Real.logb 2 (4 * x ^ 2)⌋₊ + 1
  let blk : ℝ → ℕ := fun y => ⌊Real.logb 2 (max 1 y)⌋₊
  have hpart : Γ = (Finset.range K).biUnion (fun k => Γ.filter (fun y => blk y = k)) := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hy
      have hyle := ((hΓ y).mp hy).1.2
      have hmax_le : max 1 y ≤ 4 * x ^ 2 := max_le (by nlinarith) hyle
      have hlb : Real.logb 2 (max 1 y) ≤ Real.logb 2 (4 * x ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 y)) hmax_le
      exact ⟨blk y, Nat.lt_succ_of_le (Nat.floor_mono hlb), hy, rfl⟩
    · rintro ⟨_, _, hy, _⟩; exact hy
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint (fun k => Γ.filter (fun y => blk y = k)) := by
    intro k1 _ k2 _ hne
    refine Finset.disjoint_left.mpr fun y h1 h2 => hne ?_
    exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
  have hK_le : (K : ℝ) ≤ 7 * Real.log x := by
    have h4x2 : 4 * x ^ 2 ≤ x ^ 3 := by nlinarith
    have hlb : Real.logb 2 (4 * x ^ 2) ≤ 3 * Real.log x / Real.log 2 := by
      calc
        Real.logb 2 (4 * x ^ 2) ≤ Real.logb 2 (x ^ 3) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h4x2
        _ = Real.log (x ^ 3) / Real.log 2 := rfl
        _ = 3 * Real.log x / Real.log 2 := by rw [Real.log_pow]; ring
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have he := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.le_log_iff_exp_le zero_lt_two).mpr h1
    have hdiv : 3 * Real.log x / Real.log 2 ≤ 6 * Real.log x := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hfl : (⌊Real.logb 2 (4 * x ^ 2)⌋₊ : ℝ) ≤ Real.logb 2 (4 * x ^ 2) :=
      Nat.floor_le (Real.logb_nonneg (by norm_num) (by nlinarith))
    dsimp only [K]; push_cast; linarith
  have hblk_bound : ∀ k ∈ Finset.range K,
      (∑ y ∈ Γ.filter (fun y => blk y = k), (mult y : ℝ) / max 1 y) ≤ 100 * Real.log x := by
    intro k hk
    have h2k_le : (2 : ℝ) ^ k ≤ 4 * x ^ 2 := by
      have hk' : (k : ℝ) ≤ Real.logb 2 (4 * x ^ 2) :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans
          (Nat.floor_le (Real.logb_nonneg (by norm_num) (by nlinarith)))
      have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hk'
      rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
    let Tk : ℝ := max 4 ((2 : ℝ) ^ (k + 1))
    have hTk3 : 3 ≤ Tk := le_trans (by norm_num) (le_max_left 4 _)
    obtain ⟨ΓT, hΓT, _⟩ := full_and_count_of_RH hRH hTk3
    have hsub : Γ.filter (fun y => blk y = k) ⊆ ΓT := by
      intro y hy
      have ⟨hyΓ, hbk⟩ := Finset.mem_filter.mp hy
      have ⟨⟨hy0, _⟩, hmp⟩ := (hΓ y).mp hyΓ
      have hlt : Real.logb 2 (max 1 y) < (k : ℝ) + 1 := by
        rw [← hbk]; exact Nat.lt_floor_add_one _
      have hmax_lt : max 1 y < (2 : ℝ) ^ (k + 1) := by
        have h1 := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hlt
        rw [Real.rpow_logb (by norm_num) (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 y)),
            show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h1
        exact h1
      have hyle : y ≤ Tk := (le_max_right 1 y).trans (hmax_lt.le.trans (le_max_right 4 _))
      exact (hΓT y).mpr ⟨⟨hy0, hyle⟩, hmp⟩
    have hge_2k : ∀ y ∈ Γ.filter (fun y => blk y = k), (2 : ℝ) ^ k ≤ max 1 y := by
      intro y hy
      have hbk := (Finset.mem_filter.mp hy).2
      have hge : (k : ℝ) ≤ Real.logb 2 (max 1 y) := by
        rw [← hbk]; exact Nat.floor_le (Real.logb_nonneg (by norm_num) (le_max_left 1 y))
      have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hge
      rwa [Real.rpow_natCast,
           Real.rpow_logb (by norm_num) (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 y))] at h1
    have hsum_le : (∑ y ∈ Γ.filter (fun y => blk y = k), (mult y : ℝ) / max 1 y) ≤
        ((∑ y ∈ ΓT, mult y : ℕ) : ℝ) / (2 : ℝ) ^ k := by
      calc
        ∑ y ∈ Γ.filter (fun y => blk y = k), (mult y : ℝ) / max 1 y
          ≤ ∑ y ∈ Γ.filter (fun y => blk y = k), (mult y : ℝ) / (2 : ℝ) ^ k :=
            Finset.sum_le_sum fun y hy =>
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (hge_2k y hy)
        _ = ((∑ y ∈ Γ.filter (fun y => blk y = k), mult y : ℕ) : ℝ) / (2 : ℝ) ^ k := by
            rw [← Finset.sum_div]; push_cast; rfl
        _ ≤ ((∑ y ∈ ΓT, mult y : ℕ) : ℝ) / (2 : ℝ) ^ k :=
            div_le_div_of_nonneg_right (by exact_mod_cast Finset.sum_le_sum_of_subset hsub) (by positivity)
    have htot := total_mult_bound hRH hTk3 hΓT
    have hTk_le : Tk ≤ 8 * x ^ 2 := by
      apply max_le (by nlinarith)
      rw [pow_succ]; linarith
    have hlogTk : Real.log (Tk + 3) ≤ 3 * Real.log x := by
      calc
        Real.log (Tk + 3) ≤ Real.log (x ^ 3) := by
          apply Real.log_le_log (by linarith); nlinarith
        _ = 3 * Real.log x := by rw [Real.log_pow]; ring
    have hTk_div : Tk / (2 : ℝ) ^ k ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      apply max_le
      · have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith
      · rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
    calc
      ∑ y ∈ Γ.filter (fun y => blk y = k), (mult y : ℝ) / max 1 y
        ≤ (6 * Tk * Real.log (Tk + 3)) / (2 : ℝ) ^ k :=
          hsum_le.trans (div_le_div_of_nonneg_right htot (by positivity))
      _ = 6 * (Tk / (2 : ℝ) ^ k) * Real.log (Tk + 3) := by ring
      _ ≤ 6 * 4 * (3 * Real.log x) := by
          have hlog_nn : 0 ≤ Real.log (Tk + 3) := Real.log_nonneg (by linarith)
          nlinarith
      _ ≤ 100 * Real.log x := by linarith
  calc
    ∑ y ∈ Γ, (mult y : ℝ) / max 1 y
      = ∑ k ∈ Finset.range K, ∑ y ∈ Γ.filter (fun y => blk y = k), (mult y : ℝ) / max 1 y := by
        conv_lhs => rw [hpart]; exact Finset.sum_biUnion hdisj
    _ ≤ ∑ _k ∈ Finset.range K, 100 * Real.log x := Finset.sum_le_sum hblk_bound
    _ = (K : ℝ) * (100 * Real.log x) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (7 * Real.log x) * (100 * Real.log x) := mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ ≤ 1000 * (Real.log x) ^ 2 := by nlinarith

-- Step 5: Wrapper for D02dV2 (for Part 2 of Q11)
private def F_finsum (x T : ℝ) : ℝ :=
  ∑ᶠ y : ℝ, if 0 < y ∧ y ≤ T then
    (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ T then
      ((mult y * mult z : ℕ) : ℝ) * 4 / (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x)
    else 0)
  else 0

private lemma F_finsum_eq_finset {x U t : ℝ} {Γ : Finset ℝ}
    (hΓ : full (Set.Ioc 0 U) Γ) (ht : t ≤ U) :
    F_finsum x t =
      ∑ y ∈ Γ.filter (fun y => y ≤ t), ∑ z ∈ Γ.filter (fun z => z ≤ t),
        ((mult y * mult z : ℕ) : ℝ) * 4 / (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x) := by
  let S := Γ.filter (fun y => y ≤ t)
  have hS : full (Set.Ioc 0 t) S := by
    intro y; rw [Finset.mem_filter, hΓ y]; simp only [Set.mem_Ioc]
    exact ⟨fun ⟨⟨⟨h0, _⟩, hm⟩, hle⟩ => ⟨⟨h0, hle⟩, hm⟩,
      fun ⟨⟨h0, hle⟩, hm⟩ => ⟨⟨⟨h0, hle.trans ht⟩, hm⟩, hle⟩⟩
  unfold F_finsum
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [ite_eq_left (show 0 < y ∧ y ≤ t from ((hS y).mp hy).1)]
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · exact Finset.sum_congr rfl fun z hz => ite_eq_left (show 0 < z ∧ z ≤ t from ((hS z).mp hz).1)
    · intro z hz
      change (if 0 < z ∧ z ≤ t then _ else 0) ≠ 0 at hz
      by_cases hm : mult z = 0
      · simp [hm] at hz
      by_cases hc : 0 < z ∧ z ≤ t
      · exact (hS z).mpr ⟨hc, Nat.pos_of_ne_zero hm⟩
      · simp [hc] at hz
  · intro y hy
    rw [Function.mem_support] at hy
    by_cases hm : mult y = 0
    · simp [hm] at hy
    by_cases hc : 0 < y ∧ y ≤ t
    · exact (hS y).mpr ⟨hc, Nat.pos_of_ne_zero hm⟩
    · simp [hc] at hy

private lemma F_finsum_le_sq_total (hRH : RiemannHypothesis) {x U t : ℝ}
    (hU : 3 ≤ U) (ht : t ≤ U) :
    F_finsum x t ≤ (6 * U * Real.log (U + 3)) ^ 2 := by
  obtain ⟨Γ, hΓ, _⟩ := full_and_count_of_RH hRH hU
  rw [F_finsum_eq_finset hΓ ht]
  let S := Γ.filter (fun y => y ≤ t)
  have hle1 : (∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) * 4 /
      (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x)) ≤
      ((∑ y ∈ S, mult y : ℕ) : ℝ) ^ 2 := by
    calc
      ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) * 4 /
          (4 + (y - z) ^ 2) * Real.cos ((y - z) * Real.log x)
        ≤ ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
          have hker : 4 / (4 + (y - z) ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (y - z)]
          rw [mul_div_assoc]
          calc
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
              ≤ ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * 1 :=
                mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
            _ = ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := mul_one _
            _ ≤ ((mult y * mult z : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hker (by positivity)
            _ = ((mult y * mult z : ℕ) : ℝ) := mul_one _
      _ = ((∑ y ∈ S, mult y : ℕ) : ℝ) ^ 2 := by
          rw [sq]; push_cast; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
  have hsub : ((∑ y ∈ S, mult y : ℕ) : ℝ) ≤ ((∑ y ∈ Γ, mult y : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact hle1.trans (pow_le_pow_left₀ (by positivity) (hsub.trans (total_mult_bound hRH hU hΓ)) 2)

private def levelsFn (x : ℝ) : Finset ℕ :=
  Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)

private def AFn (x : ℝ) : ℝ := ∑ m ∈ levelsFn x,
  (F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m +
    ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F_finsum x t / t ^ 2)

private lemma d02d_clean (hRH : RiemannHypothesis) :
    (∀ x : ℝ, 2 ≤ x → ∀ m ∈ levelsFn x,
      IntervalIntegrable (fun t => F_finsum x t / t ^ 2)
        MeasureTheory.volume ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) ∧
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n - 1) *
        ∑ m ∈ Finset.Icc 1 (N - n), (ArithmeticFunction.vonMangoldt m - 1)| ≤
      Cd * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
        ∑ r ∈ (Finset.range N).filter (fun r => 2 ≤ (N : ℝ) / (2 : ℝ) ^ r),
          ((N : ℝ) / (2 : ℝ) ^ r) *
            (AFn ((N : ℝ) / (2 : ℝ) ^ r) + AFn (2 * ((N : ℝ) / (2 : ℝ) ^ r)))) := by
  obtain ⟨_, hInt, Cd, hCd, hD⟩ := Conjectures.TriangleLogSaving.D02dV2 hRH
  exact ⟨hInt, Cd, hCd, hD⟩

private lemma dyadic_small_sum_le (N : ℕ) (X : ℝ) (hX : 0 ≤ X) :
    (∑ r ∈ (Finset.range N).filter (fun r => 2 ≤ (N : ℝ) / (2 : ℝ) ^ r ∧ (N : ℝ) / (2 : ℝ) ^ r < X),
      (N : ℝ) / (2 : ℝ) ^ r) ≤ 2 * X := by
  let S := (Finset.range N).filter (fun r => 2 ≤ (N : ℝ) / (2 : ℝ) ^ r ∧ (N : ℝ) / (2 : ℝ) ^ r < X)
  by_cases hne : S.Nonempty
  · let r0 := S.min' hne
    have hr0_lt : (N : ℝ) / (2 : ℝ) ^ r0 < X := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2.2
    have hterm : ∀ r ∈ S, (N : ℝ) / (2 : ℝ) ^ r ≤ X * (1 / 2 : ℝ) ^ (r - r0) := by
      intro r hr
      have hr0_le : r0 ≤ r := Finset.min'_le S r hr
      have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ r0 * (2 : ℝ) ^ (r - r0) := by
        rw [← pow_add, Nat.add_sub_of_le hr0_le]
      rw [hpow, ← div_div, div_eq_mul_one_div, one_div_pow]
      exact mul_le_mul_of_nonneg_right hr0_lt.le (by positivity)
    have hinj : Set.InjOn (fun r => r - r0) (S : Set ℕ) := by
      intro a ha b hb hab; dsimp only at hab
      have ha' := Finset.min'_le S a ha; have hb' := Finset.min'_le S b hb; omega
    let K := (S.image (fun r => r - r0)).sup id + 1
    have hsub : S.image (fun r => r - r0) ⊆ Finset.range K := fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    calc
      ∑ r ∈ S, (N : ℝ) / (2 : ℝ) ^ r
        ≤ ∑ r ∈ S, X * (1 / 2 : ℝ) ^ (r - r0) := Finset.sum_le_sum hterm
      _ = X * ∑ r ∈ S, (1 / 2 : ℝ) ^ (r - r0) := (Finset.mul_sum ..).symm
      _ = X * ∑ k ∈ S.image (fun r => r - r0), (1 / 2 : ℝ) ^ k := by
          rw [Finset.sum_image (f := fun k => (1 / 2 : ℝ) ^ k) hinj]
      _ ≤ X * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) hX
      _ ≤ X * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le K) hX
      _ = 2 * X := by ring
  · change ∑ r ∈ S, (N : ℝ) / (2 : ℝ) ^ r ≤ 2 * X
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    linarith


-- Helper lemmas for Q11 Regions 2, 3, 4 and Parts 1 & 2
private def blkFn (y : ℝ) : ℕ := ⌊Real.logb 2 (max 1 y)⌋₊

private def termFn (K : ℕ) (L y z : ℝ) : ℝ :=
  (mult y : ℝ) * (mult z : ℝ) * Wfn K (max y z) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L)

private lemma log_ge_two {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x := by
  have he := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (by nlinarith [Real.exp_pos 1])

private lemma blkFn_upper {y : ℝ} {k : ℕ} (h : blkFn y = k) : max 1 y < (2 : ℝ) ^ (k + 1) := by
  have hlt : Real.logb 2 (max 1 y) < (k : ℝ) + 1 := by rw [← h]; exact Nat.lt_floor_add_one _
  have h1 := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hlt
  rw [Real.rpow_logb (by norm_num) (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 y)),
      show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h1
  exact h1

private lemma blkFn_lower {y : ℝ} {k : ℕ} (h : blkFn y = k) : (2 : ℝ) ^ k ≤ max 1 y := by
  have hge : (k : ℝ) ≤ Real.logb 2 (max 1 y) := by
    rw [← h]; exact Nat.floor_le (Real.logb_nonneg (by norm_num) (le_max_left 1 y))
  have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hge
  rwa [Real.rpow_natCast,
       Real.rpow_logb (by norm_num) (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 y))] at h1

private lemma termFn_ub {K : ℕ} {L y z : ℝ} (hy : 0 < y) :
    termFn K L y z ≤ (mult y : ℝ) * (mult z : ℝ) * (4 / max 1 (max y z)) * (4 / (4 + (y - z) ^ 2)) := by
  have hmax_pos : 0 < max y z := lt_of_lt_of_le hy (le_max_left y z)
  have hW_nn := Wfn_nonneg K (max y z)
  have hW_le := Wfn_le K hmax_pos
  unfold termFn
  have hcos : (mult y : ℝ) * (mult z : ℝ) * Wfn K (max y z) * (4 / (4 + (y - z) ^ 2)) *
      Real.cos ((y - z) * L) ≤
      (mult y : ℝ) * (mult z : ℝ) * Wfn K (max y z) * (4 / (4 + (y - z) ^ 2)) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one ((y - z) * L)) (by positivity)
  refine hcos.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hW_le (show 0 ≤ (mult y : ℝ) * (mult z : ℝ) by positivity)
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

private lemma q11_region2 (hRH : RiemannHypothesis) {C1 : ℝ} (hC1 : 0 < C1)
    (hP : ∀ T : ℝ, 20 ≤ T → ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ ∧ ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
      (∑ y ∈ Γ, ∑ z ∈ Γ, if |y - z| ≤ D then (mult y : ℝ) * mult z else 0) ≤
        C1 * (1 + D * Real.log T) * (∑ y ∈ Γ, (mult y : ℝ)))
    {x : ℝ} (hx : 16 ≤ x) {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 (4 * x ^ 2)) Γ) :
    let K : ℕ := ⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1
    let L : ℝ := Real.log x
    (∑ y ∈ Γ, ∑ z ∈ Γ, if |y - z| ≤ 1 / L then termFn K L y z else 0) ≤
      (22000 * C1 + 15000000) * L ^ 2 := by
  intro K L
  have hL_gt2 : 2 ≤ L := log_ge_two hx
  have hdrop : (∑ y ∈ Γ, ∑ z ∈ Γ, if |y - z| ≤ 1 / L then termFn K L y z else 0) ≤
      ∑ y ∈ Γ, ∑ z ∈ Γ, if |y - z| ≤ 1 / L then
        (mult y : ℝ) * (mult z : ℝ) * (4 / max 1 (max y z)) else 0 := by
    refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z _ => ?_
    by_cases hs : |y - z| ≤ 1 / L
    · rw [ite_eq_left hs, ite_eq_left hs]
      have hker : 4 / (4 + (y - z) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (y - z)]
      have hub := termFn_ub (K := K) (L := L) (z := z) ((hΓ y).mp hy).1.1
      have hmul := mul_le_mul_of_nonneg_left hker
        (show 0 ≤ (mult y : ℝ) * (mult z : ℝ) * (4 / max 1 (max y z)) by positivity)
      linarith [hub, hmul]
    · rw [ite_eq_right hs, ite_eq_right hs]
  let Kb : ℕ := ⌊Real.logb 2 (4 * x ^ 2)⌋₊ + 1
  have hKb_le : (Kb : ℝ) ≤ 7 * L := by
    have h4x2 : 4 * x ^ 2 ≤ x ^ 3 := by nlinarith
    have hlb : Real.logb 2 (4 * x ^ 2) ≤ 3 * L / Real.log 2 := by
      calc
        Real.logb 2 (4 * x ^ 2) ≤ Real.logb 2 (x ^ 3) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h4x2
        _ = Real.log (x ^ 3) / Real.log 2 := rfl
        _ = 3 * L / Real.log 2 := by rw [Real.log_pow]; ring
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.le_log_iff_exp_le zero_lt_two).mpr h1
    have hdiv : 3 * L / Real.log 2 ≤ 6 * L := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hfl : (⌊Real.logb 2 (4 * x ^ 2)⌋₊ : ℝ) ≤ Real.logb 2 (4 * x ^ 2) :=
      Nat.floor_le (Real.logb_nonneg (by norm_num) (by nlinarith))
    dsimp only [Kb]; push_cast; linarith
  have hfib : (∑ y ∈ Γ, ∑ z ∈ Γ, if |y - z| ≤ 1 / L then
      (mult y : ℝ) * (mult z : ℝ) * (4 / max 1 (max y z)) else 0) =
      ∑ k ∈ Finset.range Kb, ∑ p ∈ (Γ ×ˢ Γ).filter (fun p => blkFn (max p.1 p.2) = k),
        if |p.1 - p.2| ≤ 1 / L then (mult p.1 : ℝ) * (mult p.2 : ℝ) * (4 / max 1 (max p.1 p.2)) else 0 := by
    rw [← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℝ × ℝ => blkFn (max p.1 p.2)) (t := Finset.range Kb)]
    intro p hp
    have ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hmle : max 1 (max p.1 p.2) ≤ 4 * x ^ 2 := max_le (by nlinarith)
      (max_le ((hΓ p.1).mp hp1).1.2 ((hΓ p.2).mp hp2).1.2)
    have hlb : Real.logb 2 (max 1 (max p.1 p.2)) ≤ Real.logb 2 (4 * x ^ 2) :=
      Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmle
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hlb))
  have hper_k : ∀ k ∈ Finset.range Kb,
      (∑ p ∈ (Γ ×ˢ Γ).filter (fun p => blkFn (max p.1 p.2) = k),
        if |p.1 - p.2| ≤ 1 / L then (mult p.1 : ℝ) * (mult p.2 : ℝ) * (4 / max 1 (max p.1 p.2)) else 0) ≤
      if k < 5 then 3000000 else 3000 * C1 * L := by
    intro k hk
    by_cases hk5 : k < 5
    · rw [ite_eq_left hk5]
      obtain ⟨Γ32, hΓ32, _⟩ := full_and_count_of_RH hRH (T := 32) (by norm_num)
      have hsub : (Γ ×ˢ Γ).filter (fun p => blkFn (max p.1 p.2) = k) ⊆ Γ32 ×ˢ Γ32 := by
        intro p hp
        have ⟨hpG, hbk⟩ := Finset.mem_filter.mp hp
        have ⟨hp1, hp2⟩ := Finset.mem_product.mp hpG
        have ⟨⟨h10, _⟩, h1m⟩ := (hΓ p.1).mp hp1
        have ⟨⟨h20, _⟩, h2m⟩ := (hΓ p.2).mp hp2
        have hmax_lt := blkFn_upper hbk
        have hk32 : (2 : ℝ) ^ (k + 1) ≤ 32 :=
          (pow_le_pow_right₀ (by norm_num) (by omega : k + 1 ≤ 5)).trans_eq (by norm_num)
        have h1le : p.1 ≤ 32 := (le_max_left p.1 p.2).trans ((le_max_right 1 _).trans (hmax_lt.le.trans hk32))
        have h2le : p.2 ≤ 32 := (le_max_right p.1 p.2).trans ((le_max_right 1 _).trans (hmax_lt.le.trans hk32))
        exact Finset.mem_product.mpr ⟨(hΓ32 p.1).mpr ⟨⟨h10, h1le⟩, h1m⟩, (hΓ32 p.2).mpr ⟨⟨h20, h2le⟩, h2m⟩⟩
      have htot32 := total_mult_bound hRH (by norm_num : (3 : ℝ) ≤ 32) hΓ32
      have hlog35 : Real.log (32 + 3 : ℝ) ≤ 4 := by
        have h2 : (7 : ℝ) ≤ Real.exp 2 := by
          have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_one_gt_d9]
        have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by nlinarith)
      have hN32 : ((∑ y ∈ Γ32, mult y : ℕ) : ℝ) ≤ 800 := by nlinarith
      have hterm_le : ∀ p ∈ (Γ ×ˢ Γ).filter (fun p => blkFn (max p.1 p.2) = k),
          (if |p.1 - p.2| ≤ 1 / L then (mult p.1 : ℝ) * (mult p.2 : ℝ) * (4 / max 1 (max p.1 p.2)) else 0) ≤
          4 * ((mult p.1 : ℝ) * (mult p.2 : ℝ)) := by
        intro p _; split_ifs
        · have h1 : 4 / max 1 (max p.1 p.2) ≤ 4 :=
            (div_le_div_of_nonneg_left (by norm_num) zero_lt_one (le_max_left _ _)).trans_eq (div_one 4)
          nlinarith [show 0 ≤ (mult p.1 : ℝ) * (mult p.2 : ℝ) by positivity]
        · positivity
      calc
        ∑ p ∈ (Γ ×ˢ Γ).filter (fun p => blkFn (max p.1 p.2) = k),
            (if |p.1 - p.2| ≤ 1 / L then (mult p.1 : ℝ) * (mult p.2 : ℝ) * (4 / max 1 (max p.1 p.2)) else 0)
          ≤ ∑ p ∈ Γ32 ×ˢ Γ32, 4 * ((mult p.1 : ℝ) * (mult p.2 : ℝ)) :=
            (Finset.sum_le_sum hterm_le).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
        _ = 4 * ((∑ y ∈ Γ32, mult y : ℕ) : ℝ) ^ 2 := by
            rw [Finset.sum_product]
            simp_rw [← Finset.mul_sum]
            rw [sq]; push_cast; congr 1
            rw [Finset.sum_mul]
        _ ≤ 4 * 800 ^ 2 := by nlinarith [show 0 ≤ ((∑ y ∈ Γ32, mult y : ℕ) : ℝ) by positivity]
        _ ≤ 3000000 := by norm_num
    · rw [ite_eq_right hk5]
      let Tk : ℝ := (2 : ℝ) ^ (k + 1)
      have hTk20 : 20 ≤ Tk := by
        have : (2 : ℝ) ^ (6 : ℕ) ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        dsimp only [Tk]; norm_num at this; linarith
      obtain ⟨ΓT, hΓT, hPbound⟩ := hP Tk hTk20
      have hsub : (Γ ×ˢ Γ).filter (fun p => blkFn (max p.1 p.2) = k) ⊆ ΓT ×ˢ ΓT := by
        intro p hp
        have ⟨hpG, hbk⟩ := Finset.mem_filter.mp hp
        have ⟨hp1, hp2⟩ := Finset.mem_product.mp hpG
        have ⟨⟨h10, _⟩, h1m⟩ := (hΓ p.1).mp hp1
        have ⟨⟨h20, _⟩, h2m⟩ := (hΓ p.2).mp hp2
        have hmax_lt : max 1 (max p.1 p.2) < Tk := blkFn_upper hbk
        have h1le : p.1 ≤ Tk := (le_max_left p.1 p.2).trans ((le_max_right 1 _).trans hmax_lt.le)
        have h2le : p.2 ≤ Tk := (le_max_right p.1 p.2).trans ((le_max_right 1 _).trans hmax_lt.le)
        exact Finset.mem_product.mpr ⟨(hΓT p.1).mpr ⟨⟨h10, h1le⟩, h1m⟩, (hΓT p.2).mpr ⟨⟨h20, h2le⟩, h2m⟩⟩
      have hterm_le : ∀ p ∈ (Γ ×ˢ Γ).filter (fun p => blkFn (max p.1 p.2) = k),
          (if |p.1 - p.2| ≤ 1 / L then (mult p.1 : ℝ) * (mult p.2 : ℝ) * (4 / max 1 (max p.1 p.2)) else 0) ≤
          (8 / Tk) * (if |p.1 - p.2| ≤ 1 / L then (mult p.1 : ℝ) * (mult p.2 : ℝ) else 0) := by
        intro p hp
        have hge : (2 : ℝ) ^ k ≤ max 1 (max p.1 p.2) := blkFn_lower (Finset.mem_filter.mp hp).2
        have hdiv : 4 / max 1 (max p.1 p.2) ≤ 8 / Tk := by
          have hTkeq : Tk = 2 * (2 : ℝ) ^ k := by dsimp only [Tk]; rw [pow_succ]; ring
          rw [hTkeq]
          have h1 : 4 / max 1 (max p.1 p.2) ≤ 4 / (2 : ℝ) ^ k :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hge
          have h2 : 4 / (2 : ℝ) ^ k = 8 / (2 * (2 : ℝ) ^ k) := by
            have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            field_simp [hp.ne']; ring
          linarith
        split_ifs
        · nlinarith [show 0 ≤ (mult p.1 : ℝ) * (mult p.2 : ℝ) by positivity]
        · simp
      have hD_le2 : 1 / L ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hPb := hPbound (1 / L) (by positivity) hD_le2
      have hTk_le8 : Tk ≤ 8 * x ^ 2 := by
        have hk' : (k : ℝ) ≤ Real.logb 2 (4 * x ^ 2) :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans
            (Nat.floor_le (Real.logb_nonneg (by norm_num) (by nlinarith)))
        have h2k : (2 : ℝ) ^ k ≤ 4 * x ^ 2 := by
          have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hk'
          rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
        dsimp only [Tk]; rw [pow_succ]; linarith
      have hlogTk : Real.log (Tk + 3) ≤ 3 * L := by
        calc
          Real.log (Tk + 3) ≤ Real.log (x ^ 3) := by apply Real.log_le_log (by linarith); nlinarith
          _ = 3 * L := by rw [Real.log_pow]; ring
      have hlogTk0 : Real.log Tk ≤ 3 * L := (Real.log_le_log (by linarith) (by linarith)).trans hlogTk
      have hfac : 1 + (1 / L) * Real.log Tk ≤ 4 := by
        have h1 := mul_le_mul_of_nonneg_left hlogTk0 (by positivity : (0 : ℝ) ≤ 1 / L)
        have h2 : (1 / L) * (3 * L) = 3 := by field_simp [show L ≠ 0 by linarith]
        linarith
      have htotT := total_mult_bound hRH (by linarith : 3 ≤ Tk) hΓT
      have hNT : (∑ y ∈ ΓT, (mult y : ℝ)) ≤ 18 * Tk * L := by
        have hcast : (∑ y ∈ ΓT, (mult y : ℝ)) = ((∑ y ∈ ΓT, mult y : ℕ) : ℝ) := by push_cast; rfl
        rw [hcast]; nlinarith
      calc
        ∑ p ∈ (Γ ×ˢ Γ).filter (fun p => blkFn (max p.1 p.2) = k),
            (if |p.1 - p.2| ≤ 1 / L then (mult p.1 : ℝ) * (mult p.2 : ℝ) * (4 / max 1 (max p.1 p.2)) else 0)
          ≤ ∑ p ∈ ΓT ×ˢ ΓT, (8 / Tk) * (if |p.1 - p.2| ≤ 1 / L then (mult p.1 : ℝ) * (mult p.2 : ℝ) else 0) :=
            (Finset.sum_le_sum hterm_le).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity)
        _ = (8 / Tk) * ∑ y ∈ ΓT, ∑ z ∈ ΓT, if |y - z| ≤ 1 / L then (mult y : ℝ) * (mult z : ℝ) else 0 := by
            rw [Finset.sum_product]; simp_rw [← Finset.mul_sum]
        _ ≤ (8 / Tk) * (C1 * (1 + (1 / L) * Real.log Tk) * (∑ y ∈ ΓT, (mult y : ℝ))) :=
            mul_le_mul_of_nonneg_left hPb (by positivity)
        _ ≤ (8 / Tk) * (C1 * 4 * (18 * Tk * L)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h1 : C1 * (1 + (1 / L) * Real.log Tk) ≤ C1 * 4 := by nlinarith
            exact mul_le_mul h1 hNT (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
        _ = 576 * C1 * L := by field_simp [show Tk ≠ 0 by linarith]; ring
        _ ≤ 3000 * C1 * L := by nlinarith
  have h3000_nn : 0 ≤ 3000 * C1 * L := by positivity
  calc
    (∑ y ∈ Γ, ∑ z ∈ Γ, if |y - z| ≤ 1 / L then termFn K L y z else 0)
      ≤ ∑ k ∈ Finset.range Kb, ∑ p ∈ (Γ ×ˢ Γ).filter (fun p => blkFn (max p.1 p.2) = k),
          if |p.1 - p.2| ≤ 1 / L then (mult p.1 : ℝ) * (mult p.2 : ℝ) * (4 / max 1 (max p.1 p.2)) else 0 :=
        hdrop.trans_eq hfib
    _ ≤ ∑ k ∈ Finset.range Kb, (if k < 5 then (3000000 : ℝ) else 3000 * C1 * L) := Finset.sum_le_sum hper_k
    _ ≤ ∑ k ∈ Finset.range Kb, ((if k < 5 then (3000000 : ℝ) else 0) + 3000 * C1 * L) :=
        Finset.sum_le_sum fun k _ => by split_ifs <;> linarith only [h3000_nn]
    _ = (∑ k ∈ Finset.range Kb, if k < 5 then (3000000 : ℝ) else 0) + (Kb : ℝ) * (3000 * C1 * L) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 15000000 + (7 * L) * (3000 * C1 * L) := by
        have h5 : (∑ k ∈ Finset.range Kb, if k < 5 then (3000000 : ℝ) else 0) ≤ 15000000 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hsub5 : (Finset.range Kb).filter (fun k => k < 5) ⊆ Finset.range 5 :=
            fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          have hcard5 : (((Finset.range Kb).filter (fun k => k < 5)).card : ℝ) ≤ 5 := by
            exact_mod_cast (Finset.card_le_card hsub5).trans_eq (Finset.card_range 5)
          linarith only [hcard5]
        have hKb_mul := mul_le_mul_of_nonneg_right hKb_le h3000_nn
        linarith only [h5, hKb_mul]
    _ ≤ (22000 * C1 + 15000000) * L ^ 2 := by
        have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_gt2]
        nlinarith only [hL2, hC1, hL_gt2]

private lemma q11_region3 (hRH : RiemannHypothesis) {x : ℝ} (hx : 16 ≤ x)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 (4 * x ^ 2)) Γ) :
    let K : ℕ := ⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1
    let L : ℝ := Real.log x
    (∑ y ∈ Γ, ∑ z ∈ Γ, if L < |y - z| then termFn K L y z else 0) ≤ 30000000 * L ^ 2 := by
  intro K L
  have hL_gt2 : 2 ≤ L := log_ge_two hx
  let g3 : ℝ → ℝ → ℝ := fun y z =>
    (mult y : ℝ) * (mult z : ℝ) * (4 / max 1 y) * (4 / (4 + (y - z) ^ 2))
  have hsym : (∑ y ∈ Γ, ∑ z ∈ Γ, if L < |y - z| then termFn K L y z else 0) ≤
      2 * ∑ y ∈ Γ, ∑ z ∈ Γ, if L < y - z then g3 y z else 0 := by
    have hpt : ∀ y ∈ Γ, ∀ z ∈ Γ,
        (if L < |y - z| then termFn K L y z else 0) ≤
          (if L < y - z then g3 y z else 0) + (if L < z - y then g3 z y else 0) := by
      intro y hy z _
      have hterm_ub := termFn_ub (K := K) (L := L) (z := z) ((hΓ y).mp hy).1.1
      by_cases hgt : L < |y - z|
      · rw [ite_eq_left hgt]
        rcases lt_abs.mp hgt with hpos | hneg
        · have hnot : ¬ (L < z - y) := by linarith only [hpos, hL_gt2]
          rw [ite_eq_left hpos, ite_eq_right hnot, add_zero]
          rwa [max_eq_left (by linarith only [hpos, hL_gt2] : z ≤ y)] at hterm_ub
        · have hpos' : L < z - y := by linarith only [hneg]
          have hnot : ¬ (L < y - z) := by linarith only [hpos', hL_gt2]
          rw [ite_eq_right hnot, ite_eq_left hpos', zero_add]
          rw [max_eq_right (by linarith only [hpos', hL_gt2] : y ≤ z)] at hterm_ub
          have hgeq : (mult y : ℝ) * (mult z : ℝ) * (4 / max 1 z) * (4 / (4 + (y - z) ^ 2)) = g3 z y := by
            dsimp only [g3]; rw [show (y - z) ^ 2 = (z - y) ^ 2 by ring]; ring
          linarith only [hterm_ub, hgeq]
      · rw [ite_eq_right hgt]
        have h1 : 0 ≤ if L < y - z then g3 y z else 0 := by dsimp only [g3]; split_ifs <;> positivity
        have h2 : 0 ≤ if L < z - y then g3 z y else 0 := by dsimp only [g3]; split_ifs <;> positivity
        linarith only [h1, h2]
    calc
      (∑ y ∈ Γ, ∑ z ∈ Γ, if L < |y - z| then termFn K L y z else 0)
        ≤ ∑ y ∈ Γ, ∑ z ∈ Γ, ((if L < y - z then g3 y z else 0) + (if L < z - y then g3 z y else 0)) :=
          Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => hpt y hy z hz
      _ = (∑ y ∈ Γ, ∑ z ∈ Γ, if L < y - z then g3 y z else 0) +
          (∑ y ∈ Γ, ∑ z ∈ Γ, if L < z - y then g3 z y else 0) := by simp_rw [Finset.sum_add_distrib]
      _ = 2 * ∑ y ∈ Γ, ∑ z ∈ Γ, if L < y - z then g3 y z else 0 := by
          have hswap : (∑ y ∈ Γ, ∑ z ∈ Γ, if L < z - y then g3 z y else 0) =
              ∑ y ∈ Γ, ∑ z ∈ Γ, if L < y - z then g3 y z else 0 := by rw [Finset.sum_comm]
          rw [hswap]; ring
  let a : ℕ := ⌊L⌋₊
  have ha2 : 2 ≤ a := Nat.le_floor (by exact_mod_cast hL_gt2)
  have hinv_a : 1 / ((a - 1 : ℕ) : ℝ) ≤ 3 / L := by
    have hlt : L < (a : ℝ) + 1 := Nat.lt_floor_add_one L
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := Nat.cast_sub (by omega)
    have ha2r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
    rw [div_le_div_iff₀ ha1_pos (by linarith only [hL_gt2]), hcast]
    linarith only [hlt, ha2r]
  have hlog4x2 : Real.log (4 * x ^ 2 + 4) ≤ 3 * L := by
    calc
      Real.log (4 * x ^ 2 + 4) ≤ Real.log (x ^ 3) := by apply Real.log_le_log (by positivity); nlinarith only [hx]
      _ = 3 * L := by rw [Real.log_pow]; ring
  have hinner : ∀ y ∈ Γ, (∑ z ∈ Γ, if L < y - z then g3 y z else 0) ≤ 13824 * ((mult y : ℝ) / max 1 y) := by
    intro y hy
    let b1 : ℕ := ⌊y⌋₊
    have hy_pos : 0 < y := ((hΓ y).mp hy).1.1
    have hy_leU : y ≤ 4 * x ^ 2 := ((hΓ y).mp hy).1.2
    have hsub : Γ.filter (fun z => L < y - z) ⊆
        (Finset.Icc a b1).biUnion (fun m => Γ.filter (fun z => ⌊z⌋₊ = b1 - m)) := by
      intro z hz
      have ⟨hzΓ, hgt⟩ := Finset.mem_filter.mp hz
      have hz_pos : 0 < z := ((hΓ z).mp hzΓ).1.1
      have hb2_le : ⌊z⌋₊ ≤ b1 := Nat.floor_mono (by linarith only [hgt, hL_gt2])
      have hy_lt : y < (b1 : ℝ) + 1 := Nat.lt_floor_add_one y
      have hz_ge : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz_pos.le
      have ha_leL : (a : ℝ) ≤ L := Nat.floor_le (by linarith only [hL_gt2])
      have hdiff_lt : (a : ℝ) < ((b1 - ⌊z⌋₊ + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hb2_le, Nat.cast_one]; linarith only [ha_leL, hgt, hy_lt, hz_ge]
      have ha_le_m : a ≤ b1 - ⌊z⌋₊ := by have := Nat.cast_lt.mp hdiff_lt; omega
      exact Finset.mem_biUnion.mpr ⟨b1 - ⌊z⌋₊, Finset.mem_Icc.mpr ⟨ha_le_m, Nat.sub_le b1 ⌊z⌋₊⟩,
        Finset.mem_filter.mpr ⟨hzΓ, by omega⟩⟩
    have hdisj : (Finset.Icc a b1 : Set ℕ).PairwiseDisjoint (fun m => Γ.filter (fun z => ⌊z⌋₊ = b1 - m)) := by
      intro m1 hm1 m2 hm2 hne
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => hne ?_
      have h1 := (Finset.mem_filter.mp hz1).2; have h2 := (Finset.mem_filter.mp hz2).2
      have hm1_le := (Finset.mem_Icc.mp hm1).2; have hm2_le := (Finset.mem_Icc.mp hm2).2; omega
    have hbin : ∀ m ∈ Finset.Icc a b1,
        (∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b1 - m), (mult z : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
        (24 * Real.log (4 * x ^ 2 + 4)) * (16 / (1 + (m : ℝ) ^ 2)) := by
      intro m hm
      have hm_le : m ≤ b1 := (Finset.mem_Icc.mp hm).2
      have hpt_z : ∀ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b1 - m),
          (mult z : ℝ) * (4 / (4 + (y - z) ^ 2)) ≤ (mult z : ℝ) * (16 / (1 + (m : ℝ) ^ 2)) := by
        intro z hz
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply kernel_bin_le
        have hz_lt : z < ((b1 - m : ℕ) : ℝ) + 1 := by rw [← (Finset.mem_filter.mp hz).2]; exact Nat.lt_floor_add_one z
        have hy_ge : (b1 : ℝ) ≤ y := Nat.floor_le hy_pos.le
        rw [Nat.cast_sub hm_le] at hz_lt
        exact (show (m : ℝ) - 1 ≤ y - z by linarith only [hy_ge, hz_lt]).trans (le_abs_self _)
      have hbm_le : ((b1 - m : ℕ) : ℝ) ≤ 4 * x ^ 2 :=
        ((Nat.cast_le.mpr (Nat.sub_le b1 m)).trans (Nat.floor_le hy_pos.le)).trans hy_leU
      have hcnt := bin_mult_bound hRH (by nlinarith only [hx] : 3 ≤ 4 * x ^ 2) hΓ (b1 - m) hbm_le
      calc
        ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b1 - m), (mult z : ℝ) * (4 / (4 + (y - z) ^ 2))
          ≤ ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b1 - m), (mult z : ℝ) * (16 / (1 + (m : ℝ) ^ 2)) := Finset.sum_le_sum hpt_z
        _ = ((∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b1 - m), mult z : ℕ) : ℝ) * (16 / (1 + (m : ℝ) ^ 2)) := by
            rw [← Finset.sum_mul]; push_cast; rfl
        _ ≤ (24 * Real.log (4 * x ^ 2 + 4)) * (16 / (1 + (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcnt (by positivity)
    have hsum_z : (∑ z ∈ Γ.filter (fun z => L < y - z), (mult z : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤ 3456 := by
      calc
        ∑ z ∈ Γ.filter (fun z => L < y - z), (mult z : ℝ) * (4 / (4 + (y - z) ^ 2))
          ≤ ∑ z ∈ (Finset.Icc a b1).biUnion (fun m => Γ.filter (fun z => ⌊z⌋₊ = b1 - m)),
              (mult z : ℝ) * (4 / (4 + (y - z) ^ 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ m ∈ Finset.Icc a b1, ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b1 - m),
              (mult z : ℝ) * (4 / (4 + (y - z) ^ 2)) := Finset.sum_biUnion hdisj
        _ ≤ ∑ m ∈ Finset.Icc a b1, (24 * Real.log (4 * x ^ 2 + 4)) * (16 / (1 + (m : ℝ) ^ 2)) := Finset.sum_le_sum hbin
        _ = (384 * Real.log (4 * x ^ 2 + 4)) * ∑ m ∈ Finset.Icc a b1, (1 : ℝ) / (1 + (m : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ (384 * Real.log (4 * x ^ 2 + 4)) * (1 / ((a - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (tail_inv_one_add_sq_le ha2)
              (mul_nonneg (by norm_num) (Real.log_nonneg (by nlinarith only [hx])))
        _ ≤ (384 * (3 * L)) * (3 / L) :=
            mul_le_mul (by linarith only [hlog4x2]) hinv_a (by positivity) (by positivity)
        _ = 3456 := by field_simp [show L ≠ 0 by linarith only [hL_gt2]]; ring
    have hfac : (∑ z ∈ Γ, if L < y - z then g3 y z else 0) =
        (4 * ((mult y : ℝ) / max 1 y)) *
          ∑ z ∈ Γ.filter (fun z => L < y - z), (mult z : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by dsimp only [g3]; ring
    rw [hfac]
    linarith only [mul_le_mul_of_nonneg_left hsum_z (show 0 ≤ 4 * ((mult y : ℝ) / max 1 y) by positivity)]
  have hdyad := sum_mult_div_max_one_le hRH hx hΓ
  calc
    (∑ y ∈ Γ, ∑ z ∈ Γ, if L < |y - z| then termFn K L y z else 0)
      ≤ 2 * ∑ y ∈ Γ, ∑ z ∈ Γ, if L < y - z then g3 y z else 0 := hsym
    _ ≤ 2 * ∑ y ∈ Γ, 13824 * ((mult y : ℝ) / max 1 y) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by norm_num)
    _ = 27648 * ∑ y ∈ Γ, (mult y : ℝ) / max 1 y := by rw [← Finset.mul_sum]; ring
    _ ≤ 27648 * (1000 * L ^ 2) := mul_le_mul_of_nonneg_left hdyad (by norm_num)
    _ ≤ 30000000 * L ^ 2 := by nlinarith only [hL_gt2]

private lemma q11_region4 (hRH : RiemannHypothesis) {x : ℝ} (hx : 16 ≤ x)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 (4 * x ^ 2)) Γ) :
    let K : ℕ := ⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1
    let L : ℝ := Real.log x
    (∑ y ∈ Γ, ∑ z ∈ Γ,
      if blkFn y ≠ blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then termFn K L y z else 0) ≤
      210000000 * L ^ 2 := by
  intro K L
  have hL_gt2 : 2 ≤ L := log_ge_two hx
  let g4 : ℝ → ℝ → ℝ := fun y z =>
    (mult y : ℝ) * (mult z : ℝ) * (4 / max 1 y) * (4 / (4 + (y - z) ^ 2))
  have hsym4 : (∑ y ∈ Γ, ∑ z ∈ Γ,
      if blkFn y ≠ blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then termFn K L y z else 0) ≤
      2 * ∑ y ∈ Γ, ∑ z ∈ Γ, if blkFn z < blkFn y then g4 y z else 0 := by
    have hpt : ∀ y ∈ Γ, ∀ z ∈ Γ,
        (if blkFn y ≠ blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then termFn K L y z else 0) ≤
          (if blkFn z < blkFn y then g4 y z else 0) + (if blkFn y < blkFn z then g4 z y else 0) := by
      intro y hy z _
      have hterm_ub := termFn_ub (K := K) (L := L) (z := z) ((hΓ y).mp hy).1.1
      by_cases hpc : blkFn y ≠ blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L
      · rw [ite_eq_left hpc]
        rcases lt_or_gt_of_ne hpc.1 with hlt | hgt
        · rw [ite_eq_right (not_lt_of_ge hlt.le), ite_eq_left hlt, zero_add]
          have hle : y ≤ z := by
            by_contra hcon
            have hbl : blkFn z ≤ blkFn y := Nat.floor_mono
              (Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 z))
                (max_le_max_left 1 (le_of_not_ge hcon)))
            omega
          rw [max_eq_right hle] at hterm_ub
          have hgeq : (mult y : ℝ) * (mult z : ℝ) * (4 / max 1 z) * (4 / (4 + (y - z) ^ 2)) = g4 z y := by
            dsimp only [g4]; rw [show (y - z) ^ 2 = (z - y) ^ 2 by ring]; ring
          linarith only [hterm_ub, hgeq]
        · rw [ite_eq_left hgt, ite_eq_right (not_lt_of_ge hgt.le), add_zero]
          have hle : z ≤ y := by
            by_contra hcon
            have hbl : blkFn y ≤ blkFn z := Nat.floor_mono
              (Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 y))
                (max_le_max_left 1 (le_of_not_ge hcon)))
            omega
          rwa [max_eq_left hle] at hterm_ub
      · rw [ite_eq_right hpc]
        have h1 : 0 ≤ if blkFn z < blkFn y then g4 y z else 0 := by dsimp only [g4]; split_ifs <;> positivity
        have h2 : 0 ≤ if blkFn y < blkFn z then g4 z y else 0 := by dsimp only [g4]; split_ifs <;> positivity
        linarith only [h1, h2]
    calc
      (∑ y ∈ Γ, ∑ z ∈ Γ,
          if blkFn y ≠ blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then termFn K L y z else 0)
        ≤ ∑ y ∈ Γ, ∑ z ∈ Γ, ((if blkFn z < blkFn y then g4 y z else 0) + (if blkFn y < blkFn z then g4 z y else 0)) :=
          Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => hpt y hy z hz
      _ = (∑ y ∈ Γ, ∑ z ∈ Γ, if blkFn z < blkFn y then g4 y z else 0) +
          (∑ y ∈ Γ, ∑ z ∈ Γ, if blkFn y < blkFn z then g4 z y else 0) := by simp_rw [Finset.sum_add_distrib]
      _ = 2 * ∑ y ∈ Γ, ∑ z ∈ Γ, if blkFn z < blkFn y then g4 y z else 0 := by
          have hswap : (∑ y ∈ Γ, ∑ z ∈ Γ, if blkFn y < blkFn z then g4 z y else 0) =
              ∑ y ∈ Γ, ∑ z ∈ Γ, if blkFn z < blkFn y then g4 y z else 0 := by rw [Finset.sum_comm]
          rw [hswap]; ring
  let Kb : ℕ := ⌊Real.logb 2 (4 * x ^ 2)⌋₊ + 1
  have hfib4 : (∑ y ∈ Γ, ∑ z ∈ Γ, if blkFn z < blkFn y then g4 y z else 0) =
      ∑ k ∈ Finset.Ico 1 Kb, ∑ y ∈ Γ.filter (fun y => blkFn y = k), ∑ z ∈ Γ.filter (fun z => blkFn z < k), g4 y z := by
    have hpart4 : Γ.filter (fun y => 1 ≤ blkFn y) =
        (Finset.Ico 1 Kb).biUnion (fun k => Γ.filter (fun y => blkFn y = k)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico]
      constructor
      · rintro ⟨hy, h1⟩
        have hmle : max 1 y ≤ 4 * x ^ 2 := max_le (by nlinarith only [hx]) ((hΓ y).mp hy).1.2
        have hlb : Real.logb 2 (max 1 y) ≤ Real.logb 2 (4 * x ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 y)) hmle
        exact ⟨blkFn y, ⟨h1, Nat.lt_succ_of_le (Nat.floor_mono hlb)⟩, hy, rfl⟩
      · rintro ⟨k, ⟨h1, _⟩, hy, rfl⟩; exact ⟨hy, h1⟩
    have hdisj4 : (Finset.Ico 1 Kb : Set ℕ).PairwiseDisjoint (fun k => Γ.filter (fun y => blkFn y = k)) := by
      intro k1 _ k2 _ hne
      refine Finset.disjoint_left.mpr fun y h1 h2 => hne ?_
      exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
    have hzero0 : (∑ y ∈ Γ, ∑ z ∈ Γ, if blkFn z < blkFn y then g4 y z else 0) =
        ∑ y ∈ Γ.filter (fun y => 1 ≤ blkFn y), ∑ z ∈ Γ, if blkFn z < blkFn y then g4 y z else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
      have h0 : blkFn y = 0 := by
        have : ¬ (1 ≤ blkFn y) := fun h => hnot (Finset.mem_filter.mpr ⟨hy, h⟩); omega
      refine Finset.sum_eq_zero fun z _ => ite_eq_right (by omega)
    rw [hzero0, hpart4, Finset.sum_biUnion hdisj4]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.mp hy).2, Finset.sum_filter]
  have hperk4 : ∀ k ∈ Finset.Ico 1 Kb,
      (∑ y ∈ Γ.filter (fun y => blkFn y = k), ∑ z ∈ Γ.filter (fun z => blkFn z < k), g4 y z) ≤
        260000 * ((Real.log (2 * (2 : ℝ) ^ k + 4)) ^ 3 / (2 : ℝ) ^ k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    let U : ℝ := 2 * (2 : ℝ) ^ k
    have hU3 : 3 ≤ U := by
      have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk1
      dsimp only [U]; norm_num at this; linarith only [this]
    have ht1_le : (2 : ℝ) ^ k ≤ U := by dsimp only [U]; linarith only [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
    obtain ⟨ΓU, hΓU, _⟩ := full_and_count_of_RH hRH hU3
    let S1 := Γ.filter (fun z => blkFn z < k)
    let S2 := Γ.filter (fun y => blkFn y = k)
    have hS1 : ∀ z ∈ S1, z ∈ ΓU ∧ z ≤ (2 : ℝ) ^ k := by
      intro z hz
      have ⟨hzΓ, hlt⟩ := Finset.mem_filter.mp hz
      have ⟨⟨hz0, _⟩, hzm⟩ := (hΓ z).mp hzΓ
      have hlb : Real.logb 2 (max 1 z) < (k : ℝ) := by
        have hfl : Real.logb 2 (max 1 z) < (blkFn z : ℝ) + 1 := Nat.lt_floor_add_one _
        have hle : (blkFn z : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        linarith only [hfl, hle]
      have hmax_lt : max 1 z < (2 : ℝ) ^ k := by
        have h1 := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) hlb
        rwa [Real.rpow_natCast,
             Real.rpow_logb (by norm_num) (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 z))] at h1
      have hz_le : z ≤ (2 : ℝ) ^ k := (le_max_right 1 z).trans hmax_lt.le
      exact ⟨(hΓU z).mpr ⟨⟨hz0, hz_le.trans ht1_le⟩, hzm⟩, hz_le⟩
    have hS2 : ∀ y ∈ S2, y ∈ ΓU ∧ (2 : ℝ) ^ k ≤ y := by
      intro y hy
      have ⟨hyΓ, hbk⟩ := Finset.mem_filter.mp hy
      have ⟨⟨hy0, _⟩, hym⟩ := (hΓ y).mp hyΓ
      have hmax_ge : (2 : ℝ) ^ k ≤ max 1 y := blkFn_lower hbk
      have h2k_gt1 : (1 : ℝ) < (2 : ℝ) ^ k := by
        have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk1
        norm_num at this; linarith only [this]
      have hy_ge : (2 : ℝ) ^ k ≤ y := by
        rcases le_total 1 y with h1y | hy1
        · rwa [max_eq_right h1y] at hmax_ge
        · rw [max_eq_left hy1] at hmax_ge; linarith only [hmax_ge, h2k_gt1]
      have hmax_lt : max 1 y < U := by
        have h1 := blkFn_upper hbk; rw [pow_succ] at h1; dsimp only [U]; linarith only [h1]
      have hy_leU : y ≤ U := (le_max_right 1 y).trans hmax_lt.le
      exact ⟨(hΓU y).mpr ⟨⟨hy0, hy_leU⟩, hym⟩, hy_ge⟩
    have hcross := cross_sum_bound hRH hU3 ht1_le hΓU hS1 hS2
    have hpt4 : ∀ y ∈ S2, ∀ z ∈ S1,
        g4 y z ≤ (4 / (2 : ℝ) ^ k) * (((mult z * mult y : ℕ) : ℝ) * (4 / (4 + (z - y) ^ 2))) := by
      intro y hy z _
      have hdiv : 4 / max 1 y ≤ 4 / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) ((hS2 y hy).2.trans (le_max_right 1 y))
      dsimp only [g4]
      rw [show (y - z) ^ 2 = (z - y) ^ 2 by ring, Nat.cast_mul]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv (show 0 ≤ (mult y : ℝ) * (mult z : ℝ) by positivity))
        (show 0 ≤ 4 / (4 + (z - y) ^ 2) by positivity)
      have heq1 : (mult y : ℝ) * (mult z : ℝ) * (4 / (2 : ℝ) ^ k) * (4 / (4 + (z - y) ^ 2)) =
          (4 / (2 : ℝ) ^ k) * ((mult z : ℝ) * (mult y : ℝ) * (4 / (4 + (z - y) ^ 2))) := by ring
      linarith only [hmul, heq1]
    calc
      ∑ y ∈ S2, ∑ z ∈ S1, g4 y z
        ≤ ∑ y ∈ S2, ∑ z ∈ S1, (4 / (2 : ℝ) ^ k) * (((mult z * mult y : ℕ) : ℝ) * (4 / (4 + (z - y) ^ 2))) :=
          Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => hpt4 y hy z hz
      _ = (4 / (2 : ℝ) ^ k) * ∑ z ∈ S1, ∑ y ∈ S2, ((mult z * mult y : ℕ) : ℝ) * (4 / (4 + (z - y) ^ 2)) := by
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ ≤ (4 / (2 : ℝ) ^ k) * (65000 * (Real.log (U + 4)) ^ 3) := mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = 260000 * ((Real.log (2 * (2 : ℝ) ^ k + 4)) ^ 3 / (2 : ℝ) ^ k) := by dsimp only [U]; ring
  calc
    (∑ y ∈ Γ, ∑ z ∈ Γ, if blkFn y ≠ blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then termFn K L y z else 0)
      ≤ 2 * ∑ y ∈ Γ, ∑ z ∈ Γ, if blkFn z < blkFn y then g4 y z else 0 := hsym4
    _ = 2 * ∑ k ∈ Finset.Ico 1 Kb, ∑ y ∈ Γ.filter (fun y => blkFn y = k),
          ∑ z ∈ Γ.filter (fun z => blkFn z < k), g4 y z := by rw [hfib4]
    _ ≤ 2 * ∑ k ∈ Finset.Ico 1 Kb, 260000 * ((Real.log (2 * (2 : ℝ) ^ k + 4)) ^ 3 / (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hperk4) (by norm_num)
    _ = 520000 * ∑ k ∈ Finset.Ico 1 Kb, (Real.log (2 * (2 : ℝ) ^ k + 4)) ^ 3 / (2 : ℝ) ^ k := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 520000 * 400 := mul_le_mul_of_nonneg_left (log_cube_div_two_pow_sum_le _) (by norm_num)
    _ ≤ 210000000 * L ^ 2 := by nlinarith only [hL_gt2]

private lemma q11_part1 (hRH : RiemannHypothesis) {C1 C2 : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2)
    (hP : ∀ T : ℝ, 20 ≤ T → ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ ∧ ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
      (∑ y ∈ Γ, ∑ z ∈ Γ, if |y - z| ≤ D then (mult y : ℝ) * mult z else 0) ≤
        C1 * (1 + D * Real.log T) * (∑ y ∈ Γ, (mult y : ℝ)))
    (hM : ∀ x : ℝ, 16 ≤ x → ∃ Γ : Finset ℝ, full (Set.Ioc 0 (4 * x ^ 2)) Γ ∧
      let K := ⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1
      let L := Real.log x
      (∑ y ∈ Γ, ∑ z ∈ Γ,
        if blkFn y = blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then termFn K L y z else 0) ≤ C2 * L ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x → ∀ Γ : Finset ℝ, full (Set.Ioc 0 (4 * x ^ 2)) Γ →
      let F : ℝ → ℝ := fun t =>
        let S := Γ.filter (fun y => y ≤ t)
        ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
      let M := (Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)).filter (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2)
      (∑ m ∈ M, (F ((2 : ℝ) ^ m) / (2 : ℝ) ^ m + ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2)) ≤
        C * (Real.log x) ^ 2 := by
  let Ctot : ℝ := C2 + 22000 * C1 + 500000000
  refine ⟨Ctot, by positivity, fun x hx Γ hΓ => ?_⟩
  dsimp only
  let L : ℝ := Real.log x
  let K : ℕ := ⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1
  let M := (Finset.range K).filter (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2)
  have hM_eq : M = Finset.range K := by
    refine Finset.filter_true_of_mem fun m hm => ?_
    have hm' : (m : ℝ) ≤ Real.logb 2 (2 * x ^ 2) :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans
        (Nat.floor_le (Real.logb_nonneg (by norm_num) (by nlinarith)))
    have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hm'
    rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
  have hL_gt2 : 2 ≤ L := log_ge_two hx
  have hlhs_eq :
      (∑ m ∈ M,
        ((∑ y ∈ Γ.filter (fun y => y ≤ (2 : ℝ) ^ m), ∑ z ∈ Γ.filter (fun z => z ≤ (2 : ℝ) ^ m),
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L)) / (2 : ℝ) ^ m +
          ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
            (∑ y ∈ Γ.filter (fun y => y ≤ t), ∑ z ∈ Γ.filter (fun z => z ≤ t),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L)) / t ^ 2)) =
      ∑ y ∈ Γ, ∑ z ∈ Γ, termFn K L y z := by
    rw [hM_eq]
    have hper_m : ∀ m ∈ Finset.range K,
        ((∑ y ∈ Γ.filter (fun y => y ≤ (2 : ℝ) ^ m), ∑ z ∈ Γ.filter (fun z => z ≤ (2 : ℝ) ^ m),
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L)) / (2 : ℝ) ^ m +
          ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
            (∑ y ∈ Γ.filter (fun y => y ≤ t), ∑ z ∈ Γ.filter (fun z => z ≤ t),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L)) / t ^ 2) =
        ∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L) *
          ((if max y z ≤ (2 : ℝ) ^ m then 1 / (2 : ℝ) ^ m else 0) +
            max 0 (1 / max ((2 : ℝ) ^ m) (max y z) - 1 / (2 * (2 : ℝ) ^ m))) := by
      intro m _
      rw [show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by rw [pow_succ]; ring,
          block_integral_eq Γ x ((2 : ℝ) ^ m) (by positivity)]
      have hF_rew : (∑ y ∈ Γ.filter (fun y => y ≤ (2 : ℝ) ^ m), ∑ z ∈ Γ.filter (fun z => z ≤ (2 : ℝ) ^ m),
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L)) / (2 : ℝ) ^ m =
          ∑ y ∈ Γ, ∑ z ∈ Γ, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L) *
            (if max y z ≤ (2 : ℝ) ^ m then 1 / (2 : ℝ) ^ m else 0) := by
        rw [Finset.sum_filter, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ≤ (2 : ℝ) ^ m
        · rw [ite_eq_left hy, Finset.sum_filter, Finset.sum_div]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : z ≤ (2 : ℝ) ^ m
          · rw [ite_eq_left hz, ite_eq_left (max_le hy hz)]; ring
          · rw [ite_eq_right hz, zero_div, ite_eq_right (by simp [hy, hz]), mul_zero]
        · rw [ite_eq_right hy, zero_div]; symm
          refine Finset.sum_eq_zero fun z _ => by rw [ite_eq_right (by simp [hy]), mul_zero]
      rw [hF_rew, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [Finset.sum_congr rfl hper_m, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum]; unfold termFn Wfn; push_cast; ring
  rw [hlhs_eq]
  have hsplit_pt : ∀ y z : ℝ, termFn K L y z =
      (if blkFn y = blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then termFn K L y z else 0) +
      (if |y - z| ≤ 1 / L then termFn K L y z else 0) +
      (if L < |y - z| then termFn K L y z else 0) +
      (if blkFn y ≠ blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then termFn K L y z else 0) := by
    intro y z
    by_cases h1 : |y - z| ≤ 1 / L
    · have hnot1 : ¬ (1 / L < |y - z|) := not_lt_of_ge h1
      have hnotL : ¬ (L < |y - z|) := by
        have h1L : 1 / L ≤ L := by rw [div_le_iff₀ (by linarith only [hL_gt2])]; nlinarith only [hL_gt2]
        exact not_lt_of_ge (h1.trans h1L)
      rw [ite_eq_right (fun h => hnot1 h.2.1), ite_eq_left h1, ite_eq_right hnotL,
          ite_eq_right (fun h => hnot1 h.2.1)]; ring
    · have hgt : 1 / L < |y - z| := lt_of_not_ge h1
      by_cases h2 : |y - z| ≤ L
      · have hnotL : ¬ (L < |y - z|) := not_lt_of_ge h2
        by_cases hb : blkFn y = blkFn z
        · rw [ite_eq_left ⟨hb, hgt, h2⟩, ite_eq_right h1, ite_eq_right hnotL,
              ite_eq_right (fun h => h.1 hb)]; ring
        · rw [ite_eq_right (fun h => hb h.1), ite_eq_right h1, ite_eq_right hnotL,
              ite_eq_left ⟨hb, hgt, h2⟩]; ring
      · have hgtL : L < |y - z| := lt_of_not_ge h2
        rw [ite_eq_right (fun h => h2 h.2.2), ite_eq_right h1, ite_eq_left hgtL,
            ite_eq_right (fun h => h2 h.2.2)]; ring
  have h4sum : (∑ y ∈ Γ, ∑ z ∈ Γ, termFn K L y z) =
      (∑ y ∈ Γ, ∑ z ∈ Γ, if blkFn y = blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then termFn K L y z else 0) +
      (∑ y ∈ Γ, ∑ z ∈ Γ, if |y - z| ≤ 1 / L then termFn K L y z else 0) +
      (∑ y ∈ Γ, ∑ z ∈ Γ, if L < |y - z| then termFn K L y z else 0) +
      (∑ y ∈ Γ, ∑ z ∈ Γ, if blkFn y ≠ blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then termFn K L y z else 0) := by
    calc
      ∑ y ∈ Γ, ∑ z ∈ Γ, termFn K L y z
        = ∑ y ∈ Γ, ∑ z ∈ Γ,
            ((if blkFn y = blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then termFn K L y z else 0) +
             (if |y - z| ≤ 1 / L then termFn K L y z else 0) +
             (if L < |y - z| then termFn K L y z else 0) +
             (if blkFn y ≠ blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then termFn K L y z else 0)) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => hsplit_pt y z
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  rw [h4sum]
  have hR1 : (∑ y ∈ Γ, ∑ z ∈ Γ,
      if blkFn y = blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then termFn K L y z else 0) ≤ C2 * L ^ 2 := by
    obtain ⟨Γ', hΓ', hbound⟩ := hM x hx
    rw [full_eq_of_full hΓ hΓ']
    exact hbound
  have hR2 := q11_region2 hRH hC1 hP hx hΓ
  have hR3 := q11_region3 hRH hx hΓ
  have hR4 := q11_region4 hRH hx hΓ
  have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
  have hsum4 : C2 * L ^ 2 + (22000 * C1 + 15000000) * L ^ 2 + 30000000 * L ^ 2 + 210000000 * L ^ 2 ≤
      Ctot * L ^ 2 := by dsimp only [Ctot]; nlinarith only [hL2_nn]
  linarith only [hR1, hR2, hR3, hR4, hsum4]

private lemma q11_part2 (hRH : RiemannHypothesis) {C0 : ℝ} (hC0 : 0 < C0)
    (hP1 : ∀ x : ℝ, 16 ≤ x → ∀ Γ : Finset ℝ, full (Set.Ioc 0 (4 * x ^ 2)) Γ →
      let F : ℝ → ℝ := fun t =>
        let S := Γ.filter (fun y => y ≤ t)
        ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
      let M := (Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)).filter (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2)
      (∑ m ∈ M, (F ((2 : ℝ) ^ m) / (2 : ℝ) ^ m + ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2)) ≤
        C0 * (Real.log x) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
        (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)| ≤
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨hIntD02, Cd, hCd, hD02⟩ := d02d_clean hRH
  have hA_large : ∀ x : ℝ, 16 ≤ x → AFn x ≤ C0 * (Real.log x) ^ 2 := by
    intro x hx
    obtain ⟨Γ, hΓ, _⟩ := full_and_count_of_RH hRH (T := 4 * x ^ 2) (by nlinarith only [hx])
    have hb := hP1 x hx Γ hΓ
    dsimp only at hb
    have hM_eq : (Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)).filter
        (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2) = levelsFn x := by
      unfold levelsFn
      refine Finset.filter_true_of_mem fun m hm => ?_
      have hm' : (m : ℝ) ≤ Real.logb 2 (2 * x ^ 2) :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans
          (Nat.floor_le (Real.logb_nonneg (by norm_num) (by nlinarith only [hx])))
      have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hm'
      rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
    rw [hM_eq] at hb
    have heq : AFn x = ∑ m ∈ levelsFn x,
        ((∑ y ∈ Γ.filter (fun y => y ≤ (2 : ℝ) ^ m), ∑ z ∈ Γ.filter (fun z => z ≤ (2 : ℝ) ^ m),
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) / (2 : ℝ) ^ m +
          ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
            (∑ y ∈ Γ.filter (fun y => y ≤ t), ∑ z ∈ Γ.filter (fun z => z ≤ t),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) / t ^ 2) := by
      unfold AFn
      refine Finset.sum_congr rfl fun m hm => ?_
      have h2m_le : (2 : ℝ) ^ m ≤ 2 * x ^ 2 := by
        have hm' : (m : ℝ) ≤ Real.logb 2 (2 * x ^ 2) :=
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans
            (Nat.floor_le (Real.logb_nonneg (by norm_num) (by nlinarith only [hx])))
        have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hm'
        rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
      have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ 4 * x ^ 2 := by rw [pow_succ]; linarith only [h2m_le]
      have hFeq : ∀ t : ℝ, t ≤ 4 * x ^ 2 →
          F_finsum x t = ∑ y ∈ Γ.filter (fun y => y ≤ t), ∑ z ∈ Γ.filter (fun z => z ≤ t),
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x) := by
        intro t ht
        rw [F_finsum_eq_finset hΓ ht]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
      have h1 : F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m =
          (∑ y ∈ Γ.filter (fun y => y ≤ (2 : ℝ) ^ m), ∑ z ∈ Γ.filter (fun z => z ≤ (2 : ℝ) ^ m),
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) / (2 : ℝ) ^ m := by
        rw [hFeq ((2 : ℝ) ^ m) (by linarith only [h2m_le, show 0 ≤ x ^ 2 by positivity])]
      have h2 : (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F_finsum x t / t ^ 2) =
          ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
            (∑ y ∈ Γ.filter (fun y => y ≤ t), ∑ z ∈ Γ.filter (fun z => z ≤ t),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) / t ^ 2 := by
        have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; linarith only [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
        rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        rw [hFeq t (ht.2.trans h2m1_le)]
      rw [h1, h2]
    rw [heq]; exact hb
  let U0 : ℝ := 4 * (32 : ℝ) ^ 2
  have hU0 : 3 ≤ U0 := by dsimp only [U0]; norm_num
  let M0 : ℝ := (6 * U0 * Real.log (U0 + 3)) ^ 2
  have hM0_nn : 0 ≤ M0 := sq_nonneg _
  let K0 : ℕ := ⌊Real.logb 2 (2 * (32 : ℝ) ^ 2)⌋₊ + 1
  let B0 : ℝ := 2 * (K0 : ℝ) * M0
  have hB0_nn : 0 ≤ B0 := by positivity
  have hA_small : ∀ x : ℝ, 2 ≤ x → x ≤ 32 → AFn x ≤ B0 := by
    intro x hx2 hx32
    have hsub_lev : levelsFn x ⊆ Finset.range K0 := by
      unfold levelsFn
      refine Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono ?_) 1)
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith only [hx2, hx32])
    have hterm_le : ∀ m ∈ levelsFn x,
        F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m +
          (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F_finsum x t / t ^ 2) ≤ 2 * M0 := by
      intro m hm
      have hm' : (m : ℝ) ≤ Real.logb 2 (2 * x ^ 2) :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans
          (Nat.floor_le (Real.logb_nonneg (by norm_num) (by nlinarith only [hx2])))
      have h2m_le : (2 : ℝ) ^ m ≤ 2 * x ^ 2 := by
        have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hm'
        rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
      have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ U0 := by rw [pow_succ]; dsimp only [U0]; nlinarith only [h2m_le, hx2, hx32]
      have h2m_le2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; linarith only [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hF1 : F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m ≤ M0 :=
        (div_le_div_of_nonneg_right (F_finsum_le_sq_total hRH (x := x) hU0 (h2m_le2.trans h2m1_le))
          (by positivity)).trans (div_le_self hM0_nn h2m_ge1)
      have hF2 : (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F_finsum x t / t ^ 2) ≤ M0 := by
        have hpt : ∀ t ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F_finsum x t / t ^ 2 ≤ M0 * (1 / t ^ 2) := by
          intro t ht; rw [mul_one_div]
          exact div_le_div_of_nonneg_right (F_finsum_le_sq_total hRH (x := x) hU0 (ht.2.trans h2m1_le)) (sq_nonneg t)
        have hint_rhs : IntervalIntegrable (fun t : ℝ => M0 * (1 / t ^ 2)) MeasureTheory.volume
            ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) := by
          have hc : ContinuousOn (fun t : ℝ => M0 * (1 / t ^ 2)) (Set.uIcc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
            continuousOn_const.mul (continuousOn_const.div (continuousOn_pow 2) (fun t ht => by
              rw [Set.uIcc_of_le h2m_le2] at ht; exact pow_ne_zero 2 (by linarith only [ht.1, h2m_ge1])))
          exact hc.intervalIntegrable
        have hmono := intervalIntegral.integral_mono_on h2m_le2 (hIntD02 x hx2 m hm) hint_rhs hpt
        have hint_val : (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), (1 : ℝ) / t ^ 2) = 1 / (2 * (2 : ℝ) ^ m) := by
          rw [intervalIntegral.integral_of_le h2m_le2, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
              integral_inv_sq_Icc_gen (by positivity) h2m_le2, show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by rw [pow_succ]; ring]
          have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          field_simp [hp.ne']; ring
        rw [intervalIntegral.integral_const_mul, hint_val] at hmono
        have hhalf : 1 / (2 * (2 : ℝ) ^ m) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [h2m_ge1]
        linarith only [hmono, mul_le_mul_of_nonneg_left hhalf hM0_nn]
      linarith only [hF1, hF2]
    calc
      AFn x ≤ ∑ _m ∈ levelsFn x, (2 * M0) := Finset.sum_le_sum hterm_le
      _ = ((levelsFn x).card : ℝ) * (2 * M0) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K0 : ℝ) * (2 * M0) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_le_card hsub_lev).trans_eq (Finset.card_range K0)
      _ = B0 := by dsimp only [B0]; ring
  refine ⟨Cd * (1 + 16 * C0 + 128 * B0), by positivity, fun N hN2 => ?_⟩
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith only [hsq, Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le zero_lt_two).mpr h1
  have hlogN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := hlog2.trans (Real.log_le_log zero_lt_two hN2r)
  have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) hNr_pos.ne']
    linarith only [Real.log_le_log zero_lt_two hN2r]
  have hS_eq : (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
      (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)) =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n - 1) *
        ∑ m ∈ Finset.Icc 1 (N - n), (ArithmeticFunction.vonMangoldt m - 1) :=
    Finset.sum_congr rfl fun n _ => (Finset.mul_sum ..).symm
  rw [hS_eq]
  let Xr : ℕ → ℝ := fun r => (N : ℝ) / (2 : ℝ) ^ r
  let Rall := (Finset.range N).filter (fun r => 2 ≤ Xr r)
  let Rbig := Rall.filter (fun r => 16 ≤ Xr r)
  let Rsm := Rall.filter (fun r => ¬ (16 ≤ Xr r))
  have hsum_big : (∑ r ∈ Rbig, Xr r * (AFn (Xr r) + AFn (2 * Xr r))) ≤
      16 * C0 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have hterm : ∀ r ∈ Rbig, Xr r * (AFn (Xr r) + AFn (2 * Xr r)) ≤ Xr r * (8 * C0 * (Real.log (N : ℝ)) ^ 2) := by
      intro r hr
      have hge16 : 16 ≤ Xr r := (Finset.mem_filter.mp hr).2
      have hXr_pos : 0 < Xr r := by linarith only [hge16]
      have hXr_leN : Xr r ≤ (N : ℝ) := by dsimp only [Xr]; exact div_le_self hNr_pos.le (one_le_pow₀ (by norm_num))
      have hlog1 : Real.log (Xr r) ≤ 2 * Real.log (N : ℝ) :=
        (Real.log_le_log hXr_pos (by linarith only [hXr_leN, hNr_pos])).trans hlog2N
      have hlog2r : Real.log (2 * Xr r) ≤ 2 * Real.log (N : ℝ) :=
        (Real.log_le_log (by linarith only [hXr_pos]) (by linarith only [hXr_leN])).trans hlog2N
      have hsq1 : (Real.log (Xr r)) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hge16])) hlog1 2; linarith only [this]
      have hsq2 : (Real.log (2 * Xr r)) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hge16])) hlog2r 2; linarith only [this]
      have h1 := hA_large (Xr r) hge16
      have h2 := hA_large (2 * Xr r) (by linarith only [hge16])
      exact mul_le_mul_of_nonneg_left (by nlinarith only [h1, h2, hsq1, hsq2, hC0]) hXr_pos.le
    have hsum_Xr : (∑ r ∈ Rbig, Xr r) ≤ 2 * (N : ℝ) := by
      have hsub : Rbig ⊆ Finset.range N := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      calc
        ∑ r ∈ Rbig, Xr r ≤ ∑ r ∈ Finset.range N, Xr r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by dsimp only [Xr]; positivity
        _ = (N : ℝ) * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by
              dsimp only [Xr]; rw [one_div_pow, one_div, div_eq_mul_inv]
        _ ≤ (N : ℝ) * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le N) hNr_pos.le
        _ = 2 * (N : ℝ) := by ring
    calc
      ∑ r ∈ Rbig, Xr r * (AFn (Xr r) + AFn (2 * Xr r))
        ≤ ∑ r ∈ Rbig, Xr r * (8 * C0 * (Real.log (N : ℝ)) ^ 2) := Finset.sum_le_sum hterm
      _ = (∑ r ∈ Rbig, Xr r) * (8 * C0 * (Real.log (N : ℝ)) ^ 2) := (Finset.sum_mul ..).symm
      _ ≤ (2 * (N : ℝ)) * (8 * C0 * (Real.log (N : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right hsum_Xr (by positivity)
      _ = 16 * C0 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  have hsum_sm : (∑ r ∈ Rsm, Xr r * (AFn (Xr r) + AFn (2 * Xr r))) ≤ 64 * B0 := by
    have hterm : ∀ r ∈ Rsm, Xr r * (AFn (Xr r) + AFn (2 * Xr r)) ≤ Xr r * (2 * B0) := by
      intro r hr
      have ⟨hrAll, hnot⟩ := Finset.mem_filter.mp hr
      have hge2 : 2 ≤ Xr r := (Finset.mem_filter.mp hrAll).2
      have hlt16 : Xr r < 16 := lt_of_not_ge hnot
      have h1 := hA_small (Xr r) hge2 (by linarith only [hlt16])
      have h2 := hA_small (2 * Xr r) (by linarith only [hge2]) (by linarith only [hlt16])
      exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by linarith only [hge2])
    have hRsm_eq : Rsm = (Finset.range N).filter (fun r => 2 ≤ Xr r ∧ Xr r < 16) := by
      ext r; simp only [Rsm, Rall, Finset.mem_filter]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, lt_of_not_ge h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, not_le_of_gt h3⟩
    calc
      ∑ r ∈ Rsm, Xr r * (AFn (Xr r) + AFn (2 * Xr r))
        ≤ ∑ r ∈ Rsm, Xr r * (2 * B0) := Finset.sum_le_sum hterm
      _ = (∑ r ∈ Rsm, Xr r) * (2 * B0) := (Finset.sum_mul ..).symm
      _ ≤ (2 * 16) * (2 * B0) := by
          rw [hRsm_eq]; exact mul_le_mul_of_nonneg_right (dyadic_small_sum_le N 16 (by norm_num)) (by positivity)
      _ = 64 * B0 := by ring
  have hsum_all : (∑ r ∈ Rall, Xr r * (AFn (Xr r) + AFn (2 * Xr r))) ≤
      16 * C0 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + 64 * B0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Rall (fun r => 16 ≤ Xr r)]
    linarith only [hsum_big, hsum_sm]
  have h64 : 64 * B0 ≤ 128 * B0 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have hsq : (1 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlogN_ge]
    have h1 : (1 / 2 : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hN2r, hsq]
    nlinarith only [h1, hB0_nn]
  have hmain : |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n - 1) *
      ∑ m ∈ Finset.Icc 1 (N - n), (ArithmeticFunction.vonMangoldt m - 1)| ≤
      Cd * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
        ∑ r ∈ Rall, Xr r * (AFn (Xr r) + AFn (2 * Xr r))) := hD02 N hN2
  refine hmain.trans ?_
  have hinner_le : (N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
      ∑ r ∈ Rall, Xr r * (AFn (Xr r) + AFn (2 * Xr r)) ≤
      (1 + 16 * C0 + 128 * B0) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have heq : (1 + 16 * C0 + 128 * B0) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 =
        (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + 16 * C0 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 +
        128 * B0 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
    linarith only [hsum_all, h64, heq]
  have hmul := mul_le_mul_of_nonneg_left hinner_le hCd.le
  have heq2 : Cd * ((1 + 16 * C0 + 128 * B0) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) =
      Cd * (1 + 16 * C0 + 128 * B0) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  linarith only [hmul, heq2]

end Q11Proof

theorem Conjectures.TriangleLogSaving.Q11 : ((
  RiemannHypothesis →
  let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
  let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
  let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y

  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 20 ≤ T →
  ∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 T) ∧ ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
  (∑ y ∈ Γ, ∑ z ∈ Γ, if |y-z| ≤ D then (m y:ℝ)*m z else 0) ≤
   C*(1+D*Real.log T)*(∑ y ∈ Γ, (m y:ℝ))
) →
(
  RiemannHypothesis →
  let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
  let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
  let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y

  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
   ∃ Γ : Finset ℝ, full Γ (Set.Ioc 0 (4*x^2)) ∧
   let L := Real.log x
   let M := Finset.range (⌊Real.logb 2 (2*x^2)⌋₊ + 1)
   let W := fun v : ℝ => ∑ j ∈ M,
     let T := (2:ℝ)^j
     (if v ≤ T then 1/T else 0) + max 0 (1/(max T v) - 1/(2*T))
   let blk := fun y : ℝ => ⌊Real.logb 2 (max 1 y)⌋₊
   (∑ y ∈ Γ, ∑ z ∈ Γ,
     if blk y = blk z ∧ 1/L < |y-z| ∧ |y-z| ≤ L then
       (m y:ℝ)*m z * W (max y z) * (4/(4+(y-z)^2)) *
         Real.cos ((y-z)*L)
     else 0) ≤ C*L^2
) →
(
  (
    RiemannHypothesis →
      let ρ : ℝ → ℂ := fun y => (1 / 2 : ℂ) + (y : ℂ) * Complex.I
      let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
      let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
        ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x →
        ∀ Γ : Finset ℝ, full (Set.Ioc 0 (4 * x ^ 2)) Γ →
          let F : ℝ → ℝ := fun t =>
            let S := Γ.filter (fun y => y ≤ t)
            ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) *
              (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
          let M := (Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)).filter
            (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2)
          (∑ m ∈ M, (F ((2 : ℝ) ^ m) / (2 : ℝ) ^ m +
            ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2)) ≤
            C * (Real.log x) ^ 2
  ) ∧
  (
    RiemannHypothesis →
      let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let S : ℕ → ℝ := fun N =>
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        |S N| ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2
  )
)) := by
  intro hPair hMid
  have hm_eq : ∀ y : ℝ, analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) =
      Q11Proof.mult y := fun y => by rw [Q11Proof.rho_comm]; rfl
  have hPart1 : ∀ hRH : RiemannHypothesis,
      ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x → ∀ Γ : Finset ℝ, Q11Proof.full (Set.Ioc 0 (4 * x ^ 2)) Γ →
        let F : ℝ → ℝ := fun t =>
          let S := Γ.filter (fun y => y ≤ t)
          ∑ y ∈ S, ∑ z ∈ S, ((Q11Proof.mult y * Q11Proof.mult z : ℕ) : ℝ) *
            (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
        let M := (Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)).filter (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2)
        (∑ m ∈ M, (F ((2 : ℝ) ^ m) / (2 : ℝ) ^ m +
          ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2)) ≤ C * (Real.log x) ^ 2 := by
    intro hRH
    obtain ⟨C1, hC1, hP⟩ := hPair hRH
    obtain ⟨C2, hC2, hM⟩ := hMid hRH
    have hP' : ∀ T : ℝ, 20 ≤ T → ∃ Γ : Finset ℝ, Q11Proof.full (Set.Ioc 0 T) Γ ∧ ∀ D : ℝ, 0 ≤ D → D ≤ 2 →
        (∑ y ∈ Γ, ∑ z ∈ Γ, if |y - z| ≤ D then (Q11Proof.mult y : ℝ) * Q11Proof.mult z else 0) ≤
          C1 * (1 + D * Real.log T) * (∑ y ∈ Γ, (Q11Proof.mult y : ℝ)) := by
      intro T hT
      obtain ⟨Γ, hΓ, hbd⟩ := hP T hT
      refine ⟨Γ, fun y => by dsimp only at hΓ ⊢; rw [hΓ y, hm_eq y], fun D hD0 hD2 => ?_⟩
      have hb := hbd D hD0 hD2
      dsimp only at hb
      simp_rw [hm_eq] at hb
      exact hb
    have hM' : ∀ x : ℝ, 16 ≤ x → ∃ Γ : Finset ℝ, Q11Proof.full (Set.Ioc 0 (4 * x ^ 2)) Γ ∧
        let K := ⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1
        let L := Real.log x
        (∑ y ∈ Γ, ∑ z ∈ Γ,
          if Q11Proof.blkFn y = Q11Proof.blkFn z ∧ 1 / L < |y - z| ∧ |y - z| ≤ L then
            Q11Proof.termFn K L y z else 0) ≤ C2 * L ^ 2 := by
      intro x hx
      obtain ⟨Γ, hΓ, hbd⟩ := hM x hx
      refine ⟨Γ, fun y => by dsimp only at hΓ ⊢; rw [hΓ y, hm_eq y], ?_⟩
      dsimp only at hbd ⊢
      simp_rw [hm_eq] at hbd
      exact hbd
    exact Q11Proof.q11_part1 hRH hC1 hC2 hP' hM'
  refine ⟨hPart1, fun hRH => ?_⟩
  obtain ⟨C0, hC0, hP1⟩ := hPart1 hRH
  exact Q11Proof.q11_part2 hRH hC0 hP1
