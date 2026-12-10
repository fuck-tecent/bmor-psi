import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.A11Born
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.A11Diag
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.G3Struct

/-! Section 10, Proposition A.11 (owner KTa3): the edge operator of the model with cells.

* `raw_A11`: the raw linked part has norm at most `L^(-t) (υ₁ υ₂)^(1/2) / 3` (Schur's test: the
  rows with a returning prime are short by the test (G2), `raw_rows`; all the rows are short by
  the cells, `raw_rows_cell` and `born_mass`).
* `edge_A11`: with `diag_boundW_cell` and `major_boundW` (at `t + d₁`), the edge operator has
  norm at most `L^(-t) (υ₁ υ₂)^(1/2)`. -/

namespace KcSec10.MW

open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.GW
open KcThm26.CM.GM (GoodScale Vj_eq VV_eq AY_eq)

noncomputable section

local instance (P : ModelParamsW) (q : P.primes) : Fact q.val.Prime := P.primeFact q

theorem log_cond {K₀ x : ℝ} (hK : 0 < K₀) (hx : 0 < x) (h : 100 ≤ x ^ (K₀ / 2)) :
    20 * (1 + Real.log (x ^ (2 * K₀))) ≤ x ^ K₀ ∧ 100 ≤ x ^ K₀ := by
  set y := x ^ (K₀ / 2) with hy
  have hsq : x ^ K₀ = y * y := by
    rw [hy, ← Real.rpow_add hx]; congr 1; ring
  have hlog : Real.log x ≤ y / (K₀ / 2) := Real.log_le_rpow_div hx.le (by linarith)
  have e : Real.log (x ^ (2 * K₀)) = 2 * K₀ * Real.log x := Real.log_rpow hx _
  rw [hsq, e]
  have h1 : 2 * K₀ * Real.log x ≤ 4 * y := by
    have := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 2 * K₀)
    rw [show 2 * K₀ * (y / (K₀ / 2)) = 4 * y by field_simp; ring] at this
    exact this
  constructor <;> nlinarith

/-- The facts on an admissible family used by `born_mass`. -/
theorem family_facts {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : KcThm26.Family N k lam B₀ θ₂)
    (hB₀ : 2 ≤ B₀) (hθ₂' : θ₂ < 1 / 2) (hL20 : Real.exp 20 ≤ Real.log (N : ℝ)) (Y : ℕ) :
    KcSec10.Bil.Adm k lam ∧
    (∀ i : Fin k, 0 < ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) ∧
    KcThm26.AY N k lam Y = KcThm26.CM.AY lam N (Finset.range k) Y ∧
    KcThm26.Vmass N k lam = KcThm26.CM.VV lam N (Finset.range k) ∧
    GoodScale N k lam ∧
    (∀ i j : Fin k, i ≠ j →
      Disjoint (KcThm26.markSet N k lam i) (KcThm26.markSet N k lam j)) := by
  have hN4 : 4 ≤ N := KcSec10.Cells.four_le_of_log hL20
  have hN3 : 3 ≤ N := by omega
  have hB0 : 0 < B₀ := by linarith
  have hlam1 := KcThm26.MinRed.lam_one_pos hF hB0 hN3
  have hle1 := KcThm26.MinRed.lam_one_le hF hB0 hN3
  have h7 := KcThm26.MinRed.lam_seven_le hF hB0 hN3
  have hmono := KcThm26.MinRed.lam_mono hF hB0 hN3
  have hNexp : Real.exp (Real.log (N : ℝ)) = (N : ℝ) := Real.exp_log (by positivity)
  have hg : GoodScale N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hcond : ∀ i < j, 2 * lam (i + 1) ≤ lam (j + 1) := by
        intro i hi
        have h7' := h7 (i + 1) (j + 1) (by omega) (by omega) (by omega)
        have hpos := lt_of_lt_of_le hlam1 (hle1 (i + 1) (by omega) (by omega))
        linarith
      unfold sc
      exact if_pos hcond
    · rw [← hNexp]
      apply Real.exp_le_exp.mpr
      obtain ⟨_, hlamk, _⟩ := KcThm26.MinRed.family_large hF hB₀ hθ₂' hL20
      have := hmono (j + 1) k (by omega) (by omega) le_rfl
      linarith
  have hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcThm26.markSet N k lam i) (KcThm26.markSet N k lam j) :=
    fun i j hij => KcThm26.MinRed.markSet_disjoint hF hB0 hN3 hij
  refine ⟨KcSec10.Cells.adm_of_family hF hB₀ hL20, fun i => ?_, AY_eq hg hdisj Y,
    (VV_eq hg).symm, hg, hdisj⟩
  exact lt_of_lt_of_le (by norm_num) (KcSec10.Cells.Vi_lower hF hB₀ hθ₂' hL20 i)

set_option maxHeartbeats 8000000 in
/-- The raw linked part of the model with cells: norm at most `L^(-t) (υ₁ υ₂)^(1/2) / 3`. -/
theorem raw_A11 {θ₂ ι ϱ t A₀ d₁ γ₀ B₀ : ℝ} (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hι : 0 < ι)
    (hθι : θ₂ + ι < ϱ) (hϱ : ϱ < 1 - θ₂) (ht : 0 < t) (hd₁ : 0 ≤ d₁) (hA₀ : t + d₁ + 3 ≤ A₀)
    (k : ℕ) (hk : 1 ≤ k) (hk1 : 2 * t + ϱ < ι * k) (hk2 : t + d₁ + ϱ < ι * k)
    (hB₀ : 2 ≤ B₀) (hBf : BfunA11 k t A₀ d₁ ≤ B₀) (η ψ : ℝ → ℝ)
    (hη : KcThm26.IsBump η) (hψ : KcThm26.IsCutoff ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
    ∀ (M₁ M₂ Y D : ℕ) (s t₀ r g₁ g₂ : ℝ) (U : Finset ℕ) (Tc : ℕ → ℝ × ℝ) (l υ₁ : ℝ),
      1 ≤ M₁ → 1 ≤ M₂ → KcThm114.IsCells N l Tc → 0 < υ₁ → υ₁ ≤ 1 →
      Real.log (N : ℝ) ^ (-(2 * d₁)) ≤ υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) →
      (N : ℝ) * Real.log (N : ℝ) ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) →
      (∀ b ∈ U, b ∈ KcThm26.AY N k lam Y → KcThm114.nuY N k lam Tc Y b ≤ υ₁) →
      let P := modelA11 lam N k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r g₁ g₂ d₁ γ₀ U Tc
      EdgeHypW P θ₂ ι ϱ B₀ →
        weightedBound P.weight (P.offMatrix (rawKernel P.ψ P.Y) (k * (2 * P.R)))
          (Real.log (N : ℝ) ^ (-t) *
            Real.sqrt (υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ)))) / 3) := by
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨_hψs, _hψ1, _hψ0, hψe, hψb⟩ := hψ
  unfold BfunA11 c0of at hBf
  have hϱ0 : 0 < ϱ := by linarith
  have hι1 : ι ≤ 1 := by linarith
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hιk : ι * k ≤ k := by nlinarith
  set μ := ι * k - ϱ with hμ
  set K : ℝ := (180 : ℝ) ^ k * 60 ^ k * 3 ^ k with hK
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ 180 ^ k := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 60 ^ k := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    rw [hK]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  set Qc : ℝ := 36 * K * (2 * k + 1) ^ 2 * (1 + 363 * 2 ^ k) with hQc
  have hQc1 : 1 ≤ Qc := by
    have h2 : (1 : ℝ) ≤ (2 * k + 1) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ 1 + 363 * 2 ^ k := by
      have : (0 : ℝ) ≤ 363 * 2 ^ k := by positivity
      linarith
    have h4 : (1 : ℝ) ≤ 36 * K := by linarith
    rw [hQc]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 h2) h3
  set K₀ := KcSec10.Cells.K0of d₁ with hK₀
  have hK₀pos : 0 < K₀ := by rw [hK₀, KcSec10.Cells.K0of]; linarith
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      2 * (k : ℝ) + 1 ≤ x ^ (1 - ϱ) ∧ Qc ≤ x ^ (μ - 2 * t) ∧ Qc ≤ x ^ (μ - t - d₁) ∧
        100 ≤ x ^ (K₀ / 2) ∧ 2 * Real.pi ≤ x ^ (2 : ℝ) ∧ 1 ≤ x :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - ϱ)).eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by linarith : 0 < μ - 2 * t)).eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by linarith : 0 < μ - t - d₁)).eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by linarith : 0 < K₀ / 2)).eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop _).and
      (Filter.eventually_ge_atTop _)))))
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp (hLt.eventually hev)
  refine ⟨Ne, ?_⟩
  intro N hN lam hF M₁ M₂ Y D s t₀ r g₁ g₂ U Tc l υ₁ hM₁ hM₂ hcells hυ0 hυ1 hυL hX hA26 P h
  obtain ⟨hLϱ, hLQ1, hLQ2, hLK, h2π, _⟩ := hNe N hN
  set L := Real.log (N : ℝ) with hLdef
  have hL20 : Real.exp 20 ≤ L := h.hL
  have hLbig : (1296 : ℝ) ≤ L := le_trans KcThm26.MinRed.exp_twenty_ge hL20
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨hlogK, h100⟩ := log_cond hK₀pos hLpos hLK
  obtain ⟨hadm, hVi, hAY, hVm, -, -⟩ := family_facts hF hB₀ hθ₂' hL20 Y
  have hfsB : B₀ * Real.log L ≤ P.firstScale := h.hfs
  have hN4 : 4 ≤ N := h.hH
  let m := k * (2 * P.R)
  have hRle : (P.R : ℝ) ≤ L ^ ϱ := h.hR
  have hLϱ1 : 1 ≤ L ^ ϱ := Real.one_le_rpow hL1 hϱ0.le
  have hϱsplit : L ^ (1 - ϱ) * L ^ ϱ = L := by
    rw [← Real.rpow_add hLpos]; simp
  have hm : (m : ℝ) ≤ 2 * k * L ^ ϱ := by
    show ((k * (2 * P.R) : ℕ) : ℝ) ≤ _
    push_cast
    nlinarith
  have hm1 : (m : ℝ) + 1 ≤ L := by
    have : (2 * (k : ℝ) + 1) * L ^ ϱ ≤ L ^ (1 - ϱ) * L ^ ϱ := by gcongr
    nlinarith
  have hslot : L ^ (ι * k) ≤ (P.slotNumber : ℝ) := h.hslot
  set Lμ := L ^ (-μ) with hLμ
  have hLμ0 : 0 ≤ Lμ := by positivity
  have hms : (m : ℝ) / P.slotNumber ≤ 2 * k * Lμ := by
    have hsp : 0 < L ^ (ι * k) := Real.rpow_pos_of_pos hLpos _
    have e : Lμ * L ^ (ι * k) = L ^ ϱ := by
      rw [hLμ, ← Real.rpow_add hLpos]; congr 1; rw [hμ]; ring
    rw [div_le_iff₀ (lt_of_lt_of_le hsp hslot)]
    calc (m : ℝ) ≤ 2 * k * L ^ ϱ := hm
      _ = 2 * k * Lμ * L ^ (ι * k) := by rw [mul_assoc _ Lμ, e]
      _ ≤ 2 * k * Lμ * P.slotNumber := by gcongr
  have hpowm : ((m : ℝ) + 1) ^ k ≤ L ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hm1 k
  have hrs : P.rawSaving m ≤ (2 * k + 1) * Lμ := by
    unfold GW.MomentParams.rawSaving
    have hex := a10w_rpow_of_le_log hLpos hfsB 4 (by norm_num)
    have h100' : (100 : ℝ) ≤ L := by linarith
    have hexp : (1 + k + -B₀ / 4 : ℝ) ≤ -μ := by
      rw [hμ]; nlinarith
    have h2 : 100 * ((m : ℝ) + 1) ^ k * Real.exp (-P.firstScale / 4) ≤ Lμ := by
      calc 100 * ((m : ℝ) + 1) ^ k * Real.exp (-P.firstScale / 4)
          ≤ L * L ^ (k : ℝ) * L ^ (-B₀ / 4) := by gcongr
        _ = L ^ (1 + k + -B₀ / 4) := by
          rw [Real.rpow_add hLpos, Real.rpow_add hLpos, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 hexp
    have h2' : 100 * ((m : ℝ) + 1) ^ P.k * Real.exp (-P.firstScale / 4) ≤ Lμ := h2
    linarith
  have hrs0 : 0 ≤ P.rawSaving m := by unfold GW.MomentParams.rawSaving; positivity
  -- the products of the cells
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hXdef
  set υ : ℝ := υ₁ * min 1 (l / X) with hυdef
  have hmin0 : 0 ≤ min 1 (l / X) := le_min zero_le_one (div_nonneg hcells.1.le (by positivity))
  have hυ0' : 0 ≤ υ := mul_nonneg hυ0.le hmin0
  have hLK0 : L ^ (-K₀) ≤ υ := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hL1 ?_) hυL
    rw [hK₀, KcSec10.Cells.K0of]; linarith
  set Gc : ℝ := 2 ^ k * (8 * υ₁ * min 1 (l / X) + 3 * L ^ (-K₀)) with hGc
  have hGc0 : 0 ≤ Gc := by positivity
  have hGcυ : Gc ≤ 2 ^ k * (11 * υ) := by
    rw [hGc]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hυdef]; nlinarith
  -- the rows
  have hcell : ∀ x : P.Space, (P.support x.2).card ≤ m → ∀ d ∈ P.cofactors x.1.val.2,
      ∑ T ∈ P.productsOn P.Jp,
        (if bornGood P x.1.val x.2 T d then (1 : ℝ) / (T : ℝ) else 0) ≤
        Gc * VV P.lam P.H P.Jp := by
    intro x _ d hd
    have hs1 : 1 ≤ s := h.sc.sRange.1
    exact born_mass (ι := ι) (ϱ := ϱ) (A₀ := A₀) (η := η) (ψ := ψ) (t₀ := t₀) (g₁ := g₁)
      (g₂ := g₂) hadm hVi hAY hVm hM₁ hM₂ h.sc.yOne h.sc.dOne hs1 hd₁ hcells hυ0.le hυ1 hA26
      hX hL1 h100 hlogK h2π x.1.val x.1.property x.2 d hd
  have hr := P.off_schur (raw_symmetry hψe Y) m hN4
    (R := (180 : ℝ) ^ k * P.rawSaving m)
    (C := (60 : ℝ) ^ k * (3 ^ k * P.rawSaving m + 33 * 3 ^ k * Gc))
    (by positivity) (by positivity)
    (fun x => P.raw_rows m x hN4 h.sc hηb hψb h.hYH h.h40 h.hv Finset.Nonempty _ hrs0
      (fun h => (Finset.not_nonempty_empty h).elim) le_rfl)
    (fun x => raw_rows_cell P m x hN4 h.sc hηb hψb h.hYH h.h40 h.hv Gc hGc0 (hcell x))
  have hLt0 : 0 ≤ L ^ (-t) * Real.sqrt υ := by positivity
  refine P.weighted_bound_mono _ hr (a10w_two_sqrt_le (by positivity) hLt0 ?_)
  -- the numbers
  have hsq : (L ^ (-t) * Real.sqrt υ) ^ 2 = L ^ (-2 * t) * υ := by
    rw [mul_pow, Real.sq_sqrt hυ0', ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    ring_nf
  rw [hsq]
  set E := L ^ (-2 * t) * υ with hE
  have hE0 : 0 ≤ E := by positivity
  have hLQa : Lμ * Qc ≤ L ^ (-2 * t) := by
    have e : Lμ * L ^ (μ - 2 * t) = L ^ (-2 * t) := by
      rw [hLμ, ← Real.rpow_add hLpos]; congr 1; ring
    rw [← e]; exact mul_le_mul_of_nonneg_left hLQ1 hLμ0
  have hLQb : Lμ * Qc ≤ L ^ (-t - d₁) := by
    have e : Lμ * L ^ (μ - t - d₁) = L ^ (-t - d₁) := by
      rw [hLμ, ← Real.rpow_add hLpos]; congr 1; ring
    rw [← e]; exact mul_le_mul_of_nonneg_left hLQ2 hLμ0
  have htd : L ^ (-t - d₁) * L ^ (-t - d₁) ≤ E := by
    have e : L ^ (-t - d₁) * L ^ (-t - d₁) = L ^ (-2 * t) * L ^ (-(2 * d₁)) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
    rw [e, hE]
    exact mul_le_mul_of_nonneg_left hυL (by positivity)
  have hE1 : Lμ * Lμ * Qc ≤ E := by
    have h0 : 0 ≤ Lμ * Qc := by positivity
    have h1 : Lμ * Lμ * Qc ≤ (Lμ * Qc) * (Lμ * Qc) := by nlinarith
    have h2 : (Lμ * Qc) * (Lμ * Qc) ≤ L ^ (-t - d₁) * L ^ (-t - d₁) :=
      mul_le_mul hLQb hLQb h0 (by positivity)
    linarith
  have hE2 : Lμ * υ * Qc ≤ E := by
    have := mul_le_mul_of_nonneg_right hLQa hυ0'
    rw [hE]; nlinarith
  set ε := P.rawSaving m with hεdef
  have hk1' : (1 : ℝ) ≤ 2 * k + 1 := by linarith
  have hεε : ε * ε * Qc ≤ (2 * k + 1) ^ 2 * E := by
    have h1 : ε * ε ≤ ((2 * k + 1) * Lμ) * ((2 * k + 1) * Lμ) := mul_le_mul hrs hrs hrs0 (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hE1 (by positivity : (0 : ℝ) ≤ (2 * k + 1) ^ 2)
    nlinarith
  have hευ : ε * υ * Qc ≤ (2 * k + 1) ^ 2 * E := by
    have h1 : ε * υ ≤ (2 * k + 1) * Lμ * υ := mul_le_mul_of_nonneg_right hrs hυ0'
    have h2 := mul_le_mul_of_nonneg_left hE2 (by positivity : (0 : ℝ) ≤ 2 * k + 1)
    have h3 : (2 * k + 1) * E ≤ (2 * k + 1) ^ 2 * E :=
      mul_le_mul_of_nonneg_right (by nlinarith) hE0
    nlinarith
  have hRC : (180 : ℝ) ^ k * ε * ((60 : ℝ) ^ k * (3 ^ k * ε + 33 * 3 ^ k * Gc)) ≤
      K * (ε * ε + 363 * 2 ^ k * (ε * υ)) := by
    have h1 : 33 * 3 ^ k * Gc ≤ 33 * 3 ^ k * (2 ^ k * (11 * υ)) :=
      mul_le_mul_of_nonneg_left hGcυ (by positivity)
    have h2 : (180 : ℝ) ^ k * ε * ((60 : ℝ) ^ k * (3 ^ k * ε + 33 * 3 ^ k * Gc)) ≤
        (180 : ℝ) ^ k * ε * ((60 : ℝ) ^ k * (3 ^ k * ε + 33 * 3 ^ k * (2 ^ k * (11 * υ)))) := by
      gcongr
    refine h2.trans_eq ?_
    rw [hK]; ring
  have hfin : K * (ε * ε + 363 * 2 ^ k * (ε * υ)) * Qc ≤
      K * ((2 * k + 1) ^ 2 * E + 363 * 2 ^ k * ((2 * k + 1) ^ 2 * E)) := by
    have h2k : (0 : ℝ) ≤ 363 * 2 ^ k := by positivity
    have hK0 : (0 : ℝ) ≤ K := by linarith
    have := add_le_add hεε (mul_le_mul_of_nonneg_left hευ h2k)
    nlinarith
  have hQpos : 0 < Qc := by linarith
  have hgoal : K * (ε * ε + 363 * 2 ^ k * (ε * υ)) ≤ E / 36 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 36)]
    have e : K * ((2 * k + 1) ^ 2 * E + 363 * 2 ^ k * ((2 * k + 1) ^ 2 * E)) =
        Qc * E / 36 := by rw [hQc]; ring
    rw [e] at hfin
    have := (le_div_iff₀ hQpos).mpr (by linarith : K * (ε * ε + 363 * 2 ^ k * (ε * υ)) * Qc ≤ Qc * E / 36)
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hQpos.ne'] at this
    linarith
  linarith

theorem bfun_shift (k : ℕ) (t A₀ d₁ : ℝ) : BfunA10 k (t + d₁) A₀ = BfunA11 k t A₀ d₁ := by
  unfold BfunA10 BfunA11; ring

theorem rpow_le_sqrt {L d₁ υ : ℝ} (hL : 0 < L) (h : L ^ (-(2 * d₁)) ≤ υ) :
    L ^ (-d₁) ≤ Real.sqrt υ := by
  apply Real.le_sqrt_of_sq_le
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  convert h using 2; push_cast; ring

set_option maxHeartbeats 8000000 in
/-- The edge operator of the model with cells: norm at most `L^(-t) (υ₁ υ₂)^(1/2)`. -/
theorem edge_A11 {θ₂ ι ϱ t A₀ d₁ γ₀ B₀ : ℝ} (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hι : 0 < ι)
    (hθι : θ₂ + ι < ϱ) (hϱ : ϱ < 1 - θ₂) (ht : 0 < t) (hd₁ : 0 ≤ d₁) (hA₀ : t + d₁ + 3 ≤ A₀)
    (k : ℕ) (hk : 1 ≤ k) (hk1 : 2 * t + ϱ < ι * k) (hk2 : t + d₁ + ϱ < ι * k)
    (hB₀ : 2 ≤ B₀) (hBf : BfunA11 k t A₀ d₁ ≤ B₀) (η ψ : ℝ → ℝ)
    (hη : KcThm26.IsBump η) (hψ : KcThm26.IsCutoff ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
    ∀ (M₁ M₂ Y D : ℕ) (s t₀ r g₁ g₂ : ℝ) (U : Finset ℕ) (Tc : ℕ → ℝ × ℝ) (l υ₁ : ℝ),
      1 ≤ M₁ → 1 ≤ M₂ → 1 ≤ Y → (KcThm26.AY N k lam Y).Nonempty → 1 ≤ D →
      D ≤ (4 * Y) ^ (2 * ⌊Real.log (N : ℝ) ^ ι⌋₊) →
      s ∈ Set.Icc (1 : ℝ) 16 → t₀ ∈ Set.Icc (1 : ℝ) 2 → r ∈ Set.Icc (0 : ℝ) 1 →
      KcThm114.IsCells N l Tc → 0 < υ₁ → υ₁ ≤ 1 →
      Real.log (N : ℝ) ^ (-(2 * d₁)) ≤ υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) →
      (N : ℝ) * Real.log (N : ℝ) ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) →
      (∀ b ∈ U, b ∈ KcThm26.AY N k lam Y → KcThm114.nuY N k lam Tc Y b ≤ υ₁) →
      let P := modelA11 lam N k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r g₁ g₂ d₁ γ₀ U Tc
      weightedBound P.weight (P.matrix (k * (2 * P.R)))
        (Real.log (N : ℝ) ^ (-t) * Real.sqrt (υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))))) := by
  have hϱ0 : 0 < ϱ := by linarith
  obtain ⟨N₁, h₁⟩ := raw_A11 (γ₀ := γ₀) hθ₂ hθ₂' hι hθι hϱ ht hd₁ hA₀ k hk hk1 hk2 hB₀ hBf η ψ
    hη hψ
  obtain ⟨N₂, h₂⟩ := diag_boundW_cell hθ₂ hθ₂' hι hθι hϱ ht hd₁ hA₀ k hBf η ψ hη hψ
  obtain ⟨N₃, h₃⟩ := major_boundW (θ₂ := θ₂) (ι := ι) (B₀ := B₀) hϱ0 (by linarith) (by linarith : 0 < t + d₁)
    (by linarith : t + d₁ + 1 ≤ A₀) k (by rw [bfun_shift]; exact hBf) η ψ hη hψ
  obtain ⟨N₄, h₄⟩ := edge_setupW hθ₂ hθ₂' hι hϱ0 hB₀ k hk
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro N hN lam hF M₁ M₂ Y D s t₀ r g₁ g₂ U Tc l υ₁ hM₁ hM₂ hY1 hAYne hD1 hDhi hs ht₀ hr
    hcells hυ0 hυ1 hυL hX hA26 P
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₄ : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hE := h₄ N hN₄ lam hF A₀ η ψ M₁ M₂ Y D hY1 hAYne hD1 s hs t₀ ht₀ r hr
    (testA11 lam N k M₁ M₂ Y D s t₀ r g₁ g₂ d₁ γ₀ Tc)
    (cellW U Tc (((D * Y * M₁ : ℕ) : ℝ) * s) ((M₂ : ℝ) * t₀) (N : ℝ) r)
    (posOne N M₁ M₂ Y D s t₀ r)
  have hd := h₂ lam N M₁ M₂ Y D s t₀ r (testA11 lam N k M₁ M₂ Y D s t₀ r g₁ g₂ d₁ γ₀ Tc) U l Tc
    hN₂ hM₁ hM₂ hDhi hcells hE (k * (2 * P.R))
  have hm := h₃ lam N M₁ M₂ Y D s t₀ r (testA11 lam N k M₁ M₂ Y D s t₀ r g₁ g₂ d₁ γ₀ Tc)
    (cellW U Tc (((D * Y * M₁ : ℕ) : ℝ) * s) ((M₂ : ℝ) * t₀) (N : ℝ) r)
    (posOne N M₁ M₂ Y D s t₀ r) hN₃ hE
  have hr' := h₁ N hN₁ lam hF M₁ M₂ Y D s t₀ r g₁ g₂ U Tc l υ₁ hM₁ hM₂ hcells hυ0 hυ1 hυL hX
    hA26 hE
  have hfull := edge_norm_of_partsW P (k * (2 * P.R)) hd hr' hm
  refine P.weighted_bound_mono _ hfull ?_
  set L := Real.log (N : ℝ) with hLdef
  have hL20 : Real.exp 20 ≤ L := hE.hL
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL20
  set υ := υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) with hυ
  have hsq := rpow_le_sqrt hLpos hυL
  have e1 : L ^ (-t - d₁) = L ^ (-t) * L ^ (-d₁) := by
    rw [← Real.rpow_add hLpos]; ring_nf
  have e2 : L ^ (-(t + d₁)) = L ^ (-t) * L ^ (-d₁) := by
    rw [← Real.rpow_add hLpos]; ring_nf
  have hLt : 0 ≤ L ^ (-t) := by positivity
  have h1 : L ^ (-t) * L ^ (-d₁) ≤ L ^ (-t) * Real.sqrt υ := mul_le_mul_of_nonneg_left hsq hLt
  rw [e1, e2]
  linarith

end

end KcSec10.MW
