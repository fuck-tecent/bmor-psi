import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiBoxSep

/-!
Layer 2A Part 2 (`BfiBoxAssembly`):
Completes the unconditional pure-log-power box separation for Part 1 (BFI 1986, level `4/7 - ε`),
reducing `TypeIIBilBoundBfiAt a ε A B_L` to `SeparatedBoxBoundBfi a ε A_box B_L` with ZERO `X^η` loss:
1. `dr_box_decomposition_bfi`: decouples an odd 2-fold convolution `IsOddDoubleConv R_i S_i f`
   on `(D₀ / 2^v, Q / 2^v]` into separated `(D, R)` dyadic boxes + two thin modulus shells
   `lowShell` and `highShell`,
2. `typeII_of_separated_box_bound`: proves `∃ B_L ≥ 1, TypeIIBilBoundBfiAt a ε A B_L` from
   `∀ A_box ≥ 1, ∃ B_L ≥ 1, SeparatedBoxBoundBfi a ε A_box B_L`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Monotonicity and elementary log-power helpers -/

private theorem hasLogSW_mono_K {K₁ K₂ : ℕ} {L : ℝ} {β : ℕ → ℂ}
    (hK : K₁ ≤ K₂) (hL : 0 < L) (h : HasLogSW K₁ L β) : HasLogSW K₂ L β := by
  intro L₁ R₁ c q hLR hc1 hcL hq1 hqodd hqL χ hχ
  refine (h L₁ R₁ c q hLR hc1 hcL hq1 hqodd hqL χ hχ).trans ?_
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast hK) hcpos.le) (by positivity)

private theorem odd_mul_iff {d r : ℕ} : Odd (d * r) ↔ Odd d ∧ Odd r := by
  constructor
  · intro h
    exact ⟨h.of_dvd_nat (dvd_mul_right d r), h.of_dvd_nat (dvd_mul_left r d)⟩
  · rintro ⟨hd, hr⟩; exact hd.mul hr

/-- For `t ≥ max 3 n`, `(t + 1) ^ n ≤ t ^ (n + 1)` — eliminates `2^n` blowups completely. -/
private theorem add_one_pow_le_pow_succ {t : ℝ} {n : ℕ} (ht3 : 3 ≤ t) (htn : (n : ℝ) ≤ t) :
    (t + 1) ^ n ≤ t ^ (n + 1) := by
  have htpos : 0 < t := by linarith
  have h1 : (1 + 1 / t) ^ n ≤ t := by
    have hstep : 1 + 1 / t ≤ Real.exp (1 / t) := by linarith [Real.add_one_le_exp (1 / t)]
    have hpow := pow_le_pow_left₀ (by positivity) hstep n
    rw [← Real.exp_nat_mul] at hpow
    have hnt : (n : ℝ) * (1 / t) ≤ 1 := by
      rw [mul_one_div, div_le_one htpos]; exact htn
    have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact hpow.trans ((Real.exp_le_exp.mpr hnt).trans (hexp1.trans ht3))
  have hrew : (t + 1) ^ n = (1 + 1 / t) ^ n * t ^ n := by
    rw [← mul_pow]; congr 1; field_simp [htpos.ne']
  rw [hrew, pow_succ']
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg htpos.le n)

private theorem eventually_log_rpow_le_rpow_box (c η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ c ≤ x ^ η := by
  have ho := (isLittleO_log_rpow_rpow_atTop c hη).bound zero_lt_one
  filter_upwards [ho, eventually_ge_atTop (Real.exp 2)] with x hx hxe
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)])
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog c),
    Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le η), one_mul] at hx
  exact hx

/-! ### 2. 2-fold `(d, r)` modulus box decomposition `dr_box_decomposition_bfi` -/

/-- Decouples an odd 2-fold convolution sum `∑_{d' ∈ S_d} f(d') * centeredErrZ a X d' F`
(where `IsOddDoubleConv R_i S_i f`) into:
1. separated good `(D, R)` boxes `b ∈ goodDR` completely contained in `(D₀ / 2^v, Q / 2^v]`,
2. a low boundary shell `lowShell` with `d * r ∈ Icc U_lo V_lo` around `D₀ / 2^v`,
3. a high boundary shell `highShell` with `d * r ∈ Icc U_hi V_hi` around `Q / 2^v`. -/
theorem dr_box_decomposition_bfi {a : ℤ} {X v : ℕ} {D₀ Q R_i S_i δ : ℝ}
    (hD₀ : 1 ≤ D₀) (hD₀Q : D₀ < Q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hD₀_v : (1 : ℝ) ≤ D₀ / ((2 ^ v : ℕ) : ℝ))
    (hQ_v : (1 + δ) ^ 2 ≤ Q / ((2 ^ v : ℕ) : ℝ))
    {f : ℕ → ℝ} (hf : IsOddDoubleConv R_i S_i f)
    (F : ℕ → ℂ) :
    let Qv : ℕ := ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊
    let S_d := (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ))
    let U_lo : ℕ := max 1 ⌊D₀ / ((2 ^ v : ℕ) : ℝ)⌋₊
    let V_lo : ℕ := min Qv ⌈(1 + δ) ^ 2 * (D₀ / ((2 ^ v : ℕ) : ℝ))⌉₊
    let U_hi : ℕ := max 1 ⌊(Q / ((2 ^ v : ℕ) : ℝ)) / (1 + δ) ^ 2⌋₊
    let V_hi : ℕ := Qv
    ∃ (γd γr : ℕ → ℝ) (goodDR : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (lowShell highShell : Finset (ℕ × ℕ)),
      (∀ d, |γd d| ≤ 1) ∧ (∀ r, |γr r| ≤ 1) ∧
      (∑ d' ∈ S_d, (f d' : ℂ) * centeredErrZ a X d' F =
        (∑ b ∈ goodDR,
          ∑ d ∈ (Finset.Icc b.1.1 b.1.2).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
          ∑ r ∈ (Finset.Icc b.2.1 b.2.2).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
            (γd d * γr r : ℂ) * centeredErrZ a X (d * r) F) +
        (∑ p ∈ lowShell, (γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F) +
        (∑ p ∈ highShell, (γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F)) ∧
      (∀ b ∈ goodDR,
        1 ≤ b.1.1 ∧ b.1.1 ≤ b.1.2 ∧ b.1.2 ≤ 2 * b.1.1 ∧ (b.1.2 : ℝ) ≤ R_i ∧
        1 ≤ b.2.1 ∧ b.2.1 ≤ b.2.2 ∧ b.2.2 ≤ 2 * b.2.1 ∧ (b.2.2 : ℝ) ≤ S_i ∧
        D₀ < ((2 ^ v * (b.1.1 * b.2.1) : ℕ) : ℝ) ∧ b.1.2 * b.2.2 ≤ Qv) ∧
      (goodDR.card : ℝ) ≤
        ((2 / δ) * (1 + Real.log (max 1 (max R_i 1))) + 4) *
        ((2 / δ) * (1 + Real.log (max 1 (max S_i 1))) + 4) ∧
      (∀ p ∈ lowShell, p.1 * p.2 ∈ Finset.Icc U_lo V_lo) ∧
      (∀ p ∈ highShell, p.1 * p.2 ∈ Finset.Icc U_hi V_hi) := by
  intro Qv S_d U_lo V_lo U_hi V_hi
  obtain ⟨γd, γr, hγd, hγr, hf_eq⟩ := hf
  have h2v_pos : (0 : ℝ) < ((2 ^ v : ℕ) : ℝ) := by positivity
  by_cases hRS_zero : ⌊R_i⌋₊ = 0 ∨ ⌊S_i⌋₊ = 0
  · have hf0 : ∀ d' ∈ S_d, f d' = 0 := by
      intro d' hd'
      have hd'1 : 1 ≤ d' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd').1).1
      have hodd : Odd d' := (Finset.mem_filter.mp hd').2.1
      rw [hf_eq d' hd'1 hodd]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hu1 : 1 ≤ u := Nat.pos_of_mem_divisors hu
      have hq1 : 1 ≤ d' / u := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hu)) hu1
      rcases hRS_zero with hR0 | hS0
      · have hRlt : R_i < (u : ℝ) := by
          have : R_i < 1 := by
            by_contra hge; push Not at hge
            have : 1 ≤ ⌊R_i⌋₊ := Nat.le_floor hge; omega
          have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
          linarith
        rw [(hγd u).2 (Or.inr (Or.inr hRlt)), zero_mul]
      · have hSlt : S_i < ((d' / u : ℕ) : ℝ) := by
          have : S_i < 1 := by
            by_contra hge; push Not at hge
            have : 1 ≤ ⌊S_i⌋₊ := Nat.le_floor hge; omega
          have hq1R : (1 : ℝ) ≤ ((d' / u : ℕ) : ℝ) := by exact_mod_cast hq1
          linarith
        rw [(hγr (d' / u)).2 (Or.inr (Or.inr hSlt)), mul_zero]
    refine ⟨γd, γr, ∅, ∅, ∅, fun d => (hγd d).1, fun r => (hγr r).1, ?_, by simp, ?_, by simp, by simp⟩
    · simp only [Finset.sum_empty, add_zero]
      exact Finset.sum_eq_zero fun d' hd' => by rw [hf0 d' hd', Complex.ofReal_zero, zero_mul]
    · simp only [Finset.card_empty, Nat.cast_zero]
      have h1 : 0 ≤ Real.log (max 1 (max R_i 1)) := Real.log_nonneg (le_max_left _ _)
      have h2 : 0 ≤ Real.log (max 1 (max S_i 1)) := Real.log_nonneg (le_max_left _ _)
      positivity
  · push Not at hRS_zero
    have hR1 : 1 ≤ ⌊R_i⌋₊ := Nat.one_le_iff_ne_zero.mpr hRS_zero.1
    have hS1 : 1 ≤ ⌊S_i⌋₊ := Nat.one_le_iff_ne_zero.mpr hRS_zero.2
    have hRi_nn : 0 ≤ R_i := by
      by_contra hlt; push Not at hlt
      have : ⌊R_i⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
    have hSi_nn : 0 ≤ S_i := by
      by_contra hlt; push Not at hlt
      have : ⌊S_i⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
    let PairAll : Finset (ℕ × ℕ) := Finset.Icc 1 ⌊R_i⌋₊ ×ˢ Finset.Icc 1 ⌊S_i⌋₊
    let isValid : ℕ × ℕ → Prop := fun p =>
      Odd p.1 ∧ Odd p.2 ∧ Nat.Coprime p.1 a.natAbs ∧ Nat.Coprime p.2 a.natAbs ∧
      D₀ < ((2 ^ v * (p.1 * p.2) : ℕ) : ℝ) ∧ p.1 * p.2 ≤ Qv
    let PairSet : Finset (ℕ × ℕ) := PairAll.filter isValid
    have hpair_eq : ∑ d' ∈ S_d, (f d' : ℂ) * centeredErrZ a X d' F =
        ∑ p ∈ PairSet, (γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F := by
      have hexp : ∑ d' ∈ S_d, (f d' : ℂ) * centeredErrZ a X d' F =
          ∑ d' ∈ S_d, ∑ u ∈ d'.divisors, (γd u * γr (d' / u) : ℂ) * centeredErrZ a X d' F := by
        refine Finset.sum_congr rfl fun d' hd' => ?_
        have hd'1 : 1 ≤ d' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd').1).1
        have hodd : Odd d' := (Finset.mem_filter.mp hd').2.1
        rw [hf_eq d' hd'1 hodd, Complex.ofReal_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => by push_cast; rfl
      rw [hexp, ← Finset.sum_sigma (f := fun (x : Σ _ : ℕ, ℕ) =>
        (γd x.2 * γr (x.1 / x.2) : ℂ) * centeredErrZ a X x.1 F)]
      refine Finset.sum_bij_ne_zero (fun x _ _ => (x.2, x.1 / x.2)) ?_ ?_ ?_ ?_
      · rintro ⟨d', u⟩ hx hne
        obtain ⟨hd'S, hu_div⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hd'I, hodd, hcop, hD0⟩ := Finset.mem_filter.mp hd'S
        have hd'1 : 1 ≤ d' := (Finset.mem_Icc.mp hd'I).1
        have hd'Q : d' ≤ Qv := (Finset.mem_Icc.mp hd'I).2
        have hudvd : u ∣ d' := Nat.dvd_of_mem_divisors hu_div
        have hu1 : 1 ≤ u := Nat.pos_of_mem_divisors hu_div
        have hr1 : 1 ≤ d' / u := Nat.div_pos (Nat.le_of_dvd (by omega) hudvd) hu1
        have hmul : u * (d' / u) = d' := Nat.mul_div_cancel' hudvd
        have hu_le : u ≤ ⌊R_i⌋₊ := by
          refine Nat.le_floor ?_
          by_contra hgt; push Not at hgt
          exact hne (by dsimp only; rw [(hγd u).2 (Or.inr (Or.inr hgt)), Complex.ofReal_zero, zero_mul, zero_mul])
        have hr_le : d' / u ≤ ⌊S_i⌋₊ := by
          refine Nat.le_floor ?_
          by_contra hgt; push Not at hgt
          exact hne (by dsimp only; rw [(hγr (d' / u)).2 (Or.inr (Or.inr hgt)), Complex.ofReal_zero, mul_zero, zero_mul])
        have hodd_pair : Odd u ∧ Odd (d' / u) := odd_mul_iff.mp (hmul.symm ▸ hodd)
        have hcop_pair : Nat.Coprime u a.natAbs ∧ Nat.Coprime (d' / u) a.natAbs :=
          Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hcop)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hu_le⟩,
          Finset.mem_Icc.mpr ⟨hr1, hr_le⟩⟩,
          ⟨hodd_pair.1, hodd_pair.2, hcop_pair.1, hcop_pair.2, hmul.symm ▸ hD0, hmul.symm ▸ hd'Q⟩⟩
      · rintro ⟨d₁, u₁⟩ hx₁ _ ⟨d₂, u₂⟩ hx₂ _ heq
        rcases Prod.mk.inj heq with ⟨hu_eq, hq_eq⟩
        have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₁).2)
        have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₂).2)
        dsimp only at h1 h2 hu_eq hq_eq
        have hd_eq : d₁ = d₂ := by rw [← h1, ← h2, hq_eq, hu_eq]
        subst hd_eq; subst hu_eq; rfl
      · rintro ⟨d, r⟩ hp hne
        obtain ⟨hpA, hodd_d, hodd_r, hcop_d, hcop_r, hD0, hleQ⟩ := Finset.mem_filter.mp hp
        obtain ⟨hdI, hrI⟩ := Finset.mem_product.mp hpA
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrI).1
        have hdr1 : 1 ≤ d * r := Nat.mul_pos hd1 hr1
        have hdiv : d * r / d = r := Nat.mul_div_cancel_left r hd1
        refine ⟨⟨d * r, d⟩, ?_, by simpa [hdiv] using hne, Prod.ext rfl hdiv⟩
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdr1, hleQ⟩,
            odd_mul_iff.mpr ⟨hodd_d, hodd_r⟩, Nat.coprime_mul_iff_left.mpr ⟨hcop_d, hcop_r⟩, hD0⟩,
           Nat.mem_divisors.mpr ⟨dvd_mul_right d r, Nat.mul_ne_zero (by omega) (by omega)⟩⟩
      · rintro ⟨d', u⟩ hx _
        have hmul : u * (d' / u) = d' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx).2)
        rw [hmul]
    obtain ⟨dBlocks, hd_mem, hd_uniq, hd_nd, hd_len⟩ :=
      exists_short_interval_partition (A := 1) (B := ⌊R_i⌋₊) le_rfl hδ0 (by linarith)
    obtain ⟨rBlocks, hr_mem, hr_uniq, hr_nd, hr_len⟩ :=
      exists_short_interval_partition (A := 1) (B := ⌊S_i⌋₊) le_rfl hδ0 (by linarith)
    let allDR : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := dBlocks.toFinset ×ˢ rBlocks.toFinset
    let boxOf : ((ℕ × ℕ) × (ℕ × ℕ)) → Finset (ℕ × ℕ) := fun b =>
      (Finset.Icc b.1.1 b.1.2 ×ˢ Finset.Icc b.2.1 b.2.2).filter isValid
    have hdisj_all : Set.PairwiseDisjoint (allDR : Set ((ℕ × ℕ) × (ℕ × ℕ))) boxOf := by
      intro b₁ hb₁ b₂ hb₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨h1A, _⟩ := Finset.mem_filter.mp hp1
      obtain ⟨h2A, _⟩ := Finset.mem_filter.mp hp2
      obtain ⟨h1d, h1r⟩ := Finset.mem_product.mp h1A
      obtain ⟨h2d, h2r⟩ := Finset.mem_product.mp h2A
      obtain ⟨hb1d, hb1r⟩ := Finset.mem_product.mp hb₁
      obtain ⟨hb2d, hb2r⟩ := Finset.mem_product.mp hb₂
      have hd1L := List.mem_toFinset.mp hb1d; have hr1L := List.mem_toFinset.mp hb1r
      have hd2L := List.mem_toFinset.mp hb2d; have hr2L := List.mem_toFinset.mp hb2r
      have hpd_in : p.1 ∈ Finset.Icc 1 ⌊R_i⌋₊ :=
        Finset.mem_Icc.mpr ⟨(hd_mem b₁.1 hd1L).1.trans (Finset.mem_Icc.mp h1d).1,
          (Finset.mem_Icc.mp h1d).2.trans (hd_mem b₁.1 hd1L).2.2.1⟩
      have hpr_in : p.2 ∈ Finset.Icc 1 ⌊S_i⌋₊ :=
        Finset.mem_Icc.mpr ⟨(hr_mem b₁.2 hr1L).1.trans (Finset.mem_Icc.mp h1r).1,
          (Finset.mem_Icc.mp h1r).2.trans (hr_mem b₁.2 hr1L).2.2.1⟩
      obtain ⟨qd, _, hqd_u⟩ := hd_uniq p.1 hpd_in
      obtain ⟨qr, _, hqr_u⟩ := hr_uniq p.2 hpr_in
      exact hne (Prod.ext ((hqd_u b₁.1 ⟨hd1L, h1d⟩).trans (hqd_u b₂.1 ⟨hd2L, h2d⟩).symm)
        ((hqr_u b₁.2 ⟨hr1L, h1r⟩).trans (hqr_u b₂.2 ⟨hr2L, h2r⟩).symm))
    have hunion_all : allDR.biUnion boxOf = PairSet := by
      ext p; simp only [Finset.mem_biUnion, boxOf, PairSet, PairAll, allDR, Finset.mem_filter,
        Finset.mem_product, List.mem_toFinset]
      constructor
      · rintro ⟨⟨bD, bR⟩, ⟨hbD, hbR⟩, ⟨hpD, hpR⟩, hv⟩
        refine ⟨⟨Finset.mem_Icc.mpr ⟨(hd_mem bD hbD).1.trans (Finset.mem_Icc.mp hpD).1,
            (Finset.mem_Icc.mp hpD).2.trans (hd_mem bD hbD).2.2.1⟩,
          Finset.mem_Icc.mpr ⟨(hr_mem bR hbR).1.trans (Finset.mem_Icc.mp hpR).1,
            (Finset.mem_Icc.mp hpR).2.trans (hr_mem bR hbR).2.2.1⟩⟩, hv⟩
      · rintro ⟨⟨hpD, hpR⟩, hv⟩
        obtain ⟨bD, ⟨hbD, h1⟩, _⟩ := hd_uniq p.1 hpD
        obtain ⟨bR, ⟨hbR, h2⟩, _⟩ := hr_uniq p.2 hpR
        exact ⟨(bD, bR), ⟨hbD, hbR⟩, ⟨h1, h2⟩, hv⟩
    let isGood : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop := fun b =>
      D₀ < ((2 ^ v * (b.1.1 * b.2.1) : ℕ) : ℝ) ∧ b.1.2 * b.2.2 ≤ Qv
    let isLow : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop := fun b =>
      ((2 ^ v * (b.1.1 * b.2.1) : ℕ) : ℝ) ≤ D₀ ∧ D₀ < ((2 ^ v * (b.1.2 * b.2.2) : ℕ) : ℝ)
    let isHigh : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop := fun b =>
      D₀ < ((2 ^ v * (b.1.1 * b.2.1) : ℕ) : ℝ) ∧ b.1.1 * b.2.1 ≤ Qv ∧ Qv < b.1.2 * b.2.2
    let goodDR := allDR.filter isGood
    let lowDR := allDR.filter isLow
    let highDR := allDR.filter isHigh
    let lowShell : Finset (ℕ × ℕ) := lowDR.biUnion boxOf
    let highShell : Finset (ℕ × ℕ) := highDR.biUnion boxOf
    have hdisj_gl : Disjoint goodDR lowDR := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; linarith
    have hdisj_gh : Disjoint goodDR highDR := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2.2; omega
    have hdisj_lh : Disjoint lowDR highDR := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; linarith
    have hbox_empty : ∀ b ∈ allDR, b ∉ goodDR ∪ lowDR ∪ highDR → boxOf b = ∅ := by
      intro b hb hnot
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hpP, hv⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
      have h1I := Finset.mem_Icc.mp hp1; have h2I := Finset.mem_Icc.mp hp2
      have hmin_le : b.1.1 * b.2.1 ≤ p.1 * p.2 := Nat.mul_le_mul h1I.1 h2I.1
      have hle_max : p.1 * p.2 ≤ b.1.2 * b.2.2 := Nat.mul_le_mul h1I.2 h2I.2
      have hD0_max : D₀ < ((2 ^ v * (b.1.2 * b.2.2) : ℕ) : ℝ) :=
        hv.2.2.2.2.1.trans_le (by exact_mod_cast Nat.mul_le_mul_left (2 ^ v) hle_max)
      have hmin_Q : b.1.1 * b.2.1 ≤ Qv := hmin_le.trans hv.2.2.2.2.2
      by_cases hD0_min : D₀ < ((2 ^ v * (b.1.1 * b.2.1) : ℕ) : ℝ)
      · by_cases hmax_Q : b.1.2 * b.2.2 ≤ Qv
        · exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hD0_min, hmax_Q⟩)))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hD0_min, hmin_Q, by omega⟩))
      · push Not at hD0_min
        exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hD0_min, hD0_max⟩)))
    let g_term : ℕ × ℕ → ℂ := fun p => (γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F
    have hsum_split : ∑ p ∈ PairSet, g_term p =
        (∑ b ∈ goodDR, ∑ p ∈ boxOf b, g_term p) +
        (∑ p ∈ lowShell, g_term p) +
        (∑ p ∈ highShell, g_term p) := by
      rw [← hunion_all, Finset.sum_biUnion hdisj_all]
      have hsub_u : goodDR ∪ lowDR ∪ highDR ⊆ allDR :=
        Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.filter_subset _ _)
      have htrim : ∑ b ∈ allDR, ∑ p ∈ boxOf b, g_term p =
          ∑ b ∈ goodDR ∪ lowDR ∪ highDR, ∑ p ∈ boxOf b, g_term p := by
        symm; refine Finset.sum_subset hsub_u fun b hb hnot => ?_
        rw [hbox_empty b hb hnot, Finset.sum_empty]
      rw [htrim, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_gh, hdisj_lh⟩),
        Finset.sum_union hdisj_gl]
      have hlow_eq : ∑ p ∈ lowShell, g_term p = ∑ b ∈ lowDR, ∑ p ∈ boxOf b, g_term p :=
        Finset.sum_biUnion (hdisj_all.subset (Finset.filter_subset _ _))
      have hhigh_eq : ∑ p ∈ highShell, g_term p = ∑ b ∈ highDR, ∑ p ∈ boxOf b, g_term p :=
        Finset.sum_biUnion (hdisj_all.subset (Finset.filter_subset _ _))
      rw [hlow_eq, hhigh_eq]
    have hgood_box_eq : ∀ b ∈ goodDR,
        ∑ p ∈ boxOf b, g_term p =
        ∑ d ∈ (Finset.Icc b.1.1 b.1.2).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
        ∑ r ∈ (Finset.Icc b.2.1 b.2.2).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
          g_term (d, r) := by
      intro b hb
      obtain ⟨_, hD0_min, hmax_Q⟩ := Finset.mem_filter.mp hb
      have hset : boxOf b =
          ((Finset.Icc b.1.1 b.1.2).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)) ×ˢ
          ((Finset.Icc b.2.1 b.2.2).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)) := by
        ext ⟨d, r⟩
        simp only [boxOf, isValid, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨hd, hr⟩, h1, h2, h3, h4, _, _⟩; exact ⟨⟨hd, h1, h3⟩, ⟨hr, h2, h4⟩⟩
        · rintro ⟨⟨hd, h1, h3⟩, ⟨hr, h2, h4⟩⟩
          have hdI := Finset.mem_Icc.mp hd; have hrI := Finset.mem_Icc.mp hr
          refine ⟨⟨hd, hr⟩, h1, h2, h3, h4, ?_, (Nat.mul_le_mul hdI.2 hrI.2).trans hmax_Q⟩
          exact hD0_min.trans_le (by exact_mod_cast Nat.mul_le_mul_left (2 ^ v) (Nat.mul_le_mul hdI.1 hrI.1))
      rw [hset, Finset.sum_product]
    refine ⟨γd, γr, goodDR, lowShell, highShell, fun d => (hγd d).1, fun r => (hγr r).1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpair_eq, hsum_split]
      congr 2; exact Finset.sum_congr rfl hgood_box_eq
    · intro b hb
      obtain ⟨hbA, hD0_min, hmax_Q⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbD, hbR⟩ := Finset.mem_product.mp hbA
      obtain ⟨hd1, hd_ord, hd_fl, hd_rat⟩ := hd_mem b.1 (List.mem_toFinset.mp hbD)
      obtain ⟨hr1, hr_ord, hr_fl, hr_rat⟩ := hr_mem b.2 (List.mem_toFinset.mp hbR)
      have hd2 : b.1.2 ≤ 2 * b.1.1 := by
        have : (b.1.2 : ℝ) ≤ ((2 * b.1.1 : ℕ) : ℝ) := by
          push_cast; nlinarith only [hd_rat, hδ1, Nat.cast_nonneg (α := ℝ) b.1.1]
        exact_mod_cast this
      have hr2 : b.2.2 ≤ 2 * b.2.1 := by
        have : (b.2.2 : ℝ) ≤ ((2 * b.2.1 : ℕ) : ℝ) := by
          push_cast; nlinarith only [hr_rat, hδ1, Nat.cast_nonneg (α := ℝ) b.2.1]
        exact_mod_cast this
      have hd_Ri : (b.1.2 : ℝ) ≤ R_i := (by exact_mod_cast hd_fl : (b.1.2 : ℝ) ≤ (⌊R_i⌋₊ : ℝ)).trans (Nat.floor_le hRi_nn)
      have hr_Si : (b.2.2 : ℝ) ≤ S_i := (by exact_mod_cast hr_fl : (b.2.2 : ℝ) ≤ (⌊S_i⌋₊ : ℝ)).trans (Nat.floor_le hSi_nn)
      exact ⟨hd1, hd_ord, hd2, hd_Ri, hr1, hr_ord, hr2, hr_Si, hD0_min, hmax_Q⟩
    · have hcard_le : goodDR.card ≤ dBlocks.length * rBlocks.length := by
        calc goodDR.card ≤ allDR.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = dBlocks.toFinset.card * rBlocks.toFinset.card := Finset.card_product _ _
          _ ≤ dBlocks.length * rBlocks.length := Nat.mul_le_mul (List.toFinset_card_le _) (List.toFinset_card_le _)
      have hflR : max (1 : ℝ) (⌊R_i⌋₊ : ℝ) ≤ max (1 : ℝ) (max R_i 1) :=
        max_le_max_left 1 ((Nat.floor_le hRi_nn).trans (le_max_left _ _))
      have hflS : max (1 : ℝ) (⌊S_i⌋₊ : ℝ) ≤ max (1 : ℝ) (max S_i 1) :=
        max_le_max_left 1 ((Nat.floor_le hSi_nn).trans (le_max_left _ _))
      have hd_len' : (dBlocks.length : ℝ) ≤ (2 / δ) * (1 + Real.log (max 1 (max R_i 1))) + 4 := by
        have := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hflR
        have h2d : (0 : ℝ) ≤ 2 / δ := by positivity
        nlinarith only [hd_len, this, h2d]
      have hr_len' : (rBlocks.length : ℝ) ≤ (2 / δ) * (1 + Real.log (max 1 (max S_i 1))) + 4 := by
        have := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hflS
        have h2d : (0 : ℝ) ≤ 2 / δ := by positivity
        nlinarith only [hr_len, this, h2d]
      calc (goodDR.card : ℝ)
          ≤ (dBlocks.length : ℝ) * (rBlocks.length : ℝ) := by exact_mod_cast hcard_le
        _ ≤ ((2 / δ) * (1 + Real.log (max 1 (max R_i 1))) + 4) *
            ((2 / δ) * (1 + Real.log (max 1 (max S_i 1))) + 4) :=
          mul_le_mul hd_len' hr_len' (Nat.cast_nonneg _)
            (by have := Real.log_nonneg (le_max_left (1 : ℝ) (max R_i 1)); positivity)
    · intro p hp
      obtain ⟨b, hb, hpB⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hbA, hD0_min, _⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbD, hbR⟩ := Finset.mem_product.mp hbA
      obtain ⟨hpP, hv⟩ := Finset.mem_filter.mp hpB
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
      have hd_p := hd_mem b.1 (List.mem_toFinset.mp hbD)
      have hr_p := hr_mem b.2 (List.mem_toFinset.mp hbR)
      have h1I := Finset.mem_Icc.mp hp1; have h2I := Finset.mem_Icc.mp hp2
      have hlo : U_lo ≤ p.1 * p.2 := by
        dsimp only [U_lo]
        refine max_le (Nat.mul_pos (hd_p.1.trans h1I.1) (hr_p.1.trans h2I.1)) ?_
        have hdiv : D₀ / ((2 ^ v : ℕ) : ℝ) < ((p.1 * p.2 : ℕ) : ℝ) := by
          rw [div_lt_iff₀' h2v_pos]; exact_mod_cast hv.2.2.2.2.1
        have hfl_le : (⌊D₀ / ((2 ^ v : ℕ) : ℝ)⌋₊ : ℝ) < ((p.1 * p.2 : ℕ) : ℝ) :=
          (Nat.floor_le (by positivity)).trans_lt hdiv
        have : ⌊D₀ / ((2 ^ v : ℕ) : ℝ)⌋₊ < p.1 * p.2 := by exact_mod_cast hfl_le
        omega
      have hhi : p.1 * p.2 ≤ V_lo := by
        dsimp only [V_lo]
        refine le_min hv.2.2.2.2.2 ?_
        have hmin_div : ((b.1.1 * b.2.1 : ℕ) : ℝ) ≤ D₀ / ((2 ^ v : ℕ) : ℝ) := by
          rw [le_div_iff₀' h2v_pos]; exact_mod_cast hD0_min
        have h1' : (p.1 : ℝ) ≤ (1 + δ) * (b.1.1 : ℝ) :=
          (by exact_mod_cast h1I.2 : (p.1 : ℝ) ≤ (b.1.2 : ℝ)).trans hd_p.2.2.2
        have h2' : (p.2 : ℝ) ≤ (1 + δ) * (b.2.1 : ℝ) :=
          (by exact_mod_cast h2I.2 : (p.2 : ℝ) ≤ (b.2.2 : ℝ)).trans hr_p.2.2.2
        have hreal : ((p.1 * p.2 : ℕ) : ℝ) ≤ (⌈(1 + δ) ^ 2 * (D₀ / ((2 ^ v : ℕ) : ℝ))⌉₊ : ℝ) := by
          calc ((p.1 * p.2 : ℕ) : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by push_cast; ring
            _ ≤ ((1 + δ) * (b.1.1 : ℝ)) * ((1 + δ) * (b.2.1 : ℝ)) :=
                mul_le_mul h1' h2' (Nat.cast_nonneg _) (by positivity)
            _ = (1 + δ) ^ 2 * ((b.1.1 * b.2.1 : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (1 + δ) ^ 2 * (D₀ / ((2 ^ v : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hmin_div (by positivity)
            _ ≤ (⌈(1 + δ) ^ 2 * (D₀ / ((2 ^ v : ℕ) : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
        exact_mod_cast hreal
      exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    · intro p hp
      obtain ⟨b, hb, hpB⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hbA, _, _, hmax_Q⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbD, hbR⟩ := Finset.mem_product.mp hbA
      obtain ⟨hpP, hv⟩ := Finset.mem_filter.mp hpB
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
      have hd_p := hd_mem b.1 (List.mem_toFinset.mp hbD)
      have hr_p := hr_mem b.2 (List.mem_toFinset.mp hbR)
      have h1I := Finset.mem_Icc.mp hp1; have h2I := Finset.mem_Icc.mp hp2
      have hlo : U_hi ≤ p.1 * p.2 := by
        dsimp only [U_hi]
        refine max_le (Nat.mul_pos (hd_p.1.trans h1I.1) (hr_p.1.trans h2I.1)) ?_
        have hQlt : Q / ((2 ^ v : ℕ) : ℝ) < ((b.1.2 * b.2.2 : ℕ) : ℝ) := by
          have h1' : Q / ((2 ^ v : ℕ) : ℝ) < (Qv : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2' : (Qv : ℝ) + 1 ≤ ((b.1.2 * b.2.2 : ℕ) : ℝ) := by exact_mod_cast (by omega : Qv + 1 ≤ b.1.2 * b.2.2)
          linarith
        have hmax_le : ((b.1.2 * b.2.2 : ℕ) : ℝ) ≤ (1 + δ) ^ 2 * ((p.1 * p.2 : ℕ) : ℝ) := by
          have h1' : (b.1.2 : ℝ) ≤ (1 + δ) * (p.1 : ℝ) :=
            hd_p.2.2.2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h1I.1) (by positivity))
          have h2' : (b.2.2 : ℝ) ≤ (1 + δ) * (p.2 : ℝ) :=
            hr_p.2.2.2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h2I.1) (by positivity))
          calc ((b.1.2 * b.2.2 : ℕ) : ℝ) = (b.1.2 : ℝ) * (b.2.2 : ℝ) := by push_cast; ring
            _ ≤ ((1 + δ) * (p.1 : ℝ)) * ((1 + δ) * (p.2 : ℝ)) :=
                mul_le_mul h1' h2' (Nat.cast_nonneg _) (by positivity)
            _ = (1 + δ) ^ 2 * ((p.1 * p.2 : ℕ) : ℝ) := by push_cast; ring
        have hdiv : (Q / ((2 ^ v : ℕ) : ℝ)) / (1 + δ) ^ 2 < ((p.1 * p.2 : ℕ) : ℝ) :=
          (div_lt_iff₀' (by positivity)).mpr (hQlt.trans_le hmax_le)
        have hQ_nn : 0 ≤ Q := by linarith only [hD₀, hD₀Q]
        have hfl_le : (⌊(Q / ((2 ^ v : ℕ) : ℝ)) / (1 + δ) ^ 2⌋₊ : ℝ) < ((p.1 * p.2 : ℕ) : ℝ) :=
          (Nat.floor_le (by positivity)).trans_lt hdiv
        have : ⌊(Q / ((2 ^ v : ℕ) : ℝ)) / (1 + δ) ^ 2⌋₊ < p.1 * p.2 := by exact_mod_cast hfl_le
        omega
      exact Finset.mem_Icc.mpr ⟨hlo, hv.2.2.2.2.2⟩

/-! ### 3. Main Layer 2A Assembly: `typeII_of_separated_box_bound_pred` and `typeII_of_separated_box_bound` -/

/-- Predicated separated 2-fold dyadic box target for BFI `4/7 - ε`: identical to
`SeparatedBoxBoundBfi` plus an arbitrary pointwise support predicate `P_k X k` on `β`. -/
def SeparatedBoxBoundBfiPred (P_k : ℕ → ℕ → Prop) (a : ℤ) (ε A_box B_L : ℝ) : Prop :=
  ∃ X₀ : ℝ, Real.exp 2000 ≤ X₀ ∧
    ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
      ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
        1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
        1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
        (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
        (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) →
        (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
        M₂ * K₂ ≤ X →
        1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
        1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
        (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
        (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) →
        (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ ((D₁ * R₁ : ℕ) : ℝ) →
        ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
        ∀ (α β : ℕ → ℂ) (γd γr : ℕ → ℝ),
          (∀ m, m ∉ Finset.Icc M₁ M₂ → α m = 0) →
          (∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
          (∀ k, k ∉ Finset.Icc K₁ K₂ → β k = 0) →
          (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
          (∀ k, ¬ P_k X k → β k = 0) →
          HasLogSW K₁ ((Real.log (X : ℝ)) ^ B_L) β →
          (∀ d, |γd d| ≤ 1) → (∀ r, |γr r| ≤ 1) →
          ‖∑ d ∈ (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
            ∑ r ∈ (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
              (γd d * γr r : ℂ) * boxCenteredErrZ a (d * r) M₁ M₂ K₁ K₂ α β‖ ≤
            (X : ℝ) / (Real.log (X : ℝ)) ^ A_box

/-- Predicated Type II bilinear target for BFI `4/7 - ε`: identical to `TypeIIBilBoundBfiAt`
plus an arbitrary pointwise support predicate `P_k X k` on `β` (instantiated with
`IsRough ⌊(log X)^B_P⌋₊` for Path A). -/
def TypeIIBilBoundBfiPredAt (P_k : ℕ → ℕ → Prop) (a : ℤ) (ε A B_L : ℝ) : Prop :=
  ∀ (b_bv : ℝ), 0 < b_bv →
    ∃ X₀ : ℝ, Real.exp 20 ≤ X₀ ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ),
        X₀ ≤ x →
        let X : ℕ := ⌊x⌋₊
        let D₀ : ℝ := x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv
        D₀ < Q → Q ≤ x ^ ((4 : ℝ) / 7 - ε) → IsWf Q w →
        ∀ (v : ℕ), ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log x) ^ (A + 5) →
        ∀ (M₁ M₂ K₁ K₂ : ℕ) (α β : ℕ → ℂ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 8 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 8 * K₁ →
          (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
          (K₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₁ * K₁ ≤ X →
          (∀ m, m ∉ Finset.Icc M₁ M₂ → α m = 0) →
          (∀ m ∈ Finset.Icc M₁ M₂, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
          (∀ k, k ∉ Finset.Icc K₁ K₂ → β k = 0) →
          (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
          (∀ k, ¬ P_k X k → β k = 0) →
          HasLogSW K₁ ((Real.log (X : ℝ)) ^ B_L) β →
          ‖∑ d' ∈ (Finset.Icc 1 ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊).filter
              (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)),
            (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α β)‖ ≤
          x / (Real.log x) ^ (A + 15)

set_option maxHeartbeats 1600000 in
/-- Predicated Layer 2A reduction at the single explicit box log-saving exponent
`A_box = 12 * (⌈A⌉₊ + 2500) + ⌈A⌉₊ + 40`: preserves any pointwise support predicate `P_k X k`
on `β` through hyperbola and `(d, r)` box separation with ZERO `X^η` loss! -/
theorem typeII_of_separated_box_bound_pred_at (P_k : ℕ → ℕ → Prop) (a : ℤ) (_ha : a ≠ 0) (ε A : ℝ)
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) (hA : 0 < A)
    (hSep : ∃ B_L : ℝ, 1 ≤ B_L ∧
      SeparatedBoxBoundBfiPred P_k a ε (((12 * (⌈A⌉₊ + 2500) + ⌈A⌉₊ + 40 : ℕ) : ℝ)) B_L) :
    ∃ B_L : ℝ, 1 ≤ B_L ∧ TypeIIBilBoundBfiPredAt P_k a ε A B_L := by
  obtain ⟨C_sh_4, hC_sh_4⟩ : ∃ n : ℕ, n = ⌈A⌉₊ + 2500 := ⟨_, rfl⟩
  obtain ⟨C_sh, hC_sh⟩ : ∃ n : ℕ, n = 4 * C_sh_4 := ⟨_, rfl⟩
  obtain ⟨A_box_nat, hA_box_nat⟩ : ∃ n : ℕ, n = 12 * C_sh_4 + ⌈A⌉₊ + 40 := ⟨_, rfl⟩
  let A_box : ℝ := (A_box_nat : ℝ)
  have hAbox_eq : A_box = ((12 * (⌈A⌉₊ + 2500) + ⌈A⌉₊ + 40 : ℕ) : ℝ) := by
    dsimp only [A_box]; rw [hA_box_nat, hC_sh_4]
  obtain ⟨B_L, hBL1, X_sep, hXsep_ge, hSep_b⟩ := hAbox_eq ▸ hSep
  refine ⟨B_L, hBL1, ?_⟩
  intro b_bv hb_bv
  let L_min : ℝ := max 20000 ((A_box_nat + 100 : ℕ) : ℝ)
  have hev : ∀ᶠ x : ℝ in atTop,
      max (2 * X_sep) (max (Real.exp (L_min + 2)) (16 * (a.natAbs : ℝ) + 100)) ≤ x ∧
      (x / 2 : ℝ) ≤ (⌊x⌋₊ : ℝ) ∧
      (Real.log x) ^ b_bv < (x / 2) ^ (ε / 10) ∧
      96 * (Real.log x) ^ (A + 5 + b_bv) ≤ (x / 2) ^ (ε / 10) ∧
      100 * (1 + Real.log x) ^ C_sh ≤ (x / 2) ^ ((1 : ℝ) / 4) ∧
      2 * (2 * Real.log x) * (2 * x ^ ((4 : ℝ) / 7 - ε)) *
        ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2 ≤
        (1 / 16 : ℝ) * (x / (Real.log x) ^ (A + 15)) := by
    have h0 : ∀ᶠ x : ℝ in atTop,
        max (2 * X_sep) (max (Real.exp (L_min + 2)) (16 * (a.natAbs : ℝ) + 100)) ≤ x := eventually_ge_atTop _
    have h1 : ∀ᶠ x : ℝ in atTop, (x / 2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx; linarith [Nat.lt_floor_add_one x]
    have h2 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ b_bv < (x / 2) ^ (ε / 10) := by
      filter_upwards [eventually_ge_atTop (Real.exp 100),
        eventually_log_rpow_le_rpow_box (b_bv + 1) (ε / 10) (by positivity)] with x hx hle
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 100) hx
      have hlog : 100 ≤ Real.log x := by rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hx
      have hlog_pos : 0 < Real.log x := by linarith
      have h2_pow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (ε / 10) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by linarith : ε / 10 ≤ 1)
      have hx_half : (1 / 2 : ℝ) * x ^ (ε / 10) ≤ (x / 2) ^ (ε / 10) := by
        have hxeq : x / 2 = (1 / 2 : ℝ) * x := by ring
        rw [hxeq, Real.mul_rpow (by norm_num) hxpos.le]
        exact mul_le_mul_of_nonneg_right h2_pow (Real.rpow_nonneg hxpos.le _)
      have hlt : (Real.log x) ^ b_bv < (1 / 2 : ℝ) * (Real.log x) ^ (b_bv + 1) := by
        rw [Real.rpow_add hlog_pos, Real.rpow_one]
        nlinarith [Real.rpow_pos_of_pos hlog_pos b_bv]
      exact hlt.trans_le ((mul_le_mul_of_nonneg_left hle (by norm_num)).trans hx_half)
    have h3 : ∀ᶠ x : ℝ in atTop, 96 * (Real.log x) ^ (A + 5 + b_bv) ≤ (x / 2) ^ (ε / 10) := by
      filter_upwards [eventually_ge_atTop (Real.exp 1000),
        eventually_log_rpow_le_rpow_box (A + 5 + b_bv + 1) (ε / 10) (by positivity)] with x hx hle
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1000) hx
      have hlog : 1000 ≤ Real.log x := by rw [← Real.log_exp 1000]; exact Real.log_le_log (Real.exp_pos 1000) hx
      have hlog_pos : 0 < Real.log x := by linarith
      have h2_pow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (ε / 10) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by linarith : ε / 10 ≤ 1)
      have hx_half : (1 / 2 : ℝ) * x ^ (ε / 10) ≤ (x / 2) ^ (ε / 10) := by
        have hxeq : x / 2 = (1 / 2 : ℝ) * x := by ring
        rw [hxeq, Real.mul_rpow (by norm_num) hxpos.le]
        exact mul_le_mul_of_nonneg_right h2_pow (Real.rpow_nonneg hxpos.le _)
      have h1' : 96 * (Real.log x) ^ (A + 5 + b_bv) ≤ (1 / 2 : ℝ) * (Real.log x) ^ (A + 5 + b_bv + 1) := by
        rw [Real.rpow_add hlog_pos (A + 5 + b_bv) 1, Real.rpow_one]
        nlinarith [Real.rpow_nonneg hlog_pos.le (A + 5 + b_bv)]
      exact h1'.trans ((mul_le_mul_of_nonneg_left hle (by norm_num)).trans hx_half)
    have h4 : ∀ᶠ x : ℝ in atTop, 100 * (1 + Real.log x) ^ C_sh ≤ (x / 2) ^ ((1 : ℝ) / 4) := by
      filter_upwards [eventually_ge_atTop (Real.exp (max 1000 (C_sh : ℝ))),
        eventually_log_rpow_le_rpow_box ((C_sh + 2 : ℕ) : ℝ) ((1 : ℝ) / 4) (by norm_num)] with x hx hle
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
      have hlog : max 1000 (C_sh : ℝ) ≤ Real.log x := by
        rw [← Real.log_exp (max 1000 (C_sh : ℝ))]; exact Real.log_le_log (Real.exp_pos _) hx
      have hlog1000 : 1000 ≤ Real.log x := (le_max_left _ _).trans hlog
      have hlogC : (C_sh : ℝ) ≤ Real.log x := (le_max_right _ _).trans hlog
      have hlog_pos : 0 < Real.log x := by linarith
      have h2_pow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 4) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : ((1 : ℝ) / 4) ≤ 1)
      have hx_half : (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4) ≤ (x / 2) ^ ((1 : ℝ) / 4) := by
        have hxeq : x / 2 = (1 / 2 : ℝ) * x := by ring
        rw [hxeq, Real.mul_rpow (by norm_num) hxpos.le]
        exact mul_le_mul_of_nonneg_right h2_pow (Real.rpow_nonneg hxpos.le _)
      have hadd1 : (1 + Real.log x) ^ C_sh ≤ (Real.log x) ^ (C_sh + 1) := by
        rw [add_comm 1]; exact add_one_pow_le_pow_succ (by linarith) hlogC
      have h100 : 100 * (1 + Real.log x) ^ C_sh ≤ (1 / 2 : ℝ) * (Real.log x) ^ ((C_sh + 2 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, pow_succ]
        have hnn : 0 ≤ (Real.log x) ^ (C_sh + 1) := pow_nonneg hlog_pos.le _
        have h1' : 100 * (Real.log x) ^ (C_sh + 1) ≤ (1 / 2 : ℝ) * ((Real.log x) ^ (C_sh + 1) * Real.log x) := by
          nlinarith only [hlog1000, hnn]
        exact (mul_le_mul_of_nonneg_left hadd1 (by norm_num)).trans h1'
      exact h100.trans ((mul_le_mul_of_nonneg_left hle (by norm_num)).trans hx_half)
    have h5 : ∀ᶠ x : ℝ in atTop,
        2 * (2 * Real.log x) * (2 * x ^ ((4 : ℝ) / 7 - ε)) *
          ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2 ≤
          (1 / 16 : ℝ) * (x / (Real.log x) ^ (A + 15)) := by
      let K_a : ℝ := 512 * ((a.natAbs.divisors.card : ℝ) ^ 5 + 1)
      filter_upwards [eventually_ge_atTop (Real.exp (max 100 K_a)),
        eventually_log_rpow_le_rpow_box (A + 19) ((3 : ℝ) / 7) (by norm_num)] with x hx hle
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
      have hlog : max 100 K_a ≤ Real.log x := by
        rw [← Real.log_exp (max 100 K_a)]; exact Real.log_le_log (Real.exp_pos _) hx
      have hlog100 : 100 ≤ Real.log x := (le_max_left _ _).trans hlog
      have hlogKa : K_a ≤ Real.log x := (le_max_right _ _).trans hlog
      have hlog_pos : 0 < Real.log x := by linarith
      have hx1 : 1 ≤ x := by
        have h1 := Real.add_one_le_exp (max 100 K_a)
        have h2 : (0 : ℝ) ≤ max 100 K_a := le_trans (by norm_num) (le_max_left _ _)
        linarith only [hx, h1, h2]
      have h1l2 : (1 + Real.log x) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) (show 1 + Real.log x ≤ 2 * Real.log x by linarith) 2
        linarith [show (2 * Real.log x) ^ 2 = 4 * (Real.log x) ^ 2 by ring]
      have hpowA19 : (Real.log x) ^ (A + 19) = (Real.log x) ^ 3 * (Real.log x) ^ (A + 15) * Real.log x := by
        rw [show A + 19 = ((3 : ℕ) : ℝ) + (A + 15) + 1 by push_cast; ring,
          Real.rpow_add hlog_pos, Real.rpow_add hlog_pos, Real.rpow_natCast, Real.rpow_one]
      have hx_split : x ^ ((4 : ℝ) / 7 - ε) * x ^ ((3 : ℝ) / 7) ≤ x := by
        rw [← Real.rpow_add hxpos]
        exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x)
      rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos (A + 15))]
      have hstep : 2 * (2 * Real.log x) * (2 * x ^ ((4 : ℝ) / 7 - ε)) *
            ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2 * (Real.log x) ^ (A + 15) ≤
          (1 / 16 : ℝ) * (x ^ ((4 : ℝ) / 7 - ε) * (Real.log x) ^ (A + 19)) := by
        calc _ ≤ 2 * (2 * Real.log x) * (2 * x ^ ((4 : ℝ) / 7 - ε)) *
                ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (4 * (Real.log x) ^ 2) * (Real.log x) ^ (A + 15) := by gcongr
          _ = (1 / 16 : ℝ) * (K_a * (x ^ ((4 : ℝ) / 7 - ε) * ((Real.log x) ^ 3 * (Real.log x) ^ (A + 15)))) := by
                dsimp only [K_a]; ring
          _ ≤ (1 / 16 : ℝ) * (Real.log x * (x ^ ((4 : ℝ) / 7 - ε) * ((Real.log x) ^ 3 * (Real.log x) ^ (A + 15)))) := by gcongr
          _ = (1 / 16 : ℝ) * (x ^ ((4 : ℝ) / 7 - ε) * (Real.log x) ^ (A + 19)) := by rw [hpowA19]; ring
      calc _ ≤ (1 / 16 : ℝ) * (x ^ ((4 : ℝ) / 7 - ε) * (Real.log x) ^ (A + 19)) := hstep
        _ ≤ (1 / 16 : ℝ) * (x ^ ((4 : ℝ) / 7 - ε) * x ^ ((3 : ℝ) / 7)) := by gcongr
        _ ≤ (1 / 16 : ℝ) * x := by gcongr
    filter_upwards [h0, h1, h2, h3, h4, h5] with x h0 h1 h2 h3 h4 h5
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  obtain ⟨X_ev, hX_ev⟩ := eventually_atTop.mp hev
  refine ⟨max X_ev (Real.exp 20), le_max_right _ _, ?_⟩
  intro x Q w hxX₀
  dsimp only
  intro hD₀Q hQle hw v hv_le M₁ M₂ K₁ K₂ α β hM₁ hM₁₂ hM₂ hK₁ hK₁₂ hK₂ hK_lb hK_ub hMK_lb hMK_ub
    hα_supp hα_norm hβ_supp hβ_norm hβ_P hβ_sw
  obtain ⟨hmax_x, hx_fl, hlog_bv_lt, h96_le, h100_Csh, hNa_tail⟩ := hX_ev x ((le_max_left _ _).trans hxX₀)
  set X : ℕ := ⌊x⌋₊
  set D₀ : ℝ := x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv
  have hx_2sep : 2 * X_sep ≤ x := (le_max_left _ _).trans hmax_x
  have hx_exp : Real.exp (L_min + 2) ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hmax_x
  have hx_16a : 16 * (a.natAbs : ℝ) + 100 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hmax_x
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_exp
  have hX_half : x / 2 ≤ (X : ℝ) := hx_fl
  have hX_le_x : (X : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hX_sep : X_sep ≤ (X : ℝ) := by linarith only [hx_2sep, hX_half]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hx_pos, hX_half]
  have hX_ge2 : 2 ≤ X := by
    have : (2 : ℝ) ≤ (X : ℝ) := by linarith only [hx_16a, hX_half, Nat.cast_nonneg (α := ℝ) a.natAbs]
    exact_mod_cast this
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogx_ge : L_min + 2 ≤ Real.log x := by
    rw [← Real.log_exp (L_min + 2)]; exact Real.log_le_log (Real.exp_pos _) hx_exp
  have hlogX_ge : L_min ≤ Real.log (X : ℝ) := by
    have h1 : Real.log (x / 2) ≤ Real.log (X : ℝ) := Real.log_le_log (by linarith only [hx_pos]) hX_half
    rw [Real.log_div hx_pos.ne' (by norm_num)] at h1
    linarith only [h1, hlogx_ge, Real.log_two_lt_d9]
  have hlogX_20000 : 20000 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlogX_ge
  have hlogX_Abox : ((A_box_nat + 100 : ℕ) : ℝ) ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hlogX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_20000]
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log x := Real.log_le_log hX_pos hX_le_x
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogX_pos, hlogX_le]
  have hlogx_le_L : Real.log x ≤ 1 + Real.log (X : ℝ) := by
    have h1 : Real.log (x / 2) ≤ Real.log (X : ℝ) := Real.log_le_log (by linarith only [hx_pos]) hX_half
    rw [Real.log_div hx_pos.ne' (by norm_num)] at h1
    linarith only [h1, Real.log_two_lt_d9]
  obtain ⟨L_X, hLX_def⟩ : ∃ t : ℝ, t = 1 + Real.log (X : ℝ) := ⟨_, rfl⟩
  have hLX_ge : 20001 ≤ L_X := by rw [hLX_def]; linarith only [hlogX_20000]
  have hLX_pos : 0 < L_X := by linarith only [hLX_ge]
  have hlogx_le_LX : Real.log x ≤ L_X := by rw [hLX_def]; exact hlogx_le_L
  set δ : ℝ := (L_X ^ C_sh)⁻¹
  have hδ0 : 0 < δ := by dsimp only [δ]; exact inv_pos.mpr (pow_pos hLX_pos C_sh)
  have hδ14 : δ ≤ 1 / 4 := by
    dsimp only [δ]
    have h4 : (4 : ℝ) ≤ L_X ^ C_sh := by
      have hge1 : (1 : ℝ) ≤ L_X := by linarith only [hLX_ge]
      have h1 : L_X ^ 1 ≤ L_X ^ C_sh := pow_le_pow_right₀ hge1 (by omega)
      linarith only [h1, hLX_ge, pow_one L_X]
    rw [inv_le_comm₀ (pow_pos hLX_pos C_sh) (by norm_num)]; linarith only [h4]
  have hδ18 : δ ≤ 1 / 8 := by
    dsimp only [δ]
    have h8 : (8 : ℝ) ≤ L_X ^ C_sh := by
      have hge1 : (1 : ℝ) ≤ L_X := by linarith only [hLX_ge]
      have h1 : L_X ^ 1 ≤ L_X ^ C_sh := pow_le_pow_right₀ hge1 (by omega)
      linarith only [h1, hLX_ge, pow_one L_X]
    rw [inv_le_comm₀ (pow_pos hLX_pos C_sh) (by norm_num)]; linarith only [h8]
  have h100_invδ : 100 / δ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : 100 / δ = 100 * L_X ^ C_sh := by dsimp only [δ]; field_simp
    have h2 : L_X ≤ 1 + Real.log x := by rw [hLX_def]; linarith only [hlogX_le]
    have h3 : (x / 2) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by linarith only [hx_pos]) hX_half (by norm_num)
    rw [h1]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLX_pos.le h2 C_sh) (by norm_num)).trans (h100_Csh.trans h3)
  have hX14_le : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one _)
  -- Step 1: Decouple `(m, k)` hyperbola `m * k ≤ X` into `F_good + F_tail`.
  obtain ⟨goodMK, F_good, F_tail, hmk_eq, hFgood_def, hgoodMK_prop, hgoodMK_card,
    hFtail_supp, hFgood_norm, hFtail_norm⟩ :=
    mk_box_decomposition_bfi hX_ge2 hM₁ hM₁₂ hM₂ hK₁ hK₁₂ hK₂ hK_lb hK_ub hMK_lb hMK_ub
      hδ0 (by linarith only [hδ14]) hα_supp hα_norm hβ_supp hβ_norm
  set Qv : ℕ := ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊
  set S_d := (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ))
  have hQ_ub_X : Q ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) := by
    have h2pow : (2 : ℝ) ^ ((4 : ℝ) / 7 - ε) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε])).trans_eq (Real.rpow_one 2)
    have h1 : x ^ ((4 : ℝ) / 7 - ε) ≤ (2 * (X : ℝ)) ^ ((4 : ℝ) / 7 - ε) :=
      Real.rpow_le_rpow hx_pos.le (by linarith only [hX_half]) (by linarith only [hε_le])
    rw [Real.mul_rpow (by norm_num) hX_pos.le] at h1
    exact hQle.trans (h1.trans (mul_le_mul_of_nonneg_right h2pow (by positivity)))
  have hD₀_ge1 : 1 ≤ D₀ := by
    dsimp only [D₀]
    rw [one_le_div (Real.rpow_pos_of_pos hlogx_pos b_bv)]
    have h1 : (x / 2) ^ (ε / 10) ≤ x ^ ((1 : ℝ) / 2) :=
      (Real.rpow_le_rpow (by linarith only [hx_pos]) (by linarith only [hx_pos]) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hX1, hX_le_x]) (by linarith only [hε_le]))
    linarith only [hlog_bv_lt, h1]
  have hQ1 : 1 ≤ Q := hD₀_ge1.trans hD₀Q.le
  have hQv_le_X : Qv ≤ X := by
    have h2v1 : (1 : ℝ) ≤ ((2 ^ v : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow v 2 (by decide)
    have hQ_le_X : Q ≤ (X : ℝ) := by
      have h1 : (X : ℝ) ^ ((4 : ℝ) / 7 - ε) * 2 ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε) * (X : ℝ) ^ ((3 : ℝ) / 7) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h16 : (16 : ℝ) ≤ (X : ℝ) := by linarith only [hx_16a, hX_half, Nat.cast_nonneg (α := ℝ) a.natAbs]
        have h2' : (2 : ℝ) ≤ (16 : ℝ) ^ ((3 : ℝ) / 7) := by
          have : (2 : ℝ) ^ (7 : ℕ) ≤ ((16 : ℝ) ^ ((3 : ℝ) / 7)) ^ (7 : ℕ) := by
            rw [← Real.rpow_natCast ((16 : ℝ) ^ ((3 : ℝ) / 7)) 7, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact le_of_pow_le_pow_left₀ (by decide) (by positivity) this
        exact h2'.trans (Real.rpow_le_rpow (by norm_num) h16 (by norm_num))
      have hprod : (X : ℝ) ^ ((4 : ℝ) / 7 - ε) * (X : ℝ) ^ ((3 : ℝ) / 7) ≤ (X : ℝ) := by
        rw [← Real.rpow_add hX_pos]
        exact (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)
      linarith only [hQ_ub_X, h1, hprod]
    have hQ_nn : 0 ≤ Q := by linarith only [hQ1]
    have h1 : (Qv : ℝ) ≤ (X : ℝ) :=
      (Nat.floor_le (div_nonneg hQ_nn (by positivity))).trans ((div_le_self hQ_nn h2v1).trans hQ_le_X)
    exact_mod_cast h1
  have hD₀_div_lb : (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 10) ≤ D₀ / ((2 ^ v : ℕ) : ℝ) := by
    dsimp only [D₀]
    rw [div_div]
    have hnum : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ x ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow hX_pos.le hX_le_x (by norm_num)
    have hden : (Real.log x) ^ b_bv * ((2 ^ v : ℕ) : ℝ) ≤ (X : ℝ) ^ (ε / 10) := by
      have h1 : (Real.log x) ^ b_bv * ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log x) ^ (A + 5 + b_bv) := by
        calc (Real.log x) ^ b_bv * ((2 ^ v : ℕ) : ℝ)
            ≤ (Real.log x) ^ b_bv * (96 * (Real.log x) ^ (A + 5)) :=
              mul_le_mul_of_nonneg_left hv_le (by positivity)
          _ = 96 * ((Real.log x) ^ (A + 5) * (Real.log x) ^ b_bv) := by ring
          _ = 96 * (Real.log x) ^ (A + 5 + b_bv) := by rw [← Real.rpow_add hlogx_pos]
      exact h1.trans (h96_le.trans (Real.rpow_le_rpow (by linarith only [hx_pos]) hX_half (by positivity)))
    rw [Real.rpow_sub hX_pos]
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have hX14_le_D₀v : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ D₀ / ((2 ^ v : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans hD₀_div_lb
  -- Split the target sum into `F_good` + `F_tail`.
  have hsplit_mk :
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α β) =
      (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F_good) +
      (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F_tail) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [centeredErrZ_congr hmk_eq, centeredErrZ_add, mul_add]
  -- Step 2: Bound `F_tail` by `(1 / 4) * x / (log x)^(A + 15)` via `thin_ap_strip_bound_tau`.
  have hBound_tail :
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F_tail‖ ≤
        (1 / 4 : ℝ) * (x / (Real.log x) ^ (A + 15)) := by
    by_cases hQv0 : Qv = 0
    · have hSd0 : S_d = ∅ := by
        ext d'; simp only [S_d, hQv0, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hSd0, Finset.sum_empty, norm_zero]; positivity
    have hQv1 : 1 ≤ Qv := Nat.one_le_iff_ne_zero.mpr hQv0
    let w_eff : ℕ → ℝ := fun d' => if d' ∈ S_d then w (2 ^ v * d') else 0
    have hw_eff : ∀ d', |w_eff d'| ≤ 1 := by
      intro d'; dsimp only [w_eff]; split_ifs with h
      · refine hw.abs_le_one hQ1 (Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.pow_pos (by decide))
          (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1, Nat.le_floor ?_⟩)
        have hd_le : (d' : ℝ) ≤ Q / ((2 ^ v : ℕ) : ℝ) :=
          (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2 : (d' : ℝ) ≤ (Qv : ℝ)).trans
            (Nat.floor_le (by positivity))
        exact_mod_cast (le_div_iff₀' (by positivity : (0 : ℝ) < ((2 ^ v : ℕ) : ℝ))).mp hd_le
      · simp
    have hrew : ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F_tail =
        ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
          (w_eff d' : ℂ) * centeredErrZ a X d' F_tail := by
      have hfilt : S_d = ((Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs)).filter
          (fun d' => d' ∈ S_d) := by
        ext d'; simp only [S_d, Finset.mem_filter]; tauto
      rw [hfilt, Finset.sum_filter]
      exact Finset.sum_congr rfl fun d' _ => by dsimp only [w_eff]; split_ifs <;> simp
    rw [hrew]
    set L_t : ℕ := ⌊(X : ℝ) / (1 + δ)⌋₊
    have hLt_ge : (X : ℝ) / 2 ≤ (L_t : ℝ) := by
      have h1 : (X : ℝ) / 2 + 1 ≤ (X : ℝ) / (1 + δ) := by
        have hX8 : (8 : ℝ) ≤ (X : ℝ) := by linarith only [hx_16a, hX_half, Nat.cast_nonneg (α := ℝ) a.natAbs]
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + δ)]
        nlinarith only [hδ0, hδ14, hX8]
      linarith only [h1, Nat.lt_floor_add_one ((X : ℝ) / (1 + δ))]
    have hLt1 : 1 ≤ L_t := by
      have : (1 : ℝ) ≤ (L_t : ℝ) := by linarith only [hLt_ge, hx_16a, hX_half, Nat.cast_nonneg (α := ℝ) a.natAbs]
      exact_mod_cast this
    have hLtX : L_t ≤ X := Nat.floor_le_of_le (div_le_self hX_pos.le (by linarith only [hδ0]))
    have haLt : a.natAbs < L_t := by
      have : (a.natAbs : ℝ) < (L_t : ℝ) := by linarith only [hLt_ge, hx_16a, hX_half]
      exact_mod_cast this
    have hstrip := thin_ap_strip_bound_tau hX_ge2 hQv1 hQv_le_X hLt1 hLtX le_rfl haLt
      hFtail_supp (fun n _ => hFtail_norm n) hw_eff
    have hlen_le : ((X - L_t + 1 : ℕ) : ℝ) ≤ 2 * δ * (X : ℝ) := by
      have hcast : ((X - L_t + 1 : ℕ) : ℝ) = (X : ℝ) - (L_t : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hLtX, Nat.cast_one]
      have hdiff : (X : ℝ) - (X : ℝ) / (1 + δ) ≤ δ * (X : ℝ) := by
        have h1 : (X : ℝ) - (X : ℝ) / (1 + δ) = (δ / (1 + δ)) * (X : ℝ) := by
          field_simp [show (1 + δ) ≠ 0 by linarith only [hδ0]]; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right (div_le_self hδ0.le (by linarith only [hδ0])) hX_pos.le
      have h2le : (2 : ℝ) ≤ δ * (X : ℝ) := by
        have h1 : 100 / δ ≤ (X : ℝ) := h100_invδ.trans hX14_le
        have := (div_le_iff₀ hδ0).mp h1
        linarith only [this]
      linarith only [hcast, hdiff, h2le, Nat.lt_floor_add_one ((X : ℝ) / (1 + δ))]
    have hXa_le : ((X + a.natAbs : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
      push_cast; linarith only [hx_16a, hX_half, Nat.cast_nonneg (α := ℝ) a.natAbs]
    have hlogXa_le : 1 + Real.log ((X + a.natAbs : ℕ) : ℝ) ≤ L_X + 1 := by
      have h1 : Real.log ((X + a.natAbs : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_le_log (by positivity) hXa_le
      rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
      rw [hLX_def]; linarith only [h1, Real.log_two_lt_d9]
    have hpow2048 : (1 + Real.log ((X + a.natAbs : ℕ) : ℝ)) ^ 2048 ≤ L_X ^ 2049 := by
      have hnn : 0 ≤ 1 + Real.log ((X + a.natAbs : ℕ) : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X + a.natAbs) : (1 : ℝ) ≤ ((X + a.natAbs : ℕ) : ℝ))
        linarith only [this]
      exact (pow_le_pow_left₀ hnn hlogXa_le 2048).trans
        (add_one_pow_le_pow_succ (by linarith only [hLX_ge]) (by push_cast; linarith only [hLX_ge]))
    have hsqrt_δ : Real.sqrt δ = (L_X ^ (2 * C_sh_4))⁻¹ := by
      dsimp only [δ]; rw [hC_sh]
      rw [Real.sqrt_inv, show 4 * C_sh_4 = (2 * C_sh_4) * 2 by ring, pow_mul, Real.sqrt_sq (by positivity)]
    have hpowA15_le : (Real.log x) ^ (A + 15) ≤ L_X ^ (⌈A⌉₊ + 15) := by
      calc (Real.log x) ^ (A + 15) ≤ (Real.log x) ^ ((⌈A⌉₊ + 15 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_20000, hlogX_le])
              (by push_cast; linarith only [Nat.le_ceil A])
        _ = (Real.log x) ^ (⌈A⌉₊ + 15) := Real.rpow_natCast _ _
        _ ≤ L_X ^ (⌈A⌉₊ + 15) := pow_le_pow_left₀ hlogx_pos.le hlogx_le_LX _
    refine hstrip.trans ?_
    rw [show (1 / 4 : ℝ) * (x / (Real.log x) ^ (A + 15)) = ((1 / 4 : ℝ) * x) / (Real.log x) ^ (A + 15) by ring,
      le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos (A + 15))]
    have hexp_ge : 2049 + (⌈A⌉₊ + 15) + 1 ≤ 2 * C_sh_4 := by omega
    have h12_le : 12 * L_X ^ (2049 + (⌈A⌉₊ + 15)) ≤ (1 / 4 : ℝ) * L_X ^ (2 * C_sh_4) := by
      have h1 : L_X ^ (2049 + (⌈A⌉₊ + 15) + 1) ≤ L_X ^ (2 * C_sh_4) :=
        pow_le_pow_right₀ (by linarith only [hLX_ge]) hexp_ge
      rw [pow_succ] at h1
      have hnn : 0 ≤ L_X ^ (2049 + (⌈A⌉₊ + 15)) := pow_nonneg hLX_pos.le _
      nlinarith only [h1, hLX_ge, hnn]
    calc 6 * Real.sqrt ((X - L_t + 1 : ℕ) : ℝ) * Real.sqrt ((X + a.natAbs : ℕ) : ℝ) *
            (1 + Real.log ((X + a.natAbs : ℕ) : ℝ)) ^ 2048 * (Real.log x) ^ (A + 15)
        ≤ 6 * Real.sqrt (2 * δ * (X : ℝ)) * Real.sqrt (2 * (X : ℝ)) * L_X ^ 2049 * L_X ^ (⌈A⌉₊ + 15) := by
          gcongr
      _ = 6 * (Real.sqrt 2 * Real.sqrt δ * Real.sqrt (X : ℝ)) * (Real.sqrt 2 * Real.sqrt (X : ℝ)) *
            L_X ^ (2049 + (⌈A⌉₊ + 15)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), pow_add]; ring
      _ = 12 * (L_X ^ (2 * C_sh_4))⁻¹ * (X : ℝ) * L_X ^ (2049 + (⌈A⌉₊ + 15)) := by
          rw [hsqrt_δ]
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hsqX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
          calc 6 * (Real.sqrt 2 * (L_X ^ (2 * C_sh_4))⁻¹ * Real.sqrt (X : ℝ)) *
                (Real.sqrt 2 * Real.sqrt (X : ℝ)) * L_X ^ (2049 + (⌈A⌉₊ + 15))
              = 6 * (Real.sqrt 2 * Real.sqrt 2) * (L_X ^ (2 * C_sh_4))⁻¹ *
                (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * L_X ^ (2049 + (⌈A⌉₊ + 15)) := by ring
            _ = 12 * (L_X ^ (2 * C_sh_4))⁻¹ * (X : ℝ) * L_X ^ (2049 + (⌈A⌉₊ + 15)) := by rw [hsq2, hsqX]; ring
      _ = (L_X ^ (2 * C_sh_4))⁻¹ * (12 * L_X ^ (2049 + (⌈A⌉₊ + 15))) * (X : ℝ) := by ring
      _ ≤ (L_X ^ (2 * C_sh_4))⁻¹ * ((1 / 4 : ℝ) * L_X ^ (2 * C_sh_4)) * x := by
          have h1 := mul_le_mul_of_nonneg_left h12_le (inv_nonneg.mpr (pow_nonneg hLX_pos.le (2 * C_sh_4)))
          exact mul_le_mul h1 hX_le_x hX_pos.le (by positivity)
      _ = (1 / 4 : ℝ) * x := by
          have hne : L_X ^ (2 * C_sh_4) ≠ 0 := by positivity
          field_simp [hne]
  -- Step 3: Decompose `w (2^v * d')` via `IsWf.odd_slice_decomp` with `R_cap = K₁ / X^(ε/10)`.
  let R_cap : ℝ := (K₁ : ℝ) / (X : ℝ) ^ (ε / 10)
  let S_cap : ℝ := Q / R_cap
  have hR_cap1 : 1 ≤ R_cap := by
    dsimp only [R_cap]
    rw [one_le_div (Real.rpow_pos_of_pos hX_pos _)]
    exact (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans hK_lb
  have hS_cap1 : 1 ≤ S_cap := by
    dsimp only [S_cap]
    rw [one_le_div (by linarith only [hR_cap1])]
    have hR_lt_D₀ : R_cap < D₀ := by
      dsimp only [R_cap, D₀]
      have hK_x : (K₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2) :=
        hK_ub.trans (Real.rpow_le_rpow hX_pos.le hX_le_x (by norm_num))
      have hbv_lt_X : (Real.log x) ^ b_bv < (X : ℝ) ^ (ε / 10) :=
        hlog_bv_lt.trans_le (Real.rpow_le_rpow (by linarith only [hx_pos]) hX_half (by positivity))
      exact (div_le_div_of_nonneg_right hK_x (by positivity)).trans_lt
        (div_lt_div_of_pos_left (by positivity) (by positivity) hbv_lt_X)
    linarith only [hR_lt_D₀, hD₀Q]
  have hRS_eq : R_cap * S_cap = Q := mul_div_cancel₀ Q (by linarith only [hR_cap1])
  obtain ⟨f_sl, hf_sl_conv, hf_sl_sum⟩ := hw.odd_slice_decomp (v := v) hR_cap1 hS_cap1 hRS_eq
  have hsum_slices :
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F_good =
      ∑ i : Fin (v + 1), ∑ d' ∈ S_d, (f_sl i d' : ℂ) * centeredErrZ a X d' F_good := by
    have hpt : ∀ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F_good =
        ∑ i : Fin (v + 1), (f_sl i d' : ℂ) * centeredErrZ a X d' F_good := by
      intro d' hd'
      have hd'I := Finset.mem_Icc.mp (Finset.mem_filter.mp hd').1
      have hodd := (Finset.mem_filter.mp hd').2.1
      have hleQ : 2 ^ v * d' ≤ ⌊Q⌋₊ := by
        refine Nat.le_floor ?_
        have hd_le : (d' : ℝ) ≤ Q / ((2 ^ v : ℕ) : ℝ) :=
          (by exact_mod_cast hd'I.2 : (d' : ℝ) ≤ (Qv : ℝ)).trans (Nat.floor_le (by positivity))
        exact_mod_cast (le_div_iff₀' (by positivity : (0 : ℝ) < ((2 ^ v : ℕ) : ℝ))).mp hd_le
      rw [hf_sl_sum d' hd'I.1 hodd hleQ, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  have hv1_le : ((v + 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by
    have h2v_x : ((2 ^ v : ℕ) : ℝ) ≤ x := by
      have h1 : (Real.log x) ^ (A + 5) ≤ (Real.log x) ^ (A + 5 + b_bv) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_20000, hlogX_le]) (by linarith only [hb_bv])
      have h2 : 96 * (Real.log x) ^ (A + 5) ≤ (x / 2) ^ (ε / 10) :=
        (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h96_le
      have h3 : (x / 2) ^ (ε / 10) ≤ x :=
        (Real.rpow_le_rpow (by linarith only [hx_pos]) (by linarith only [hx_pos]) (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hX1, hX_le_x]) (by linarith only [hε_le])).trans_eq (Real.rpow_one _))
      exact hv_le.trans (h2.trans h3)
    have hlog_v := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ v : ℕ) : ℝ)) h2v_x
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_v
    have hlog2 : (6 / 10 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast; nlinarith only [hlog_v, hlog2, hlogX_20000, hlogX_le]
  -- Step 4: Bound each slice `i : Fin (v + 1)` cleanly via `dr_box_decomposition_bfi`.
  have hslice_bound : ∀ i : Fin (v + 1),
      ‖∑ d' ∈ S_d, (f_sl i d' : ℂ) * centeredErrZ a X d' F_good‖ ≤
        (1 / (4 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
        (1 / (4 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
        2 * (2 * x ^ ((4 : ℝ) / 7 - ε)) * ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2 := by
    intro i
    have hD₀_v1 : (1 : ℝ) ≤ D₀ / ((2 ^ v : ℕ) : ℝ) :=
      (Real.one_le_rpow hX1 (by norm_num)).trans hX14_le_D₀v
    have hQ_v_lb : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ Q / ((2 ^ v : ℕ) : ℝ) :=
      hX14_le_D₀v.trans (div_le_div_of_nonneg_right hD₀Q.le (by positivity))
    have hQ_v2 : (1 + δ) ^ 2 ≤ Q / ((2 ^ v : ℕ) : ℝ) := by
      have h1 : (1 + δ) ^ 2 ≤ 100 / δ := by
        have h2 : (1 + δ) ^ 2 ≤ 4 := by nlinarith only [hδ0, hδ14]
        have h3 : (4 : ℝ) ≤ 100 / δ := by rw [le_div_iff₀ hδ0]; nlinarith only [hδ14]
        linarith only [h2, h3]
      exact h1.trans (h100_invδ.trans hQ_v_lb)
    obtain ⟨γd, γr, goodDR, lowShell, highShell, hγd_le, hγr_le, hdecomp, hgoodDR_prop,
      hgoodDR_card, hlow_mem, hhigh_mem⟩ :=
      dr_box_decomposition_bfi (a := a) (X := X) (v := v) (D₀ := D₀) (Q := Q)
        (R_i := R_cap / ((2 ^ i.1 : ℕ) : ℝ)) (S_i := S_cap / ((2 ^ (v - i.1) : ℕ) : ℝ))
        (δ := δ) hD₀_ge1 hD₀Q hδ0 hδ14 hD₀_v1 hQ_v2 (hf_sl_conv i) F_good
    rw [hdecomp]
    -- Helper to bound either thin shell (`lowShell` or `highShell`) by `(1/8/(v+1)) x/(log x)^(A+15) + na_term`.
    have hshell_gen : ∀ (S_sh : Finset (ℕ × ℕ)) (U V : ℕ),
        (∀ p ∈ S_sh, p.1 * p.2 ∈ Finset.Icc U V) →
        1 ≤ U → V ≤ Qv → ((V - U + 1 : ℕ) : ℝ) ≤ 8 * δ * (U : ℝ) →
        ‖∑ p ∈ S_sh, (γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F_good‖ ≤
          (1 / (8 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
          (2 * x ^ ((4 : ℝ) / 7 - ε)) * ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2 := by
      intro S_sh U V hS_mem hU1 hVQv hthin
      have hVX : V ≤ X := hVQv.trans hQv_le_X
      by_cases hSne : S_sh.Nonempty
      · obtain ⟨p₀, hp₀⟩ := hSne
        have hUV : U ≤ V := (Finset.mem_Icc.mp (hS_mem p₀ hp₀)).1.trans (Finset.mem_Icc.mp (hS_mem p₀ hp₀)).2
        have hV2U : V ≤ 2 * U := by
          have h1 : ((V - U + 1 : ℕ) : ℝ) ≤ (U : ℝ) :=
            hthin.trans (by nlinarith only [hδ18, Nat.cast_nonneg (α := ℝ) U])
          have h2 : V - U + 1 ≤ U := by exact_mod_cast h1
          omega
        have hsh := thin_double_shell_bound_tau (a := a) hX_ge2 hU1 hUV hV2U hVX
          (fun n _ => hFgood_norm n) hS_mem hγd_le hγr_le
        have hratio_le : ((V - U + 1 : ℕ) : ℝ) / (U : ℝ) ≤ 8 * δ :=
          (div_le_iff₀ (by exact_mod_cast hU1 : (0 : ℝ) < (U : ℝ))).mpr hthin
        have hrat14 : (((V - U + 1 : ℕ) : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 4) ≤ 2 * (L_X ^ C_sh_4)⁻¹ := by
          have h8 : (8 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
            have : ((8 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) := by
              rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
            exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) this
          have hδ14' : δ ^ ((1 : ℝ) / 4) = (L_X ^ C_sh_4)⁻¹ := by
            dsimp only [δ]; rw [hC_sh]
            rw [Real.inv_rpow (pow_nonneg hLX_pos.le _), ← Real.rpow_natCast _ (4 * C_sh_4),
              ← Real.rpow_mul hLX_pos.le, Nat.cast_mul, Nat.cast_ofNat]
            have : (4 : ℝ) * (C_sh_4 : ℝ) * ((1 : ℝ) / 4) = (C_sh_4 : ℝ) := by ring
            rw [this, Real.rpow_natCast]
          calc (((V - U + 1 : ℕ) : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 4)
              ≤ (8 * δ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hratio_le (by norm_num)
            _ = (8 : ℝ) ^ ((1 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4) := Real.mul_rpow (by norm_num) hδ0.le
            _ ≤ 2 * (L_X ^ C_sh_4)⁻¹ := by rw [hδ14']; gcongr
        have hXa_le : ((X + a.natAbs : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
          push_cast; linarith only [hx_16a, hX_half, Nat.cast_nonneg (α := ℝ) a.natAbs]
        have hpow2060 : (1 + Real.log ((X + a.natAbs : ℕ) : ℝ)) ^ 2060 ≤ L_X ^ 2061 := by
          have h1 : Real.log ((X + a.natAbs : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
            Real.log_le_log (by positivity) hXa_le
          rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
          have hle : 1 + Real.log ((X + a.natAbs : ℕ) : ℝ) ≤ L_X + 1 := by
            rw [hLX_def]; linarith only [h1, Real.log_two_lt_d9]
          have hnn : 0 ≤ 1 + Real.log ((X + a.natAbs : ℕ) : ℝ) := by
            have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X + a.natAbs) : (1 : ℝ) ≤ ((X + a.natAbs : ℕ) : ℝ))
            linarith only [this]
          exact (pow_le_pow_left₀ hnn hle 2060).trans
            (add_one_pow_le_pow_succ (by linarith only [hLX_ge]) (by push_cast; linarith only [hLX_ge]))
        have hTerm1 : 16 * (((V - U + 1 : ℕ) : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 4) * ((X + a.natAbs : ℕ) : ℝ) *
              (1 + Real.log ((X + a.natAbs : ℕ) : ℝ)) ^ 2060 ≤
            (1 / (8 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) := by
          have hv1_pos : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) := by positivity
          have hpowA15_le : (Real.log x) ^ (A + 15) ≤ L_X ^ (⌈A⌉₊ + 15) := by
            calc (Real.log x) ^ (A + 15) ≤ (Real.log x) ^ ((⌈A⌉₊ + 15 : ℕ) : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_20000, hlogX_le])
                    (by push_cast; linarith only [Nat.le_ceil A])
              _ = (Real.log x) ^ (⌈A⌉₊ + 15) := Real.rpow_natCast _ _
              _ ≤ L_X ^ (⌈A⌉₊ + 15) := pow_le_pow_left₀ hlogx_pos.le hlogx_le_LX _
          have hv_LX : ((v + 1 : ℕ) : ℝ) ≤ 2 * L_X := by linarith only [hv1_le, hlogx_le_LX]
          rw [show (1 / (8 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) =
              x / (8 * ((v + 1 : ℕ) : ℝ) * (Real.log x) ^ (A + 15)) by ring,
            le_div_iff₀ (by positivity)]
          have hexp_ge : 2061 + 1 + (⌈A⌉₊ + 15) + 1 ≤ C_sh_4 := by omega
          have hcoeff : 1024 * L_X ^ (2061 + 1 + (⌈A⌉₊ + 15)) ≤ L_X ^ C_sh_4 := by
            have h1 := pow_le_pow_right₀ (a := L_X) (by linarith only [hLX_ge]) hexp_ge
            rw [pow_succ] at h1
            have hnn : 0 ≤ L_X ^ (2061 + 1 + (⌈A⌉₊ + 15)) := pow_nonneg hLX_pos.le _
            nlinarith only [h1, hLX_ge, hnn]
          calc 16 * (((V - U + 1 : ℕ) : ℝ) / (U : ℝ)) ^ ((1 : ℝ) / 4) * ((X + a.natAbs : ℕ) : ℝ) *
                  (1 + Real.log ((X + a.natAbs : ℕ) : ℝ)) ^ 2060 *
                  (8 * ((v + 1 : ℕ) : ℝ) * (Real.log x) ^ (A + 15))
              ≤ 16 * (2 * (L_X ^ C_sh_4)⁻¹) * (2 * (X : ℝ)) * L_X ^ 2061 *
                  (8 * (2 * L_X) * L_X ^ (⌈A⌉₊ + 15)) := by gcongr
            _ = (L_X ^ C_sh_4)⁻¹ * (1024 * L_X ^ (2061 + 1 + (⌈A⌉₊ + 15))) * (X : ℝ) := by
                have hpow : L_X ^ 2061 * L_X * L_X ^ (⌈A⌉₊ + 15) = L_X ^ (2061 + 1 + (⌈A⌉₊ + 15)) := by
                  rw [← pow_succ, ← pow_add]
                calc 16 * (2 * (L_X ^ C_sh_4)⁻¹) * (2 * (X : ℝ)) * L_X ^ 2061 *
                      (8 * (2 * L_X) * L_X ^ (⌈A⌉₊ + 15))
                    = (L_X ^ C_sh_4)⁻¹ * (1024 * (L_X ^ 2061 * L_X * L_X ^ (⌈A⌉₊ + 15))) * (X : ℝ) :=
                      (fun P Q R : ℝ => by ring) (L_X ^ 2061) (L_X ^ (⌈A⌉₊ + 15)) (L_X ^ C_sh_4)
                  _ = _ := by rw [hpow]
            _ ≤ (L_X ^ C_sh_4)⁻¹ * L_X ^ C_sh_4 * x := by
                have h1 := mul_le_mul_of_nonneg_left hcoeff (inv_nonneg.mpr (pow_nonneg hLX_pos.le C_sh_4))
                exact mul_le_mul h1 hX_le_x hX_pos.le (by positivity)
            _ = x := by
                have hne : L_X ^ C_sh_4 ≠ 0 := by positivity
                field_simp [hne]
        have hTerm2 : (V : ℝ) * (a.natAbs.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ)) ^ 2 ≤
            (2 * x ^ ((4 : ℝ) / 7 - ε)) * ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2 := by
          have h2v1 : (1 : ℝ) ≤ ((2 ^ v : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow v 2 (by decide)
          have hVx : (V : ℝ) ≤ 2 * x ^ ((4 : ℝ) / 7 - ε) := by
            have h1 : (V : ℝ) ≤ (Qv : ℝ) := by exact_mod_cast hVQv
            have h2 : (Qv : ℝ) ≤ Q := (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) h2v1)
            linarith only [h1, h2, hQle, show (0 : ℝ) ≤ x ^ ((4 : ℝ) / 7 - ε) by positivity]
          have h1l : 1 + Real.log (X : ℝ) ≤ 1 + Real.log x := by linarith only [hlogX_le]
          have h1l_nn : 0 ≤ 1 + Real.log (X : ℝ) := by linarith only [hlogX_pos]
          have hdiv_le : (a.natAbs.divisors.card : ℝ) ^ 5 ≤ (a.natAbs.divisors.card : ℝ) ^ 5 + 1 := by linarith
          have hsq_le : (1 + Real.log (X : ℝ)) ^ 2 ≤ (1 + Real.log x) ^ 2 := pow_le_pow_left₀ h1l_nn h1l 2
          have h12 : (V : ℝ) * (a.natAbs.divisors.card : ℝ) ^ 5 ≤
              (2 * x ^ ((4 : ℝ) / 7 - ε)) * ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) :=
            mul_le_mul hVx hdiv_le (pow_nonneg (Nat.cast_nonneg _) 5)
              (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hx_pos _).le)
          exact mul_le_mul h12 hsq_le (sq_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hx_pos _).le)
              (add_nonneg (pow_nonneg (Nat.cast_nonneg _) 5) zero_le_one))
        exact hsh.trans (add_le_add hTerm1 hTerm2)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty, norm_zero]
        refine add_nonneg (mul_nonneg (by positivity) (div_nonneg hx_pos.le (Real.rpow_pos_of_pos hlogx_pos _).le))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hx_pos _).le)
            (add_nonneg (pow_nonneg (Nat.cast_nonneg _) 5) zero_le_one)) (sq_nonneg _))
    -- Apply `hshell_gen` to `lowShell`.
    have hLow_b : ‖∑ p ∈ lowShell, (γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F_good‖ ≤
        (1 / (8 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
        (2 * x ^ ((4 : ℝ) / 7 - ε)) * ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2 := by
      let U_lo : ℕ := max 1 ⌊D₀ / ((2 ^ v : ℕ) : ℝ)⌋₊
      let V_lo : ℕ := min Qv ⌈(1 + δ) ^ 2 * (D₀ / ((2 ^ v : ℕ) : ℝ))⌉₊
      refine hshell_gen lowShell U_lo V_lo hlow_mem (le_max_left _ _) (min_le_left _ _) ?_
      set y : ℝ := D₀ / ((2 ^ v : ℕ) : ℝ)
      have hy_big : 100 / δ ≤ y := h100_invδ.trans hX14_le_D₀v
      have hδy : 100 ≤ δ * y := by rw [mul_comm]; exact (div_le_iff₀ hδ0).mp hy_big
      have hU_ge : y / 2 ≤ (U_lo : ℝ) := by
        have h1 : (⌊y⌋₊ : ℝ) ≤ (U_lo : ℝ) := by exact_mod_cast le_max_right 1 ⌊y⌋₊
        have h2 : y - 1 ≤ (⌊y⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one y]
        have hy4 : 4 ≤ y := by nlinarith only [hδ0, hδ14, hδy]
        linarith only [h1, h2, hy4]
      have hV_le : (V_lo : ℝ) ≤ (1 + δ) ^ 2 * y + 1 := by
        have h1 : (V_lo : ℝ) ≤ (⌈(1 + δ) ^ 2 * y⌉₊ : ℝ) := by exact_mod_cast min_le_right Qv _
        have h2 : (⌈(1 + δ) ^ 2 * y⌉₊ : ℝ) < (1 + δ) ^ 2 * y + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith only [h1, h2]
      by_cases hUV : U_lo ≤ V_lo
      · have hcast : ((V_lo - U_lo + 1 : ℕ) : ℝ) = (V_lo : ℝ) - (U_lo : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hUV, Nat.cast_one]
        have hU_ge2 : y - 1 ≤ (U_lo : ℝ) := by
          have h1 : (⌊y⌋₊ : ℝ) ≤ (U_lo : ℝ) := by exact_mod_cast le_max_right 1 ⌊y⌋₊
          linarith only [h1, Nat.lt_floor_add_one y]
        have hsq_exp : (1 + δ) ^ 2 * y - y ≤ 3 * δ * y := by
          have : (1 + δ) ^ 2 * y - y = (2 + δ) * (δ * y) := by ring
          nlinarith only [this, hδ0, hδ14, hδy]
        nlinarith only [hcast, hU_ge, hU_ge2, hV_le, hsq_exp, hδy, hδ0]
      · have hsub0 : V_lo - U_lo = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [hsub0, zero_add, Nat.cast_one]
        nlinarith only [hU_ge, hδy, hδ0]
    -- Apply `hshell_gen` to `highShell`.
    have hHigh_b : ‖∑ p ∈ highShell, (γd p.1 * γr p.2 : ℂ) * centeredErrZ a X (p.1 * p.2) F_good‖ ≤
        (1 / (8 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
        (2 * x ^ ((4 : ℝ) / 7 - ε)) * ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2 := by
      let U_hi : ℕ := max 1 ⌊(Q / ((2 ^ v : ℕ) : ℝ)) / (1 + δ) ^ 2⌋₊
      let V_hi : ℕ := Qv
      refine hshell_gen highShell U_hi V_hi hhigh_mem (le_max_left _ _) le_rfl ?_
      set y : ℝ := Q / ((2 ^ v : ℕ) : ℝ)
      have hy_big : 100 / δ ≤ y := h100_invδ.trans hQ_v_lb
      have hδy : 100 ≤ δ * y := by rw [mul_comm]; exact (div_le_iff₀ hδ0).mp hy_big
      have hU_ge_div : y / (1 + δ) ^ 2 - 1 ≤ (U_hi : ℝ) := by
        have h1 : (⌊y / (1 + δ) ^ 2⌋₊ : ℝ) ≤ (U_hi : ℝ) := by exact_mod_cast le_max_right 1 _
        linarith only [h1, Nat.lt_floor_add_one (y / (1 + δ) ^ 2)]
      have hU_ge : y / 2 ≤ (U_hi : ℝ) := by
        have h1d2 : (1 + δ) ^ 2 ≤ 25 / 16 := by nlinarith only [hδ0, hδ14]
        have hdiv : (16 / 25 : ℝ) * y ≤ y / (1 + δ) ^ 2 := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + δ) ^ 2)]
          nlinarith only [h1d2, hδy, hδ0]
        have hy40 : 40 ≤ y := by nlinarith only [hδ0, hδ14, hδy]
        linarith only [hU_ge_div, hdiv, hy40]
      have hV_le : (V_hi : ℝ) ≤ y := Nat.floor_le (by positivity)
      by_cases hUV : U_hi ≤ V_hi
      · have hcast : ((V_hi - U_hi + 1 : ℕ) : ℝ) = (V_hi : ℝ) - (U_hi : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hUV, Nat.cast_one]
        have hdiff : y - y / (1 + δ) ^ 2 ≤ 3 * δ * y := by
          have h1 : y - y / (1 + δ) ^ 2 = ((2 * δ + δ ^ 2) / (1 + δ) ^ 2) * y := by
            field_simp [show (1 + δ) ^ 2 ≠ 0 by positivity]; ring
          have h2 : (2 * δ + δ ^ 2) / (1 + δ) ^ 2 ≤ 3 * δ := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith only [hδ0, hδ14]
          rw [h1]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
        nlinarith only [hcast, hU_ge, hU_ge_div, hV_le, hdiff, hδy, hδ0]
      · have hsub0 : V_hi - U_hi = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [hsub0, zero_add, Nat.cast_one]
        nlinarith only [hU_ge, hδy, hδ0]
    -- Bound the `goodDR` sum via `SeparatedBoxBoundBfi`.
    have hGood_b :
        ‖∑ bD ∈ goodDR,
          ∑ d ∈ (Finset.Icc bD.1.1 bD.1.2).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
          ∑ r ∈ (Finset.Icc bD.2.1 bD.2.2).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
            (γd d * γr r : ℂ) * centeredErrZ a X (d * r) F_good‖ ≤
        (1 / (4 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) := by
      -- For each `(bD, bM) ∈ goodDR × goodMK`, apply `hSep_b`!
      have hswap_good :
          ∑ bD ∈ goodDR,
            ∑ d ∈ (Finset.Icc bD.1.1 bD.1.2).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
            ∑ r ∈ (Finset.Icc bD.2.1 bD.2.2).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
              (γd d * γr r : ℂ) * centeredErrZ a X (d * r) F_good =
          ∑ bD ∈ goodDR, ∑ bM ∈ goodMK,
            ∑ d ∈ (Finset.Icc bD.1.1 bD.1.2).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
            ∑ r ∈ (Finset.Icc bD.2.1 bD.2.2).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
              (γd d * γr r : ℂ) * boxCenteredErrZ a (d * r) bM.1.1 bM.1.2 bM.2.1 bM.2.2
                (fun m => if m ∈ Finset.Icc bM.1.1 bM.1.2 then α m else 0)
                (fun k => if k ∈ Finset.Icc bM.2.1 bM.2.2 then β k else 0) := by
        refine Finset.sum_congr rfl fun bD _ => ?_
        have hinner : ∀ d ∈ (Finset.Icc bD.1.1 bD.1.2).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
            ∑ r ∈ (Finset.Icc bD.2.1 bD.2.2).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
              (γd d * γr r : ℂ) * centeredErrZ a X (d * r) F_good =
            ∑ bM ∈ goodMK, ∑ r ∈ (Finset.Icc bD.2.1 bD.2.2).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
              (γd d * γr r : ℂ) * boxCenteredErrZ a (d * r) bM.1.1 bM.1.2 bM.2.1 bM.2.2
                (fun m => if m ∈ Finset.Icc bM.1.1 bM.1.2 then α m else 0)
                (fun k => if k ∈ Finset.Icc bM.2.1 bM.2.2 then β k else 0) := by
          intro d _
          have hpt : ∀ r ∈ (Finset.Icc bD.2.1 bD.2.2).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
              (γd d * γr r : ℂ) * centeredErrZ a X (d * r) F_good =
              ∑ bM ∈ goodMK, (γd d * γr r : ℂ) * boxCenteredErrZ a (d * r) bM.1.1 bM.1.2 bM.2.1 bM.2.2
                (fun m => if m ∈ Finset.Icc bM.1.1 bM.1.2 then α m else 0)
                (fun k => if k ∈ Finset.Icc bM.2.1 bM.2.2 then β k else 0) := by
            intro r _
            rw [centeredErrZ_congr (fun n _ => hFgood_def n), centeredErrZ_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun bM hbM => ?_
            have hpM := hgoodMK_prop bM hbM
            rw [centeredErrZ_dirConv_eq_boxCenteredErrZ hpM.1 hpM.2.2.2.1 hpM.2.2.2.2.2.2.2.2.2.2.2.2.2
              (fun m hm => ite_eq_right hm) (fun k hk => ite_eq_right hk)]
          rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      rw [hswap_good]
      have heach : ∀ bD ∈ goodDR, ∀ bM ∈ goodMK,
          ‖∑ d ∈ (Finset.Icc bD.1.1 bD.1.2).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
           ∑ r ∈ (Finset.Icc bD.2.1 bD.2.2).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
             (γd d * γr r : ℂ) * boxCenteredErrZ a (d * r) bM.1.1 bM.1.2 bM.2.1 bM.2.2
               (fun m => if m ∈ Finset.Icc bM.1.1 bM.1.2 then α m else 0)
               (fun k => if k ∈ Finset.Icc bM.2.1 bM.2.2 then β k else 0)‖ ≤
          (X : ℝ) / (Real.log (X : ℝ)) ^ A_box := by
        intro bD hbD bM hbM
        obtain ⟨hM1_b, hMord_b, hM2_b, hK1_b, hKord_b, hK2_b, hM1_ge, hM2_le, hK1_ge, hK2_le,
          hK_lb_b, hK_ub_b, hMK_lb_b, hMK_ub_b⟩ := hgoodMK_prop bM hbM
        obtain ⟨hD1_b, hDord_b, hD2_b, hD_Ri, hR1_b, hRord_b, hR2_b, hR_Si, hD0_DR, hDR_Qv⟩ :=
          hgoodDR_prop bD hbD
        have h2i1 : (1 : ℝ) ≤ ((2 ^ i.1 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow i.1 2 (by decide)
        have h2vi1 : (1 : ℝ) ≤ ((2 ^ (v - i.1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow (v - i.1) 2 (by decide)
        have hD2_cap : (bD.1.2 : ℝ) ≤ (bM.2.1 : ℝ) / (X : ℝ) ^ (ε / 10) := by
          calc (bD.1.2 : ℝ) ≤ R_cap / ((2 ^ i.1 : ℕ) : ℝ) := hD_Ri
            _ ≤ R_cap := div_le_self (by positivity) h2i1
            _ = (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) := rfl
            _ ≤ (bM.2.1 : ℝ) / (X : ℝ) ^ (ε / 10) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hK1_ge) (by positivity)
        have hR2_cap : (bD.2.2 : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (bM.2.1 : ℝ) := by
          have hbK_le_8K : (bM.2.1 : ℝ) ≤ 8 * (K₁ : ℝ) := by
            exact_mod_cast (hKord_b.trans (hK2_le.trans hK₂))
          have hS_le : S_cap ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) := by
            dsimp only [S_cap, R_cap]
            rw [div_div_eq_mul_div, Real.rpow_add hX_pos]
            have h1 := mul_le_mul_of_nonneg_right hQ_ub_X (Real.rpow_nonneg hX_pos.le (ε / 10))
            exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
          have hK_div : (2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10)) / (K₁ : ℝ) ≤
              (16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10)) / (bM.2.1 : ℝ) := by
            rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (K₁ : ℝ)) (by positivity : (0 : ℝ) < (bM.2.1 : ℝ))]
            have hnn : 0 ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) := by positivity
            nlinarith only [hbK_le_8K, hnn]
          exact hR_Si.trans ((div_le_self (by positivity) h2vi1).trans (hS_le.trans hK_div))
        have hDR_lo : (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ ((bD.1.1 * bD.2.1 : ℕ) : ℝ) := by
          have h1 : D₀ / ((2 ^ v : ℕ) : ℝ) < ((bD.1.1 * bD.2.1 : ℕ) : ℝ) := by
            rw [div_lt_iff₀' (by positivity : (0 : ℝ) < ((2 ^ v : ℕ) : ℝ))]
            exact_mod_cast hD0_DR
          exact ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans hD₀_div_lb).trans h1.le
        have hDR_hi : ((bD.1.2 * bD.2.2 : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) := by
          have h2v1 : (1 : ℝ) ≤ ((2 ^ v : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow v 2 (by decide)
          have h1 : ((bD.1.2 * bD.2.2 : ℕ) : ℝ) ≤ (Qv : ℝ) := by exact_mod_cast hDR_Qv
          exact h1.trans ((Nat.floor_le (by positivity)).trans ((div_le_self (by positivity) h2v1).trans hQ_ub_X))
        have hL_pos : 0 < (Real.log (X : ℝ)) ^ B_L := Real.rpow_pos_of_pos hlogX_pos B_L
        refine hSep_b X hX_sep bM.1.1 bM.1.2 bM.2.1 bM.2.2 bD.1.1 bD.1.2 bD.2.1 bD.2.2
          hM1_b hMord_b hM2_b hK1_b hKord_b hK2_b hK_lb_b hK_ub_b hMK_lb_b hMK_ub_b
          hD1_b hDord_b hD2_b hR1_b hRord_b hR2_b hD2_cap hR2_cap hDR_lo hDR_hi
          (fun m => if m ∈ Finset.Icc bM.1.1 bM.1.2 then α m else 0)
          (fun k => if k ∈ Finset.Icc bM.2.1 bM.2.2 then β k else 0)
          γd γr
          (fun m hm => ite_eq_right hm)
          (fun m hm => by
            rw [ite_eq_left hm]
            exact hα_norm m (Finset.mem_Icc.mpr ⟨hM1_ge.trans (Finset.mem_Icc.mp hm).1,
              (Finset.mem_Icc.mp hm).2.trans hM2_le⟩))
          (fun k hk => ite_eq_right hk)
          (fun k hk => by
            rw [ite_eq_left hk]
            exact hβ_norm k (Finset.mem_Icc.mpr ⟨hK1_ge.trans (Finset.mem_Icc.mp hk).1,
              (Finset.mem_Icc.mp hk).2.trans hK2_le⟩))
          (fun k hk => by split_ifs <;> simp [hβ_P k hk])
          (hasLogSW_mono_K hK1_ge hL_pos (hβ_sw.restrict_Icc hL_pos))
          hγd_le hγr_le
      -- Count `goodDR.card * goodMK.card ≤ 10000 * L_X^(12 * C_sh_4 + 4)`!
      have hcard_MK : (goodMK.card : ℝ) ≤ 100 * (1 / δ) * L_X ^ 2 := by
        have hM2_le8X : (M₂ : ℝ) ≤ 8 * (X : ℝ) := by
          have : M₂ ≤ 8 * X := hM₂.trans (Nat.mul_le_mul_left 8 ((Nat.le_mul_of_pos_right M₁ hK₁).trans hMK_ub))
          exact_mod_cast this
        have hK2_le8X : (K₂ : ℝ) ≤ 8 * (X : ℝ) := by
          have : K₂ ≤ 8 * X := hK₂.trans (Nat.mul_le_mul_left 8 ((Nat.le_mul_of_pos_left K₁ hM₁).trans hMK_ub))
          exact_mod_cast this
        have hlog8 : Real.log (8 * (X : ℝ)) ≤ 3 + Real.log (X : ℝ) := by
          rw [Real.log_mul (by norm_num) hX_pos.ne']
          have : Real.log 8 = 3 * Real.log 2 := by
            rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
          linarith only [this, Real.log_two_lt_d9]
        have hlogK : 1 + Real.log (max 1 (K₂ : ℝ)) ≤ 2 * L_X := by
          have h1 : max (1 : ℝ) (K₂ : ℝ) ≤ 8 * (X : ℝ) := max_le (by linarith only [hX1]) hK2_le8X
          have h2 := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h1
          rw [hLX_def]; linarith only [h2, hlog8, hlogX_20000]
        have hlogM : 1 + Real.log (max 1 (M₂ : ℝ)) ≤ 2 * L_X := by
          have h1 : max (1 : ℝ) (M₂ : ℝ) ≤ 8 * (X : ℝ) := max_le (by linarith only [hX1]) hM2_le8X
          have h2 := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h1
          rw [hLX_def]; linarith only [h2, hlog8, hlogX_20000]
        have hinvδ_ge1 : 1 ≤ 1 / δ := (one_le_div hδ0).mpr (by linarith only [hδ14])
        have hF1 : (2 / δ) * (1 + Real.log (max 1 (K₂ : ℝ))) + 4 ≤ 10 * (1 / δ) * L_X := by
          have h2d : 0 ≤ 2 / δ := by positivity
          have hmul : (2 / δ) * (1 + Real.log (max 1 (K₂ : ℝ))) ≤ (2 / δ) * (2 * L_X) :=
            mul_le_mul_of_nonneg_left hlogK h2d
          have h4le : (4 : ℝ) ≤ 6 * (1 / δ) * L_X := by nlinarith only [hinvδ_ge1, hLX_ge]
          linarith only [hmul, h4le, show (2 / δ) * (2 * L_X) = 4 * (1 / δ) * L_X by ring]
        have hF2 : 2 * (1 + Real.log (max 1 (M₂ : ℝ))) + 4 ≤ 10 * L_X := by
          linarith only [hlogM, hLX_ge]
        calc (goodMK.card : ℝ)
            ≤ (10 * (1 / δ) * L_X) * (10 * L_X) :=
              hgoodMK_card.trans (mul_le_mul hF1 hF2
                (by have := Real.log_nonneg (le_max_left (1 : ℝ) (M₂ : ℝ)); positivity) (by positivity))
          _ = 100 * (1 / δ) * L_X ^ 2 := by ring
      have hcard_DR : (goodDR.card : ℝ) ≤ 100 * (1 / δ) ^ 2 * L_X ^ 2 := by
        have h2i1 : (1 : ℝ) ≤ ((2 ^ i.1 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow i.1 2 (by decide)
        have h2vi1 : (1 : ℝ) ≤ ((2 ^ (v - i.1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow (v - i.1) 2 (by decide)
        have hR_leX : R_cap / ((2 ^ i.1 : ℕ) : ℝ) ≤ (X : ℝ) := by
          calc R_cap / ((2 ^ i.1 : ℕ) : ℝ) ≤ R_cap := div_le_self (by positivity) h2i1
            _ = (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) := rfl
            _ ≤ (K₁ : ℝ) := div_le_self (Nat.cast_nonneg _) (Real.one_le_rpow hX1 (by positivity))
            _ ≤ (X : ℝ) := hK_ub.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one _))
        have hS_leX : S_cap / ((2 ^ (v - i.1) : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
          have hQ_le2X : Q ≤ 2 * (X : ℝ) :=
            hQ_ub_X.trans (mul_le_mul_of_nonneg_left
              ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num))
          calc S_cap / ((2 ^ (v - i.1) : ℕ) : ℝ) ≤ S_cap := div_le_self (by positivity) h2vi1
            _ = Q / R_cap := rfl
            _ ≤ Q := div_le_self (by positivity) hR_cap1
            _ ≤ 2 * (X : ℝ) := hQ_le2X
        have hlog2X : 1 + Real.log (2 * (X : ℝ)) ≤ 2 * L_X := by
          rw [Real.log_mul (by norm_num) hX_pos.ne']
          rw [hLX_def]; linarith only [Real.log_two_lt_d9, hlogX_20000]
        have hlogR : 1 + Real.log (max 1 (max (R_cap / ((2 ^ i.1 : ℕ) : ℝ)) 1)) ≤ 2 * L_X := by
          have h1 : max (1 : ℝ) (max (R_cap / ((2 ^ i.1 : ℕ) : ℝ)) 1) ≤ 2 * (X : ℝ) :=
            max_le (by linarith only [hX1]) (max_le (by linarith only [hR_leX, hX_pos]) (by linarith only [hX1]))
          have h2 := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h1
          linarith only [h2, hlog2X]
        have hlogS : 1 + Real.log (max 1 (max (S_cap / ((2 ^ (v - i.1) : ℕ) : ℝ)) 1)) ≤ 2 * L_X := by
          have h1 : max (1 : ℝ) (max (S_cap / ((2 ^ (v - i.1) : ℕ) : ℝ)) 1) ≤ 2 * (X : ℝ) :=
            max_le (by linarith only [hX1]) (max_le hS_leX (by linarith only [hX1]))
          have h2 := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h1
          linarith only [h2, hlog2X]
        have hinvδ_ge1 : 1 ≤ 1 / δ := (one_le_div hδ0).mpr (by linarith only [hδ14])
        have hFR : (2 / δ) * (1 + Real.log (max 1 (max (R_cap / ((2 ^ i.1 : ℕ) : ℝ)) 1))) + 4 ≤ 10 * (1 / δ) * L_X := by
          have hmul : (2 / δ) * (1 + Real.log (max 1 (max (R_cap / ((2 ^ i.1 : ℕ) : ℝ)) 1))) ≤ (2 / δ) * (2 * L_X) :=
            mul_le_mul_of_nonneg_left hlogR (by positivity)
          have h4le : (4 : ℝ) ≤ 6 * (1 / δ) * L_X := by nlinarith only [hinvδ_ge1, hLX_ge]
          linarith only [hmul, h4le, show (2 / δ) * (2 * L_X) = 4 * (1 / δ) * L_X by ring]
        have hFS : (2 / δ) * (1 + Real.log (max 1 (max (S_cap / ((2 ^ (v - i.1) : ℕ) : ℝ)) 1))) + 4 ≤ 10 * (1 / δ) * L_X := by
          have hmul : (2 / δ) * (1 + Real.log (max 1 (max (S_cap / ((2 ^ (v - i.1) : ℕ) : ℝ)) 1))) ≤ (2 / δ) * (2 * L_X) :=
            mul_le_mul_of_nonneg_left hlogS (by positivity)
          have h4le : (4 : ℝ) ≤ 6 * (1 / δ) * L_X := by nlinarith only [hinvδ_ge1, hLX_ge]
          linarith only [hmul, h4le, show (2 / δ) * (2 * L_X) = 4 * (1 / δ) * L_X by ring]
        calc (goodDR.card : ℝ)
            ≤ (10 * (1 / δ) * L_X) * (10 * (1 / δ) * L_X) :=
              hgoodDR_card.trans (mul_le_mul hFR hFS
                (by have := Real.log_nonneg (le_max_left (1 : ℝ) (max (S_cap / ((2 ^ (v - i.1) : ℕ) : ℝ)) 1)); positivity)
                (by positivity))
          _ = 100 * (1 / δ) ^ 2 * L_X ^ 2 := by ring
      have htri_good :
          ‖∑ bD ∈ goodDR, ∑ bM ∈ goodMK,
            ∑ d ∈ (Finset.Icc bD.1.1 bD.1.2).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs),
            ∑ r ∈ (Finset.Icc bD.2.1 bD.2.2).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs),
              (γd d * γr r : ℂ) * boxCenteredErrZ a (d * r) bM.1.1 bM.1.2 bM.2.1 bM.2.2
                (fun m => if m ∈ Finset.Icc bM.1.1 bM.1.2 then α m else 0)
                (fun k => if k ∈ Finset.Icc bM.2.1 bM.2.2 then β k else 0)‖ ≤
          (goodDR.card : ℝ) * (goodMK.card : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) := by
        calc _ ≤ ∑ bD ∈ goodDR, ‖∑ bM ∈ goodMK, _‖ := norm_sum_le _ _
          _ ≤ ∑ bD ∈ goodDR, ∑ bM ∈ goodMK, ‖_‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
          _ ≤ ∑ _bD ∈ goodDR, ∑ _bM ∈ goodMK, ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) :=
              Finset.sum_le_sum fun bD hbD => Finset.sum_le_sum fun bM hbM => heach bD hbD bM hbM
          _ = (goodDR.card : ℝ) * (goodMK.card : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
      refine htri_good.trans ?_
      have hv_LX : ((v + 1 : ℕ) : ℝ) ≤ 2 * L_X := by linarith only [hv1_le, hlogx_le_LX]
      have hpowA15_le : (Real.log x) ^ (A + 15) ≤ L_X ^ (⌈A⌉₊ + 15) := by
        calc (Real.log x) ^ (A + 15) ≤ (Real.log x) ^ ((⌈A⌉₊ + 15 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_20000, hlogX_le])
                (by push_cast; linarith only [Nat.le_ceil A])
          _ = (Real.log x) ^ (⌈A⌉₊ + 15) := Real.rpow_natCast _ _
          _ ≤ L_X ^ (⌈A⌉₊ + 15) := pow_le_pow_left₀ hlogx_pos.le hlogx_le_LX _
      have hinvδ_eq : 1 / δ = L_X ^ (4 * C_sh_4) := by dsimp only [δ]; rw [hC_sh]; field_simp
      rw [show (1 / (4 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) =
          x / (4 * ((v + 1 : ℕ) : ℝ) * (Real.log x) ^ (A + 15)) by ring,
        le_div_iff₀ (by positivity)]
      have hL_to_logX : L_X ^ (12 * C_sh_4 + ⌈A⌉₊ + 20) ≤ (Real.log (X : ℝ)) ^ (12 * C_sh_4 + ⌈A⌉₊ + 21) := by
        rw [hLX_def, add_comm 1]
        refine add_one_pow_le_pow_succ (by linarith only [hlogX_20000]) ?_
        have hle : 12 * C_sh_4 + ⌈A⌉₊ + 20 ≤ A_box_nat + 100 := by omega
        exact (by exact_mod_cast hle : ((12 * C_sh_4 + ⌈A⌉₊ + 20 : ℕ) : ℝ) ≤ ((A_box_nat + 100 : ℕ) : ℝ)).trans hlogX_Abox
      have h80k : 80000 * (Real.log (X : ℝ)) ^ (12 * C_sh_4 + ⌈A⌉₊ + 21) ≤ (Real.log (X : ℝ)) ^ A_box := by
        have hAbox_eq : (Real.log (X : ℝ)) ^ A_box = (Real.log (X : ℝ)) ^ A_box_nat := Real.rpow_natCast _ _
        rw [hAbox_eq]
        have hexp : 12 * C_sh_4 + ⌈A⌉₊ + 21 + 2 ≤ A_box_nat := by omega
        have hpow_le := pow_le_pow_right₀ (a := Real.log (X : ℝ)) (by linarith only [hlogX_20000]) hexp
        have hsq : (80000 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_20000]
        have hnn : 0 ≤ (Real.log (X : ℝ)) ^ (12 * C_sh_4 + ⌈A⌉₊ + 21) := pow_nonneg hlogX_pos.le _
        have h1 : 80000 * (Real.log (X : ℝ)) ^ (12 * C_sh_4 + ⌈A⌉₊ + 21) ≤
            (Real.log (X : ℝ)) ^ (12 * C_sh_4 + ⌈A⌉₊ + 21 + 2) := by
          rw [pow_add _ (12 * C_sh_4 + ⌈A⌉₊ + 21) 2]; nlinarith only [hsq, hnn]
        exact h1.trans hpow_le
      have hcard_prod : (goodDR.card : ℝ) * (goodMK.card : ℝ) ≤
          (100 * (1 / δ) ^ 2 * L_X ^ 2) * (100 * (1 / δ) * L_X ^ 2) :=
        mul_le_mul hcard_DR hcard_MK (Nat.cast_nonneg _) (by positivity)
      have hfac4 : 4 * ((v + 1 : ℕ) : ℝ) * (Real.log x) ^ (A + 15) ≤ 4 * (2 * L_X) * L_X ^ (⌈A⌉₊ + 15) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv_LX (by norm_num)) hpowA15_le
          (Real.rpow_pos_of_pos hlogx_pos _).le (by positivity)
      calc (goodDR.card : ℝ) * (goodMK.card : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) *
              (4 * ((v + 1 : ℕ) : ℝ) * (Real.log x) ^ (A + 15))
          ≤ (100 * (1 / δ) ^ 2 * L_X ^ 2) * (100 * (1 / δ) * L_X ^ 2) *
              ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) * (4 * (2 * L_X) * L_X ^ (⌈A⌉₊ + 15)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcard_prod (div_nonneg hX_pos.le (Real.rpow_pos_of_pos hlogX_pos _).le))
              hfac4 (by positivity) (by positivity)
        _ = (80000 * L_X ^ (12 * C_sh_4 + ⌈A⌉₊ + 20)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) := by
            rw [hinvδ_eq]
            have hpow : (L_X ^ (4 * C_sh_4)) ^ 2 * L_X ^ 2 * L_X ^ (4 * C_sh_4) * L_X ^ 2 * L_X * L_X ^ (⌈A⌉₊ + 15) =
                L_X ^ (12 * C_sh_4 + ⌈A⌉₊ + 20) := by
              rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_succ, ← pow_add]
              congr 1; ring
            calc (100 * (L_X ^ (4 * C_sh_4)) ^ 2 * L_X ^ 2) * (100 * L_X ^ (4 * C_sh_4) * L_X ^ 2) *
                  ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) * (4 * (2 * L_X) * L_X ^ (⌈A⌉₊ + 15))
                = 80000 * ((L_X ^ (4 * C_sh_4)) ^ 2 * L_X ^ 2 * L_X ^ (4 * C_sh_4) * L_X ^ 2 * L_X *
                    L_X ^ (⌈A⌉₊ + 15)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) := by ring
              _ = (80000 * L_X ^ (12 * C_sh_4 + ⌈A⌉₊ + 20)) * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) := by rw [hpow]
        _ ≤ (Real.log (X : ℝ)) ^ A_box * ((X : ℝ) / (Real.log (X : ℝ)) ^ A_box) :=
            mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hL_to_logX (by norm_num)).trans h80k) (by positivity)
        _ = (X : ℝ) := mul_div_cancel₀ _ (Real.rpow_pos_of_pos hlogX_pos A_box).ne'
        _ ≤ x := hX_le_x
    have hadd := add_le_add (add_le_add hGood_b hLow_b) hHigh_b
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (hadd.trans ?_)
    have heq : (1 / (4 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
        ((1 / (8 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
         (2 * x ^ ((4 : ℝ) / 7 - ε)) * ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2) +
        ((1 / (8 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
         (2 * x ^ ((4 : ℝ) / 7 - ε)) * ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2) =
        (1 / (4 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
        (1 / (4 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
        2 * (2 * x ^ ((4 : ℝ) / 7 - ε)) * ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2 := by
      have hv1 : ((v + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hv1]; ring
    exact heq.le
  -- Step 5: Combine `F_good` (summed over `v + 1` slices) + `F_tail`!
  have hBound_good :
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F_good‖ ≤
        (9 / 16 : ℝ) * (x / (Real.log x) ^ (A + 15)) := by
    rw [hsum_slices]
    have h1 : ‖∑ i : Fin (v + 1), ∑ d' ∈ S_d, (f_sl i d' : ℂ) * centeredErrZ a X d' F_good‖ ≤
        ((v + 1 : ℕ) : ℝ) *
          ((1 / (4 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
           (1 / (4 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
           2 * (2 * x ^ ((4 : ℝ) / 7 - ε)) * ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2) := by
      calc _ ≤ ∑ i : Fin (v + 1), ‖∑ d' ∈ S_d, (f_sl i d' : ℂ) * centeredErrZ a X d' F_good‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin (v + 1), _ := Finset.sum_le_sum fun i _ => hslice_bound i
        _ = ((v + 1 : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hv1_ne : ((v + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrew : ((v + 1 : ℕ) : ℝ) *
          ((1 / (4 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
           (1 / (4 * ((v + 1 : ℕ) : ℝ))) * (x / (Real.log x) ^ (A + 15)) +
           2 * (2 * x ^ ((4 : ℝ) / 7 - ε)) * ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2) =
        (1 / 2 : ℝ) * (x / (Real.log x) ^ (A + 15)) +
        2 * ((v + 1 : ℕ) : ℝ) * (2 * x ^ ((4 : ℝ) / 7 - ε)) *
          ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2 := by
      field_simp [hv1_ne]; ring
    have hna : 2 * ((v + 1 : ℕ) : ℝ) * (2 * x ^ ((4 : ℝ) / 7 - ε)) *
          ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2 ≤
        (1 / 16 : ℝ) * (x / (Real.log x) ^ (A + 15)) := by
      calc _ ≤ 2 * (2 * Real.log x) * (2 * x ^ ((4 : ℝ) / 7 - ε)) *
              ((a.natAbs.divisors.card : ℝ) ^ 5 + 1) * (1 + Real.log x) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv1_le (by norm_num))
                  (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hx_pos _).le))
                (add_nonneg (pow_nonneg (Nat.cast_nonneg _) 5) zero_le_one))
              (sq_nonneg _)
        _ ≤ (1 / 16 : ℝ) * (x / (Real.log x) ^ (A + 15)) := hNa_tail
    linarith only [h1, hrew, hna]
  rw [hsplit_mk]
  have htri := norm_add_le
    (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F_good)
    (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F_tail)
  have hnn : 0 ≤ x / (Real.log x) ^ (A + 15) := by positivity
  linarith only [htri, hBound_good, hBound_tail, hnn]

/-- Predicated Layer 2A reduction: preserves any pointwise support predicate `P_k X k` on `β`
through hyperbola and `(d, r)` box separation with ZERO `X^η` loss! -/
theorem typeII_of_separated_box_bound_pred (P_k : ℕ → ℕ → Prop) (a : ℤ) (ha : a ≠ 0) (ε A : ℝ)
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) (hA : 0 < A)
    (hSep : ∀ A_box : ℝ, 1 ≤ A_box → ∃ B_L : ℝ, 1 ≤ B_L ∧ SeparatedBoxBoundBfiPred P_k a ε A_box B_L) :
    ∃ B_L : ℝ, 1 ≤ B_L ∧ TypeIIBilBoundBfiPredAt P_k a ε A B_L :=
  typeII_of_separated_box_bound_pred_at P_k a ha ε A hε hε_le hA
    (hSep _ (by exact_mod_cast (by omega : 1 ≤ 12 * (⌈A⌉₊ + 2500) + ⌈A⌉₊ + 40)))

/-- Complete unconditional Layer 2A reduction: given `SeparatedBoxBoundBfi` for arbitrary
log-saving exponent `A_box ≥ 1`, `TypeIIBilBoundBfiAt a ε A B_L` holds unconditionally with ZERO `X^η` loss! -/
theorem typeII_of_separated_box_bound (a : ℤ) (ha : a ≠ 0) (ε A : ℝ)
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) (hA : 0 < A)
    (hSep : ∀ A_box : ℝ, 1 ≤ A_box → ∃ B_L : ℝ, 1 ≤ B_L ∧ SeparatedBoxBoundBfi a ε A_box B_L) :
    ∃ B_L : ℝ, 1 ≤ B_L ∧ TypeIIBilBoundBfiAt a ε A B_L := by
  obtain ⟨B_L, hBL1, hT⟩ := typeII_of_separated_box_bound_pred (fun _ _ => True) a ha ε A hε hε_le hA
    (fun A_box hAb => by
      obtain ⟨B_L, hBL1, X₀, hX₀, hS⟩ := hSep A_box hAb
      exact ⟨B_L, hBL1, X₀, hX₀, fun X hX M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 α β γd γr ha1 ha2 hb1 hb2 _ hb3 hd1 hr1 =>
        hS X hX M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 α β γd γr ha1 ha2 hb1 hb2 hb3 hd1 hr1⟩)
  refine ⟨B_L, hBL1, fun b_bv hb => ?_⟩
  obtain ⟨X₀, hX₀, hTb⟩ := hT b_bv hb
  exact ⟨X₀, hX₀, fun x Q w hx h1 h2 h3 v h4 M₁ M₂ K₁ K₂ α β h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 =>
    hTb x Q w hx h1 h2 h3 v h4 M₁ M₂ K₁ K₂ α β h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 (fun _ h => (h trivial).elim) h19⟩

end
end Bfi47
