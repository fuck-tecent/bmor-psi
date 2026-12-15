import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsAnyResolution
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsBesselAnalytic
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsDiLargeSieve
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSingletonWeil
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdCore

/-!
# Holomorphic & Regular Spectral Channel Bounds for SCS (`ScsRegularSpectral`)

Defines the unified canonical bilinear Kuznetsov sum `scsCanonBilin` and bounds:
1. Full-interval `[1, N]` dyadic large sieves (`scs_di_regular_large_sieve_Icc`, `scs_hol_cost_sum_Icc`),
2. Holomorphic channel (`scs_hol_channel_sum_le`: exact `0` for `ε = -1`, `O(X)` geometric sum for `ε = +1`),
3. Regular spectral channel (`scs_reg_channel_sum_le`): high-`j` decay via `r7_kernel_decay_iter`,
   small-`|t| < 1/2` trivial bound, and sharp `|t| ≥ 1/2` bound via `r7BesselK_sharp_decomp` +
   `vdc_second_deriv` in `u`!
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter MeasureTheory Set Real Complex
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window

/-! ### 1. Canonical Bilinear Kuznetsov Sum and Spectral Channel Split -/

/-- Unified canonical bilinear Kuznetsov sum with `prodCoeff` right coefficients and `φ(log(w/X))` kernel. -/
def scsCanonBilin (A_set : Finset ℕ) (m₀ s_cusp h₁ : ℕ) (ε : ℤ) (X : ℝ)
    (Φ W : ℝ → ℂ) (K_d L_d : ℝ) (W_a : ℕ → ℂ) (φ : ℝ → ℂ) : ℂ :=
  ∑ a ∈ A_set, W_a a *
    ∑ n ∈ Finset.Icc 1 ⌊4 * K_d * L_d⌋₊,
      Bfi47Spec.Watt.prodCoeff 1 Φ W K_d L_d n *
        BilateralLocal.geom (a * m₀) s_cusp ε (fun w => φ (Real.log (w / X))) h₁ n

/-- Channel split of `scsCanonBilin` via `scs_any_formula_split` at each `a ∈ A_set`. -/
theorem scsCanonBilin_split_le {A_set : Finset ℕ} {m₀ s_cusp h₁ : ℕ} {ε : ℤ} {X K_d L_d A_res : ℝ}
    {Φ W φ : ℝ → ℂ} {W_a : ℕ → ℂ}
    (hm₀ : 0 < m₀) (hs : 0 < s_cusp) (hh₁ : 0 < h₁) (hX : 0 < X)
    (hA_pos : ∀ a ∈ A_set, 0 < a)
    (hφ : ContDiff ℝ ∞ φ) (hsupp : Function.support φ ⊆ Set.Icc (-8 : ℝ) 8)
    (P : ∀ (a : ℕ) (ha : a ∈ A_set),
      haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') hs.ne'⟩
      ScsAnyRes (a * m₀) s_cusp ε A_res) :
    let S_R : Finset ℕ := Finset.Icc 1 ⌊4 * K_d * L_d⌋₊
    let cR : ℕ → ℂ := Bfi47Spec.Watt.prodCoeff 1 Φ W K_d L_d
    ‖scsCanonBilin A_set m₀ s_cusp h₁ ε X Φ W K_d L_d W_a φ‖ ≤
      (∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_hol j‖) +
      (∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_reg j‖) +
      ‖∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        W_a a.1 * ∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_exc 0‖ := by
  intro S_R cR
  have hSR : ∀ n ∈ S_R, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hSL : ∀ m ∈ ({h₁} : Finset ℕ), 0 < m := fun m hm => by rw [Finset.mem_singleton.mp hm]; exact hh₁
  have hrew : scsCanonBilin A_set m₀ s_cusp h₁ ε X Φ W K_d L_d W_a φ =
      (∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        W_a a.1 * ∑' j : ℕ, ∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_hol j) +
      (∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        W_a a.1 * ∑' j : ℕ, ∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_reg j) +
      (∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        W_a a.1 * ∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_exc 0) := by
    unfold scsCanonBilin
    rw [← Finset.sum_attach A_set, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2
    let _ := Pa.mΩ
    have hsp := (scs_any_formula_split Pa hX hφ hsupp hSL hSR (fun _ => 1) cR).2.2.2
    simp only [Finset.sum_singleton, map_one, one_mul] at hsp
    rw [hsp]; ring
  rw [hrew]
  refine (norm_add_le _ _).trans ?_
  have h12 := norm_add_le
    (∑ a ∈ A_set.attach,
      haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
      let Pa := P a.1 a.2
      let _ := Pa.mΩ
      W_a a.1 * ∑' j : ℕ, ∫ i, r7SpectralIntegral X φ (Pa.K i) *
        (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_hol j)
    (∑ a ∈ A_set.attach,
      haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
      let Pa := P a.1 a.2
      let _ := Pa.mΩ
      W_a a.1 * ∑' j : ℕ, ∫ i, r7SpectralIntegral X φ (Pa.K i) *
        (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_reg j)
  have hhol_le :
      ‖∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        W_a a.1 * ∑' j : ℕ, ∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_hol j‖ ≤
      ∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_hol j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2
    let _ := Pa.mΩ
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hsum : Summable (fun j : ℕ => ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
        (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_hol j‖)
    · exact norm_tsum_le_tsum_norm hsum
    · exfalso; apply hsum
      have hint_tot := (scs_any_formula_split Pa hX hφ hsupp hSL hSR (fun _ => 1) cR).1
      have hfin : (∑' j : ℕ, ∫⁻ i, ‖r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i)‖ₑ ∂Pa.μ_hol j) < ⊤ := by
        have h1 := hint_tot.2
        rw [HasFiniteIntegral, lintegral_sum_measure] at h1
        refine lt_of_le_of_lt ?_ h1
        refine tsum_le_tsum fun j => ?_
        exact lintegral_mono' (Measure.le_add_right (Measure.le_add_right le_rfl)) le_rfl
      have hterm_fin : ∀ j : ℕ, (∫⁻ i, ‖r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i)‖ₑ ∂Pa.μ_hol j) ≠ ⊤ := fun j =>
        ne_top_of_le_ne_top hfin.ne (Summable.le_tsum (f := fun k : ℕ => ∫⁻ i, ‖r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i)‖ₑ ∂Pa.μ_hol k)
          CompleteLattice.summable j fun _ _ => bot_le)
      have hsumm_real : Summable (fun j : ℕ => (∫⁻ i, ‖r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i)‖ₑ ∂Pa.μ_hol j).toReal) :=
        ENNReal.summable_toReal hfin.ne
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hsumm_real
      have h1 := norm_integral_le_integral_norm (f := fun i => r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i)) (μ := Pa.μ_hol j)
      refine h1.trans ?_
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)]
      · refine ENNReal.toReal_mono (hterm_fin j) ?_
        exact lintegral_mono fun i => by rw [ofReal_norm]
      · have hle_j : Pa.μ_hol j ≤ Measure.sum (fun k => Pa.μ_hol k + Pa.μ_reg k + Pa.μ_exc k) :=
          (Measure.le_add_right (Measure.le_add_right le_rfl)).trans
            (Measure.le_sum (fun k => Pa.μ_hol k + Pa.μ_reg k + Pa.μ_exc k) j)
        exact (hint_tot.aestronglyMeasurable.mono_measure hle_j).norm
  have hreg_le :
      ‖∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        W_a a.1 * ∑' j : ℕ, ∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_reg j‖ ≤
      ∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_reg j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2
    let _ := Pa.mΩ
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hint_tot := (scs_any_formula_split Pa hX hφ hsupp hSL hSR (fun _ => 1) cR).1
    have hfin : (∑' j : ℕ, ∫⁻ i, ‖r7SpectralIntegral X φ (Pa.K i) *
        (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i)‖ₑ ∂Pa.μ_reg j) < ⊤ := by
      have h1 := hint_tot.2
      rw [HasFiniteIntegral, lintegral_sum_measure] at h1
      refine lt_of_le_of_lt ?_ h1
      refine tsum_le_tsum fun j => ?_
      exact lintegral_mono' (Measure.le_add_right (Measure.le_add_left le_rfl)) le_rfl
    have hterm_fin : ∀ j : ℕ, (∫⁻ i, ‖r7SpectralIntegral X φ (Pa.K i) *
        (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i)‖ₑ ∂Pa.μ_reg j) ≠ ⊤ := fun j =>
      ne_top_of_le_ne_top hfin.ne (Summable.le_tsum (f := fun k : ℕ => ∫⁻ i, ‖r7SpectralIntegral X φ (Pa.K i) *
        (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i)‖ₑ ∂Pa.μ_reg k)
        CompleteLattice.summable j fun _ _ => bot_le)
    have hsumm : Summable (fun j : ℕ => ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
        (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' S_R cR 0 i) ∂Pa.μ_reg j‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (ENNReal.summable_toReal hfin.ne)
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)]
      · exact ENNReal.toReal_mono (hterm_fin j) (lintegral_mono fun i => by rw [ofReal_norm])
      · have hle_j : Pa.μ_reg j ≤ Measure.sum (fun k => Pa.μ_hol k + Pa.μ_reg k + Pa.μ_exc k) :=
          (Measure.le_add_right (Measure.le_add_left le_rfl)).trans
            (Measure.le_sum (fun k => Pa.μ_hol k + Pa.μ_reg k + Pa.μ_exc k) j)
        exact (hint_tot.aestronglyMeasurable.mono_measure hle_j).norm
    exact norm_tsum_le_tsum_norm hsumm
  linarith

/-! ### 2. Full-Interval `[1, N]` Dyadic Large Sieves (`μ_reg` and `μ_hol`) -/

/-- Dyadic partition of `Finset.Icc 1 N` (`1 ≤ N`) into `L = Nat.log 2 N + 1` disjoint blocks `S_k ⊆ Icc (2^k) (2 * 2^k)`. -/
def scsDyadBlock (N k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => 2 ^ k ≤ n ∧ n < 2 ^ (k + 1))

theorem scsDyadBlock_subset_Icc (N k : ℕ) : scsDyadBlock N k ⊆ Finset.Icc (2 ^ k) (2 * 2 ^ k) := fun n hn => by
  have h := (Finset.mem_filter.mp hn).2
  exact Finset.mem_Icc.mpr ⟨h.1, by rw [pow_succ'] at h; omega⟩

theorem scsDyadBlock_pairwiseDisjoint (N : ℕ) :
    Set.PairwiseDisjoint (Finset.range (Nat.log 2 N + 1) : Set ℕ) (scsDyadBlock N) := fun k₁ _ k₂ _ hne => by
  change Disjoint (scsDyadBlock N k₁) (scsDyadBlock N k₂)
  rw [Finset.disjoint_left]; intro n h1 h2
  have hb1 := (Finset.mem_filter.mp h1).2
  have hb2 := (Finset.mem_filter.mp h2).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
    omega

theorem scsDyadBlock_biUnion (N : ℕ) :
    (Finset.range (Nat.log 2 N + 1)).biUnion (scsDyadBlock N) = Finset.Icc 1 N := by
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_range, scsDyadBlock, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hn, _⟩; exact hn
  · intro hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    refine ⟨Nat.log 2 n, Nat.lt_succ_of_le (Nat.log_mono_right hnN), hn,
      Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) n⟩

theorem sum_coeffSq_scsDyadBlock (N : ℕ) (c : ℕ → ℂ) :
    (∑ k ∈ Finset.range (Nat.log 2 N + 1), coeffSq (scsDyadBlock N k) c) = coeffSq (Finset.Icc 1 N) c := by
  unfold coeffSq
  rw [← Finset.sum_biUnion (scsDyadBlock_pairwiseDisjoint N), scsDyadBlock_biUnion N]

/-- Cauchy–Schwarz packet split across the `L = Nat.log 2 N + 1` dyadic blocks of `Icc 1 N`. -/
theorem norm_sq_packet_Icc_le_sum_dyad {Ω : Type} (B : Ω → ℕ → ℂ) (N : ℕ) (c : ℕ → ℂ) (i : Ω) :
    ‖packet B (Finset.Icc 1 N) c 0 i‖ ^ 2 ≤
      ((Nat.log 2 N + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (Nat.log 2 N + 1), ‖packet B (scsDyadBlock N k) c 0 i‖ ^ 2 := by
  have heq : packet B (Finset.Icc 1 N) c 0 i =
      ∑ k ∈ Finset.range (Nat.log 2 N + 1), packet B (scsDyadBlock N k) c 0 i := by
    unfold packet
    rw [← scsDyadBlock_biUnion N, Finset.sum_biUnion (scsDyadBlock_pairwiseDisjoint N)]
  rw [heq]
  calc ‖∑ k ∈ Finset.range (Nat.log 2 N + 1), packet B (scsDyadBlock N k) c 0 i‖ ^ 2
      ≤ (∑ k ∈ Finset.range (Nat.log 2 N + 1), ‖packet B (scsDyadBlock N k) c 0 i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ k ∈ Finset.range (Nat.log 2 N + 1), (1 : ℝ) * ‖packet B (scsDyadBlock N k) c 0 i‖) ^ 2 := by
        simp only [one_mul]
    _ ≤ (∑ _k ∈ Finset.range (Nat.log 2 N + 1), (1 : ℝ) ^ 2) *
          (∑ k ∈ Finset.range (Nat.log 2 N + 1), ‖packet B (scsDyadBlock N k) c 0 i‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (Nat.log 2 N + 1), ‖packet B (scsDyadBlock N k) c 0 i‖ ^ 2 := by
        simp

private theorem scs_integrable_finset_sum_R {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun x => ∑ k ∈ s, f k x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ k ∈ insert a s, f k x) = fun x => f a x + ∑ k ∈ s, f k x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem scs_integral_finset_sum_R {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    (∫ x, (∑ k ∈ s, f k x) ∂μ) = ∑ k ∈ s, ∫ x, f k x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun x => ∑ k ∈ insert a s, f k x) = fun x => f a x + ∑ k ∈ s, f k x := by
      funext x; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s)) (scs_integrable_finset_sum_R s fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

/-- Full-interval `[1, N]` regular large sieve for `ScsAnyRes r s ε A`. -/
theorem scs_di_regular_large_sieve_Icc {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_di : ℝ, 0 < C_di ∧
      ∀ {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A : ℝ} (P : ScsAnyRes r s ε A),
        |ε| = 1 → ∀ (j N : ℕ), 1 ≤ N → ∀ c : ℕ → ℂ,
          let _ := P.mΩ
          (∫ i, ‖packet P.B' (Finset.Icc 1 N) c 0 i‖ ^ 2 ∂P.μ_reg j) ≤
            C_di * ((Nat.log 2 N + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ (2 * j)) * (N : ℝ) * ((r * s : ℕ) : ℝ)) ^ δ *
              (((2 : ℝ) ^ (2 * j)) ^ 2 + (N : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) c := by
  obtain ⟨C_di, hCdi, hdi⟩ := scs_di_regular_large_sieve_any hδ
  refine ⟨C_di, hCdi, fun {r s} _ {ε A} P hε j N hN c => ?_⟩
  let _ : MeasurableSpace P.Ω := P.mΩ
  let L : ℕ := Nat.log 2 N + 1
  have hS_pos : ∀ k ∈ Finset.range L, ∀ n ∈ scsDyadBlock N k, 0 < n := fun k _ n hn =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hint_Icc : Integrable (fun i => ‖packet P.B' (Finset.Icc 1 N) c 0 i‖ ^ 2) (P.μ_reg j) :=
    (P.reg_bound_R j (S := Finset.Icc 1 N) (fun n hn => (Finset.mem_Icc.mp hn).1) c).1
  have hint_sum : Integrable (fun i => (L : ℝ) * ∑ k ∈ Finset.range L, ‖packet P.B' (scsDyadBlock N k) c 0 i‖ ^ 2) (P.μ_reg j) :=
    (scs_integrable_finset_sum_R (Finset.range L) fun k hk => (P.reg_bound_R j (hS_pos k hk) c).1).const_mul (L : ℝ)
  have hmono : (∫ i, ‖packet P.B' (Finset.Icc 1 N) c 0 i‖ ^ 2 ∂P.μ_reg j) ≤
      (L : ℝ) * ∑ k ∈ Finset.range L, ∫ i, ‖packet P.B' (scsDyadBlock N k) c 0 i‖ ^ 2 ∂P.μ_reg j := by
    refine (integral_mono hint_Icc hint_sum (fun i => norm_sq_packet_Icc_le_sum_dyad P.B' N c i)).trans_eq ?_
    rw [integral_const_mul, scs_integral_finset_sum_R (Finset.range L) fun k hk => (P.reg_bound_R j (hS_pos k hk) c).1]
  refine hmono.trans ?_
  have hpt : ∀ k ∈ Finset.range L,
      (∫ i, ‖packet P.B' (scsDyadBlock N k) c 0 i‖ ^ 2 ∂P.μ_reg j) ≤
        C_di * (((2 : ℝ) ^ (2 * j)) * (N : ℝ) * ((r * s : ℕ) : ℝ)) ^ δ *
          (((2 : ℝ) ^ (2 * j)) ^ 2 + (N : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq (scsDyadBlock N k) c := fun k hk => by
    have hk_le : 2 ^ k ≤ N := (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans
      (Nat.pow_log_le_self 2 (by omega))
    have h1 := hdi P hε j (2 ^ k) (Nat.one_le_pow k 2 (by norm_num)) (scsDyadBlock_subset_Icc N k) c
    have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_le
    refine h1.trans ?_
    have hpow : (((2 : ℝ) ^ (2 * j)) * ((2 ^ k : ℕ) : ℝ) * ((r * s : ℕ) : ℝ)) ^ δ ≤
        (((2 : ℝ) ^ (2 * j)) * (N : ℝ) * ((r * s : ℕ) : ℝ)) ^ δ :=
      Real.rpow_le_rpow (by positivity) (by gcongr) hδ.le
    have hdiv : ((2 ^ k : ℕ) : ℝ) / ((r * s : ℕ) : ℝ) ≤ (N : ℝ) / ((r * s : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right h2k_le (Nat.cast_nonneg _)
    have hcs_nn : 0 ≤ coeffSq (scsDyadBlock N k) c := Finset.sum_nonneg fun _ _ => sq_nonneg _
    gcongr
  calc (L : ℝ) * ∑ k ∈ Finset.range L, ∫ i, ‖packet P.B' (scsDyadBlock N k) c 0 i‖ ^ 2 ∂P.μ_reg j
      ≤ (L : ℝ) * ∑ k ∈ Finset.range L,
          (C_di * (((2 : ℝ) ^ (2 * j)) * (N : ℝ) * ((r * s : ℕ) : ℝ)) ^ δ *
            (((2 : ℝ) ^ (2 * j)) ^ 2 + (N : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq (scsDyadBlock N k) c) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (Nat.cast_nonneg _)
    _ = C_di * (L : ℝ) * (((2 : ℝ) ^ (2 * j)) * (N : ℝ) * ((r * s : ℕ) : ℝ)) ^ δ *
          (((2 : ℝ) ^ (2 * j)) ^ 2 + (N : ℝ) / ((r * s : ℕ) : ℝ)) *
          (∑ k ∈ Finset.range L, coeffSq (scsDyadBlock N k) c) := by
        rw [← Finset.mul_sum]; ring
    _ = _ := by rw [sum_coeffSq_scsDyadBlock N c]

/-- Full-interval `[1, N]` holomorphic large sieve for `ScsAnyRes r s ε A`. -/
theorem scs_hol_packet_Icc_le :
    ∃ C_hol : ℝ, 0 < C_hol ∧
      ∀ {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A : ℝ} (P : ScsAnyRes r s ε A) (j N : ℕ),
        1 ≤ N → ∀ c : ℕ → ℂ,
          let _ := P.mΩ
          (∫ i, ‖packet P.B' (Finset.Icc 1 N) c 0 i‖ ^ 2 ∂P.μ_hol j) ≤
            C_hol * ((Nat.log 2 N + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * j)) ^ 3 *
              (1 + (N : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) c := by
  obtain ⟨C_hol, hChol, hhol⟩ := scs_hol_cost_sum_le
  refine ⟨C_hol, hChol, fun {r s} _ {ε A} P j N hN c => ?_⟩
  let _ : MeasurableSpace P.Ω := P.mΩ
  let L : ℕ := Nat.log 2 N + 1
  have hS_pos : ∀ k ∈ Finset.range L, ∀ n ∈ scsDyadBlock N k, 0 < n := fun k _ n hn =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hint_Icc := (P.hol_bound_R j (S := Finset.Icc 1 N) (fun n hn => (Finset.mem_Icc.mp hn).1) c).1
  have hint_sum : Integrable (fun i => (L : ℝ) * ∑ k ∈ Finset.range L, ‖packet P.B' (scsDyadBlock N k) c 0 i‖ ^ 2) (P.μ_hol j) :=
    (scs_integrable_finset_sum_R (Finset.range L) fun k hk => (P.hol_bound_R j (hS_pos k hk) c).1).const_mul (L : ℝ)
  have hmono : (∫ i, ‖packet P.B' (Finset.Icc 1 N) c 0 i‖ ^ 2 ∂P.μ_hol j) ≤
      (L : ℝ) * ∑ k ∈ Finset.range L, ∫ i, ‖packet P.B' (scsDyadBlock N k) c 0 i‖ ^ 2 ∂P.μ_hol j := by
    refine (integral_mono hint_Icc hint_sum (fun i => norm_sq_packet_Icc_le_sum_dyad P.B' N c i)).trans_eq ?_
    rw [integral_const_mul, scs_integral_finset_sum_R (Finset.range L) fun k hk => (P.hol_bound_R j (hS_pos k hk) c).1]
  refine hmono.trans ?_
  have hpt : ∀ k ∈ Finset.range L,
      (∫ i, ‖packet P.B' (scsDyadBlock N k) c 0 i‖ ^ 2 ∂P.μ_hol j) ≤
        C_hol * ((2 : ℝ) ^ (2 * j)) ^ 3 * (1 + (N : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq (scsDyadBlock N k) c := fun k hk => by
    have hk_le : 2 ^ k ≤ N := (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans
      (Nat.pow_log_le_self 2 (by omega))
    have h1 := (P.hol_bound_R j (hS_pos k hk) c).2.trans
      (hhol (r * s) j (2 ^ k) (Nat.one_le_pow k 2 (by norm_num)) (scsDyadBlock_subset_Icc N k) c)
    have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_le
    have hdiv : ((2 ^ k : ℕ) : ℝ) / ((r * s : ℕ) : ℝ) ≤ (N : ℝ) / ((r * s : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right h2k_le (Nat.cast_nonneg _)
    have hcs_nn : 0 ≤ coeffSq (scsDyadBlock N k) c := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact h1.trans (by gcongr)
  calc (L : ℝ) * ∑ k ∈ Finset.range L, ∫ i, ‖packet P.B' (scsDyadBlock N k) c 0 i‖ ^ 2 ∂P.μ_hol j
      ≤ (L : ℝ) * ∑ k ∈ Finset.range L,
          (C_hol * ((2 : ℝ) ^ (2 * j)) ^ 3 * (1 + (N : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq (scsDyadBlock N k) c) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (Nat.cast_nonneg _)
    _ = C_hol * (L : ℝ) * ((2 : ℝ) ^ (2 * j)) ^ 3 * (1 + (N : ℝ) / ((r * s : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range L, coeffSq (scsDyadBlock N k) c := by rw [← Finset.mul_sum]; ring
    _ = _ := by rw [sum_coeffSq_scsDyadBlock N c]

/-- Generic Cauchy–Schwarz helper on any spectral measure `μ` with pointwise kernel bound `∀ᵐ i ∂μ, ‖K_int i‖ ≤ B`. -/
theorem norm_integral_spectral_cs {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {K_int L_p R_p : Ω → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hK : ∀ᵐ i ∂μ, ‖K_int i‖ ≤ B)
    (hF_int : Integrable (fun i => K_int i * (conj (L_p i) * R_p i)) μ)
    (hL_int : Integrable (fun i => ‖L_p i‖ ^ 2) μ)
    (hR_int : Integrable (fun i => ‖R_p i‖ ^ 2) μ) :
    ‖∫ i, K_int i * (conj (L_p i) * R_p i) ∂μ‖ ≤
      B * Real.sqrt (∫ i, ‖L_p i‖ ^ 2 ∂μ) * Real.sqrt (∫ i, ‖R_p i‖ ^ 2 ∂μ) := by
  set I_L := ∫ i, ‖L_p i‖ ^ 2 ∂μ
  set I_R := ∫ i, ‖R_p i‖ ^ 2 ∂μ
  set M := ‖∫ i, K_int i * (conj (L_p i) * R_p i) ∂μ‖
  have hIL : 0 ≤ I_L := integral_nonneg fun _ => sq_nonneg _
  have hIR : 0 ≤ I_R := integral_nonneg fun _ => sq_nonneg _
  have hcs_t : ∀ t : ℝ, 0 < t → M ≤ B * ((t / 2) * I_L + (1 / (2 * t)) * I_R) := fun t ht => by
    have hpt : ∀ᵐ i ∂μ, ‖K_int i * (conj (L_p i) * R_p i)‖ ≤
        B * ((t / 2) * ‖L_p i‖ ^ 2 + (1 / (2 * t)) * ‖R_p i‖ ^ 2) := by
      filter_upwards [hK] with i hi
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      have hsq : 0 ≤ (Real.sqrt t * ‖L_p i‖ - (1 / Real.sqrt t) * ‖R_p i‖) ^ 2 := sq_nonneg _
      have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hexp : (Real.sqrt t * ‖L_p i‖ - (1 / Real.sqrt t) * ‖R_p i‖) ^ 2 =
          t * ‖L_p i‖ ^ 2 - 2 * (‖L_p i‖ * ‖R_p i‖) + (1 / t) * ‖R_p i‖ ^ 2 := by
        field_simp [hst_ne, ht.ne']; rw [Real.sq_sqrt ht.le]; ring
      have hhalf : (1 / (2 * t)) * ‖R_p i‖ ^ 2 = ((1 / t) * ‖R_p i‖ ^ 2) / 2 := by ring
      have hamgm : ‖L_p i‖ * ‖R_p i‖ ≤ (t / 2) * ‖L_p i‖ ^ 2 + (1 / (2 * t)) * ‖R_p i‖ ^ 2 := by linarith
      calc ‖K_int i‖ * (‖L_p i‖ * ‖R_p i‖)
          ≤ B * (‖L_p i‖ * ‖R_p i‖) := mul_le_mul_of_nonneg_right hi (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ B * ((t / 2) * ‖L_p i‖ ^ 2 + (1 / (2 * t)) * ‖R_p i‖ ^ 2) := mul_le_mul_of_nonneg_left hamgm hB
    calc M ≤ ∫ i, ‖K_int i * (conj (L_p i) * R_p i)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ i, B * ((t / 2) * ‖L_p i‖ ^ 2 + (1 / (2 * t)) * ‖R_p i‖ ^ 2) ∂μ :=
          integral_mono_ae hF_int.norm (((hL_int.const_mul _).add (hR_int.const_mul _)).const_mul B) hpt
      _ = B * ((t / 2) * I_L + (1 / (2 * t)) * I_R) := by
          rw [integral_const_mul, integral_add (hL_int.const_mul _) (hR_int.const_mul _),
            integral_const_mul, integral_const_mul]
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have h1 := hcs_t 1 one_pos
    rw [zero_mul] at h1; simpa using h1
  · rcases eq_or_lt_of_le hIL with hIL0 | hIL_pos
    · rw [← hIL0, Real.sqrt_zero, mul_zero, zero_mul]
      by_contra hgt; push Not at hgt
      have h1 := hcs_t (B * (I_R + 1) / M) (div_pos (by positivity) hgt)
      rw [← hIL0, mul_zero, zero_add] at h1
      have h2 : B * (1 / (2 * (B * (I_R + 1) / M)) * I_R) = M * (I_R / (2 * (I_R + 1))) := by
        field_simp [hB_pos.ne', hgt.ne', (show I_R + 1 ≠ 0 by linarith)]
      rw [h2] at h1
      have hlt : I_R / (2 * (I_R + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
      nlinarith
    · rcases eq_or_lt_of_le hIR with hIR0 | hIR_pos
      · rw [← hIR0, Real.sqrt_zero, mul_zero]
        by_contra hgt; push Not at hgt
        have h1 := hcs_t (M / (B * (I_L + 1))) (div_pos hgt (by positivity))
        rw [← hIR0, mul_zero, add_zero] at h1
        have h2 : B * (M / (B * (I_L + 1)) / 2 * I_L) = M * (I_L / (2 * (I_L + 1))) := by
          field_simp [hB_pos.ne', (show I_L + 1 ≠ 0 by linarith)]
        rw [h2] at h1
        have hlt : I_L / (2 * (I_L + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith
      · have h1 := hcs_t (Real.sqrt I_R / Real.sqrt I_L) (div_pos (Real.sqrt_pos.mpr hIR_pos) (Real.sqrt_pos.mpr hIL_pos))
        have hsqL := Real.mul_self_sqrt hIL
        have hsqR := Real.mul_self_sqrt hIR
        have hsL_ne : Real.sqrt I_L ≠ 0 := (Real.sqrt_pos.mpr hIL_pos).ne'
        have hsR_ne : Real.sqrt I_R ≠ 0 := (Real.sqrt_pos.mpr hIR_pos).ne'
        have heq : (Real.sqrt I_R / Real.sqrt I_L / 2) * I_L + (1 / (2 * (Real.sqrt I_R / Real.sqrt I_L))) * I_R =
            Real.sqrt I_L * Real.sqrt I_R := by
          field_simp [hsL_ne, hsR_ne]; nlinarith [hsqL, hsqR]
        rw [heq, ← mul_assoc] at h1; exact h1

/-! ### 3. Holomorphic Channel Bound (`ε = -1` exact `0`, `ε = +1` geometric `O(X)` bound) -/

/-- Exact `0` holomorphic channel for `ε = -1`. -/
theorem scs_hol_channel_neg_eq_zero {r s : ℕ} [NeZero (r * s)] {A : ℝ}
    (P : ScsAnyRes r s (-1) A) {X : ℝ} {φ : ℝ → ℂ} {S_L S_R : Finset ℕ} {cL cR : ℕ → ℂ} (j : ℕ) :
    let _ := P.mΩ
    (∫ i, r7SpectralIntegral X φ (P.K i) *
      (conj (packet P.B S_L cL 0 i) * packet P.B' S_R cR 0 i) ∂P.μ_hol j) = 0 := by
  let _ : MeasurableSpace P.Ω := P.mΩ
  refine integral_eq_zero_of_ae ?_
  filter_upwards [P.hol_kernel j] with i hi
  have hK0 : ∀ x, P.K i x = 0 := by
    have h2 := hi.2; simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte] at h2; exact h2
  have hsp0 : r7SpectralIntegral X φ (P.K i) = 0 := by
    unfold r7SpectralIntegral
    simp only [hK0, mul_zero, integral_zero]
  change r7SpectralIntegral X φ (P.K i) * _ = 0
  rw [hsp0, zero_mul]

/-- Holomorphic spectral integral decay bound for `k ∈ weightSet j` when `0 < X ≤ exp (-8)`. -/
theorem norm_r7SpectralIntegral_hol_le {j k : ℕ} {X M_φ : ℝ} {φ : ℝ → ℂ}
    (hk : k ∈ weightSet j) (hX : 0 < X) (hX_le : X ≤ Real.exp (-8)) (hM_φ : 0 ≤ M_φ)
    (hφ : ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖φ u‖ ≤ M_φ) :
    ‖r7SpectralIntegral X φ (r7HolKernel k)‖ ≤ 16 * M_φ * (X * Real.exp 8 / 2) ^ (2 ^ (2 * j)) := by
  unfold r7SpectralIntegral
  have hk_ge : 2 ^ (2 * j) + 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have hkm1 : 2 ^ (2 * j) ≤ k - 1 := by omega
  have hXe_le1 : X * Real.exp 8 ≤ 1 := by
    calc X * Real.exp 8 ≤ Real.exp (-8) * Real.exp 8 := mul_le_mul_of_nonneg_right hX_le (Real.exp_pos 8).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpt : ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖φ u * r7HolKernel k (X * Real.exp u)‖ ≤
      M_φ * (X * Real.exp 8 / 2) ^ (2 ^ (2 * j)) := fun u hu => by
    rw [norm_mul]
    have hx_pos : 0 < X * Real.exp u := mul_pos hX (Real.exp_pos u)
    have hx_le : X * Real.exp u ≤ X * Real.exp 8 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) hX.le
    have hK_bd : ‖r7HolKernel k (X * Real.exp u)‖ ≤ (X * Real.exp 8 / 2) ^ (2 ^ (2 * j)) := by
      set z : ℝ := X * Real.exp u
      have hz_pos : 0 < z := hx_pos
      have hJ : ‖besselJ (↑(k - 1 : ℕ) : ℂ) (z : ℂ)‖ ≤ (z / 2) ^ (k - 1) * Real.exp ((z / 2) ^ 2) := by
        simpa [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, mul_zero, zero_div, zero_add] using
          norm_besselJ_nat_add_im_le (k - 1) 0 hz_pos
      have hK_eq : ‖r7HolKernel k z‖ = Real.pi⁻¹ * ‖besselJ (↑(k - 1 : ℕ) : ℂ) (z : ℂ)‖ := by
        unfold r7HolKernel r7BesselHol
        simp only [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, one_pow, mul_one]
        field_simp [Real.pi_pos.ne']
      rw [hK_eq]
      have hexp_le : Real.exp ((z / 2) ^ 2) ≤ Real.pi := by
        have hsq : (z / 2) ^ 2 ≤ 1 / 4 := by
          have : z / 2 ≤ 1 / 2 := by dsimp only [z]; linarith
          nlinarith [hz_pos]
        calc Real.exp ((z / 2) ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
          _ ≤ Real.pi := by linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
      have hpow_le : (z / 2) ^ (k - 1) ≤ (X * Real.exp 8 / 2) ^ (2 ^ (2 * j)) := by
        calc (z / 2) ^ (k - 1)
            ≤ (X * Real.exp 8 / 2) ^ (k - 1) := pow_le_pow_left₀ (by positivity) (by dsimp only [z]; linarith) _
          _ ≤ (X * Real.exp 8 / 2) ^ (2 ^ (2 * j)) := pow_le_pow_of_le_one (by positivity) (by linarith) hkm1
      calc Real.pi⁻¹ * ‖besselJ (↑(k - 1 : ℕ) : ℂ) (z : ℂ)‖
          ≤ Real.pi⁻¹ * ((z / 2) ^ (k - 1) * Real.exp ((z / 2) ^ 2)) :=
            mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr Real.pi_pos.le)
        _ = (Real.pi⁻¹ * Real.exp ((z / 2) ^ 2)) * (z / 2) ^ (k - 1) := by ring
        _ ≤ 1 * (X * Real.exp 8 / 2) ^ (2 ^ (2 * j)) :=
            mul_le_mul (by rw [inv_mul_le_one₀ Real.pi_pos]; exact hexp_le) hpow_le (by positivity) zero_le_one
        _ = (X * Real.exp 8 / 2) ^ (2 ^ (2 * j)) := one_mul _
    exact mul_le_mul (hφ u hu) hK_bd (norm_nonneg _) hM_φ
  have hmeas_lt : (volume : Measure ℝ) (Set.Icc (-8 : ℝ) 8) < ⊤ := by simp
  refine (norm_setIntegral_le_of_norm_le_const hmeas_lt hpt).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by norm_num : (-8 : ℝ) ≤ 8)]; ring

/-- Complete holomorphic channel sum bound over `a ∈ A_set` and all `j : ℕ`! -/
theorem scs_hol_channel_sum_le :
    ∃ C_h : ℝ, 0 < C_h ∧
      ∀ {A_set : Finset ℕ} {m₀ s_cusp h₁ N A_lo : ℕ} {ε : ℤ} {X M_wa M_φ A_res : ℝ}
        {φ : ℝ → ℂ} {W_a cR : ℕ → ℂ},
        |ε| = 1 → (hm₀ : 0 < m₀) → (hs : 0 < s_cusp) → 0 < h₁ → 1 ≤ N → (hAlo : 1 ≤ A_lo) →
        0 < X → X ≤ Real.exp (-8) → 0 ≤ M_wa → 0 ≤ M_φ →
        (hAlo_a : ∀ a ∈ A_set, A_lo ≤ a) →
        (∀ a ∈ A_set, ‖W_a a‖ ≤ M_wa) →
        (∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖φ u‖ ≤ M_φ) →
        ContDiff ℝ ∞ φ → Function.support φ ⊆ Set.Icc (-8 : ℝ) 8 →
        ∀ (P : ∀ (a : ℕ) (ha : a ∈ A_set),
          haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a ha; omega) hm₀.ne') hs.ne'⟩
          ScsAnyRes (a * m₀) s_cusp ε A_res),
        (∑ a ∈ A_set.attach,
          haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a.1 a.2; omega) hm₀.ne') hs.ne'⟩
          let Pa := P a.1 a.2
          let _ := Pa.mΩ
          ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖) ≤
          C_h * M_wa * M_φ * X * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
            (A_set.card : ℝ) *
            Real.sqrt (1 + (h₁ : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) *
            Real.sqrt ((1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) := by
  obtain ⟨C_hol, hChol_pos, hhol_Icc⟩ := scs_hol_packet_Icc_le
  obtain ⟨C_h1, hCh1_pos, hhol_single⟩ := scs_hol_cost_sum_le
  have hgeom_pt : ∀ j : ℕ, ((2 : ℝ) ^ (2 * j)) ^ 3 * ((1 / 2 : ℝ) ^ (2 ^ (2 * j) - 1)) ≤ 2048 * (1 / 2 : ℝ) ^ j := fun j => by
    by_cases hj : j ≤ 2
    · interval_cases j <;> norm_num
    · have hj3 : 3 ≤ j := by omega
      have h7j : 7 * j ≤ 2 ^ (2 * j) - 1 := by
        have hstep : ∀ n : ℕ, 3 ≤ n → 7 * n + 1 ≤ 2 ^ (2 * n) := fun n hn => by
          induction n with
          | zero => omega
          | succ m ihm =>
            by_cases hm : 3 ≤ m
            · have := ihm hm
              have h4m : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by rw [mul_add, pow_add]; ring
              omega
            · have hm2 : m = 2 := by omega
              subst hm2; norm_num
        have := hstep j hj3; omega
      have hpow1 : ((1 / 2 : ℝ) ^ (2 ^ (2 * j) - 1)) ≤ (1 / 2 : ℝ) ^ (7 * j) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h7j
      calc ((2 : ℝ) ^ (2 * j)) ^ 3 * ((1 / 2 : ℝ) ^ (2 ^ (2 * j) - 1))
          ≤ ((2 : ℝ) ^ (2 * j)) ^ 3 * (1 / 2 : ℝ) ^ (7 * j) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = ((2 : ℝ) ^ (6 * j)) * ((2 : ℝ) ^ (7 * j))⁻¹ := by
            rw [← pow_mul, show 2 * j * 3 = 6 * j by ring, one_div, inv_pow]
        _ = (1 / 2 : ℝ) ^ j := by
            rw [show 7 * j = 6 * j + j by ring, pow_add, mul_inv, ← mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul, one_div, inv_pow]
        _ ≤ 2048 * (1 / 2 : ℝ) ^ j := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) j]
  refine ⟨16 * Real.exp 8 * 4096 * Real.sqrt C_h1 * Real.sqrt C_hol, by positivity,
    fun {A_set m₀ s_cusp h₁ N A_lo ε X M_wa M_φ A_res φ W_a cR} hε hm₀ hs hh₁ hN hAlo hX hXle hMwa hMφ hAlo_a hWa hφ_bd hφ hsupp P => ?_⟩
  have hcs_nn : 0 ≤ coeffSq (Finset.Icc 1 N) cR := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hε with rfl | rfl
  · have hXe_le1 : X * Real.exp 8 ≤ 1 := by
      calc X * Real.exp 8 ≤ Real.exp (-8) * Real.exp 8 := mul_le_mul_of_nonneg_right hXle (Real.exp_pos 8).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hSL : ∀ m ∈ ({h₁} : Finset ℕ), 0 < m := fun m hm => by rw [Finset.mem_singleton.mp hm]; exact hh₁
    have hSR : ∀ n ∈ Finset.Icc 1 N, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
    have hper_a : ∀ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a.1 a.2; omega) hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖ ≤
        (16 * Real.exp 8 * 4096 * Real.sqrt C_h1 * Real.sqrt C_hol) * M_wa * M_φ * X *
          Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
          Real.sqrt (1 + (h₁ : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) *
          Real.sqrt ((1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) := fun a _ => by
      have ha_ge : A_lo ≤ a.1 := hAlo_a a.1 a.2
      have ha_pos : 0 < a.1 := by omega
      have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero ha_pos.ne' hm₀.ne') hs.ne'⟩
      let Pa := P a.1 a.2
      let _ : MeasurableSpace Pa.Ω := Pa.mΩ
      have hlev_le : ((A_lo * m₀ * s_cusp : ℕ) : ℝ) ≤ ((a.1 * m₀ * s_cusp : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right s_cusp (Nat.mul_le_mul_right m₀ ha_ge)
      have hlev_pos : (0 : ℝ) < ((A_lo * m₀ * s_cusp : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) hm₀) hs
      have hint_tot := (scs_any_formula_split Pa hX hφ hsupp hSL hSR (fun _ => 1) cR).1
      set K_const : ℝ := 16 * M_φ * (X * Real.exp 8 / 2) * Real.sqrt C_h1 * Real.sqrt C_hol *
          Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
          Real.sqrt (1 + (h₁ : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) *
          Real.sqrt ((1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR)
      have hKc_nn : 0 ≤ K_const := by dsimp only [K_const]; positivity
      have hper_j : ∀ j : ℕ,
          ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖ ≤
          K_const * (2048 * (1 / 2 : ℝ) ^ j) := fun j => by
        have hK_bd : ∀ᵐ i ∂Pa.μ_hol j, ‖r7SpectralIntegral X φ (Pa.K i)‖ ≤
            16 * M_φ * (X * Real.exp 8 / 2) ^ (2 ^ (2 * j)) := by
          filter_upwards [Pa.hol_kernel j] with i hi
          have h2 := hi.2; simp only [↓reduceIte] at h2
          obtain ⟨k, hk, hKe⟩ := h2
          have hrew : r7SpectralIntegral X φ (Pa.K i) = r7SpectralIntegral X φ (r7HolKernel k) := by
            unfold r7SpectralIntegral; exact setIntegral_congr_fun measurableSet_Icc fun u _ => by rw [hKe]
          rw [hrew]
          exact norm_r7SpectralIntegral_hol_le hk hX hXle hMφ hφ_bd
        have hF_j : Integrable (fun i => r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i)) (Pa.μ_hol j) :=
          hint_tot.mono_measure ((Measure.le_add_right (Measure.le_add_right le_rfl)).trans
            (Measure.le_sum (fun k => Pa.μ_hol k + Pa.μ_reg k + Pa.μ_exc k) j))
        have hL_bd := Pa.hol_bound_L j hSL (fun _ => 1)
        have hR_bd := Pa.hol_bound_R j hSR cR
        have hcs := norm_integral_spectral_cs (by positivity) hK_bd hF_j hL_bd.1 hR_bd.1
        have hL_num : (∫ i, ‖packet Pa.B {h₁} (fun _ => 1) 0 i‖ ^ 2 ∂Pa.μ_hol j) ≤
            C_h1 * ((2 : ℝ) ^ (2 * j)) ^ 3 * (1 + (h₁ : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) := by
          have hsub : ({h₁} : Finset ℕ) ⊆ Finset.Icc h₁ (2 * h₁) := fun m hm => by
            rw [Finset.mem_singleton.mp hm]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          have h1 := hL_bd.2.trans (hhol_single (a.1 * m₀ * s_cusp) j h₁ hh₁ hsub (fun _ => 1))
          have hcs1 : coeffSq ({h₁} : Finset ℕ) (fun _ => 1) = 1 := by unfold coeffSq; simp
          rw [hcs1, mul_one] at h1
          have hdiv : (h₁ : ℝ) / ((a.1 * m₀ * s_cusp : ℕ) : ℝ) ≤ (h₁ : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlev_pos hlev_le
          exact h1.trans (by gcongr)
        have hR_num : (∫ i, ‖packet Pa.B' (Finset.Icc 1 N) cR 0 i‖ ^ 2 ∂Pa.μ_hol j) ≤
            C_hol * ((Nat.log 2 N + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * j)) ^ 3 *
              ((1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) := by
          have h1 := hhol_Icc Pa j N hN cR
          have hdiv : (N : ℝ) / ((a.1 * m₀ * s_cusp : ℕ) : ℝ) ≤ (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlev_pos hlev_le
          exact h1.trans (by rw [mul_assoc (C_hol * _ * _)]; gcongr)
        have hsqL : Real.sqrt (∫ i, ‖packet Pa.B {h₁} (fun _ => 1) 0 i‖ ^ 2 ∂Pa.μ_hol j) ≤
            Real.sqrt C_h1 * Real.sqrt (((2 : ℝ) ^ (2 * j)) ^ 3) *
              Real.sqrt (1 + (h₁ : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) := by
          refine (Real.sqrt_le_sqrt hL_num).trans_eq ?_
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCh1_pos.le]
        have hsqR : Real.sqrt (∫ i, ‖packet Pa.B' (Finset.Icc 1 N) cR 0 i‖ ^ 2 ∂Pa.μ_hol j) ≤
            Real.sqrt C_hol * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.sqrt (((2 : ℝ) ^ (2 * j)) ^ 3) *
              Real.sqrt ((1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) := by
          refine (Real.sqrt_le_sqrt hR_num).trans_eq ?_
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hChol_pos.le]
        have hpow_split : (X * Real.exp 8 / 2) ^ (2 ^ (2 * j)) ≤
            (X * Real.exp 8 / 2) * (1 / 2 : ℝ) ^ (2 ^ (2 * j) - 1) := by
          have hge1 : 1 ≤ 2 ^ (2 * j) := Nat.one_le_pow _ 2 (by norm_num)
          have hrew : (X * Real.exp 8 / 2) ^ (2 ^ (2 * j)) =
              (X * Real.exp 8 / 2) * (X * Real.exp 8 / 2) ^ (2 ^ (2 * j) - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hge1]
          rw [hrew]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
        have hsq_cube : Real.sqrt (((2 : ℝ) ^ (2 * j)) ^ 3) * Real.sqrt (((2 : ℝ) ^ (2 * j)) ^ 3) =
            ((2 : ℝ) ^ (2 * j)) ^ 3 := Real.mul_self_sqrt (by positivity)
        refine hcs.trans ?_
        calc 16 * M_φ * (X * Real.exp 8 / 2) ^ (2 ^ (2 * j)) *
              Real.sqrt (∫ i, ‖packet Pa.B {h₁} (fun _ => 1) 0 i‖ ^ 2 ∂Pa.μ_hol j) *
              Real.sqrt (∫ i, ‖packet Pa.B' (Finset.Icc 1 N) cR 0 i‖ ^ 2 ∂Pa.μ_hol j)
            ≤ 16 * M_φ * ((X * Real.exp 8 / 2) * (1 / 2 : ℝ) ^ (2 ^ (2 * j) - 1)) *
                (Real.sqrt C_h1 * Real.sqrt (((2 : ℝ) ^ (2 * j)) ^ 3) *
                  Real.sqrt (1 + (h₁ : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))) *
                (Real.sqrt C_hol * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.sqrt (((2 : ℝ) ^ (2 * j)) ^ 3) *
                  Real.sqrt ((1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR)) := by
              gcongr
          _ = K_const * ((Real.sqrt (((2 : ℝ) ^ (2 * j)) ^ 3) * Real.sqrt (((2 : ℝ) ^ (2 * j)) ^ 3)) *
                (1 / 2 : ℝ) ^ (2 ^ (2 * j) - 1)) := by dsimp only [K_const]; ring
          _ = K_const * (((2 : ℝ) ^ (2 * j)) ^ 3 * (1 / 2 : ℝ) ^ (2 ^ (2 * j) - 1)) := by rw [hsq_cube]
          _ ≤ K_const * (2048 * (1 / 2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left (hgeom_pt j) hKc_nn
      have hsumm_rhs : Summable (fun j : ℕ => K_const * (2048 * (1 / 2 : ℝ) ^ j)) :=
        ((summable_geometric_two).mul_left 2048).mul_left K_const
      have hsumm_lhs : Summable (fun j : ℕ => ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hper_j hsumm_rhs
      have htsum : (∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖) ≤
          K_const * 4096 := by
        calc _ ≤ ∑' j : ℕ, K_const * (2048 * (1 / 2 : ℝ) ^ j) := hsumm_lhs.tsum_le_tsum hper_j hsumm_rhs
          _ = K_const * (2048 * ∑' j : ℕ, (1 / 2 : ℝ) ^ j) := by rw [tsum_mul_left, tsum_mul_left]
          _ = K_const * 4096 := by rw [tsum_geometric_two]; ring
      calc ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
              (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖
          ≤ M_wa * (K_const * 4096) := mul_le_mul (hWa a.1 a.2) htsum (tsum_nonneg fun _ => norm_nonneg _) hMwa
        _ ≤ (16 * Real.exp 8 * 4096 * Real.sqrt C_h1 * Real.sqrt C_hol) * M_wa * M_φ * X *
              Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
              Real.sqrt (1 + (h₁ : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) *
              Real.sqrt ((1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) := by
            have hhalf : M_wa * (K_const * 4096) =
                (1 / 2 : ℝ) * ((16 * Real.exp 8 * 4096 * Real.sqrt C_h1 * Real.sqrt C_hol) * M_wa * M_φ * X *
                  Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
                  Real.sqrt (1 + (h₁ : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) *
                  Real.sqrt ((1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR)) := by
              dsimp only [K_const]; ring
            rw [hhalf]
            have hnn : 0 ≤ (16 * Real.exp 8 * 4096 * Real.sqrt C_h1 * Real.sqrt C_hol) * M_wa * M_φ * X *
                Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
                Real.sqrt (1 + (h₁ : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) *
                Real.sqrt ((1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) := by positivity
            linarith
    calc _ ≤ ∑ _a ∈ A_set.attach,
            ((16 * Real.exp 8 * 4096 * Real.sqrt C_h1 * Real.sqrt C_hol) * M_wa * M_φ * X *
              Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
              Real.sqrt (1 + (h₁ : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) *
              Real.sqrt ((1 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR)) :=
          Finset.sum_le_sum hper_a
      _ = _ := by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
  · have hzero : (∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a.1 a.2; omega) hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := hAlo_a a.1 a.2; omega) hm₀.ne') hs.ne'⟩
      have hterm : ∀ j : ℕ, ‖∫ i, r7SpectralIntegral X φ ((P a.1 a.2).K i) *
          (conj (packet (P a.1 a.2).B {h₁} (fun _ => 1) 0 i) * packet (P a.1 a.2).B' (Finset.Icc 1 N) cR 0 i)
          ∂(P a.1 a.2).μ_hol j‖ = 0 := fun j => by
        rw [scs_hol_channel_neg_eq_zero (P a.1 a.2) j, norm_zero]
      dsimp only
      simp_rw [hterm]
      rw [tsum_zero, mul_zero]
    rw [hzero]
    positivity

/-! ### 4. Regular Spectral Channel Helpers (`Stirling`, `u`-VDC on `r7BesselK`, and Unified Sums) -/

/-- Stirling numbers of the second kind `stirling2 r j` (`d^r/du^r exp(c e^u)`). -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | r + 1, j + 1 => (j + 1) * stirling2 r (j + 1) + stirling2 r j

/-- Exact `r`-th derivative of `u ↦ exp (c * exp u)` via `stirling2`. -/
theorem iteratedDeriv_cexp_mul_exp (r : ℕ) (c : ℂ) (u : ℝ) :
    iteratedDeriv r (fun w : ℝ => Complex.exp (c * (Real.exp w : ℂ))) u =
      (∑ j ∈ Finset.range (r + 1), (stirling2 r j : ℂ) * (c * (Real.exp u : ℂ)) ^ j) *
        Complex.exp (c * (Real.exp u : ℂ)) := by
  induction r generalizing u with
  | zero => simp [stirling2]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun w : ℝ => Complex.exp (c * (Real.exp w : ℂ))) =
        fun w => (∑ j ∈ Finset.range (r + 1), (stirling2 r j : ℂ) * (c * (Real.exp w : ℂ)) ^ j) *
          Complex.exp (c * (Real.exp w : ℂ)) := funext ih
    rw [hfun]
    have hd_e : HasDerivAt (fun w : ℝ => c * (Real.exp w : ℂ)) (c * (Real.exp u : ℂ)) u := by
      simpa using ((Real.hasDerivAt_exp u).ofReal_comp).const_mul c
    have hd_exp : HasDerivAt (fun w : ℝ => Complex.exp (c * (Real.exp w : ℂ)))
        (Complex.exp (c * (Real.exp u : ℂ)) * (c * (Real.exp u : ℂ))) u :=
      (Complex.hasDerivAt_exp _).comp u hd_e
    have hd_term : ∀ j : ℕ, HasDerivAt
        (fun w : ℝ => (stirling2 r j : ℂ) * (c * (Real.exp w : ℂ)) ^ j)
        ((stirling2 r j : ℂ) * (j : ℂ) * (c * (Real.exp u : ℂ)) ^ j) u := fun j => by
      cases j with
      | zero => simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero]; exact hasDerivAt_const u _
      | succ m =>
        have hp : HasDerivAt (fun w : ℝ => (c * (Real.exp w : ℂ)) ^ (m + 1))
            (((m + 1 : ℕ) : ℂ) * (c * (Real.exp u : ℂ)) ^ (m + 1)) u := by
          have h1 : HasDerivAt (fun w : ℝ => (Real.exp w : ℂ) ^ (m + 1))
              (((m + 1 : ℕ) : ℂ) * (Real.exp u : ℂ) ^ (m + 1)) u := by
            have h := ((hasDerivAt_pow (m + 1) (Real.exp u)).comp u (Real.hasDerivAt_exp u)).ofReal_comp
            convert h using 1
            · funext w; simp [Complex.ofReal_pow]
            · push_cast; rw [pow_succ]; ring
          have h2 := h1.const_mul (c ^ (m + 1))
          convert h2 using 1
          · funext w; rw [mul_pow]
          · rw [mul_pow]; ring
        convert hp.const_mul (stirling2 r (m + 1) : ℂ) using 1; ring
    have hd_sum : HasDerivAt
        (fun w : ℝ => ∑ j ∈ Finset.range (r + 1), (stirling2 r j : ℂ) * (c * (Real.exp w : ℂ)) ^ j)
        (∑ j ∈ Finset.range (r + 1), (stirling2 r j : ℂ) * (j : ℂ) * (c * (Real.exp u : ℂ)) ^ j) u :=
      HasDerivAt.fun_sum fun j _ => hd_term j
    have hmul_d : HasDerivAt
        (fun w : ℝ => (∑ j ∈ Finset.range (r + 1), (stirling2 r j : ℂ) * (c * (Real.exp w : ℂ)) ^ j) *
          Complex.exp (c * (Real.exp w : ℂ)))
        ((∑ j ∈ Finset.range (r + 1), (stirling2 r j : ℂ) * (j : ℂ) * (c * (Real.exp u : ℂ)) ^ j) *
            Complex.exp (c * (Real.exp u : ℂ)) +
          (∑ j ∈ Finset.range (r + 1), (stirling2 r j : ℂ) * (c * (Real.exp u : ℂ)) ^ j) *
            (Complex.exp (c * (Real.exp u : ℂ)) * (c * (Real.exp u : ℂ)))) u :=
      hd_sum.mul hd_exp
    rw [hmul_d.deriv]
    set z : ℂ := c * (Real.exp u : ℂ)
    set E : ℂ := Complex.exp z
    have hsplit : (∑ j ∈ Finset.range (r + 1 + 1), (stirling2 (r + 1) j : ℂ) * z ^ j) =
        (∑ j ∈ Finset.range (r + 1), (stirling2 r j : ℂ) * (j : ℂ) * z ^ j) +
        (∑ j ∈ Finset.range (r + 1), (stirling2 r j : ℂ) * z ^ j) * z := by
      rw [Finset.sum_range_succ']
      simp only [stirling2, Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have h1 : (∑ j ∈ Finset.range (r + 1),
            (((j : ℂ) + 1) * (stirling2 r (j + 1) : ℂ) + (stirling2 r j : ℂ)) * z ^ (j + 1)) =
          (∑ j ∈ Finset.range (r + 1), (stirling2 r (j + 1) : ℂ) * ((j : ℂ) + 1) * z ^ (j + 1)) +
          (∑ j ∈ Finset.range (r + 1), (stirling2 r j : ℂ) * z ^ j) * z := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
      rw [h1]; congr 1
      have htop : stirling2 r (r + 1) = 0 := by
        clear * -
        induction r with
        | zero => rfl
        | succ m ihm =>
          simp only [stirling2]
          have h0 : ∀ a b : ℕ, a < b → stirling2 a b = 0 := fun a => by
            induction a with
            | zero => intro b hb; cases b with | zero => omega | succ k => rfl
            | succ n ihn =>
              intro b hb; cases b with
              | zero => rfl
              | succ k => simp only [stirling2, ihn (k + 1) (by omega), ihn k (by omega), mul_zero, add_zero]
          rw [h0 m (m + 2) (by omega), h0 m (m + 1) (by omega)]; simp
      rw [Finset.sum_range_succ, htop, Nat.cast_zero, zero_mul, zero_mul, add_zero,
        Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hsplit]; ring

/-- Derivative bound for `φ u = ψ u * exp (I * (-(lam * exp u)))` on `[-8, 8]` for arbitrary order `k`. -/
theorem norm_iteratedDeriv_mul_exp_I_lam_exp_le (k : ℕ) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ {M_ψ B_ψ lam : ℝ} {ψ : ℝ → ℂ},
      0 ≤ M_ψ → 1 ≤ B_ψ → ContDiff ℝ ∞ ψ →
      (∀ r ≤ k, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv r ψ u‖ ≤ M_ψ * B_ψ ^ r) →
      ∀ u ∈ Set.Icc (-8 : ℝ) 8,
        ‖iteratedDeriv k (fun w : ℝ => ψ w * Complex.exp (Complex.I * ((-(lam * Real.exp w) : ℝ) : ℂ))) u‖ ≤
          C_s * M_ψ * (B_ψ + |lam|) ^ k := by
  let Bell (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n + 1), (stirling2 n j : ℝ)
  let Bmax : ℝ := ∑ r ∈ Finset.range (k + 1), (Bell r + 1)
  refine ⟨(2 : ℝ) ^ k * Bmax * Real.exp (8 * (k : ℝ)), by
    have hBm : 0 < Bmax := Finset.sum_pos (fun r _ => by dsimp only [Bell]; positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩
    positivity, ?_⟩
  intro M_ψ B_ψ lam ψ hM hB hψ hψ_bd u hu
  let E : ℝ → ℂ := fun w => Complex.exp ((-(Complex.I * (lam : ℂ))) * (Real.exp w : ℂ))
  have hE_eq : (fun w : ℝ => ψ w * Complex.exp (Complex.I * ((-(lam * Real.exp w) : ℝ) : ℂ))) = ψ * E := by
    funext w; dsimp only [Pi.mul_apply, E]; congr 2; push_cast; ring
  have hE_sm : ContDiff ℝ ∞ E :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp))
  rw [hE_eq, iteratedDeriv_mul (n := k) (x := u)
    (hψ.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hE_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hE_bd : ∀ r ≤ k, ‖iteratedDeriv r E u‖ ≤ Bmax * Real.exp (8 * (k : ℝ)) * (B_ψ + |lam|) ^ r := fun r hr => by
    dsimp only [E]
    rw [iteratedDeriv_cexp_mul_exp r (-(Complex.I * (lam : ℂ))) u, norm_mul]
    have hnorm1 : ‖Complex.exp (-(Complex.I * (lam : ℂ)) * (Real.exp u : ℂ))‖ = 1 := by
      rw [show -(Complex.I * (lam : ℂ)) * (Real.exp u : ℂ) = ((-(lam * Real.exp u) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hnorm1, mul_one]
    have hze : ‖-(Complex.I * (lam : ℂ)) * (Real.exp u : ℂ)‖ ≤ Real.exp 8 * (B_ψ + |lam|) := by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
      have h1 : Real.exp u ≤ Real.exp 8 := Real.exp_le_exp.mpr hu.2
      nlinarith [abs_nonneg lam, Real.exp_pos 8]
    have hpow : ∀ j ≤ r, ‖-(Complex.I * (lam : ℂ)) * (Real.exp u : ℂ)‖ ^ j ≤
        Real.exp (8 * (k : ℝ)) * (B_ψ + |lam|) ^ r := fun j hj => by
      have hbase1 : 1 ≤ Real.exp 8 * (B_ψ + |lam|) := by
        have : 1 ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
        nlinarith [abs_nonneg lam]
      calc _ ≤ (Real.exp 8 * (B_ψ + |lam|)) ^ j := pow_le_pow_left₀ (norm_nonneg _) hze j
        _ ≤ (Real.exp 8 * (B_ψ + |lam|)) ^ r := pow_le_pow_right₀ hbase1 hj
        _ = (Real.exp 8) ^ r * (B_ψ + |lam|) ^ r := mul_pow _ _ _
        _ ≤ (Real.exp 8) ^ k * (B_ψ + |lam|) ^ r := by
            gcongr; exact Real.one_le_exp (by norm_num)
        _ = Real.exp (8 * (k : ℝ)) * (B_ψ + |lam|) ^ r := by rw [← Real.exp_nat_mul]; congr 2; ring
    calc ‖∑ j ∈ Finset.range (r + 1), (stirling2 r j : ℂ) * (-(Complex.I * (lam : ℂ)) * (Real.exp u : ℂ)) ^ j‖
        ≤ ∑ j ∈ Finset.range (r + 1), (stirling2 r j : ℝ) * (Real.exp (8 * (k : ℝ)) * (B_ψ + |lam|) ^ r) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [norm_mul, Complex.norm_natCast, norm_pow]
          exact mul_le_mul_of_nonneg_left (hpow j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (Nat.cast_nonneg _)
      _ = Bell r * (Real.exp (8 * (k : ℝ)) * (B_ψ + |lam|) ^ r) := by rw [← Finset.sum_mul]
      _ ≤ Bmax * Real.exp (8 * (k : ℝ)) * (B_ψ + |lam|) ^ r := by
          have hmem : r ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
          have hle := Finset.single_le_sum (f := fun i => Bell i + 1) (fun i _ => by dsimp only [Bell]; positivity) hmem
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc ‖∑ r ∈ Finset.range (k + 1), (k.choose r : ℂ) * iteratedDeriv r ψ u * iteratedDeriv (k - r) E u‖
      ≤ ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (Bmax * Real.exp (8 * (k : ℝ)) * M_ψ * (B_ψ + |lam|) ^ k) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 : ‖iteratedDeriv r ψ u‖ ≤ M_ψ * (B_ψ + |lam|) ^ r :=
          (hψ_bd r hrk u hu).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) (by linarith [abs_nonneg lam]) r) hM)
        have h2 := hE_bd (k - r) (Nat.sub_le k r)
        have hpow_add : (B_ψ + |lam|) ^ r * (B_ψ + |lam|) ^ (k - r) = (B_ψ + |lam|) ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hrk]
        calc ‖iteratedDeriv r ψ u‖ * ‖iteratedDeriv (k - r) E u‖
            ≤ (M_ψ * (B_ψ + |lam|) ^ r) * (Bmax * Real.exp (8 * (k : ℝ)) * (B_ψ + |lam|) ^ (k - r)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = Bmax * Real.exp (8 * (k : ℝ)) * M_ψ * ((B_ψ + |lam|) ^ r * (B_ψ + |lam|) ^ (k - r)) := by ring
          _ = Bmax * Real.exp (8 * (k : ℝ)) * M_ψ * (B_ψ + |lam|) ^ k := by rw [hpow_add]
    _ = (2 : ℝ) ^ k * Bmax * Real.exp (8 * (k : ℝ)) * M_ψ * (B_ψ + |lam|) ^ k := by
        rw [← Finset.sum_mul]; have hsum : (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ)) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [hsum]; ring

/-- Sharp `u`-VDC bound for `r7SpectralIntegral` on `r7WaveKernel (r7BesselK (t : ℂ))`
when `|t| ≥ 1/2`, `0 < X ≤ 2 * exp (-8)`, and `1 ≤ |lam|`. -/
theorem scs_reg_bessel_u_vdc :
    ∃ C_vdc : ℝ, 0 < C_vdc ∧ ∀ {t X lam M₀ M₁ : ℝ} {ψ : ℝ → ℂ},
      (1 / 2 : ℝ) ≤ |t| → 0 < X → X ≤ 2 * Real.exp (-8) → 1 ≤ |lam| →
      0 ≤ M₀ → 0 ≤ M₁ → ContDiff ℝ ∞ ψ →
      (∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖ψ u‖ ≤ M₀) →
      (∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖deriv ψ u‖ ≤ M₁) →
      IntegrableOn (fun u : ℝ => ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ)) *
        r7WaveKernel (r7BesselK (t : ℂ)) (X * Real.exp u)) (Set.Icc (-8 : ℝ) 8) →
      ‖r7SpectralIntegral X (fun u : ℝ => ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ)))
        (r7WaveKernel (r7BesselK (t : ℂ)))‖ ≤
        C_vdc * ((M₀ + M₁) / (Real.sqrt |t| * Real.sqrt |lam|) +
          M₀ * X ^ 2 * (1 + |Real.log X| + Real.log (1 + |t|)) / |t|) := by
  obtain ⟨C_K, hCK_pos, hK_dec⟩ := r7BesselK_sharp_decomp
  refine ⟨max (512 * Real.exp 4) (36 * C_K * Real.exp 16), by positivity, ?_⟩
  intro t X lam M₀ M₁ ψ ht hX hXle hlam hM₀ hM₁ hψ h0 h1 hK_int
  have hXeu_le2 : ∀ u ∈ Set.Icc (-8 : ℝ) 8, X * Real.exp u ≤ 2 := fun u hu => by
    calc X * Real.exp u ≤ (2 * Real.exp (-8)) * Real.exp 8 :=
          mul_le_mul hXle (Real.exp_le_exp.mpr hu.2) (Real.exp_pos u).le (by positivity)
      _ = 2 * (Real.exp (-8) * Real.exp 8) := by ring
      _ = 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  let cP : ℂ := (4 : ℂ)⁻¹ * scsKPosCoeff t * ((X / 2 : ℝ) : ℂ) ^ (((2 * t : ℝ) : ℂ) * Complex.I)
  let cN : ℂ := (4 : ℂ)⁻¹ * scsKNegCoeff t * ((X / 2 : ℝ) : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * Complex.I))
  let φP : ℝ → ℝ := fun u => -(lam * Real.exp u) + 2 * t * u
  let φN : ℝ → ℝ := fun u => -(lam * Real.exp u) - 2 * t * u
  let fP : ℝ → ℂ := fun u => cP * (ψ u * Complex.exp (Complex.I * ((φP u : ℝ) : ℂ)))
  let fN : ℝ → ℂ := fun u => cN * (ψ u * Complex.exp (Complex.I * ((φN u : ℝ) : ℂ)))
  let fR : ℝ → ℂ := fun u => (4 : ℂ)⁻¹ * (ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ)) *
    scsKRem t (X * Real.exp u))
  have hsplit_pt : ∀ u ∈ Set.Icc (-8 : ℝ) 8,
      ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ)) *
        r7WaveKernel (r7BesselK (t : ℂ)) (X * Real.exp u) = fP u + fN u + fR u := fun u hu => by
    have hpos : 0 < X * Real.exp u := mul_pos hX (Real.exp_pos u)
    have hdec := (hK_dec t (X * Real.exp u) ht hpos (hXeu_le2 u hu)).1
    have hcpow : ∀ s : ℝ, ((X * Real.exp u / 2 : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I) =
        ((X / 2 : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I) * Complex.exp (Complex.I * ((s * u : ℝ) : ℂ)) := fun s => by
      have h1 : (X * Real.exp u / 2 : ℝ) = (X / 2) * Real.exp u := by ring
      have ha1 : ((X / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have ha2 : ((X * Real.exp u / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [Complex.cpow_def_of_ne_zero ha2, Complex.cpow_def_of_ne_zero ha1, ← Complex.exp_add]
      congr 1
      rw [← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity), h1,
        Real.log_mul (by positivity) (Real.exp_pos u).ne', Real.log_exp]
      push_cast; ring
    have hP_exp : Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((2 * t) * u : ℝ) : ℂ)) = Complex.exp (Complex.I * ((φP u : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [φP]; push_cast; ring
    have hN_exp : Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((-(2 * t)) * u : ℝ) : ℂ)) = Complex.exp (Complex.I * ((φN u : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [φN]; push_cast; ring
    unfold r7WaveKernel
    rw [hdec, hcpow (2 * t), show -(((2 * t : ℝ) : ℂ) * Complex.I) = (((-(2 * t) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      hcpow (-(2 * t))]
    dsimp only [fP, fN, fR, cP, cN]
    rw [show -(((2 * t : ℝ) : ℂ) * Complex.I) = (((-(2 * t) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    calc ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ)) *
          ((4 : ℂ)⁻¹ * (scsKPosCoeff t * (((X / 2 : ℝ) : ℂ) ^ (((2 * t : ℝ) : ℂ) * Complex.I) *
              Complex.exp (Complex.I * ((2 * t * u : ℝ) : ℂ))) +
            scsKNegCoeff t * (((X / 2 : ℝ) : ℂ) ^ (((-(2 * t) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (Complex.I * ((-(2 * t) * u : ℝ) : ℂ))) +
            scsKRem t (X * Real.exp u)))
        = (4 : ℂ)⁻¹ * scsKPosCoeff t * ((X / 2 : ℝ) : ℂ) ^ (((2 * t : ℝ) : ℂ) * Complex.I) *
            (ψ u * (Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * t * u : ℝ) : ℂ)))) +
          (4 : ℂ)⁻¹ * scsKNegCoeff t * ((X / 2 : ℝ) : ℂ) ^ (((-(2 * t) : ℝ) : ℂ) * Complex.I) *
            (ψ u * (Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((-(2 * t) * u : ℝ) : ℂ)))) +
          (4 : ℂ)⁻¹ * (ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ)) *
            scsKRem t (X * Real.exp u)) := by ring
      _ = _ := by rw [hP_exp, hN_exp]
  have hfP_int : IntegrableOn fP (Set.Icc (-8 : ℝ) 8) :=
    ((continuous_const.mul (hψ.continuous.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_const.mul Real.continuous_exp).neg).add (continuous_const.mul continuous_id))))))).continuousOn).integrableOn_Icc
  have hfN_int : IntegrableOn fN (Set.Icc (-8 : ℝ) 8) :=
    ((continuous_const.mul (hψ.continuous.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_const.mul Real.continuous_exp).neg).sub (continuous_const.mul continuous_id))))))).continuousOn).integrableOn_Icc
  have hfR_int : IntegrableOn fR (Set.Icc (-8 : ℝ) 8) := by
    have hdiff : IntegrableOn (fun u => ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ)) *
        r7WaveKernel (r7BesselK (t : ℂ)) (X * Real.exp u) - (fP u + fN u)) (Set.Icc (-8 : ℝ) 8) :=
      hK_int.sub (hfP_int.add hfN_int)
    exact hdiff.congr_fun (fun u hu => by dsimp only; rw [hsplit_pt u hu]; ring) measurableSet_Icc
  -- Bound the two oscillatory integrals using `vdc_second_deriv`:
  have hvdc_both : ∀ s : ℝ, ‖∫ u in Set.Icc (-8 : ℝ) 8, ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) + s * u : ℝ) : ℂ))‖ ≤
      128 * Real.exp 4 * (M₀ + M₁) / Real.sqrt |lam| := fun s => by
    have hrew : (∫ u in Set.Icc (-8 : ℝ) 8, ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) + s * u : ℝ) : ℂ))) =
        ∫ u in (-8 : ℝ)..8, ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) + s * u : ℝ) : ℂ)) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-8 : ℝ) ≤ 8)]
    rw [hrew]
    let φs : ℝ → ℝ := fun u => -(lam * Real.exp u) + s * u
    have hφs_sm : ContDiff ℝ 2 φs :=
      (((contDiff_const.mul Real.contDiff_exp).neg).add (contDiff_const.mul contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hφs'' : ∀ u : ℝ, deriv (deriv φs) u = -(lam * Real.exp u) := fun u => by
      have hd1 : deriv φs = fun w => -(lam * Real.exp w) + s := funext fun w => by
        have h : HasDerivAt φs (-(lam * Real.exp w) + s * 1) w :=
          (((Real.hasDerivAt_exp w).const_mul lam).neg).add ((hasDerivAt_id' w).const_mul s)
        simpa only [mul_one] using h.deriv
      rw [hd1]
      have h2 := (((Real.hasDerivAt_exp u).const_mul lam).neg).add_const s
      exact h2.deriv
    have hc_pos : 0 < |lam| * Real.exp (-8) := by positivity
    have hsign : (∀ u ∈ Set.Icc (-8 : ℝ) 8, |lam| * Real.exp (-8) ≤ deriv (deriv φs) u) ∨
        (∀ u ∈ Set.Icc (-8 : ℝ) 8, |lam| * Real.exp (-8) ≤ -(deriv (deriv φs) u)) := by
      rcases le_or_gt 0 lam with hlp | hln
      · right; intro u hu; rw [hφs'' u, neg_neg, abs_of_nonneg hlp]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.1) hlp
      · left; intro u hu; rw [hφs'' u, abs_of_neg hln]
        have : -lam * Real.exp u = -(lam * Real.exp u) := by ring
        rw [← this]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.1) (by linarith)
    have hv := vdc_second_deriv (by norm_num : (-8 : ℝ) ≤ 8) hc_pos hM₀ hM₁
      (hψ.of_le (WithTop.coe_le_coe.mpr le_top)) hφs_sm h0 h1 hsign
    refine hv.trans ?_
    have hsq : Real.sqrt (|lam| * Real.exp (-8)) = Real.sqrt |lam| * Real.exp (-4) := by
      rw [Real.sqrt_mul (abs_nonneg lam), show Real.exp (-8) = (Real.exp (-4)) ^ 2 by
        rw [← Real.exp_nat_mul]; congr 1; norm_num, Real.sqrt_sq (Real.exp_pos _).le]
    rw [hsq]
    have hinv : 8 / (Real.sqrt |lam| * Real.exp (-4)) = 8 * Real.exp 4 / Real.sqrt |lam| := by
      rw [Real.exp_neg]; field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < |lam|)).ne', (Real.exp_pos 4).ne']
    rw [hinv]
    calc (8 * Real.exp 4 / Real.sqrt |lam|) * (M₀ + (8 - -8) * M₁)
        ≤ (8 * Real.exp 4 / Real.sqrt |lam|) * (16 * (M₀ + M₁)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 128 * Real.exp 4 * (M₀ + M₁) / Real.sqrt |lam| := by ring
  have hnorm_cpow1 : ∀ s : ℝ, ‖((X / 2 : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I)‖ = 1 := fun s => by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
      ← Complex.ofReal_log (by positivity),
      show ((Real.log (X / 2) : ℝ) : ℂ) * ((s : ℂ) * Complex.I) = ((Real.log (X / 2) * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hcoeff := hK_dec t (X * Real.exp 0) ht (by positivity) (hXeu_le2 0 (by norm_num))
  have hnorm_cP : ‖cP‖ ≤ 2 / Real.sqrt |t| := by
    dsimp only [cP]; rw [norm_mul, norm_mul, norm_inv, Complex.norm_ofNat, hnorm_cpow1 (2 * t), mul_one]
    calc (4 : ℝ)⁻¹ * ‖scsKPosCoeff t‖ ≤ (4 : ℝ)⁻¹ * (8 / Real.sqrt |t|) := mul_le_mul_of_nonneg_left hcoeff.2.1 (by norm_num)
      _ = 2 / Real.sqrt |t| := by ring
  have hnorm_cN : ‖cN‖ ≤ 2 / Real.sqrt |t| := by
    dsimp only [cN]; rw [norm_mul, norm_mul, norm_inv, Complex.norm_ofNat,
      show -(((2 * t : ℝ) : ℂ) * Complex.I) = (((-(2 * t) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      hnorm_cpow1 (-(2 * t)), mul_one]
    calc (4 : ℝ)⁻¹ * ‖scsKNegCoeff t‖ ≤ (4 : ℝ)⁻¹ * (8 / Real.sqrt |t|) := mul_le_mul_of_nonneg_left hcoeff.2.2.1 (by norm_num)
      _ = 2 / Real.sqrt |t| := by ring
  have hbd_P : ‖∫ u in Set.Icc (-8 : ℝ) 8, fP u‖ ≤ 256 * Real.exp 4 * (M₀ + M₁) / (Real.sqrt |t| * Real.sqrt |lam|) := by
    dsimp only [fP]; rw [integral_const_mul, norm_mul]
    calc ‖cP‖ * ‖∫ u in Set.Icc (-8 : ℝ) 8, ψ u * Complex.exp (Complex.I * ((φP u : ℝ) : ℂ))‖
        ≤ (2 / Real.sqrt |t|) * (128 * Real.exp 4 * (M₀ + M₁) / Real.sqrt |lam|) :=
          mul_le_mul hnorm_cP (hvdc_both (2 * t)) (norm_nonneg _) (by positivity)
      _ = 256 * Real.exp 4 * (M₀ + M₁) / (Real.sqrt |t| * Real.sqrt |lam|) := by ring
  have hbd_N : ‖∫ u in Set.Icc (-8 : ℝ) 8, fN u‖ ≤ 256 * Real.exp 4 * (M₀ + M₁) / (Real.sqrt |t| * Real.sqrt |lam|) := by
    dsimp only [fN]; rw [integral_const_mul, norm_mul]
    have hrewN : (fun u => ψ u * Complex.exp (Complex.I * ((φN u : ℝ) : ℂ))) =
        fun u => ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) + (-(2 * t)) * u : ℝ) : ℂ)) := by
      funext u; have harg : φN u = -(lam * Real.exp u) + -(2 * t) * u := by dsimp only [φN]; ring
      rw [harg]
    rw [hrewN]
    calc ‖cN‖ * ‖∫ u in Set.Icc (-8 : ℝ) 8, ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) + (-(2 * t)) * u : ℝ) : ℂ))‖
        ≤ (2 / Real.sqrt |t|) * (128 * Real.exp 4 * (M₀ + M₁) / Real.sqrt |lam|) :=
          mul_le_mul hnorm_cN (hvdc_both (-(2 * t))) (norm_nonneg _) (by positivity)
      _ = 256 * Real.exp 4 * (M₀ + M₁) / (Real.sqrt |t| * Real.sqrt |lam|) := by ring
  have hbd_R : ‖∫ u in Set.Icc (-8 : ℝ) 8, fR u‖ ≤
      36 * C_K * Real.exp 16 * (M₀ * X ^ 2 * (1 + |Real.log X| + Real.log (1 + |t|)) / |t|) := by
    have hpt : ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖fR u‖ ≤
        (9 / 4 : ℝ) * C_K * Real.exp 16 * (M₀ * X ^ 2 * (1 + |Real.log X| + Real.log (1 + |t|)) / |t|) := fun u hu => by
      dsimp only [fR]
      rw [norm_mul, norm_inv, Complex.norm_ofNat, norm_mul, norm_mul, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpos : 0 < X * Real.exp u := mul_pos hX (Real.exp_pos u)
      have hrem := (hK_dec t (X * Real.exp u) ht hpos (hXeu_le2 u hu)).2.2.2
      have hsq : (X * Real.exp u) ^ 2 ≤ X ^ 2 * Real.exp 16 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith [hu.2])) (sq_nonneg X)
      have hlg : 1 + |Real.log (X * Real.exp u)| + Real.log (1 + |t|) ≤ 9 * (1 + |Real.log X| + Real.log (1 + |t|)) := by
        rw [Real.log_mul hX.ne' (Real.exp_pos u).ne', Real.log_exp]
        have h1 : |Real.log X + u| ≤ |Real.log X| + |u| := abs_add_le _ _
        have h2 : |u| ≤ 8 := abs_le.mpr hu
        have h3 : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
        have h4 : 0 ≤ |Real.log X| := abs_nonneg _
        linarith
      have hrem2 : ‖scsKRem t (X * Real.exp u)‖ ≤
          9 * C_K * Real.exp 16 * (X ^ 2 * (1 + |Real.log X| + Real.log (1 + |t|)) / |t|) := by
        calc ‖scsKRem t (X * Real.exp u)‖
            ≤ C_K * (X * Real.exp u) ^ 2 * (1 + |Real.log (X * Real.exp u)| + Real.log (1 + |t|)) / |t| := hrem
          _ ≤ C_K * (X ^ 2 * Real.exp 16) * (9 * (1 + |Real.log X| + Real.log (1 + |t|))) / |t| := by
              have : 0 ≤ 1 + |Real.log (X * Real.exp u)| + Real.log (1 + |t|) := by
                have := Real.log_nonneg (show 1 ≤ 1 + |t| by linarith [abs_nonneg t])
                linarith [abs_nonneg (Real.log (X * Real.exp u))]
              gcongr
          _ = 9 * C_K * Real.exp 16 * (X ^ 2 * (1 + |Real.log X| + Real.log (1 + |t|)) / |t|) := by ring
      calc (4 : ℝ)⁻¹ * (‖ψ u‖ * ‖scsKRem t (X * Real.exp u)‖)
          ≤ (4 : ℝ)⁻¹ * (M₀ * (9 * C_K * Real.exp 16 * (X ^ 2 * (1 + |Real.log X| + Real.log (1 + |t|)) / |t|))) := by gcongr; exact h0 u hu
        _ = (9 / 4 : ℝ) * C_K * Real.exp 16 * (M₀ * X ^ 2 * (1 + |Real.log X| + Real.log (1 + |t|)) / |t|) := by ring
    refine (norm_setIntegral_le_of_norm_le_const (by simp) hpt).trans_eq ?_
    rw [Real.volume_real_Icc_of_le (by norm_num : (-8 : ℝ) ≤ 8)]; ring
  unfold r7SpectralIntegral
  rw [setIntegral_congr_fun measurableSet_Icc hsplit_pt,
    integral_add (f := fun u => fP u + fN u) (g := fR) (hfP_int.add hfN_int) hfR_int,
    integral_add (f := fP) (g := fN) hfP_int hfN_int]
  have htri : ‖(∫ u in Set.Icc (-8 : ℝ) 8, fP u) + (∫ u in Set.Icc (-8 : ℝ) 8, fN u) +
      (∫ u in Set.Icc (-8 : ℝ) 8, fR u)‖ ≤
      ‖∫ u in Set.Icc (-8 : ℝ) 8, fP u‖ + ‖∫ u in Set.Icc (-8 : ℝ) 8, fN u‖ + ‖∫ u in Set.Icc (-8 : ℝ) 8, fR u‖ := by
    refine (norm_add_le _ _).trans ?_
    gcongr; exact norm_add_le _ _
  refine htri.trans ?_
  have hA1 : 0 ≤ (M₀ + M₁) / (Real.sqrt |t| * Real.sqrt |lam|) := by positivity
  have hA2 : 0 ≤ M₀ * X ^ 2 * (1 + |Real.log X| + Real.log (1 + |t|)) / |t| := by
    have := Real.log_nonneg (show 1 ≤ 1 + |t| by linarith [abs_nonneg t]); positivity
  calc _ ≤ (512 * Real.exp 4) * ((M₀ + M₁) / (Real.sqrt |t| * Real.sqrt |lam|)) +
            (36 * C_K * Real.exp 16) * (M₀ * X ^ 2 * (1 + |Real.log X| + Real.log (1 + |t|)) / |t|) := by
          have h512 : 256 * Real.exp 4 * (M₀ + M₁) / (Real.sqrt |t| * Real.sqrt |lam|) +
              256 * Real.exp 4 * (M₀ + M₁) / (Real.sqrt |t| * Real.sqrt |lam|) =
              (512 * Real.exp 4) * ((M₀ + M₁) / (Real.sqrt |t| * Real.sqrt |lam|)) := by ring
          linarith [hbd_P, hbd_N, hbd_R, h512]
    _ ≤ max (512 * Real.exp 4) (36 * C_K * Real.exp 16) * ((M₀ + M₁) / (Real.sqrt |t| * Real.sqrt |lam|)) +
          max (512 * Real.exp 4) (36 * C_K * Real.exp 16) * (M₀ * X ^ 2 * (1 + |Real.log X| + Real.log (1 + |t|)) / |t|) := by
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hA1) (mul_le_mul_of_nonneg_right (le_max_right _ _) hA2)
    _ = _ := by ring

/-- Helper: per-`j` Cauchy–Schwarz over `a ∈ A_set` on `μ_reg j` combining `sum_ordinaryCost_singleton_le` (Left)
and `scs_di_regular_large_sieve_Icc` (Right). -/
theorem scs_reg_per_j_cs {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_lr : ℝ, 0 < C_lr ∧
      ∀ {A_set : Finset ℕ} {m₀ s_cusp h₁ N A_lo A_hi j : ℕ} {ε : ℤ} {X M_wa K_bd A_res : ℝ}
        {φ : ℝ → ℂ} {W_a cR : ℕ → ℂ},
        |ε| = 1 → (hm₀ : 0 < m₀) → (hs : 0 < s_cusp) → 0 < h₁ → 1 ≤ N → (hAlo : 1 ≤ A_lo) →
        0 < X → 0 ≤ M_wa → 0 ≤ K_bd →
        (hA_rng : ∀ a ∈ A_set, A_lo ≤ a ∧ a ≤ A_hi) →
        (∀ a ∈ A_set, ‖W_a a‖ ≤ M_wa) →
        ContDiff ℝ ∞ φ → Function.support φ ⊆ Set.Icc (-8 : ℝ) 8 →
        ∀ (P : ∀ (a : ℕ) (ha : a ∈ A_set),
          haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a ha).1; omega) hm₀.ne') hs.ne'⟩
          ScsAnyRes (a * m₀) s_cusp ε A_res),
        (∀ (a : ℕ) (ha : a ∈ A_set),
          haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a ha).1; omega) hm₀.ne') hs.ne'⟩
          let Pa := P a ha
          let _ := Pa.mΩ
          ∀ᵐ i ∂Pa.μ_reg j, ‖r7SpectralIntegral X φ (Pa.K i)‖ ≤ K_bd) →
        (∑ a ∈ A_set.attach,
          haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a.1 a.2).1; omega) hm₀.ne') hs.ne'⟩
          let Pa := P a.1 a.2
          let _ := Pa.mΩ
          ‖W_a a.1‖ * ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤
          C_lr * M_wa * K_bd * ((2 : ℝ) ^ (2 * j)) ^ (1 + δ / 2) *
            ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) *
            Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
            Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
            Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR) *
            (((2 : ℝ) ^ (2 * j)) + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))) := by
  obtain ⟨C_reg, hCreg_pos, hregL⟩ := sum_ordinaryCost_singleton_le hδ
  obtain ⟨C_di, hCdi_pos, hdiR⟩ := scs_di_regular_large_sieve_Icc hδ
  refine ⟨Real.sqrt (2 * C_reg) * Real.sqrt C_di, by positivity, ?_⟩
  intro A_set m₀ s_cusp h₁ N A_lo A_hi j ε X M_wa K_bd A_res φ W_a cR
    hε hm₀ hs hh₁ hN hAlo hX hMwa hKbd hA_rng hWa hφ hsupp P hK_ae
  have hSL : ∀ m ∈ ({h₁} : Finset ℕ), 0 < m := fun m hm => by rw [Finset.mem_singleton.mp hm]; exact hh₁
  have hSR : ∀ n ∈ Finset.Icc 1 N, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hcs_nn : 0 ≤ coeffSq (Finset.Icc 1 N) cR := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlev_pos : (0 : ℝ) < ((A_lo * m₀ * s_cusp : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) hm₀) hs
  set T : ℝ := (2 : ℝ) ^ (2 * j)
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  -- Apply `norm_integral_spectral_cs` at each `a`, then Finset Cauchy–Schwarz over `a ∈ A_set.attach`:
  let IL : {a // a ∈ A_set} → ℝ := fun a =>
    haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a.1 a.2).1; omega) hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2
    let _ := Pa.mΩ
    ∫ i, ‖packet Pa.B {h₁} (fun _ => 1) 0 i‖ ^ 2 ∂Pa.μ_reg j
  let IR : {a // a ∈ A_set} → ℝ := fun a =>
    haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a.1 a.2).1; omega) hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2
    let _ := Pa.mΩ
    ∫ i, ‖packet Pa.B' (Finset.Icc 1 N) cR 0 i‖ ^ 2 ∂Pa.μ_reg j
  have hIL_nn : ∀ a, 0 ≤ IL a := fun a => by
    dsimp only [IL]
    have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a.1 a.2).1; omega) hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2; let _ := Pa.mΩ; exact integral_nonneg fun _ => sq_nonneg _
  have hIR_nn : ∀ a, 0 ≤ IR a := fun a => by
    dsimp only [IR]
    have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a.1 a.2).1; omega) hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2; let _ := Pa.mΩ; exact integral_nonneg fun _ => sq_nonneg _
  have hstep1 : (∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a.1 a.2).1; omega) hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        ‖W_a a.1‖ * ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤
      M_wa * K_bd * ∑ a ∈ A_set.attach, Real.sqrt (IL a) * Real.sqrt (IR a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a.1 a.2).1; omega) hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2
    let _ : MeasurableSpace Pa.Ω := Pa.mΩ
    have hint_tot := (scs_any_formula_split Pa hX hφ hsupp hSL hSR (fun _ => 1) cR).1
    have hF_j := hint_tot.mono_measure ((Measure.le_add_right (Measure.le_add_left le_rfl)).trans
      (Measure.le_sum (fun k => Pa.μ_hol k + Pa.μ_reg k + Pa.μ_exc k) j))
    have hcs := norm_integral_spectral_cs hKbd (hK_ae a.1 a.2) hF_j (Pa.reg_bound_L j hSL (fun _ => 1)).1 (Pa.reg_bound_R j hSR cR).1
    calc ‖W_a a.1‖ * ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖
        ≤ M_wa * (K_bd * Real.sqrt (IL a) * Real.sqrt (IR a)) :=
          mul_le_mul (hWa a.1 a.2) hcs (norm_nonneg _) hMwa
      _ = M_wa * K_bd * (Real.sqrt (IL a) * Real.sqrt (IR a)) := by ring
  have hfin_cs : (∑ a ∈ A_set.attach, Real.sqrt (IL a) * Real.sqrt (IR a)) ≤
      Real.sqrt (∑ a ∈ A_set.attach, IL a) * Real.sqrt (∑ a ∈ A_set.attach, IR a) := by
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq A_set.attach (fun a => Real.sqrt (IL a)) (fun a => Real.sqrt (IR a))
    simp only [Real.sq_sqrt (hIL_nn _), Real.sq_sqrt (hIR_nn _)] at hsq
    calc (∑ a ∈ A_set.attach, Real.sqrt (IL a) * Real.sqrt (IR a)) *
          (∑ a ∈ A_set.attach, Real.sqrt (IL a) * Real.sqrt (IR a))
        = (∑ a ∈ A_set.attach, Real.sqrt (IL a) * Real.sqrt (IR a)) ^ 2 := (sq _).symm
      _ ≤ (∑ a ∈ A_set.attach, IL a) * (∑ a ∈ A_set.attach, IR a) := hsq
      _ = (Real.sqrt (∑ a ∈ A_set.attach, IL a) * Real.sqrt (∑ a ∈ A_set.attach, IR a)) *
          (Real.sqrt (∑ a ∈ A_set.attach, IL a) * Real.sqrt (∑ a ∈ A_set.attach, IR a)) := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (Finset.sum_nonneg fun a _ => hIL_nn a),
          Real.mul_self_sqrt (Finset.sum_nonneg fun a _ => hIR_nn a)]
  -- Bound `∑ IL a` via `sum_ordinaryCost_singleton_le`:
  have hsum_IL : (∑ a ∈ A_set.attach, IL a) ≤
      2 * C_reg * T ^ 2 * ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) := by
    have hper : ∀ a ∈ A_set.attach, IL a ≤
        R15Spec.ordinaryCost (a.1 * (m₀ * s_cusp)) 1 (2 ^ (2 * j)) {h₁} (fun _ => 1) +
        R15Spec.ordinaryCost (a.1 * (m₀ * s_cusp)) (-1) (2 ^ (2 * j)) {h₁} (fun _ => 1) := fun a _ => by
      dsimp only [IL]
      have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a.1 a.2).1; omega) hm₀.ne') hs.ne'⟩
      let Pa := P a.1 a.2
      have h1 := (Pa.reg_bound_L j hSL (fun _ => 1)).2
      simp only [map_one] at h1
      exact h1.trans_eq (by rw [mul_assoc])
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_attach A_set (fun a => R15Spec.ordinaryCost (a * (m₀ * s_cusp)) 1 (2 ^ (2 * j)) {h₁} (fun _ => 1)),
      Finset.sum_attach A_set (fun a => R15Spec.ordinaryCost (a * (m₀ * s_cusp)) (-1) (2 ^ (2 * j)) {h₁} (fun _ => 1))]
    have hApos : ∀ a ∈ A_set, 0 < a := fun a ha => by have := (hA_rng a ha).1; omega
    have h1 := hregL (2 ^ (2 * j)) (m₀ * s_cusp) h₁ (Nat.one_le_pow _ 2 (by norm_num)) (Nat.mul_pos hm₀ hs) hh₁ 1 (by norm_num) A_set hApos
    have h2 := hregL (2 ^ (2 * j)) (m₀ * s_cusp) h₁ (Nat.one_le_pow _ 2 (by norm_num)) (Nat.mul_pos hm₀ hs) hh₁ (-1) (by norm_num) A_set hApos
    have hTcast : (((2 ^ (2 * j) : ℕ) : ℝ)) = T := by dsimp only [T]; push_cast; rfl
    rw [hTcast] at h1 h2; linarith
  -- Bound `∑ IR a` via `scs_di_regular_large_sieve_Icc`:
  have hsum_IR : (∑ a ∈ A_set.attach, IR a) ≤
      C_di * ((Nat.log 2 N + 1 : ℕ) : ℝ) * (T * (N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ δ *
        (T ^ 2 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR) := by
    have hper : ∀ a ∈ A_set.attach, IR a ≤
        C_di * ((Nat.log 2 N + 1 : ℕ) : ℝ) * (T * (N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ δ *
          (T ^ 2 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR := fun a _ => by
      dsimp only [IR]
      have ha_lo := (hA_rng a.1 a.2).1
      have ha_hi := (hA_rng a.1 a.2).2
      have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hm₀.ne') hs.ne'⟩
      let Pa := P a.1 a.2
      have h1 := hdiR Pa hε j N hN cR
      have hlev_hi : ((a.1 * m₀ * s_cusp : ℕ) : ℝ) ≤ ((A_hi * m₀ * s_cusp : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right s_cusp (Nat.mul_le_mul_right m₀ ha_hi)
      have hlev_lo : ((A_lo * m₀ * s_cusp : ℕ) : ℝ) ≤ ((a.1 * m₀ * s_cusp : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right s_cusp (Nat.mul_le_mul_right m₀ ha_lo)
      have hdiv : (N : ℝ) / ((a.1 * m₀ * s_cusp : ℕ) : ℝ) ≤ (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlev_pos hlev_lo
      have hpow : (T * (N : ℝ) * ((a.1 * m₀ * s_cusp : ℕ) : ℝ)) ^ δ ≤
          (T * (N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ δ :=
        Real.rpow_le_rpow (by positivity) (by gcongr) hδ.le
      exact h1.trans (by gcongr)
    calc _ ≤ ∑ _a ∈ A_set.attach,
            (C_di * ((Nat.log 2 N + 1 : ℕ) : ℝ) * (T * (N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ δ *
              (T ^ 2 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) :=
          Finset.sum_le_sum hper
      _ = _ := by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
  have hsq_add : Real.sqrt (T ^ 2 + (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) ≤
      T + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hnn : 0 ≤ (N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ) := by positivity
    nlinarith [Real.mul_self_sqrt hnn, Real.sqrt_nonneg ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))]
  have hsq_pow : Real.sqrt ((T * (N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ δ) =
      T ^ (δ / 2) * ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show δ * (1 / 2 : ℝ) = δ / 2 by ring, mul_assoc, Real.mul_rpow hT_pos.le (by positivity)]
  have hT_pow : T * T ^ (δ / 2) = T ^ (1 + δ / 2) := by
    calc T * T ^ (δ / 2) = T ^ (1 : ℝ) * T ^ (δ / 2) := by rw [Real.rpow_one]
      _ = T ^ (1 + δ / 2) := (Real.rpow_add hT_pos 1 (δ / 2)).symm
  have hsqL : Real.sqrt (∑ a ∈ A_set.attach, IL a) ≤
      Real.sqrt (2 * C_reg) * T * Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) := by
    refine (Real.sqrt_le_sqrt hsum_IL).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hT_pos.le]
  have hsqR : Real.sqrt (∑ a ∈ A_set.attach, IR a) ≤
      Real.sqrt C_di * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
        (T ^ (δ / 2) * ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2)) *
        (T + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))) *
        Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR) := by
    refine (Real.sqrt_le_sqrt hsum_IR).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul hCdi_pos.le, hsq_pow]
    gcongr
  refine hstep1.trans ?_
  calc M_wa * K_bd * ∑ a ∈ A_set.attach, Real.sqrt (IL a) * Real.sqrt (IR a)
      ≤ M_wa * K_bd * (Real.sqrt (∑ a ∈ A_set.attach, IL a) * Real.sqrt (∑ a ∈ A_set.attach, IR a)) :=
        mul_le_mul_of_nonneg_left hfin_cs (by positivity)
    _ ≤ M_wa * K_bd * ((Real.sqrt (2 * C_reg) * T * Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ))) *
          (Real.sqrt C_di * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
            (T ^ (δ / 2) * ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2)) *
            (T + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))) *
            Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR))) := by
        gcongr
    _ = Real.sqrt (2 * C_reg) * Real.sqrt C_di * M_wa * K_bd * (T * T ^ (δ / 2)) *
          ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) *
          Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
          Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
          Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR) *
          (T + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))) := by ring
    _ = _ := by rw [hT_pow]

/-- Helper: swap `∑ a ∈ A_set.attach` and `∑' j : ℕ` for the regular spectral sum. -/
theorem scs_reg_sum_tsum_eq {A_set : Finset ℕ} {m₀ s_cusp h₁ N : ℕ} {ε : ℤ} {X A_res : ℝ}
    {φ : ℝ → ℂ} {W_a cR : ℕ → ℂ} (hm₀ : 0 < m₀) (hs : 0 < s_cusp) (hh₁ : 0 < h₁)
    (hX : 0 < X) (hA_pos : ∀ a ∈ A_set, 0 < a)
    (hφ : ContDiff ℝ ∞ φ) (hsupp : Function.support φ ⊆ Set.Icc (-8 : ℝ) 8)
    (P : ∀ (a : ℕ) (ha : a ∈ A_set),
      haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') hs.ne'⟩
      ScsAnyRes (a * m₀) s_cusp ε A_res) :
    (∑ a ∈ A_set.attach,
      haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
      let Pa := P a.1 a.2
      let _ := Pa.mΩ
      ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
        (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) =
    ∑' j : ℕ, ∑ a ∈ A_set.attach,
      haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
      let Pa := P a.1 a.2
      let _ := Pa.mΩ
      ‖W_a a.1‖ * ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
        (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖ := by
  have hSL : ∀ m ∈ ({h₁} : Finset ℕ), 0 < m := fun m hm => by rw [Finset.mem_singleton.mp hm]; exact hh₁
  have hSR : ∀ n ∈ Finset.Icc 1 N, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hsumm : ∀ a ∈ A_set.attach,
      haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
      let Pa := P a.1 a.2
      let _ := Pa.mΩ
      Summable (fun j : ℕ => ‖W_a a.1‖ * ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
        (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) := fun a _ => by
    have : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
    let Pa := P a.1 a.2
    let _ : MeasurableSpace Pa.Ω := Pa.mΩ
    refine Summable.mul_left ‖W_a a.1‖ ?_
    have hint_tot := (scs_any_formula_split Pa hX hφ hsupp hSL hSR (fun _ => 1) cR).1
    have hfin : (∑' j : ℕ, ∫⁻ i, ‖r7SpectralIntegral X φ (Pa.K i) *
        (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i)‖ₑ ∂Pa.μ_reg j) < ⊤ := by
      have h1 := hint_tot.2
      rw [HasFiniteIntegral, lintegral_sum_measure] at h1
      refine lt_of_le_of_lt (tsum_le_tsum fun j =>
        lintegral_mono' (Measure.le_add_right (Measure.le_add_left le_rfl)) le_rfl) h1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (ENNReal.summable_toReal hfin.ne)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)]
    · exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfin.ne
        (Summable.le_tsum (f := fun k : ℕ => ∫⁻ i, ‖r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i)‖ₑ ∂Pa.μ_reg k)
          CompleteLattice.summable j fun _ _ => bot_le))
        (lintegral_mono fun i => by rw [ofReal_norm])
    · exact (hint_tot.aestronglyMeasurable.mono_measure ((Measure.le_add_right (Measure.le_add_left le_rfl)).trans
        (Measure.le_sum (fun k => Pa.μ_hol k + Pa.μ_reg k + Pa.μ_exc k) j))).norm
  simp_rw [← tsum_mul_left]
  exact (Summable.tsum_finsetSum hsumm).symm

/-- Tail-decay helper for `2 ≤ j` and `4 * F_osc ^ (1 + δ) < 2 ^ (2 * j)` with `m = Nat.ceil (3 / δ) + 2`. -/
theorem scs_reg_tail_factor_le {δ F_osc : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10) (hF : 1 ≤ F_osc)
    {j : ℕ} (hgt : 4 * F_osc ^ (1 + δ) < (2 : ℝ) ^ (2 * j)) :
    let m : ℕ := Nat.ceil (3 / δ) + 2
    let T : ℝ := (2 : ℝ) ^ (2 * j)
    ((j : ℝ) + 1) * (F_osc / T) ^ (2 * m) * T ^ (2 + δ / 2) ≤ (1 / 4 : ℝ) ^ j := by
  intro m T
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hT_ge1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hF_pos : 0 < F_osc := by linarith
  have hj1 : (j : ℝ) + 1 ≤ T ^ ((1 : ℝ) / 2) := by
    have h1 : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
    refine h1.trans_eq ?_
    dsimp only [T]
    rw [← Real.rpow_natCast (2 : ℝ) (2 * j), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (2 : ℝ) j]
    congr 1; push_cast; ring
  have hTd : ((j : ℝ) + 1) * T ^ (2 + δ / 2) ≤ T ^ (3 : ℕ) := by
    calc ((j : ℝ) + 1) * T ^ (2 + δ / 2)
        ≤ T ^ ((1 : ℝ) / 2) * T ^ (2 + δ / 2) := mul_le_mul_of_nonneg_right hj1 (by positivity)
      _ = T ^ ((1 : ℝ) / 2 + (2 + δ / 2)) := (Real.rpow_add hT_pos _ _).symm
      _ ≤ T ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
      _ = T ^ (3 : ℕ) := Real.rpow_natCast T 3
  have hm4 : 4 ≤ 2 * m := by dsimp only [m]; omega
  have h2m4_ge : 6 / δ ≤ ((2 * m - 4 : ℕ) : ℝ) := by
    have h1 : 3 / δ ≤ (Nat.ceil (3 / δ) : ℝ) := Nat.le_ceil (3 / δ)
    have h2 : 2 * m - 4 = 2 * Nat.ceil (3 / δ) := by dsimp only [m]; omega
    have h6 : 6 / δ = 2 * (3 / δ) := by ring
    rw [h2]; push_cast; linarith
  have hδmul : 6 ≤ δ * ((2 * m - 4 : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left h2m4_ge hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h1; linarith
  have hT_big : F_osc ^ (2 * m) ≤ T ^ (2 * m - 4) := by
    have h1 : F_osc ^ (1 + δ) ≤ T := by
      have : 0 ≤ F_osc ^ (1 + δ) := by positivity
      linarith
    calc F_osc ^ (2 * m)
        = F_osc ^ ((2 * m : ℕ) : ℝ) := (Real.rpow_natCast F_osc _).symm
      _ ≤ F_osc ^ ((1 + δ) * ((2 * m - 4 : ℕ) : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hF ?_
          have hsub : ((2 * m - 4 : ℕ) : ℝ) = (2 * m : ℝ) - 4 := by rw [Nat.cast_sub hm4]; push_cast; ring
          have hexp : (1 + δ) * ((2 * m - 4 : ℕ) : ℝ) = ((2 * m - 4 : ℕ) : ℝ) + δ * ((2 * m - 4 : ℕ) : ℝ) := by ring
          rw [hexp, hsub]; rw [hsub] at hδmul; push_cast; linarith
      _ = (F_osc ^ (1 + δ)) ^ ((2 * m - 4 : ℕ) : ℝ) := Real.rpow_mul hF_pos.le _ _
      _ = (F_osc ^ (1 + δ)) ^ (2 * m - 4) := Real.rpow_natCast _ _
      _ ≤ T ^ (2 * m - 4) := pow_le_pow_left₀ (by positivity) h1 _
  have hpow_split : T ^ (2 * m) = T ^ (2 * m - 4) * T ^ 3 * T := by
    rw [← pow_add, ← pow_succ]; exact congrArg (T ^ ·) (by omega)
  have hT4 : T⁻¹ = (1 / 4 : ℝ) ^ j := by
    dsimp only [T]; rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, one_div, inv_pow]
  calc ((j : ℝ) + 1) * (F_osc / T) ^ (2 * m) * T ^ (2 + δ / 2)
      = (F_osc / T) ^ (2 * m) * (((j : ℝ) + 1) * T ^ (2 + δ / 2)) := by ring
    _ ≤ (F_osc / T) ^ (2 * m) * T ^ (3 : ℕ) := mul_le_mul_of_nonneg_left hTd (by positivity)
    _ = F_osc ^ (2 * m) * T ^ 3 / (T ^ (2 * m - 4) * T ^ 3 * T) := by rw [div_pow, hpow_split]; ring
    _ = (F_osc ^ (2 * m) / T ^ (2 * m - 4)) * T⁻¹ := by
        field_simp [(pow_pos hT_pos _).ne', hT_pos.ne']
    _ ≤ 1 * T⁻¹ := mul_le_mul_of_nonneg_right ((div_le_one (pow_pos hT_pos _)).mpr hT_big) (by positivity)
    _ = (1 / 4 : ℝ) ^ j := by rw [one_mul, hT4]

set_option maxHeartbeats 800000 in
/-- **Master Regular Channel Bound — Low Oscillation (`lam = 0`, arbitrary `C^∞` `φ`)**. -/
theorem scs_reg_channel_low_osc_le {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10) :
    let m : ℕ := Nat.ceil (3 / δ) + 2
    ∃ C_r : ℝ, 0 < C_r ∧
      ∀ {A_set : Finset ℕ} {m₀ s_cusp h₁ N A_lo A_hi : ℕ} {ε : ℤ} {X M_wa M_φ B_φ A_res : ℝ}
        {φ : ℝ → ℂ} {W_a cR : ℕ → ℂ},
        |ε| = 1 → (hm₀ : 0 < m₀) → (hs : 0 < s_cusp) → 0 < h₁ → 1 ≤ N → (hAlo : 1 ≤ A_lo) →
        0 < X → X ≤ 1 → 0 ≤ M_wa → 0 ≤ M_φ → 1 ≤ B_φ → 0 ≤ A_res →
        (hA_rng : ∀ a ∈ A_set, A_lo ≤ a ∧ a ≤ A_hi) →
        (∀ a ∈ A_set, ‖W_a a‖ ≤ M_wa) →
        ContDiff ℝ ∞ φ → Function.support φ ⊆ Set.Icc (-8 : ℝ) 8 →
        (∀ k ≤ 2 * m, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k φ u‖ ≤ M_φ * B_φ ^ k) →
        ∀ (P : ∀ (a : ℕ) (ha : a ∈ A_set),
          haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a ha).1; omega) hm₀.ne') hs.ne'⟩
          ScsAnyRes (a * m₀) s_cusp ε A_res),
        (∑ a ∈ A_set.attach,
          haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by have := (hA_rng a.1 a.2).1; omega) hm₀.ne') hs.ne'⟩
          let Pa := P a.1 a.2
          let _ := Pa.mΩ
          ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
            (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤
          C_r * M_wa * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) *
            ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) *
            Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
            Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
            Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR) *
            (1 + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))) := by
  intro m
  obtain ⟨C_lr, hClr_pos, hlr⟩ := scs_reg_per_j_cs hδ
  obtain ⟨C_m, hCm_pos, hdec⟩ := r7_kernel_decay_iter m
  refine ⟨C_lr * (512 * 64 + 2 * C_m), by positivity, ?_⟩
  intro A_set m₀ s_cusp h₁ N A_lo A_hi ε X M_wa M_φ B_φ A_res φ W_a cR
    hε hm₀ hs hh₁ hN hAlo hX hX1 hMwa hMφ hBφ hAres hA_rng hWa hφ hsupp hφ_d P
  have hA_pos : ∀ a ∈ A_set, 0 < a := fun a ha => by have := (hA_rng a ha).1; omega
  rw [scs_reg_sum_tsum_eq hm₀ hs hh₁ hX hA_pos hφ hsupp P]
  have hcs_nn : 0 ≤ coeffSq (Finset.Icc 1 N) cR := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Base : ℝ := C_lr * M_wa * M_φ * A_res * (1 + |Real.log X|) *
      ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) *
      Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
      Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
      Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR) *
      (1 + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)))
  have hBase_nn : 0 ≤ Base := by dsimp only [Base]; positivity
  set T_cut : ℝ := 4 * B_φ ^ (1 + δ)
  have hBφ_pos : 0 < B_φ := by linarith
  -- Per-`j` bound: either `T_j ≤ T_cut` (finite geometric sum) or `T_j > T_cut` (exponentially decaying tail)!
  let g_j : ℕ → ℝ := fun j =>
    if (2 : ℝ) ^ (2 * j) ≤ T_cut then
      Base * (256 * ((2 : ℝ) ^ (2 * j)) ^ (3 : ℕ))
    else
      Base * (C_m * (1 / 4 : ℝ) ^ j)
  have hper_j : ∀ j : ℕ,
      (∑ a ∈ A_set.attach,
        haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a.1 a.2
        let _ := Pa.mΩ
        ‖W_a a.1‖ * ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
          (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤ g_j j := fun j => by
    set T : ℝ := (2 : ℝ) ^ (2 * j)
    have hT_ge1 : 1 ≤ T := one_le_pow₀ (by norm_num)
    have hT_add : T + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)) ≤
        T * (1 + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))) := by
      nlinarith [Real.sqrt_nonneg ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))]
    dsimp only [g_j]
    split_ifs with hle
    · -- Low `j`: `T ≤ T_cut`, trivial `R7LogKernel` bound `K_bd = 256 * M_φ * A_res * (1 + |log X|) * (j + 1)`!
      have hK_ae : ∀ (a : ℕ) (ha : a ∈ A_set),
          haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') hs.ne'⟩
          let Pa := P a ha
          let _ := Pa.mΩ
          ∀ᵐ i ∂Pa.μ_reg j, ‖r7SpectralIntegral X φ (Pa.K i)‖ ≤
            256 * M_φ * A_res * (1 + |Real.log X|) * ((j : ℝ) + 1) := fun a ha => by
        have : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a ha
        let _ : MeasurableSpace Pa.Ω := Pa.mΩ
        have hkl := (Measure.absolutelyContinuous_of_le (Measure.le_add_right (Measure.le_add_left le_rfl))).ae_le (Pa.kernel_log j X hX)
        filter_upwards [Pa.reg_kernel j, hkl] with i hreg hlog
        change R7LogKernel j X (A_res * (1 + |Real.log X|) ^ 1 * (max 1 ((4 * Real.pi / X) ^ 2)) ^ Pa.a i)
          (fun v => Pa.K i (X * Real.exp v)) at hlog
        rw [hreg.1, Real.rpow_zero, mul_one, pow_one] at hlog
        have hpt_u : ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖φ u * Pa.K i (X * Real.exp u)‖ ≤
            16 * M_φ * A_res * (1 + |Real.log X|) * ((j : ℝ) + 1) := fun u hu => by
          rw [norm_mul]
          have hφ0 : ‖φ u‖ ≤ M_φ := by simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hφ_d 0 (by omega) u hu
          have hKu : ‖Pa.K i (X * Real.exp u)‖ ≤ 16 * (A_res * (1 + |Real.log X|)) * ((j : ℝ) + 1) := by
            rcases hlog with ⟨_, hb⟩ | ⟨_, _, _, _, _, _, hb⟩
            · have h16 : (1 + X) ^ 4 ≤ 16 := by
                calc (1 + X) ^ 4 ≤ (1 + 1) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
                  _ = 16 := by norm_num
              have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
              calc ‖Pa.K i (X * Real.exp u)‖ ≤ A_res * (1 + |Real.log X|) * (1 + X) ^ 4 := hb u hu
                _ ≤ A_res * (1 + |Real.log X|) * 16 := mul_le_mul_of_nonneg_left h16 (by positivity)
                _ ≤ 16 * (A_res * (1 + |Real.log X|)) * ((j : ℝ) + 1) := by nlinarith [show 0 ≤ A_res * (1 + |Real.log X|) by positivity]
            · exact (hb u hu).trans (by nlinarith [show 0 ≤ A_res * (1 + |Real.log X|) * ((j : ℝ) + 1) by positivity])
          calc ‖φ u‖ * ‖Pa.K i (X * Real.exp u)‖
              ≤ M_φ * (16 * (A_res * (1 + |Real.log X|)) * ((j : ℝ) + 1)) := mul_le_mul hφ0 hKu (norm_nonneg _) hMφ
            _ = 16 * M_φ * A_res * (1 + |Real.log X|) * ((j : ℝ) + 1) := by ring
        unfold r7SpectralIntegral
        refine (norm_setIntegral_le_of_norm_le_const (by simp) hpt_u).trans_eq ?_
        rw [Real.volume_real_Icc_of_le (by norm_num : (-8 : ℝ) ≤ 8)]; ring
      have h1 := hlr (cR := cR) hε hm₀ hs hh₁ hN hAlo hX hMwa (by positivity) hA_rng hWa hφ hsupp P hK_ae
      have hjT : ((j : ℝ) + 1) * T ^ (1 + δ / 2) * T ≤ T ^ (3 : ℕ) := by
        have hj1 : (j : ℝ) + 1 ≤ T ^ ((1 : ℝ) / 2) := by
          have h1 : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
          have h2 : T ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ j := by
            dsimp only [T]
            rw [← Real.rpow_natCast (2 : ℝ) (2 * j), ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) j]
            congr 1; push_cast; ring
          exact h1.trans_eq h2.symm
        calc ((j : ℝ) + 1) * T ^ (1 + δ / 2) * T
            ≤ T ^ ((1 : ℝ) / 2) * T ^ (1 + δ / 2) * T ^ (1 : ℝ) := by rw [Real.rpow_one]; gcongr
          _ = T ^ ((1 : ℝ) / 2 + (1 + δ / 2) + 1) := by rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
          _ ≤ T ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
          _ = T ^ (3 : ℕ) := Real.rpow_natCast T 3
      refine h1.trans ?_
      calc _ ≤ C_lr * M_wa * (256 * M_φ * A_res * (1 + |Real.log X|) * ((j : ℝ) + 1)) * T ^ (1 + δ / 2) *
              ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) *
              Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
              Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
              Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR) *
              (T * (1 + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)))) := by gcongr
        _ = Base * (256 * (((j : ℝ) + 1) * T ^ (1 + δ / 2) * T)) := by dsimp only [Base]; ring
        _ ≤ Base * (256 * T ^ (3 : ℕ)) := by gcongr
    · -- Tail `j`: `T > T_cut = 4 * B_φ^(1 + δ) ≥ 4`, hence `2 ≤ j`! Apply `r7_kernel_decay_iter m`!
      push Not at hle
      have hj2 : 2 ≤ j := by
        by_contra hlt; push Not at hlt
        have hT4 : T ≤ 4 := by
          dsimp only [T]; interval_cases j <;> norm_num
        have hTc4 : 4 ≤ T_cut := by dsimp only [T_cut]; linarith [Real.one_le_rpow hBφ (by positivity : (0 : ℝ) ≤ 1 + δ)]
        linarith
      have hK_ae : ∀ (a : ℕ) (ha : a ∈ A_set),
          haveI : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') hs.ne'⟩
          let Pa := P a ha
          let _ := Pa.mΩ
          ∀ᵐ i ∂Pa.μ_reg j, ‖r7SpectralIntegral X φ (Pa.K i)‖ ≤
            C_m * M_φ * (A_res * (1 + |Real.log X|)) * ((j : ℝ) + 1) * (B_φ / T) ^ (2 * m) := fun a ha => by
        have : NeZero (a * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') hs.ne'⟩
        let Pa := P a ha
        let _ : MeasurableSpace Pa.Ω := Pa.mΩ
        have hkl := (Measure.absolutelyContinuous_of_le (Measure.le_add_right (Measure.le_add_left le_rfl))).ae_le (Pa.kernel_log j X hX)
        filter_upwards [Pa.reg_kernel j, hkl] with i hreg hlog
        change R7LogKernel j X (A_res * (1 + |Real.log X|) ^ 1 * (max 1 ((4 * Real.pi / X) ^ 2)) ^ Pa.a i)
          (fun v => Pa.K i (X * Real.exp v)) at hlog
        rw [hreg.1, Real.rpow_zero, mul_one, pow_one] at hlog
        exact hdec hj2 hX hX1 hBφ hMφ (by positivity) hφ hsupp hφ_d hlog
      have h1 := hlr (cR := cR) hε hm₀ hs hh₁ hN hAlo hX hMwa (by positivity) hA_rng hWa hφ hsupp P hK_ae
      have htail := scs_reg_tail_factor_le hδ hδ10 hBφ hle
      have hTpow : T ^ (1 + δ / 2) * T = T ^ (2 + δ / 2) := by
        have hTpos : 0 < T := by positivity
        conv_lhs => rhs; rw [← Real.rpow_one T]
        rw [← Real.rpow_add hTpos]; congr 1; ring
      refine h1.trans ?_
      calc _ ≤ C_lr * M_wa * (C_m * M_φ * (A_res * (1 + |Real.log X|)) * ((j : ℝ) + 1) * (B_φ / T) ^ (2 * m)) *
              T ^ (1 + δ / 2) *
              ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) *
              Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
              Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
              Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR) *
              (T * (1 + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ)))) := by gcongr
        _ = Base * (C_m * (((j : ℝ) + 1) * (B_φ / T) ^ (2 * m) * (T ^ (1 + δ / 2) * T))) := by dsimp only [Base]; ring
        _ = Base * (C_m * (((j : ℝ) + 1) * (B_φ / T) ^ (2 * m) * T ^ (2 + δ / 2))) := by rw [hTpow]
        _ ≤ Base * (C_m * (1 / 4 : ℝ) ^ j) := by gcongr
  -- Sum `g_j j` over all `j : ℕ` (splitting into finite `T_j ≤ T_cut` + geometric `(1/4)^j`)!
  set J_cut : ℕ := Nat.clog 4 ⌈T_cut⌉₊ + 1
  have hgt_cut : ∀ j : ℕ, J_cut ≤ j → ¬ (2 : ℝ) ^ (2 * j) ≤ T_cut := fun j hj => by
    push Not
    have h4 : (2 : ℝ) ^ (2 * j) = (4 : ℝ) ^ j := by rw [pow_mul]; norm_num
    rw [h4]
    have h1 : (⌈T_cut⌉₊ : ℝ) ≤ (4 : ℝ) ^ (Nat.clog 4 ⌈T_cut⌉₊) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 4) ⌈T_cut⌉₊
    have h2 : (4 : ℝ) ^ (Nat.clog 4 ⌈T_cut⌉₊) < (4 : ℝ) ^ j := by
      exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by dsimp only [J_cut] at hj; omega)
    exact lt_of_le_of_lt ((Nat.le_ceil T_cut).trans h1) h2
  have hsumm_g : Summable g_j := by
    refine (summable_nat_add_iff J_cut).mp ?_
    have heq : (fun k => g_j (k + J_cut)) = fun k => (Base * C_m * (1 / 4 : ℝ) ^ J_cut) * (1 / 4 : ℝ) ^ k := by
      funext k; dsimp only [g_j]; rw [ite_eq_right_iff.mpr fun h => False.elim (hgt_cut (k + J_cut) (by omega) h)]
      rw [pow_add]; ring
    rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsumm_lhs : Summable (fun j : ℕ => ∑ a ∈ A_set.attach,
      haveI : NeZero (a.1 * m₀ * s_cusp) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') hs.ne'⟩
      let Pa := P a.1 a.2
      let _ := Pa.mΩ
      ‖W_a a.1‖ * ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
        (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) :=
    Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity) hper_j hsumm_g
  refine (hsumm_lhs.tsum_le_tsum hper_j hsumm_g).trans ?_
  -- Bound `∑' j, g_j j`:
  have hsplit_g : (∑' j : ℕ, g_j j) ≤
      (∑ j ∈ (Finset.range J_cut).filter (fun j => (2 : ℝ) ^ (2 * j) ≤ T_cut), Base * (256 * ((2 : ℝ) ^ (2 * j)) ^ (3 : ℕ))) +
      (∑' j : ℕ, Base * (C_m * (1 / 4 : ℝ) ^ j)) := by
    have hle_pt : ∀ j : ℕ, g_j j ≤
        (if j ∈ (Finset.range J_cut).filter (fun j => (2 : ℝ) ^ (2 * j) ≤ T_cut) then Base * (256 * ((2 : ℝ) ^ (2 * j)) ^ (3 : ℕ)) else 0) +
        Base * (C_m * (1 / 4 : ℝ) ^ j) := fun j => by
      have hterm2_nn : 0 ≤ Base * (C_m * (1 / 4 : ℝ) ^ j) :=
        mul_nonneg hBase_nn (mul_nonneg hCm_pos.le (by positivity))
      dsimp only [g_j]
      by_cases h1 : (2 : ℝ) ^ (2 * j) ≤ T_cut
      · have hmem : j ∈ (Finset.range J_cut).filter (fun j => (2 : ℝ) ^ (2 * j) ≤ T_cut) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h1⟩
          by_contra hge; push Not at hge; exact hgt_cut j hge h1
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h h1)), ite_eq_left_iff.mpr (fun h => False.elim (h hmem))]
        exact le_add_of_nonneg_right hterm2_nn
      · have hnot : j ∉ (Finset.range J_cut).filter (fun j => (2 : ℝ) ^ (2 * j) ≤ T_cut) :=
          fun hm => h1 (Finset.mem_filter.mp hm).2
        rw [ite_eq_right_iff.mpr (fun h => False.elim (h1 h)), ite_eq_right_iff.mpr (fun h => False.elim (hnot h)), zero_add]
    have hs1 : Summable (fun j : ℕ => if j ∈ (Finset.range J_cut).filter (fun j => (2 : ℝ) ^ (2 * j) ≤ T_cut)
        then Base * (256 * ((2 : ℝ) ^ (2 * j)) ^ (3 : ℕ)) else 0) :=
      summable_of_ne_finset_zero (s := (Finset.range J_cut).filter (fun j => (2 : ℝ) ^ (2 * j) ≤ T_cut)) fun j hj => by
        rw [ite_eq_right_iff.mpr fun h => False.elim (hj h)]
    have hs2 : Summable (fun j : ℕ => Base * (C_m * (1 / 4 : ℝ) ^ j)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C_m).mul_left Base
    refine (hsumm_g.tsum_le_tsum hle_pt (hs1.add hs2)).trans_eq ?_
    rw [hs1.tsum_add hs2, tsum_eq_sum (s := (Finset.range J_cut).filter (fun j => (2 : ℝ) ^ (2 * j) ≤ T_cut))
      (fun j hj => ite_eq_right_iff.mpr fun h => False.elim (hj h))]
    congr 1; refine Finset.sum_congr rfl fun j hj => ite_eq_left_iff.mpr fun h => False.elim (h hj)
  refine hsplit_g.trans ?_
  -- Bound the finite geometric sum `∑_{T_j ≤ T_cut} T_j^3 ≤ 2 * T_cut^3`:
  have hfin_geo : (∑ j ∈ (Finset.range J_cut).filter (fun j => (2 : ℝ) ^ (2 * j) ≤ T_cut), ((2 : ℝ) ^ (2 * j)) ^ (3 : ℕ)) ≤
      2 * T_cut ^ (3 : ℕ) := by
    by_cases hne : ((Finset.range J_cut).filter (fun j => (2 : ℝ) ^ (2 * j) ≤ T_cut)).Nonempty
    · set j_max := ((Finset.range J_cut).filter (fun j => (2 : ℝ) ^ (2 * j) ≤ T_cut)).max' hne
      have hjmax_le : (2 : ℝ) ^ (2 * j_max) ≤ T_cut := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      have hsub : (Finset.range J_cut).filter (fun j => (2 : ℝ) ^ (2 * j) ≤ T_cut) ⊆ Finset.range (j_max + 1) :=
        fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ j hj))
      have hgeo : (∑ j ∈ Finset.range (j_max + 1), (64 : ℝ) ^ j) ≤ 2 * (64 : ℝ) ^ j_max := by
        have h := geom_sum_eq (by norm_num : (64 : ℝ) ≠ 1) (j_max + 1)
        rw [h, pow_succ]; linarith [pow_pos (show (0 : ℝ) < 64 by norm_num) j_max]
      have hpow64 : ∀ j : ℕ, ((2 : ℝ) ^ (2 * j)) ^ (3 : ℕ) = (64 : ℝ) ^ j := fun j => by
        rw [← pow_mul, show 2 * j * 3 = 6 * j by ring, pow_mul]; norm_num
      calc _ ≤ ∑ j ∈ Finset.range (j_max + 1), ((2 : ℝ) ^ (2 * j)) ^ (3 : ℕ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ j ∈ Finset.range (j_max + 1), (64 : ℝ) ^ j := Finset.sum_congr rfl fun j _ => hpow64 j
        _ ≤ 2 * (64 : ℝ) ^ j_max := hgeo
        _ = 2 * ((2 : ℝ) ^ (2 * j_max)) ^ (3 : ℕ) := by rw [hpow64]
        _ ≤ 2 * T_cut ^ (3 : ℕ) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjmax_le 3) (by norm_num)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  have hTcut3 : T_cut ^ (3 : ℕ) = 64 * B_φ ^ (3 + 3 * δ) := by
    dsimp only [T_cut]; rw [mul_pow, ← Real.rpow_natCast (B_φ ^ (1 + δ)) 3, ← Real.rpow_mul hBφ_pos.le]
    norm_num; congr 2; ring
  have htsum_4 : (∑' j : ℕ, Base * (C_m * (1 / 4 : ℝ) ^ j)) ≤ Base * (2 * C_m) := by
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have h1 : (1 - (1 / 4 : ℝ))⁻¹ ≤ 2 := by norm_num
    have hcm : 0 ≤ Base * C_m := mul_nonneg hBase_nn hCm_pos.le
    nlinarith
  have hBφ_ge1 : 1 ≤ B_φ ^ (3 + 3 * δ) := Real.one_le_rpow hBφ (by positivity)
  have h1 : (∑ j ∈ (Finset.range J_cut).filter (fun j => (2 : ℝ) ^ (2 * j) ≤ T_cut), Base * (256 * ((2 : ℝ) ^ (2 * j)) ^ (3 : ℕ))) ≤
      Base * (512 * 64 * B_φ ^ (3 + 3 * δ)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc Base * (256 * ∑ j ∈ _, ((2 : ℝ) ^ (2 * j)) ^ (3 : ℕ))
        ≤ Base * (256 * (2 * T_cut ^ (3 : ℕ))) := by gcongr
      _ = Base * (512 * 64 * B_φ ^ (3 + 3 * δ)) := by rw [hTcut3]; ring
  -- Wait: `512 * 64 = 32768`; let's check our constant `512 * 16` vs `512 * 64`!
  -- Fix constant above to `512 * 64 + 2 * C_m`!
  calc _ ≤ Base * (512 * 64 * B_φ ^ (3 + 3 * δ)) + Base * (2 * C_m) := add_le_add h1 htsum_4
    _ ≤ Base * (512 * 64 * B_φ ^ (3 + 3 * δ)) + Base * (2 * C_m * B_φ ^ (3 + 3 * δ)) := by
        have : Base * (2 * C_m) ≤ Base * (2 * C_m * B_φ ^ (3 + 3 * δ)) := by
          calc Base * (2 * C_m) = Base * (2 * C_m * 1) := by ring
            _ ≤ Base * (2 * C_m * B_φ ^ (3 + 3 * δ)) := by gcongr
        linarith
    _ = (C_lr * (512 * 64 + 2 * C_m)) * M_wa * M_φ * A_res * (1 + |Real.log X|) * B_φ ^ (3 + 3 * δ) *
          ((N : ℝ) * ((A_hi * m₀ * s_cusp : ℕ) : ℝ)) ^ (δ / 2) *
          Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
          Real.sqrt ((A_set.card : ℝ) + (h₁ : ℝ) ^ (1 / 2 + δ)) *
          Real.sqrt ((A_set.card : ℝ) * coeffSq (Finset.Icc 1 N) cR) *
          (1 + Real.sqrt ((N : ℝ) / ((A_lo * m₀ * s_cusp : ℕ) : ℝ))) := by dsimp only [Base]; ring

end Bfi47Scs
