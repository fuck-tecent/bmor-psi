import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsResolution
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsAnyResolution
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdCore
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsDiGram
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsDiSpectral
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsDiAtom

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Deshouillers–Iwaniec (1982) Theorem 2 Spectral Large Sieve on the Regular Spectrum
of `Γ₀(r * s)` (`ScsDiLargeSieve`).

Combines:
- `ScsDiGram` (`scs_cost_eq_signed`, `scs_small_q_bound`),
- `ScsDiSpectral` (`scsDiProfile`, `scs_di_transform_lower`),
- `ScsDiAtom` (`scsDiPhi`, `scs_di_phi_decay`),
- `ScsResolution` (`ScsSplitData.reg_bound_R`, `ScsSplitData.reg_test_R`),

to prove that for every `δ > 0`, there exists `C_di > 0` such that for all odd coprime
`r, s`, `|ε| = 1`, `j : ℕ`, `M ≥ 1`, `S ⊆ Finset.Icc M (2 * M)`, and `c : ℕ → ℂ`:
  `∫ i, ‖packet P.B' S c 0 i‖^2 ∂SData.μ_reg j`
    `≤ C_di * ((2^(2*j) : ℝ) * (M : ℝ) * ((r * s : ℕ) : ℝ)) ^ δ`
      `* (((2^(2*j) : ℝ))^2 + (M : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq S c`.
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate BigOperators
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Goldbach.Dyadic2k.HighModulus.R15Gram

private theorem scs_integral_finset_sum_C {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, heq2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hrew]
    exact ⟨h1.add h2, by rw [integral_add h1 h2, heq2, Finset.sum_insert ha]⟩

/-! ### 1. Counting `moduli N a` below a cutoff `Q` -/

private theorem card_moduli_filter_le (N : ℕ) [NeZero N] (a Q : ℝ) (hQ : 0 ≤ Q) :
    (((moduli N a).filter (fun q => (q.val : ℝ) ≤ Q)).card : ℝ) ≤ Q / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set F := (moduli N a).filter (fun q => (q.val : ℝ) ≤ Q)
  have hinj : Set.InjOn (fun q : R13Mass.EisensteinDenominator N => q.val / N) (F : Set (R13Mass.EisensteinDenominator N)) := by
    intro q₁ _ q₂ _ heq
    dsimp only at heq
    apply Subtype.ext
    rw [← Nat.mul_div_cancel' q₁.property.2, ← Nat.mul_div_cancel' q₂.property.2, heq]
  have hsub : F.image (fun q : R13Mass.EisensteinDenominator N => q.val / N) ⊆ Finset.Icc 1 ⌊Q / (N : ℝ)⌋₊ := by
    intro k hk
    obtain ⟨q, hqF, rfl⟩ := Finset.mem_image.mp hk
    have hq_le : (q.val : ℝ) ≤ Q := (Finset.mem_filter.mp hqF).2
    have hq_pos : 0 < q.val := q.property.1
    have hq_dvd : N ∣ q.val := q.property.2
    have hmul : N * (q.val / N) = q.val := Nat.mul_div_cancel' hq_dvd
    have hk_pos : 1 ≤ q.val / N := by
      by_contra h0; push Not at h0
      have hk0 : q.val / N = 0 := Nat.lt_one_iff.mp h0
      rw [hk0, mul_zero] at hmul; omega
    have hk_le : q.val / N ≤ ⌊Q / (N : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hNpos]
      have hcast : ((q.val / N : ℕ) : ℝ) * (N : ℝ) = (q.val : ℝ) := by
        rw [mul_comm]; exact_mod_cast hmul
      linarith
    exact Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩
  have hcard : F.card ≤ ⌊Q / (N : ℝ)⌋₊ := by
    calc F.card = (F.image (fun q : R13Mass.EisensteinDenominator N => q.val / N)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 ⌊Q / (N : ℝ)⌋₊).card := Finset.card_le_card hsub
      _ = ⌊Q / (N : ℝ)⌋₊ := by rw [Nat.card_Icc]; omega
  calc (F.card : ℝ) ≤ (⌊Q / (N : ℝ)⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ Q / (N : ℝ) := Nat.floor_le (div_nonneg hQ hNpos.le)

private theorem card_moduli_le (N : ℕ) [NeZero N] {a : ℝ} (ha : 0 < a) :
    ((moduli N a).card : ℝ) ≤ 1 / (a * (N : ℝ)) := by
  have heq : (moduli N a).filter (fun q => (q.val : ℝ) ≤ 1 / a) = moduli N a :=
    Finset.filter_true_of_mem fun q hq => (mem_moduli q).mp hq
  have h1 := card_moduli_filter_le N a (1 / a) (by positivity)
  rw [heq] at h1
  exact h1.trans_eq (by rw [div_div])

/-! ### 2. Small-`T` bound on `R15Spec.ordinaryCost` via `scs_small_q_bound` -/

set_option maxHeartbeats 800000 in
private theorem scs_ordinaryCost_freqBox_le :
    ∃ C_ord : ℝ, 0 < C_ord ∧
      ∀ (N : ℕ) [NeZero N] (ε : ℤ), ε ≠ 0 → ∀ (T : ℕ), 1 ≤ T →
        ∀ {S : Finset ℕ} {J : ℝ}, freqBox S J → ∀ c : ℕ → ℂ,
          R15Spec.ordinaryCost N ε T S c ≤
            C_ord * (T : ℝ) ^ 2 * (1 + J / (N : ℝ)) * coeffSq S c := by
  let d_min : ℝ := min lowCenter R15Spec.small
  have hd_min_pos : 0 < d_min := lt_min lowCenter_pos R15Spec.small_pos
  have htl_pos : 0 < testLoss := testLoss_pos
  let C_probe : ℝ := 17 * (1 + 20001 * (4 * Real.pi * Real.exp 8 / d_min))
  have hCp_pos : 0 < C_probe := by positivity
  refine ⟨4 * testLoss * 257 * C_probe, by positivity,
    fun N _ ε hε T hT S J hbox c => ?_⟩
  have hJ_pos : 0 < J := by linarith [hbox.1]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hprobe_le : ∀ l : ℕ, R15Spec.cost N ε (R15Spec.probe l) S c ≤
      C_probe * (1 + J / (N : ℝ)) * coeffSq S c := fun l => by
    let d_l : ℝ := if l < 64 then lowCenter else R15Spec.small
    have hdl_ge : d_min ≤ d_l := by
      dsimp only [d_min, d_l]; split_ifs
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hdl_pos : 0 < d_l := lt_of_lt_of_le hd_min_pos hdl_ge
    obtain ⟨ha, hab, _⟩ := R15Gram.heights hdl_pos hJ_pos
    have hba : highHeight d_l J ≤ (10000 : ℕ) ^ 2 * lowHeight d_l J := by
      have hexp16 : Real.exp 16 ≤ 3 ^ 16 := by
        rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 16
      have hratio : highHeight d_l J / lowHeight d_l J = 2 * Real.exp 16 := by
        unfold highHeight lowHeight
        rw [show (16 : ℝ) = 8 - (-8) by norm_num, Real.exp_sub]
        field_simp [hdl_pos.ne', hJ_pos.ne', Real.pi_pos.ne']; ring
      rw [← div_le_iff₀ ha, hratio]
      have h316 : (2 : ℝ) * 3 ^ 16 ≤ ((10000 : ℕ) : ℝ) ^ 2 := by norm_num
      linarith
    have hsc := R15Gram.profile_scaled (testSpeed l) hdl_pos hbox
    have hcont := (R15Spec.profile_smooth (testSpeed l) hdl_pos).continuous
    have hdiag := R15Gram.profile_diagonal hε (testSpeed l) hdl_pos hbox c
    have hcost_eq := scs_cost_eq_signed N ε ha hcont hsc c
    have hprobe_eq : R15Spec.probe l = R15Spec.profile (testSpeed l) d_l := by
      unfold R15Spec.probe; rfl
    rw [hprobe_eq]
    have hcost_nn : 0 ≤ R15Spec.cost N ε (R15Spec.profile (testSpeed l) d_l) S c := by
      unfold R15Spec.cost; exact integral_nonneg fun _ => sq_nonneg _
    have hdiag_nn : 0 ≤ ∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c z‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hnorm : R15Spec.cost N ε (R15Spec.profile (testSpeed l) d_l) S c ≤
        (∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c z‖ ^ 2) +
        ∑ q ∈ moduli N (lowHeight d_l J),
          ‖∑ u : (ZMod q.val)ˣ, ∫ y in Icc (lowHeight d_l J) (highHeight d_l J),
            (((y ^ 2)⁻¹ : ℝ) : ℂ) *
              ∫ x, signedKernel (R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c) q.val u y x‖ := by
      have h1 := congrArg norm hcost_eq
      rw [Complex.norm_real, Real.norm_of_nonneg hcost_nn] at h1
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hdiag_nn]
      exact add_le_add le_rfl (norm_sum_le _ _)
    have hoff : (∑ q ∈ moduli N (lowHeight d_l J),
          ‖∑ u : (ZMod q.val)ˣ, ∫ y in Icc (lowHeight d_l J) (highHeight d_l J),
            (((y ^ 2)⁻¹ : ℝ) : ℂ) *
              ∫ x, signedKernel (R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c) q.val u y x‖) ≤
        ((moduli N (lowHeight d_l J)).card : ℝ) *
          (20001 * ∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c z‖ ^ 2) := by
      calc _ ≤ ∑ _q ∈ moduli N (lowHeight d_l J),
            (20001 * ∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c z‖ ^ 2) := by
            refine Finset.sum_le_sum fun q _ => ?_
            haveI : NeZero q.val := ⟨q.property.1.ne'⟩
            have hq := scs_small_q_bound 10000 ha (by simpa using hba)
              (packet_continuous ε hcont S c) (packet_periodic ε _ S c)
              (packet_supported ε hsc c) q.val
            exact hq.trans_eq (by push_cast; norm_num)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((moduli N (lowHeight d_l J)).card : ℝ) ≤
        (4 * Real.pi * Real.exp 8 / d_min) * (J / (N : ℝ)) := by
      refine (card_moduli_le N ha).trans ?_
      have heq : 1 / (lowHeight d_l J * (N : ℝ)) = (4 * Real.pi * Real.exp 8 / d_l) * (J / (N : ℝ)) := by
        unfold lowHeight; rw [Real.exp_neg]
        field_simp [hdl_pos.ne', hJ_pos.ne', hN_pos.ne', Real.pi_pos.ne', (Real.exp_pos 8).ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hd_min_pos hdl_ge) (by positivity)
    calc R15Spec.cost N ε (R15Spec.profile (testSpeed l) d_l) S c
        ≤ (1 + 20001 * ((moduli N (lowHeight d_l J)).card : ℝ)) *
            ∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile (testSpeed l) d_l) S c z‖ ^ 2 := by
          linarith
      _ ≤ (1 + 20001 * ((4 * Real.pi * Real.exp 8 / d_min) * (J / (N : ℝ)))) * (17 * coeffSq S c) :=
          mul_le_mul (by linarith) hdiag hdiag_nn (by positivity)
      _ ≤ C_probe * (1 + J / (N : ℝ)) * coeffSq S c := by
          have hc_nn := coeffSq_nonneg S c
          have hJN_nn : 0 ≤ J / (N : ℝ) := div_nonneg hJ_pos.le hN_pos.le
          have hpos_coef : 0 ≤ 20001 * (4 * Real.pi * Real.exp 8 / d_min) := by positivity
          have hcoef : (1 + 20001 * ((4 * Real.pi * Real.exp 8 / d_min) * (J / (N : ℝ)))) * 17 ≤
              C_probe * (1 + J / (N : ℝ)) := by
            dsimp only [C_probe]; nlinarith
          nlinarith
  unfold R15Spec.ordinaryCost
  have hsum : (∑ l ∈ Finset.range (256 * T + 1), R15Spec.cost N ε (R15Spec.probe l) S c) ≤
      (257 * (T : ℝ)) * (C_probe * (1 + J / (N : ℝ)) * coeffSq S c) := by
    calc _ ≤ ∑ _l ∈ Finset.range (256 * T + 1), (C_probe * (1 + J / (N : ℝ)) * coeffSq S c) :=
          Finset.sum_le_sum fun l _ => hprobe_le l
      _ = ((256 * T + 1 : ℕ) : ℝ) * (C_probe * (1 + J / (N : ℝ)) * coeffSq S c) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (257 * (T : ℝ)) * (C_probe * (1 + J / (N : ℝ)) * coeffSq S c) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (coeffSq_nonneg S c))
          push_cast; linarith
  calc 4 * testLoss * (T : ℝ) *
        ∑ l ∈ Finset.range (256 * T + 1), R15Spec.cost N ε (R15Spec.probe l) S c
      ≤ 4 * testLoss * (T : ℝ) *
        ((257 * (T : ℝ)) * (C_probe * (1 + J / (N : ℝ)) * coeffSq S c)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * testLoss * 257 * C_probe * (T : ℝ) ^ 2 * (1 + J / (N : ℝ)) * coeffSq S c := by ring

/-! ### 3. Exact `scsDiProfile` off-diagonal expansion into `scsDiPhi` -/

private theorem scsDiProfile_scaledSupport {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 1 ≤ M)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc M (2 * M)) :
    ScaledSupport (scsDiProfile T) S (T / (8 * Real.pi * (M : ℝ))) (2 * T / (Real.pi * (M : ℝ))) := by
  intro n hn y hy
  obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp (hS hn)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hM.trans hn_lo)
  have hn_lo' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
  have hn_hi' : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn_hi
  unfold scaledPoincareProfile
  suffices hz : scsDiProfile T (2 * Real.pi * (n : ℝ) * y) = 0 by rw [hz, mul_zero]
  refine scsDiProfile_support hT _ fun hmem => ?_
  have hy_pos : 0 < y := by
    by_contra hle; push Not at hle
    have hnonpos : 2 * Real.pi * (n : ℝ) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith [hmem.1]
  exact hy ⟨by
    rw [div_le_iff₀ (by positivity)]
    have h2piy : 0 ≤ 2 * Real.pi * y := by positivity
    have h1 : 2 * Real.pi * (n : ℝ) * y ≤ 4 * Real.pi * (M : ℝ) * y := by
      calc 2 * Real.pi * (n : ℝ) * y = (2 * Real.pi * y) * (n : ℝ) := by ring
        _ ≤ (2 * Real.pi * y) * (2 * (M : ℝ)) := mul_le_mul_of_nonneg_left hn_hi' h2piy
        _ = 4 * Real.pi * (M : ℝ) * y := by ring
    linarith [hmem.1], by
    rw [le_div_iff₀ (by positivity)]
    have h2piy : 0 ≤ 2 * Real.pi * y := by positivity
    have h1 : 2 * Real.pi * (M : ℝ) * y ≤ 2 * Real.pi * (n : ℝ) * y := by
      calc 2 * Real.pi * (M : ℝ) * y = (2 * Real.pi * y) * (M : ℝ) := by ring
        _ ≤ (2 * Real.pi * y) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_lo' h2piy
        _ = 2 * Real.pi * (n : ℝ) * y := by ring
    linarith [hmem.2]⟩

private theorem scsDiProfile_diagonal_le {T : ℝ} (hT : 0 < T) {ε : ℤ} (hε : ε ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ} (hS : S ⊆ Finset.Icc M (2 * M)) (c : ℕ → ℂ) :
    (∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (scsDiProfile T) S c z‖ ^ 2) ≤ 64 * coeffSq S c := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set a : ℝ := T / (8 * Real.pi * (M : ℝ))
  set b : ℝ := 2 * T / (Real.pi * (M : ℝ))
  have ha : 0 < a := by positivity
  have hba : b / a = 16 := by dsimp only [a, b]; field_simp [hT.ne', hM_pos.ne', Real.pi_pos.ne']; ring
  have hab : a ≤ b := by
    have : 1 ≤ b / a := by rw [hba]; norm_num
    exact (one_le_div ha).mp this
  let F' : ℝ → ℂ := fun x => (4 : ℂ)⁻¹ * scsDiProfile T x
  let c' : ℕ → ℂ := fun n => (4 : ℂ) * c n
  have hF'_cont : Continuous F' := continuous_const.mul (scsDiProfile_continuous T)
  have hF'_bd : ∀ x, ‖F' x‖ ≤ 1 := fun x => by
    dsimp only [F']
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    have h4 := scsDiProfile_norm_le hT x
    linarith
  have hF'_sc : ScaledSupport F' S a b := fun n hn y hy => by
    have h0 := scsDiProfile_scaledSupport hT hM hS n hn y hy
    unfold scaledPoincareProfile at h0 ⊢
    dsimp only [F']
    calc ((Real.sqrt y : ℝ) : ℂ) * ((4 : ℂ)⁻¹ * scsDiProfile T (2 * Real.pi * (n : ℝ) * y))
        = (4 : ℂ)⁻¹ * (((Real.sqrt y : ℝ) : ℂ) * scsDiProfile T (2 * Real.pi * (n : ℝ) * y)) := by ring
      _ = (4 : ℂ)⁻¹ * 0 := by rw [h0]
      _ = 0 := mul_zero _
  have hp_eq : R15Gram.packet ε (scsDiProfile T) S c = R15Gram.packet ε F' S c' := by
    funext z; unfold R15Gram.packet cuspPoincareSeed scaledPoincareProfile
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [F', c']
    have h4 : (4 : ℂ) * (4 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
    set s1 : ℂ := ((Real.sqrt z.im : ℝ) : ℂ)
    set s2 : ℂ := scsDiProfile T (2 * Real.pi * (n : ℝ) * z.im)
    set s3 : ℂ := fourier (ε * (n : ℤ)) (z.re : UnitAddCircle)
    calc c n * (s1 * s2 * s3) = ((4 : ℂ) * (4 : ℂ)⁻¹) * (c n * (s1 * s2 * s3)) := by rw [h4, one_mul]
      _ = (4 : ℂ) * c n * (s1 * ((4 : ℂ)⁻¹ * s2) * s3) := by ring
  have hcsq : coeffSq S c' = 16 * coeffSq S c := by
    unfold coeffSq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [c']; rw [norm_mul, Complex.norm_ofNat, mul_pow]; ring
  rw [hp_eq]
  have hd := R15Gram.packet_diagonal hε ha hab hF'_cont hF'_sc hF'_bd c'
  rw [hba, hcsq] at hd
  have hlog16 : Real.log 16 ≤ 4 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc (∫ z in cuspStrip, ‖R15Gram.packet ε F' S c' z‖ ^ 2)
      ≤ Real.log 16 * (16 * coeffSq S c) := hd
    _ ≤ 4 * (16 * coeffSq S c) := mul_le_mul_of_nonneg_right hlog16 (by linarith [coeffSq_nonneg S c])
    _ = 64 * coeffSq S c := by ring

set_option maxHeartbeats 800000 in
private theorem scs_di_block_norm_le {T : ℝ} (hT : 0 < T) {ε : ℤ} {M q : ℕ}
    (hM : 1 ≤ M) (hq : 1 ≤ q) {S : Finset ℕ} (hS : S ⊆ Finset.Icc M (2 * M))
    (c : ℕ → ℂ) (u : (ZMod q)ˣ) :
    ‖∫ y in Set.Icc (T / (8 * Real.pi * (M : ℝ))) (2 * T / (Real.pi * (M : ℝ))),
      (((y ^ 2)⁻¹ : ℝ) : ℂ) *
        ∫ x, signedKernel (R15Gram.packet ε (scsDiProfile T) S c) q u y x‖ ≤
      ∑ m ∈ S, ∑ n ∈ S, ‖c m‖ * ‖c n‖ *
        ‖scsDiPhi T (T / (8 * Real.pi * (M : ℝ))) (2 * T / (Real.pi * (M : ℝ))) ε q m n‖ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  set a : ℝ := T / (8 * Real.pi * (M : ℝ))
  set b : ℝ := 2 * T / (Real.pi * (M : ℝ))
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  let α : ℕ → ℕ → ℂ := fun m n =>
    c m * conj (c n) * cuspPhase (ε * (m : ℤ)) (-shift q u) * conj (cuspPhase (ε * (n : ℤ)) (shift q u⁻¹))
  let Φ : ℕ → ℕ → ℝ → ℝ → ℂ := fun m n y x =>
    let D := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
    ((Real.sqrt y * Real.sqrt (y / D) : ℝ) : ℂ) *
    scsDiProfile T (2 * Real.pi * (m : ℝ) * y) *
    scsDiProfile T (2 * Real.pi * (n : ℝ) * (y / D)) *
    Complex.exp (2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (((m : ℝ) * x + (n : ℝ) * (x / D) : ℝ) : ℂ))
  -- Uniform x-cutoff R_x such that Φ m n y x = 0 for |x| > R_x whenever y ∈ [a, b] and n ∈ S.
  set R_x : ℝ := Real.sqrt (b / (a * (q : ℝ) ^ 2)) + 1
  have hRx_pos : 0 < R_x := by positivity
  have hΦ_supp : ∀ m n, n ∈ S → ∀ y ∈ Set.Icc a b, ∀ x, x ∉ Set.Icc (-R_x) R_x → Φ m n y x = 0 := by
    intro m n hn y hy x hx
    have hn_lo : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hS hn)).1
    have hn_hi : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hS hn)).2
    have hgt : R_x < |x| := by
      by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
    have hx2 : b / (a * (q : ℝ) ^ 2) < x ^ 2 := by
      have h1 : Real.sqrt (b / (a * (q : ℝ) ^ 2)) < |x| := by linarith
      have h2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (b / (a * (q : ℝ) ^ 2)), abs_nonneg x]) h1
      rw [Real.sq_sqrt (by positivity), sq_abs] at h2; exact h2
    have hD_pos : 0 < (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2) := by
      have hy0 : 0 < y := ha.trans_le hy.1; positivity
    have hyD_lt : y / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)) < a := by
      rw [div_lt_iff₀ hD_pos]
      have h1 : b < x ^ 2 * (a * (q : ℝ) ^ 2) := (div_lt_iff₀ (by positivity)).mp hx2
      have h2 : 0 ≤ a * (q : ℝ) ^ 2 * y ^ 2 := by positivity
      linarith [hy.2]
    have harg_lt : 2 * Real.pi * (n : ℝ) * (y / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) < T / 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := hM_pos.trans_le hn_lo
      have h1 : 2 * Real.pi * (n : ℝ) * (y / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2))) <
          2 * Real.pi * (2 * (M : ℝ)) * a := by
        have hpos1 : 0 < 2 * Real.pi * (n : ℝ) := by positivity
        have h1a := mul_lt_mul_of_pos_left hyD_lt hpos1
        have h1b : 2 * Real.pi * (n : ℝ) * a ≤ 2 * Real.pi * (2 * (M : ℝ)) * a := by
          have : 0 ≤ 2 * Real.pi * a := by positivity
          nlinarith
        linarith
      have h2 : 2 * Real.pi * (2 * (M : ℝ)) * a = T / 2 := by
        dsimp only [a]; field_simp [hM_pos.ne', Real.pi_pos.ne']; ring
      linarith
    have hz : scsDiProfile T (2 * Real.pi * (n : ℝ) * (y / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)))) = 0 :=
      scsDiProfile_support hT _ fun hm => by linarith [hm.1]
    dsimp only [Φ]; rw [hz, mul_zero, zero_mul]
  have hΦ_cont : ∀ m n, ContinuousOn (fun p : ℝ × ℝ => Φ m n p.1 p.2) (Set.Icc a b ×ˢ Set.univ) := by
    intro m n
    have hD_pos : ∀ p ∈ Set.Icc a b ×ˢ (Set.univ : Set ℝ), (q : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2) ≠ 0 :=
      fun p hp => by have hy0 : 0 < p.1 := ha.trans_le hp.1.1; positivity
    have hD_cont : ContinuousOn (fun p : ℝ × ℝ => (q : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2)) (Set.Icc a b ×ˢ Set.univ) :=
      continuousOn_const.mul ((continuousOn_snd.pow 2).add (continuousOn_fst.pow 2))
    have hyD_cont : ContinuousOn (fun p : ℝ × ℝ => p.1 / ((q : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2))) (Set.Icc a b ×ˢ Set.univ) :=
      continuousOn_fst.div hD_cont hD_pos
    have hxD_cont : ContinuousOn (fun p : ℝ × ℝ => p.2 / ((q : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2))) (Set.Icc a b ×ˢ Set.univ) :=
      continuousOn_snd.div hD_cont hD_pos
    have h1 : ContinuousOn (fun p : ℝ × ℝ =>
        ((Real.sqrt p.1 * Real.sqrt (p.1 / ((q : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2))) : ℝ) : ℂ)) (Set.Icc a b ×ˢ Set.univ) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((Real.continuous_sqrt.comp_continuousOn continuousOn_fst).mul (Real.continuous_sqrt.comp_continuousOn hyD_cont))
    have h2 : ContinuousOn (fun p : ℝ × ℝ => scsDiProfile T (2 * Real.pi * (m : ℝ) * p.1)) (Set.Icc a b ×ˢ Set.univ) :=
      (scsDiProfile_continuous T).comp_continuousOn (continuousOn_const.mul continuousOn_fst)
    have h3 : ContinuousOn (fun p : ℝ × ℝ => scsDiProfile T (2 * Real.pi * (n : ℝ) * (p.1 / ((q : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2))))) (Set.Icc a b ×ˢ Set.univ) :=
      (scsDiProfile_continuous T).comp_continuousOn (continuousOn_const.mul hyD_cont)
    have h4 : ContinuousOn (fun p : ℝ × ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (((m : ℝ) * p.2 + (n : ℝ) * (p.2 / ((q : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2))) : ℝ) : ℂ)))
        (Set.Icc a b ×ˢ Set.univ) :=
      Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.mul continuousOn_snd).add (continuousOn_const.mul hxD_cont))))
    exact ((h1.mul h2).mul h3).mul h4
  have hΦ_int_x : ∀ m n, n ∈ S → ∀ y ∈ Set.Icc a b, Integrable (fun x : ℝ => Φ m n y x) := by
    intro m n hn y hy
    have hc : Continuous (fun x : ℝ => Φ m n y x) := by
      have h1 : ContinuousOn (fun x : ℝ => (y, x)) Set.univ := (continuous_const.prodMk continuous_id).continuousOn
      have h2 := (hΦ_cont m n).comp (f := fun x : ℝ => (y, x)) (g := fun p : ℝ × ℝ => Φ m n p.1 p.2) h1
        (fun x _ => ⟨hy, Set.mem_univ x⟩)
      exact continuousOn_univ.mp h2
    have hind : (fun x : ℝ => Φ m n y x) = (Set.Icc (-R_x) R_x).indicator (fun x => Φ m n y x) := by
      funext x; by_cases hx : x ∈ Set.Icc (-R_x) R_x
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hΦ_supp m n hn y hy x hx]
    rw [hind]
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  have hΦ_int_y : ∀ m n, n ∈ S →
      IntegrableOn (fun y : ℝ => (((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x : ℝ, Φ m n y x) (Set.Icc a b) := by
    intro m n hn
    have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc (-R_x) R_x) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B_Φ, hB_Φ⟩ := hcomp.exists_bound_of_continuousOn
      ((hΦ_cont m n).mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)))
    have hcont_I : ContinuousOn (fun y : ℝ => ∫ x : ℝ, Φ m n y x) (Set.Icc a b) := by
      have heq_I : ∀ y ∈ Set.Icc a b, (∫ x : ℝ, Φ m n y x) = ∫ x in Set.Icc (-R_x) R_x, Φ m n y x := by
        intro y hy
        rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Set.Icc (-R_x) R_x
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hΦ_supp m n hn y hy x hx]
      refine ContinuousOn.congr ?_ heq_I
      have hdom := continuousOn_of_dominated (μ := volume.restrict (Set.Icc (-R_x) R_x))
        (F := fun y x : ℝ => Φ m n y x) (s := Set.Icc a b) (bound := fun _ : ℝ => max B_Φ 0)
        (fun y hy => ((hΦ_cont m n).comp (f := fun x : ℝ => (y, x)) (g := fun p : ℝ × ℝ => Φ m n p.1 p.2)
          ((continuous_const.prodMk continuous_id).continuousOn (s := Set.Icc (-R_x) R_x))
          (fun x _ => ⟨hy, Set.mem_univ x⟩)).aestronglyMeasurable measurableSet_Icc)
        (fun y hy => (ae_restrict_mem measurableSet_Icc).mono fun x hx =>
          (hB_Φ (y, x) ⟨hy, hx⟩).trans (le_max_left _ _))
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
        (Eventually.of_forall fun x => (hΦ_cont m n).comp (f := fun y : ℝ => (y, x)) (g := fun p : ℝ × ℝ => Φ m n p.1 p.2)
          ((continuous_id.prodMk continuous_const).continuousOn (s := Set.Icc a b))
          (fun y hy => ⟨hy, Set.mem_univ x⟩))
      exact hdom
    have hy2 : ContinuousOn (fun y : ℝ => (((y ^ 2)⁻¹ : ℝ) : ℂ)) (Set.Icc a b) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_id.pow 2).inv₀ fun y hy => pow_ne_zero 2 (ha.trans_le hy.1).ne')
    exact (hy2.mul hcont_I).integrableOn_compact isCompact_Icc
  -- Pointwise identity for `signedKernel (packet ...) q u y x`
  have hpt : ∀ y ∈ Set.Icc a b, ∀ x : ℝ,
      signedKernel (R15Gram.packet ε (scsDiProfile T) S c) q u y x =
        ∑ m ∈ S, ∑ n ∈ S, α m n * Φ m n y x := by
    intro y hy x
    have hy0 : 0 < y := ha.trans_le hy.1
    unfold signedKernel; dsimp only
    set D : ℝ := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
    have hD0 : 0 < D := by positivity
    have hyD0 : 0 < y / D := div_pos hy0 hD0
    rw [R15Gram.packet_point ε (scsDiProfile T) S c (x - shift q u) hy0,
      R15Gram.packet_point ε (scsDiProfile T) S c (shift q u⁻¹ - x / D) hyD0,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hconj_prof : ∀ v : ℝ, conj (scsDiProfile T v) = scsDiProfile T v := fun v => by
      unfold scsDiProfile; exact Complex.conj_ofReal _
    have hph1 : cuspPhase (ε * (m : ℤ)) (x - shift q u) =
        cuspPhase (ε * (m : ℤ)) (-shift q u) *
          Complex.exp (2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (((m : ℝ) * x : ℝ) : ℂ)) := by
      unfold cuspPhase; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hph2 : conj (cuspPhase (ε * (n : ℤ)) (shift q u⁻¹ - x / D)) =
        conj (cuspPhase (ε * (n : ℤ)) (shift q u⁻¹)) *
          Complex.exp (2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (((n : ℝ) * (x / D) : ℝ) : ℂ)) := by
      unfold cuspPhase
      rw [← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_natCast, map_sub]
      push_cast; ring
    have hmul_exp :
        Complex.exp (2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (((m : ℝ) * x : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (((n : ℝ) * (x / D) : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((ε : ℤ) : ℂ) * (((m : ℝ) * x + (n : ℝ) * (x / D) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [map_mul, Complex.conj_ofReal, hconj_prof]
    rw [hph1, hph2]
    dsimp only [α, Φ]
    have hD_eq : (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2) = D := rfl
    rw [hD_eq, Complex.ofReal_mul (Real.sqrt y), ← hmul_exp]
    ring
  -- Pull both sums out of the `(y, x)` integrals!
  have hsum_eq :
      (∫ y in Set.Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) *
        ∫ x, signedKernel (R15Gram.packet ε (scsDiProfile T) S c) q u y x) =
      ∑ m ∈ S, ∑ n ∈ S, α m n * scsDiPhi T a b ε q m n := by
    have hy_step : ∀ y ∈ Set.Icc a b,
        (((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, signedKernel (R15Gram.packet ε (scsDiProfile T) S c) q u y x =
        ∑ m ∈ S, ∑ n ∈ S, α m n * ((((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, Φ m n y x) := by
      intro y hy
      rw [integral_congr_ae (Eventually.of_forall fun x => hpt y hy x)]
      have h_in (m : ℕ) := scs_integral_finset_sum_C (μ := volume) S
        (f := fun n x => α m n * Φ m n y x) (fun n hn => (hΦ_int_x m n hn y hy).const_mul (α m n))
      have h_out := scs_integral_finset_sum_C (μ := volume) S
        (f := fun m x => ∑ n ∈ S, α m n * Φ m n y x) (fun m _ => (h_in m).1)
      rw [h_out.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [(h_in m).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Icc hy_step]
    have h_in_y (m : ℕ) := scs_integral_finset_sum_C (μ := volume.restrict (Set.Icc a b)) S
      (f := fun n y => α m n * ((((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, Φ m n y x))
      (fun n hn => (hΦ_int_y m n hn).const_mul (α m n))
    have h_out_y := scs_integral_finset_sum_C (μ := volume.restrict (Set.Icc a b)) S
      (f := fun m y => ∑ n ∈ S, α m n * ((((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, Φ m n y x))
      (fun m _ => (h_in_y m).1)
    rw [h_out_y.2]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [(h_in_y m).2]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul]; rfl
  rw [hsum_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_))
  rw [norm_mul]
  have hcp_norm : ∀ (k_int : ℤ) (x_r : ℝ), ‖cuspPhase k_int x_r‖ = 1 := fun k_int x_r => by
    unfold cuspPhase
    have : 2 * Real.pi * Complex.I * (k_int : ℂ) * (x_r : ℂ) =
        ((2 * Real.pi * (k_int : ℝ) * x_r : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hα_n : ‖α m n‖ = ‖c m‖ * ‖c n‖ := by
    dsimp only [α]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
      hcp_norm, hcp_norm, mul_one, mul_one]
  rw [hα_n]

/-! ### 4. High-`T` bound on `R15Spec.cost N ε (scsDiProfile T) S c` -/

private theorem scs_di_cost_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_cost : ℝ, 0 < C_cost ∧
      ∀ (N M : ℕ) [NeZero N] {ε : ℤ} {T : ℝ},
        1 ≤ M → |ε| = 1 → 1 ≤ T → ((M : ℝ) * (N : ℝ)) ^ (δ / 10) ≤ 4 * T →
        ∀ {S : Finset ℕ}, S ⊆ Finset.Icc M (2 * M) → ∀ c : ℕ → ℂ,
          R15Spec.cost N ε (scsDiProfile T) S c ≤
            C_cost * (1 + T ^ (δ / 4 - 2) * ((M : ℝ) / (N : ℝ))) * coeffSq S c := by
  let k : ℕ := ⌈(20 / δ + 3) * (4 / δ)⌉₊
  obtain ⟨C_phi, hCphi_pos, hCphi⟩ := scs_di_phi_decay k
  let C_tail : ℝ := 160 * C_phi * (4 : ℝ) ^ (20 / δ)
  let C_cost : ℝ := 64 + 576 + C_tail
  have hCcost_pos : 0 < C_cost := by positivity
  refine ⟨C_cost, hCcost_pos, fun N M _ ε T hM hε hT hMN_le S hS c => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hT_pos : 0 < T := by linarith
  have hε_ne : ε ≠ 0 := by intro h0; simp [h0] at hε
  set a : ℝ := T / (8 * Real.pi * (M : ℝ))
  set b : ℝ := 2 * T / (Real.pi * (M : ℝ))
  have ha : 0 < a := by positivity
  have hba : b ≤ ((4 : ℕ) : ℝ) ^ 2 * a := by
    have : b = 16 * a := by dsimp only [a, b]; field_simp [hT_pos.ne', hM_pos.ne', Real.pi_pos.ne']; ring
    rw [this]; norm_num
  have hsc := scsDiProfile_scaledSupport hT_pos hM hS
  have hcont := scsDiProfile_continuous T
  have hcost_eq := scs_cost_eq_signed N ε ha hcont hsc c
  have hcost_nn : 0 ≤ R15Spec.cost N ε (scsDiProfile T) S c := by
    unfold R15Spec.cost; exact integral_nonneg fun _ => sq_nonneg _
  have hdiag_nn : 0 ≤ ∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (scsDiProfile T) S c z‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hdiag := scsDiProfile_diagonal_le hT_pos hε_ne hM hS c
  set Q_cut : ℝ := (M : ℝ) * T ^ (δ / 4 - 2)
  have hQcut_pos : 0 < Q_cut := by positivity
  -- Triangle inequality + split `moduli N a` at `Q_cut`.
  have hsplit : R15Spec.cost N ε (scsDiProfile T) S c ≤
      (∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (scsDiProfile T) S c z‖ ^ 2) +
      (∑ q ∈ (moduli N a).filter (fun q => (q.val : ℝ) ≤ Q_cut),
        ‖∑ u : (ZMod q.val)ˣ, ∫ y in Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ x, signedKernel (R15Gram.packet ε (scsDiProfile T) S c) q.val u y x‖) +
      (∑ q ∈ (moduli N a).filter (fun q => ¬ (q.val : ℝ) ≤ Q_cut),
        ‖∑ u : (ZMod q.val)ˣ, ∫ y in Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ x, signedKernel (R15Gram.packet ε (scsDiProfile T) S c) q.val u y x‖) := by
    have h1 := congrArg norm hcost_eq
    rw [Complex.norm_real, Real.norm_of_nonneg hcost_nn] at h1
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hdiag_nn, add_assoc]
    refine add_le_add le_rfl ?_
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not (moduli N a) (fun q => (q.val : ℝ) ≤ Q_cut)]
  -- Small-q part: `q.val ≤ Q_cut` via `scs_small_q_bound 4`
  have hsmall_q :
      (∑ q ∈ (moduli N a).filter (fun q => (q.val : ℝ) ≤ Q_cut),
        ‖∑ u : (ZMod q.val)ˣ, ∫ y in Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ x, signedKernel (R15Gram.packet ε (scsDiProfile T) S c) q.val u y x‖) ≤
      576 * (T ^ (δ / 4 - 2) * ((M : ℝ) / (N : ℝ))) * coeffSq S c := by
    have h1 : ∀ q ∈ (moduli N a).filter (fun q => (q.val : ℝ) ≤ Q_cut),
        ‖∑ u : (ZMod q.val)ˣ, ∫ y in Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ x, signedKernel (R15Gram.packet ε (scsDiProfile T) S c) q.val u y x‖ ≤
        576 * coeffSq S c := fun q _ => by
      haveI : NeZero q.val := ⟨q.property.1.ne'⟩
      have hq := scs_small_q_bound 4 ha hba (packet_continuous ε hcont S c)
        (packet_periodic ε _ S c) (packet_supported ε hsc c) q.val
      calc _ ≤ (2 * ((4 : ℕ) : ℝ) + 1) * (64 * coeffSq S c) :=
            hq.trans (mul_le_mul_of_nonneg_left hdiag (by norm_num))
        _ = 576 * coeffSq S c := by norm_num; ring
    calc _ ≤ (((moduli N a).filter (fun q => (q.val : ℝ) ≤ Q_cut)).card : ℝ) * (576 * coeffSq S c) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum h1
      _ ≤ (Q_cut / (N : ℝ)) * (576 * coeffSq S c) :=
          mul_le_mul_of_nonneg_right (card_moduli_filter_le N a Q_cut hQcut_pos.le)
            (mul_nonneg (by norm_num) (coeffSq_nonneg S c))
      _ = 576 * (T ^ (δ / 4 - 2) * ((M : ℝ) / (N : ℝ))) * coeffSq S c := by dsimp only [Q_cut]; ring
  -- Large-q part: `Q_cut < q.val ≤ 1 / a` via `scs_di_phi_decay k`
  have hlarge_q :
      (∑ q ∈ (moduli N a).filter (fun q => ¬ (q.val : ℝ) ≤ Q_cut),
        ‖∑ u : (ZMod q.val)ˣ, ∫ y in Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ x, signedKernel (R15Gram.packet ε (scsDiProfile T) S c) q.val u y x‖) ≤
      C_tail * coeffSq S c := by
    have hcs : (∑ m ∈ S, ∑ n ∈ S, ‖c m‖ * ‖c n‖) ≤ 2 * (M : ℝ) * coeffSq S c := by
      have hfact : (∑ m ∈ S, ∑ n ∈ S, ‖c m‖ * ‖c n‖) = (∑ m ∈ S, ‖c m‖) ^ 2 := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
      rw [hfact]
      have hsq := sq_sum_le_card_mul_sum_sq (s := S) (f := fun m => ‖c m‖)
      have hSc : (S.card : ℝ) ≤ 2 * (M : ℝ) := by
        have h1 : S.card ≤ (Finset.Icc M (2 * M)).card := Finset.card_le_card hS
        rw [Nat.card_Icc] at h1
        have h2 : 2 * M + 1 - M ≤ 2 * M := by omega
        exact_mod_cast h1.trans h2
      calc (∑ m ∈ S, ‖c m‖) ^ 2 ≤ (S.card : ℝ) * ∑ m ∈ S, ‖c m‖ ^ 2 := hsq
        _ ≤ (2 * (M : ℝ)) * coeffSq S c := mul_le_mul_of_nonneg_right hSc (coeffSq_nonneg S c)
    have hM_le_T : (M : ℝ) ^ 2 ≤ (4 : ℝ) ^ (20 / δ) * T ^ (20 / δ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
      have hM_le_MN : (M : ℝ) ≤ (M : ℝ) * (N : ℝ) := le_mul_of_one_le_right hM_pos.le hN1
      have h1 : (M : ℝ) ^ (δ / 10) ≤ 4 * T :=
        (Real.rpow_le_rpow hM_pos.le hM_le_MN (by positivity)).trans hMN_le
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 20 / δ by positivity)
      rw [← Real.rpow_mul hM_pos.le,
        show (δ / 10) * (20 / δ) = (2 : ℝ) by field_simp [hδ.ne']; ring,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.mul_rpow (by norm_num) hT_pos.le] at h2
      exact h2
    have hterm : ∀ q ∈ (moduli N a).filter (fun q => ¬ (q.val : ℝ) ≤ Q_cut),
        ‖∑ u : (ZMod q.val)ˣ, ∫ y in Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ x, signedKernel (R15Gram.packet ε (scsDiProfile T) S c) q.val u y x‖ ≤
        C_phi * (T ^ (2 : ℝ) * T ^ (-(k : ℝ) * δ / 4)) * (2 * (M : ℝ) * coeffSq S c) := by
      intro q hqF
      have hq_gt : Q_cut < (q.val : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hqF).2
      have hq_pos : (0 : ℝ) < (q.val : ℝ) := Nat.cast_pos.mpr q.property.1
      have hM_qT : (M : ℝ) / ((q.val : ℝ) * T) ≤ T := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (M : ℝ) * T ^ (δ / 4 - 2) * T ≤ (q.val : ℝ) * T :=
          mul_le_mul_of_nonneg_right hq_gt.le hT_pos.le
        have h2 : T ^ (δ / 4 - 2) * T = T ^ (δ / 4 - 1) := by
          nth_rw 2 [← Real.rpow_one T]; rw [← Real.rpow_add hT_pos]; congr 1; ring
        have h3 : (M : ℝ) ≤ (M : ℝ) * T ^ (δ / 4) :=
          le_mul_of_one_le_right hM_pos.le (Real.one_le_rpow hT (by positivity))
        have h4 : (M : ℝ) * T ^ (δ / 4) = ((M : ℝ) * T ^ (δ / 4 - 2) * T) * T := by
          have hTpow : T ^ (δ / 4 - 2) * T * T = T ^ (δ / 4) := by
            rw [← Real.rpow_add_one hT_pos.ne', ← Real.rpow_add_one hT_pos.ne']; congr 1; ring
          calc (M : ℝ) * T ^ (δ / 4) = (M : ℝ) * (T ^ (δ / 4 - 2) * T * T) := by rw [hTpow]
            _ = ((M : ℝ) * T ^ (δ / 4 - 2) * T) * T := by ring
        have h5 := mul_le_mul_of_nonneg_right h1 hT_pos.le
        linarith
      have hM_qT2 : (M : ℝ) / ((q.val : ℝ) * T ^ 2) ≤ T ^ (-(δ / 4)) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (M : ℝ) * T ^ (δ / 4 - 2) * T ^ 2 ≤ (q.val : ℝ) * T ^ 2 :=
          mul_le_mul_of_nonneg_right hq_gt.le (sq_nonneg T)
        have h2 : T ^ (δ / 4 - 2) * T ^ 2 = T ^ (δ / 4) := by
          rw [← Real.rpow_natCast T 2, ← Real.rpow_add hT_pos]; congr 1; norm_num
        rw [mul_assoc, h2] at h1
        have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hT_pos.le (-(δ / 4)))
        have h4 : T ^ (-(δ / 4)) * ((M : ℝ) * T ^ (δ / 4)) = (M : ℝ) := by
          rw [mul_left_comm, ← Real.rpow_add hT_pos]; simp
        rw [h4] at h3; linarith
      have hphi_bd : ∀ m ∈ S, ∀ n ∈ S,
          ‖scsDiPhi T a b ε q.val m n‖ ≤
            C_phi * (q.val : ℝ)⁻¹ * (T ^ (2 : ℝ) * T ^ (-(k : ℝ) * δ / 4)) := fun m hm n hn => by
        obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp (hS hm)
        obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp (hS hn)
        have hd := hCphi hT hε hM q.property.1 hm1 hm2 hn1 hn2
        have hsq : ((M : ℝ) / ((q.val : ℝ) * T)) ^ 2 ≤ T ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ (by positivity) hM_qT 2
        have hkpow : ((M : ℝ) / ((q.val : ℝ) * T ^ 2)) ^ k ≤ T ^ (-(k : ℝ) * δ / 4) := by
          calc _ ≤ (T ^ (-(δ / 4))) ^ k := pow_le_pow_left₀ (by positivity) hM_qT2 k
            _ = T ^ (-(δ / 4) * (k : ℝ)) := (Real.rpow_natCast _ k).symm.trans (Real.rpow_mul hT_pos.le _ _).symm
            _ = T ^ (-(k : ℝ) * δ / 4) := by congr 1; ring
        have hmul := mul_le_mul hsq hkpow (by positivity) (by positivity)
        calc ‖scsDiPhi T a b ε q.val m n‖
            ≤ C_phi * (q.val : ℝ)⁻¹ * (((M : ℝ) / ((q.val : ℝ) * T)) ^ 2 * ((M : ℝ) / ((q.val : ℝ) * T ^ 2)) ^ k) := by
              linarith [hd]
          _ ≤ C_phi * (q.val : ℝ)⁻¹ * (T ^ (2 : ℝ) * T ^ (-(k : ℝ) * δ / 4)) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
      have hcard_u : (Fintype.card (ZMod q.val)ˣ : ℝ) ≤ (q.val : ℝ) := by
        have h1 : Fintype.card (ZMod q.val)ˣ = Nat.totient q.val := ZMod.card_units_eq_totient q.val
        rw [h1]; exact_mod_cast Nat.totient_le q.val
      calc ‖∑ u : (ZMod q.val)ˣ, ∫ y in Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) *
              ∫ x, signedKernel (R15Gram.packet ε (scsDiProfile T) S c) q.val u y x‖
          ≤ ∑ u : (ZMod q.val)ˣ, ‖∫ y in Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) *
              ∫ x, signedKernel (R15Gram.packet ε (scsDiProfile T) S c) q.val u y x‖ := norm_sum_le _ _
        _ ≤ ∑ _u : (ZMod q.val)ˣ, ∑ m ∈ S, ∑ n ∈ S,
              ‖c m‖ * ‖c n‖ * (C_phi * (q.val : ℝ)⁻¹ * (T ^ (2 : ℝ) * T ^ (-(k : ℝ) * δ / 4))) := by
            refine Finset.sum_le_sum fun u _ =>
              (scs_di_block_norm_le hT_pos hM q.property.1 hS c u).trans ?_
            refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn =>
              mul_le_mul_of_nonneg_left (hphi_bd m hm n hn) (by positivity)
        _ = (Fintype.card (ZMod q.val)ˣ : ℝ) *
              ((C_phi * (q.val : ℝ)⁻¹ * (T ^ (2 : ℝ) * T ^ (-(k : ℝ) * δ / 4))) *
                ∑ m ∈ S, ∑ n ∈ S, ‖c m‖ * ‖c n‖) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; congr 1
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        _ ≤ (q.val : ℝ) *
              ((C_phi * (q.val : ℝ)⁻¹ * (T ^ (2 : ℝ) * T ^ (-(k : ℝ) * δ / 4))) *
                (2 * (M : ℝ) * coeffSq S c)) :=
            mul_le_mul hcard_u (mul_le_mul_of_nonneg_left hcs (by positivity)) (by positivity) hq_pos.le
        _ = C_phi * (T ^ (2 : ℝ) * T ^ (-(k : ℝ) * δ / 4)) * (2 * (M : ℝ) * coeffSq S c) := by
            field_simp [hq_pos.ne']
    have hcard_lg : (((moduli N a).filter (fun q => ¬ (q.val : ℝ) ≤ Q_cut)).card : ℝ) ≤ 40 * (M : ℝ) / T := by
      have h1 : (((moduli N a).filter (fun q => ¬ (q.val : ℝ) ≤ Q_cut)).card : ℝ) ≤ ((moduli N a).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
      refine h1.trans ((card_moduli_le N ha).trans ?_)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
      have h2 : 1 / (a * (N : ℝ)) = (8 * Real.pi / (N : ℝ)) * ((M : ℝ) / T) := by
        dsimp only [a]; field_simp [hT_pos.ne', hM_pos.ne', hN_pos.ne', Real.pi_pos.ne']
      rw [h2, mul_div_assoc (40 : ℝ)]
      have hpi : 8 * Real.pi / (N : ℝ) ≤ 40 := by
        rw [div_le_iff₀ hN_pos]; linarith [Real.pi_lt_four]
      exact mul_le_mul_of_nonneg_right hpi (by positivity)
    have hexp_le : T ^ (20 / δ + 1 - (k : ℝ) * δ / 4) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hT ?_
      have hk_ge : (20 / δ + 3) * (4 / δ) ≤ (k : ℝ) := Nat.le_ceil _
      have hk_mul : 20 / δ + 3 ≤ (k : ℝ) * δ / 4 := by
        have h1 := mul_le_mul_of_nonneg_right hk_ge (show (0 : ℝ) ≤ δ / 4 by positivity)
        have h2 : (20 / δ + 3) * (4 / δ) * (δ / 4) = 20 / δ + 3 := by field_simp [hδ.ne']
        linarith
      linarith
    calc _ ≤ (((moduli N a).filter (fun q => ¬ (q.val : ℝ) ≤ Q_cut)).card : ℝ) *
            (C_phi * (T ^ (2 : ℝ) * T ^ (-(k : ℝ) * δ / 4)) * (2 * (M : ℝ) * coeffSq S c)) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm
      _ ≤ (40 * (M : ℝ) / T) * (C_phi * (T ^ (2 : ℝ) * T ^ (-(k : ℝ) * δ / 4)) * (2 * (M : ℝ) * coeffSq S c)) :=
          mul_le_mul_of_nonneg_right hcard_lg
            (mul_nonneg (by positivity) (mul_nonneg (by positivity) (coeffSq_nonneg S c)))
      _ = 80 * C_phi * ((M : ℝ) ^ 2 * (T ^ (1 : ℝ) * T ^ (-(k : ℝ) * δ / 4))) * coeffSq S c := by
          rw [Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hT_pos.ne']; ring
      _ ≤ 80 * C_phi * (((4 : ℝ) ^ (20 / δ) * T ^ (20 / δ)) * (T ^ (1 : ℝ) * T ^ (-(k : ℝ) * δ / 4))) * coeffSq S c := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hM_le_T (by positivity)) (by positivity)) (coeffSq_nonneg S c)
      _ = 80 * C_phi * (4 : ℝ) ^ (20 / δ) * T ^ (20 / δ + 1 - (k : ℝ) * δ / 4) * coeffSq S c := by
          have hpow : T ^ (20 / δ) * (T ^ (1 : ℝ) * T ^ (-(k : ℝ) * δ / 4)) = T ^ (20 / δ + 1 - (k : ℝ) * δ / 4) := by
            rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; congr 1; ring
          rw [mul_assoc (4 ^ (20 / δ)), hpow]; ring
      _ ≤ 80 * C_phi * (4 : ℝ) ^ (20 / δ) * 1 * coeffSq S c :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (coeffSq_nonneg S c)
      _ ≤ C_tail * coeffSq S c := by
          have hc_nn := coeffSq_nonneg S c
          have h4p : 0 < C_phi * (4 : ℝ) ^ (20 / δ) := by positivity
          have h80 : 80 * C_phi * (4 : ℝ) ^ (20 / δ) * 1 ≤ C_tail := by
            dsimp only [C_tail]; linarith
          exact mul_le_mul_of_nonneg_right h80 hc_nn
  have hMN_nn : 0 ≤ T ^ (δ / 4 - 2) * ((M : ℝ) / (N : ℝ)) := by positivity
  have hc_nn := coeffSq_nonneg S c
  calc R15Spec.cost N ε (scsDiProfile T) S c
      ≤ 64 * coeffSq S c + 576 * (T ^ (δ / 4 - 2) * ((M : ℝ) / (N : ℝ))) * coeffSq S c + C_tail * coeffSq S c := by
        linarith
    _ = (64 + C_tail + 576 * (T ^ (δ / 4 - 2) * ((M : ℝ) / (N : ℝ)))) * coeffSq S c := by ring
    _ ≤ C_cost * (1 + T ^ (δ / 4 - 2) * ((M : ℝ) / (N : ℝ))) * coeffSq S c := by
        refine mul_le_mul_of_nonneg_right ?_ hc_nn
        have hCtail_pos : 0 < C_tail := by dsimp only [C_tail]; positivity
        dsimp only [C_cost]; nlinarith

/-! ### 5. Main Deshouillers–Iwaniec Theorem 2 on `SData.μ_reg j` -/

set_option maxHeartbeats 1200000 in
/-- Abstract core of Deshouillers–Iwaniec (1982) Theorem 2 on any regular-spectrum channel
of level `N` (`R7Resolution` + `ScsSplitData`, or `ScsAnyRes` for even/odd levels!). -/
private theorem scs_di_regular_large_sieve_core {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_di : ℝ, 0 < C_di ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {N : ℕ} [NeZero N] {ε : ℤ}
        (μ_reg : ℕ → Measure Ω) (B' : Ω → ℕ → ℂ) (u : Ω → ℝ),
        (∀ j, ∀ᵐ i ∂μ_reg j, (j = 0 ∨ (2 : ℝ) ^ (2 * j) ≤ 4 * |u i|) ∧ |u i| ≤ 4 * (2 : ℝ) ^ (2 * j)) →
        (∀ j {S : Finset ℕ}, (∀ n ∈ S, 0 < n) → ∀ c : ℕ → ℂ,
          Integrable (fun i => ‖packet B' S c 0 i‖ ^ 2) (μ_reg j) ∧
          (∫ i, ‖packet B' S c 0 i‖ ^ 2 ∂μ_reg j) ≤
            R15Spec.ordinaryCost N ε (2 ^ (2 * j)) S (fun n => conj (c n)) +
            R15Spec.ordinaryCost N (-ε) (2 ^ (2 * j)) S c) →
        (∀ j {F : ℝ → ℂ} {x₀ y₀ : ℝ}, Continuous F → 0 < x₀ → (∀ v ∉ Set.Icc x₀ y₀, F v = 0) →
          ∀ {S : Finset ℕ}, (∀ n ∈ S, 0 < n) → ∀ c : ℕ → ℂ,
            Integrable (fun i => ‖packet B' S c 0 i * R15Spec.transform F (ordinaryK (u i))‖ ^ 2) (μ_reg j) ∧
            (∫ i, ‖packet B' S c 0 i * R15Spec.transform F (ordinaryK (u i))‖ ^ 2 ∂μ_reg j) ≤
              R15Spec.cost N ε F S (fun n => conj (c n)) + R15Spec.cost N (-ε) F S c) →
        |ε| = 1 → ∀ (j M : ℕ), 1 ≤ M →
        ∀ {S : Finset ℕ}, S ⊆ Finset.Icc M (2 * M) → ∀ c : ℕ → ℂ,
          (∫ i, ‖packet B' S c 0 i‖ ^ 2 ∂μ_reg j) ≤
            C_di * (((2 : ℝ) ^ (2 * j)) * (M : ℝ) * (N : ℝ)) ^ δ *
              (((2 : ℝ) ^ (2 * j)) ^ 2 + (M : ℝ) / (N : ℝ)) * coeffSq S c := by
  obtain ⟨T₀, hT₀_ge10, hT₀_low⟩ := scs_di_transform_lower
  obtain ⟨C_ord, hCord_pos, hCord⟩ := scs_ordinaryCost_freqBox_le
  obtain ⟨C_cost, hCcost_pos, hCcost⟩ := scs_di_cost_bound hδ
  let C_small : ℝ := 8 * C_ord * (4 * T₀) ^ 2
  let C_large : ℝ := 512 * C_cost * (16 : ℝ)
  refine ⟨max C_small C_large, lt_of_lt_of_le (by positivity : 0 < C_small) (le_max_left _ _),
    fun {Ω} _ {N} _ {ε} μ_reg B' u hreg_kern hreg_bd hreg_test hε j M hM S hS c => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hε_ne : ε ≠ 0 := by intro h0; simp [h0] at hε
  have hnegε : |-ε| = 1 := by simpa [abs_neg] using hε
  have hnegε_ne : -ε ≠ 0 := neg_ne_zero.mpr hε_ne
  set T : ℝ := (2 : ℝ) ^ (2 * j)
  have hT_ge1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hT_pos : 0 < T := by linarith
  have hT_nat : ((2 ^ (2 * j) : ℕ) : ℝ) = T := by push_cast; rfl
  have hT1_nat : 1 ≤ 2 ^ (2 * j) := Nat.one_le_pow _ _ (by norm_num)
  have hTMN_ge1 : 1 ≤ T * (M : ℝ) * (N : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hT_ge1 hM_ge1) hN_ge1
  have hTMN_δ_ge1 : 1 ≤ (T * (M : ℝ) * (N : ℝ)) ^ δ := Real.one_le_rpow hTMN_ge1 hδ.le
  set T_cut : ℝ := max (4 * T₀) (((M : ℝ) * (N : ℝ)) ^ (δ / 10))
  by_cases hsmallT : T ≤ T_cut
  · -- Small-`T` regime: split `S = S_a ∪ S_b` into two `freqBox`es and apply `SData.reg_bound_R` + `scs_ordinaryCost_freqBox_le`!
    set S_a : Finset ℕ := S.filter (fun n => n < 2 * M)
    set S_b : Finset ℕ := S.filter (fun n => ¬ n < 2 * M)
    have hSa_pos : ∀ n ∈ S_a, 0 < n := fun n hn => hM.trans (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hn).1)).1
    have hSb_pos : ∀ n ∈ S_b, 0 < n := fun n hn => hM.trans (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hn).1)).1
    have hSa_box : freqBox S_a ((M : ℝ) - 1 / 2) := by
      refine ⟨by linarith, fun n hn => ?_⟩
      obtain ⟨hnS, hlt⟩ := Finset.mem_filter.mp hn
      obtain ⟨h1, _⟩ := Finset.mem_Icc.mp (hS hnS)
      have h1' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      have h2' : (n : ℝ) ≤ 2 * (M : ℝ) - 1 := by
        have : n ≤ 2 * M - 1 := by omega
        have hcast : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        rw [← hcast]; exact_mod_cast this
      exact ⟨by linarith, by linarith⟩
    have hSb_box : freqBox S_b (M : ℝ) := by
      refine ⟨by linarith, fun n hn => ?_⟩
      obtain ⟨hnS, hge⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, h2⟩ := Finset.mem_Icc.mp (hS hnS)
      have heq : n = 2 * M := by omega
      rw [heq]; push_cast; constructor <;> linarith
    have hpk_split : ∀ i : Ω, BilateralLocal.packet B' S c 0 i =
        BilateralLocal.packet B' S_a c 0 i + BilateralLocal.packet B' S_b c 0 i := fun i => by
      unfold BilateralLocal.packet; rw [← Finset.sum_filter_add_sum_filter_not S (fun n => n < 2 * M)]
    have hsq_split : ∀ i : Ω, ‖packet B' S c 0 i‖ ^ 2 ≤
        2 * ‖packet B' S_a c 0 i‖ ^ 2 + 2 * ‖packet B' S_b c 0 i‖ ^ 2 := fun i => by
      rw [hpk_split i]
      have htri := norm_add_le (packet B' S_a c 0 i) (packet B' S_b c 0 i)
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (‖packet B' S_a c 0 i‖ + ‖packet B' S_b c 0 i‖) ^ 2 ≤
          2 * ‖packet B' S_a c 0 i‖ ^ 2 + 2 * ‖packet B' S_b c 0 i‖ ^ 2 := by
        nlinarith [sq_nonneg (‖packet B' S_a c 0 i‖ - ‖packet B' S_b c 0 i‖)]
      exact h1.trans h2
    have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => hM.trans (Finset.mem_Icc.mp (hS hn)).1
    have hreg_S := (hreg_bd j hS_pos c).1
    have hreg_a := hreg_bd j hSa_pos c
    have hreg_b := hreg_bd j hSb_pos c
    have hint_le : (∫ i, ‖packet B' S c 0 i‖ ^ 2 ∂μ_reg j) ≤
        2 * (∫ i, ‖packet B' S_a c 0 i‖ ^ 2 ∂μ_reg j) +
        2 * (∫ i, ‖packet B' S_b c 0 i‖ ^ 2 ∂μ_reg j) := by
      have hrhs := (hreg_a.1.const_mul 2).add (hreg_b.1.const_mul 2)
      calc _ ≤ ∫ i, (2 * ‖packet B' S_a c 0 i‖ ^ 2 + 2 * ‖packet B' S_b c 0 i‖ ^ 2) ∂μ_reg j :=
            integral_mono hreg_S hrhs hsq_split
        _ = _ := by rw [integral_add (hreg_a.1.const_mul 2) (hreg_b.1.const_mul 2),
            integral_const_mul, integral_const_mul]
    have hconj_csq : ∀ S' : Finset ℕ, coeffSq S' (fun n => conj (c n)) = coeffSq S' c := fun S' => by
      unfold coeffSq; refine Finset.sum_congr rfl fun n _ => by rw [Complex.norm_conj]
    have hbox_bd : ∀ S' : Finset ℕ, ∀ J : ℝ, freqBox S' J → J ≤ (M : ℝ) →
        (∀ n ∈ S', 0 < n) →
        (∫ i, ‖packet B' S' c 0 i‖ ^ 2 ∂μ_reg j) ≤
          2 * C_ord * T ^ 2 * (1 + (M : ℝ) / (N : ℝ)) * coeffSq S' c := fun S' J hbx hJM hSp => by
      have hrb := (hreg_bd j hSp c).2
      have h1 := hCord N ε hε_ne (2 ^ (2 * j)) hT1_nat hbx (fun n => conj (c n))
      have h2 := hCord N (-ε) hnegε_ne (2 ^ (2 * j)) hT1_nat hbx c
      rw [hT_nat, hconj_csq] at h1
      rw [hT_nat] at h2
      have hJM' : 1 + J / (N : ℝ) ≤ 1 + (M : ℝ) / (N : ℝ) := by
        gcongr
      calc (∫ i, ‖packet B' S' c 0 i‖ ^ 2 ∂μ_reg j)
          ≤ C_ord * T ^ 2 * (1 + J / (N : ℝ)) * coeffSq S' c +
            C_ord * T ^ 2 * (1 + J / (N : ℝ)) * coeffSq S' c := by linarith
        _ ≤ 2 * C_ord * T ^ 2 * (1 + (M : ℝ) / (N : ℝ)) * coeffSq S' c := by
            have hc_nn := coeffSq_nonneg S' c
            have hT2_nn : 0 ≤ 2 * C_ord * T ^ 2 := by positivity
            calc C_ord * T ^ 2 * (1 + J / (N : ℝ)) * coeffSq S' c +
                  C_ord * T ^ 2 * (1 + J / (N : ℝ)) * coeffSq S' c
                = (2 * C_ord * T ^ 2) * (1 + J / (N : ℝ)) * coeffSq S' c := by ring
              _ ≤ (2 * C_ord * T ^ 2) * (1 + (M : ℝ) / (N : ℝ)) * coeffSq S' c :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJM' hT2_nn) hc_nn
    have hcsq_add : coeffSq S_a c + coeffSq S_b c = coeffSq S c := by
      unfold coeffSq; exact Finset.sum_filter_add_sum_filter_not S (fun n => n < 2 * M) _
    have hT2_le : T ^ 2 ≤ (4 * T₀) ^ 2 * (T * (M : ℝ) * (N : ℝ)) ^ δ := by
      have h4T0_ge1 : 1 ≤ (4 * T₀) ^ 2 := by nlinarith
      rcases le_max_iff.mp hsmallT with h1 | h2
      · have hsq : T ^ 2 ≤ (4 * T₀) ^ 2 := pow_le_pow_left₀ hT_pos.le h1 2
        exact hsq.trans (le_mul_of_one_le_right (by positivity) hTMN_δ_ge1)
      · have hsq : T ^ 2 ≤ (((M : ℝ) * (N : ℝ)) ^ (δ / 10)) ^ 2 := pow_le_pow_left₀ hT_pos.le h2 2
        have hMN_ge1 : 1 ≤ (M : ℝ) * (N : ℝ) := by nlinarith
        have hp : (((M : ℝ) * (N : ℝ)) ^ (δ / 10)) ^ 2 ≤ (T * (M : ℝ) * (N : ℝ)) ^ δ := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          refine (Real.rpow_le_rpow_of_exponent_le hMN_ge1 (by linarith : δ / 10 * ((2 : ℕ) : ℝ) ≤ δ)).trans ?_
          exact Real.rpow_le_rpow (by positivity) (by nlinarith) hδ.le
        exact (hsq.trans hp).trans (le_mul_of_one_le_left (by positivity) h4T0_ge1)
    calc (∫ i, ‖packet B' S c 0 i‖ ^ 2 ∂μ_reg j)
        ≤ 2 * (2 * C_ord * T ^ 2 * (1 + (M : ℝ) / (N : ℝ)) * coeffSq S_a c) +
          2 * (2 * C_ord * T ^ 2 * (1 + (M : ℝ) / (N : ℝ)) * coeffSq S_b c) :=
          hint_le.trans (add_le_add (mul_le_mul_of_nonneg_left (hbox_bd S_a _ hSa_box (by linarith) hSa_pos) (by norm_num))
            (mul_le_mul_of_nonneg_left (hbox_bd S_b _ hSb_box le_rfl hSb_pos) (by norm_num)))
      _ = 4 * C_ord * (T ^ 2 + T ^ 2 * ((M : ℝ) / (N : ℝ))) * coeffSq S c := by
          rw [← hcsq_add]; ring
      _ ≤ 4 * C_ord * ((4 * T₀) ^ 2 * (T * (M : ℝ) * (N : ℝ)) ^ δ * (T ^ 2 + (M : ℝ) / (N : ℝ))) * coeffSq S c := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (coeffSq_nonneg S c)
          have h1 : T ^ 2 ≤ (4 * T₀) ^ 2 * (T * (M : ℝ) * (N : ℝ)) ^ δ * T ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg T) (by nlinarith [hTMN_δ_ge1, hT₀_ge10])
          have h2 : T ^ 2 * ((M : ℝ) / (N : ℝ)) ≤
              (4 * T₀) ^ 2 * (T * (M : ℝ) * (N : ℝ)) ^ δ * ((M : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hT2_le (by positivity)
          linarith
      _ ≤ max C_small C_large * (T * (M : ℝ) * (N : ℝ)) ^ δ * (T ^ 2 + (M : ℝ) / (N : ℝ)) * coeffSq S c := by
          have hle : 4 * C_ord * (4 * T₀) ^ 2 ≤ max C_small C_large :=
            le_trans (by dsimp only [C_small]; linarith [show 0 < C_ord * (4 * T₀) ^ 2 by positivity]) (le_max_left _ _)
          have hfac : 0 ≤ (T * (M : ℝ) * (N : ℝ)) ^ δ * (T ^ 2 + (M : ℝ) / (N : ℝ)) * coeffSq S c :=
            mul_nonneg (by positivity) (coeffSq_nonneg S c)
          calc 4 * C_ord * ((4 * T₀) ^ 2 * (T * (M : ℝ) * (N : ℝ)) ^ δ * (T ^ 2 + (M : ℝ) / (N : ℝ))) * coeffSq S c
              = (4 * C_ord * (4 * T₀) ^ 2) * ((T * (M : ℝ) * (N : ℝ)) ^ δ * (T ^ 2 + (M : ℝ) / (N : ℝ)) * coeffSq S c) := by ring
            _ ≤ max C_small C_large * ((T * (M : ℝ) * (N : ℝ)) ^ δ * (T ^ 2 + (M : ℝ) / (N : ℝ)) * coeffSq S c) :=
                mul_le_mul_of_nonneg_right hle hfac
            _ = _ := by ring
  · -- Large-`T` regime (`T > T_cut ≥ 4 * T₀ ≥ 40` ⇒ `j ≥ 1`): cover `[T/4, 4T]` with 4 dyadic `scsDiProfile T_r` bumps!
    push Not at hsmallT
    have hT_gt_4T0 : 4 * T₀ < T := lt_of_le_of_lt (le_max_left _ _) hsmallT
    have hT_gt_MN : ((M : ℝ) * (N : ℝ)) ^ (δ / 10) < T := lt_of_le_of_lt (le_max_right _ _) hsmallT
    have hj_ne0 : j ≠ 0 := by
      intro hj0; subst hj0; dsimp only [T] at hT_gt_4T0; norm_num at hT_gt_4T0; linarith
    have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => hM.trans (Finset.mem_Icc.mp (hS hn)).1
    let Tr : ℕ → ℝ := fun k => (2 : ℝ) ^ k * (T / 4)
    have hTr_ge_T0 : ∀ k, T₀ ≤ Tr k := fun k => by
      dsimp only [Tr]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hTr_ge1 : ∀ k, 1 ≤ Tr k := fun k => by linarith [hTr_ge_T0 k]
    have hTr_pos : ∀ k, 0 < Tr k := fun k => by linarith [hTr_ge1 k]
    have hTr_le : ∀ k ∈ Finset.range 4, Tr k ≤ 2 * T := fun k hk => by
      have hk3 : k ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hk3
      dsimp only [Tr]; nlinarith
    have hTr_MN : ∀ k, ((M : ℝ) * (N : ℝ)) ^ (δ / 10) ≤ 4 * Tr k := fun k => by
      dsimp only [Tr]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith [hT_gt_MN]
    -- Pointwise a.e. lower bound on the 4-bump sum on `SData.μ_reg j`
    have hae_cover : ∀ᵐ i ∂μ_reg j,
        ‖packet B' S c 0 i‖ ^ 2 ≤
          64 * T ^ 2 * ∑ k ∈ Finset.range 4,
            ‖packet B' S c 0 i * R15Spec.transform (scsDiProfile (Tr k)) (ordinaryK (u i))‖ ^ 2 := by
      filter_upwards [hreg_kern j] with i hi
      obtain ⟨hlo_or, hhi⟩ := hi
      have hlo : T ≤ 4 * |u i| := hlo_or.resolve_left hj_ne0
      -- Locate `k ∈ {0, 1, 2, 3}` with `Tr k ≤ |u i| ≤ 2 * Tr k`
      have hex : ∃ k ∈ Finset.range 4, Tr k ≤ |u i| ∧ |u i| ≤ 2 * Tr k := by
        by_cases h1 : |u i| ≤ T / 2
        · exact ⟨0, by decide, by dsimp only [Tr]; norm_num; linarith, by dsimp only [Tr]; norm_num; linarith⟩
        · by_cases h2 : |u i| ≤ T
          · exact ⟨1, by decide, by dsimp only [Tr]; norm_num; linarith, by dsimp only [Tr]; norm_num; linarith⟩
          · by_cases h3 : |u i| ≤ 2 * T
            · exact ⟨2, by decide, by dsimp only [Tr]; norm_num; linarith, by dsimp only [Tr]; norm_num; linarith⟩
            · exact ⟨3, by decide, by dsimp only [Tr]; norm_num; linarith, by dsimp only [Tr]; norm_num; linarith⟩
      obtain ⟨k, hk, hkl, hku⟩ := hex
      have hlow := hT₀_low (hTr_ge_T0 k) hkl hku
      have hlow8 : 1 / (8 * T) ≤ ‖R15Spec.transform (scsDiProfile (Tr k)) (ordinaryK (u i))‖ := by
        refine le_trans ?_ hlow
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [hTr_le k hk])
      have hsq1 : (1 : ℝ) ≤ 64 * T ^ 2 * ‖R15Spec.transform (scsDiProfile (Tr k)) (ordinaryK (u i))‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hlow8 2
        have h1 : (1 / (8 * T)) ^ 2 * (64 * T ^ 2) = 1 := by field_simp [hT_pos.ne']; ring
        have h2 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 64 * T ^ 2 by positivity)
        linarith
      calc ‖packet B' S c 0 i‖ ^ 2
          ≤ (64 * T ^ 2 * ‖R15Spec.transform (scsDiProfile (Tr k)) (ordinaryK (u i))‖ ^ 2) *
              ‖packet B' S c 0 i‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hsq1
        _ = 64 * T ^ 2 * ‖packet B' S c 0 i * R15Spec.transform (scsDiProfile (Tr k)) (ordinaryK (u i))‖ ^ 2 := by
            rw [norm_mul, mul_pow]; ring
        _ ≤ 64 * T ^ 2 * ∑ k' ∈ Finset.range 4,
              ‖packet B' S c 0 i * R15Spec.transform (scsDiProfile (Tr k')) (ordinaryK (u i))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun k' =>
                ‖packet B' S c 0 i * R15Spec.transform (scsDiProfile (Tr k')) (ordinaryK (u i))‖ ^ 2)
                (fun _ _ => sq_nonneg _) hk) (by positivity)
    -- Apply `hreg_test` for each `k ∈ range 4`!
    have htest (k : ℕ) := hreg_test j (F := scsDiProfile (Tr k)) (x₀ := Tr k / 2) (y₀ := 4 * Tr k)
      (scsDiProfile_continuous (Tr k)) (by positivity)
      (fun v hv => scsDiProfile_support (hTr_pos k) v hv) hS_pos c
    have hreg_int : Integrable (fun i => ‖BilateralLocal.packet B' S c 0 i‖ ^ 2) (μ_reg j) :=
      (hreg_bd j hS_pos c).1
    have hint_sum_eq : ∀ (s : Finset ℕ) (f : ℕ → Ω → ℝ),
        (∀ k ∈ s, Integrable (f k) (μ_reg j)) →
        Integrable (fun i => ∑ k ∈ s, f k i) (μ_reg j) ∧
        (∫ i, (∑ k ∈ s, f k i) ∂μ_reg j) = ∑ k ∈ s, ∫ i, f k i ∂μ_reg j := by
      intro s f
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hAll
        have h1 := hAll a (Finset.mem_insert_self a s)
        obtain ⟨h2, heq2⟩ := ih (fun k hk => hAll k (Finset.mem_insert_of_mem hk))
        have hrew : (fun i => ∑ k ∈ insert a s, f k i) = fun i => f a i + ∑ k ∈ s, f k i :=
          funext fun i => Finset.sum_insert ha
        rw [hrew]
        refine ⟨h1.add h2, ?_⟩
        rw [integral_add h1 h2, heq2, Finset.sum_insert ha]
    obtain ⟨hsum_base_int, hsum_base_eq⟩ := hint_sum_eq (Finset.range 4)
      (fun k i => ‖BilateralLocal.packet B' S c 0 i * R15Spec.transform (scsDiProfile (Tr k)) (ordinaryK (u i))‖ ^ 2)
      (fun k _ => (htest k).1)
    have hsum_int : Integrable (fun i => 64 * T ^ 2 * ∑ k ∈ Finset.range 4,
        ‖BilateralLocal.packet B' S c 0 i * R15Spec.transform (scsDiProfile (Tr k)) (ordinaryK (u i))‖ ^ 2) (μ_reg j) :=
      hsum_base_int.const_mul _
    have hstep1 : (∫ i, ‖BilateralLocal.packet B' S c 0 i‖ ^ 2 ∂μ_reg j) ≤
        64 * T ^ 2 * ∑ k ∈ Finset.range 4,
          (R15Spec.cost N ε (scsDiProfile (Tr k)) S (fun n => conj (c n)) +
            R15Spec.cost N (-ε) (scsDiProfile (Tr k)) S c) := by
      calc (∫ i, ‖BilateralLocal.packet B' S c 0 i‖ ^ 2 ∂μ_reg j)
          ≤ ∫ i, (64 * T ^ 2 * ∑ k ∈ Finset.range 4,
              ‖BilateralLocal.packet B' S c 0 i * R15Spec.transform (scsDiProfile (Tr k)) (ordinaryK (u i))‖ ^ 2) ∂μ_reg j :=
            integral_mono_ae hreg_int hsum_int hae_cover
        _ = 64 * T ^ 2 * ∑ k ∈ Finset.range 4,
              ∫ i, ‖BilateralLocal.packet B' S c 0 i * R15Spec.transform (scsDiProfile (Tr k)) (ordinaryK (u i))‖ ^ 2 ∂μ_reg j := by
            rw [integral_const_mul, hsum_base_eq]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (htest k).2) (by positivity)
    have hconj_csq : coeffSq S (fun n => conj (c n)) = coeffSq S c := by
      unfold coeffSq; refine Finset.sum_congr rfl fun n _ => by rw [Complex.norm_conj]
    have hper_k : ∀ k ∈ Finset.range 4,
        R15Spec.cost N ε (scsDiProfile (Tr k)) S (fun n => conj (c n)) +
          R15Spec.cost N (-ε) (scsDiProfile (Tr k)) S c ≤
        2 * C_cost * (1 + 16 * (T ^ δ * (T ^ 2)⁻¹) * ((M : ℝ) / (N : ℝ))) * coeffSq S c := fun k hk => by
      have h1 := hCcost N M hM hε (hTr_ge1 k) (hTr_MN k) hS (fun n => conj (c n))
      have h2 := hCcost N M hM hnegε (hTr_ge1 k) (hTr_MN k) hS c
      rw [hconj_csq] at h1
      have hTr_pow : (Tr k) ^ (δ / 4 - 2) ≤ 16 * (T ^ δ * (T ^ 2)⁻¹) := by
        have hsplit_p : (Tr k) ^ (δ / 4 - 2) = (Tr k) ^ (δ / 4) * ((Tr k) ^ 2)⁻¹ := by
          rw [sub_eq_add_neg, Real.rpow_add (hTr_pos k), Real.rpow_neg (hTr_pos k).le,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hsplit_p]
        have hlo_Tr : T / 4 ≤ Tr k := by
          dsimp only [Tr]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        have hinv_le : ((Tr k) ^ 2)⁻¹ ≤ 16 * (T ^ 2)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          have hsq : (T / 4) ^ 2 ≤ (Tr k) ^ 2 := pow_le_pow_left₀ (by positivity) hlo_Tr 2
          have h16 : 16 * (T ^ 2)⁻¹ * (T / 4) ^ 2 = 1 := by field_simp [hT_pos.ne']; ring
          have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 16 * (T ^ 2)⁻¹ by positivity)
          linarith
        have hpos_p : (Tr k) ^ (δ / 4) ≤ T ^ δ := by
          have h2T : 2 * T ≤ T ^ 2 := by nlinarith [hT_gt_4T0, hT₀_ge10]
          calc (Tr k) ^ (δ / 4) ≤ (2 * T) ^ (δ / 4) :=
                Real.rpow_le_rpow (hTr_pos k).le (hTr_le k hk) (by positivity)
            _ ≤ (T ^ (2 : ℕ)) ^ (δ / 4) := Real.rpow_le_rpow (by positivity) h2T (by positivity)
            _ = T ^ (δ / 2) := by
                rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num; ring
            _ ≤ T ^ δ := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
        calc (Tr k) ^ (δ / 4) * ((Tr k) ^ 2)⁻¹
            ≤ T ^ δ * (16 * (T ^ 2)⁻¹) := mul_le_mul hpos_p hinv_le (by positivity) (by positivity)
          _ = 16 * (T ^ δ * (T ^ 2)⁻¹) := by ring
      have hc_nn := coeffSq_nonneg S c
      have hMN_nn : 0 ≤ (M : ℝ) / (N : ℝ) := by positivity
      have hle_both : 1 + (Tr k) ^ (δ / 4 - 2) * ((M : ℝ) / (N : ℝ)) ≤
          1 + 16 * (T ^ δ * (T ^ 2)⁻¹) * ((M : ℝ) / (N : ℝ)) := by gcongr
      calc R15Spec.cost N ε (scsDiProfile (Tr k)) S (fun n => conj (c n)) +
            R15Spec.cost N (-ε) (scsDiProfile (Tr k)) S c
          ≤ 2 * C_cost * (1 + (Tr k) ^ (δ / 4 - 2) * ((M : ℝ) / (N : ℝ))) * coeffSq S c := by linarith
        _ ≤ 2 * C_cost * (1 + 16 * (T ^ δ * (T ^ 2)⁻¹) * ((M : ℝ) / (N : ℝ))) * coeffSq S c :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_both (by positivity)) hc_nn
    have hTδ_le : T ^ δ ≤ (T * (M : ℝ) * (N : ℝ)) ^ δ := by
      have hMN1 : (1 : ℝ) ≤ (M : ℝ) * (N : ℝ) := one_le_mul_of_one_le_of_one_le hM_ge1 hN_ge1
      have hT_le : T ≤ T * (M : ℝ) * (N : ℝ) := by
        rw [mul_assoc]; exact le_mul_of_one_le_right hT_pos.le hMN1
      exact Real.rpow_le_rpow hT_pos.le hT_le hδ.le
    calc (∫ i, ‖packet B' S c 0 i‖ ^ 2 ∂μ_reg j)
        ≤ 64 * T ^ 2 * ∑ k ∈ Finset.range 4,
            (2 * C_cost * (1 + 16 * (T ^ δ * (T ^ 2)⁻¹) * ((M : ℝ) / (N : ℝ))) * coeffSq S c) :=
          hstep1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_k) (by positivity))
      _ = 512 * C_cost * (T ^ 2 + 16 * T ^ δ * ((M : ℝ) / (N : ℝ))) * coeffSq S c := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hT2_cancel : T ^ 2 * (T ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hT_pos.ne')
          have hmul : T ^ 2 * (1 + 16 * (T ^ δ * (T ^ 2)⁻¹) * ((M : ℝ) / (N : ℝ))) =
              T ^ 2 + 16 * T ^ δ * ((M : ℝ) / (N : ℝ)) := by
            calc T ^ 2 * (1 + 16 * (T ^ δ * (T ^ 2)⁻¹) * ((M : ℝ) / (N : ℝ)))
                = T ^ 2 + 16 * T ^ δ * (T ^ 2 * (T ^ 2)⁻¹) * ((M : ℝ) / (N : ℝ)) := by ring
              _ = T ^ 2 + 16 * T ^ δ * ((M : ℝ) / (N : ℝ)) := by rw [hT2_cancel, mul_one]
          calc 64 * T ^ 2 * ((4 : ℕ) * (2 * C_cost * (1 + 16 * (T ^ δ * (T ^ 2)⁻¹) * ((M : ℝ) / (N : ℝ))) * coeffSq S c))
              = 512 * C_cost * (T ^ 2 * (1 + 16 * (T ^ δ * (T ^ 2)⁻¹) * ((M : ℝ) / (N : ℝ)))) * coeffSq S c := by
                push_cast; ring
            _ = _ := by rw [hmul]
      _ ≤ 512 * C_cost * (16 * (T * (M : ℝ) * (N : ℝ)) ^ δ * (T ^ 2 + (M : ℝ) / (N : ℝ))) * coeffSq S c := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (coeffSq_nonneg S c)
          have h1 : T ^ 2 ≤ 16 * (T * (M : ℝ) * (N : ℝ)) ^ δ * T ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg T) (by linarith)
          have h2 : 16 * T ^ δ * ((M : ℝ) / (N : ℝ)) ≤
              16 * (T * (M : ℝ) * (N : ℝ)) ^ δ * ((M : ℝ) / (N : ℝ)) := by gcongr
          linarith
      _ ≤ max C_small C_large * (T * (M : ℝ) * (N : ℝ)) ^ δ * (T ^ 2 + (M : ℝ) / (N : ℝ)) * coeffSq S c := by
          have hle : C_large ≤ max C_small C_large := le_max_right _ _
          have hfac : 0 ≤ (T * (M : ℝ) * (N : ℝ)) ^ δ * (T ^ 2 + (M : ℝ) / (N : ℝ)) * coeffSq S c :=
            mul_nonneg (by positivity) (coeffSq_nonneg S c)
          calc 512 * C_cost * (16 * (T * (M : ℝ) * (N : ℝ)) ^ δ * (T ^ 2 + (M : ℝ) / (N : ℝ))) * coeffSq S c
              = C_large * ((T * (M : ℝ) * (N : ℝ)) ^ δ * (T ^ 2 + (M : ℝ) / (N : ℝ)) * coeffSq S c) := by
                dsimp only [C_large]; ring
            _ ≤ max C_small C_large * ((T * (M : ℝ) * (N : ℝ)) ^ δ * (T ^ 2 + (M : ℝ) / (N : ℝ)) * coeffSq S c) :=
                mul_le_mul_of_nonneg_right hle hfac
            _ = _ := by ring

/-- Deshouillers–Iwaniec (1982) Theorem 2 on the regular spectrum `SData.μ_reg j` of `Γ₀(r * s)`. -/
theorem scs_di_regular_large_sieve {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_di : ℝ, 0 < C_di ∧
      ∀ {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A : ℝ}
        (P : R7Resolution r s ε A 1) (SData : ScsSplitData P),
        |ε| = 1 → ∀ (j M : ℕ), 1 ≤ M →
        ∀ {S : Finset ℕ}, S ⊆ Finset.Icc M (2 * M) → ∀ c : ℕ → ℂ,
          let _ := P.mΩ
          (∫ i, ‖packet P.B' S c 0 i‖ ^ 2 ∂SData.μ_reg j) ≤
            C_di * (((2 : ℝ) ^ (2 * j)) * (M : ℝ) * ((r * s : ℕ) : ℝ)) ^ δ *
              (((2 : ℝ) ^ (2 * j)) ^ 2 + (M : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq S c := by
  obtain ⟨C_di, hCdi, hcore⟩ := scs_di_regular_large_sieve_core hδ
  refine ⟨C_di, hCdi, fun {r s} _ {ε A} P SData hε j M hM S hS c => ?_⟩
  letI : MeasurableSpace P.Ω := P.mΩ
  exact hcore SData.μ_reg P.B' P.u
    (fun k => by filter_upwards [SData.reg_kernel k] with i hi; exact hi.2.1)
    (fun k {S'} hSp d => SData.reg_bound_R k hSp d)
    (fun k {F x₀ y₀} hF hx₀ hsupp {S'} hSp d => SData.reg_test_R k hF hx₀ hsupp hSp d)
    hε j M hM hS c

/-- Deshouillers–Iwaniec (1982) Theorem 2 on `P.μ_reg j` for ANY coprime `r, s > 0`
(even or odd!) via `ScsAnyRes`. -/
theorem scs_di_regular_large_sieve_any {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_di : ℝ, 0 < C_di ∧
      ∀ {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A : ℝ}
        (P : ScsAnyRes r s ε A),
        |ε| = 1 → ∀ (j M : ℕ), 1 ≤ M →
        ∀ {S : Finset ℕ}, S ⊆ Finset.Icc M (2 * M) → ∀ c : ℕ → ℂ,
          let _ := P.mΩ
          (∫ i, ‖packet P.B' S c 0 i‖ ^ 2 ∂P.μ_reg j) ≤
            C_di * (((2 : ℝ) ^ (2 * j)) * (M : ℝ) * ((r * s : ℕ) : ℝ)) ^ δ *
              (((2 : ℝ) ^ (2 * j)) ^ 2 + (M : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq S c := by
  obtain ⟨C_di, hCdi, hcore⟩ := scs_di_regular_large_sieve_core hδ
  refine ⟨C_di, hCdi, fun {r s} _ {ε A} P hε j M hM S hS c => ?_⟩
  letI : MeasurableSpace P.Ω := P.mΩ
  exact hcore P.μ_reg P.B' P.u
    (fun k => by filter_upwards [P.reg_kernel k] with i hi; exact hi.2.1)
    (fun k {S'} hSp d => P.reg_bound_R k hSp d)
    (fun k {F x₀ y₀} hF hx₀ hsupp {S'} hSp d => P.reg_test_R k hF hx₀ hsupp hSp d)
    hε j M hM hS c

/-! ### 6. DI Exceptional Fallback (`weightedExceptionalCost ≤ C * (1 + Y * J / N) * coeffSq`) -/

/-- Deshouillers–Iwaniec exceptional large-sieve fallback bound on `freqBox S J` for ANY
level `N ≥ 1`, `ε ≠ 0`, and weight `Y ≥ 1` (using `scs_small_q_bound` at height `small / Y`). -/
theorem scs_di_exceptional_fallback_le :
    ∃ C_exc_di : ℝ, 0 < C_exc_di ∧
      ∀ (N : ℕ) [NeZero N] (ε : ℤ), ε ≠ 0 → ∀ (Y : ℝ), 1 ≤ Y →
        ∀ {S : Finset ℕ} {J : ℝ}, freqBox S J → ∀ c : ℕ → ℂ,
          Bfi47Spec.Weighted.weightedExceptionalCost N ε Y S c ≤
            C_exc_di * (1 + Y * J / (N : ℝ)) * coeffSq S c := by
  have hsm := R15Spec.small_pos
  have hem := exceptionalMinimum_pos
  let C_p : ℝ := 17 * (1 + 20001 * (4 * Real.pi * Real.exp 8 / R15Spec.small))
  let C_exc_di : ℝ := (exceptionalMinimum ^ 2)⁻¹ * C_p
  have hCp_pos : 0 < C_p := by dsimp only [C_p]; positivity
  refine ⟨C_exc_di, by dsimp only [C_exc_di]; positivity,
    fun N _ ε hε Y hY S J hbox c => ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hJ_pos : 0 < J := by linarith [hbox.1]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let d_l : ℝ := R15Spec.small / Y
  have hdl_pos : 0 < d_l := div_pos hsm hY_pos
  obtain ⟨ha, hab, _⟩ := R15Gram.heights hdl_pos hJ_pos
  have hba : highHeight d_l J ≤ (10000 : ℕ) ^ 2 * lowHeight d_l J := by
    have hexp16 : Real.exp 16 ≤ 3 ^ 16 := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 16
    have hratio : highHeight d_l J / lowHeight d_l J = 2 * Real.exp 16 := by
      unfold highHeight lowHeight
      rw [show (16 : ℝ) = 8 - (-8) by norm_num, Real.exp_sub]
      field_simp [hdl_pos.ne', hJ_pos.ne', Real.pi_pos.ne']; ring
    rw [← div_le_iff₀ ha, hratio]
    have h316 : (2 : ℝ) * 3 ^ 16 ≤ ((10000 : ℕ) : ℝ) ^ 2 := by norm_num
    linarith
  have hsc := R15Gram.profile_scaled 0 hdl_pos hbox
  have hcont := (R15Spec.profile_smooth 0 hdl_pos).continuous
  have hdiag := R15Gram.profile_diagonal hε 0 hdl_pos hbox c
  have hcost_eq := scs_cost_eq_signed N ε ha hcont hsc c
  have hcost_nn : 0 ≤ R15Spec.cost N ε (R15Spec.profile 0 d_l) S c := by
    unfold R15Spec.cost; exact integral_nonneg fun _ => sq_nonneg _
  have hdiag_nn : 0 ≤ ∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile 0 d_l) S c z‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hnorm : R15Spec.cost N ε (R15Spec.profile 0 d_l) S c ≤
      (∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile 0 d_l) S c z‖ ^ 2) +
      ∑ q ∈ moduli N (lowHeight d_l J),
        ‖∑ u : (ZMod q.val)ˣ, ∫ y in Icc (lowHeight d_l J) (highHeight d_l J),
          (((y ^ 2)⁻¹ : ℝ) : ℂ) *
            ∫ x, signedKernel (R15Gram.packet ε (R15Spec.profile 0 d_l) S c) q.val u y x‖ := by
    have h1 := congrArg norm hcost_eq
    rw [Complex.norm_real, Real.norm_of_nonneg hcost_nn] at h1
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hdiag_nn]
    exact add_le_add le_rfl (norm_sum_le _ _)
  have hoff : (∑ q ∈ moduli N (lowHeight d_l J),
        ‖∑ u : (ZMod q.val)ˣ, ∫ y in Icc (lowHeight d_l J) (highHeight d_l J),
          (((y ^ 2)⁻¹ : ℝ) : ℂ) *
            ∫ x, signedKernel (R15Gram.packet ε (R15Spec.profile 0 d_l) S c) q.val u y x‖) ≤
      ((moduli N (lowHeight d_l J)).card : ℝ) *
        (20001 * ∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile 0 d_l) S c z‖ ^ 2) := by
    calc _ ≤ ∑ _q ∈ moduli N (lowHeight d_l J),
          (20001 * ∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile 0 d_l) S c z‖ ^ 2) := by
          refine Finset.sum_le_sum fun q _ => ?_
          haveI : NeZero q.val := ⟨q.property.1.ne'⟩
          have hq := scs_small_q_bound 10000 ha (by simpa using hba)
            (packet_continuous ε hcont S c) (packet_periodic ε _ S c)
            (packet_supported ε hsc c) q.val
          exact hq.trans_eq (by push_cast; norm_num)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((moduli N (lowHeight d_l J)).card : ℝ) ≤
      (4 * Real.pi * Real.exp 8 / R15Spec.small) * (Y * J / (N : ℝ)) := by
    refine (card_moduli_le N ha).trans_eq ?_
    unfold lowHeight; dsimp only [d_l]; rw [Real.exp_neg]
    field_simp [hsm.ne', hY_pos.ne', hJ_pos.ne', hN_pos.ne', Real.pi_pos.ne', (Real.exp_pos 8).ne']
  have hcost_bd : R15Spec.cost N ε (R15Spec.profile 0 d_l) S c ≤
      C_p * (1 + Y * J / (N : ℝ)) * coeffSq S c := by
    calc R15Spec.cost N ε (R15Spec.profile 0 d_l) S c
        ≤ (1 + 20001 * ((moduli N (lowHeight d_l J)).card : ℝ)) *
            ∫ z in R13Mass.cuspStrip, ‖R15Gram.packet ε (R15Spec.profile 0 d_l) S c z‖ ^ 2 := by
          linarith
      _ ≤ (1 + 20001 * ((4 * Real.pi * Real.exp 8 / R15Spec.small) * (Y * J / (N : ℝ)))) * (17 * coeffSq S c) :=
          mul_le_mul (by linarith) hdiag hdiag_nn (by positivity)
      _ ≤ C_p * (1 + Y * J / (N : ℝ)) * coeffSq S c := by
          have hc_nn := coeffSq_nonneg S c
          have hYJN_nn : 0 ≤ Y * J / (N : ℝ) := by positivity
          have hpos_coef : 0 ≤ 20001 * (4 * Real.pi * Real.exp 8 / R15Spec.small) := by positivity
          have hcoef : (1 + 20001 * ((4 * Real.pi * Real.exp 8 / R15Spec.small) * (Y * J / (N : ℝ)))) * 17 ≤
              C_p * (1 + Y * J / (N : ℝ)) := by
            dsimp only [C_p]; nlinarith
          nlinarith
  unfold Bfi47Spec.Weighted.weightedExceptionalCost
  exact (mul_le_mul_of_nonneg_left hcost_bd (by positivity)).trans_eq (by dsimp only [C_exc_di]; ring)

/-- Dyadic-box (`S ⊆ Icc M (2 * M)`) DI exceptional fallback bound on `P.μ_exc 0` for `ScsAnyRes`. -/
theorem scs_di_exceptional_fallback_any_le :
    ∃ C_exc_di : ℝ, 0 < C_exc_di ∧
      ∀ {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A : ℝ} (P : ScsAnyRes r s ε A),
        ε ≠ 0 → ∀ (Y : ℝ), 1 ≤ Y → ∀ (M : ℕ), 1 ≤ M →
        ∀ {S : Finset ℕ}, S ⊆ Finset.Icc M (2 * M) → ∀ c : ℕ → ℂ,
          let _ := P.mΩ
          (∫ i, Y ^ (2 * P.a i) * ‖packet P.B' S c 0 i‖ ^ 2 ∂P.μ_exc 0) ≤
            C_exc_di * (1 + Y * (M : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq S c := by
  obtain ⟨C0, hC0_pos, hC0⟩ := scs_di_exceptional_fallback_le
  refine ⟨2 * C0, by positivity, fun {r s} _ {ε A} P hε Y hY M hM S hS c => ?_⟩
  letI : MeasurableSpace P.Ω := P.mΩ
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hY_pos : 0 < Y := by linarith
  have hN_pos : (0 : ℝ) < ((r * s : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos (r * s))
  set S_a : Finset ℕ := S.filter (fun n => n < 2 * M)
  set S_b : Finset ℕ := S.filter (fun n => ¬ n < 2 * M)
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => hM.trans (Finset.mem_Icc.mp (hS hn)).1
  have hSa_pos : ∀ n ∈ S_a, 0 < n := fun n hn => hS_pos n (Finset.mem_filter.mp hn).1
  have hSb_pos : ∀ n ∈ S_b, 0 < n := fun n hn => hS_pos n (Finset.mem_filter.mp hn).1
  have hSa_box : freqBox S_a ((M : ℝ) - 1 / 2) := by
    refine ⟨by linarith, fun n hn => ?_⟩
    obtain ⟨hnS, hlt⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, _⟩ := Finset.mem_Icc.mp (hS hnS)
    have h1' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    have h2' : (n : ℝ) ≤ 2 * (M : ℝ) - 1 := by
      have : n ≤ 2 * M - 1 := by omega
      have hcast : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [← hcast]; exact_mod_cast this
    exact ⟨by linarith, by linarith⟩
  have hSb_box : freqBox S_b (M : ℝ) := by
    refine ⟨by linarith, fun n hn => ?_⟩
    obtain ⟨hnS, hge⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, h2⟩ := Finset.mem_Icc.mp (hS hnS)
    have heq : n = 2 * M := by omega
    rw [heq]; push_cast; constructor <;> linarith
  have hsq_split : ∀ i : P.Ω, Y ^ (2 * P.a i) * ‖packet P.B' S c 0 i‖ ^ 2 ≤
      2 * (Y ^ (2 * P.a i) * ‖packet P.B' S_a c 0 i‖ ^ 2) +
      2 * (Y ^ (2 * P.a i) * ‖packet P.B' S_b c 0 i‖ ^ 2) := fun i => by
    have hpk : packet P.B' S c 0 i = packet P.B' S_a c 0 i + packet P.B' S_b c 0 i := by
      unfold BilateralLocal.packet; rw [← Finset.sum_filter_add_sum_filter_not S (fun n => n < 2 * M)]
    rw [hpk]
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (packet P.B' S_a c 0 i) (packet P.B' S_b c 0 i)) 2
    have h2 : (‖packet P.B' S_a c 0 i‖ + ‖packet P.B' S_b c 0 i‖) ^ 2 ≤
        2 * ‖packet P.B' S_a c 0 i‖ ^ 2 + 2 * ‖packet P.B' S_b c 0 i‖ ^ 2 := by
      nlinarith [sq_nonneg (‖packet P.B' S_a c 0 i‖ - ‖packet P.B' S_b c 0 i‖)]
    have hY_nn : 0 ≤ Y ^ (2 * P.a i) := Real.rpow_nonneg hY_pos.le _
    nlinarith [mul_le_mul_of_nonneg_left (htri.trans h2) hY_nn]
  have heS := (P.exc_bound_R hY hS_pos c).1
  have hea := P.exc_bound_R hY hSa_pos c
  have heb := P.exc_bound_R hY hSb_pos c
  have hint_le : (∫ i, Y ^ (2 * P.a i) * ‖packet P.B' S c 0 i‖ ^ 2 ∂P.μ_exc 0) ≤
      2 * (∫ i, Y ^ (2 * P.a i) * ‖packet P.B' S_a c 0 i‖ ^ 2 ∂P.μ_exc 0) +
      2 * (∫ i, Y ^ (2 * P.a i) * ‖packet P.B' S_b c 0 i‖ ^ 2 ∂P.μ_exc 0) := by
    calc _ ≤ ∫ i, (2 * (Y ^ (2 * P.a i) * ‖packet P.B' S_a c 0 i‖ ^ 2) +
              2 * (Y ^ (2 * P.a i) * ‖packet P.B' S_b c 0 i‖ ^ 2)) ∂P.μ_exc 0 :=
          integral_mono heS ((hea.1.const_mul 2).add (heb.1.const_mul 2)) hsq_split
      _ = _ := by rw [integral_add (hea.1.const_mul 2) (heb.1.const_mul 2),
          integral_const_mul, integral_const_mul]
  have hconj : ∀ S' : Finset ℕ, coeffSq S' (fun n => conj (c n)) = coeffSq S' c := fun S' => by
    unfold coeffSq; refine Finset.sum_congr rfl fun n _ => by rw [Complex.norm_conj]
  have ha_bd : (∫ i, Y ^ (2 * P.a i) * ‖packet P.B' S_a c 0 i‖ ^ 2 ∂P.μ_exc 0) ≤
      C0 * (1 + Y * (M : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq S_a c := by
    have h1 := hea.2.trans (hC0 (r * s) ε hε Y hY hSa_box (fun n => conj (c n)))
    rw [hconj] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0_pos.le) (coeffSq_nonneg S_a c))
    gcongr; linarith
  have hb_bd : (∫ i, Y ^ (2 * P.a i) * ‖packet P.B' S_b c 0 i‖ ^ 2 ∂P.μ_exc 0) ≤
      C0 * (1 + Y * (M : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq S_b c := by
    have h1 := heb.2.trans (hC0 (r * s) ε hε Y hY hSb_box (fun n => conj (c n)))
    rw [hconj] at h1; exact h1
  have hcsq_add : coeffSq S_a c + coeffSq S_b c = coeffSq S c := by
    unfold coeffSq; exact Finset.sum_filter_add_sum_filter_not S (fun n => n < 2 * M) _
  calc (∫ i, Y ^ (2 * P.a i) * ‖packet P.B' S c 0 i‖ ^ 2 ∂P.μ_exc 0)
      ≤ 2 * (C0 * (1 + Y * (M : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq S_a c) +
        2 * (C0 * (1 + Y * (M : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq S_b c) :=
        hint_le.trans (add_le_add (mul_le_mul_of_nonneg_left ha_bd (by norm_num))
          (mul_le_mul_of_nonneg_left hb_bd (by norm_num)))
    _ = 2 * C0 * (1 + Y * (M : ℝ) / ((r * s : ℕ) : ℝ)) * coeffSq S c := by
        rw [← hcsq_add]; ring

/-! ### 7. Holomorphic `weightSet j` large sieve bound via `periodize_mass` -/

/-- Universal holomorphic `weightSet j` bound on any dyadic box `S ⊆ Icc M (2 * M)` at any level `N ≥ 1`:
`∑ k ∈ weightSet j, holCost N k S (conj ∘ c) ≤ C_hol * (2^(2j))^3 * (1 + M / N) * coeffSq S c`. -/
theorem scs_hol_cost_sum_le :
    ∃ C_hol : ℝ, 0 < C_hol ∧
      ∀ (N j M : ℕ) [NeZero N], 1 ≤ M →
        ∀ {S : Finset ℕ}, S ⊆ Finset.Icc M (2 * M) → ∀ c : ℕ → ℂ,
          (∑ k ∈ weightSet j, R15Spec.holCost N k S (fun n => conj (c n))) ≤
            C_hol * ((2 : ℝ) ^ (2 * j)) ^ 3 * (1 + (M : ℝ) / (N : ℝ)) * coeffSq S c := by
  let C_hol : ℝ := 4 * (128 : ℝ) ^ 2 * (2 + 16 * Real.pi * Real.exp 8) * 17
  refine ⟨C_hol, by dsimp only [C_hol]; positivity, fun N j M _ hM S hS c => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hT_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * j) := by positivity
  have hconj : coeffSq S (fun n => conj (c n)) = coeffSq S c := by
    unfold coeffSq; refine Finset.sum_congr rfl fun n _ => by rw [Complex.norm_conj]
  have hterm : ∀ k ∈ weightSet j,
      R15Spec.holCost N k S (fun n => conj (c n)) ≤
        (128 * (2 : ℝ) ^ (2 * j)) ^ 2 * (2 + 16 * Real.pi * Real.exp 8) * 17 *
          (1 + (M : ℝ) / (N : ℝ)) * coeffSq S c := fun k hk => by
    unfold weightSet at hk
    obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
    have hk_ge2 : 2 ≤ k := by have : 1 ≤ 2 ^ (2 * j) := Nat.one_le_pow _ _ (by norm_num); omega
    have hk_le : (k : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * j) := by
      have : k ≤ 4 * 2 ^ (2 * j) := by omega
      exact_mod_cast this
    set d : ℝ := (k : ℝ) / 2
    have hd_ge1 : 1 ≤ d := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
      dsimp only [d]; linarith
    have hd_pos : 0 < d := by linarith
    set a : ℝ := d * Real.exp (-8) / (4 * Real.pi * (M : ℝ))
    set b : ℝ := d * Real.exp 8 / (2 * Real.pi * (M : ℝ))
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have hba_eq : b / a = 2 * Real.exp 16 := by
      dsimp only [a, b]; rw [Real.exp_neg]
      have he16 : Real.exp 8 * Real.exp 8 = Real.exp 16 := by rw [← Real.exp_add]; norm_num
      field_simp [hd_pos.ne', hM_pos.ne', Real.pi_pos.ne', (Real.exp_pos 8).ne']
      linarith [he16]
    have hab : a ≤ b := by
      rw [← one_le_div ha_pos, hba_eq]
      have : (1 : ℝ) ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
      linarith
    have hlog_le : Real.log (b / a) ≤ 17 := by
      rw [hba_eq, Real.log_mul (by norm_num) (Real.exp_pos 16).ne', Real.log_exp]
      linarith [Real.log_two_lt_d9]
    have hsc : R15Gram.ScaledSupport (R15Spec.profile 0 d) S a b := by
      intro n hn y hy
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp (hS hn)
      have hn1' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hn2' : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn2
      unfold scaledPoincareProfile
      suffices hz : R15Spec.profile 0 d (2 * Real.pi * (n : ℝ) * y) = 0 by rw [hz, mul_zero]
      refine R15Spec.profile_support 0 hd_pos _ fun hmem => hy ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      constructor
      · dsimp only [a]; rw [div_le_iff₀ (by positivity)]
        have hy_nn : 0 ≤ y := by
          by_contra hlt; push Not at hlt
          have : 2 * Real.pi * (n : ℝ) * y < 0 := mul_neg_of_pos_of_neg (by positivity) hlt
          linarith [hmem.1, show 0 < d * Real.exp (-8) by positivity]
        have h1 : 2 * Real.pi * (n : ℝ) * y ≤ 4 * Real.pi * (M : ℝ) * y := by
          have h2 : 2 * Real.pi * (n : ℝ) ≤ 2 * Real.pi * (2 * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hn2' (by positivity)
          have h3 := mul_le_mul_of_nonneg_right h2 hy_nn
          linarith
        linarith [hmem.1]
      · dsimp only [b]; rw [le_div_iff₀ (by positivity)]
        have hy_nn : 0 ≤ y := by
          by_contra hlt; push Not at hlt
          have : 2 * Real.pi * (n : ℝ) * y < 0 := mul_neg_of_pos_of_neg (by positivity) hlt
          linarith [hmem.1, show 0 < d * Real.exp (-8) by positivity]
        have h1 : 2 * Real.pi * (M : ℝ) * y ≤ 2 * Real.pi * (n : ℝ) * y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn1' (by positivity)) hy_nn
        linarith [hmem.2]
    have hpos := Bfi47Spec.Watt.positiveCost_le_periodize (N := N) one_ne_zero ha_pos hab
      (R15Spec.profile_smooth 0 hd_pos).continuous hsc (R15Gram.profile_bound 0 d) (fun n => conj (c n))
    rw [hconj] at hpos
    have h4Na : 4 / ((N : ℝ) * a) ≤ 16 * Real.pi * Real.exp 8 * ((M : ℝ) / (N : ℝ)) := by
      have heq : 4 / ((N : ℝ) * a) = (16 * Real.pi * Real.exp 8 / d) * ((M : ℝ) / (N : ℝ)) := by
        dsimp only [a]; rw [Real.exp_neg]
        field_simp [hN_pos.ne', hd_pos.ne', hM_pos.ne', Real.pi_pos.ne', (Real.exp_pos 8).ne']; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hd_ge1) (by positivity)
    have hbr : 2 + 4 / ((N : ℝ) * a) ≤ (2 + 16 * Real.pi * Real.exp 8) * (1 + (M : ℝ) / (N : ℝ)) := by
      have hMN : 0 ≤ (M : ℝ) / (N : ℝ) := by positivity
      have hc1 : 0 ≤ 16 * Real.pi * Real.exp 8 := by positivity
      nlinarith
    have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha_pos).mpr hab)
    have hpos2 : R15Spec.positiveCost N 1 (R15Spec.profile 0 d) S (fun n => conj (c n)) ≤
        (2 + 16 * Real.pi * Real.exp 8) * 17 * (1 + (M : ℝ) / (N : ℝ)) * coeffSq S c := by
      calc _ ≤ (2 + 4 / ((N : ℝ) * a)) * Real.log (b / a) * coeffSq S c := hpos
        _ ≤ ((2 + 16 * Real.pi * Real.exp 8) * (1 + (M : ℝ) / (N : ℝ))) * 17 * coeffSq S c :=
            mul_le_mul_of_nonneg_right (mul_le_mul hbr hlog_le hlog_nn (by positivity)) (coeffSq_nonneg S c)
        _ = _ := by ring
    unfold R15Spec.holCost R15Spec.holProfile
    have h32k : (32 * (k : ℝ)) ^ 2 ≤ (128 * (2 : ℝ) ^ (2 * j)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hnn : 0 ≤ R15Spec.positiveCost N 1 (R15Spec.profile 0 d) S (fun n => conj (c n)) :=
      integral_nonneg fun _ => sq_nonneg _
    exact (mul_le_mul h32k hpos2 hnn (by positivity)).trans_eq (by ring)
  have hcard : ((weightSet j).card : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * j) := by
    have h1 : (weightSet j).card ≤ 4 * 2 ^ (2 * j) := by
      unfold weightSet; rw [Nat.card_Ico]; omega
    exact_mod_cast h1
  calc (∑ k ∈ weightSet j, R15Spec.holCost N k S (fun n => conj (c n)))
      ≤ ((weightSet j).card : ℝ) * ((128 * (2 : ℝ) ^ (2 * j)) ^ 2 *
          (2 + 16 * Real.pi * Real.exp 8) * 17 * (1 + (M : ℝ) / (N : ℝ)) * coeffSq S c) :=
        (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (4 * (2 : ℝ) ^ (2 * j)) * ((128 * (2 : ℝ) ^ (2 * j)) ^ 2 *
          (2 + 16 * Real.pi * Real.exp 8) * 17 * (1 + (M : ℝ) / (N : ℝ)) * coeffSq S c) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) (coeffSq_nonneg S c))
    _ = C_hol * ((2 : ℝ) ^ (2 * j)) ^ 3 * (1 + (M : ℝ) / (N : ℝ)) * coeffSq S c := by
        dsimp only [C_hol]; ring

end Bfi47Scs
