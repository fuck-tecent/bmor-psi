import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.SparseBilinearGen

/-!
Layer 4 (Part 5c): Generalization of `bilDiff_sieve_pairs_level_kb` to arbitrary integer
`scale ≥ 1` (`N₀ ≤ 16 * scale * B * U₀`, `B ≤ K_B * U₀`, `Pairs ⊆ [U₀, 4 U₀]²` coprime,
level `g_tot * u * v`, `Q_lev = g_tot * U₀²`), carrying `(scale : ℝ) ^ 2` and `K_B ^ 2` on the RHS.

Core scale-reduction, small-`N₀`, packet/costAt, and cases A/B/C1 lemmas for `SparseBilinearGenScale`.
-/

noncomputable section

namespace PascadiTwf.Bilinear

open Finset Filter MeasureTheory Set FourierTransform Real
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology

open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open PascadiTwf.Exc
open PascadiTwf.Sparse

/-! ### 1. Scale reduction for `bilDiffCoeff`, diagonal bound, and small-`N₀` (`N₀ < scale`) bound -/

theorem bilDiffCoeff_scale_eq_zero_of_not_dvd {χ W₁ W₂ : ℝ → ℂ} {B N₀ α β : ℝ}
    {scale u v n : ℕ} (hndvd : ¬ scale ∣ n) :
    bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v n = 0 := by
  unfold bilDiffCoeff
  have hsum :
      (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        if scale * u * h₁ = n + scale * v * h₂ then
          W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              ((α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) : ℝ) : ℂ))
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun h₂ _ => ?_
    refine ite_eq_right fun heq => hndvd ?_
    have hsub : n = scale * (u * h₁ - v * h₂) := by
      have hmul : scale * (u * h₁) = n + scale * (v * h₂) := by
        calc scale * (u * h₁) = scale * u * h₁ := (mul_assoc _ _ _).symm
          _ = n + scale * v * h₂ := heq
          _ = n + scale * (v * h₂) := by rw [mul_assoc]
      rw [Nat.mul_sub_left_distrib]
      omega
    exact ⟨u * h₁ - v * h₂, hsub⟩
  rw [hsum, mul_zero]

theorem bilDiffCoeff_scale_mul {χ W₁ W₂ : ℝ → ℂ} {B N₀ α β : ℝ}
    {scale u v m : ℕ} (hscale : 1 ≤ scale) :
    bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v (scale * m) =
      bilDiffCoeff χ W₁ W₂ B (N₀ / (scale : ℝ)) α β 1 u v m := by
  have hscpos : 0 < scale := Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hscR : (scale : ℝ) ≠ 0 := (Nat.cast_pos.mpr hscpos).ne'
  unfold bilDiffCoeff
  have harg : ((scale * m : ℕ) : ℝ) / N₀ = (m : ℝ) / (N₀ / (scale : ℝ)) := by
    push_cast; field_simp [hscR]
  rw [harg]
  congr 1
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
  have hiff : scale * u * h₁ = scale * m + scale * v * h₂ ↔ 1 * u * h₁ = m + 1 * v * h₂ := by
    rw [one_mul, one_mul, show scale * u * h₁ = scale * (u * h₁) by ring,
      show scale * m + scale * v * h₂ = scale * (m + v * h₂) by ring]
    exact mul_right_inj' hscpos.ne'
  by_cases h : scale * u * h₁ = scale * m + scale * v * h₂
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

theorem sum_Icc_scale_reindex {M : Type*} [AddCommMonoid M]
    {scale : ℕ} {N₀ : ℝ} {f : ℕ → M}
    (hscale : 1 ≤ scale) (hN : 0 ≤ N₀) (hzero : ∀ n, ¬ scale ∣ n → f n = 0) :
    (∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, f n) =
      ∑ m ∈ Finset.Icc 1 ⌊2 * (N₀ / (scale : ℝ))⌋₊, f (scale * m) := by
  have hscpos : 0 < scale := Nat.lt_of_lt_of_le Nat.zero_lt_one hscale
  have hscR_pos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscpos
  have hfilt :
      (∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, f n) =
        ∑ n ∈ (Finset.Icc 1 ⌊2 * N₀⌋₊).filter (fun n => scale ∣ n), f n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    exact hzero n fun hdvd => hnot (Finset.mem_filter.mpr ⟨hn, hdvd⟩)
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun m _ => scale * m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    have hmi := Finset.mem_Icc.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hscpos hmi.1, Nat.le_floor ?_⟩, dvd_mul_right _ _⟩
    have h1 : (m : ℝ) ≤ 2 * (N₀ / (scale : ℝ)) := (Nat.le_floor_iff (by positivity)).mp hmi.2
    have h2 := mul_le_mul_of_nonneg_left h1 hscR_pos.le
    have h3 : (scale : ℝ) * (2 * (N₀ / (scale : ℝ))) = 2 * N₀ := by field_simp [hscR_pos.ne']
    push_cast; linarith
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hscpos hab
  · intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hni := Finset.mem_Icc.mp hnf.1
    refine ⟨n / scale, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hni.1 hnf.2) hscpos, Nat.le_floor ?_⟩,
      Nat.mul_div_cancel' hnf.2⟩
    have h1 : (n : ℝ) ≤ 2 * N₀ := (Nat.le_floor_iff (by linarith)).mp hni.2
    have h2 : ((n / scale : ℕ) : ℝ) * (scale : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel hnf.2
    rw [show 2 * (N₀ / (scale : ℝ)) = 2 * N₀ / (scale : ℝ) by ring, le_div_iff₀ hscR_pos]
    linarith

theorem bilDiff_diag_pairs_kb_scale_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw K_B α β : ℝ}
    {U₀ scale : ℕ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hB1 : 1 ≤ B) (hKB : 1 ≤ K_B) (hB2 : B ≤ K_B * (U₀ : ℝ))
    (hNsc : (scale : ℝ) ≤ N₀) (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw)
    (hχ_bd : ∀ t, ‖χ t‖ ≤ Kχ)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_bd : ∀ x, ‖W₁ x‖ ≤ Kw)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_bd : ∀ x, ‖W₂ x‖ ≤ Kw)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2) :
    (∑ p ∈ Pairs, coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)) ≤
      ((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
        (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := by
  have hscpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale)
  have hN'1 : 1 ≤ N₀ / (scale : ℝ) := (one_le_div hscpos).mpr hNsc
  have heq :
      (∑ p ∈ Pairs, coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)) =
      ∑ p ∈ Pairs, coeffSq (Finset.Icc 1 ⌊2 * (N₀ / (scale : ℝ))⌋₊)
        (bilDiffCoeff χ W₁ W₂ B (N₀ / (scale : ℝ)) α β 1 p.1 p.2) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold coeffSq
    rw [sum_Icc_scale_reindex hscale (by linarith) fun n hnd => by
      rw [bilDiffCoeff_scale_eq_zero_of_not_dvd hnd, norm_zero, zero_pow (by decide)]]
    exact Finset.sum_congr rfl fun m _ => by rw [bilDiffCoeff_scale_mul hscale]
  rw [heq]
  have hbd := bilDiff_diag_pairs_kb_le (α := α) (β := β) hU₀ hB1 hKB hB2 hN'1 hKχ hKw
    hχ_bd hW₁_supp hW₁_bd hW₂_supp hW₂_bd Pairs hPairs
  refine hbd.trans_eq ?_
  have hdiv : N₀ / (scale : ℝ) / (B * (U₀ : ℝ)) = N₀ / ((scale : ℝ) * B * (U₀ : ℝ)) := by
    rw [div_div, mul_assoc]
  rw [hdiv]

private theorem packet_point_add_int_scale (ε : ℤ) (F : ℝ → ℂ) (S : Finset ℕ) (c : ℕ → ℂ)
    (z y : ℝ) (k : ℤ) (hy : 0 < y) :
    R15Gram.packet ε F S c (R15Gram.point (z + (k : ℝ)) y) =
      R15Gram.packet ε F S c (R15Gram.point z y) := by
  rw [R15Gram.packet_point _ _ _ _ _ hy, R15Gram.packet_point _ _ _ _ _ hy]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1; unfold cuspPhase
  have hexp :
      2 * ↑Real.pi * Complex.I * ↑(ε * (n : ℤ)) * ↑(z + (k : ℝ)) =
        2 * ↑Real.pi * Complex.I * ↑(ε * (n : ℤ)) * (z : ℂ) +
          ((ε * (n : ℤ) * k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem costAt_singleton_le {q : ℕ} [NeZero q] {ε : ℤ} {U d N₀ : ℝ} {n₀ : ℕ}
    {S : Finset ℕ} {c_fn : ℕ → ℂ}
    (hN : 0 < N₀) (hd : 0 < d) (hsupp : ∀ n ∈ S, n ≠ n₀ → c_fn n = 0)
    (hband : R15Gram.packet ε (R15Spec.profile U d) S c_fn =
      R15Gram.packet ε (R15Spec.profile U d) (R15.leftBand N₀) c_fn) :
    R15.costAt (R15Gram.packet ε (R15Spec.profile U d) S c_fn)
      (R15Gram.packet ε (R15Spec.profile U d) S c_fn)
      (lowHeight d N₀) (2 * highHeight d N₀) q ≤
      36 * heightK ^ 3 * ‖c_fn n₀‖ ^ 2 := by
  have hK1 := one_le_heightK
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  set a := lowHeight d N₀
  set b := 2 * highHeight d N₀
  set s := R15Gram.packet ε (R15Spec.profile U d) S c_fn
  obtain ⟨ha, hab, hlog_le⟩ := R15.broad_heights hd hN
  have hba : b ≤ heightK ^ 2 * a := two_highHeight_le_heightK_sq hd hN
  have hs_cont : Continuous s := R15Gram.packet_continuous ε (R15Spec.profile_smooth U hd).continuous _ _
  have hs_supp : R15Gram.Supported s a b :=
    hband ▸ R15Gram.packet_supported ε
      (R15.broad_scaled U hd hN fun _ hm => (R15.mem_leftBand hN).mp hm) _
  have hs_pt (z y : ℝ) (hy : 0 < y) : ‖s (R15Gram.point z y)‖ ≤ Real.sqrt y * ‖c_fn n₀‖ := by
    unfold s; rw [R15Gram.packet_point _ _ _ _ _ hy]
    by_cases hn₀ : n₀ ∈ S
    · rw [Finset.sum_eq_single n₀ (fun n hn hne => by rw [hsupp n hn hne, zero_mul, zero_mul])
        (fun h => absurd hn₀ h)]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg y)]
      have hcp : ‖cuspPhase (ε * (n₀ : ℤ)) z‖ = 1 := by
        unfold cuspPhase
        have hre : (2 * ↑Real.pi * Complex.I * ↑(ε * (n₀ : ℤ)) * (z : ℂ)).re = 0 := by
          simp [Complex.mul_re]
        rw [Complex.norm_exp, hre, Real.exp_zero]
      rw [hcp, mul_one]
      have hpr := R15Gram.profile_bound U d (2 * Real.pi * (n₀ : ℝ) * y)
      calc ‖c_fn n₀‖ * (Real.sqrt y * ‖R15Spec.profile U d (2 * Real.pi * (n₀ : ℝ) * y)‖)
          ≤ ‖c_fn n₀‖ * (Real.sqrt y * 1) := by gcongr
        _ = Real.sqrt y * ‖c_fn n₀‖ := by ring
    · rw [Finset.sum_eq_zero fun n hn => by rw [hsupp n hn (fun heq => hn₀ (heq ▸ hn)), zero_mul, zero_mul],
        norm_zero]
      positivity
  have hx_int (w : (ZMod q)ˣ) (y : ℝ) (hy : y ∈ Set.Icc a b) :
      (∫ x, R15Gram.mixedKernel s s q w y x) ≤ y * heightK * ‖c_fn n₀‖ ^ 2 * (2 * heightK / (q : ℝ)) := by
    have hypos : 0 < y := ha.trans_le hy.1
    set Lx : ℝ := heightK / (q : ℝ)
    let Mval : ℝ := y * heightK * ‖c_fn n₀‖ ^ 2
    have hMval_nn : 0 ≤ Mval := by unfold Mval; positivity
    let maj (x : ℝ) : ℝ := (Set.Icc (-Lx) Lx).indicator (fun _ => Mval) x
    have hint_k := R15Gram.mixed_integrable ha hs_cont hs_cont hs_supp hs_supp w hypos
    have hint_maj : Integrable maj :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hmono : (∫ x, R15Gram.mixedKernel s s q w y x) ≤ ∫ x, maj x := by
      refine integral_mono hint_k hint_maj fun x => ?_
      by_cases hpos : 0 < R15Gram.mixedKernel s s q w y x
      · set Δ := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
        have hΔpos : 0 < Δ := by unfold Δ; positivity
        have hyΔ : y / Δ ∈ Set.Icc a b := by
          by_contra hne
          have h0 := hs_supp (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))
            (by rw [R15Gram.point_im _ (div_pos hypos hΔpos)]; exact hne)
          change 0 < ‖s _‖ * ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ at hpos
          simp [h0] at hpos
        have hret := R15.return_of_band ha hqpos hK1 hba hy hyΔ
        have hx1 : |x| ≤ Lx := by
          have h1 := hret.hx; rw [abs_mul, abs_of_pos hqpos] at h1; exact (le_div_iff₀' hqpos).mpr h1
        have hΔ_inv : Δ⁻¹ ≤ heightK ^ 2 := by
          have h1 : y / Δ ≤ heightK ^ 2 * y :=
            hyΔ.2.trans (hba.trans (mul_le_mul_of_nonneg_left hy.1 (sq_nonneg heightK)))
          rw [div_eq_mul_inv] at h1
          exact le_of_mul_le_mul_left (show y * Δ⁻¹ ≤ y * heightK ^ 2 by linarith) hypos
        have hsqrt_prod : Real.sqrt y * Real.sqrt (y / Δ) ≤ y * heightK := by
          rw [Real.sqrt_div hypos.le, mul_div_assoc', ← sq (Real.sqrt y), Real.sq_sqrt hypos.le, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ hypos.le
          rw [← Real.sqrt_inv]
          exact (Real.sqrt_le_sqrt hΔ_inv).trans_eq (Real.sqrt_sq (by linarith))
        unfold maj; rw [Set.indicator_of_mem (abs_le.mp hx1)]
        change ‖s (R15Gram.point (x - R15Gram.shift q w) y)‖ *
            ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ ≤ Mval
        have hb1 := hs_pt (x - R15Gram.shift q w) y hypos
        have hb2 := hs_pt (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ) (div_pos hypos hΔpos)
        calc
          _ ≤ (Real.sqrt y * ‖c_fn n₀‖) * (Real.sqrt (y / Δ) * ‖c_fn n₀‖) :=
            mul_le_mul hb1 hb2 (norm_nonneg _) ((norm_nonneg _).trans hb1)
          _ = (Real.sqrt y * Real.sqrt (y / Δ)) * ‖c_fn n₀‖ ^ 2 := by ring
          _ ≤ (y * heightK) * ‖c_fn n₀‖ ^ 2 := mul_le_mul_of_nonneg_right hsqrt_prod (sq_nonneg _)
          _ = Mval := by unfold Mval; ring
      · exact (le_of_not_gt hpos).trans (Set.indicator_nonneg (fun _ _ => hMval_nn) x)
    refine hmono.trans ?_
    have hLx_nn : 0 ≤ Lx := by unfold Lx; positivity
    unfold maj
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    unfold Mval Lx; ring_nf; exact le_rfl
  have hy_int (w : (ZMod q)ˣ) :
      (∫ y in Set.Icc a b, (y ^ 2)⁻¹ * ∫ x, R15Gram.mixedKernel s s q w y x) ≤
        36 * heightK ^ 3 * ‖c_fn n₀‖ ^ 2 * (q : ℝ)⁻¹ := by
    have hf := R15Gram.mixed_orbital_integrable ha hs_cont hs_cont hs_supp hs_supp w
    set Cw : ℝ := heightK * ‖c_fn n₀‖ ^ 2 * (2 * heightK / (q : ℝ))
    have hcont_inv : ContinuousOn (fun y : ℝ => y⁻¹) (Set.Icc a b) :=
      continuousOn_inv₀.mono fun y hy => (ha.trans_le hy.1).ne'
    have hint_inv : IntegrableOn (fun y : ℝ => Cw * y⁻¹) (Set.Icc a b) :=
      (continuousOn_const.mul hcont_inv).integrableOn_Icc
    have hmono_y :
        (∫ y in Set.Icc a b, (y ^ 2)⁻¹ * ∫ x, R15Gram.mixedKernel s s q w y x) ≤
          ∫ y in Set.Icc a b, Cw * y⁻¹ := by
      refine integral_mono_ae hf hint_inv ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hypos : 0 < y := ha.trans_le hy.1
      refine (mul_le_mul_of_nonneg_left (hx_int w y hy) (by positivity)).trans_eq ?_
      unfold Cw; field_simp [hypos.ne', hqpos.ne']
    have hlog_eq : (∫ y in Set.Icc a b, y⁻¹) = Real.log (b / a) := by
      have h1 : (∫ y in Set.Icc a b, y⁻¹) = ∫ y in a..b, y⁻¹ := by
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
      rw [h1]
      have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt Real.log y⁻¹ y := fun y hy => by
        rw [Set.uIcc_of_le hab] at hy; exact Real.hasDerivAt_log (ha.trans_le hy.1).ne'
      have hint : IntervalIntegrable (fun y : ℝ => y⁻¹) volume a b :=
        (continuousOn_id.inv₀ fun y hy => by
          rw [Set.uIcc_of_le hab] at hy; exact (ha.trans_le hy.1).ne').intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_div (ha.trans_le hab).ne' ha.ne']
    refine hmono_y.trans ?_
    rw [integral_const_mul, hlog_eq]
    have hK_le : heightK ^ 2 ≤ heightK ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hK1
    have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
    calc
      Cw * Real.log (b / a) = Real.log (b / a) * (2 * heightK ^ 2) * ‖c_fn n₀‖ ^ 2 * (q : ℝ)⁻¹ := by
        unfold Cw; rw [div_eq_mul_inv]; ring
      _ ≤ 18 * (2 * heightK ^ 3) * ‖c_fn n₀‖ ^ 2 * (q : ℝ)⁻¹ := by gcongr
      _ = 36 * heightK ^ 3 * ‖c_fn n₀‖ ^ 2 * (q : ℝ)⁻¹ := by ring
  unfold R15.costAt
  refine (Finset.sum_le_sum fun w _ => hy_int w).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card (ZMod q)ˣ : ℝ) ≤ (q : ℝ) := by
    have h1 : Fintype.card (ZMod q)ˣ ≤ Fintype.card (ZMod q) :=
      Fintype.card_le_of_injective Units.val Units.val_injective
    rw [ZMod.card q] at h1
    exact_mod_cast h1
  calc (Fintype.card (ZMod q)ˣ : ℝ) * (36 * heightK ^ 3 * ‖c_fn n₀‖ ^ 2 * (q : ℝ)⁻¹)
      ≤ (q : ℝ) * (36 * heightK ^ 3 * ‖c_fn n₀‖ ^ 2 * (q : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 36 * heightK ^ 3 * ‖c_fn n₀‖ ^ 2 := by field_simp [hqpos.ne']

theorem bilDiff_positiveCost_small_N0 {χ W₁ W₂ : ℝ → ℂ} {B N₀ Y₂ Kχ Kw K_B α β U d : ℝ}
    {U₀ g_tot scale : ℕ}
    (hU₀ : 1 ≤ U₀) (hg : 1 ≤ g_tot) (hscale : 1 ≤ scale)
    (hB1 : 1 ≤ B) (hKB : 1 ≤ K_B) (hB2 : B ≤ K_B * (U₀ : ℝ))
    (hN1 : 1 ≤ N₀) (hNlt : N₀ < (scale : ℝ)) (hNhalf : (scale : ℝ) ≤ 2 * N₀)
    (hY1 : 1 ≤ Y₂) (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw)
    (hd_lo : R15Spec.small / Y₂ ≤ d)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0)
    (hχ_bd : ∀ t, ‖χ t‖ ≤ Kχ)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_bd : ∀ x, ‖W₁ x‖ ≤ Kw)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_bd : ∀ x, ‖W₂ x‖ ≤ Kw)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2)
    (εp : (ℕ × ℕ) → ℤ) (hεp : ∀ p ∈ Pairs, |εp p| = 1) :
    let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
    let aY : ℝ := lowHeight (R15Spec.small / Y₂) N₀
    let D_g : ℝ := max 1 ((U₀ : ℝ) / B)
    let T₁ : ℝ := (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))
    let T₂Y : ℝ := B ^ 2 * D_g ^ 2 * (N₀ + 1 / aY) / Q_lev
    (∑ p ∈ Pairs,
      R15Spec.positiveCost (g_tot * p.1 * p.2) (εp p) (R15Spec.profile U d)
        (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)) ≤
      (36 * heightK ^ 3) * ((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 *
        (1 + Real.log (2 * B)) * (T₁ + T₂Y) := by
  intro Q_lev aY D_g T₁ T₂Y
  have hK1 := one_le_heightK
  have hNpos : 0 < N₀ := by linarith
  have hBpos : 0 < B := by linarith
  have hYpos : 0 < Y₂ := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀)
  have hgpos : (0 : ℝ) < (g_tot : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hg)
  have hscpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale)
  have hQpos : 0 < Q_lev := by unfold Q_lev; positivity
  have hdY : 0 < R15Spec.small / Y₂ := div_pos R15Spec.small_pos hYpos
  have hd : 0 < d := lt_of_lt_of_le hdY hd_lo
  set a := lowHeight d N₀
  set b := 2 * highHeight d N₀
  obtain ⟨ha, hab, hlog⟩ := R15.broad_heights hd hNpos
  have haY_pos : 0 < aY := (R15.broad_heights hdY hNpos).1
  have haY_le : aY ≤ a := by
    unfold aY a lowHeight
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd_lo (Real.exp_pos _).le) (by positivity)
  have hinvQ_le : 1 / (a * Q_lev) ≤ 1 / (aY * Q_lev) :=
    one_div_le_one_div_of_le (mul_pos haY_pos hQpos) (mul_le_mul_of_nonneg_right haY_le hQpos.le)
  have honly_scale : ∀ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, n ≠ scale →
      ∀ u v, bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v n = 0 := by
    intro n hn hne u v
    refine bilDiffCoeff_scale_eq_zero_of_not_dvd fun ⟨k, hk⟩ => hne ?_
    have hni := Finset.mem_Icc.mp hn
    have hle : (n : ℝ) ≤ 2 * N₀ := (Nat.le_floor_iff (by linarith)).mp hni.2
    have hlt2 : n < 2 * scale := by
      have : (n : ℝ) < ((2 * scale : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hk1 : 1 ≤ k := by
      rcases k with _ | k'
      · simp at hk
        exact absurd hk (by have := hni.1; omega)
      · omega
    have hk2 : k < 2 := by nlinarith
    have : k = 1 := by omega
    subst this; simpa using hk
  have hper_p (p : ℕ × ℕ) (hp : p ∈ Pairs) :
      R15Spec.positiveCost (g_tot * p.1 * p.2) (εp p) (R15Spec.profile U d)
        (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) ≤
      (18 + 36 * heightK ^ 3 * (1 / (aY * Q_lev))) *
        ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 scale‖ ^ 2 := by
    have hpm := hPairs p hp
    have hlev_pos : 0 < g_tot * p.1 * p.2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hg)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hpm.1)))
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hpm.2.2.1))
    let : NeZero (g_tot * p.1 * p.2) := ⟨hlev_pos.ne'⟩
    have hε0 : εp p ≠ 0 := by intro h; have := hεp p hp; simp [h] at this
    have hpkt_eq :
        R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
          (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) =
        R15Gram.packet (εp p) (R15Spec.profile U d) (R15.leftBand N₀)
          (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) := by
      funext z; unfold R15Gram.packet; symm
      refine Finset.sum_subset ?_ ?_
      · intro m hm; obtain ⟨h1, h2⟩ := (R15.mem_leftBand hNpos).mp hm
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith), Nat.le_floor h2⟩
      · intro m _ hnot
        have hnot_mem : (m : ℝ) / N₀ ∉ Set.Icc (1 / 2 : ℝ) 2 := by
          intro hmem; apply hnot; refine (R15.mem_leftBand hNpos).mpr ⟨?_, ?_⟩
          · have := (le_div_iff₀ hNpos).mp hmem.1; linarith
          · have := (div_le_iff₀ hNpos).mp hmem.2; linarith
        unfold bilDiffCoeff; rw [hχ_supp _ hnot_mem, zero_mul, zero_mul]
    have hpos_eq :
        R15Spec.positiveCost (g_tot * p.1 * p.2) (εp p) (R15Spec.profile U d)
          (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) =
        R15Spec.positiveCost (g_tot * p.1 * p.2) (εp p) (R15Spec.profile U d)
          (R15.leftBand N₀) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) := by
      unfold R15Spec.positiveCost; rw [hpkt_eq]
    rw [hpos_eq]
    have hsc : R15Gram.ScaledSupport (R15Spec.profile U d) (R15.leftBand N₀) a b :=
      R15.broad_scaled U hd hNpos fun _ hm => (R15.mem_leftBand hNpos).mp hm
    have hps := R15.positive_single (g_tot * p.1 * p.2) hε0 ha hab (R15Spec.profile_smooth U hd).continuous hsc
      (R15Gram.profile_bound U d) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)
    rw [← hpkt_eq] at hps
    have hdiag_p : Real.log (b / a) * coeffSq (R15.leftBand N₀) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) ≤
        18 * ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 scale‖ ^ 2 := by
      have hsub_band : R15.leftBand N₀ ⊆ Finset.Icc 1 ⌊2 * N₀⌋₊ := fun m hm => by
        obtain ⟨h1, h2⟩ := (R15.mem_leftBand hNpos).mp hm
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith), Nat.le_floor h2⟩
      have hcsq_le : coeffSq (R15.leftBand N₀) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) ≤
          ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 scale‖ ^ 2 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_band fun _ _ _ => sq_nonneg _).trans ?_
        have hmem : scale ∈ Finset.Icc 1 ⌊2 * N₀⌋₊ := Finset.mem_Icc.mpr ⟨hscale, Nat.le_floor hNhalf⟩
        rw [Finset.sum_eq_single scale (fun n hn hne => by rw [honly_scale n hn hne, norm_zero, zero_pow (by decide)])
          (fun h => absurd hmem h)]
      exact mul_le_mul hlog hcsq_le (coeffSq_nonneg _ _) (by norm_num)
    have hoff_p :
        R15.off (g_tot * p.1 * p.2)
          (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
            (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2))
          (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
            (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)) a b ≤
        36 * heightK ^ 3 * (1 / (aY * Q_lev)) * ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 scale‖ ^ 2 := by
      rw [off_eq_sum_Icc (g_tot * p.1 * p.2) _ _ ha b]
      set Qdom := (Finset.Icc 1 ⌊1 / a⌋₊).filter (fun q => g_tot * p.1 * p.2 ∣ q)
      have hterm_le (q : ℕ) (hq : q ∈ Qdom) :
          (if hq0 : q ≠ 0 then
            haveI : NeZero q := ⟨hq0⟩
            R15.costAt
              (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
                (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2))
              (R15Gram.packet (εp p) (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
                (bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2)) a b q
          else 0) ≤
          36 * heightK ^ 3 * ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 scale‖ ^ 2 := by
        have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
        rw [dite_eq_left hq0]
        let : NeZero q := ⟨hq0⟩
        exact costAt_singleton_le hNpos hd (fun n hn hne => honly_scale n hn hne p.1 p.2) hpkt_eq
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (Qdom.card : ℝ) ≤ 1 / (a * Q_lev) := by
        have hN_ge : Q_lev ≤ ((g_tot * p.1 * p.2 : ℕ) : ℝ) := by
          unfold Q_lev; push_cast
          have huR : (U₀ : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hpm.1
          have hvR : (U₀ : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hpm.2.2.1
          calc (g_tot : ℝ) * (U₀ : ℝ) ^ 2 = (g_tot : ℝ) * (U₀ : ℝ) * (U₀ : ℝ) := by ring
            _ ≤ (g_tot : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) := by gcongr
        have hinj : Set.InjOn (fun q => q / (g_tot * p.1 * p.2)) (Qdom : Set ℕ) := fun q₁ hq₁ q₂ hq₂ heq => by
          dsimp only at heq
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hq₁).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hq₂).2, heq]
        have hsub : Qdom.image (fun q => q / (g_tot * p.1 * p.2)) ⊆ Finset.Icc 1 ⌊1 / (a * Q_lev)⌋₊ := by
          intro c hc
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
          have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
          have hdq := (Finset.mem_filter.mp hq).2
          refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hqI.1 hdq) hlev_pos, Nat.le_floor ?_⟩
          rw [le_div_iff₀ (mul_pos ha hQpos)]
          have hq_le : (q : ℝ) ≤ 1 / a := (Nat.cast_le.mpr hqI.2).trans (Nat.floor_le (by positivity))
          have hq_eq : ((q / (g_tot * p.1 * p.2) : ℕ) : ℝ) * ((g_tot * p.1 * p.2 : ℕ) : ℝ) = (q : ℝ) := by
            exact_mod_cast Nat.div_mul_cancel hdq
          have hle1 : ((q / (g_tot * p.1 * p.2) : ℕ) : ℝ) * Q_lev ≤ (q : ℝ) := by
            rw [← hq_eq]; exact mul_le_mul_of_nonneg_left hN_ge (Nat.cast_nonneg _)
          have ha_mul := mul_le_mul_of_nonneg_left (hle1.trans hq_le) ha.le
          rw [mul_one_div_cancel ha.ne'] at ha_mul; linarith
        have hcn : Qdom.card ≤ ⌊1 / (a * Q_lev)⌋₊ := by
          calc Qdom.card = (Qdom.image (fun q => q / (g_tot * p.1 * p.2))).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 ⌊1 / (a * Q_lev)⌋₊).card := Finset.card_le_card hsub
            _ = ⌊1 / (a * Q_lev)⌋₊ := by rw [Nat.card_Icc]; omega
        exact (Nat.cast_le.mpr hcn).trans (Nat.floor_le (by positivity))
      calc (Qdom.card : ℝ) * (36 * heightK ^ 3 * ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 scale‖ ^ 2)
          ≤ (1 / (aY * Q_lev)) * (36 * heightK ^ 3 * ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 scale‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (hcard_le.trans hinvQ_le) (by positivity)
        _ = 36 * heightK ^ 3 * (1 / (aY * Q_lev)) * ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 scale‖ ^ 2 := by ring
    exact (hps.trans (add_le_add hdiag_p hoff_p)).trans_eq (by ring)
  refine (Finset.sum_le_sum hper_p).trans ?_
  rw [← Finset.mul_sum]
  have hsum_bd :
      (∑ p ∈ Pairs, ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 scale‖ ^ 2) ≤
        ((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * ((U₀ : ℝ) * B) := by
    let χ_c : ℝ → ℂ := fun _ => χ ((scale : ℝ) / N₀)
    have hχc_bd : ∀ t, ‖χ_c t‖ ≤ Kχ := fun _ => hχ_bd _
    have hpt (p : ℕ × ℕ) :
        ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 scale‖ ^ 2 ≤
          coeffSq (Finset.Icc 1 ⌊2 * (1 : ℝ)⌋₊) (bilDiffCoeff χ_c W₁ W₂ B 1 α β 1 p.1 p.2) := by
      have heq1 : bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 scale =
          bilDiffCoeff χ_c W₁ W₂ B 1 α β 1 p.1 p.2 1 := by
        have h := bilDiffCoeff_scale_mul (χ := χ) (W₁ := W₁) (W₂ := W₂) (B := B) (N₀ := N₀)
          (α := α) (β := β) (u := p.1) (v := p.2) (m := 1) hscale
        rw [mul_one] at h; rw [h]
        unfold bilDiffCoeff χ_c
        rw [show ((1 : ℕ) : ℝ) / (N₀ / (scale : ℝ)) = (scale : ℝ) / N₀ by push_cast; field_simp [hscpos.ne']]
      rw [heq1]
      exact Finset.single_le_sum (f := fun n => ‖bilDiffCoeff χ_c W₁ W₂ B 1 α β 1 p.1 p.2 n‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by norm_num)⟩)
    have hdiag1 := bilDiff_diag_pairs_kb_le (χ := χ_c) (α := α) (β := β) (N₀ := 1)
      hU₀ hB1 hKB hB2 le_rfl hKχ hKw hχc_bd hW₁_supp hW₁_bd hW₂_supp hW₂_bd Pairs hPairs
    refine (Finset.sum_le_sum fun p _ => hpt p).trans (hdiag1.trans ?_)
    have hmin_le : min 1 (1 / (B * (U₀ : ℝ))) ≤ 1 / (B * (U₀ : ℝ)) := min_le_right _ _
    have hlog_nn : 0 ≤ 1 + Real.log (2 * B) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * B by linarith)]
    calc ((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
          (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (1 / (B * (U₀ : ℝ)))
        ≤ ((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
          (U₀ : ℝ) ^ 2 * B ^ 2 * (1 / (B * (U₀ : ℝ))) := by gcongr
      _ = ((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * ((U₀ : ℝ) * B) := by
        field_simp [hBpos.ne', hUpos.ne']
  have hUB_le_T1 : 18 * ((U₀ : ℝ) * B) ≤ 36 * heightK ^ 3 * T₁ := by
    have hmin_eq : min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) = N₀ / ((scale : ℝ) * B * (U₀ : ℝ)) := by
      refine min_eq_right ((div_le_one (by positivity)).mpr ?_)
      have hBU : 1 ≤ B * (U₀ : ℝ) := one_le_mul_of_one_le_of_one_le hB1 (Nat.one_le_cast.mpr hU₀)
      calc N₀ ≤ (scale : ℝ) := hNlt.le
        _ = (scale : ℝ) * 1 := (mul_one _).symm
        _ ≤ (scale : ℝ) * (B * (U₀ : ℝ)) := mul_le_mul_of_nonneg_left hBU hscpos.le
        _ = (scale : ℝ) * B * (U₀ : ℝ) := by ring
    have hT1_eq : T₁ = (U₀ : ℝ) * B * (N₀ / (scale : ℝ)) := by
      unfold T₁; rw [hmin_eq]; field_simp [hBpos.ne', hUpos.ne', hscpos.ne']
    have hhalf : (1 / 2 : ℝ) ≤ N₀ / (scale : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hscpos]; linarith
    have hK3 : 1 ≤ heightK ^ 3 := one_le_pow₀ hK1
    rw [hT1_eq]
    calc 18 * ((U₀ : ℝ) * B) = 36 * 1 * ((U₀ : ℝ) * B * (1 / 2)) := by ring
      _ ≤ 36 * heightK ^ 3 * ((U₀ : ℝ) * B * (N₀ / (scale : ℝ))) := by gcongr
  have hUB_le_BD : (U₀ : ℝ) * B ≤ B ^ 2 * D_g ^ 2 := by
    have h1 : B * D_g = max B (U₀ : ℝ) := by
      unfold D_g; rw [mul_max_of_nonneg _ _ hBpos.le, mul_one, mul_div_cancel₀ _ hBpos.ne']
    have h2 : (U₀ : ℝ) * B ≤ (max B (U₀ : ℝ)) ^ 2 := by
      rw [sq]; exact mul_le_mul (le_max_right _ _) (le_max_left _ _) hBpos.le (le_trans hUpos.le (le_max_right _ _))
    rw [← h1] at h2
    linarith [show (B * D_g) ^ 2 = B ^ 2 * D_g ^ 2 by ring]
  have hUB_le_T2 : 36 * heightK ^ 3 * (1 / (aY * Q_lev)) * ((U₀ : ℝ) * B) ≤ 36 * heightK ^ 3 * T₂Y := by
    have ha_le : 1 / aY ≤ N₀ + 1 / aY := le_add_of_nonneg_left hNpos.le
    calc 36 * heightK ^ 3 * (1 / (aY * Q_lev)) * ((U₀ : ℝ) * B)
        = 36 * heightK ^ 3 * (((U₀ : ℝ) * B) * (1 / aY) / Q_lev) := by rw [div_mul_eq_div_div]; ring
      _ ≤ 36 * heightK ^ 3 * (B ^ 2 * D_g ^ 2 * (N₀ + 1 / aY) / Q_lev) := by gcongr
      _ = 36 * heightK ^ 3 * T₂Y := rfl
  have hlog_nn : 0 ≤ 1 + Real.log (2 * B) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * B by linarith)]
  calc (18 + 36 * heightK ^ 3 * (1 / (aY * Q_lev))) *
        ∑ p ∈ Pairs, ‖bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 scale‖ ^ 2
      ≤ (18 + 36 * heightK ^ 3 * (1 / (aY * Q_lev))) *
        (((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * ((U₀ : ℝ) * B)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = ((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
        (18 * ((U₀ : ℝ) * B) + 36 * heightK ^ 3 * (1 / (aY * Q_lev)) * ((U₀ : ℝ) * B)) := by ring
    _ ≤ ((2 * K_B + 1) * (8 * (8 + K_B))) * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
        (36 * heightK ^ 3 * T₁ + 36 * heightK ^ 3 * T₂Y) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hUB_le_T1 hUB_le_T2) (by positivity)
    _ = _ := by ring

/-! ### 2. Packet bound and single-pair `costAt` bound for `scale ≤ N₀` -/

private theorem bilDiff_packet_bound_U_scale {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw α β U d y z : ℝ}
    {U₀ scale u v : ℕ} {ε : ℤ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale)
    (hu1 : U₀ ≤ u) (hu2 : u ≤ 4 * U₀) (hv1 : U₀ ≤ v) (hv2 : v ≤ 4 * U₀)
    (hB : 1 ≤ B) (hNsc : (scale : ℝ) ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ))
    (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw) (hU : |U| ≤ 4) (hd : 0 < d) (hy : 0 < y)
    (hχ : ContDiff ℝ 2 χ)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0)
    (hχ_deriv : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ)
    (hW₁ : ContDiff ℝ 4 W₁)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (hW₂ : ContDiff ℝ 4 W₂)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) :
    ‖R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
        (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) (R15Gram.point z y)‖ ≤
      Real.sqrt y * (bilPacketConst * Kχ * Kw ^ 2 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ *
        (B * N₀ / ((scale : ℝ) * (U₀ : ℝ)))) *
        ∑ m₁ ∈ mBox u ((ε : ℝ) * ((scale : ℝ) * z)), ∑ m₂ ∈ mBox v ((ε : ℝ) * ((scale : ℝ) * z)),
          if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) then
            gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
              (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2
          else 0 := by
  have hscpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale)
  have hN'1 : 1 ≤ N₀ / (scale : ℝ) := (one_le_div hscpos).mpr hNsc
  have hN'2 : N₀ / (scale : ℝ) ≤ 16 * B * (U₀ : ℝ) := by
    rw [div_le_iff₀ hscpos]; linarith
  have hpkt_eq :
      R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
        (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) (R15Gram.point z y) =
      ((Real.sqrt (scale : ℝ) : ℝ) : ℂ)⁻¹ *
        R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * (N₀ / (scale : ℝ))⌋₊)
          (bilDiffCoeff χ W₁ W₂ B (N₀ / (scale : ℝ)) α β 1 u v)
          (R15Gram.point ((scale : ℝ) * z) ((scale : ℝ) * y)) := by
    rw [R15Gram.packet_point _ _ _ _ _ hy, R15Gram.packet_point _ _ _ _ _ (mul_pos hscpos hy)]
    rw [sum_Icc_scale_reindex hscale (by linarith) fun n hnd => by
      rw [bilDiffCoeff_scale_eq_zero_of_not_dvd hnd, zero_mul, zero_mul]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [bilDiffCoeff_scale_mul hscale]
    have hsqrt : ((Real.sqrt (scale : ℝ) : ℝ) : ℂ)⁻¹ * (Real.sqrt ((scale : ℝ) * y) : ℂ) = (Real.sqrt y : ℂ) := by
      rw [Real.sqrt_mul hscpos.le, Complex.ofReal_mul, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hscpos).ne'), one_mul]
    have hpr : 2 * Real.pi * ((scale * m : ℕ) : ℝ) * y = 2 * Real.pi * (m : ℝ) * ((scale : ℝ) * y) := by
      push_cast; ring
    have hcp : cuspPhase (ε * ((scale * m : ℕ) : ℤ)) z = cuspPhase (ε * (m : ℤ)) ((scale : ℝ) * z) := by
      unfold cuspPhase; congr 1; push_cast; ring
    rw [hpr, hcp, ← hsqrt]; ring
  rw [hpkt_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hbd := bilDiff_packet_bound_U (χ := χ) (W₁ := W₁) (W₂ := W₂) (B := B) (N₀ := N₀ / (scale : ℝ))
    (Kχ := Kχ) (Kw := Kw) (α := α) (β := β) (U := U) (d := d)
    (y := (scale : ℝ) * y) (z := (scale : ℝ) * z) (ε := ε)
    hU₀ hu1 hu2 hv1 hv2 hB hN'1 hN'2 hKχ hKw hU hd (mul_pos hscpos hy)
    hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
  refine (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq ?_
  have hsc_canc : (Real.sqrt (scale : ℝ))⁻¹ * Real.sqrt ((scale : ℝ) * y) = Real.sqrt y := by
    rw [Real.sqrt_mul hscpos.le, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hscpos).ne', one_mul]
  have hfac : B * (N₀ / (scale : ℝ)) / (U₀ : ℝ) = B * N₀ / ((scale : ℝ) * (U₀ : ℝ)) := by
    ring
  rw [← mul_assoc, ← mul_assoc, hsc_canc, hfac]
  congr 1
  refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  split_ifs
  · congr 3
    have harg : (N₀ / (scale : ℝ)) * |(m₁ : ℝ) / (u : ℝ) - (ε : ℝ) * ((scale : ℝ) * z)| =
        N₀ * |(m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z| := by
      have hu_ne : (u : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hu1))).ne'
      have hsub : (m₁ : ℝ) / (u : ℝ) - (ε : ℝ) * ((scale : ℝ) * z) =
          (scale : ℝ) * ((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z) := by
        push_cast; field_simp [hscpos.ne', hu_ne]
      rw [hsub, abs_mul, abs_of_pos hscpos]
      field_simp [hscpos.ne']
    rw [harg]
  · rfl

private theorem grid_sum_le_rk_sum_U_scale {U₀ scale c u v : ℕ} {B N₀ x : ℝ} {ε sgn : ℤ}
    [NeZero (c * u * v)] (w : (ZMod (c * u * v))ˣ)
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c)
    (hu1 : U₀ ≤ u) (hu2 : u ≤ 4 * U₀) (hv1 : U₀ ≤ v) (hv2 : v ≤ 4 * U₀)
    (hN1 : 1 ≤ N₀) (hε : |ε| = 1) (_hsgn : |sgn| = 1)
    (hx : |x| ≤ heightK / ((c * u * v : ℕ) : ℝ)) :
    let Q_pair : ℝ := (U₀ : ℝ) ^ 2
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
    let z : ℝ := x - (sgn : ℝ) * (unitRep w : ℝ) / ((c * u * v : ℕ) : ℝ)
    (∑ m₁ ∈ mBox u ((ε : ℝ) * ((scale : ℝ) * z)), ∑ m₂ ∈ mBox v ((ε : ℝ) * ((scale : ℝ) * z)),
      if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) then
        gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
          (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2
      else 0) ≤
    ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box,
      if r ≡ ε * (scale : ℤ) * sgn * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
         r + (c : ℤ) * k ≡ ε * (scale : ℤ) * sgn * unitRep w [ZMOD ((c * u : ℕ) : ℤ)] then
        gapWeightU B U₀ k ^ 2 * radWeightQ N₀ scale c Q_pair r
      else 0 := by
  intro Q_pair R_max K_box z
  have hK1 := one_le_heightK
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀)
  have hscpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale)
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hc)
  have hupos : 0 < u := Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hu1)
  have hvpos : 0 < v := Nat.lt_of_lt_of_le Nat.zero_lt_one (hU₀.trans hv1)
  have huR_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hupos
  have hvR_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hvpos
  have huR2 : (u : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hu2
  have hvR2 : (v : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hv2
  have hqR_pos : (0 : ℝ) < ((c * u * v : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hεR : |(ε : ℝ)| = 1 := by exact_mod_cast hε
  let Dom := (mBox u ((ε : ℝ) * ((scale : ℝ) * z)) ×ˢ mBox v ((ε : ℝ) * ((scale : ℝ) * z))).filter
    (fun p => |(v : ℤ) * p.1 - (u : ℤ) * p.2| ≤ 4 * (U₀ : ℤ))
  let Cod := (Finset.Icc (-R_max) R_max ×ˢ K_box).filter
    (fun rk => rk.1 ≡ ε * (scale : ℤ) * sgn * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
      rk.1 + (c : ℤ) * rk.2 ≡ ε * (scale : ℤ) * sgn * unitRep w [ZMOD ((c * u : ℕ) : ℤ)])
  let φ : ℤ × ℤ → ℤ × ℤ := fun p =>
    ((c : ℤ) * (v : ℤ) * p.1 + ε * (scale : ℤ) * sgn * unitRep w, (u : ℤ) * p.2 - (v : ℤ) * p.1)
  have hlhs_eq :
      (∑ m₁ ∈ mBox u ((ε : ℝ) * ((scale : ℝ) * z)), ∑ m₂ ∈ mBox v ((ε : ℝ) * ((scale : ℝ) * z)),
        if |(v : ℤ) * m₁ - (u : ℤ) * m₂| ≤ 4 * (U₀ : ℤ) then
          gapWeightU B U₀ ((u : ℤ) * m₂ - (v : ℤ) * m₁) ^ 2 *
            (max 1 (N₀ * |((m₁ : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2
        else 0) =
      ∑ p ∈ Dom, gapWeightU B U₀ ((u : ℤ) * p.2 - (v : ℤ) * p.1) ^ 2 *
        (max 1 (N₀ * |((p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2 := by
    rw [← Finset.sum_product']; unfold Dom; rw [Finset.sum_filter]
  have hrhs_eq :
      (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box,
        if r ≡ ε * (scale : ℤ) * sgn * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
           r + (c : ℤ) * k ≡ ε * (scale : ℤ) * sgn * unitRep w [ZMOD ((c * u : ℕ) : ℤ)] then
          gapWeightU B U₀ k ^ 2 * radWeightQ N₀ scale c Q_pair r
        else 0) =
      ∑ rk ∈ Cod, gapWeightU B U₀ rk.2 ^ 2 * radWeightQ N₀ scale c Q_pair rk.1 := by
    rw [← Finset.sum_product']; unfold Cod; rw [Finset.sum_filter]
  rw [hlhs_eq, hrhs_eq]
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab
    dsimp only [φ] at h1 h2
    have hcv : (c : ℤ) * (v : ℤ) ≠ 0 := mul_ne_zero (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hc).ne') (by exact_mod_cast hvpos.ne')
    have hu0 : (u : ℤ) ≠ 0 := by exact_mod_cast hupos.ne'
    have hp1 : a.1 = b.1 := mul_left_cancel₀ hcv (by linarith)
    have hp2 : a.2 = b.2 := mul_left_cancel₀ hu0 (by rw [hp1] at h2; linarith)
    exact Prod.ext hp1 hp2
  have hmaps : ∀ p ∈ Dom, φ p ∈ Cod := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpp := Finset.mem_product.mp hpf.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · refine Finset.mem_Icc.mpr (abs_le.mp ?_)
      have hm1 := Finset.mem_Icc.mp hpp.1
      have hlo : (u : ℝ) * ((ε : ℝ) * ((scale : ℝ) * z) - 1 / 2) - 2 ≤ (p.1 : ℝ) := by
        have h1 : ((⌊(u : ℝ) * ((ε : ℝ) * ((scale : ℝ) * z) - 1 / 2)⌋ - 1 : ℤ) : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hm1.1
        have h2 := Int.sub_one_lt_floor ((u : ℝ) * ((ε : ℝ) * ((scale : ℝ) * z) - 1 / 2))
        push_cast at h1; linarith
      have hhi : (p.1 : ℝ) ≤ (u : ℝ) * ((ε : ℝ) * ((scale : ℝ) * z) + 1 / 2) + 2 := by
        have h1 : (p.1 : ℝ) ≤ ((⌈(u : ℝ) * ((ε : ℝ) * ((scale : ℝ) * z) + 1 / 2)⌉ + 1 : ℤ) : ℝ) := by exact_mod_cast hm1.2
        have h2 := Int.ceil_lt_add_one ((u : ℝ) * ((ε : ℝ) * ((scale : ℝ) * z) + 1 / 2))
        push_cast at h1; linarith
      have hdiff : |(p.1 : ℝ) - (u : ℝ) * ((ε : ℝ) * ((scale : ℝ) * z))| ≤ 3 * (u : ℝ) := by
        have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hupos
        rw [abs_le]; constructor <;> linarith
      have hreq : ((φ p).1 : ℝ) =
          (c : ℝ) * (v : ℝ) * ((p.1 : ℝ) - (u : ℝ) * ((ε : ℝ) * ((scale : ℝ) * z))) +
          ((c * u * v : ℕ) : ℝ) * ((ε : ℝ) * (scale : ℝ) * x) := by
        dsimp only [φ]; unfold z; push_cast; field_simp [hqR_pos.ne', huR_pos.ne', hvR_pos.ne', hcpos.ne']; ring
      have hreal : |((φ p).1 : ℝ)| ≤ 64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair := by
        rw [hreq]
        have htri := abs_add_le
          ((c : ℝ) * (v : ℝ) * ((p.1 : ℝ) - (u : ℝ) * ((ε : ℝ) * ((scale : ℝ) * z))))
          (((c * u * v : ℕ) : ℝ) * ((ε : ℝ) * (scale : ℝ) * x))
        have hpart1 : |(c : ℝ) * (v : ℝ) * ((p.1 : ℝ) - (u : ℝ) * ((ε : ℝ) * ((scale : ℝ) * z)))| ≤
            48 * (c : ℝ) * Q_pair := by
          rw [abs_mul, abs_mul, abs_of_pos hcpos, abs_of_pos hvR_pos]
          have hdiff4 : |(p.1 : ℝ) - (u : ℝ) * ((ε : ℝ) * ((scale : ℝ) * z))| ≤ 3 * (4 * (U₀ : ℝ)) :=
            hdiff.trans (by linarith only [huR2])
          calc (c : ℝ) * (v : ℝ) * |(p.1 : ℝ) - (u : ℝ) * ((ε : ℝ) * ((scale : ℝ) * z))|
              ≤ (c : ℝ) * (4 * (U₀ : ℝ)) * (3 * (4 * (U₀ : ℝ))) := by gcongr
            _ = 48 * (c : ℝ) * Q_pair := by unfold Q_pair; ring
        have hpart2 : |((c * u * v : ℕ) : ℝ) * ((ε : ℝ) * (scale : ℝ) * x)| ≤ heightK * (scale : ℝ) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hqR_pos, hεR, one_mul, abs_of_pos hscpos]
          have h1 := mul_le_mul_of_nonneg_left hx (mul_nonneg hqR_pos.le hscpos.le)
          have h2 : ((c * u * v : ℕ) : ℝ) * (scale : ℝ) * (heightK / ((c * u * v : ℕ) : ℝ)) = heightK * (scale : ℝ) := by
            field_simp [hqR_pos.ne']
          linarith
        have h1Q : (1 : ℝ) ≤ (c : ℝ) * Q_pair :=
          one_le_mul_of_one_le_of_one_le (by exact_mod_cast hc) (one_le_pow₀ (by exact_mod_cast hU₀))
        have h48 : 48 * (c : ℝ) * Q_pair ≤ 48 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair := by
          have : 1 ≤ heightK * (scale : ℝ) := one_le_mul_of_one_le_of_one_le hK1 hsc1
          nlinarith [mul_nonneg hcpos.le (show 0 ≤ Q_pair by unfold Q_pair; positivity)]
        have h16 : heightK * (scale : ℝ) ≤ 16 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair := by
          nlinarith [mul_pos (show 0 < heightK by linarith) hscpos]
        linarith
      have hceil : (64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair) ≤ (R_max : ℝ) := Int.le_ceil _
      have hcast : ((|(φ p).1| : ℤ) : ℝ) ≤ (R_max : ℝ) := by
        simpa [Int.cast_abs] using hreal.trans hceil
      exact_mod_cast hcast
    · refine Finset.mem_Icc.mpr (abs_le.mp ?_)
      dsimp only [φ]
      rw [show (u : ℤ) * p.2 - (v : ℤ) * p.1 = -((v : ℤ) * p.1 - (u : ℤ) * p.2) by ring, abs_neg]
      exact hpf.2
    · dsimp only [φ]
      rw [Int.modEq_iff_dvd]
      refine ⟨-p.1, ?_⟩; push_cast; ring
    · dsimp only [φ]
      rw [Int.modEq_iff_dvd]
      refine ⟨-p.2, ?_⟩; push_cast; ring
  have hpt : ∀ p ∈ Dom,
      gapWeightU B U₀ ((u : ℤ) * p.2 - (v : ℤ) * p.1) ^ 2 *
        (max 1 (N₀ * |((p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2 ≤
      gapWeightU B U₀ (φ p).2 ^ 2 * radWeightQ N₀ scale c Q_pair (φ p).1 := by
    intro p _
    dsimp only [φ]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have harg_eq : (p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z =
        ((((c : ℤ) * (v : ℤ) * p.1 + ε * (scale : ℤ) * sgn * unitRep w : ℤ) : ℝ) /
          ((scale : ℝ) * ((c * u * v : ℕ) : ℝ))) - (ε : ℝ) * x := by
      unfold z; push_cast; field_simp [hscpos.ne', huR_pos.ne', hvR_pos.ne', hcpos.ne', hqR_pos.ne']; ring
    rw [harg_eq]
    set r : ℤ := (c : ℤ) * (v : ℤ) * p.1 + ε * (scale : ℤ) * sgn * unitRep w
    unfold radWeightQ
    by_cases hr : |(r : ℝ)| ≤ 2 * heightK * (scale : ℝ)
    · rw [ite_eq_left hr]
      have h1 : (1 : ℝ) ≤ max 1 (N₀ * |(r : ℝ) / ((scale : ℝ) * ((c * u * v : ℕ) : ℝ)) - (ε : ℝ) * x|) := le_max_left _ _
      exact (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1))
    · rw [ite_eq_right hr]
      push Not at hr
      have hq_le : ((c * u * v : ℕ) : ℝ) ≤ 16 * (c : ℝ) * Q_pair := by
        unfold Q_pair; push_cast
        calc (c : ℝ) * (u : ℝ) * (v : ℝ) ≤ (c : ℝ) * (4 * (U₀ : ℝ)) * (4 * (U₀ : ℝ)) := by gcongr
          _ = 16 * (c : ℝ) * (U₀ : ℝ) ^ 2 := by ring
      have hrev : |(r : ℝ)| / (2 * (scale : ℝ) * ((c * u * v : ℕ) : ℝ)) ≤
          |(r : ℝ) / ((scale : ℝ) * ((c * u * v : ℕ) : ℝ)) - (ε : ℝ) * x| := by
        have htri := abs_sub_abs_le_abs_sub ((r : ℝ) / ((scale : ℝ) * ((c * u * v : ℕ) : ℝ))) ((ε : ℝ) * x)
        have h1 : |(r : ℝ) / ((scale : ℝ) * ((c * u * v : ℕ) : ℝ))| =
            |(r : ℝ)| / ((scale : ℝ) * ((c * u * v : ℕ) : ℝ)) := by
          rw [abs_div, abs_of_pos (mul_pos hscpos hqR_pos)]
        have h2 : |(ε : ℝ) * x| ≤ heightK / ((c * u * v : ℕ) : ℝ) := by
          rw [abs_mul, hεR, one_mul]; exact hx
        have h3 : heightK / ((c * u * v : ℕ) : ℝ) ≤ |(r : ℝ)| / (2 * (scale : ℝ) * ((c * u * v : ℕ) : ℝ)) := by
          rw [div_le_div_iff₀ hqR_pos (by positivity)]
          have : 2 * heightK * (scale : ℝ) * ((c * u * v : ℕ) : ℝ) ≤ |(r : ℝ)| * ((c * u * v : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hr.le hqR_pos.le
          linarith
        have h4 : |(r : ℝ)| / ((scale : ℝ) * ((c * u * v : ℕ) : ℝ)) -
            |(r : ℝ)| / (2 * (scale : ℝ) * ((c * u * v : ℕ) : ℝ)) =
            |(r : ℝ)| / (2 * (scale : ℝ) * ((c * u * v : ℕ) : ℝ)) := by
          field_simp [hscpos.ne', hqR_pos.ne']; ring
        linarith
      have hlow : N₀ * |(r : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_pair) ≤
          N₀ * |(r : ℝ) / ((scale : ℝ) * ((c * u * v : ℕ) : ℝ)) - (ε : ℝ) * x| := by
        have h32 : 2 * (scale : ℝ) * ((c * u * v : ℕ) : ℝ) ≤ 32 * (scale : ℝ) * (c : ℝ) * Q_pair := by
          calc 2 * (scale : ℝ) * ((c * u * v : ℕ) : ℝ) ≤ 2 * (scale : ℝ) * (16 * (c : ℝ) * Q_pair) := by gcongr
            _ = 32 * (scale : ℝ) * (c : ℝ) * Q_pair := by ring
        have hdiv := div_le_div_of_nonneg_left (abs_nonneg (r : ℝ)) (by positivity) h32
        have hmul := mul_le_mul_of_nonneg_left (hdiv.trans hrev) (by linarith : (0 : ℝ) ≤ N₀)
        linarith [show N₀ * (|(r : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_pair)) =
          N₀ * |(r : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_pair) by ring]
      have hmax_le : max 1 (N₀ * |(r : ℝ)| / (32 * (scale : ℝ) * (c : ℝ) * Q_pair)) ≤
          max 1 (N₀ * |(r : ℝ) / ((scale : ℝ) * ((c * u * v : ℕ) : ℝ)) - (ε : ℝ) * x|) :=
        max_le_max le_rfl hlow
      have hinv := inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
      exact pow_le_pow_left₀ (by positivity) hinv 2
  calc
    ∑ p ∈ Dom, gapWeightU B U₀ ((u : ℤ) * p.2 - (v : ℤ) * p.1) ^ 2 *
        (max 1 (N₀ * |((p.1 : ℝ) / ((scale * u : ℕ) : ℝ) - (ε : ℝ) * z)|))⁻¹ ^ 2
        ≤ ∑ p ∈ Dom, gapWeightU B U₀ (φ p).2 ^ 2 * radWeightQ N₀ scale c Q_pair (φ p).1 :=
      Finset.sum_le_sum hpt
    _ = ∑ rk ∈ Dom.image φ, gapWeightU B U₀ rk.2 ^ 2 * radWeightQ N₀ scale c Q_pair rk.1 :=
      (Finset.sum_image (f := fun rk : ℤ × ℤ =>
        gapWeightU B U₀ rk.2 ^ 2 * radWeightQ N₀ scale c Q_pair rk.1)
        (fun a _ b _ h => hφ_inj h)).symm
    _ ≤ ∑ rk ∈ Cod, gapWeightU B U₀ rk.2 ^ 2 * radWeightQ N₀ scale c Q_pair rk.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun rk _ _ => mul_nonneg (sq_nonneg _) (radWeightQ_pos _ _ _ _ _).le)

theorem bilDiff_costAt_U_scale_le {χ W₁ W₂ : ℝ → ℂ} {B N₀ Kχ Kw α β U d : ℝ}
    {U₀ scale c u v : ℕ} {ε : ℤ} [NeZero (c * u * v)]
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c)
    (hu1 : U₀ ≤ u) (hu2 : u ≤ 4 * U₀) (hv1 : U₀ ≤ v) (hv2 : v ≤ 4 * U₀)
    (hB : 1 ≤ B) (hNsc : (scale : ℝ) ≤ N₀) (hN2 : N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ))
    (hKχ : 0 ≤ Kχ) (hKw : 0 ≤ Kw) (hU : |U| ≤ 4) (hd : 0 < d) (hε : |ε| = 1)
    (hχ : ContDiff ℝ 2 χ)
    (hχ_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0)
    (hχ_deriv : ∀ k : ℕ, k ≤ 2 → ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ)
    (hW₁ : ContDiff ℝ 4 W₁)
    (hW₁_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0)
    (hW₁_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ)))
    (hW₂ : ContDiff ℝ 4 W₂)
    (hW₂_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0)
    (hW₂_deriv : ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) :
    let Q_pair : ℝ := (U₀ : ℝ) ^ 2
    let Z : ℝ := bilPacketConst * Kχ * Kw ^ 2 * phaseFactorU B (N₀ / (scale : ℝ)) α β U₀ *
      (B * N₀ / ((scale : ℝ) * (U₀ : ℝ)))
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
    let s : ℍ → ℂ := R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * N₀⌋₊)
      (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v)
    R15.costAt s s (lowHeight d N₀) (2 * highHeight d N₀) (c * u * v) ≤
      36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_pair)⁻¹ *
        ∑ w : (ZMod (c * u * v))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c u v ε w r r' k l then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
              else 0 := by
  intro Q_pair Z R_max K_box s
  have hK1 := one_le_heightK
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hN1 : 1 ≤ N₀ := hsc1.trans hNsc
  have hNpos : 0 < N₀ := by linarith
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hU₀)
  have hscpos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hscale)
  have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hc)
  set a := lowHeight d N₀
  set b := 2 * highHeight d N₀
  set q := c * u * v
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq_ge : (c : ℝ) * Q_pair ≤ (q : ℝ) := by
    unfold q Q_pair; push_cast
    have huR : (U₀ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
    have hvR : (U₀ : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
    calc (c : ℝ) * (U₀ : ℝ) ^ 2 = (c : ℝ) * (U₀ : ℝ) * (U₀ : ℝ) := by ring
      _ ≤ (c : ℝ) * (u : ℝ) * (v : ℝ) := by gcongr
  obtain ⟨ha, hab, hlog_le⟩ := R15.broad_heights hd hNpos
  have hba : b ≤ heightK ^ 2 * a := two_highHeight_le_heightK_sq hd hNpos
  have hZ_nn : 0 ≤ Z := by
    have := bilPacketConst_pos
    have := one_le_phaseFactorU (B := B) (N₀ := N₀ / (scale : ℝ)) (α := α) (β := β) (U₀ := U₀) (by linarith) (by positivity)
    unfold Z; positivity
  have hs_cont : Continuous s := R15Gram.packet_continuous ε (R15Spec.profile_smooth U hd).continuous _ _
  have hs_eq_band : s = R15Gram.packet ε (R15Spec.profile U d) (R15.leftBand N₀)
      (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) := by
    funext z; unfold s R15Gram.packet; symm
    refine Finset.sum_subset ?_ ?_
    · intro m hm; obtain ⟨h1, h2⟩ := (R15.mem_leftBand hNpos).mp hm
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith), Nat.le_floor h2⟩
    · intro m _ hnot
      have hnot_mem : (m : ℝ) / N₀ ∉ Set.Icc (1 / 2 : ℝ) 2 := by
        intro hmem; apply hnot; refine (R15.mem_leftBand hNpos).mpr ⟨?_, ?_⟩
        · have := (le_div_iff₀ hNpos).mp hmem.1; linarith
        · have := (div_le_iff₀ hNpos).mp hmem.2; linarith
      unfold bilDiffCoeff; rw [hχ_supp _ hnot_mem, zero_mul, zero_mul]
  have hs_supp : R15Gram.Supported s a b :=
    hs_eq_band ▸ R15Gram.packet_supported ε
      (R15.broad_scaled U hd hNpos fun _ hm => (R15.mem_leftBand hNpos).mp hm) _
  let F1 (w : (ZMod q)ˣ) : ℝ :=
    ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box,
      if r ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
         r + (c : ℤ) * k ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)] then
        gapWeightU B U₀ k ^ 2 * radWeightQ N₀ scale c Q_pair r
      else 0
  let F2 (w : (ZMod q)ˣ) : ℝ :=
    ∑ r' ∈ Finset.Icc (-R_max) R_max, ∑ l ∈ K_box,
      if r' ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * v : ℕ) : ℤ)] ∧
         r' + (c : ℤ) * l ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * u : ℕ) : ℤ)] then
        gapWeightU B U₀ l ^ 2 * radWeightQ N₀ scale c Q_pair r'
      else 0
  have hF1_nn (w : (ZMod q)ˣ) : 0 ≤ F1 w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (radWeightQ_pos _ _ _ _ _).le
      · exact le_rfl
  have hF2_nn (w : (ZMod q)ˣ) : 0 ≤ F2 w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (sq_nonneg _) (radWeightQ_pos _ _ _ _ _).le
      · exact le_rfl
  have hF_prod (w : (ZMod q)ˣ) :
      F1 w * F2 w =
        ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          ∑ k ∈ K_box, ∑ l ∈ K_box,
            if bilValid scale c u v ε w r r' k l then
              gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
            else 0 := by
    unfold F1 F2
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    unfold bilValid
    by_cases h1 : r ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * v : ℕ) : ℤ)] ∧
        r + (c : ℤ) * k ≡ ε * (scale : ℤ) * unitRep w [ZMOD ((c * u : ℕ) : ℤ)]
    · by_cases h2 : r' ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * v : ℕ) : ℤ)] ∧
          r' + (c : ℤ) * l ≡ -ε * (scale : ℤ) * unitRep w⁻¹ [ZMOD ((c * u : ℕ) : ℤ)]
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2.1, h2.2⟩]; ring
      · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun h => h2 ⟨h.2.2.1, h.2.2.2⟩)]
    · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]
  have hx_int (w : (ZMod q)ˣ) (y : ℝ) (hy : y ∈ Set.Icc a b) :
      (∫ x, R15Gram.mixedKernel s s q w y x) ≤
        y * heightK * Z ^ 2 * (2 * heightK / (q : ℝ)) * (F1 w * F2 w) := by
    have hypos : 0 < y := ha.trans_le hy.1
    set Lx : ℝ := heightK / (q : ℝ)
    let Mval : ℝ := y * heightK * Z ^ 2 * (F1 w * F2 w)
    have hMval_nn : 0 ≤ Mval := mul_nonneg (by positivity) (mul_nonneg (hF1_nn w) (hF2_nn w))
    let maj (x : ℝ) : ℝ := (Set.Icc (-Lx) Lx).indicator (fun _ => Mval) x
    have hint_k := R15Gram.mixed_integrable ha hs_cont hs_cont hs_supp hs_supp w hypos
    have hint_maj : Integrable maj :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hmono : (∫ x, R15Gram.mixedKernel s s q w y x) ≤ ∫ x, maj x := by
      refine integral_mono hint_k hint_maj fun x => ?_
      by_cases hpos : 0 < R15Gram.mixedKernel s s q w y x
      · set Δ := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
        have hΔpos : 0 < Δ := by unfold Δ; positivity
        have hyΔ : y / Δ ∈ Set.Icc a b := by
          by_contra hne
          have h0 := hs_supp (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))
            (by rw [R15Gram.point_im _ (div_pos hypos hΔpos)]; exact hne)
          change 0 < ‖s _‖ * ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ at hpos
          simp [h0] at hpos
        have hret := R15.return_of_band ha hqpos hK1 hba hy hyΔ
        have hx1 : |x| ≤ Lx := by
          have h1 := hret.hx; rw [abs_mul, abs_of_pos hqpos] at h1; exact (le_div_iff₀' hqpos).mpr h1
        have hx2 : |x / Δ| ≤ Lx := by
          have h1 := hret.ht; rw [abs_mul, abs_of_pos hqpos] at h1; exact (le_div_iff₀' hqpos).mpr h1
        have hΔ_inv : Δ⁻¹ ≤ heightK ^ 2 := by
          have h1 : y / Δ ≤ heightK ^ 2 * y :=
            hyΔ.2.trans (hba.trans (mul_le_mul_of_nonneg_left hy.1 (sq_nonneg heightK)))
          rw [div_eq_mul_inv] at h1
          exact le_of_mul_le_mul_left (show y * Δ⁻¹ ≤ y * heightK ^ 2 by linarith) hypos
        have hsqrt_prod : Real.sqrt y * Real.sqrt (y / Δ) ≤ y * heightK := by
          rw [Real.sqrt_div hypos.le, mul_div_assoc', ← sq (Real.sqrt y), Real.sq_sqrt hypos.le, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ hypos.le
          rw [← Real.sqrt_inv]
          exact (Real.sqrt_le_sqrt hΔ_inv).trans_eq (Real.sqrt_sq (by linarith))
        obtain ⟨k₁, hk₁⟩ := shift_sub_unitRep_div w
        obtain ⟨k₂, hk₂⟩ := shift_sub_unitRep_div w⁻¹
        have hs1_eq : s (R15Gram.point (x - R15Gram.shift q w) y) =
            s (R15Gram.point (x - (unitRep w : ℝ) / (q : ℝ)) y) := by
          have harg : x - R15Gram.shift q w = (x - (unitRep w : ℝ) / (q : ℝ)) + ((-k₁ : ℤ) : ℝ) := by
            push_cast; linarith
          rw [harg]; exact packet_point_add_int_scale _ _ _ _ _ _ (-k₁) hypos
        have hs2_eq : s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ)) =
            s (R15Gram.point (-(x / Δ) - (-1 : ℤ) * (unitRep w⁻¹ : ℝ) / (q : ℝ)) (y / Δ)) := by
          have harg : R15Gram.shift q w⁻¹ - x / Δ =
              (-(x / Δ) - ((-1 : ℤ) : ℝ) * (unitRep w⁻¹ : ℝ) / (q : ℝ)) + (k₂ : ℝ) := by
            push_cast; rw [neg_mul, one_mul, neg_div, sub_neg_eq_add]; linarith
          rw [harg]; exact packet_point_add_int_scale _ _ _ _ _ _ k₂ (div_pos hypos hΔpos)
        have hb1 : ‖s (R15Gram.point (x - R15Gram.shift q w) y)‖ ≤ Real.sqrt y * Z * F1 w := by
          rw [hs1_eq]
          have hpk := bilDiff_packet_bound_U_scale (α := α) (β := β)
            (z := x - (1 : ℤ) * (unitRep w : ℝ) / (q : ℝ))
            (ε := ε) hU₀ hscale hu1 hu2 hv1 hv2 hB hNsc hN2 hKχ hKw hU hd hypos
            hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
          have hgrid := grid_sum_le_rk_sum_U_scale (B := B) (N₀ := N₀) (x := x) (ε := ε) (sgn := 1) w
            hU₀ hscale hc hu1 hu2 hv1 hv2 hN1 hε (by decide) hx1
          simp only [Int.cast_one, one_mul, mul_one] at hpk hgrid
          exact hpk.trans (mul_le_mul_of_nonneg_left hgrid (mul_nonneg (Real.sqrt_nonneg y) hZ_nn))
        have hb2 : ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ ≤
            Real.sqrt (y / Δ) * Z * F2 w := by
          rw [hs2_eq]
          have hpk := bilDiff_packet_bound_U_scale (α := α) (β := β)
            (z := -(x / Δ) - (-1 : ℤ) * (unitRep w⁻¹ : ℝ) / (q : ℝ))
            (ε := ε) hU₀ hscale hu1 hu2 hv1 hv2 hB hNsc hN2 hKχ hKw hU hd (div_pos hypos hΔpos)
            hχ hχ_supp hχ_deriv hW₁ hW₁_supp hW₁_deriv hW₂ hW₂_supp hW₂_deriv
          have hgrid := grid_sum_le_rk_sum_U_scale (B := B) (N₀ := N₀) (x := -(x / Δ)) (ε := ε) (sgn := -1) w⁻¹
            hU₀ hscale hc hu1 hu2 hv1 hv2 hN1 hε (by decide) (by simpa only [abs_neg, Lx, q] using hx2)
          have heq_f2 :
              (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ k ∈ K_box,
                if r ≡ ε * (scale : ℤ) * -1 * unitRep w⁻¹ [ZMOD ((c * v : ℕ) : ℤ)] ∧
                   r + (c : ℤ) * k ≡ ε * (scale : ℤ) * -1 * unitRep w⁻¹ [ZMOD ((c * u : ℕ) : ℤ)] then
                  gapWeightU B U₀ k ^ 2 * radWeightQ N₀ scale c Q_pair r
                else 0) = F2 w := by
            unfold F2; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
            have hneg : ε * (scale : ℤ) * -1 * unitRep w⁻¹ = -ε * (scale : ℤ) * unitRep w⁻¹ := by ring
            rw [hneg]
          dsimp only at hgrid; rw [heq_f2] at hgrid
          exact hpk.trans (mul_le_mul_of_nonneg_left hgrid (mul_nonneg (Real.sqrt_nonneg _) hZ_nn))
        unfold maj; rw [Set.indicator_of_mem (abs_le.mp hx1)]
        change ‖s (R15Gram.point (x - R15Gram.shift q w) y)‖ *
            ‖s (R15Gram.point (R15Gram.shift q w⁻¹ - x / Δ) (y / Δ))‖ ≤ Mval
        calc
          _ ≤ (Real.sqrt y * Z * F1 w) * (Real.sqrt (y / Δ) * Z * F2 w) :=
            mul_le_mul hb1 hb2 (norm_nonneg _) ((norm_nonneg _).trans hb1)
          _ = (Real.sqrt y * Real.sqrt (y / Δ)) * (Z ^ 2 * (F1 w * F2 w)) := by ring
          _ ≤ (y * heightK) * (Z ^ 2 * (F1 w * F2 w)) :=
            mul_le_mul_of_nonneg_right hsqrt_prod (mul_nonneg (sq_nonneg Z) (mul_nonneg (hF1_nn w) (hF2_nn w)))
          _ = Mval := by unfold Mval; ring
      · exact (le_of_not_gt hpos).trans (Set.indicator_nonneg (fun _ _ => hMval_nn) x)
    refine hmono.trans ?_
    have hLx_nn : 0 ≤ Lx := by unfold Lx; positivity
    unfold maj
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    unfold Mval Lx; ring_nf; exact le_rfl
  have hy_int (w : (ZMod q)ˣ) :
      (∫ y in Set.Icc a b, (y ^ 2)⁻¹ * ∫ x, R15Gram.mixedKernel s s q w y x) ≤
        36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_pair)⁻¹ * (F1 w * F2 w) := by
    have hf := R15Gram.mixed_orbital_integrable ha hs_cont hs_cont hs_supp hs_supp w
    set Cw : ℝ := heightK * Z ^ 2 * (2 * heightK / (q : ℝ)) * (F1 w * F2 w)
    have hcont_inv : ContinuousOn (fun y : ℝ => y⁻¹) (Set.Icc a b) :=
      continuousOn_inv₀.mono fun y hy => (ha.trans_le hy.1).ne'
    have hint_inv : IntegrableOn (fun y : ℝ => Cw * y⁻¹) (Set.Icc a b) :=
      (continuousOn_const.mul hcont_inv).integrableOn_Icc
    have hmono_y :
        (∫ y in Set.Icc a b, (y ^ 2)⁻¹ * ∫ x, R15Gram.mixedKernel s s q w y x) ≤
          ∫ y in Set.Icc a b, Cw * y⁻¹ := by
      refine integral_mono_ae hf hint_inv ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hypos : 0 < y := ha.trans_le hy.1
      refine (mul_le_mul_of_nonneg_left (hx_int w y hy) (by positivity)).trans_eq ?_
      unfold Cw; field_simp [hypos.ne', hqpos.ne']
    have hlog_eq : (∫ y in Set.Icc a b, y⁻¹) = Real.log (b / a) := by
      have h1 : (∫ y in Set.Icc a b, y⁻¹) = ∫ y in a..b, y⁻¹ := by
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
      rw [h1]
      have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt Real.log y⁻¹ y := fun y hy => by
        rw [Set.uIcc_of_le hab] at hy; exact Real.hasDerivAt_log (ha.trans_le hy.1).ne'
      have hint : IntervalIntegrable (fun y : ℝ => y⁻¹) volume a b :=
        (continuousOn_id.inv₀ fun y hy => by
          rw [Set.uIcc_of_le hab] at hy; exact (ha.trans_le hy.1).ne').intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_div (ha.trans_le hab).ne' ha.ne']
    refine hmono_y.trans ?_
    rw [integral_const_mul, hlog_eq]
    have hq_inv : (q : ℝ)⁻¹ ≤ ((c : ℝ) * Q_pair)⁻¹ := inv_anti₀ (by positivity) hq_ge
    have hK_le : heightK ^ 2 ≤ heightK ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hK1
    have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
    have hF_nn : 0 ≤ F1 w * F2 w := mul_nonneg (hF1_nn w) (hF2_nn w)
    calc Cw * Real.log (b / a)
        = Real.log (b / a) * (2 * heightK ^ 2) * Z ^ 2 * (q : ℝ)⁻¹ * (F1 w * F2 w) := by
          unfold Cw; rw [div_eq_mul_inv]; ring
      _ ≤ 18 * (2 * heightK ^ 3) * Z ^ 2 * ((c : ℝ) * Q_pair)⁻¹ * (F1 w * F2 w) := by gcongr
      _ = 36 * heightK ^ 3 * Z ^ 2 * ((c : ℝ) * Q_pair)⁻¹ * (F1 w * F2 w) := by ring
  unfold R15.costAt
  refine (Finset.sum_le_sum fun w _ => hy_int w).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun w _ => hF_prod w

/-! ### 3. Pair-averaged counting Cases A, B, C1, C2 for `scale ≥ 1` -/

theorem card_units_bilValid_scale_le {scale c u v : ℕ} {ε : ℤ} [NeZero (c * u * v)]
    (hscale : 1 ≤ scale) (hc : 1 ≤ c) (hcop : u.Coprime v) (hε : |ε| = 1) (r r' k l : ℤ) :
    ((Finset.univ : Finset (ZMod (c * u * v))ˣ).filter
      (fun w => bilValid scale c u v ε w r r' k l)).card ≤ scale := by
  refine (Finset.card_le_card ?_).trans (card_units_congruence_le (r := r) (s := r + (c : ℤ) * k) hc hcop hscale hε)
  intro w hw
  have h := (Finset.mem_filter.mp hw).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, h.1, h.2.1⟩

theorem natAbs_Mv_scale_le {scale : ℕ} {R_max r r' : ℤ} (hR : 0 ≤ R_max)
    (hr : r ∈ Finset.Icc (-R_max) R_max) (hr' : r' ∈ Finset.Icc (-R_max) R_max) :
    (r * r' + (scale : ℤ) ^ 2).natAbs ≤ R_max.toNat ^ 2 + scale ^ 2 := by
  have h1 := abs_le.mpr (Finset.mem_Icc.mp hr)
  have h2 := abs_le.mpr (Finset.mem_Icc.mp hr')
  have hR_eq : (R_max.toNat : ℤ) = R_max := Int.toNat_of_nonneg hR
  have hna1 : r.natAbs ≤ R_max.toNat := by
    have : (r.natAbs : ℤ) ≤ R_max := by simpa [Int.natCast_natAbs] using h1
    omega
  have hna2 : r'.natAbs ≤ R_max.toNat := by
    have : (r'.natAbs : ℤ) ≤ R_max := by simpa [Int.natCast_natAbs] using h2
    omega
  have hprod : (r * r').natAbs ≤ R_max.toNat ^ 2 := by
    rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hna1 hna2
  have htri := Int.natAbs_add_le (r * r') ((scale : ℤ) ^ 2)
  have hsc : ((scale : ℤ) ^ 2).natAbs = scale ^ 2 := by
    rw [show ((scale : ℤ) ^ 2) = ((scale ^ 2 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
  omega

theorem natAbs_Mu_scale_le {U₀ scale c : ℕ} {R_max r r' k l : ℤ}
    (hR : 4 * (c : ℤ) * (U₀ : ℤ) ≤ R_max)
    (hr : r ∈ Finset.Icc (-R_max) R_max) (hr' : r' ∈ Finset.Icc (-R_max) R_max)
    (hk : k ∈ Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ)))
    (hl : l ∈ Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))) :
    ((r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2).natAbs ≤
      4 * R_max.toNat ^ 2 + scale ^ 2 := by
  have hR_nn : 0 ≤ R_max := le_trans (by positivity) hR
  have hr1 := Finset.mem_Icc.mp hr
  have hr2 := Finset.mem_Icc.mp hr'
  have hk1 := Finset.mem_Icc.mp hk
  have hl1 := Finset.mem_Icc.mp hl
  have hck : |(c : ℤ) * k| ≤ R_max := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg c)]
    have hka : |k| ≤ 4 * (U₀ : ℤ) := abs_le.mpr hk1
    calc (c : ℤ) * |k| ≤ (c : ℤ) * (4 * (U₀ : ℤ)) := mul_le_mul_of_nonneg_left hka (Int.natCast_nonneg c)
      _ = 4 * (c : ℤ) * (U₀ : ℤ) := by ring
      _ ≤ R_max := hR
  have hcl : |(c : ℤ) * l| ≤ R_max := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg c)]
    have hla : |l| ≤ 4 * (U₀ : ℤ) := abs_le.mpr hl1
    calc (c : ℤ) * |l| ≤ (c : ℤ) * (4 * (U₀ : ℤ)) := mul_le_mul_of_nonneg_left hla (Int.natCast_nonneg c)
      _ = 4 * (c : ℤ) * (U₀ : ℤ) := by ring
      _ ≤ R_max := hR
  have hR_eq : (R_max.toNat : ℤ) = R_max := Int.toNat_of_nonneg hR_nn
  have hs1 : (r + (c : ℤ) * k).natAbs ≤ 2 * R_max.toNat := by
    have h1 : |r + (c : ℤ) * k| ≤ 2 * R_max := by
      have := abs_add_le r ((c : ℤ) * k); have := abs_le.mpr hr1; linarith
    have h2 : ((r + (c : ℤ) * k).natAbs : ℤ) ≤ 2 * R_max := by simpa [Int.natCast_natAbs] using h1
    omega
  have hs2 : (r' + (c : ℤ) * l).natAbs ≤ 2 * R_max.toNat := by
    have h1 : |r' + (c : ℤ) * l| ≤ 2 * R_max := by
      have := abs_add_le r' ((c : ℤ) * l); have := abs_le.mpr hr2; linarith
    have h2 : ((r' + (c : ℤ) * l).natAbs : ℤ) ≤ 2 * R_max := by simpa [Int.natCast_natAbs] using h1
    omega
  have hprod : ((r + (c : ℤ) * k) * (r' + (c : ℤ) * l)).natAbs ≤ 4 * R_max.toNat ^ 2 := by
    rw [Int.natAbs_mul]
    calc _ ≤ (2 * R_max.toNat) * (2 * R_max.toNat) := Nat.mul_le_mul hs1 hs2
      _ = 4 * R_max.toNat ^ 2 := by ring
  have htri := Int.natAbs_add_le ((r + (c : ℤ) * k) * (r' + (c : ℤ) * l)) ((scale : ℤ) ^ 2)
  have hsc : ((scale : ℤ) ^ 2).natAbs = scale ^ 2 := by
    rw [show ((scale : ℤ) ^ 2) = ((scale ^ 2 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
  omega

theorem bilDiff_pairs_scale_caseA_le {U₀ scale c X τ_div : ℕ} {B N₀ : ℝ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c) (hB1 : 1 ≤ B) (hN1 : 1 ≤ N₀)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2)
    (εp : (ℕ × ℕ) → ℤ) (hεp : ∀ p ∈ Pairs, |εp p| = 1)
    (hX2 : 4 * (⌈64 * heightK * (scale : ℝ) * (c : ℝ) * (U₀ : ℝ) ^ 2⌉).toNat ^ 2 + scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_pair : ℝ := (U₀ : ℝ) ^ 2
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
    let R_star : ℝ := 32 * (scale : ℝ) * (c : ℝ) * Q_pair / N₀
    (∑ p ∈ Pairs,
      if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        ∑ w : (ZMod (c * p.1 * p.2))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
              else 0
      else 0) ≤
    (scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 *
      ((if c ∣ scale ^ 2 then 2 * (4 * heightK * (scale : ℝ) + 1 + 8 * R_star) else 0) +
        (if c ≤ 2 * scale ^ 2 then 2 * (τ_div : ℝ) else 0) +
        36 * heightK ^ 2 * (scale : ℝ) ^ 2 * (τ_div : ℝ) / (c : ℝ) +
        288 * heightK * (scale : ℝ) * (τ_div : ℝ) * (R_star / (c : ℝ)) +
        512 * (τ_div : ℝ) * (R_star ^ 2 / (c : ℝ))) := by
  intro Q_pair R_max K_box R_star
  have hK1 := one_le_heightK
  have hNpos : 0 < N₀ := by linarith
  have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hQpos : 0 < Q_pair := by unfold Q_pair; positivity
  have hRmax_nn : 0 ≤ R_max := Int.ceil_nonneg (by positivity)
  have hR_ge : 4 * (c : ℤ) * (U₀ : ℤ) ≤ R_max := by
    have h1 : (4 * (c : ℤ) * (U₀ : ℤ) : ℝ) ≤ 64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair := by
      unfold Q_pair; push_cast
      have hU12 : (U₀ : ℝ) ≤ (U₀ : ℝ) ^ 2 := by nlinarith
      have h4_64 : (4 : ℝ) ≤ 64 * heightK * (scale : ℝ) := by nlinarith
      calc 4 * (c : ℝ) * (U₀ : ℝ) ≤ (64 * heightK * (scale : ℝ)) * (c : ℝ) * (U₀ : ℝ) ^ 2 := by gcongr
        _ = 64 * heightK * (scale : ℝ) * (c : ℝ) * (U₀ : ℝ) ^ 2 := by ring
    exact_mod_cast h1.trans (Int.le_ceil _)
  set RR : Finset (ℤ × ℤ) := Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max
  set KK : Finset (ℤ × ℤ) := K_box ×ˢ K_box
  let cntA (r r' k l : ℤ) : ℝ :=
    ∑ p ∈ Pairs,
      if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter fun w =>
          bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
          r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
          (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0).card : ℝ)
      else 0
  have hcnt_le (r r' k l : ℤ) (hr : r ∈ Finset.Icc (-R_max) R_max) (hr' : r' ∈ Finset.Icc (-R_max) R_max)
      (hk : k ∈ K_box) (hl : l ∈ K_box) :
      cntA r r' k l ≤
        if ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0 then
          (scale : ℝ) * (τ_div : ℝ) ^ 2
        else 0 := by
    unfold cntA
    by_cases hcond : ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0
    · rw [ite_eq_left hcond]
      by_cases hMu0 : (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0
      · have h0 : ∀ p ∈ Pairs,
            (if hq : c * p.1 * p.2 ≠ 0 then
              haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
              (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter fun w =>
                bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0).card : ℝ)
            else 0) = 0 := fun p _ => by
          split_ifs with hq
          · simp [hMu0]
          · rfl
        rw [Finset.sum_eq_zero h0]; positivity
      · set Mv : ℕ := (r * r' + (scale : ℤ) ^ 2).natAbs
        set Mu : ℕ := ((r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2).natAbs
        have hMv_pos : 0 < Mv := Int.natAbs_pos.mpr hcond.2
        have hMu_pos : 0 < Mu := Int.natAbs_pos.mpr hMu0
        have hMv_X : Mv ≤ X := (natAbs_Mv_scale_le hRmax_nn hr hr').trans (by dsimp only [R_max, Q_pair]; omega)
        have hMu_X : Mu ≤ X := (natAbs_Mu_scale_le hR_ge hr hr' hk hl).trans hX2
        let Act := Pairs.filter (fun p => p.1 ∣ Mu ∧ p.2 ∣ Mv)
        have hper_p (p : ℕ × ℕ) (hp : p ∈ Pairs) :
            (if hq : c * p.1 * p.2 ≠ 0 then
              haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
              (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter fun w =>
                bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0).card : ℝ)
            else 0) ≤ if p ∈ Act then (scale : ℝ) else 0 := by
          split_ifs with hq hact
          · have : NeZero (c * p.1 * p.2) := ⟨hq⟩
            have hpr := hPairs p hp
            have hle := card_units_bilValid_scale_le (ε := εp p) hscale hc hpr.2.2.2.2 (hεp p hp) r r' k l
            have hsub : (Finset.univ.filter fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0) ⊆
                Finset.univ.filter (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l) :=
              fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
            exact_mod_cast (Finset.card_le_card hsub).trans hle
          · have : NeZero (c * p.1 * p.2) := ⟨hq⟩
            suffices hempty : (Finset.univ.filter fun w : (ZMod (c * p.1 * p.2))ˣ =>
                bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0) = ∅ by
              rw [hempty, Finset.card_empty, Nat.cast_zero]
            refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => hact ?_
            have hv := (Finset.mem_filter.mp hw).2.1
            have hd_v : p.2 ∣ Mv := by
              have h1 := bilValid_dvd_rr' (hεp p hp) hv
              have h2 : (p.2 : ℤ) ∣ r * r' + (scale : ℤ) ^ 2 := dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ h1
              exact Int.natCast_dvd.mp h2
            have hd_u : p.1 ∣ Mu := by
              have h1 := bilValid_dvd_ss' (hεp p hp) hv
              have h2 : (p.1 : ℤ) ∣ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 :=
                dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ h1
              exact Int.natCast_dvd.mp h2
            exact Finset.mem_filter.mpr ⟨hp, hd_u, hd_v⟩
          · positivity
          · exact le_rfl
        have hAct_sub : Act ⊆ Mu.divisors ×ˢ Mv.divisors := fun p hp => by
          have hm := Finset.mem_filter.mp hp
          exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hm.2.1, hMu_pos.ne'⟩,
            Nat.mem_divisors.mpr ⟨hm.2.2, hMv_pos.ne'⟩⟩
        have hAct_card : (Act.card : ℝ) ≤ (τ_div : ℝ) ^ 2 := by
          have h1 : Act.card ≤ Mu.divisors.card * Mv.divisors.card := by
            rw [← Finset.card_product]; exact Finset.card_le_card hAct_sub
          have h2 : Mu.divisors.card * Mv.divisors.card ≤ τ_div * τ_div :=
            Nat.mul_le_mul (hτ Mu hMu_pos hMu_X) (hτ Mv hMv_pos hMv_X)
          rw [sq]; exact_mod_cast h1.trans h2
        calc ∑ p ∈ Pairs, _ ≤ ∑ p ∈ Pairs, if p ∈ Act then (scale : ℝ) else 0 := Finset.sum_le_sum hper_p
          _ = (Act.card : ℝ) * (scale : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, nsmul_eq_mul]
          _ ≤ (τ_div : ℝ) ^ 2 * (scale : ℝ) := mul_le_mul_of_nonneg_right hAct_card (Nat.cast_nonneg _)
          _ = (scale : ℝ) * (τ_div : ℝ) ^ 2 := by ring
    · rw [ite_eq_right hcond]
      refine Finset.sum_nonpos fun p hp => ?_
      split_ifs with hq
      · have : NeZero (c * p.1 * p.2) := ⟨hq⟩
        suffices hempty : (Finset.univ.filter fun w : (ZMod (c * p.1 * p.2))ˣ =>
            bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
            r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0) = ∅ by
          rw [hempty, Finset.card_empty, Nat.cast_zero]
        refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => hcond ?_
        have hwm := (Finset.mem_filter.mp hw).2
        have h1 := bilValid_dvd_rr' (hεp p hp) hwm.1
        exact ⟨dvd_trans ⟨(p.2 : ℤ), by push_cast; ring⟩ h1, hwm.2.1⟩
      · exact le_rfl
  have hswap :
      (∑ p ∈ Pairs,
        if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0
        else 0) =
      ∑ rr ∈ RR, ∑ kl ∈ KK,
        cntA rr.1 rr.2 kl.1 kl.2 *
          (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2 *
            radWeightQ N₀ scale c Q_pair rr.1 * radWeightQ N₀ scale c Q_pair rr.2) := by
    have hper_p (p : ℕ × ℕ) :
        (if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0
        else 0) =
        ∑ rr ∈ RR, ∑ kl ∈ KK,
          (if hq : c * p.1 * p.2 ≠ 0 then
            haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
            (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter fun w =>
              bilValid scale c p.1 p.2 (εp p) w rr.1 rr.2 kl.1 kl.2 ∧
              rr.1 * rr.2 + (scale : ℤ) ^ 2 ≠ 0 ∧
              (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) + (scale : ℤ) ^ 2 ≠ 0).card : ℝ)
          else 0) *
          (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2 *
            radWeightQ N₀ scale c Q_pair rr.1 * radWeightQ N₀ scale c Q_pair rr.2) := by
      split_ifs with hq
      · have : NeZero (c * p.1 * p.2) := ⟨hq⟩
        have hprod : ∀ w : (ZMod (c * p.1 * p.2))ˣ,
            (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 ≠ 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0) =
            ∑ rr ∈ RR, ∑ kl ∈ KK,
              if bilValid scale c p.1 p.2 (εp p) w rr.1 rr.2 kl.1 kl.2 ∧
                  rr.1 * rr.2 + (scale : ℤ) ^ 2 ≠ 0 ∧
                  (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) + (scale : ℤ) ^ 2 ≠ 0 then
                gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2 *
                  radWeightQ N₀ scale c Q_pair rr.1 * radWeightQ N₀ scale c Q_pair rr.2
              else 0 := fun w => by
          unfold RR KK; rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
          rw [Finset.sum_product]
        simp_rw [hprod]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rr _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kl _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · simp
    simp_rw [hper_p]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rr _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kl _ => ?_
    unfold cntA; rw [Finset.sum_mul]
  rw [hswap]
  have hle1 :
      (∑ rr ∈ RR, ∑ kl ∈ KK,
        cntA rr.1 rr.2 kl.1 kl.2 *
          (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2 *
            radWeightQ N₀ scale c Q_pair rr.1 * radWeightQ N₀ scale c Q_pair rr.2)) ≤
      (scale : ℝ) * (τ_div : ℝ) ^ 2 * (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 *
        (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
          if ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0 then
            radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
          else 0) := by
    have hstep :
        (∑ rr ∈ RR, ∑ kl ∈ KK,
          cntA rr.1 rr.2 kl.1 kl.2 *
            (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2 *
              radWeightQ N₀ scale c Q_pair rr.1 * radWeightQ N₀ scale c Q_pair rr.2)) ≤
        ∑ rr ∈ RR, ∑ kl ∈ KK,
          (if ((c : ℤ) ∣ rr.1 * rr.2 + (scale : ℤ) ^ 2) ∧ rr.1 * rr.2 + (scale : ℤ) ^ 2 ≠ 0 then
            (scale : ℝ) * (τ_div : ℝ) ^ 2
          else 0) *
            (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2 *
              radWeightQ N₀ scale c Q_pair rr.1 * radWeightQ N₀ scale c Q_pair rr.2) := by
      refine Finset.sum_le_sum fun rr hrr => Finset.sum_le_sum fun kl hkl => ?_
      have hrrp := Finset.mem_product.mp hrr
      have hklp := Finset.mem_product.mp hkl
      exact mul_le_mul_of_nonneg_right (hcnt_le _ _ _ _ hrrp.1 hrrp.2 hklp.1 hklp.2)
        (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (radWeightQ_pos _ _ _ _ _).le) (radWeightQ_pos _ _ _ _ _).le)
    refine hstep.trans_eq ?_
    have hfact_kl :
        (∑ kl ∈ KK, gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2) =
          (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 := by
      unfold KK; rw [Finset.sum_product, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
    have hrr_eq : ∀ rr : ℤ × ℤ,
        (∑ kl ∈ KK,
          (if ((c : ℤ) ∣ rr.1 * rr.2 + (scale : ℤ) ^ 2) ∧ rr.1 * rr.2 + (scale : ℤ) ^ 2 ≠ 0 then
            (scale : ℝ) * (τ_div : ℝ) ^ 2 else 0) *
            (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2 *
              radWeightQ N₀ scale c Q_pair rr.1 * radWeightQ N₀ scale c Q_pair rr.2)) =
        ((scale : ℝ) * (τ_div : ℝ) ^ 2 * (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2) *
          (if ((c : ℤ) ∣ rr.1 * rr.2 + (scale : ℤ) ^ 2) ∧ rr.1 * rr.2 + (scale : ℤ) ^ 2 ≠ 0 then
            radWeightQ N₀ scale c Q_pair rr.1 * radWeightQ N₀ scale c Q_pair rr.2 else 0) := fun rr => by
      by_cases h : ((c : ℤ) ∣ rr.1 * rr.2 + (scale : ℤ) ^ 2) ∧ rr.1 * rr.2 + (scale : ℤ) ^ 2 ≠ 0
      · rw [ite_eq_left h, ite_eq_left h, ← hfact_kl, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl _ => by ring
      · simp [h]
    simp_rw [hrr_eq, ← Finset.mul_sum]
    unfold RR; rw [Finset.sum_product]
  have hgap := sum_gapWeightU_sq_le hU₀ hB1
  have hhyp := sum_radWeightQ_hyperbola_le (N₀ := N₀) (Q_lev := Q_pair) (scale := scale) (c := c)
    (R_max := R_max) hNpos hQpos hscale hc hRmax_nn (by dsimp only [R_max, Q_pair]; omega) hτ
  have hgap_nn : 0 ≤ ∑ k ∈ K_box, gapWeightU B U₀ k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hhyp_nn : 0 ≤ ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
      if ((c : ℤ) ∣ r * r' + (scale : ℤ) ^ 2) ∧ r * r' + (scale : ℤ) ^ 2 ≠ 0 then
        radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r' else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (radWeightQ_pos _ _ _ _ _).le (radWeightQ_pos _ _ _ _ _).le
      · exact le_rfl
  refine hle1.trans ?_
  calc (scale : ℝ) * (τ_div : ℝ) ^ 2 * (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 * _
      ≤ (scale : ℝ) * (τ_div : ℝ) ^ 2 * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 * _ := by gcongr

theorem bilDiff_pairs_scale_caseB_le {U₀ scale c X τ_div : ℕ} {B N₀ : ℝ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2)
    (εp : (ℕ × ℕ) → ℤ) (hεp : ∀ p ∈ Pairs, |εp p| = 1)
    (hXsc : scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_pair : ℝ := (U₀ : ℝ) ^ 2
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
    (∑ p ∈ Pairs,
      if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        ∑ w : (ZMod (c * p.1 * p.2))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
              else 0
      else 0) ≤
    64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair := by
  intro Q_pair R_max K_box
  have hsc2_ne : (-(scale : ℤ) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (by omega))
  have hsc2_X : (-(scale : ℤ) ^ 2).natAbs ≤ X := by
    rw [Int.natAbs_neg, show ((scale : ℤ) ^ 2) = ((scale ^ 2 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
    exact hXsc
  have hper_p (p : ℕ × ℕ) (hp : p ∈ Pairs) :
      (if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        ∑ w : (ZMod (c * p.1 * p.2))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
              else 0
      else 0) ≤ 4 * (scale : ℝ) * (τ_div : ℝ) ^ 2 := by
    split_ifs with hq
    · have : NeZero (c * p.1 * p.2) := ⟨hq⟩
      have hpr := hPairs p hp
      set RR := Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max
      set KK := K_box ×ˢ K_box
      have hle_ind :
          (∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 = 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0) ≤
          ∑ rr ∈ RR, ∑ kl ∈ KK,
            if rr.1 * rr.2 = -(scale : ℤ) ^ 2 ∧ (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2 then
              (scale : ℝ)
            else 0 := by
        have hstep1 :
            (∑ w : (ZMod (c * p.1 * p.2))ˣ,
              ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
                ∑ k ∈ K_box, ∑ l ∈ K_box,
                  if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                      r * r' + (scale : ℤ) ^ 2 = 0 ∧
                      (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0 then
                    gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                      radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                  else 0) ≤
            ∑ w : (ZMod (c * p.1 * p.2))ˣ,
              ∑ rr ∈ RR, ∑ kl ∈ KK,
                if bilValid scale c p.1 p.2 (εp p) w rr.1 rr.2 kl.1 kl.2 ∧
                    rr.1 * rr.2 = -(scale : ℤ) ^ 2 ∧
                    (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2 then
                  (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun w _ => ?_
          unfold RR KK; rw [Finset.sum_product]
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => ?_
          rw [Finset.sum_product]
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          have hiff : (r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0) ↔
              (r * r' = -(scale : ℤ) ^ 2 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) = -(scale : ℤ) ^ 2) := by
            constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          split_ifs with h1 h2
          · have hg1 : gapWeightU B U₀ k ^ 2 ≤ 1 := pow_le_one₀ (gapWeightU_pos _ _ _).le (gapWeightU_le_one _ _ _)
            have hg2 : gapWeightU B U₀ l ^ 2 ≤ 1 := pow_le_one₀ (gapWeightU_pos _ _ _).le (gapWeightU_le_one _ _ _)
            have hr1 := radWeightQ_le_one N₀ scale c Q_pair r
            have hr2 := radWeightQ_le_one N₀ scale c Q_pair r'
            have h12 : gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 ≤ 1 :=
              (mul_le_mul hg1 hg2 (sq_nonneg _) zero_le_one).trans_eq (mul_one 1)
            have h34 : radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r' ≤ 1 :=
              (mul_le_mul hr1 hr2 (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans_eq (mul_one 1)
            exact (mul_le_mul h12 (radWeightQ_le_one _ _ _ _ _) (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans
              ((mul_one 1).le.trans_eq rfl) |> fun h123 =>
              (mul_le_mul h123 hr2 (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans_eq (mul_one 1)
          · exfalso; exact h2 ⟨h1.1, (hiff.mp h1.2).1, (hiff.mp h1.2).2⟩
          · exact zero_le_one
          · exact le_rfl
        refine hstep1.trans ?_
        rw [Finset.sum_comm]; refine Finset.sum_le_sum fun rr _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_le_sum fun kl _ => ?_
        by_cases heq : rr.1 * rr.2 = -(scale : ℤ) ^ 2 ∧
            (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2
        · rw [ite_eq_left heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsub : (Finset.univ.filter fun w : (ZMod (c * p.1 * p.2))ˣ =>
              bilValid scale c p.1 p.2 (εp p) w rr.1 rr.2 kl.1 kl.2 ∧
              rr.1 * rr.2 = -(scale : ℤ) ^ 2 ∧ (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2) ⊆
              Finset.univ.filter (fun w => bilValid scale c p.1 p.2 (εp p) w rr.1 rr.2 kl.1 kl.2) :=
            fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
          exact_mod_cast (Finset.card_le_card hsub).trans
            (card_units_bilValid_scale_le hscale hc hpr.2.2.2.2 (hεp p hp) rr.1 rr.2 kl.1 kl.2)
        · rw [ite_eq_right heq]
          exact Finset.sum_nonpos fun w _ => by rw [ite_eq_right (fun h => heq h.2)]
      refine hle_ind.trans ?_
      have hrr_card : ((RR.filter fun rr => rr.1 * rr.2 = -(scale : ℤ) ^ 2).card : ℝ) ≤ 2 * (τ_div : ℝ) := by
        exact_mod_cast card_int_mul_eq_le hsc2_ne hsc2_X hτ RR
      have hkl_card (rr : ℤ × ℤ) :
          ((KK.filter fun kl => (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2).card : ℝ) ≤
            2 * (τ_div : ℝ) := by
        set S1 := K_box.image (fun k => rr.1 + (c : ℤ) * k)
        set S2 := K_box.image (fun l => rr.2 + (c : ℤ) * l)
        have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hc).ne'
        have hinj : Set.InjOn (fun kl : ℤ × ℤ => (rr.1 + (c : ℤ) * kl.1, rr.2 + (c : ℤ) * kl.2))
            ((KK.filter fun kl => (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2) : Set (ℤ × ℤ)) :=
          fun a _ b _ hab => by
            obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab; dsimp only at h1 h2
            exact Prod.ext (mul_left_cancel₀ hc0 (by linarith)) (mul_left_cancel₀ hc0 (by linarith))
        have hsub : (KK.filter fun kl => (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2).image
            (fun kl : ℤ × ℤ => (rr.1 + (c : ℤ) * kl.1, rr.2 + (c : ℤ) * kl.2)) ⊆
            (S1 ×ˢ S2).filter fun ss => ss.1 * ss.2 = -(scale : ℤ) ^ 2 := by
          intro ss hss
          obtain ⟨kl, hkl, rfl⟩ := Finset.mem_image.mp hss
          have hklf := Finset.mem_filter.mp hkl
          have hklp := Finset.mem_product.mp hklf.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hklp.1,
            Finset.mem_image_of_mem _ hklp.2⟩, hklf.2⟩
        have hle_n : (KK.filter fun kl => (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2).card ≤
            2 * τ_div := by
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card hsub).trans (card_int_mul_eq_le hsc2_ne hsc2_X hτ (S1 ×ˢ S2))
        exact_mod_cast hle_n
      have hinner (rr : ℤ × ℤ) :
          (∑ kl ∈ KK, if rr.1 * rr.2 = -(scale : ℤ) ^ 2 ∧
              (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2 then (scale : ℝ) else 0) ≤
          if rr.1 * rr.2 = -(scale : ℤ) ^ 2 then 2 * (scale : ℝ) * (τ_div : ℝ) else 0 := by
        by_cases h : rr.1 * rr.2 = -(scale : ℤ) ^ 2
        · rw [ite_eq_left h]
          have heq : (∑ kl ∈ KK, if rr.1 * rr.2 = -(scale : ℤ) ^ 2 ∧
              (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2 then (scale : ℝ) else 0) =
              ((KK.filter fun kl => (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) = -(scale : ℤ) ^ 2).card : ℝ) * (scale : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 3; ext kl; simp [h]
          rw [heq]
          exact (mul_le_mul_of_nonneg_right (hkl_card rr) (Nat.cast_nonneg _)).trans_eq (by ring)
        · rw [ite_eq_right h]; simp [h]
      refine (Finset.sum_le_sum fun rr _ => hinner rr).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ (2 * (τ_div : ℝ)) * (2 * (scale : ℝ) * (τ_div : ℝ)) :=
            mul_le_mul_of_nonneg_right hrr_card (by positivity)
        _ = 4 * (scale : ℝ) * (τ_div : ℝ) ^ 2 := by ring
    · positivity
  have hPcard : (Pairs.card : ℝ) ≤ 16 * Q_pair := by
    have hsub : Pairs ⊆ Finset.Icc U₀ (4 * U₀) ×ˢ Finset.Icc U₀ (4 * U₀) := fun p hp => by
      have h := hPairs p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2.1⟩⟩
    have hc_n : Pairs.card ≤ (3 * U₀ + 1) * (3 * U₀ + 1) := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, Nat.card_Icc, show 4 * U₀ + 1 - U₀ = 3 * U₀ + 1 by omega]
    have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
    have hcR : (Pairs.card : ℝ) ≤ (3 * (U₀ : ℝ) + 1) * (3 * (U₀ : ℝ) + 1) := by exact_mod_cast hc_n
    unfold Q_pair; nlinarith
  refine (Finset.sum_le_sum hper_p).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (Pairs.card : ℝ) * (4 * (scale : ℝ) * (τ_div : ℝ) ^ 2)
      ≤ (16 * Q_pair) * (4 * (scale : ℝ) * (τ_div : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hPcard (by positivity)
    _ = 64 * (scale : ℝ) * (τ_div : ℝ) ^ 2 * Q_pair := by ring

theorem bilDiff_pairs_scale_caseC1_le {U₀ scale c X τ_div : ℕ} {B N₀ : ℝ}
    (hU₀ : 1 ≤ U₀) (hscale : 1 ≤ scale) (hc : 1 ≤ c) (hB1 : 1 ≤ B)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2)
    (εp : (ℕ × ℕ) → ℤ) (hεp : ∀ p ∈ Pairs, |εp p| = 1)
    (hX2 : 4 * (⌈64 * heightK * (scale : ℝ) * (c : ℝ) * (U₀ : ℝ) ^ 2⌉).toNat ^ 2 + scale ^ 2 ≤ X)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ τ_div) :
    let Q_pair : ℝ := (U₀ : ℝ) ^ 2
    let R_max : ℤ := ⌈64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair⌉
    let K_box : Finset ℤ := Finset.Icc (-(4 * (U₀ : ℤ))) (4 * (U₀ : ℤ))
    (∑ p ∈ Pairs,
      if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        ∑ w : (ZMod (c * p.1 * p.2))ˣ,
          ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
            ∑ k ∈ K_box, ∑ l ∈ K_box,
              if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                  r * r' + (scale : ℤ) ^ 2 = 0 ∧
                  (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
              else 0
      else 0) ≤
    8 * (scale : ℝ) * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) := by
  intro Q_pair R_max K_box
  have hK1 := one_le_heightK
  have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hR_ge : 4 * (c : ℤ) * (U₀ : ℤ) ≤ R_max := by
    have h1 : (4 * (c : ℤ) * (U₀ : ℤ) : ℝ) ≤ 64 * heightK * (scale : ℝ) * (c : ℝ) * Q_pair := by
      unfold Q_pair; push_cast
      have hU12 : (U₀ : ℝ) ≤ (U₀ : ℝ) ^ 2 := by nlinarith
      have h4_64 : (4 : ℝ) ≤ 64 * heightK * (scale : ℝ) := by nlinarith
      calc 4 * (c : ℝ) * (U₀ : ℝ) ≤ (64 * heightK * (scale : ℝ)) * (c : ℝ) * (U₀ : ℝ) ^ 2 := by gcongr
        _ = 64 * heightK * (scale : ℝ) * (c : ℝ) * (U₀ : ℝ) ^ 2 := by ring
    exact_mod_cast h1.trans (Int.le_ceil _)
  have hsc2_ne : (-(scale : ℤ) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (by omega))
  have hsc2_X : (-(scale : ℤ) ^ 2).natAbs ≤ X := by
    rw [Int.natAbs_neg, show ((scale : ℤ) ^ 2) = ((scale ^ 2 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
    omega
  set RR := Finset.Icc (-R_max) R_max ×ˢ Finset.Icc (-R_max) R_max
  set KK := K_box ×ˢ K_box
  let cntC1 (r r' k l : ℤ) : ℝ :=
    ∑ p ∈ Pairs,
      if hq : c * p.1 * p.2 ≠ 0 then
        haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
        (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter fun w =>
          bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
          r * r' + (scale : ℤ) ^ 2 = 0 ∧
          (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0).card : ℝ)
      else 0
  have hcnt_le (r r' k l : ℤ) (hr : r ∈ Finset.Icc (-R_max) R_max) (hr' : r' ∈ Finset.Icc (-R_max) R_max)
      (hk : k ∈ K_box) (hl : l ∈ K_box) :
      cntC1 r r' k l ≤
        if r * r' = -(scale : ℤ) ^ 2 then 4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) else 0 := by
    unfold cntC1
    by_cases hrr : r * r' = -(scale : ℤ) ^ 2
    · rw [ite_eq_left hrr]
      by_cases hMu0 : (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 = 0
      · have h0 : ∀ p ∈ Pairs,
            (if hq : c * p.1 * p.2 ≠ 0 then
              haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
              (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter fun w =>
                bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 = 0 ∧
                (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0).card : ℝ)
            else 0) = 0 := fun p _ => by
          split_ifs with hq
          · simp [hMu0]
          · rfl
        rw [Finset.sum_eq_zero h0]; positivity
      · set Mu : ℕ := ((r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2).natAbs
        have hMu_pos : 0 < Mu := Int.natAbs_pos.mpr hMu0
        have hMu_X : Mu ≤ X := (natAbs_Mu_scale_le hR_ge hr hr' hk hl).trans hX2
        let Act := Pairs.filter (fun p => p.1 ∣ Mu)
        have hper_p (p : ℕ × ℕ) (hp : p ∈ Pairs) :
            (if hq : c * p.1 * p.2 ≠ 0 then
              haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
              (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter fun w =>
                bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 = 0 ∧
                (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0).card : ℝ)
            else 0) ≤ if p ∈ Act then (scale : ℝ) else 0 := by
          split_ifs with hq hact
          · have : NeZero (c * p.1 * p.2) := ⟨hq⟩
            have hpr := hPairs p hp
            have hsub : (Finset.univ.filter fun w : (ZMod (c * p.1 * p.2))ˣ =>
                bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0) ⊆
                Finset.univ.filter (fun w => bilValid scale c p.1 p.2 (εp p) w r r' k l) :=
              fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
            exact_mod_cast (Finset.card_le_card hsub).trans
              (card_units_bilValid_scale_le hscale hc hpr.2.2.2.2 (hεp p hp) r r' k l)
          · have : NeZero (c * p.1 * p.2) := ⟨hq⟩
            suffices hempty : (Finset.univ.filter fun w : (ZMod (c * p.1 * p.2))ˣ =>
                bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0) = ∅ by
              rw [hempty, Finset.card_empty, Nat.cast_zero]
            refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => hact ?_
            have hv := (Finset.mem_filter.mp hw).2.1
            have h1 := bilValid_dvd_ss' (hεp p hp) hv
            have hd_u : p.1 ∣ Mu := Int.natCast_dvd.mp (dvd_trans ⟨(c : ℤ), by push_cast; ring⟩ h1)
            exact Finset.mem_filter.mpr ⟨hp, hd_u⟩
          · positivity
          · exact le_rfl
        have hAct_sub : Act ⊆ Mu.divisors ×ˢ Finset.Icc U₀ (4 * U₀) := fun p hp => by
          have hm := Finset.mem_filter.mp hp
          have hpr := hPairs p hm.1
          exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hm.2, hMu_pos.ne'⟩,
            Finset.mem_Icc.mpr ⟨hpr.2.2.1, hpr.2.2.2.1⟩⟩
        have hAct_card : (Act.card : ℝ) ≤ 4 * (U₀ : ℝ) * (τ_div : ℝ) := by
          have h1 : Act.card ≤ Mu.divisors.card * (3 * U₀ + 1) := by
            refine (Finset.card_le_card hAct_sub).trans ?_
            rw [Finset.card_product, Nat.card_Icc, show 4 * U₀ + 1 - U₀ = 3 * U₀ + 1 by omega]
          have h2 : Act.card ≤ τ_div * (4 * U₀) := h1.trans (Nat.mul_le_mul (hτ Mu hMu_pos hMu_X) (by omega))
          have h3 : (Act.card : ℝ) ≤ (τ_div : ℝ) * (4 * (U₀ : ℝ)) := by exact_mod_cast h2
          linarith
        calc ∑ p ∈ Pairs, _ ≤ ∑ p ∈ Pairs, if p ∈ Act then (scale : ℝ) else 0 := Finset.sum_le_sum hper_p
          _ = (Act.card : ℝ) * (scale : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * (U₀ : ℝ) * (τ_div : ℝ)) * (scale : ℝ) := mul_le_mul_of_nonneg_right hAct_card (Nat.cast_nonneg _)
          _ = 4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) := by ring
    · rw [ite_eq_right hrr]
      refine Finset.sum_nonpos fun p _ => ?_
      split_ifs with hq
      · have : NeZero (c * p.1 * p.2) := ⟨hq⟩
        suffices hempty : (Finset.univ.filter fun w : (ZMod (c * p.1 * p.2))ˣ =>
            bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
            r * r' + (scale : ℤ) ^ 2 = 0 ∧ (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0) = ∅ by
          rw [hempty, Finset.card_empty, Nat.cast_zero]
        refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => hrr (by linarith [(Finset.mem_filter.mp hw).2.2.1])
      · exact le_rfl
  have hle_drop :
      (∑ p ∈ Pairs,
        if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 = 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0
        else 0) ≤
      ∑ rr ∈ RR, ∑ kl ∈ KK,
        cntC1 rr.1 rr.2 kl.1 kl.2 * (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2) := by
    have hstep1 : ∀ p ∈ Pairs,
        (if hq : c * p.1 * p.2 ≠ 0 then
          haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
          ∑ w : (ZMod (c * p.1 * p.2))ˣ,
            ∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 = 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0
        else 0) ≤
        ∑ rr ∈ RR, ∑ kl ∈ KK,
          (if hq : c * p.1 * p.2 ≠ 0 then
            haveI : NeZero (c * p.1 * p.2) := ⟨hq⟩
            (((Finset.univ : Finset (ZMod (c * p.1 * p.2))ˣ).filter fun w =>
              bilValid scale c p.1 p.2 (εp p) w rr.1 rr.2 kl.1 kl.2 ∧
              rr.1 * rr.2 + (scale : ℤ) ^ 2 = 0 ∧
              (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) + (scale : ℤ) ^ 2 ≠ 0).card : ℝ)
          else 0) * (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2) := fun p _ => by
      split_ifs with hq
      · have : NeZero (c * p.1 * p.2) := ⟨hq⟩
        have hprod : ∀ w : (ZMod (c * p.1 * p.2))ˣ,
            (∑ r ∈ Finset.Icc (-R_max) R_max, ∑ r' ∈ Finset.Icc (-R_max) R_max,
              ∑ k ∈ K_box, ∑ l ∈ K_box,
                if bilValid scale c p.1 p.2 (εp p) w r r' k l ∧
                    r * r' + (scale : ℤ) ^ 2 = 0 ∧
                    (r + (c : ℤ) * k) * (r' + (c : ℤ) * l) + (scale : ℤ) ^ 2 ≠ 0 then
                  gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                    radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                else 0) ≤
            ∑ rr ∈ RR, ∑ kl ∈ KK,
              if bilValid scale c p.1 p.2 (εp p) w rr.1 rr.2 kl.1 kl.2 ∧
                  rr.1 * rr.2 + (scale : ℤ) ^ 2 = 0 ∧
                  (rr.1 + (c : ℤ) * kl.1) * (rr.2 + (c : ℤ) * kl.2) + (scale : ℤ) ^ 2 ≠ 0 then
                gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2
              else 0 := fun w => by
          unfold RR KK; rw [Finset.sum_product]
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => ?_
          rw [Finset.sum_product]
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          split_ifs
          · have h1 := radWeightQ_le_one N₀ scale c Q_pair r
            have h2 := radWeightQ_le_one N₀ scale c Q_pair r'
            have h12 : radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r' ≤ 1 :=
              (mul_le_mul h1 h2 (radWeightQ_pos _ _ _ _ _).le zero_le_one).trans_eq (mul_one 1)
            calc gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 *
                  radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r'
                = (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2) *
                    (radWeightQ N₀ scale c Q_pair r * radWeightQ N₀ scale c Q_pair r') := by ring
              _ ≤ (gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left h12 (by positivity)
              _ = gapWeightU B U₀ k ^ 2 * gapWeightU B U₀ l ^ 2 := mul_one _
          · exact le_rfl
        refine (Finset.sum_le_sum fun w _ => hprod w).trans_eq ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rr _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kl _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · simp
    refine (Finset.sum_le_sum hstep1).trans_eq ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun rr _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun kl _ => ?_
    unfold cntC1; rw [Finset.sum_mul]
  refine hle_drop.trans ?_
  have hstep2 :
      (∑ rr ∈ RR, ∑ kl ∈ KK, cntC1 rr.1 rr.2 kl.1 kl.2 * (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2)) ≤
      4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) * (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 *
        ((RR.filter fun rr => rr.1 * rr.2 = -(scale : ℤ) ^ 2).card : ℝ) := by
    have h1 :
        (∑ rr ∈ RR, ∑ kl ∈ KK, cntC1 rr.1 rr.2 kl.1 kl.2 * (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2)) ≤
        ∑ rr ∈ RR, ∑ kl ∈ KK,
          (if rr.1 * rr.2 = -(scale : ℤ) ^ 2 then 4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) else 0) *
            (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2) := by
      refine Finset.sum_le_sum fun rr hrr => Finset.sum_le_sum fun kl hkl => ?_
      have hrrp := Finset.mem_product.mp hrr; have hklp := Finset.mem_product.mp hkl
      exact mul_le_mul_of_nonneg_right (hcnt_le _ _ _ _ hrrp.1 hrrp.2 hklp.1 hklp.2) (by positivity)
    refine h1.trans_eq ?_
    have hfact_kl : (∑ kl ∈ KK, gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2) =
        (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 := by
      unfold KK; rw [Finset.sum_product, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
    have hinner (rr : ℤ × ℤ) :
        (∑ kl ∈ KK, (if rr.1 * rr.2 = -(scale : ℤ) ^ 2 then 4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) else 0) *
          (gapWeightU B U₀ kl.1 ^ 2 * gapWeightU B U₀ kl.2 ^ 2)) =
        if rr.1 * rr.2 = -(scale : ℤ) ^ 2 then
          4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) * (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 else 0 := by
      by_cases h : rr.1 * rr.2 = -(scale : ℤ) ^ 2
      · rw [ite_eq_left h, ite_eq_left h, ← Finset.mul_sum, hfact_kl]
      · simp [h]
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  have hrr_card : ((RR.filter fun rr => rr.1 * rr.2 = -(scale : ℤ) ^ 2).card : ℝ) ≤ 2 * (τ_div : ℝ) := by
    exact_mod_cast card_int_mul_eq_le hsc2_ne hsc2_X hτ RR
  have hgap := sum_gapWeightU_sq_le hU₀ hB1
  have hgap_nn : 0 ≤ ∑ k ∈ K_box, gapWeightU B U₀ k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine hstep2.trans ?_
  calc 4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) * (∑ k ∈ K_box, gapWeightU B U₀ k ^ 2) ^ 2 * _
      ≤ 4 * (scale : ℝ) * (U₀ : ℝ) * (τ_div : ℝ) * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 * (2 * (τ_div : ℝ)) := by gcongr
    _ = 8 * (scale : ℝ) * (49 * max 1 ((U₀ : ℝ) / B)) ^ 2 * (τ_div : ℝ) ^ 2 * (U₀ : ℝ) := by ring


end PascadiTwf.Bilinear
end
