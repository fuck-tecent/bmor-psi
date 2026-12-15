import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1KuzCore

namespace Bfi47

open Finset MeasureTheory Filter Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

/-! ### 3. Engine 2: Level-averaged smooth-left Kuznetsov bound (Case 2A) -/

/-- Per-level spectral band decomposition bound for Engine 2 (`bfi_kuz_level_avg_bound`). -/
private lemma bfi_kuz_level_per_q {r s : ℕ} [NeZero (r * s)] {ε : ℤ} {A C_phi : ℝ}
    (P : R7Resolution r s ε A 1)
    (hr_odd : Odd r) (hs_odd : Odd s)
    (hA_nn : 0 ≤ A) (hCphi1 : 1 ≤ C_phi)
    (hCphi : ∀ ξ x, ∀ k ≤ 4, ‖iteratedDeriv k (phiTest ξ) x‖ ≤ C_phi * (1 + |ξ|) ^ 4)
    (hma : let _ := P.mΩ; Measurable P.a)
    (hale : ∀ i, P.a i ≤ 1 / 4)
    (hann : let _ := P.mΩ; ∀ j, ∀ᵐ i ∂(P.μd j + P.μc j), 0 ≤ P.a i)
    (hac0 : let _ := P.mΩ; ∀ j, ∀ᵐ i ∂P.μc j, P.a i = 0)
    (hadp : let _ := P.mΩ; ∀ j, j ≠ 0 → ∀ᵐ i ∂P.μd j, P.a i = 0)
    (hWL : let _ := P.mΩ; WeightedSide (r * s) 1 (fun j => P.μd j + P.μc j) P.B P.a)
    {Q_lev M₀ N₀ Y₁ K_W X_ref Xq τ : ℝ} {v : ℕ}
    (hQlev1 : 1 ≤ Q_lev) (hlev_ge : Q_lev ≤ ((r * s : ℕ) : ℝ))
    (hM₀ : 1 ≤ M₀) (hMQ : M₀ ≤ Q_lev) (hN₀ : 1 ≤ N₀)
    (hY₁ : 1 ≤ Y₁) (_hKW : 0 ≤ K_W)
    (hXref_pos : 0 < X_ref) (hXq_lo : X_ref / 4 ≤ Xq) (hXq_hi : Xq ≤ X_ref)
    {S_m S_n : Finset ℕ} {Z_rat K_ref : ℝ}
    (hSm_def : S_m = (Finset.Icc 1 ⌊2 * M₀⌋₊).filter (fun m : ℕ => M₀ / 2 ≤ (m : ℝ)))
    (hZrat_def : Z_rat = (max 1 (max 1 ((4 * Real.pi / X_ref) ^ 2) / Y₁)) ^ ((1 : ℝ) / 4))
    (hKref_def : K_ref = 3 * r7KernelConstant * C_phi * A * (1 + |τ|) ^ 4 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4)
    (hSn_sub : S_n ⊆ Finset.Icc 1 ⌊4 * N₀⌋₊)
    {W_t : ℝ → ℂ}
    (hWt_supp : ∀ x ∉ Set.Icc (M₀ / 2) (2 * M₀), W_t x = 0)
    (hWt_le : ∀ m ∈ S_m, ‖W_t (m : ℝ)‖ ≤ K_W)
    {b_t b : ℕ → ℂ} (hcsq_eq : coeffSq S_n b_t = coeffSq S_n b) :
    let _ := P.mΩ
    ‖∑ m ∈ S_m, ∑ n ∈ S_n,
        W_t (m : ℝ) * b_t n *
          geom r s ε (fun w => phiTest τ (Real.log (w / Xq))) m (2 ^ v * n)‖ ≤
      K_ref * (2 * Z_rat) *
        (Real.sqrt (∫ i, Y₁ ^ (2 * P.a i) *
          ‖∑ m ∈ Finset.Icc 1 ⌊2 * M₀⌋₊, W_t (m : ℝ) * P.B i m‖ ^ 2 ∂(P.μd 0)) *
         Real.sqrt (4 * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
          bfiDiConst * ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
          (1 + 8 * N₀ / Q_lev) ^ 2 * coeffSq S_n b)) +
      K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
        Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) *
        Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
        3 * (1 + 8 * N₀ / Q_lev) *
        Real.sqrt (2 * K_W ^ 2 * M₀) * Real.sqrt (coeffSq S_n b)) := by
  intro _
  subst hSm_def hZrat_def hKref_def
  set S_m : Finset ℕ := (Finset.Icc 1 ⌊2 * M₀⌋₊).filter (fun m => M₀ / 2 ≤ (m : ℝ))
  set Z_ref : ℝ := max 1 ((4 * Real.pi / X_ref) ^ 2)
  set Z_rat : ℝ := (max 1 (Z_ref / Y₁)) ^ ((1 : ℝ) / 4)
  set K_ref : ℝ := 3 * r7KernelConstant * C_phi * A * (1 + |τ|) ^ 4 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4
  have hSm_sub : S_m ⊆ Finset.Icc 1 ⌊2 * M₀⌋₊ := Finset.filter_subset _ _
  have hXq_pos : 0 < Xq := by linarith
  have hMmax1 : 1 ≤ ⌊2 * M₀⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hNmax1 : 1 ≤ ⌊4 * N₀⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hr7c_pos : 0 < r7KernelConstant := lt_of_lt_of_le (by norm_num) r7_kernel_constant
  have hKref_nn : 0 ≤ K_ref := by dsimp only [K_ref]; positivity
  have hZrat_nn : 0 ≤ Z_rat := by dsimp only [Z_rat]; positivity
  have hsc := scale_comparison hXref_pos hXq_lo hXq_hi hY₁
  obtain ⟨hint_d0, hdec⟩ := r7_bilinear_geom_band_decomp P hr_odd hs_odd hA_nn hCphi1 hCphi
    hma hale hac0 hadp hXq_pos τ hMmax1 hNmax1 hSm_sub hSn_sub (fun m => W_t (m : ℝ)) b_t v
  rw [hcsq_eq] at hdec
  have hK_le : r7KernelConstant * C_phi * A * (1 + |τ|) ^ 4 *
      (1 + |Real.log Xq|) * (1 + Xq) ^ 4 ≤ K_ref := by
    dsimp only [K_ref]
    have h1 := mul_le_mul hsc.1 hsc.2.1 (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ r7KernelConstant * C_phi * A * (1 + |τ|) ^ 4 by positivity)
    linarith
  have hMfac_le : 1 + (⌊2 * M₀⌋₊ : ℝ) / ((r * s : ℕ) : ℝ) ≤ 3 := by
    have h1 : (⌊2 * M₀⌋₊ : ℝ) ≤ 2 * Q_lev := (Nat.floor_le (by linarith)).trans (by linarith)
    have h2 : (⌊2 * M₀⌋₊ : ℝ) / ((r * s : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hNfac_le : 1 + 2 * (⌊4 * N₀⌋₊ : ℝ) / ((r * s : ℕ) : ℝ) ≤ 1 + 8 * N₀ / Q_lev := by
    have h1 : 2 * (⌊4 * N₀⌋₊ : ℝ) ≤ 8 * N₀ := by linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 4 * N₀)]
    have h2 : 2 * (⌊4 * N₀⌋₊ : ℝ) / ((r * s : ℕ) : ℝ) ≤ 8 * N₀ / Q_lev := div_le_div₀ (by linarith) h1 (by linarith) hlev_ge
    linarith
  have hcsq_W : coeffSq S_m (fun m => W_t (m : ℝ)) ≤ 2 * K_W ^ 2 * M₀ := by
    unfold coeffSq
    calc (∑ m ∈ S_m, ‖W_t (m : ℝ)‖ ^ 2)
        ≤ ∑ _m ∈ S_m, K_W ^ 2 := Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hWt_le m hm) 2
      _ = (S_m.card : ℝ) * K_W ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * M₀) * K_W ^ 2 := by
          have hc : (S_m.card : ℝ) ≤ 2 * M₀ := by
            have h1 : S_m.card ≤ (Finset.Icc 1 ⌊2 * M₀⌋₊).card := Finset.card_le_card hSm_sub
            rw [Nat.card_Icc] at h1
            exact (Nat.cast_le.mpr (by omega : S_m.card ≤ ⌊2 * M₀⌋₊)).trans (Nat.floor_le (by linarith))
          exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = 2 * K_W ^ 2 * M₀ := by ring
  have hpkt_eq (i : P.Ω) :
      packet P.B S_m (fun m => W_t (m : ℝ)) 0 i = ∑ m ∈ Finset.Icc 1 ⌊2 * M₀⌋₊, W_t (m : ℝ) * P.B i m := by
    unfold packet; simp only [pow_zero, one_mul]
    refine Finset.sum_subset hSm_sub fun m hm hnot => ?_
    have hlt : (m : ℝ) < M₀ / 2 := by
      by_contra hge; push Not at hge; exact hnot (Finset.mem_filter.mpr ⟨hm, hge⟩)
    rw [hWt_supp (m : ℝ) (fun h => by linarith [h.1]), zero_mul]
  have hd0_le :
      (∫ i, (max 1 ((4 * Real.pi / Xq) ^ 2)) ^ (P.a i) *
          (‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖ * ‖packet P.B' S_n (star ∘ b_t) v i‖) ∂(P.μd 0)) ≤
        (2 * Z_rat) *
          (Real.sqrt (∫ i, Y₁ ^ (2 * P.a i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M₀⌋₊, W_t (m : ℝ) * P.B i m‖ ^ 2 ∂(P.μd 0)) *
          Real.sqrt (4 * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
            bfiDiConst * ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
            (1 + 8 * N₀ / Q_lev) ^ 2 * coeffSq S_n b)) := by
    set Zq : ℝ := max 1 ((4 * Real.pi / Xq) ^ 2)
    have hY1pos : 0 < Y₁ := by linarith
    have hpt_a (i : P.Ω) (hai : 0 ≤ P.a i) : Zq ^ (P.a i) ≤ (2 * Z_rat) * Y₁ ^ (P.a i) := by
      have h1 : Zq ≤ Y₁ * max 1 (Zq / Y₁) := by
        have hmul := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (Zq / Y₁)) hY1pos.le
        rwa [mul_div_cancel₀ _ hY1pos.ne'] at hmul
      have h2 : Zq ^ (P.a i) ≤ Y₁ ^ (P.a i) * (max 1 (Zq / Y₁)) ^ (P.a i) := by
        rw [← Real.mul_rpow hY1pos.le (by positivity)]; exact Real.rpow_le_rpow (by positivity) h1 hai
      have h3 : (max 1 (Zq / Y₁)) ^ (P.a i) ≤ (max 1 (Zq / Y₁)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (hale i)
      calc Zq ^ (P.a i) ≤ Y₁ ^ (P.a i) * (max 1 (Zq / Y₁)) ^ (P.a i) := h2
        _ ≤ Y₁ ^ (P.a i) * (2 * Z_rat) := mul_le_mul_of_nonneg_left (h3.trans hsc.2.2) (by positivity)
        _ = (2 * Z_rat) * Y₁ ^ (P.a i) := by ring
    obtain ⟨hL0_mem, _⟩ := r7_band_packet_sieve_left P 0 hMmax1 hSm_sub (fun m => W_t (m : ℝ))
    obtain ⟨hR0_mem, hR0_bd⟩ := r7_band_packet_sieve_right_shift P hr_odd hs_odd 0 hNmax1 hSn_sub (star ∘ b_t) v
    have hcsq_star : coeffSq S_n (star ∘ b_t) = coeffSq S_n b := by
      rw [← hcsq_eq]; unfold coeffSq; refine Finset.sum_congr rfl fun n _ => by simp
    rw [hcsq_star, mul_zero, pow_zero, mul_one] at hR0_bd
    have hL_wint : Integrable (fun i => Y₁ ^ (2 * P.a i) * ‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖ ^ 2) (P.μd 0) :=
      (hWL Y₁ hY₁ 0 S_m (fun m hm => (Finset.mem_Icc.mp (hSm_sub hm)).1) (fun m => W_t (m : ℝ))).1.mono_measure
        (Measure.le_add_right le_rfl)
    have hf2 : Integrable (fun i => (Y₁ ^ (P.a i) * ‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖) ^ 2) (P.μd 0) := by
      have heq : (fun i => (Y₁ ^ (P.a i) * ‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖) ^ 2) =
          fun i => Y₁ ^ (2 * P.a i) * ‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖ ^ 2 := by
        funext i; rw [mul_pow, ← Real.rpow_natCast (Y₁ ^ (P.a i)) 2, ← Real.rpow_mul hY1pos.le]; ring_nf
      rw [heq]; exact hL_wint
    have hg2 : Integrable (fun i => ‖packet P.B' S_n (star ∘ b_t) v i‖ ^ 2) (P.μd 0) :=
      ((memLp_two_iff_integrable_sq_norm hR0_mem.aestronglyMeasurable).mp hR0_mem).mono_measure
        (Measure.le_add_right le_rfl)
    have hfm : AEStronglyMeasurable (fun i => Y₁ ^ (P.a i) * ‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖) (P.μd 0) :=
      (measurable_const.pow hma).aestronglyMeasurable.mul
        (hL0_mem.aestronglyMeasurable.norm.mono_measure (Measure.le_add_right le_rfl))
    have hgm : AEStronglyMeasurable (fun i => ‖packet P.B' S_n (star ∘ b_t) v i‖) (P.μd 0) :=
      hR0_mem.aestronglyMeasurable.norm.mono_measure (Measure.le_add_right le_rfl)
    obtain ⟨hfg_int, hfg_cs⟩ := integral_mul_le_sqrt_mul_sqrt
      (fun i => mul_nonneg (Real.rpow_nonneg hY1pos.le _) (norm_nonneg _))
      (fun _ => norm_nonneg _) hfm hgm hf2 hg2
    have hae_le : ∀ᵐ i ∂(P.μd 0),
        Zq ^ (P.a i) * (‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖ * ‖packet P.B' S_n (star ∘ b_t) v i‖) ≤
        (2 * Z_rat) * ((Y₁ ^ (P.a i) * ‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖) *
          ‖packet P.B' S_n (star ∘ b_t) v i‖) := by
      filter_upwards [ae_mono (Measure.le_add_right le_rfl) (hann 0)] with i hai
      calc Zq ^ (P.a i) * (‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖ * ‖packet P.B' S_n (star ∘ b_t) v i‖)
          ≤ ((2 * Z_rat) * Y₁ ^ (P.a i)) *
            (‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖ * ‖packet P.B' S_n (star ∘ b_t) v i‖) :=
            mul_le_mul_of_nonneg_right (hpt_a i hai) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring
    have hL_eq : (∫ i, (Y₁ ^ (P.a i) * ‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖) ^ 2 ∂(P.μd 0)) =
        ∫ i, Y₁ ^ (2 * P.a i) * ‖∑ m ∈ Finset.Icc 1 ⌊2 * M₀⌋₊, W_t (m : ℝ) * P.B i m‖ ^ 2 ∂(P.μd 0) := by
      refine integral_congr_ae (Eventually.of_forall fun i => ?_)
      dsimp only
      rw [hpkt_eq i, mul_pow, ← Real.rpow_natCast (Y₁ ^ (P.a i)) 2, ← Real.rpow_mul hY1pos.le]; ring_nf
    have hR_le : (∫ i, ‖packet P.B' S_n (star ∘ b_t) v i‖ ^ 2 ∂(P.μd 0)) ≤
        4 * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
          bfiDiConst * ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
          (1 + 8 * N₀ / Q_lev) ^ 2 * coeffSq S_n b := by
      have h1 := integral_mono_measure (Measure.le_add_right le_rfl)
        (Eventually.of_forall fun _ => sq_nonneg _)
        ((memLp_two_iff_integrable_sq_norm hR0_mem.aestronglyMeasurable).mp hR0_mem)
      refine (h1.trans hR0_bd).trans ?_
      have hdi := bfiDiConst_pos.le
      have hcsq := coeffSq_nonneg S_n b
      gcongr
    calc (∫ i, Zq ^ (P.a i) * (‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖ *
            ‖packet P.B' S_n (star ∘ b_t) v i‖) ∂(P.μd 0))
        ≤ ∫ i, (2 * Z_rat) * ((Y₁ ^ (P.a i) * ‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖) *
            ‖packet P.B' S_n (star ∘ b_t) v i‖) ∂(P.μd 0) :=
          integral_mono_ae hint_d0 (hfg_int.const_mul _) hae_le
      _ = (2 * Z_rat) * (∫ i, (Y₁ ^ (P.a i) * ‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖) *
            ‖packet P.B' S_n (star ∘ b_t) v i‖ ∂(P.μd 0)) := integral_const_mul _ _
      _ ≤ (2 * Z_rat) * (Real.sqrt (∫ i, (Y₁ ^ (P.a i) * ‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖) ^ 2 ∂(P.μd 0)) *
            Real.sqrt (∫ i, ‖packet P.B' S_n (star ∘ b_t) v i‖ ^ 2 ∂(P.μd 0))) :=
          mul_le_mul_of_nonneg_left hfg_cs (by positivity)
      _ ≤ _ := by
          rw [hL_eq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR_le) (Real.sqrt_nonneg _)) (by positivity)
  refine hdec.trans ?_
  have hpart1 :
      (r7KernelConstant * C_phi * A * (1 + |τ|) ^ 4 * (1 + |Real.log Xq|) * (1 + Xq) ^ 4) *
        (∫ i, (max 1 ((4 * Real.pi / Xq) ^ 2)) ^ (P.a i) *
          (‖packet P.B S_m (fun m => W_t (m : ℝ)) 0 i‖ * ‖packet P.B' S_n (star ∘ b_t) v i‖) ∂(P.μd 0)) ≤
      K_ref * (2 * Z_rat) *
        (Real.sqrt (∫ i, Y₁ ^ (2 * P.a i) *
          ‖∑ m ∈ Finset.Icc 1 ⌊2 * M₀⌋₊, W_t (m : ℝ) * P.B i m‖ ^ 2 ∂(P.μd 0)) *
        Real.sqrt (4 * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
          bfiDiConst * ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
          (1 + 8 * N₀ / Q_lev) ^ 2 * coeffSq S_n b)) := by
    rw [mul_assoc K_ref (2 * Z_rat)]
    exact mul_le_mul hK_le hd0_le (integral_nonneg fun _ => by positivity) hKref_nn
  have hpart2 :
      (r7KernelConstant * C_phi * A * (1 + |τ|) ^ 4 * (1 + |Real.log Xq|) * (1 + Xq) ^ 4) *
        (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) *
          Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
          (1 + (⌊2 * M₀⌋₊ : ℝ) / ((r * s : ℕ) : ℝ)) *
          (1 + (2 * (⌊4 * N₀⌋₊ : ℝ)) / ((r * s : ℕ) : ℝ)) *
          Real.sqrt (coeffSq S_m (fun m => W_t (m : ℝ))) * Real.sqrt (coeffSq S_n b)) ≤
      K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
        Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) *
        Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
        3 * (1 + 8 * N₀ / Q_lev) *
        Real.sqrt (2 * K_W ^ 2 * M₀) * Real.sqrt (coeffSq S_n b)) := by
    have hdi := bfiDiConst_pos.le
    have hcsq_nn := coeffSq_nonneg S_m (fun m => W_t (m : ℝ))
    have hcsqb_nn := coeffSq_nonneg S_n b
    have hWsq := Real.sqrt_le_sqrt hcsq_W
    gcongr
  exact add_le_add hpart1 hpart2

set_option maxHeartbeats 800000 in
/-- Fixed-`t` level-averaged Kuznetsov bound combining `bfi_kuz_level_per_q` with
`watt_smooth_sieve_discrete` and Cauchy–Schwarz over `q ∈ Qset`. -/
private lemma bfi_kuz_level_per_t {δ A C_phi C_ws : ℝ}
    (hδ : 0 < δ) (hA_nn : 0 ≤ A) (hCphi1 : 1 ≤ C_phi) (hCws_pos : 0 < C_ws)
    (hCphi : ∀ ξ x, ∀ k ≤ 4, ‖iteratedDeriv k (phiTest ξ) x‖ ≤ C_phi * (1 + |ξ|) ^ 4)
    {R₀ S₀ : ℕ} (hR₀ : 1 ≤ R₀) (hS₀ : 1 ≤ S₀)
    {Qset : Finset (ℕ × ℕ)}
    (hQset : ∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀ ∧
      Odd q.1 ∧ Odd q.2 ∧ q.1.Coprime q.2)
    {r_q s_q : (ℕ × ℕ) → ℕ} (hnz_q : ∀ q, NeZero (r_q q * s_q q)) {e_q : (ℕ × ℕ) → ℤ}
    (hr_eq : ∀ q ∈ Qset, r_q q = q.1) (hs_eq : ∀ q ∈ Qset, s_q q = q.2)
    (Pq : ∀ q : ℕ × ℕ, R7Resolution (r_q q) (s_q q) (e_q q) A 1)
    (hPq : ∀ q ∈ Qset,
      let _ := (Pq q).mΩ
      Measurable (Pq q).a ∧ (∀ i, (Pq q).a i ≤ 1 / 4) ∧
      (∀ j, ∀ᵐ i ∂((Pq q).μd j + (Pq q).μc j), 0 ≤ (Pq q).a i) ∧
      (∀ j, ∀ᵐ i ∂(Pq q).μc j, (Pq q).a i = 0) ∧
      (∀ j, j ≠ 0 → ∀ᵐ i ∂(Pq q).μd j, (Pq q).a i = 0) ∧
      WeightedSide (r_q q * s_q q) 1 (fun j => (Pq q).μd j + (Pq q).μc j) (Pq q).B (Pq q).a)
    {v : ℕ} {Q_lev M₀ N₀ Y₁ K_W ξ t X_ref Z_ref C_log B_core : ℝ} {Xq : (ℕ × ℕ) → ℝ}
    {S_m : Finset ℕ}
    (hQlev_def : Q_lev = (R₀ : ℝ) * (S₀ : ℝ))
    (hSm_def : S_m = (Finset.Icc 1 ⌊2 * M₀⌋₊).filter (fun m : ℕ => M₀ / 2 ≤ (m : ℝ)))
    (hZref_def : Z_ref = max 1 ((4 * Real.pi / X_ref) ^ 2))
    (hClog_def : C_log = Real.sqrt (4 * (1 + (δ / 2)⁻¹) * (4 : ℝ) ^ (δ / 2)))
    (hM₀ : 1 ≤ M₀) (hMQ : M₀ ≤ Q_lev) (hN₀ : 1 ≤ N₀)
    (hY₁ : 1 ≤ Y₁) (_hYQ : Y₁ ≤ Q_lev) (hKW : 0 ≤ K_W)
    (hXref_pos : 0 < X_ref)
    (hXq_cmp : ∀ q ∈ Qset, X_ref / 4 ≤ Xq q ∧ Xq q ≤ X_ref)
    {S_n : (ℕ × ℕ) → Finset ℕ}
    (hSn_sub : ∀ q ∈ Qset, S_n q ⊆ Finset.Icc 1 ⌊4 * N₀⌋₊)
    {W_t : ℝ → ℂ}
    (hWt_supp : ∀ x ∉ Set.Icc (M₀ / 2) (2 * M₀), W_t x = 0)
    (hWt_le : ∀ m ∈ S_m, ‖W_t (m : ℝ)‖ ≤ K_W)
    (hws_app :
      (∑ q ∈ Qset,
        let _ := (Pq q).mΩ
        ∫ i, Y₁ ^ (2 * (Pq q).a i) *
          ‖∑ m ∈ Finset.Icc 1 ⌊2 * M₀⌋₊, W_t (m : ℝ) * (Pq q).B i m‖ ^ 2 ∂((Pq q).μd 0)) ≤
        C_ws * (1000 * K_W * (1 + |-(t + ξ) / 2|) ^ 2) ^ 2 * Q_lev ^ δ *
          (Q_lev + Y₁) * M₀)
    {b_t b : (ℕ × ℕ) → ℕ → ℂ}
    (hcsq_bt : ∀ q, coeffSq (S_n q) (b_t q) = coeffSq (S_n q) (b q))
    (hBcore_def : B_core = (1 + |ξ|) ^ 6 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
      (max 1 (Z_ref / Y₁)) ^ ((1 : ℝ) / 4) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
      K_W * Q_lev ^ (δ / 2) *
      Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
      (1 + 8 * N₀ / Q_lev) *
      Real.sqrt ((Q_lev + Y₁) * M₀) *
      Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q))) :
    ‖∑ q ∈ Qset, ∑ m ∈ S_m, ∑ n ∈ S_n q,
        W_t (m : ℝ) * b_t q n *
          geom (r_q q) (s_q q) (e_q q) (fun w => phiTest (t + ξ) (Real.log (w / Xq q))) m (2 ^ v * n)‖ ≤
      (3 * r7KernelConstant * C_phi * A) *
        (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst + 200 * bfiDiConst * C_log) *
        (1 + |t|) ^ 6 * B_core := by
  have hQlev1 : 1 ≤ Q_lev := hQlev_def ▸ one_le_mul_of_one_le_of_one_le (by exact_mod_cast hR₀) (by exact_mod_cast hS₀)
  have hr7c_pos : 0 < r7KernelConstant := lt_of_lt_of_le (by norm_num) r7_kernel_constant
  have hdi := bfiDiConst_pos.le
  set K_ref : ℝ := 3 * r7KernelConstant * C_phi * A * (1 + |t + ξ|) ^ 4 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4
  set Z_rat : ℝ := (max 1 (Z_ref / Y₁)) ^ ((1 : ℝ) / 4)
  have hQset_card : (Qset.card : ℝ) ≤ 4 * Q_lev := by
    have hsub : Qset ⊆ Finset.Icc R₀ (2 * R₀) ×ˢ Finset.Icc S₀ (2 * S₀) := fun q hq =>
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(hQset q hq).1, (hQset q hq).2.1⟩,
        Finset.mem_Icc.mpr ⟨(hQset q hq).2.2.1, (hQset q hq).2.2.2.1⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at hc
    have h3 : Qset.card ≤ 4 * (R₀ * S₀) := by
      calc Qset.card ≤ (2 * R₀ + 1 - R₀) * (2 * S₀ + 1 - S₀) := hc
        _ ≤ (2 * R₀) * (2 * S₀) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (R₀ * S₀) := by ring
    rw [show Q_lev = ((R₀ * S₀ : ℕ) : ℝ) by rw [hQlev_def]; push_cast; rfl]
    exact_mod_cast h3
  have hper_q (q : ℕ × ℕ) (hq : q ∈ Qset) :
      ‖∑ m ∈ S_m, ∑ n ∈ S_n q,
          W_t (m : ℝ) * b_t q n *
            geom (r_q q) (s_q q) (e_q q) (fun w => phiTest (t + ξ) (Real.log (w / Xq q))) m (2 ^ v * n)‖ ≤
        K_ref * (2 * Z_rat) *
          (let _ := (Pq q).mΩ
           Real.sqrt (∫ i, Y₁ ^ (2 * (Pq q).a i) *
             ‖∑ m ∈ Finset.Icc 1 ⌊2 * M₀⌋₊, W_t (m : ℝ) * (Pq q).B i m‖ ^ 2 ∂((Pq q).μd 0)) *
           Real.sqrt (4 * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
             bfiDiConst * ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
             (1 + 8 * N₀ / Q_lev) ^ 2 * coeffSq (S_n q) (b q))) +
        K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) *
          Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
          3 * (1 + 8 * N₀ / Q_lev) *
          Real.sqrt (2 * K_W ^ 2 * M₀) * Real.sqrt (coeffSq (S_n q) (b q))) := by
    have := hnz_q q
    have hqm := hQset q hq
    have hPspec := hPq q hq
    have hrq_odd : Odd (r_q q) := by rw [hr_eq q hq]; exact hqm.2.2.2.2.1
    have hsq_odd : Odd (s_q q) := by rw [hs_eq q hq]; exact hqm.2.2.2.2.2.1
    have hlev_ge : Q_lev ≤ ((r_q q * s_q q : ℕ) : ℝ) := by
      rw [hr_eq q hq, hs_eq q hq, hQlev_def]; push_cast
      exact mul_le_mul (Nat.cast_le.mpr hqm.1) (Nat.cast_le.mpr hqm.2.2.1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact bfi_kuz_level_per_q (τ := t + ξ) (v := v) (Pq q) hrq_odd hsq_odd hA_nn hCphi1 hCphi
      hPspec.1 hPspec.2.1 hPspec.2.2.1 hPspec.2.2.2.1 hPspec.2.2.2.2.1 hPspec.2.2.2.2.2
      hQlev1 hlev_ge hM₀ hMQ hN₀ hY₁ hKW hXref_pos (hXq_cmp q hq).1 (hXq_cmp q hq).2
      hSm_def (by rw [← hZref_def]) rfl (hSn_sub q hq) hWt_supp hWt_le (hcsq_bt q)
  have h1 := (norm_sum_le _ _).trans (Finset.sum_le_sum hper_q)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  set B_tail : ℝ := (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * Z_rat * ((v : ℝ) + 1) *
    ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) * K_W * Q_lev ^ (δ / 2) *
    Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) * (1 + 8 * N₀ / Q_lev) *
    Real.sqrt ((Q_lev + Y₁) * M₀) * Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q))
  have hsum_nn : 0 ≤ ∑ q ∈ Qset, coeffSq (S_n q) (b q) := Finset.sum_nonneg fun _ _ => coeffSq_nonneg _ _
  have hBtail_nn : 0 ≤ B_tail := by dsimp only [B_tail]; positivity
  have hBc_eq : B_core = (1 + |ξ|) ^ 6 * B_tail := by
    rw [hBcore_def]; unfold B_tail Z_rat; simp only [mul_assoc]
  have hsum1_cs :
      (∑ q ∈ Qset,
        (let _ := (Pq q).mΩ
         Real.sqrt (∫ i, Y₁ ^ (2 * (Pq q).a i) *
           ‖∑ m ∈ Finset.Icc 1 ⌊2 * M₀⌋₊, W_t (m : ℝ) * (Pq q).B i m‖ ^ 2 ∂((Pq q).μd 0)) *
         Real.sqrt (4 * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
           bfiDiConst * ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
           (1 + 8 * N₀ / Q_lev) ^ 2 * coeffSq (S_n q) (b q)))) ≤
      Real.sqrt (C_ws * (1000 * K_W * (1 + |t + ξ|) ^ 2) ^ 2 * Q_lev ^ δ * (Q_lev + Y₁) * M₀) *
      Real.sqrt (4 * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
        bfiDiConst * ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
        (1 + 8 * N₀ / Q_lev) ^ 2 * (∑ q ∈ Qset, coeffSq (S_n q) (b q))) := by
    have hcs := sum_sqrt_mul_sqrt_le Qset
      (a := fun q => let _ := (Pq q).mΩ; ∫ i, Y₁ ^ (2 * (Pq q).a i) *
        ‖∑ m ∈ Finset.Icc 1 ⌊2 * M₀⌋₊, W_t (m : ℝ) * (Pq q).B i m‖ ^ 2 ∂((Pq q).μd 0))
      (b := fun q => 4 * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
        bfiDiConst * ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
        (1 + 8 * N₀ / Q_lev) ^ 2 * coeffSq (S_n q) (b q))
      (fun q _ => integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _))
      (fun q _ => by have := coeffSq_nonneg (S_n q) (b q); positivity)
    refine hcs.trans ?_
    rw [← Finset.mul_sum]
    have hhalf : |-(t + ξ) / 2| ≤ |t + ξ| := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg (t + ξ)]
    have hws2 : C_ws * (1000 * K_W * (1 + |-(t + ξ) / 2|) ^ 2) ^ 2 * Q_lev ^ δ * (Q_lev + Y₁) * M₀ ≤
        C_ws * (1000 * K_W * (1 + |t + ξ|) ^ 2) ^ 2 * Q_lev ^ δ * (Q_lev + Y₁) * M₀ := by gcongr
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hws_app.trans hws2)) (Real.sqrt_nonneg _)
  have hterm1 :
      K_ref * (2 * Z_rat) *
        (∑ q ∈ Qset,
          (let _ := (Pq q).mΩ
           Real.sqrt (∫ i, Y₁ ^ (2 * (Pq q).a i) *
             ‖∑ m ∈ Finset.Icc 1 ⌊2 * M₀⌋₊, W_t (m : ℝ) * (Pq q).B i m‖ ^ 2 ∂((Pq q).μd 0)) *
           Real.sqrt (4 * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
             bfiDiConst * ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
             (1 + 8 * N₀ / Q_lev) ^ 2 * coeffSq (S_n q) (b q)))) ≤
      (3 * r7KernelConstant * C_phi * A) * (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst) *
        (1 + |t|) ^ 6 * B_core := by
    have htri6 : (1 + |t + ξ|) ^ 6 ≤ (1 + |t|) ^ 6 * (1 + |ξ|) ^ 6 := by
      have h0 : 1 + |t + ξ| ≤ (1 + |t|) * (1 + |ξ|) := by
        have := abs_add_le t ξ; nlinarith only [this, abs_nonneg t, abs_nonneg ξ]
      exact (pow_le_pow_left₀ (by positivity) h0 6).trans_eq (mul_pow _ _ _)
    refine (mul_le_mul_of_nonneg_left hsum1_cs (by dsimp only [K_ref, Z_rat]; positivity)).trans ?_
    have hsqL : Real.sqrt (C_ws * (1000 * K_W * (1 + |t + ξ|) ^ 2) ^ 2 * Q_lev ^ δ * (Q_lev + Y₁) * M₀) =
        1000 * Real.sqrt C_ws * K_W * (1 + |t + ξ|) ^ 2 * Q_lev ^ (δ / 2) * Real.sqrt ((Q_lev + Y₁) * M₀) := by
      rw [mul_assoc _ (Q_lev + Y₁) M₀,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1000 * K_W * (1 + |t + ξ|) ^ 2)]
      have hQd : Real.sqrt (Q_lev ^ δ) = Q_lev ^ (δ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; ring_nf
      rw [hQd]; ring
    have hsqR :
        Real.sqrt (4 * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
          bfiDiConst * ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
          (1 + 8 * N₀ / Q_lev) ^ 2 * (∑ q ∈ Qset, coeffSq (S_n q) (b q))) =
        2 * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) * Real.sqrt bfiDiConst *
          Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) * (1 + 8 * N₀ / Q_lev) *
          Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (v : ℝ) + 1),
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + 8 * N₀ / Q_lev)]
      have h2v : Real.sqrt (((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2)) = ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
      rw [h2v]
    rw [hsqL, hsqR]
    set A_fac : ℝ := 3 * r7KernelConstant * C_phi * A
    have hstep_eq :
        K_ref * (2 * Z_rat) *
          (1000 * Real.sqrt C_ws * K_W * (1 + |t + ξ|) ^ 2 * Q_lev ^ (δ / 2) * Real.sqrt ((Q_lev + Y₁) * M₀) *
            (2 * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) * Real.sqrt bfiDiConst *
              Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) * (1 + 8 * N₀ / Q_lev) *
              Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q)))) =
        A_fac * (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst) * (1 + |t + ξ|) ^ 6 * B_tail := by
      have hKref_eq : K_ref = A_fac * (1 + |t + ξ|) ^ 4 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 := rfl
      have h4000 : (2 : ℝ) * 1000 * 2 = 4000 := by norm_num
      have hpow6 : (1 + |t + ξ|) ^ 4 * (1 + |t + ξ|) ^ 2 = (1 + |t + ξ|) ^ 6 := by ring
      rw [hKref_eq, ← h4000, ← hpow6]; unfold B_tail; ac_rfl
    rw [hstep_eq, hBc_eq]
    have hle1 : A_fac * (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst) * (1 + |t + ξ|) ^ 6 * B_tail ≤
        A_fac * (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst) * ((1 + |t|) ^ 6 * (1 + |ξ|) ^ 6) * B_tail := by
      have hA_fac_nn : 0 ≤ A_fac := by unfold A_fac; positivity
      gcongr
    exact hle1.trans_eq (by ac_rfl)
  have hterm2 :
      K_ref * (∑ q ∈ Qset, 4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
        Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) *
        Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
        3 * (1 + 8 * N₀ / Q_lev) *
        Real.sqrt (2 * K_W ^ 2 * M₀) * Real.sqrt (coeffSq (S_n q) (b q))) ≤
      (3 * r7KernelConstant * C_phi * A) * (200 * bfiDiConst * C_log) *
        (1 + |t|) ^ 6 * B_core := by
    have hcs_b : (∑ q ∈ Qset, Real.sqrt (coeffSq (S_n q) (b q))) ≤
        Real.sqrt (4 * Q_lev) * Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q)) := by
      have h0 := sum_sqrt_mul_sqrt_le Qset (a := fun _ => (1 : ℝ)) (b := fun q => coeffSq (S_n q) (b q))
        (fun _ _ => zero_le_one) (fun q _ => coeffSq_nonneg _ _)
      simp only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hQset_card) (Real.sqrt_nonneg _))
    have hlogM : Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) ≤ C_log * Q_lev ^ (δ / 2) := by
      have h1 := nat_log2_add_two_le_rpow (η := δ / 2) (x := 4 * Q_lev) (n := ⌊2 * M₀⌋₊)
        (by positivity) (by linarith) ((Nat.floor_le (by linarith)).trans (by linarith))
      have h2 : 4 * (1 + (δ / 2)⁻¹) * (4 * Q_lev) ^ (δ / 2) =
          (4 * (1 + (δ / 2)⁻¹) * (4 : ℝ) ^ (δ / 2)) * Q_lev ^ (δ / 2) := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
      rw [h2] at h1
      have h3 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by positivity), ← hClog_def] at h3
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by rw [hClog_def]; exact Real.sqrt_nonneg _))
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hQlev1 (by linarith)
    have hZrat1 : 1 ≤ Z_rat := Real.one_le_rpow (le_max_left _ _) (by norm_num)
    have hsq2 : Real.sqrt (2 * K_W ^ 2 * M₀) * Real.sqrt (4 * Q_lev) ≤ 4 * K_W * Real.sqrt ((Q_lev + Y₁) * M₀) := by
      rw [← Real.sqrt_mul (by positivity)]
      have h8 : (2 * K_W ^ 2 * M₀) * (4 * Q_lev) ≤ (4 * K_W) ^ 2 * ((Q_lev + Y₁) * M₀) := by
        have h1' : (2 * K_W ^ 2 * M₀) * (4 * Q_lev) = 8 * K_W ^ 2 * (Q_lev * M₀) := by ring
        have h2' : (4 * K_W) ^ 2 * ((Q_lev + Y₁) * M₀) = 16 * K_W ^ 2 * ((Q_lev + Y₁) * M₀) := by ring
        rw [h1', h2']
        have hq : Q_lev ≤ Q_lev + Y₁ := le_add_of_nonneg_right (by linarith only [hY₁])
        have h816 : (8 : ℝ) ≤ 16 := by norm_num
        gcongr
      exact (Real.sqrt_le_sqrt h8).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
    have htri4 : (1 + |t + ξ|) ^ 4 ≤ (1 + |t|) ^ 6 * (1 + |ξ|) ^ 6 := by
      have h0 : 1 + |t + ξ| ≤ (1 + |t|) * (1 + |ξ|) := by
        have := abs_add_le t ξ; nlinarith only [this, abs_nonneg t, abs_nonneg ξ]
      have h4 := (pow_le_pow_left₀ (by positivity) h0 4).trans_eq (mul_pow _ _ _)
      have h6t : (1 + |t|) ^ 4 ≤ (1 + |t|) ^ 6 := pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by decide)
      have h6x : (1 + |ξ|) ^ 4 ≤ (1 + |ξ|) ^ 6 := pow_le_pow_right₀ (by linarith [abs_nonneg ξ]) (by decide)
      exact h4.trans (mul_le_mul h6t h6x (by positivity) (by positivity))
    rw [← Finset.mul_sum]
    have hKref_nn : 0 ≤ K_ref := by dsimp only [K_ref]; positivity
    calc K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) *
          Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
          3 * (1 + 8 * N₀ / Q_lev) * Real.sqrt (2 * K_W ^ 2 * M₀) *
          ∑ q ∈ Qset, Real.sqrt (coeffSq (S_n q) (b q)))
        ≤ K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            (C_log * Q_lev ^ (δ / 2)) *
            Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
            3 * (1 + 8 * N₀ / Q_lev) *
            (4 * K_W * Real.sqrt ((Q_lev + Y₁) * M₀)) *
            Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q))) := by
          have hstep1 :
              K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) *
                Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
                3 * (1 + 8 * N₀ / Q_lev) * Real.sqrt (2 * K_W ^ 2 * M₀) *
                ∑ q ∈ Qset, Real.sqrt (coeffSq (S_n q) (b q))) ≤
              K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) *
                Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
                3 * (1 + 8 * N₀ / Q_lev) * Real.sqrt (2 * K_W ^ 2 * M₀) *
                (Real.sqrt (4 * Q_lev) * Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs_b (by positivity)) hKref_nn
          have hstep2 :
              K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) *
                Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
                3 * (1 + 8 * N₀ / Q_lev) * Real.sqrt (2 * K_W ^ 2 * M₀) *
                (Real.sqrt (4 * Q_lev) * Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q)))) =
              K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) *
                Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
                3 * (1 + 8 * N₀ / Q_lev) * (Real.sqrt (2 * K_W ^ 2 * M₀) * Real.sqrt (4 * Q_lev)) *
                Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q))) := by ac_rfl
          have hstep3 : K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) *
              Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
              3 * (1 + 8 * N₀ / Q_lev) * (Real.sqrt (2 * K_W ^ 2 * M₀) * Real.sqrt (4 * Q_lev)) *
              Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q))) ≤
            K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              (C_log * Q_lev ^ (δ / 2)) *
              Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
              3 * (1 + 8 * N₀ / Q_lev) * (4 * K_W * Real.sqrt ((Q_lev + Y₁) * M₀)) *
              Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q))) := by
            have hClog_nn : 0 ≤ C_log := by rw [hClog_def]; exact Real.sqrt_nonneg _
            have hmul2 := mul_le_mul hlogM hsq2 (by positivity) (by positivity)
            have hfac_nn : 0 ≤ K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) * 3 * (1 + 8 * N₀ / Q_lev) *
                Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q))) := by positivity
            have hmul3 := mul_le_mul_of_nonneg_left hmul2 hfac_nn
            have hl : K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) * 3 * (1 + 8 * N₀ / Q_lev) *
                Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q))) *
                (Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) * (Real.sqrt (2 * K_W ^ 2 * M₀) * Real.sqrt (4 * Q_lev))) =
              K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 ⌊2 * M₀⌋₊ + 2 : ℕ) : ℝ) *
                Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
                3 * (1 + 8 * N₀ / Q_lev) * (Real.sqrt (2 * K_W ^ 2 * M₀) * Real.sqrt (4 * Q_lev)) *
                Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q))) := by ac_rfl
            have hr : K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) * 3 * (1 + 8 * N₀ / Q_lev) *
                Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q))) *
                ((C_log * Q_lev ^ (δ / 2)) * (4 * K_W * Real.sqrt ((Q_lev + Y₁) * M₀))) =
              K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                (C_log * Q_lev ^ (δ / 2)) *
                Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
                3 * (1 + 8 * N₀ / Q_lev) * (4 * K_W * Real.sqrt ((Q_lev + Y₁) * M₀)) *
                Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q))) := by ac_rfl
            rwa [hl, hr] at hmul3
          exact hstep1.trans (hstep2.trans_le hstep3)
      _ = (3 * r7KernelConstant * C_phi * A) * (48 * bfiDiConst * C_log) * (1 + |t + ξ|) ^ 4 *
            (((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              K_W * Q_lev ^ (δ / 2) * Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
              (1 + 8 * N₀ / Q_lev) * Real.sqrt ((Q_lev + Y₁) * M₀) *
              Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q))) := by
          have h48 : (4 : ℝ) * 3 * 4 = 48 := by norm_num
          rw [← h48]; unfold K_ref; ac_rfl
      _ ≤ (3 * r7KernelConstant * C_phi * A) * (200 * bfiDiConst * C_log) * ((1 + |t|) ^ 6 * (1 + |ξ|) ^ 6) * B_tail := by
          have h48 : (48 : ℝ) ≤ 200 := by norm_num
          have hClog_nn : 0 ≤ C_log := by rw [hClog_def]; exact Real.sqrt_nonneg _
          have h1x : (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 ≤ (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * Z_rat :=
            le_mul_of_one_le_right (by positivity) hZrat1
          have htail_nn : 0 ≤ ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) * K_W * Q_lev ^ (δ / 2) *
              Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) * (1 + 8 * N₀ / Q_lev) *
              Real.sqrt ((Q_lev + Y₁) * M₀) * Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q)) := by positivity
          have hleft : (3 * r7KernelConstant * C_phi * A) * (48 * bfiDiConst * C_log) * (1 + |t + ξ|) ^ 4 ≤
              (3 * r7KernelConstant * C_phi * A) * (200 * bfiDiConst * C_log) * ((1 + |t|) ^ 6 * (1 + |ξ|) ^ 6) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h48 hdi) hClog_nn) (by positivity)) htri4 (by positivity) (by positivity)
          have hright : ((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              K_W * Q_lev ^ (δ / 2) * Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
              (1 + 8 * N₀ / Q_lev) * Real.sqrt ((Q_lev + Y₁) * M₀) * Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q)) ≤
              B_tail := by
            unfold B_tail; simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1x htail_nn
          exact mul_le_mul hleft hright (by positivity) (by positivity)
      _ = _ := by rw [hBc_eq]; ac_rfl
  have htot := add_le_add hterm1 hterm2
  have hfac : (3 * r7KernelConstant * C_phi * A) * (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst) *
        (1 + |t|) ^ 6 * B_core +
      (3 * r7KernelConstant * C_phi * A) * (200 * bfiDiConst * C_log) *
        (1 + |t|) ^ 6 * B_core =
      (3 * r7KernelConstant * C_phi * A) *
        (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst + 200 * bfiDiConst * C_log) *
        (1 + |t|) ^ 6 * B_core := by
    rw [← add_mul, ← add_mul, ← mul_add]
  exact h1.trans (htot.trans_eq hfac)

set_option maxHeartbeats 800000 in
/-- Engine 2 (`bfi_kuz_level_avg_bound`): level-averaged Kuznetsov bound for `geomDisp`
with smooth `C^2` left weight `W` (using `watt_smooth_sieve_discrete` on `μd 0`) and
arbitrary right coefficients `b q` (with arbitrary `2^v` shift). -/
theorem bfi_kuz_level_avg_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_la : ℝ, 0 < C_la ∧
      ∀ (R₀ S₀ : ℕ), 1 ≤ R₀ → 1 ≤ S₀ →
      let Q_lev : ℝ := (R₀ : ℝ) * (S₀ : ℝ)
      ∀ (Qset : Finset (ℕ × ℕ)),
        (∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀ ∧
          Odd q.1 ∧ Odd q.2 ∧ q.1.Coprime q.2) →
      ∀ (εq : (ℕ × ℕ) → ℤ), (∀ q ∈ Qset, |εq q| = 1) →
      ∀ (v : ℕ) (C M₀ N₀ Y₁ K_W ξ : ℝ),
        1 ≤ C → 1 ≤ M₀ → M₀ ≤ Q_lev → 1 ≤ N₀ → 1 ≤ Y₁ → Y₁ ≤ Q_lev → 0 ≤ K_W →
      ∀ (W : ℝ → ℂ),
        ContDiff ℝ 2 W →
        (∀ x ∉ Set.Icc (M₀ / 2) (2 * M₀), W x = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K_W * M₀ ^ (-(k : ℤ))) →
      ∀ (S_n : (ℕ × ℕ) → Finset ℕ),
        (∀ q ∈ Qset, ∀ n ∈ S_n q, N₀ / 4 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4 * N₀) →
      ∀ (b : (ℕ × ℕ) → ℕ → ℂ),
        let N_tot : ℝ := (2 : ℝ) ^ v * N₀
        let X_ref : ℝ := 4 * Real.pi * Real.sqrt (M₀ * N_tot) / ((S₀ : ℝ) * C * Real.sqrt (R₀ : ℝ))
        let Z_ref : ℝ := max 1 ((4 * Real.pi / X_ref) ^ 2)
        ‖∑ q ∈ Qset, ∑ m ∈ Finset.Icc 1 ⌊2 * M₀⌋₊, ∑ n ∈ S_n q,
            W (m : ℝ) * b q n * geomDisp q.1 q.2 (εq q) C ξ m (2 ^ v * n)‖ ≤
          C_la * (1 + |ξ|) ^ 6 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
            (max 1 (Z_ref / Y₁)) ^ ((1 : ℝ) / 4) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            K_W * Q_lev ^ (δ / 2) *
            Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
            (1 + 8 * N₀ / Q_lev) *
            Real.sqrt ((Q_lev + Y₁) * M₀) *
            Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q)) := by
  obtain ⟨A, hA_nn, hres⟩ := weighted_resolution_bfi
  obtain ⟨C_phi, hCphi1, hCphi⟩ := exists_phiTest_C4_bound
  obtain ⟨C_dl, hCdl_pos, hCdl⟩ := exists_dispLogS_fourier_decay 8
  obtain ⟨C_ws, hCws_pos, hCws⟩ := watt_smooth_sieve_discrete hδ
  have hr7c_pos : 0 < r7KernelConstant := lt_of_lt_of_le (by norm_num) r7_kernel_constant
  set C_log : ℝ := Real.sqrt (4 * (1 + (δ / 2)⁻¹) * (4 : ℝ) ^ (δ / 2))
  set C_la_val : ℝ := Real.pi * C_dl * (3 * r7KernelConstant * C_phi * (A + 1)) *
    (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst + 200 * bfiDiConst * C_log)
  refine ⟨max 1 C_la_val, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro R₀ S₀ hR₀ hS₀ Q_lev Qset hQset εq hεq v C M₀ N₀ Y₁ K_W ξ hC hM₀ hMQ hN₀ hY₁ hYQ hKW
    W hW_sm hW_supp hW_deriv S_n hSn b N_tot X_ref Z_ref
  have hNtot1 : 1 ≤ N_tot := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hN₀
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hR₀
  have hS₀pos : (0 : ℝ) < (S₀ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hS₀
  have hXref_pos : 0 < X_ref := by unfold X_ref; positivity
  set S_m : Finset ℕ := (Finset.Icc 1 ⌊2 * M₀⌋₊).filter (fun m => M₀ / 2 ≤ (m : ℝ))
  have hSm_sub : S_m ⊆ Finset.Icc 1 ⌊2 * M₀⌋₊ := Finset.filter_subset _ _
  have hSm_rng (m : ℕ) (hm : m ∈ S_m) : M₀ / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * M₀ := by
    have hf := Finset.mem_filter.mp hm
    have hle : (m : ℝ) ≤ 2 * M₀ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hf.1).2).trans (Nat.floor_le (by linarith))
    exact ⟨by linarith [hf.2], by linarith⟩
  have hSn_sub (q : ℕ × ℕ) (hq : q ∈ Qset) : S_n q ⊆ Finset.Icc 1 ⌊4 * N₀⌋₊ := fun n hn => by
    have h := hSn q hq n hn
    refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor h.2⟩
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; simp at h; linarith
  have hn_tot_rng (q : ℕ × ℕ) (hq : q ∈ Qset) (n : ℕ) (hn : n ∈ S_n q) :
      N_tot / 4 ≤ ((2 ^ v * n : ℕ) : ℝ) ∧ ((2 ^ v * n : ℕ) : ℝ) ≤ 4 * N_tot := by
    have h := hSn q hq n hn; have hp : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
    push_cast; unfold N_tot; constructor
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h.1 hp.le
    · rw [show 4 * ((2 : ℝ) ^ v * N₀) = (2 : ℝ) ^ v * (4 * N₀) by ring]
      exact mul_le_mul_of_nonneg_left h.2 hp.le
  let r_q (q : ℕ × ℕ) : ℕ := if q ∈ Qset then q.1 else 1
  let s_q (q : ℕ × ℕ) : ℕ := if q ∈ Qset then q.2 else 1
  let e_q (q : ℕ × ℕ) : ℤ := if q ∈ Qset then εq q else 1
  have hnz_q (q : ℕ × ℕ) : NeZero (r_q q * s_q q) := by
    refine ⟨(Nat.mul_pos ?_ ?_).ne'⟩
    · dsimp only [r_q]; split_ifs with hq
      · exact (hQset q hq).2.2.2.2.1.pos
      · exact Nat.zero_lt_one
    · dsimp only [s_q]; split_ifs with hq
      · exact (hQset q hq).2.2.2.2.2.1.pos
      · exact Nat.zero_lt_one
  have hex_P (q : ℕ × ℕ) :
      ∃ P : R7Resolution (r_q q) (s_q q) (e_q q) A 1,
        let _ := P.mΩ
        (q ∈ Qset →
          Measurable P.a ∧ (∀ i, P.a i ≤ 1 / 4) ∧
          (∀ j, ∀ᵐ i ∂(P.μd j + P.μc j), 0 ≤ P.a i) ∧
          (∀ j, ∀ᵐ i ∂P.μc j, P.a i = 0) ∧
          (∀ j, j ≠ 0 → ∀ᵐ i ∂P.μd j, P.a i = 0) ∧
          WeightedSide (r_q q * s_q q) 1 (fun j => P.μd j + P.μc j) P.B P.a) := by
    by_cases hq : q ∈ Qset
    · have hqm := hQset q hq
      obtain ⟨P, hma, hale, hann, hac0, hadp, _, hWL, _, _, _⟩ :=
        hres (r_q q) (s_q q)
          (by dsimp only [r_q]; rw [ite_eq_left hq]; exact hqm.2.2.2.2.1)
          (by dsimp only [s_q]; rw [ite_eq_left hq]; exact hqm.2.2.2.2.2.1)
          (by dsimp only [r_q, s_q]; rw [ite_eq_left hq, ite_eq_left hq]; exact hqm.2.2.2.2.2.2)
          (e_q q) (by dsimp only [e_q]; rw [ite_eq_left hq]; exact hεq q hq)
      exact ⟨P, fun _ => ⟨hma, hale, hann, hac0, hadp, hWL⟩⟩
    · obtain ⟨P, _⟩ := hres (r_q q) (s_q q)
        (by simp [r_q, hq]) (by simp [s_q, hq]) (by simp [r_q, s_q, hq]) (e_q q) (by simp [e_q, hq])
      exact ⟨P, fun h => absurd h hq⟩
  obtain ⟨Pq, hPq⟩ := Classical.skolem.mp hex_P
  have hdrop_m :
      (∑ q ∈ Qset, ∑ m ∈ Finset.Icc 1 ⌊2 * M₀⌋₊, ∑ n ∈ S_n q,
        W (m : ℝ) * b q n * geomDisp q.1 q.2 (εq q) C ξ m (2 ^ v * n)) =
      ∑ q ∈ Qset, ∑ m ∈ S_m, ∑ n ∈ S_n q,
        W (m : ℝ) * b q n * geomDisp (r_q q) (s_q q) (e_q q) C ξ m (2 ^ v * n) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [show r_q q = q.1 from ite_eq_left hq, show s_q q = q.2 from ite_eq_left hq, show e_q q = εq q from ite_eq_left hq]
    symm; refine Finset.sum_subset hSm_sub fun m hm hnot => ?_
    have hlt : (m : ℝ) < M₀ / 2 := by by_contra hge; push Not at hge; exact hnot (Finset.mem_filter.mpr ⟨hm, hge⟩)
    rw [hW_supp (m : ℝ) (fun h => by linarith [h.1])]; simp
  let Xq (q : ℕ × ℕ) : ℝ := 4 * Real.pi * Real.sqrt (M₀ * N_tot) / ((s_q q : ℝ) * C * Real.sqrt (r_q q : ℝ))
  have hXq_cmp (q : ℕ × ℕ) (hq : q ∈ Qset) : X_ref / 4 ≤ Xq q ∧ Xq q ≤ X_ref := by
    have hqm := hQset q hq
    unfold Xq X_ref; rw [show r_q q = q.1 from ite_eq_left hq, show s_q q = q.2 from ite_eq_left hq]
    have hq1_lo : (R₀ : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hqm.1
    have hq1_hi : (q.1 : ℝ) ≤ 2 * (R₀ : ℝ) := by exact_mod_cast hqm.2.1
    have hq2_lo : (S₀ : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hqm.2.2.1
    have hq2_hi : (q.2 : ℝ) ≤ 2 * (S₀ : ℝ) := by exact_mod_cast hqm.2.2.2.1
    have hq1_pos : (0 : ℝ) < (q.1 : ℝ) := by linarith only [hR₀pos, hq1_lo]
    have hq2_pos : (0 : ℝ) < (q.2 : ℝ) := by linarith only [hS₀pos, hq2_lo]
    have hnum_nn : 0 ≤ 4 * Real.pi * Real.sqrt (M₀ * N_tot) := by positivity
    constructor
    · have hden : (q.2 : ℝ) * C * Real.sqrt (q.1 : ℝ) ≤ 4 * ((S₀ : ℝ) * C * Real.sqrt (R₀ : ℝ)) := by
        have hsq1 : Real.sqrt (q.1 : ℝ) ≤ 2 * Real.sqrt (R₀ : ℝ) := by
          calc Real.sqrt (q.1 : ℝ) ≤ Real.sqrt (4 * (R₀ : ℝ)) := Real.sqrt_le_sqrt (by linarith)
            _ = 2 * Real.sqrt (R₀ : ℝ) := by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt (4 : ℝ) = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        calc (q.2 : ℝ) * C * Real.sqrt (q.1 : ℝ) ≤ (2 * (S₀ : ℝ) * C) * (2 * Real.sqrt (R₀ : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hq2_hi (by linarith)) hsq1 (Real.sqrt_nonneg _) (by positivity)
          _ = 4 * ((S₀ : ℝ) * C * Real.sqrt (R₀ : ℝ)) := by ring
      calc 4 * Real.pi * Real.sqrt (M₀ * N_tot) / ((S₀ : ℝ) * C * Real.sqrt (R₀ : ℝ)) / 4
          = 4 * Real.pi * Real.sqrt (M₀ * N_tot) / (4 * ((S₀ : ℝ) * C * Real.sqrt (R₀ : ℝ))) := by ring
        _ ≤ _ := div_le_div_of_nonneg_left hnum_nn (by positivity) hden
    · have hden : (S₀ : ℝ) * C * Real.sqrt (R₀ : ℝ) ≤ (q.2 : ℝ) * C * Real.sqrt (q.1 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hq2_lo (by linarith)) (Real.sqrt_le_sqrt hq1_lo) (Real.sqrt_nonneg _) (by positivity)
      exact div_le_div_of_nonneg_left hnum_nn (by positivity) hden
  have hterm_int (q : ℕ × ℕ) (hq : q ∈ Qset) (m : ℕ) (hm : m ∈ S_m) (n : ℕ) (hn : n ∈ S_n q) :
      Integrable (fun t : ℝ => W (m : ℝ) * b q n *
        (𝓕 (dispLogS : ℝ → ℂ) t *
          crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
          crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
          geom (r_q q) (s_q q) (e_q q) (fun w => phiTest (t + ξ) (Real.log (w / Xq q))) m (2 ^ v * n))) := by
    have hrp : 0 < r_q q := by rw [show r_q q = q.1 from ite_eq_left hq]; exact (hQset q hq).2.2.2.2.1.pos
    have hsp : 0 < s_q q := by rw [show s_q q = q.2 from ite_eq_left hq]; exact (hQset q hq).2.2.2.2.2.1.pos
    exact (bfi_kuz_geom_integrable (ε := e_q q) (ξ := ξ) hrp hsp hC hM₀ hNtot1
      (hSm_rng m hm).1 (hSm_rng m hm).2 (hn_tot_rng q hq n hn).1 (hn_tot_rng q hq n hn).2).const_mul _
  have hint_tot :
      Integrable (fun t : ℝ => ∑ q ∈ Qset, ∑ m ∈ S_m, ∑ n ∈ S_n q,
        W (m : ℝ) * b q n *
          (𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
            geom (r_q q) (s_q q) (e_q q) (fun w => phiTest (t + ξ) (Real.log (w / Xq q))) m (2 ^ v * n))) :=
    integrable_finset_sum_E Qset fun q hq => integrable_finset_sum_E S_m fun m hm =>
      integrable_finset_sum_E (S_n q) fun n hn => hterm_int q hq m hm n hn
  have hsum_int :
      (∑ q ∈ Qset, ∑ m ∈ S_m, ∑ n ∈ S_n q,
        W (m : ℝ) * b q n * geomDisp (r_q q) (s_q q) (e_q q) C ξ m (2 ^ v * n)) =
      ∫ t : ℝ, ∑ q ∈ Qset, ∑ m ∈ S_m, ∑ n ∈ S_n q,
        W (m : ℝ) * b q n *
          (𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
            geom (r_q q) (s_q q) (e_q q) (fun w => phiTest (t + ξ) (Real.log (w / Xq q))) m (2 ^ v * n)) := by
    rw [integral_finset_sum_E Qset fun q hq => integrable_finset_sum_E S_m fun m hm =>
      integrable_finset_sum_E (S_n q) fun n hn => hterm_int q hq m hm n hn]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [integral_finset_sum_E S_m fun m hm => integrable_finset_sum_E (S_n q) fun n hn => hterm_int q hq m hm n hn]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finset_sum_E (S_n q) fun n hn => hterm_int q hq m hm n hn]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hrp : 0 < r_q q := by rw [show r_q q = q.1 from ite_eq_left hq]; exact (hQset q hq).2.2.2.2.1.pos
    have hsp : 0 < s_q q := by rw [show s_q q = q.2 from ite_eq_left hq]; exact (hQset q hq).2.2.2.2.2.1.pos
    rw [integral_const_mul, ← bfi_kuz_geom_eq_integral (ε := e_q q) (ξ := ξ) hrp hsp hC hM₀ hNtot1
      (hSm_rng m hm).1 (hSm_rng m hm).2 (hn_tot_rng q hq n hn).1 (hn_tot_rng q hq n hn).2]
  set B_core : ℝ := (1 + |ξ|) ^ 6 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
    (max 1 (Z_ref / Y₁)) ^ ((1 : ℝ) / 4) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
    K_W * Q_lev ^ (δ / 2) *
    Real.sqrt ((Nat.log 2 (2 * ⌊4 * N₀⌋₊) + 2 : ℕ) : ℝ) *
    (1 + 8 * N₀ / Q_lev) *
    Real.sqrt ((Q_lev + Y₁) * M₀) *
    Real.sqrt (∑ q ∈ Qset, coeffSq (S_n q) (b q))
  have hBcore_nn : 0 ≤ B_core := by
    have : 0 ≤ ∑ q ∈ Qset, coeffSq (S_n q) (b q) := Finset.sum_nonneg fun _ _ => coeffSq_nonneg _ _
    unfold B_core; positivity
  have hpt_t (t : ℝ) :
      ‖∑ q ∈ Qset, ∑ m ∈ S_m, ∑ n ∈ S_n q,
        W (m : ℝ) * b q n *
          (𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
            geom (r_q q) (s_q q) (e_q q) (fun w => phiTest (t + ξ) (Real.log (w / Xq q))) m (2 ^ v * n))‖ ≤
        (C_dl * (3 * r7KernelConstant * C_phi * A) *
          (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst + 200 * bfiDiConst * C_log) * B_core) *
          (1 + t ^ 2)⁻¹ := by
    let W_t : ℝ → ℂ := fun x => if 0 < x then W x * crossCuspExp (-(t + ξ) / 2 * Real.log (x / M₀)) else 0
    have hWt_props := smooth_mul_logExp_deriv_bound_C2 hM₀ hKW hW_sm hW_supp hW_deriv (-(t + ξ) / 2)
    let b_t (q : ℕ × ℕ) (n : ℕ) : ℂ :=
      b q n * crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot))
    have hcsq_bt (q : ℕ × ℕ) : coeffSq (S_n q) (b_t q) = coeffSq (S_n q) (b q) := by
      unfold coeffSq b_t; refine Finset.sum_congr rfl fun n _ => by rw [norm_mul, crossCuspExp_norm, mul_one]
    have hWt_le (m : ℕ) (hm : m ∈ S_m) : ‖W_t (m : ℝ)‖ ≤ K_W := by
      have hmpos : (0 : ℝ) < (m : ℝ) := by linarith [(hSm_rng m hm).1]
      dsimp only [W_t]; rw [ite_eq_left hmpos, norm_mul, crossCuspExp_norm, mul_one]
      simpa [iteratedDeriv_zero] using hW_deriv 0 (by decide) (m : ℝ)
    have hrew :
        (∑ q ∈ Qset, ∑ m ∈ S_m, ∑ n ∈ S_n q,
          W (m : ℝ) * b q n *
            (𝓕 (dispLogS : ℝ → ℂ) t *
              crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
              crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
              geom (r_q q) (s_q q) (e_q q) (fun w => phiTest (t + ξ) (Real.log (w / Xq q))) m (2 ^ v * n))) =
        𝓕 (dispLogS : ℝ → ℂ) t *
          ∑ q ∈ Qset, ∑ m ∈ S_m, ∑ n ∈ S_n q,
            W_t (m : ℝ) * b_t q n *
              geom (r_q q) (s_q q) (e_q q) (fun w => phiTest (t + ξ) (Real.log (w / Xq q))) m (2 ^ v * n) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
      have hmpos : (0 : ℝ) < (m : ℝ) := by linarith [(hSm_rng m hm).1]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [W_t, b_t]; rw [ite_eq_left hmpos]; ring
    have hws_app :
        (∑ q ∈ Qset,
          let _ := (Pq q).mΩ
          ∫ i, Y₁ ^ (2 * (Pq q).a i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M₀⌋₊, W_t (m : ℝ) * (Pq q).B i m‖ ^ 2 ∂((Pq q).μd 0)) ≤
        C_ws * (1000 * K_W * (1 + |-(t + ξ) / 2|) ^ 2) ^ 2 * Q_lev ^ δ * (Q_lev + Y₁) * M₀ := by
      let : ∀ q, MeasurableSpace (Pq q).Ω := fun q => (Pq q).mΩ
      exact hCws R₀ S₀ M₀ Y₁ (1000 * K_W * (1 + |-(t + ξ) / 2|) ^ 2) W_t
        hR₀ hS₀ hM₀ hMQ hY₁ hYQ (by positivity) hWt_props.1 hWt_props.2.1 hWt_props.2.2
        Qset (fun q hq => ⟨(hQset q hq).1, (hQset q hq).2.1, (hQset q hq).2.2.1, (hQset q hq).2.2.2.1⟩)
        (fun q => (Pq q).Ω) (fun q => (Pq q).μd) (fun q => (Pq q).μc)
        (fun q => (Pq q).B) (fun q => (Pq q).a) (fun _ => 1) (fun _ _ => by norm_num)
        (fun q hq => by
          rw [← show r_q q = q.1 from ite_eq_left hq, ← show s_q q = q.2 from ite_eq_left hq]
          exact (hPq q hq).2.2.2.2.2)
    have hsum_q :
        ‖∑ q ∈ Qset, ∑ m ∈ S_m, ∑ n ∈ S_n q,
            W_t (m : ℝ) * b_t q n *
              geom (r_q q) (s_q q) (e_q q) (fun w => phiTest (t + ξ) (Real.log (w / Xq q))) m (2 ^ v * n)‖ ≤
          (3 * r7KernelConstant * C_phi * A) *
            (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst + 200 * bfiDiConst * C_log) *
            (1 + |t|) ^ 6 * B_core :=
      bfi_kuz_level_per_t (v := v) hδ hA_nn hCphi1 hCws_pos hCphi hR₀ hS₀ hQset hnz_q
        (fun q hq => ite_eq_left hq) (fun q hq => ite_eq_left hq) Pq hPq
        rfl rfl rfl rfl hM₀ hMQ hN₀ hY₁ hYQ hKW hXref_pos hXq_cmp hSn_sub hWt_props.2.1 hWt_le
        hws_app hcsq_bt rfl
    have hF_t : ‖𝓕 (dispLogS : ℝ → ℂ) t‖ * (1 + |t|) ^ 6 ≤ C_dl * (1 + t ^ 2)⁻¹ := by
      have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by have := sq_abs t; nlinarith only [this, abs_nonneg t]
      calc ‖𝓕 (dispLogS : ℝ → ℂ) t‖ * (1 + |t|) ^ 6
          ≤ (C_dl / (1 + |t|) ^ 8) * (1 + |t|) ^ 6 := mul_le_mul_of_nonneg_right (hCdl t) (by positivity)
        _ = C_dl / (1 + |t|) ^ 2 := by
            rw [show (1 + |t|) ^ 8 = (1 + |t|) ^ 2 * (1 + |t|) ^ 6 by ring]
            field_simp [show (1 + |t|) ^ 2 ≠ 0 by positivity, show (1 + |t|) ^ 6 ≠ 0 by positivity]
        _ ≤ C_dl / (1 + t ^ 2) := div_le_div_of_nonneg_left hCdl_pos.le (by positivity) hsq
        _ = C_dl * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
    rw [hrew, norm_mul]
    have hdi := bfiDiConst_pos.le
    have hClog_nn : 0 ≤ C_log := Real.sqrt_nonneg _
    calc ‖𝓕 (dispLogS : ℝ → ℂ) t‖ *
          ‖∑ q ∈ Qset, ∑ m ∈ S_m, ∑ n ∈ S_n q,
            W_t (m : ℝ) * b_t q n *
              geom (r_q q) (s_q q) (e_q q) (fun w => phiTest (t + ξ) (Real.log (w / Xq q))) m (2 ^ v * n)‖
        ≤ ‖𝓕 (dispLogS : ℝ → ℂ) t‖ *
            ((3 * r7KernelConstant * C_phi * A) *
              (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst + 200 * bfiDiConst * C_log) *
              (1 + |t|) ^ 6 * B_core) := mul_le_mul_of_nonneg_left hsum_q (norm_nonneg _)
      _ = ((3 * r7KernelConstant * C_phi * A) *
            (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst + 200 * bfiDiConst * C_log) * B_core) *
            (‖𝓕 (dispLogS : ℝ → ℂ) t‖ * (1 + |t|) ^ 6) := by ac_rfl
      _ ≤ ((3 * r7KernelConstant * C_phi * A) *
            (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst + 200 * bfiDiConst * C_log) * B_core) *
            (C_dl * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hF_t (mul_nonneg (by positivity) hBcore_nn)
      _ = _ := by ac_rfl
  rw [hdrop_m, hsum_int]
  calc ‖∫ t : ℝ, ∑ q ∈ Qset, ∑ m ∈ S_m, ∑ n ∈ S_n q,
          W (m : ℝ) * b q n *
            (𝓕 (dispLogS : ℝ → ℂ) t *
              crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
              crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
              geom (r_q q) (s_q q) (e_q q) (fun w => phiTest (t + ξ) (Real.log (w / Xq q))) m (2 ^ v * n))‖
      ≤ ∫ t : ℝ, ‖∑ q ∈ Qset, ∑ m ∈ S_m, ∑ n ∈ S_n q,
          W (m : ℝ) * b q n *
            (𝓕 (dispLogS : ℝ → ℂ) t *
              crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
              crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
              geom (r_q q) (s_q q) (e_q q) (fun w => phiTest (t + ξ) (Real.log (w / Xq q))) m (2 ^ v * n))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (C_dl * (3 * r7KernelConstant * C_phi * A) *
          (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst + 200 * bfiDiConst * C_log) * B_core) *
          (1 + t ^ 2)⁻¹ := integral_mono hint_tot.norm (integrable_inv_one_add_sq.const_mul _) hpt_t
    _ = (Real.pi * C_dl * (3 * r7KernelConstant * C_phi * A) *
          (4000 * Real.sqrt C_ws * Real.sqrt bfiDiConst + 200 * bfiDiConst * C_log)) * B_core := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq]; ac_rfl
    _ ≤ max 1 C_la_val * B_core := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hBcore_nn
        unfold C_la_val
        have hdi := bfiDiConst_pos.le
        have hClog_nn : 0 ≤ C_log := Real.sqrt_nonneg _
        have hA1 : A ≤ A + 1 := by linarith
        gcongr
    _ = _ := by unfold B_core; simp only [mul_assoc]

end
end Bfi47
