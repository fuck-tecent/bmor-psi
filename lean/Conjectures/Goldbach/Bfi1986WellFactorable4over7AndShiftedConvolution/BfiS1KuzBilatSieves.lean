import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1KuzCore

namespace Bfi47

open Finset MeasureTheory Filter Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

/-! ### 4. Engine 3: Bilateral exceptional-averaged Kuznetsov bound (Case 1) -/

set_option maxHeartbeats 800000 in
/-- Left-side `Y₁`-weighted `L²` bound for `Odd f` smooth bilinear packets via `hecke_odd_prod_eq`,
4-box partition of `Pairs ⊆ [U₀, 4 U₀]²`, and `watt_prod_sieve_discrete_gen`,
assuming only `d_f ∣ g_tot * p.1 * p.2` for all `p ∈ Pairs`. -/
theorem bfi_kuz_bilateral_left_sieve_dvd {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ (U₀ g_tot d_f : ℕ) (F M Y₁ KΦ KW : ℝ) (Φ W : ℝ → ℂ),
        1 ≤ U₀ → 1 ≤ g_tot → 1 ≤ d_f → Odd d_f →
        let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
        1 ≤ F → 1 ≤ M →
        4 * (d_f : ℝ) * F ≤ Q_lev →
        (d_f : ℝ) * F * M ≤ Q_lev →
        ((d_f : ℝ) * F) ^ 3 * M ≤ Q_lev ^ (2 - δ) →
        1 ≤ Y₁ → (d_f : ℝ) * F * Y₁ ≤ Q_lev →
        0 ≤ KΦ → 0 ≤ KW →
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        ∀ (Pairs : Finset (ℕ × ℕ)),
          (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀) →
          (∀ p ∈ Pairs, d_f ∣ g_tot * p.1 * p.2) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ p, MeasurableSpace (Ω p)]
          (μd μc : ∀ p, ℕ → Measure (Ω p))
          (B : ∀ p, Ω p → ℕ → ℂ) (t a : ∀ p, Ω p → ℝ),
          (∀ p ∈ Pairs, onRay (B p) (t p)) →
          (∀ p ∈ Pairs, ∀ i, |t p i| ≤ r7Radius (1 / 4)) →
          (∀ p ∈ Pairs, WeightedSide (g_tot * p.1 * p.2) 1 (fun j => μd p j + μc p j) (B p) (a p)) →
        (∑ p ∈ Pairs,
          ∫ i, Y₁ ^ (2 * a p i) *
            ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                Φ (f : ℝ) * W (m : ℝ) * B p i (d_f * f * m)‖ ^ 2 ∂(μd p 0)) ≤
          C_L * KΦ ^ 2 * KW ^ 2 * Q_lev ^ δ * (Q_lev / (d_f : ℝ)) * F * M := by
  set δ₁ : ℝ := min (δ / 12) (1 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by norm_num)
  have hδ₁_le_δ : δ₁ ≤ δ := (min_le_left _ _).trans (by linarith)
  have hδ₁_le_half : δ₁ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C_wp, hCwp_pos, hCwp⟩ := watt_prod_sieve_discrete_gen hδ₁_pos
  obtain ⟨C_ub, hCub1, hCub⟩ := exists_unitBump1_C4_bound
  set C_log : ℝ := 4 * (1 + (δ / 4)⁻¹) * (4 : ℝ) ^ (δ / 4)
  refine ⟨27 * 12 * 16 * 4 ^ (4 * δ₁) * C_wp * C_ub ^ 4 * C_log ^ 2, by positivity, ?_⟩
  intro U₀ g_tot d_f F M Y₁ KΦ KW Φ W hU₀ hg_pos hd_f hd_odd Q_lev
    hF hM h4F hFM hcube hY₁ hFY₁ hKΦ hKW hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd
    Pairs hPairs hdvd Ω _ μd μc B t a hray ht_bd hWside
  have hQlev1 : 1 ≤ Q_lev := by
    unfold Q_lev
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg_pos) (one_le_pow₀ (by exact_mod_cast hU₀))
  have hY1pos : 0 < Y₁ := by linarith
  set L : ℕ := Nat.log 2 ⌊2 * F⌋₊ + 2
  have hL_gt : 2 * F < (2 : ℝ) ^ L := by
    have h1 : ⌊2 * F⌋₊ < 2 ^ (Nat.log 2 ⌊2 * F⌋₊ + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have h2 : 2 * F < (⌊2 * F⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * F)
    have h3 : ((⌊2 * F⌋₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 ⌊2 * F⌋₊ + 1) := by exact_mod_cast h1
    have h4 : (2 : ℝ) ^ (Nat.log 2 ⌊2 * F⌋₊ + 1) ≤ (2 : ℝ) ^ L :=
      pow_le_pow_right₀ (by norm_num) (by unfold L; omega)
    push_cast at h3; linarith
  have hrad3 : r7Radius (1 / 4) ≤ 3 := by
    unfold r7Radius
    have h1 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans_eq (Real.rpow_one 2)
    have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 4))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
    linarith
  -- Step 1: For each `p ∈ Pairs`, use `hecke_odd_prod_eq` + CS over `k ∈ range L`.
  have hper_p (p : ℕ × ℕ) (hp : p ∈ Pairs) :
      (∫ i, Y₁ ^ (2 * a p i) *
        ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            Φ (f : ℝ) * W (m : ℝ) * B p i (d_f * f * m)‖ ^ 2 ∂(μd p 0)) ≤
      27 * (L : ℝ) * ∑ k ∈ Finset.range L,
        let F0 := max 1 (F / (2 : ℝ) ^ k)
        let F1 := max 1 (F / (2 : ℝ) ^ (k + 1))
        let F2 := max 1 (F / (2 : ℝ) ^ (k + 2))
        let M0 := max 1 (M / (2 : ℝ) ^ k)
        ((∫ i, Y₁ ^ (2 * a p i) *
            ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * F0 * M0⌋₊,
              prodCoeff d_f (rescaledBump Φ F k) (rescaledBump W M k) F0 M0 n * B p i n‖ ^ 2 ∂(μd p 0)) +
         (∫ i, Y₁ ^ (2 * a p i) *
            ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * F1 * M0⌋₊,
              prodCoeff d_f (rescaledBump Φ F (k + 1)) (rescaledBump W M k) F1 M0 n * B p i n‖ ^ 2 ∂(μd p 0)) +
         (∫ i, Y₁ ^ (2 * a p i) *
            ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * F2 * M0⌋₊,
              prodCoeff d_f (rescaledBump Φ F (k + 2)) (rescaledBump W M k) F2 M0 n * B p i n‖ ^ 2 ∂(μd p 0))) := by
    let pkt (a_e b_e : ℕ) (i : Ω p) : ℂ :=
      let Fa := max 1 (F / (2 : ℝ) ^ a_e)
      let Mb := max 1 (M / (2 : ℝ) ^ b_e)
      ∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * Fa * Mb⌋₊,
        prodCoeff d_f (rescaledBump Φ F a_e) (rescaledBump W M b_e) Fa Mb n * B p i n
    have hpkt_int (a_e b_e : ℕ) :
        Integrable (fun i => Y₁ ^ (2 * a p i) * ‖pkt a_e b_e i‖ ^ 2) (μd p 0) := by
      let Fa := max 1 (F / (2 : ℝ) ^ a_e)
      let Mb := max 1 (M / (2 : ℝ) ^ b_e)
      have hW := (hWside p hp Y₁ hY₁ 0 (Finset.Icc 1 ⌊4 * (d_f : ℝ) * Fa * Mb⌋₊)
        (fun n hn => (Finset.mem_Icc.mp hn).1)
        (prodCoeff d_f (rescaledBump Φ F a_e) (rescaledBump W M b_e) Fa Mb)).1.mono_measure
        (Measure.le_add_right le_rfl)
      convert hW using 1; funext i; simp [pkt, packet, Fa, Mb]
    have hpt (i : Ω p) :
        Y₁ ^ (2 * a p i) *
          ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              Φ (f : ℝ) * W (m : ℝ) * B p i (d_f * f * m)‖ ^ 2 ≤
        27 * (L : ℝ) * ∑ k ∈ Finset.range L,
          (Y₁ ^ (2 * a p i) * ‖pkt k k i‖ ^ 2 +
           Y₁ ^ (2 * a p i) * ‖pkt (k + 1) k i‖ ^ 2 +
           Y₁ ^ (2 * a p i) * ‖pkt (k + 2) k i‖ ^ 2) := by
      rw [hecke_odd_prod_eq (hray p hp) hd_odd hF hM hΦ_supp hW_supp hL_gt i]
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sum_le (Finset.range L) (fun k => pkt k k i - (t p i : ℂ) * pkt (k + 1) k i + pkt (k + 2) k i)) 2
      have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range L)
        (f := fun k => ‖pkt k k i - (t p i : ℂ) * pkt (k + 1) k i + pkt (k + 2) k i‖)
      rw [Finset.card_range] at h2
      have h3 (k : ℕ) :
          ‖pkt k k i - (t p i : ℂ) * pkt (k + 1) k i + pkt (k + 2) k i‖ ^ 2 ≤
            27 * (‖pkt k k i‖ ^ 2 + ‖pkt (k + 1) k i‖ ^ 2 + ‖pkt (k + 2) k i‖ ^ 2) := by
        have ht3 : ‖(t p i : ℂ)‖ ≤ 3 := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact (ht_bd p hp i).trans hrad3
        have htri : ‖pkt k k i - (t p i : ℂ) * pkt (k + 1) k i + pkt (k + 2) k i‖ ≤
            ‖pkt k k i‖ + 3 * ‖pkt (k + 1) k i‖ + ‖pkt (k + 2) k i‖ := by
          have ha := norm_add_le (pkt k k i - (t p i : ℂ) * pkt (k + 1) k i) (pkt (k + 2) k i)
          have hb := norm_sub_le (pkt k k i) ((t p i : ℂ) * pkt (k + 1) k i)
          rw [norm_mul] at hb
          have hc : ‖(t p i : ℂ)‖ * ‖pkt (k + 1) k i‖ ≤ 3 * ‖pkt (k + 1) k i‖ :=
            mul_le_mul_of_nonneg_right ht3 (norm_nonneg _)
          linarith
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        refine hsq.trans ?_
        nlinarith [sq_nonneg (‖pkt k k i‖ - 3 * ‖pkt (k + 1) k i‖),
          sq_nonneg (‖pkt k k i‖ - ‖pkt (k + 2) k i‖),
          sq_nonneg (3 * ‖pkt (k + 1) k i‖ - ‖pkt (k + 2) k i‖),
          sq_nonneg ‖pkt k k i‖, sq_nonneg ‖pkt (k + 1) k i‖, sq_nonneg ‖pkt (k + 2) k i‖]
      have h4 : ‖∑ k ∈ Finset.range L, (pkt k k i - (t p i : ℂ) * pkt (k + 1) k i + pkt (k + 2) k i)‖ ^ 2 ≤
          27 * (L : ℝ) * ∑ k ∈ Finset.range L, (‖pkt k k i‖ ^ 2 + ‖pkt (k + 1) k i‖ ^ 2 + ‖pkt (k + 2) k i‖ ^ 2) := by
        calc _ ≤ (L : ℝ) * ∑ k ∈ Finset.range L, ‖pkt k k i - (t p i : ℂ) * pkt (k + 1) k i + pkt (k + 2) k i‖ ^ 2 :=
              h1.trans h2
          _ ≤ (L : ℝ) * ∑ k ∈ Finset.range L, 27 * (‖pkt k k i‖ ^ 2 + ‖pkt (k + 1) k i‖ ^ 2 + ‖pkt (k + 2) k i‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h3 k) (Nat.cast_nonneg _)
          _ = 27 * (L : ℝ) * ∑ k ∈ Finset.range L, (‖pkt k k i‖ ^ 2 + ‖pkt (k + 1) k i‖ ^ 2 + ‖pkt (k + 2) k i‖ ^ 2) := by
              rw [← Finset.mul_sum]; ring
      calc Y₁ ^ (2 * a p i) * ‖∑ k ∈ Finset.range L, (pkt k k i - (t p i : ℂ) * pkt (k + 1) k i + pkt (k + 2) k i)‖ ^ 2
          ≤ Y₁ ^ (2 * a p i) * (27 * (L : ℝ) * ∑ k ∈ Finset.range L,
              (‖pkt k k i‖ ^ 2 + ‖pkt (k + 1) k i‖ ^ 2 + ‖pkt (k + 2) k i‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hY1pos.le _)
        _ = 27 * (L : ℝ) * ∑ k ∈ Finset.range L,
              (Y₁ ^ (2 * a p i) * ‖pkt k k i‖ ^ 2 + Y₁ ^ (2 * a p i) * ‖pkt (k + 1) k i‖ ^ 2 +
                Y₁ ^ (2 * a p i) * ‖pkt (k + 2) k i‖ ^ 2) := by
            rw [← mul_assoc, mul_comm (Y₁ ^ (2 * a p i)), mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    -- Integrability of LHS via `WeightedSide` on `S_L = Icc 1 ⌊4 d_f F M⌋₊`!
    have hlhs_int : Integrable (fun i => Y₁ ^ (2 * a p i) *
        ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            Φ (f : ℝ) * W (m : ℝ) * B p i (d_f * f * m)‖ ^ 2) (μd p 0) := by
      let c_L (n : ℕ) : ℂ := ∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        if d_f * f * m = n then Φ (f : ℝ) * W (m : ℝ) else 0
      have hW := (hWside p hp Y₁ hY₁ 0 (Finset.Icc 1 ⌊4 * (d_f : ℝ) * F * M⌋₊)
        (fun n hn => (Finset.mem_Icc.mp hn).1) c_L).1.mono_measure (Measure.le_add_right le_rfl)
      convert hW using 1; funext i; congr 3
      symm
      unfold packet c_L; simp only [pow_zero, one_mul, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f hf => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm => ?_
      have hfI := Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1
      have hmI := Finset.mem_Icc.mp hm
      have hmem : d_f * f * m ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * F * M⌋₊ := by
        refine Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hd_f hfI.1) hmI.1, Nat.le_floor ?_⟩
        have hfR : (f : ℝ) ≤ 2 * F := (Nat.cast_le.mpr hfI.2).trans (Nat.floor_le (by linarith))
        have hmR : (m : ℝ) ≤ 2 * M := (Nat.cast_le.mpr hmI.2).trans (Nat.floor_le (by linarith))
        push_cast
        calc (d_f : ℝ) * (f : ℝ) * (m : ℝ) ≤ (d_f : ℝ) * (2 * F) * (2 * M) := by gcongr
          _ = 4 * (d_f : ℝ) * F * M := by ring
      rw [Finset.sum_eq_single (d_f * f * m)]
      · simp
      · intro n _ hne; rw [ite_eq_right (Ne.symm hne)]
      · intro hnot; exact absurd hmem hnot
    have hrhs_int : Integrable (fun i => 27 * (L : ℝ) * ∑ k ∈ Finset.range L,
        (Y₁ ^ (2 * a p i) * ‖pkt k k i‖ ^ 2 +
         Y₁ ^ (2 * a p i) * ‖pkt (k + 1) k i‖ ^ 2 +
         Y₁ ^ (2 * a p i) * ‖pkt (k + 2) k i‖ ^ 2)) (μd p 0) :=
      (integrable_finset_sum_E _ fun k _ => ((hpkt_int k k).add (hpkt_int (k + 1) k)).add (hpkt_int (k + 2) k)).const_mul _
    calc (∫ i, Y₁ ^ (2 * a p i) *
            ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                Φ (f : ℝ) * W (m : ℝ) * B p i (d_f * f * m)‖ ^ 2 ∂(μd p 0))
        ≤ ∫ i, 27 * (L : ℝ) * ∑ k ∈ Finset.range L,
            (Y₁ ^ (2 * a p i) * ‖pkt k k i‖ ^ 2 +
             Y₁ ^ (2 * a p i) * ‖pkt (k + 1) k i‖ ^ 2 +
             Y₁ ^ (2 * a p i) * ‖pkt (k + 2) k i‖ ^ 2) ∂(μd p 0) := integral_mono hlhs_int hrhs_int hpt
      _ = 27 * (L : ℝ) * ∑ k ∈ Finset.range L,
            ((∫ i, Y₁ ^ (2 * a p i) * ‖pkt k k i‖ ^ 2 ∂(μd p 0)) +
             (∫ i, Y₁ ^ (2 * a p i) * ‖pkt (k + 1) k i‖ ^ 2 ∂(μd p 0)) +
             (∫ i, Y₁ ^ (2 * a p i) * ‖pkt (k + 2) k i‖ ^ 2 ∂(μd p 0))) := by
          rw [integral_const_mul, integral_finset_sum_E (Finset.range L)
            (f := fun k i => Y₁ ^ (2 * a p i) * ‖pkt k k i‖ ^ 2 +
              Y₁ ^ (2 * a p i) * ‖pkt (k + 1) k i‖ ^ 2 +
              Y₁ ^ (2 * a p i) * ‖pkt (k + 2) k i‖ ^ 2)
            (fun k _ => ((hpkt_int k k).add (hpkt_int (k + 1) k)).add (hpkt_int (k + 2) k))]
          congr 1; refine Finset.sum_congr rfl fun k _ => ?_
          have h12 : Integrable (fun i => Y₁ ^ (2 * a p i) * ‖pkt k k i‖ ^ 2 +
              Y₁ ^ (2 * a p i) * ‖pkt (k + 1) k i‖ ^ 2) (μd p 0) :=
            (hpkt_int k k).add (hpkt_int (k + 1) k)
          rw [integral_add h12 (hpkt_int (k + 2) k),
            integral_add (hpkt_int k k) (hpkt_int (k + 1) k)]
  -- Step 2: For ANY `(a_e, b_e)`, bound `∑ p ∈ Pairs` by splitting `Pairs` into 4 boxes and calling `watt_prod_sieve_discrete_gen`!
  have hsingle_prod (a_e b_e : ℕ) :
      let Fa := max 1 (F / (2 : ℝ) ^ a_e)
      let Mb := max 1 (M / (2 : ℝ) ^ b_e)
      (∑ p ∈ Pairs, ∫ i, Y₁ ^ (2 * a p i) *
        ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * Fa * Mb⌋₊,
          prodCoeff d_f (rescaledBump Φ F a_e) (rescaledBump W M b_e) Fa Mb n * B p i n‖ ^ 2 ∂(μd p 0)) ≤
      (16 * 4 ^ (4 * δ₁) * C_wp * C_ub ^ 4) * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ₁) * (Q_lev / (d_f : ℝ)) * F * M := by
    intro Fa Mb
    have hΦ' := rescaledBump_C4_props hF hKΦ hCub1 hCub hΦ_sm hΦ_supp hΦ_bd a_e
    have hW' := rescaledBump_C4_props hM hKW hCub1 hCub hW_sm hW_supp hW_bd b_e
    -- Helper: bound on any single subbox `Pbox ⊆ Pairs` with `p.1 ∈ [R₁, 2 R₁], p.2 ∈ [S₁, 2 S₁]`,
    -- `R₁ = 2^i₁ * U₀`, `S₁ = 2^i₂ * U₀` (`i₁, i₂ ∈ {0, 1}`).
    have hbox (i₁ i₂ : ℕ) (hi₁ : i₁ ≤ 1) (hi₂ : i₂ ≤ 1) (Pbox : Finset (ℕ × ℕ))
        (hPsub : Pbox ⊆ Pairs)
        (hPrng : ∀ p ∈ Pbox, 2 ^ i₁ * U₀ ≤ p.1 ∧ p.1 ≤ 2 * (2 ^ i₁ * U₀) ∧
          2 ^ i₂ * U₀ ≤ p.2 ∧ p.2 ≤ 2 * (2 ^ i₂ * U₀)) :
        (∑ p ∈ Pbox, ∫ i, Y₁ ^ (2 * a p i) *
          ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * Fa * Mb⌋₊,
            prodCoeff d_f (rescaledBump Φ F a_e) (rescaledBump W M b_e) Fa Mb n * B p i n‖ ^ 2 ∂(μd p 0)) ≤
        (4 * 4 ^ (4 * δ₁) * C_wp * C_ub ^ 4) * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ₁) * (Q_lev / (d_f : ℝ)) * F * M := by
      set R_b : ℕ := g_tot * (2 ^ i₁ * U₀)
      set S_b : ℕ := 2 ^ i₂ * U₀
      have hRb1 : 1 ≤ R_b := Nat.mul_pos hg_pos (Nat.mul_pos (by positivity) hU₀)
      have hSb1 : 1 ≤ S_b := Nat.mul_pos (by positivity) hU₀
      set Q_b : ℝ := (R_b : ℝ) * (S_b : ℝ)
      have hQb_ge : Q_lev ≤ Q_b := by
        unfold Q_b R_b S_b Q_lev; push_cast
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i₁ := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ i₂ := one_le_pow₀ (by norm_num)
        have : (g_tot : ℝ) * ((2 : ℝ) ^ i₁ * (U₀ : ℝ)) * ((2 : ℝ) ^ i₂ * (U₀ : ℝ)) =
            ((2 : ℝ) ^ i₁ * (2 : ℝ) ^ i₂) * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2) := by ring
        rw [this]
        exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h1 h2)
      have hQb_le : Q_b ≤ 4 * Q_lev := by
        unfold Q_b R_b S_b Q_lev; push_cast
        have h1 : (2 : ℝ) ^ i₁ ≤ 2 := (pow_le_pow_right₀ (by norm_num) hi₁).trans_eq (pow_one 2)
        have h2 : (2 : ℝ) ^ i₂ ≤ 2 := (pow_le_pow_right₀ (by norm_num) hi₂).trans_eq (pow_one 2)
        have h12 : (2 : ℝ) ^ i₁ * (2 : ℝ) ^ i₂ ≤ 4 := by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ i₁ by positivity]
        calc (g_tot : ℝ) * ((2 : ℝ) ^ i₁ * (U₀ : ℝ)) * ((2 : ℝ) ^ i₂ * (U₀ : ℝ))
            = ((2 : ℝ) ^ i₁ * (2 : ℝ) ^ i₂) * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2) := by ring
          _ ≤ 4 * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h12 (by positivity)
      let φ (p : ℕ × ℕ) : ℕ × ℕ := (g_tot * p.1, p.2)
      let Qbox : Finset (ℕ × ℕ) := Pbox.image φ
      have hφ_inj : ∀ p ∈ Pbox, ∀ q ∈ Pbox, φ p = φ q → p = q := fun p _ q _ h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h; dsimp only [φ] at h1 h2
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hg_pos h1) h2
      let invφ (q : ℕ × ℕ) : ℕ × ℕ := (q.1 / g_tot, q.2)
      have hinv (p : ℕ × ℕ) : invφ (φ p) = p :=
        Prod.ext (Nat.mul_div_cancel_left p.1 hg_pos) rfl
      have hsum_eq :
          (∑ p ∈ Pbox, ∫ i, Y₁ ^ (2 * a p i) *
            ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * Fa * Mb⌋₊,
              prodCoeff d_f (rescaledBump Φ F a_e) (rescaledBump W M b_e) Fa Mb n * B p i n‖ ^ 2 ∂(μd p 0)) =
          ∑ q ∈ Qbox, ∫ i, Y₁ ^ (2 * a (invφ q) i) *
            ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * Fa * Mb⌋₊,
              prodCoeff d_f (rescaledBump Φ F a_e) (rescaledBump W M b_e) Fa Mb n * B (invφ q) i n‖ ^ 2 ∂(μd (invφ q) 0) := by
        rw [Finset.sum_image hφ_inj]
        refine Finset.sum_congr rfl fun p _ => by rw [hinv p]
      rw [hsum_eq]
      have h4F' : 4 * (d_f : ℝ) * Fa ≤ Q_b := by
        calc 4 * (d_f : ℝ) * Fa ≤ 4 * (d_f : ℝ) * F := by gcongr; exact hΦ'.2.1
          _ ≤ Q_lev := h4F
          _ ≤ Q_b := hQb_ge
      have hFM' : (d_f : ℝ) * Fa * Mb ≤ Q_b := by
        calc (d_f : ℝ) * Fa * Mb ≤ (d_f : ℝ) * F * M := by gcongr; exact hΦ'.2.1; exact hW'.2.1
          _ ≤ Q_lev := hFM
          _ ≤ Q_b := hQb_ge
      have hcube' : ((d_f : ℝ) * Fa) ^ 3 * Mb ≤ Q_b ^ (2 - δ₁) := by
        calc ((d_f : ℝ) * Fa) ^ 3 * Mb ≤ ((d_f : ℝ) * F) ^ 3 * M := by gcongr; exact hΦ'.2.1; exact hW'.2.1
          _ ≤ Q_lev ^ (2 - δ) := hcube
          _ ≤ Q_lev ^ (2 - δ₁) := Real.rpow_le_rpow_of_exponent_le hQlev1 (by linarith)
          _ ≤ Q_b ^ (2 - δ₁) := Real.rpow_le_rpow (by positivity) hQb_ge (by linarith)
      have hFY₁' : (d_f : ℝ) * Fa * Y₁ ≤ Q_b := by
        calc (d_f : ℝ) * Fa * Y₁ ≤ (d_f : ℝ) * F * Y₁ := by gcongr; exact hΦ'.2.1
          _ ≤ Q_lev := hFY₁
          _ ≤ Q_b := hQb_ge
      have hwp := hCwp R_b S_b d_f Fa Mb Y₁ (C_ub * KΦ) (C_ub * KW)
        (rescaledBump Φ F a_e) (rescaledBump W M b_e) 1 hRb1 hSb1 hd_f (by norm_num)
        hΦ'.1 hW'.1 h4F' hFM' hcube' hY₁ hFY₁' (by positivity) (by positivity)
        hΦ'.2.2.1 hΦ'.2.2.2.1 hΦ'.2.2.2.2 hW'.2.2.1 hW'.2.2.2.1 hW'.2.2.2.2 Qbox
        (fun q hq => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          have hr := hPrng p hp
          refine ⟨Nat.mul_le_mul_left g_tot hr.1, ?_, hr.2.2.1, hr.2.2.2, ?_⟩
          · dsimp only [φ, R_b]; calc g_tot * p.1 ≤ g_tot * (2 * (2 ^ i₁ * U₀)) := Nat.mul_le_mul_left _ hr.2.1
              _ = 2 * (g_tot * (2 ^ i₁ * U₀)) := by ring
          · dsimp only [φ]; exact hdvd p (hPsub hp))
        (fun q => Ω (invφ q))
        (fun q => μd (invφ q)) (fun q => μc (invφ q)) (fun q => B (invφ q)) (fun q => a (invφ q))
        (fun q hq => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          rw [hinv p]
          have h1 : (φ p).1 * (φ p).2 = g_tot * p.1 * p.2 := rfl
          rw [h1]; exact hWside p (hPsub hp))
      refine hwp.trans ?_
      have hQb_pow : Q_b ^ (4 * δ₁) ≤ 4 ^ (4 * δ₁) * Q_lev ^ (4 * δ₁) := by
        calc Q_b ^ (4 * δ₁) ≤ (4 * Q_lev) ^ (4 * δ₁) := Real.rpow_le_rpow (by positivity) hQb_le (by positivity)
          _ = 4 ^ (4 * δ₁) * Q_lev ^ (4 * δ₁) := Real.mul_rpow (by norm_num) (by positivity)
      have hFa_le : Fa ≤ F := hΦ'.2.1
      have hMb_le : Mb ≤ M := hW'.2.1
      have hQb_div : Q_b / (d_f : ℝ) ≤ 4 * (Q_lev / (d_f : ℝ)) := by
        rw [show 4 * (Q_lev / (d_f : ℝ)) = (4 * Q_lev) / (d_f : ℝ) by ring]
        exact div_le_div_of_nonneg_right hQb_le (Nat.cast_nonneg _)
      calc C_wp * (C_ub * KΦ) ^ 2 * (C_ub * KW) ^ 2 * Q_b ^ (4 * δ₁) * (Q_b / (d_f : ℝ)) * Fa * Mb
          ≤ C_wp * (C_ub * KΦ) ^ 2 * (C_ub * KW) ^ 2 * (4 ^ (4 * δ₁) * Q_lev ^ (4 * δ₁)) *
              (4 * (Q_lev / (d_f : ℝ))) * F * M := by gcongr
        _ = (4 * 4 ^ (4 * δ₁) * C_wp * C_ub ^ 4) * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ₁) * (Q_lev / (d_f : ℝ)) * F * M := by ring
    -- Partition `Pairs` into the 4 boxes!
    let P00 := Pairs.filter (fun p => p.1 ≤ 2 * U₀ ∧ p.2 ≤ 2 * U₀)
    let P01 := Pairs.filter (fun p => p.1 ≤ 2 * U₀ ∧ 2 * U₀ < p.2)
    let P10 := Pairs.filter (fun p => 2 * U₀ < p.1 ∧ p.2 ≤ 2 * U₀)
    let P11 := Pairs.filter (fun p => 2 * U₀ < p.1 ∧ 2 * U₀ < p.2)
    have hcov : Pairs ⊆ P00 ∪ P01 ∪ P10 ∪ P11 := fun p hp => by
      simp only [P00, P01, P10, P11, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : p.1 ≤ 2 * U₀ <;> by_cases h2 : p.2 ≤ 2 * U₀
      · left; left; left; exact ⟨hp, h1, h2⟩
      · left; left; right; exact ⟨hp, h1, by omega⟩
      · left; right; exact ⟨hp, by omega, h2⟩
      · right; exact ⟨hp, by omega, by omega⟩
    let term (p : ℕ × ℕ) : ℝ :=
      ∫ i, Y₁ ^ (2 * a p i) *
        ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * Fa * Mb⌋₊,
          prodCoeff d_f (rescaledBump Φ F a_e) (rescaledBump W M b_e) Fa Mb n * B p i n‖ ^ 2 ∂(μd p 0)
    have hterm_nn (p : ℕ × ℕ) : 0 ≤ term p :=
      integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg hY1pos.le _) (sq_nonneg _)
    have hsum_le : (∑ p ∈ Pairs, term p) ≤
        (∑ p ∈ P00, term p) + (∑ p ∈ P01, term p) + (∑ p ∈ P10, term p) + (∑ p ∈ P11, term p) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p _ _ => hterm_nn p)
      have hu (A B : Finset (ℕ × ℕ)) : (∑ p ∈ A ∪ B, term p) ≤ (∑ p ∈ A, term p) + (∑ p ∈ B, term p) := by
        have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := term)
        linarith [h, Finset.sum_nonneg (s := A ∩ B) (f := term) (fun p _ => hterm_nn p)]
      calc ∑ p ∈ Pairs, term p ≤ ∑ p ∈ P00 ∪ P01 ∪ P10 ∪ P11, term p := h1
        _ ≤ (∑ p ∈ P00 ∪ P01 ∪ P10, term p) + ∑ p ∈ P11, term p := hu _ _
        _ ≤ (∑ p ∈ P00 ∪ P01, term p) + (∑ p ∈ P10, term p) + ∑ p ∈ P11, term p := by linarith [hu (P00 ∪ P01) P10]
        _ ≤ _ := by linarith [hu P00 P01]
    have h00 := hbox 0 0 (by decide) (by decide) P00 (Finset.filter_subset _ _) (fun p hp => by
      have hf := Finset.mem_filter.mp hp; have hpr := hPairs p hf.1; omega)
    have h01 := hbox 0 1 (by decide) (by decide) P01 (Finset.filter_subset _ _) (fun p hp => by
      have hf := Finset.mem_filter.mp hp; have hpr := hPairs p hf.1; omega)
    have h10 := hbox 1 0 (by decide) (by decide) P10 (Finset.filter_subset _ _) (fun p hp => by
      have hf := Finset.mem_filter.mp hp; have hpr := hPairs p hf.1; omega)
    have h11 := hbox 1 1 (by decide) (by decide) P11 (Finset.filter_subset _ _) (fun p hp => by
      have hf := Finset.mem_filter.mp hp; have hpr := hPairs p hf.1; omega)
    exact hsum_le.trans (by linarith [h00, h01, h10, h11])
  -- Step 3: Sum `hper_p` over `p ∈ Pairs`, swap `∑ k ∈ range L` outside, and apply `hsingle_prod`!
  have hL_bd : (L : ℝ) ≤ C_log * Q_lev ^ (δ / 4) := by
    have hF_le : (⌊2 * F⌋₊ : ℝ) ≤ 4 * Q_lev := (Nat.floor_le (by linarith)).trans (by
      have : (d_f : ℝ) ≥ 1 := by exact_mod_cast hd_f
      nlinarith)
    have h1 := nat_log2_add_two_le_rpow (η := δ / 4) (x := 4 * Q_lev) (n := ⌊2 * F⌋₊)
      (by positivity) (by linarith) hF_le
    refine h1.trans_eq ?_
    unfold C_log; rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
  have hQexp : Q_lev ^ (δ / 4) * Q_lev ^ (δ / 4) * Q_lev ^ (4 * δ₁) ≤ Q_lev ^ δ := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hQlev1 (by
      have : δ₁ ≤ δ / 12 := min_le_left _ _; linarith)
  calc (∑ p ∈ Pairs,
          ∫ i, Y₁ ^ (2 * a p i) *
            ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                Φ (f : ℝ) * W (m : ℝ) * B p i (d_f * f * m)‖ ^ 2 ∂(μd p 0))
      ≤ ∑ p ∈ Pairs, 27 * (L : ℝ) * ∑ k ∈ Finset.range L,
          let F0 := max 1 (F / (2 : ℝ) ^ k)
          let F1 := max 1 (F / (2 : ℝ) ^ (k + 1))
          let F2 := max 1 (F / (2 : ℝ) ^ (k + 2))
          let M0 := max 1 (M / (2 : ℝ) ^ k)
          ((∫ i, Y₁ ^ (2 * a p i) *
              ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * F0 * M0⌋₊,
                prodCoeff d_f (rescaledBump Φ F k) (rescaledBump W M k) F0 M0 n * B p i n‖ ^ 2 ∂(μd p 0)) +
           (∫ i, Y₁ ^ (2 * a p i) *
              ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * F1 * M0⌋₊,
                prodCoeff d_f (rescaledBump Φ F (k + 1)) (rescaledBump W M k) F1 M0 n * B p i n‖ ^ 2 ∂(μd p 0)) +
           (∫ i, Y₁ ^ (2 * a p i) *
              ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * F2 * M0⌋₊,
                prodCoeff d_f (rescaledBump Φ F (k + 2)) (rescaledBump W M k) F2 M0 n * B p i n‖ ^ 2 ∂(μd p 0))) :=
        Finset.sum_le_sum hper_p
    _ = 27 * (L : ℝ) * ∑ k ∈ Finset.range L,
          ((∑ p ∈ Pairs, ∫ i, Y₁ ^ (2 * a p i) *
              ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * max 1 (F / (2 : ℝ) ^ k) * max 1 (M / (2 : ℝ) ^ k)⌋₊,
                prodCoeff d_f (rescaledBump Φ F k) (rescaledBump W M k) (max 1 (F / (2 : ℝ) ^ k)) (max 1 (M / (2 : ℝ) ^ k)) n * B p i n‖ ^ 2 ∂(μd p 0)) +
           (∑ p ∈ Pairs, ∫ i, Y₁ ^ (2 * a p i) *
              ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * max 1 (F / (2 : ℝ) ^ (k + 1)) * max 1 (M / (2 : ℝ) ^ k)⌋₊,
                prodCoeff d_f (rescaledBump Φ F (k + 1)) (rescaledBump W M k) (max 1 (F / (2 : ℝ) ^ (k + 1))) (max 1 (M / (2 : ℝ) ^ k)) n * B p i n‖ ^ 2 ∂(μd p 0)) +
           (∑ p ∈ Pairs, ∫ i, Y₁ ^ (2 * a p i) *
              ‖∑ n ∈ Finset.Icc 1 ⌊4 * (d_f : ℝ) * max 1 (F / (2 : ℝ) ^ (k + 2)) * max 1 (M / (2 : ℝ) ^ k)⌋₊,
                prodCoeff d_f (rescaledBump Φ F (k + 2)) (rescaledBump W M k) (max 1 (F / (2 : ℝ) ^ (k + 2))) (max 1 (M / (2 : ℝ) ^ k)) n * B p i n‖ ^ 2 ∂(μd p 0))) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 27 * (L : ℝ) * ∑ _k ∈ Finset.range L,
          3 * ((16 * 4 ^ (4 * δ₁) * C_wp * C_ub ^ 4) * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ₁) * (Q_lev / (d_f : ℝ)) * F * M) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
        have h0 := hsingle_prod k k
        have h1 := hsingle_prod (k + 1) k
        have h2 := hsingle_prod (k + 2) k
        dsimp only at h0 h1 h2; linarith
    _ = 27 * 3 * (16 * 4 ^ (4 * δ₁) * C_wp * C_ub ^ 4) * ((L : ℝ) * (L : ℝ)) *
          KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ₁) * (Q_lev / (d_f : ℝ)) * F * M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 27 * 12 * (16 * 4 ^ (4 * δ₁) * C_wp * C_ub ^ 4) * ((C_log * Q_lev ^ (δ / 4)) * (C_log * Q_lev ^ (δ / 4))) *
          KΦ ^ 2 * KW ^ 2 * Q_lev ^ (4 * δ₁) * (Q_lev / (d_f : ℝ)) * F * M := by
        have h3_12 : (3 : ℝ) ≤ 12 := by norm_num
        have hClog_nn : 0 ≤ C_log := by unfold C_log; positivity
        gcongr
    _ = (27 * 12 * 16 * 4 ^ (4 * δ₁) * C_wp * C_ub ^ 4 * C_log ^ 2) *
          KΦ ^ 2 * KW ^ 2 * (Q_lev ^ (δ / 4) * Q_lev ^ (δ / 4) * Q_lev ^ (4 * δ₁)) * (Q_lev / (d_f : ℝ)) * F * M := by ring
    _ ≤ _ := by gcongr

/-- Specialization of `bfi_kuz_bilateral_left_sieve_dvd` when `g_tot = c_r * d_f`. -/
theorem bfi_kuz_bilateral_left_sieve {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ (U₀ c_r d_f : ℕ) (F M Y₁ KΦ KW : ℝ) (Φ W : ℝ → ℂ),
        1 ≤ U₀ → 1 ≤ c_r → 1 ≤ d_f → Odd d_f →
        let g_tot : ℕ := c_r * d_f
        let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
        1 ≤ F → 1 ≤ M →
        4 * (d_f : ℝ) * F ≤ Q_lev →
        (d_f : ℝ) * F * M ≤ Q_lev →
        ((d_f : ℝ) * F) ^ 3 * M ≤ Q_lev ^ (2 - δ) →
        1 ≤ Y₁ → (d_f : ℝ) * F * Y₁ ≤ Q_lev →
        0 ≤ KΦ → 0 ≤ KW →
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        ∀ (Pairs : Finset (ℕ × ℕ)),
          (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ p, MeasurableSpace (Ω p)]
          (μd μc : ∀ p, ℕ → Measure (Ω p))
          (B : ∀ p, Ω p → ℕ → ℂ) (t a : ∀ p, Ω p → ℝ),
          (∀ p ∈ Pairs, onRay (B p) (t p)) →
          (∀ p ∈ Pairs, ∀ i, |t p i| ≤ r7Radius (1 / 4)) →
          (∀ p ∈ Pairs, WeightedSide (g_tot * p.1 * p.2) 1 (fun j => μd p j + μc p j) (B p) (a p)) →
        (∑ p ∈ Pairs,
          ∫ i, Y₁ ^ (2 * a p i) *
            ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                Φ (f : ℝ) * W (m : ℝ) * B p i (d_f * f * m)‖ ^ 2 ∂(μd p 0)) ≤
          C_L * KΦ ^ 2 * KW ^ 2 * Q_lev ^ δ * (Q_lev / (d_f : ℝ)) * F * M := by
  obtain ⟨C_L, hCL_pos, hCL⟩ := bfi_kuz_bilateral_left_sieve_dvd hδ
  refine ⟨C_L, hCL_pos, ?_⟩
  intro U₀ c_r d_f F M Y₁ KΦ KW Φ W hU₀ hc_r hd_f hd_odd g_tot Q_lev
    hF hM h4F hFM hcube hY₁ hFY₁ hKΦ hKW hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd
    Pairs hPairs Ω _ μd μc B t a hray ht_bd hWside
  exact hCL U₀ (c_r * d_f) d_f F M Y₁ KΦ KW Φ W hU₀ (Nat.mul_pos hc_r hd_f) hd_f hd_odd
    hF hM h4F hFM hcube hY₁ hFY₁ hKΦ hKW hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd
    Pairs hPairs (fun p _ => ⟨c_r * p.1 * p.2, by ring⟩) Ω μd μc B t a hray ht_bd hWside

/-- Exact identification of `packet B' (Icc 1 ⌊2 N₀⌋₊) (bilDiffCoeff ... scale u v) 1`
with `packet B' (Icc 1 ⌊2 (2 N₀)⌋₊) (bilDiffCoeff ... (2 * scale) u v) 0` for arbitrary `scale ≥ 1`. -/
private theorem bilDiffCoeff_scale_double_eq {Ω : Type} (B' : Ω → ℕ → ℂ) (χ W₁ W₂ : ℝ → ℂ)
    {B N₀ α β : ℝ} (hN₀ : 1 ≤ N₀) (scale u v : ℕ) (i : Ω) :
    packet B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v) 1 i =
      ∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊,
        bilDiffCoeff χ W₁ W₂ B (2 * N₀) α β (2 * scale) u v n * B' i n := by
  unfold packet
  rw [pow_one]
  let φ (n' : ℕ) : ℕ := 2 * n'
  have hinj : Set.InjOn φ (Finset.Icc 1 ⌊2 * N₀⌋₊ : Set ℕ) := fun x _ y _ h => by dsimp only [φ] at h; omega
  have hsub : (Finset.Icc 1 ⌊2 * N₀⌋₊).image φ ⊆ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊ := by
    intro n hn; obtain ⟨n', hn', rfl⟩ := Finset.mem_image.mp hn
    have hI := Finset.mem_Icc.mp hn'
    have hI1 := hI.1
    refine Finset.mem_Icc.mpr ⟨by dsimp only [φ]; omega, Nat.le_floor ?_⟩
    have hnR : (n' : ℝ) ≤ 2 * N₀ := (Nat.cast_le.mpr hI.2).trans (Nat.floor_le (by linarith))
    dsimp only [φ]; push_cast; linarith
  have hterm (n' : ℕ) :
      bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v n' =
        bilDiffCoeff χ W₁ W₂ B (2 * N₀) α β (2 * scale) u v (2 * n') := by
    unfold bilDiffCoeff
    have hdiv : ((2 * n' : ℕ) : ℝ) / (2 * N₀) = (n' : ℝ) / N₀ := by
      push_cast; field_simp [show N₀ ≠ 0 by linarith]
    rw [hdiv]
    congr 1
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
    have hiff : scale * u * h₁ = n' + scale * v * h₂ ↔ 2 * scale * u * h₁ = 2 * n' + 2 * scale * v * h₂ := by
      have h1 : 2 * scale * u * h₁ = 2 * (scale * u * h₁) := by ring
      have h2 : 2 * scale * v * h₂ = 2 * (scale * v * h₂) := by ring
      rw [h1, h2]; omega
    simp only [hiff]
  calc
    (∑ n' ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, bilDiffCoeff χ W₁ W₂ B N₀ α β scale u v n' * B' i (2 * n'))
        = ∑ n ∈ (Finset.Icc 1 ⌊2 * N₀⌋₊).image φ,
            bilDiffCoeff χ W₁ W₂ B (2 * N₀) α β (2 * scale) u v n * B' i n := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
          refine Finset.sum_congr rfl fun n' _ => by rw [hterm n']
    _ = ∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊,
          bilDiffCoeff χ W₁ W₂ B (2 * N₀) α β (2 * scale) u v n * B' i n := by
        refine Finset.sum_subset hsub fun n hn hnot => ?_
        have hI := Finset.mem_Icc.mp hn
        by_cases heven : 2 ∣ n
        · obtain ⟨n', rfl⟩ := heven
          exfalso; apply hnot
          have hI1 := hI.1
          refine Finset.mem_image.mpr ⟨n', Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩, rfl⟩
          have hnR : ((2 * n' : ℕ) : ℝ) ≤ 2 * (2 * N₀) :=
            (Nat.cast_le.mpr hI.2).trans (Nat.floor_le (by linarith))
          push_cast at hnR; linarith
        · have hzero : bilDiffCoeff χ W₁ W₂ B (2 * N₀) α β (2 * scale) u v n = 0 := by
            unfold bilDiffCoeff
            suffices h0 : (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if 2 * scale * u * h₁ = n + 2 * scale * v * h₂ then
                  W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                    Complex.exp (2 * ↑Real.pi * Complex.I *
                      ((α * (u : ℝ) * (h₁ : ℝ) - β * (v : ℝ) * (h₂ : ℝ) : ℝ) : ℂ))
                else 0) = 0 by rw [h0, mul_zero]
            refine Finset.sum_eq_zero fun h₁ _ => Finset.sum_eq_zero fun h₂ _ => ?_
            rw [ite_eq_right]; intro heq; apply heven
            have h2u : 2 * scale * u * h₁ = 2 * (scale * u * h₁) := by ring
            have h2v : 2 * scale * v * h₂ = 2 * (scale * v * h₂) := by ring
            exact ⟨scale * u * h₁ - scale * v * h₂, by omega⟩
          rw [hzero, zero_mul]

set_option maxHeartbeats 800000 in
/-- Right-side `Y₂`-weighted `L²` bound for `2^v`-shifted `star ∘ bilDiffCoeff` at arbitrary `scale ≥ 1`
via `hecke_right_shift_bound`, `star_bilDiffCoeff`, `bilDiffCoeff_scale_double_eq`, and `bilDiff_sieve_pairs_level`! -/
theorem bfi_kuz_bilateral_right_sieve {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ (U₀ scale g_tot v : ℕ) (B N₀ Y₂ Kχ Kw α β : ℝ) (χ W₁ W₂ : ℝ → ℂ),
        1 ≤ U₀ → 1 ≤ scale → 1 ≤ g_tot →
        let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
        1 ≤ B → 1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) →
        1 ≤ Y₂ → Y₂ ≤ Q_lev → 0 ≤ Kχ → 0 ≤ Kw →
        ContDiff ℝ 2 χ → (∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) →
        (∀ k ≤ 2, ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ) →
        ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ∀ (Pairs : Finset (ℕ × ℕ)),
          (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ p, MeasurableSpace (Ω p)]
          (μd μc : ∀ p, ℕ → Measure (Ω p))
          (Bspec : ∀ p, Ω p → ℕ → ℂ) (t a : ∀ p, Ω p → ℝ) (εp : (ℕ × ℕ) → ℤ),
          (∀ p ∈ Pairs, |εp p| = 1) →
          (∀ p ∈ Pairs, onRay (Bspec p) (t p)) →
          (∀ p ∈ Pairs, ∀ i, |t p i| ≤ r7Radius (1 / 4)) →
          (∀ p ∈ Pairs, WeightedSide (g_tot * p.1 * p.2) (εp p)
            (fun j => μd p j + μc p j) (Bspec p) (a p)) →
        (∑ p ∈ Pairs,
          ∫ i, Y₂ ^ (2 * a p i) *
            ‖packet (Bspec p) (Finset.Icc 1 ⌊2 * N₀⌋₊)
              (star ∘ bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) v i‖ ^ 2 ∂(μd p 0)) ≤
          C_R * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
            Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
            ((max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
              B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) := by
  obtain ⟨C_bd, hCbd_pos, hCbd⟩ := bilDiff_sieve_pairs_level hδ
  refine ⟨36 * (2 : ℝ) ^ δ * C_bd, by positivity, ?_⟩
  intro U₀ scale g_tot v B N₀ Y₂ Kχ Kw α β χ W₁ W₂ hU₀ hscale hg_tot Q_lev hB1 hN1 hN2 hY₂ hYQ hKχ hKw
    hχ_sm hχ_supp hχ_bd hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
    Pairs hPairs Ω _ μd μc Bspec t a εp hεp hray ht_bd hWside
  have hY2pos : 0 < Y₂ := by linarith
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hscpos : (0 : ℝ) < (scale : ℝ) := by linarith
  have hχs := star_contDiff_and_iteratedDeriv hχ_sm
  have hW₁s := star_contDiff_and_iteratedDeriv hW₁_sm
  have hW₂s := star_contDiff_and_iteratedDeriv hW₂_sm
  have hχs_supp : ∀ x ∉ Set.Icc (1 / 2 : ℝ) 2, (star ∘ χ) x = 0 := fun x hx => by
    simp [Function.comp_apply, hχ_supp x hx]
  have hW₁s_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), (star ∘ W₁) x = 0 := fun x hx => by
    simp [Function.comp_apply, hW₁_supp x hx]
  have hW₂s_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), (star ∘ W₂) x = 0 := fun x hx => by
    simp [Function.comp_apply, hW₂_supp x hx]
  have hstar_eq (p : ℕ × ℕ) :
      star ∘ bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 =
        bilDiffCoeff (star ∘ χ) (star ∘ W₁) (star ∘ W₂) B N₀ (-α) (-β) scale p.1 p.2 :=
    funext fun n => star_bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n
  set Kv : ℝ := ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4)
  have hKv_sq : Kv ^ 2 = ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) := by
    unfold Kv; rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4)) 2,
      ← Real.rpow_mul (by positivity)]; norm_num
  have hper_p (p : ℕ × ℕ) (hp : p ∈ Pairs) :
      (∫ i, Y₂ ^ (2 * a p i) *
        ‖packet (Bspec p) (Finset.Icc 1 ⌊2 * N₀⌋₊)
          (star ∘ bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) v i‖ ^ 2 ∂(μd p 0)) ≤
      (2 * Kv ^ 2) *
        ((∫ i, Y₂ ^ (2 * a p i) *
            ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
              bilDiffCoeff (star ∘ χ) (star ∘ W₁) (star ∘ W₂) B N₀ (-α) (-β) scale p.1 p.2 n * Bspec p i n‖ ^ 2 ∂(μd p 0)) +
         (∫ i, Y₂ ^ (2 * a p i) *
            ‖∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊,
              bilDiffCoeff (star ∘ χ) (star ∘ W₁) (star ∘ W₂) B (2 * N₀) (-α) (-β) (2 * scale) p.1 p.2 n * Bspec p i n‖ ^ 2 ∂(μd p 0))) := by
    rw [hstar_eq p]
    let c1 := bilDiffCoeff (star ∘ χ) (star ∘ W₁) (star ∘ W₂) B N₀ (-α) (-β) scale p.1 p.2
    let c2 := bilDiffCoeff (star ∘ χ) (star ∘ W₁) (star ∘ W₂) B (2 * N₀) (-α) (-β) (2 * scale) p.1 p.2
    have hpt (i : Ω p) :
        Y₂ ^ (2 * a p i) * ‖packet (Bspec p) (Finset.Icc 1 ⌊2 * N₀⌋₊) c1 v i‖ ^ 2 ≤
          (2 * Kv ^ 2) *
            (Y₂ ^ (2 * a p i) * ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, c1 n * Bspec p i n‖ ^ 2 +
             Y₂ ^ (2 * a p i) * ‖∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊, c2 n * Bspec p i n‖ ^ 2) := by
      have h1 := hecke_right_shift_bound (hray p hp) (ht_bd p hp) (S := Finset.Icc 1 ⌊2 * N₀⌋₊)
        (fun n hn => (Finset.mem_Icc.mp hn).1) c1 v i
      have hp0 : packet (Bspec p) (Finset.Icc 1 ⌊2 * N₀⌋₊) c1 0 i =
          ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, c1 n * Bspec p i n := by simp [packet]
      have hp1 : packet (Bspec p) (Finset.Icc 1 ⌊2 * N₀⌋₊) c1 1 i =
          ∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊, c2 n * Bspec p i n :=
        bilDiffCoeff_scale_double_eq (Bspec p) (star ∘ χ) (star ∘ W₁) (star ∘ W₂) hN1 scale p.1 p.2 i
      rw [hp0, hp1] at h1
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2 : (‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, c1 n * Bspec p i n‖ +
            ‖∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊, c2 n * Bspec p i n‖) ^ 2 ≤
          2 * (‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, c1 n * Bspec p i n‖ ^ 2 +
            ‖∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊, c2 n * Bspec p i n‖ ^ 2) := by
        nlinarith [sq_nonneg (‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, c1 n * Bspec p i n‖ -
          ‖∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊, c2 n * Bspec p i n‖)]
      have h3 : ‖packet (Bspec p) (Finset.Icc 1 ⌊2 * N₀⌋₊) c1 v i‖ ^ 2 ≤
          (2 * Kv ^ 2) * (‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, c1 n * Bspec p i n‖ ^ 2 +
            ‖∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊, c2 n * Bspec p i n‖ ^ 2) := by
        calc _ ≤ (Kv * (‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, c1 n * Bspec p i n‖ +
                ‖∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊, c2 n * Bspec p i n‖)) ^ 2 := hsq
          _ = Kv ^ 2 * _ := by ring
          _ ≤ Kv ^ 2 * (2 * _) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = _ := by ring
      calc Y₂ ^ (2 * a p i) * ‖packet (Bspec p) (Finset.Icc 1 ⌊2 * N₀⌋₊) c1 v i‖ ^ 2
          ≤ Y₂ ^ (2 * a p i) * ((2 * Kv ^ 2) * (‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, c1 n * Bspec p i n‖ ^ 2 +
              ‖∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊, c2 n * Bspec p i n‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hY2pos.le _)
        _ = _ := by ring
    have hint1 : Integrable (fun i => Y₂ ^ (2 * a p i) * ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, c1 n * Bspec p i n‖ ^ 2) (μd p 0) := by
      have hW := (hWside p hp Y₂ hY₂ 0 (Finset.Icc 1 ⌊2 * N₀⌋₊)
        (fun n hn => (Finset.mem_Icc.mp hn).1) c1).1.mono_measure (Measure.le_add_right le_rfl)
      convert hW using 1; funext i; simp [packet]
    have hint2 : Integrable (fun i => Y₂ ^ (2 * a p i) * ‖∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊, c2 n * Bspec p i n‖ ^ 2) (μd p 0) := by
      have hW := (hWside p hp Y₂ hY₂ 0 (Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊)
        (fun n hn => (Finset.mem_Icc.mp hn).1) c2).1.mono_measure (Measure.le_add_right le_rfl)
      convert hW using 1; funext i; simp [packet]
    have hint_v : Integrable (fun i => Y₂ ^ (2 * a p i) *
        ‖packet (Bspec p) (Finset.Icc 1 ⌊2 * N₀⌋₊) c1 v i‖ ^ 2) (μd p 0) := by
      set Sv := (Finset.Icc 1 ⌊2 * N₀⌋₊).image (fun n => 2 ^ v * n)
      have hW := (hWside p hp Y₂ hY₂ 0 Sv
        (fun n' hn' => by obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hn'; exact Nat.mul_pos (by positivity) (Finset.mem_Icc.mp hn).1)
        (fun n' => c1 (n' / 2 ^ v))).1.mono_measure (Measure.le_add_right le_rfl)
      convert hW using 1; funext i; congr 3; unfold packet Sv
      rw [pow_zero, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
      refine Finset.sum_congr rfl fun n _ => by dsimp only; rw [one_mul, Nat.mul_div_cancel_left _ (by positivity)]
    calc (∫ i, Y₂ ^ (2 * a p i) * ‖packet (Bspec p) (Finset.Icc 1 ⌊2 * N₀⌋₊) c1 v i‖ ^ 2 ∂(μd p 0))
        ≤ ∫ i, (2 * Kv ^ 2) * (Y₂ ^ (2 * a p i) * ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, c1 n * Bspec p i n‖ ^ 2 +
            Y₂ ^ (2 * a p i) * ‖∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊, c2 n * Bspec p i n‖ ^ 2) ∂(μd p 0) :=
          integral_mono hint_v ((hint1.add hint2).const_mul _) hpt
      _ = _ := by rw [integral_const_mul, integral_add hint1 hint2]
  have hs1 := hCbd U₀ scale g_tot B N₀ Y₂ Kχ Kw (-α) (-β) (star ∘ χ) (star ∘ W₁) (star ∘ W₂)
    hU₀ hscale hg_tot hB1 hN1 hN2 hY₂ hYQ hKχ hKw
    hχs.1 hχs_supp (fun k hk x => by rw [hχs.2]; exact hχ_bd k hk x)
    hW₁s.1 hW₁s_supp (fun k hk x => by rw [hW₁s.2]; exact hW₁_bd k hk x)
    hW₂s.1 hW₂s_supp (fun k hk x => by rw [hW₂s.2]; exact hW₂_bd k hk x)
    Pairs hPairs Ω μd μc Bspec a εp hεp hWside
  have hs2 := hCbd U₀ (2 * scale) g_tot B (2 * N₀) Y₂ Kχ Kw (-α) (-β) (star ∘ χ) (star ∘ W₁) (star ∘ W₂)
    hU₀ (by omega) hg_tot hB1 (by linarith) (by push_cast; linarith) hY₂ hYQ hKχ hKw
    hχs.1 hχs_supp (fun k hk x => by rw [hχs.2]; exact hχ_bd k hk x)
    hW₁s.1 hW₁s_supp (fun k hk x => by rw [hW₁s.2]; exact hW₁_bd k hk x)
    hW₂s.1 hW₂s_supp (fun k hk x => by rw [hW₂s.2]; exact hW₂_bd k hk x)
    Pairs hPairs Ω μd μc Bspec a εp hεp hWside
  have habs_eq : |-α| = |α| ∧ |-α - -β| = |α - β| := by
    refine ⟨abs_neg α, ?_⟩
    rw [show -α - -β = -(α - β) by ring, abs_neg]
  rw [habs_eq.1, habs_eq.2] at hs1 hs2
  have hdiv_le : 1 + 7 * |α| * N₀ / (scale : ℝ) ≤ 1 + 7 * |α| * N₀ := by
    have h1 : 7 * |α| * N₀ / (scale : ℝ) ≤ 7 * |α| * N₀ := div_le_self (by positivity) hsc1
    linarith
  set M_B : ℝ := max 1 (B / (U₀ : ℝ))
  have hT_nn : 0 ≤ M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
      B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev := by
    have hmin : 0 ≤ min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := le_min zero_le_one (by positivity)
    unfold M_B; positivity
  have h1_simp :
      C_bd * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 4 *
        (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
        (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
          B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) ≤
      (1 * (2 : ℝ) ^ δ * C_bd) * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀) ^ 4 *
        (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
        (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
          B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) := by
    have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ δ := Real.one_le_rpow (by norm_num) hδ.le
    calc C_bd * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 4 *
            (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
            (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
              B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev)
        ≤ C_bd * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀) ^ 4 *
            (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
            (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
              B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) := by gcongr
      _ ≤ (2 : ℝ) ^ δ * (C_bd * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀) ^ 4 *
            (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
            (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
              B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev)) := le_mul_of_one_le_left (by positivity) h2d
      _ = _ := by ring
  have h2_simp :
      C_bd * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * (2 * N₀) / ((2 * scale : ℕ) : ℝ)) ^ 4 *
        (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 * (Q_lev * B * ((2 * scale : ℕ) : ℝ)) ^ δ * ((2 * scale : ℕ) : ℝ) ^ 3 *
        (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 ((2 * N₀) / (((2 * scale : ℕ) : ℝ) * B * (U₀ : ℝ))) +
          B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * ((2 * N₀) * Y₂) / Q_lev) ≤
      (16 * (2 : ℝ) ^ δ * C_bd) * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀) ^ 4 *
        (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
        (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
          B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) := by
    have hdiv1 : 7 * |α| * (2 * N₀) / ((2 * scale : ℕ) : ℝ) = 7 * |α| * N₀ / (scale : ℝ) := by
      push_cast; field_simp [show (2 : ℝ) ≠ 0 by norm_num, hscpos.ne']
    have hdiv2 : (2 * N₀) / (((2 * scale : ℕ) : ℝ) * B * (U₀ : ℝ)) = N₀ / ((scale : ℝ) * B * (U₀ : ℝ)) := by
      push_cast; field_simp [show (2 : ℝ) ≠ 0 by norm_num, hscpos.ne']
    have hpow2 : (Q_lev * B * ((2 * scale : ℕ) : ℝ)) ^ δ = (2 : ℝ) ^ δ * (Q_lev * B * (scale : ℝ)) ^ δ := by
      push_cast
      rw [show Q_lev * B * (2 * (scale : ℝ)) = 2 * (Q_lev * B * (scale : ℝ)) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    have hcube2 : ((2 * scale : ℕ) : ℝ) ^ 3 = 8 * (scale : ℝ) ^ 3 := by push_cast; ring
    rw [hdiv1, hdiv2, hpow2, hcube2]
    have hT2 : M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
          B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * ((2 * N₀) * Y₂) / Q_lev ≤
        2 * (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
          B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) := by
      have hmin : 0 ≤ min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := le_min zero_le_one (by positivity)
      have hterm1_nn : 0 ≤ M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) :=
        mul_nonneg (by positivity) hmin
      have h1 : B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * ((2 * N₀) * Y₂) / Q_lev =
          2 * (B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) := by ring
      linarith only [h1, hterm1_nn]
    calc C_bd * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
            ((2 : ℝ) ^ δ * (Q_lev * B * (scale : ℝ)) ^ δ) * (8 * (scale : ℝ) ^ 3) *
            (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
              B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * ((2 * N₀) * Y₂) / Q_lev)
        ≤ C_bd * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
            ((2 : ℝ) ^ δ * (Q_lev * B * (scale : ℝ)) ^ δ) * (8 * (scale : ℝ) ^ 3) *
            (2 * (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
              B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev)) := by gcongr
      _ = _ := by ring
  calc (∑ p ∈ Pairs, ∫ i, Y₂ ^ (2 * a p i) *
          ‖packet (Bspec p) (Finset.Icc 1 ⌊2 * N₀⌋₊)
            (star ∘ bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2) v i‖ ^ 2 ∂(μd p 0))
      ≤ ∑ p ∈ Pairs, (2 * Kv ^ 2) *
          ((∫ i, Y₂ ^ (2 * a p i) *
              ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
                bilDiffCoeff (star ∘ χ) (star ∘ W₁) (star ∘ W₂) B N₀ (-α) (-β) scale p.1 p.2 n * Bspec p i n‖ ^ 2 ∂(μd p 0)) +
           (∫ i, Y₂ ^ (2 * a p i) *
              ‖∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊,
                bilDiffCoeff (star ∘ χ) (star ∘ W₁) (star ∘ W₂) B (2 * N₀) (-α) (-β) (2 * scale) p.1 p.2 n * Bspec p i n‖ ^ 2 ∂(μd p 0))) :=
        Finset.sum_le_sum hper_p
    _ = (2 * Kv ^ 2) *
          ((∑ p ∈ Pairs, ∫ i, Y₂ ^ (2 * a p i) *
              ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
                bilDiffCoeff (star ∘ χ) (star ∘ W₁) (star ∘ W₂) B N₀ (-α) (-β) scale p.1 p.2 n * Bspec p i n‖ ^ 2 ∂(μd p 0)) +
           (∑ p ∈ Pairs, ∫ i, Y₂ ^ (2 * a p i) *
              ‖∑ n ∈ Finset.Icc 1 ⌊2 * (2 * N₀)⌋₊,
                bilDiffCoeff (star ∘ χ) (star ∘ W₁) (star ∘ W₂) B (2 * N₀) (-α) (-β) (2 * scale) p.1 p.2 n * Bspec p i n‖ ^ 2 ∂(μd p 0))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (2 * Kv ^ 2) *
          ((1 * (2 : ℝ) ^ δ * C_bd) * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀) ^ 4 *
              (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
              (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
                B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) +
           (16 * (2 : ℝ) ^ δ * C_bd) * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀) ^ 4 *
              (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
              (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
                B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hs1.trans h1_simp) (hs2.trans h2_simp)) (by positivity)
    _ ≤ _ := by
        rw [hKv_sq]
        have h34 : (34 : ℝ) ≤ 36 := by norm_num
        have heq : (2 * (((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2))) *
              ((1 * (2 : ℝ) ^ δ * C_bd) * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀) ^ 4 *
                  (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
                  (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
                    B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) +
               (16 * (2 : ℝ) ^ δ * C_bd) * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀) ^ 4 *
                  (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
                  (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
                    B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev)) =
            34 * ((2 : ℝ) ^ δ * C_bd * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
              Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
              (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
              (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
                B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev)) := by ring
        rw [heq]
        have hle := mul_le_mul_of_nonneg_right h34 (show 0 ≤ (2 : ℝ) ^ δ * C_bd * ((v : ℝ) + 1) ^ 2 *
          ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) * Kχ ^ 2 * Kw ^ 4 * (1 + 7 * |α| * N₀) ^ 4 *
          (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
          (M_B ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
            B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) by positivity)
        exact hle.trans_eq (by ring)
end
end Bfi47
