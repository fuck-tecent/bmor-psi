import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2KuzAux

/-!
`Part2Kuznetsov`: Main grouped spectral Kuznetsov bound `stage2GeomBlockGrouped_kuznetsov_bound`
(`M_dy ≤ Q_min`, `r_eff ≤ Q_min`).
-/

noncomputable section

namespace MaynardPascadi.Part2KuzCore

open MeasureTheory Complex Filter Set
open scoped ComplexConjugate ContDiff Real
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Goldbach.Dyadic2k.HighModulus.R15Spec
open PascadiTwf.Exc
open PascadiTwf.Weighted
open PascadiTwf.Bilinear
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage2Smooth
open MaynardPascadi.Part2DispStage2B
open MaynardPascadi.Part2WattShift
open MaynardPascadi.Part2Kuznetsov

/-! ### 5. Main grouped spectral Kuznetsov bound (`M_dy ≤ Q_min`, `r_eff ≤ Q_min`) -/

/-- Bundled spectral resolution hypothesis for a single modulus `q` in `Qset`. -/

private lemma kuz_mul36_add {a b c d e f : ℝ} (h1 : a ≤ c * (36 * d)) (h2 : b ≤ e * (36 * f)) :
    a + b ≤ 36 * (c * d + e * f) := by linarith only [h1, h2]

private lemma kuz_per_g_rearr (Cb Kχ Kw p9 D s T : ℝ) :
    Cb * Kχ ^ 2 * Kw ^ 4 * (p9 * D) * s ^ 2 * (36 * T) =
      36 * p9 * Cb * Kχ ^ 2 * Kw ^ 4 * D * s ^ 2 * T := by ring

private lemma kuz_sum_const_rearr (n A B : ℝ) : n * (A * B) = A * (n * B) := by ring

private lemma kuz_sum_const_rearr4 (n A B C D : ℝ) :
    n * (A * (B * C * D)) = A * (n * B * C * D) := by ring

private lemma kuz_mul_sq_rearr (Cw CR KL Kχ Kw D s A1 M L R : ℝ) (hL : L = A1 * M) :
    Cw * KL ^ 2 * D * A1 * M * (CR * Kχ ^ 2 * Kw ^ 4 * D * s ^ 2 * R) =
      (KL * Kχ * Kw ^ 2 * D * s) ^ 2 * ((Cw * CR) * (L * R)) := by rw [hL]; ring

private lemma kuz_j0_final (Cker z4 lX x4 yr rt A D s sq c2 c4 e8 z10 x8 : ℝ)
    (hA : 0 ≤ Cker * rt) (hB : 0 ≤ lX * x4 * yr * D * s * sq)
    (hpoly : z4 * A ≤ c2 * c4 * e8 * z10 * x8) :
    Cker * z4 * lX * x4 * yr * (rt * A * D * s * sq) ≤
      Cker * rt * c2 * c4 * e8 * z10 * x8 * lX * x4 * yr * D * s * sq := by
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hA) hB
  calc Cker * z4 * lX * x4 * yr * (rt * A * D * s * sq)
      = Cker * rt * (z4 * A) * (lX * x4 * yr * D * s * sq) := by ring
    _ ≤ Cker * rt * (c2 * c4 * e8 * z10 * x8) * (lX * x4 * yr * D * s * sq) := h
    _ = Cker * rt * c2 * c4 * e8 * z10 * x8 * lX * x4 * yr * D * s * sq := by ring

private lemma kuz_j1_final (Cker z4 lX x4 pc rt A D s sq c2 c4 e8 z10 x8 yr : ℝ)
    (hA : 0 ≤ 2 * Cker * pc * rt) (hB : 0 ≤ lX * x4 * D * s * sq)
    (hpoly : z4 * A * 1 ≤ c2 * c4 * e8 * z10 * x8 * yr) :
    2 * (Cker * z4 * lX * x4) * pc * (rt * A * D * s * sq) ≤
      2 * Cker * pc * rt * c2 * c4 * e8 * z10 * x8 * lX * x4 * yr * D * s * sq := by
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hA) hB
  calc 2 * (Cker * z4 * lX * x4) * pc * (rt * A * D * s * sq)
      = 2 * Cker * pc * rt * (z4 * A * 1) * (lX * x4 * D * s * sq) := by ring
    _ ≤ 2 * Cker * pc * rt * (c2 * c4 * e8 * z10 * x8 * yr) * (lX * x4 * D * s * sq) := h
    _ = 2 * Cker * pc * rt * c2 * c4 * e8 * z10 * x8 * lX * x4 * yr * D * s * sq := by ring

private lemma kuz_L1_rearr1 (S Cτ p12 D Cord M KL q : ℝ) :
    96 * S * (Cτ * p12 * D * (36 * Cord * q * M * KL ^ 2)) =
      1 * (Cτ * p12 * (96 * Cord * 36) * KL ^ 2 * D * (S * q) * M) := by ring

private lemma kuz_L1_rearr2 (Cτ p12 Cord KL D SM M : ℝ) :
    4 * (Cτ * p12 * (96 * Cord * 36) * KL ^ 2 * D * SM * M) =
      Cτ * p12 * (96 * 4 * Cord * 36) * KL ^ 2 * D * SM * M := by ring

private lemma kuz_R1_rearr1 (Cord q K_B Kχ Kw Clog D T : ℝ) :
    18 * Cord * q * (432 * K_B ^ 2 * Kχ ^ 2 * Kw ^ 4 * (Clog * D) * (27 * T)) =
      1 * 1 * (Cord * 18 * 432 * Clog * 27 * Kχ ^ 2 * Kw ^ 4 * D * (q * K_B ^ 2 * T)) := by ring

private lemma kuz_R1_rearr2 (Cord Clog Kχ Kw D s Q : ℝ) :
    4 * s ^ 2 * (Cord * 18 * 432 * Clog * 27 * Kχ ^ 2 * Kw ^ 4 * D * Q) =
      4 * Cord * 18 * 432 * Clog * 27 * Kχ ^ 2 * Kw ^ 4 * D * s ^ 2 * Q := by ring

def KuzSpec (ε_kuz : ℤ) (C_ker ζ X_geom Y₀ : ℝ) (S_L S_R : Finset ℕ)
    (q : ℕ × ℕ) (Ωq : Type) (mΩq : MeasurableSpace Ωq) (μq : ℕ → @Measure Ωq mΩq)
    (Bq B'q : Ωq → ℕ → ℂ) (aq : Ωq → ℝ) (Gq : Ωq → ℂ) : Prop :=
  (∀ i, aq i ≤ 1 / 4) ∧
  (∀ j, ∀ᵐ i ∂(μq j), 0 ≤ aq i) ∧
  (∀ j, AEStronglyMeasurable Gq (μq j)) ∧
  (∀ j, ∀ᵐ i ∂(μq j),
    ‖Gq i‖ ≤ C_ker * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 *
      Y₀ ^ (2 * aq i) / ((2 : ℝ) ^ j) ^ 7) ∧
  Side (q.1 * q.2) 1 μq Bq ∧
  Side (q.1 * q.2) ε_kuz μq B'q ∧
  WeightedSide (q.1 * q.2) 1 μq Bq aq ∧
  WeightedSide (q.1 * q.2) ε_kuz μq B'q aq ∧
  ExceptionalSide (q.1 * q.2) 1 μq Bq aq ∧
  (∀ m ∈ S_L, ∀ n ∈ S_R,
    geom 1 (q.1 * q.2) ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m n =
      ∫ i, atom Bq B'q Gq m n i ∂Measure.sum μq)

set_option maxHeartbeats 1200000 in
theorem kuz_split_core
    {g_k g_kv r_eff scale : ℕ} {b_eff ε_kuz : ℤ}
    {B M_dy N_dy X_geom η ζ C_ker : ℝ}
    {W₁ W₂ : ℝ → ℂ} {Gset : Finset ℕ} {PairsOf : ℕ → Finset (ℕ × ℕ)}
    {α_gp : ℕ → (ℕ × ℕ) → ℂ}
    (hMpos : 0 < M_dy) (hNpos : 0 < N_dy) (hε : |ε_kuz| = 1)
    (hCker_pos : 0 < C_ker) (hPC : 0 < priceConstant)
    (hα : ∀ g_vv ∈ Gset, ∀ p ∈ PairsOf g_vv, ‖α_gp g_vv p‖ ≤ 1)
    (Ωq : (ℕ × ℕ) → Type) (mΩq : ∀ q, MeasurableSpace (Ωq q))
    (μq : ∀ q, ℕ → @Measure (Ωq q) (mΩq q))
    (Bq B'q : ∀ q, Ωq q → ℕ → ℂ) (aq : ∀ q, Ωq q → ℝ) (Gq : ∀ q, Ωq q → ℂ)
    (hQ_odd : ∀ q ∈ (Gset.sigma PairsOf).image (fun x => (g_k * g_kv * x.1 * x.2.1, x.2.2)), Odd (q.1 * q.2))
    (hres_spec : ∀ q ∈ (Gset.sigma PairsOf).image (fun x => (g_k * g_kv * x.1 * x.2.1, x.2.2)),
      KuzSpec ε_kuz C_ker ζ X_geom (max 1 (4 * Real.pi / X_geom))
        ((Finset.Icc 1 ⌊2 * M_dy⌋₊).filter fun m => M_dy / 2 ≤ (m : ℝ))
        ((Finset.Icc 1 ⌊2 * N_dy⌋₊).filter fun n => N_dy / 2 ≤ (n : ℝ))
        q (Ωq q) (mΩq q) (μq q) (Bq q) (B'q q) (aq q) (Gq q)) :
    let qOf : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun x => (g_k * g_kv * x.1 * x.2.1, x.2.2)
    let Qset : Finset (ℕ × ℕ) := (Gset.sigma PairsOf).image qOf
    let Y₀ : ℝ := max 1 (4 * Real.pi / X_geom)
    let S_L : Finset ℕ := (Finset.Icc 1 ⌊2 * M_dy⌋₊).filter fun m => M_dy / 2 ≤ (m : ℝ)
    let S_R : Finset ℕ := (Finset.Icc 1 ⌊2 * N_dy⌋₊).filter fun n => N_dy / 2 ≤ (n : ℝ)
    let W_L : ℝ → ℂ := stage2WeightB M_dy (η - ζ / 2)
    let c_L : ℕ → ℂ := fun m => W_L (m : ℝ) * crossCuspExp (((b_eff : ℝ) * (m : ℝ)) / (r_eff : ℝ))
    let χ_R : ℝ → ℂ := fun t => starRingEnd ℂ (stage2WeightUnit (-ζ / 2) t)
    let W₁' : ℝ → ℂ := fun x => starRingEnd ℂ (W₁ x)
    let W₂' : ℝ → ℂ := fun x => starRingEnd ℂ (W₂ x)
    let c_R' : (ℕ × ℕ) → ℕ → ℂ := fun p n => bilDiffCoeff χ_R W₁' W₂' B N_dy 0 0 scale p.1 p.2 n
    (∀ q ∈ Qset, ∀ (A_set D_set : Finset ℕ) (fA fD : ℕ → ℂ) (J_A J_D : ℝ),
      0 < J_A → 0 < J_D →
      (∀ m ∈ A_set, 0 < m ∧ J_A / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * J_A) →
      (∀ n ∈ D_set, 0 < n ∧ J_D / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * J_D) →
      let _ := mΩq q
      ∀ j : ℕ,
        Integrable (paired (Bq q) (B'q q) A_set D_set fA fD 0 0 0 (Gq q)) (μq q j) ∧
        (∫ i, ‖paired (Bq q) (B'q q) A_set D_set fA fD 0 0 0 (Gq q) i‖ ∂(μq q j)) ≤
          (C_ker * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * Real.sqrt Y₀ *
            priceConstant *
            Real.sqrt (ordinary (q.1 * q.2) J_A A_set fA) *
            Real.sqrt (ordinary (q.1 * q.2) J_D D_set fD)) * (1 / 2 : ℝ) ^ j) ∧
    ‖stage2GeomBlockGrouped g_k g_kv r_eff scale b_eff ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
        Gset PairsOf α_gp‖ ≤
      (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, let q := qOf ⟨g_vv, p⟩; let _ := mΩq q
        ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q 0)‖) +
      (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, let q := qOf ⟨g_vv, p⟩; let _ := mΩq q
        ∑' j : ℕ, ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q (j + 1))‖) := by
  intro qOf Qset Y₀ S_L S_R W_L c_L χ_R W₁' W₂' c_R'
  have hY0_1 : 1 ≤ Y₀ := le_max_left 1 _
  have hSL_pos : ∀ m ∈ S_L, 0 < m := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hSR_pos : ∀ n ∈ S_R, 0 < n := fun n hn => (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hSL_band : ∀ m ∈ S_L, M_dy / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M_dy := fun m hm =>
    ⟨(Finset.mem_filter.mp hm).2, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩
  have hSR_band : ∀ n ∈ S_R, N_dy / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N_dy := fun n hn =>
    ⟨(Finset.mem_filter.mp hn).2, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩
  have hcR_star : ∀ p n, star (c_R' p n) =
      bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n := fun p n => by
    change starRingEnd ℂ (bilDiffCoeff χ_R W₁' W₂' B N_dy 0 0 scale p.1 p.2 n) = _
    rw [star_bilDiffCoeff_zero]
    congr 1 <;> (funext x; exact Complex.conj_conj _)
  have hblk_restr :
      ‖stage2GeomBlockGrouped g_k g_kv r_eff scale b_eff ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
          Gset PairsOf α_gp‖ =
      ‖∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, α_gp g_vv p * ∑ m ∈ S_L, ∑ n ∈ S_R,
        c_L m * star (c_R' p n) *
          geom 1 ((qOf ⟨g_vv, p⟩).1 * (qOf ⟨g_vv, p⟩).2) ε_kuz
            (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m n‖ := by
    unfold stage2GeomBlockGrouped
    rw [norm_mul, crossCuspExp_norm, one_mul]
    refine congrArg norm (Finset.sum_congr rfl fun g_vv _ => Finset.sum_congr rfl fun p _ => ?_)
    refine congrArg (HMul.hMul _) ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hmlo : M_dy / 2 ≤ (m : ℝ)
    · rw [ite_eq_left hmlo, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hnlo : N_dy / 2 ≤ (n : ℝ)
      · rw [ite_eq_left hnlo, hcR_star p n]
      · rw [ite_eq_right hnlo]
        have hn0 : dyadicBump ((n : ℝ) / N_dy) = 0 :=
          dyadicBump_eq_zero_of_not_mem fun h => hnlo ((le_div_iff₀ hNpos).mp h.1 |>.trans_eq' (by ring))
        have hb0 : bilDiffCoeff (stage2WeightUnit (-ζ / 2)) W₁ W₂ B N_dy 0 0 scale p.1 p.2 n = 0 := by
          unfold bilDiffCoeff stage2WeightUnit; rw [hn0, Complex.ofReal_zero]; ring
        rw [hb0, mul_zero, zero_mul]
    · rw [ite_eq_right hmlo]
      refine Finset.sum_eq_zero fun n _ => ?_
      have hm0 : dyadicBump ((m : ℝ) / M_dy) = 0 :=
        dyadicBump_eq_zero_of_not_mem fun h => hmlo ((le_div_iff₀ hMpos).mp h.1 |>.trans_eq' (by ring))
      have hw0 : stage2WeightB M_dy (η - ζ / 2) (m : ℝ) = 0 := by
        unfold stage2WeightB stage2WeightUnit; rw [hm0, Complex.ofReal_zero, zero_mul]
      rw [hw0, zero_mul, zero_mul, zero_mul]
  -- Helper: `paired` integrability & dyadic `(1/2)^j` decay for any `q ∈ Qset` and any subsets `A_set, D_set`.
  have hpair_int_j : ∀ q ∈ Qset, ∀ (A_set D_set : Finset ℕ) (fA fD : ℕ → ℂ) (J_A J_D : ℝ),
      0 < J_A → 0 < J_D →
      (∀ m ∈ A_set, 0 < m ∧ J_A / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * J_A) →
      (∀ n ∈ D_set, 0 < n ∧ J_D / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * J_D) →
      let _ := mΩq q
      ∀ j : ℕ,
        Integrable (paired (Bq q) (B'q q) A_set D_set fA fD 0 0 0 (Gq q)) (μq q j) ∧
        (∫ i, ‖paired (Bq q) (B'q q) A_set D_set fA fD 0 0 0 (Gq q) i‖ ∂(μq q j)) ≤
          (C_ker * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * Real.sqrt Y₀ *
            priceConstant *
            Real.sqrt (ordinary (q.1 * q.2) J_A A_set fA) *
            Real.sqrt (ordinary (q.1 * q.2) J_D D_set fD)) * (1 / 2 : ℝ) ^ j := by
    intro q hq A_set D_set fA fD J_A J_D hJA hJD hA hD _ j
    obtain ⟨ha_le, _, hG_meas, hG_bd, hS1, hS2, _, _, _, _⟩ := hres_spec q hq
    let : NeZero (q.1 * q.2) := ⟨(hQ_odd q hq).pos.ne'⟩
    have hL_bd := hS1.apply (by norm_num : |(1 : ℤ)| = 1) (ordinary_nn _ hJA A_set fA) (fun m hm => (hA m hm).1)
      (ordinary_bound (q.1 * q.2) (2 ^ (2 * j)) hJA (fun m hm => (hA m hm).2) fA)
    have hR_bd := hS2.apply hε (ordinary_nn _ hJD D_set fD) (fun n hn => (hD n hn).1)
      (ordinary_bound (q.1 * q.2) (2 ^ (2 * j)) hJD (fun n hn => (hD n hn).2) fD)
    have hL_sq : Integrable (fun i => ‖packet (Bq q) A_set fA 0 i‖ ^ 2) (μq q j) :=
      (memLp_two_iff_integrable_sq_norm hL_bd.1.aestronglyMeasurable).mp hL_bd.1
    have hR_sq : Integrable (fun i => ‖packet (B'q q) D_set fD 0 i‖ ^ 2) (μq q j) :=
      (memLp_two_iff_integrable_sq_norm hR_bd.1.aestronglyMeasurable).mp hR_bd.1
    have hcs := integral_mul_le_sqrt_mul_sqrt
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      hL_bd.1.aestronglyMeasurable.norm hR_bd.1.aestronglyMeasurable.norm hL_sq hR_sq
    set K_j : ℝ := C_ker * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 *
      Real.sqrt Y₀ / ((2 : ℝ) ^ j) ^ 7
    have hKj_nn : 0 ≤ K_j := by dsimp only [K_j]; positivity
    have hmeas_p : AEStronglyMeasurable (paired (Bq q) (B'q q) A_set D_set fA fD 0 0 0 (Gq q)) (μq q j) := by
      have hfun : paired (Bq q) (B'q q) A_set D_set fA fD 0 0 0 (Gq q) =
          fun i => Gq q i * (packet (Bq q) A_set fA 0 i * star (packet (B'q q) D_set fD 0 i)) := by
        funext i; unfold paired; simp
      rw [hfun]
      exact (hG_meas j).mul (hL_bd.1.aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable hR_bd.1.aestronglyMeasurable))
    have hpt : ∀ᵐ i ∂(μq q j),
        ‖paired (Bq q) (B'q q) A_set D_set fA fD 0 0 0 (Gq q) i‖ ≤
          K_j * (‖packet (Bq q) A_set fA 0 i‖ * ‖packet (B'q q) D_set fD 0 i‖) := by
      filter_upwards [hG_bd j] with i hGi
      have heq : paired (Bq q) (B'q q) A_set D_set fA fD 0 0 0 (Gq q) i =
          Gq q i * (packet (Bq q) A_set fA 0 i * star (packet (B'q q) D_set fD 0 i)) := by
        unfold paired; simp
      rw [heq, norm_mul, norm_mul, norm_star]
      have hYle : Y₀ ^ (2 * aq q i) ≤ Real.sqrt Y₀ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hY0_1 (by linarith only [ha_le i])
      exact mul_le_mul_of_nonneg_right (hGi.trans (by dsimp only [K_j]; gcongr)) (by positivity)
    have hint_p : Integrable (paired (Bq q) (B'q q) A_set D_set fA fD 0 0 0 (Gq q)) (μq q j) :=
      (hcs.1.const_mul K_j).mono' hmeas_p hpt
    refine ⟨hint_p, ?_⟩
    have h1 := (integral_mono_ae hint_p.norm (hcs.1.const_mul K_j) hpt).trans_eq (integral_const_mul K_j _)
    refine (h1.trans (mul_le_mul_of_nonneg_left hcs.2 hKj_nn)).trans ?_
    have h3 : Real.sqrt (∫ i, ‖packet (Bq q) A_set fA 0 i‖ ^ 2 ∂(μq q j)) ≤
        Real.sqrt (priceConstant * ((2 : ℝ) ^ (2 * j)) ^ 3 * ordinary (q.1 * q.2) J_A A_set fA) :=
      Real.sqrt_le_sqrt hL_bd.2
    have h4 : Real.sqrt (∫ i, ‖packet (B'q q) D_set fD 0 i‖ ^ 2 ∂(μq q j)) ≤
        Real.sqrt (priceConstant * ((2 : ℝ) ^ (2 * j)) ^ 3 * ordinary (q.1 * q.2) J_D D_set fD) :=
      Real.sqrt_le_sqrt hR_bd.2
    have hpow6 : ((2 : ℝ) ^ (2 * j)) ^ 3 = (((2 : ℝ) ^ j) ^ 3) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hprod_sqrt :
        Real.sqrt (priceConstant * ((2 : ℝ) ^ (2 * j)) ^ 3 * ordinary (q.1 * q.2) J_A A_set fA) *
        Real.sqrt (priceConstant * ((2 : ℝ) ^ (2 * j)) ^ 3 * ordinary (q.1 * q.2) J_D D_set fD) =
        priceConstant * ((2 : ℝ) ^ j) ^ 6 *
          Real.sqrt (ordinary (q.1 * q.2) J_A A_set fA) *
          Real.sqrt (ordinary (q.1 * q.2) J_D D_set fD) := by
      have hordA := ordinary_nn (q.1 * q.2) hJA A_set fA
      have hordD := ordinary_nn (q.1 * q.2) hJD D_set fD
      rw [hpow6, Real.sqrt_mul (by positivity) (ordinary _ _ A_set _),
        Real.sqrt_mul (by positivity) (ordinary _ _ D_set _),
        Real.sqrt_mul hPC.le, Real.sqrt_sq (by positivity)]
      have hpsq : Real.sqrt priceConstant * Real.sqrt priceConstant = priceConstant :=
        Real.mul_self_sqrt hPC.le
      have h26 : ((2 : ℝ) ^ j) ^ 3 * ((2 : ℝ) ^ j) ^ 3 = ((2 : ℝ) ^ j) ^ 6 := by ring
      linear_combination
        (Real.sqrt (ordinary (q.1 * q.2) J_A A_set fA) *
          Real.sqrt (ordinary (q.1 * q.2) J_D D_set fD) * ((2 : ℝ) ^ j) ^ 6) * hpsq +
        (Real.sqrt priceConstant * Real.sqrt priceConstant *
          Real.sqrt (ordinary (q.1 * q.2) J_A A_set fA) *
          Real.sqrt (ordinary (q.1 * q.2) J_D D_set fD)) * h26
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hKj_nn).trans ?_
    rw [hprod_sqrt]
    have hdiv2 : ((2 : ℝ) ^ j) ^ 6 / ((2 : ℝ) ^ j) ^ 7 = (1 / 2 : ℝ) ^ j := by
      rw [one_div, inv_pow]; field_simp [(by positivity : ((2 : ℝ) ^ j) ≠ 0)]
    dsimp only [K_j]
    have hrew : C_ker * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * Real.sqrt Y₀ /
          ((2 : ℝ) ^ j) ^ 7 * (priceConstant * ((2 : ℝ) ^ j) ^ 6 *
          Real.sqrt (ordinary (q.1 * q.2) J_A A_set fA) *
          Real.sqrt (ordinary (q.1 * q.2) J_D D_set fD)) =
        (C_ker * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * Real.sqrt Y₀ *
          priceConstant * Real.sqrt (ordinary (q.1 * q.2) J_A A_set fA) *
          Real.sqrt (ordinary (q.1 * q.2) J_D D_set fD)) * (((2 : ℝ) ^ j) ^ 6 / ((2 : ℝ) ^ j) ^ 7) := by
      ring
    rw [hrew, hdiv2]
  -- Decompose each `(g_vv, p)` into `j = 0` + `∑' j, (j+1)`!
  have hdecomp_gp : ∀ g_vv ∈ Gset, ∀ p ∈ PairsOf g_vv,
      let q := qOf ⟨g_vv, p⟩
      let _ := mΩq q
      (∑ m ∈ S_L, ∑ n ∈ S_R, c_L m * star (c_R' p n) *
          geom 1 (q.1 * q.2) ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m n) =
        (∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q 0)) +
        ∑' j : ℕ, ∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q (j + 1)) := by
    intro g_vv hg_vv p hp q _
    have hq_mem : q ∈ Qset := Finset.mem_image_of_mem qOf (Finset.mem_sigma.mpr ⟨hg_vv, hp⟩)
    obtain ⟨_, _, _, _, _, _, _, _, _, hform⟩ := hres_spec q hq_mem
    have hrew_sum :
        (∑ m ∈ S_L, ∑ n ∈ S_R, c_L m * star (c_R' p n) *
            geom 1 (q.1 * q.2) ε_kuz (fun w => kuzPhiLog ζ (Real.log (w / X_geom))) m n) =
        ∑ m ∈ S_L, ∑ n ∈ S_R, c_L m * star (c_R' p n) *
            ∫ i, atom (Bq q) (B'q q) (Gq q) m (2 ^ 0 * n) i ∂Measure.sum (μq q) := by
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
      rw [pow_zero, one_mul, hform m hm n hn]
    have hatom_int : ∀ m ∈ S_L, ∀ n ∈ S_R,
        Integrable (atom (Bq q) (B'q q) (Gq q) m (2 ^ 0 * n)) (Measure.sum (μq q)) := by
      intro m hm n hn
      have hatom_eq : atom (Bq q) (B'q q) (Gq q) m (2 ^ 0 * n) =
          paired (Bq q) (B'q q) {m} {n} (fun _ => 1) (fun _ => 1) 0 0 0 (Gq q) := by
        funext i; unfold atom paired packet; simp
      rw [hatom_eq]
      exact (integral_norm_dyadic (hpair_int_j q hq_mem {m} {n} (fun _ => 1) (fun _ => 1) M_dy N_dy hMpos hNpos
        (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ⟨hSL_pos m hm, hSL_band m hm⟩)
        (fun y hy => by rw [Finset.mem_singleton.mp hy]; exact ⟨hSR_pos n hn, hSR_band n hn⟩))).1
    rw [hrew_sum, ← integrate_paired c_L (c_R' p) 0 hatom_int]
    have hfull_int := integral_norm_dyadic (hpair_int_j q hq_mem S_L S_R c_L (c_R' p) M_dy N_dy hMpos hNpos
      (fun m hm => ⟨hSL_pos m hm, hSL_band m hm⟩) (fun n hn => ⟨hSR_pos n hn, hSR_band n hn⟩))
    rw [integral_sum_measure hfull_int.1]
    have hsumm : Summable fun j => ∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q j) := by
      have hsn := Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun j => (hpair_int_j q hq_mem S_L S_R c_L (c_R' p) M_dy N_dy hMpos hNpos
          (fun m hm => ⟨hSL_pos m hm, hSL_band m hm⟩) (fun n hn => ⟨hSR_pos n hn, hSR_band n hn⟩) j).2)
        (hasSum_geometric_two.mul_left _).summable
      exact Summable.of_norm_bounded hsn fun j => norm_integral_le_integral_norm _
    exact hsumm.tsum_eq_zero_add
  -- Split `‖stage2GeomBlockGrouped‖ ≤ S_j0 + S_j1`!
  have htri_j01 :
      ‖stage2GeomBlockGrouped g_k g_kv r_eff scale b_eff ε_kuz B M_dy N_dy X_geom η ζ W₁ W₂
          Gset PairsOf α_gp‖ ≤
      (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, let q := qOf ⟨g_vv, p⟩; let _ := mΩq q
        ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q 0)‖) +
      (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, let q := qOf ⟨g_vv, p⟩; let _ := mΩq q
        ∑' j : ℕ, ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q (j + 1))‖) := by
    rw [hblk_restr]
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g_vv hg_vv => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    let q := qOf ⟨g_vv, p⟩; let _ := mΩq q
    have hq_mem : q ∈ Qset := Finset.mem_image_of_mem qOf (Finset.mem_sigma.mpr ⟨hg_vv, hp⟩)
    rw [hdecomp_gp g_vv hg_vv p hp, norm_mul]
    refine (mul_le_mul (hα g_vv hg_vv p hp) (norm_add_le _ _) (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    refine add_le_add le_rfl ?_
    have hsn : Summable fun j : ℕ =>
        ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q (j + 1))‖ := by
      have h0 := Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun j => (hpair_int_j q hq_mem S_L S_R c_L (c_R' p) M_dy N_dy hMpos hNpos
          (fun m hm => ⟨hSL_pos m hm, hSL_band m hm⟩) (fun n hn => ⟨hSR_pos n hn, hSR_band n hn⟩) j).2)
        (hasSum_geometric_two.mul_left _).summable
      exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => norm_integral_le_integral_norm (paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q))) h0).comp_injective
        Nat.succ_injective
    exact norm_tsum_le_tsum_norm hsn
  -- Useful parameter comparisons for each `g_vv ∈ Gset`:
  exact ⟨hpair_int_j, htri_j01⟩

set_option maxHeartbeats 1200000 in
theorem kuz_j0_core
    {δ : ℝ} (hδ : 0 < δ)
    {Cw Cb C2 C4 C_ker : ℝ} (hCw : 0 < Cw) (hCb : 0 < Cb) (hC2 : 0 < C2) (hC4 : 0 < C4) (hCker_pos : 0 < C_ker)
    {g_k g_kv r_eff scale : ℕ} {b_eff ε_kuz : ℤ}
    {B ξ V_eff G_lo G_hi M_dy N_dy X_geom K_B η ζ : ℝ}
    {W₁ W₂ : ℝ → ℂ} {Gset : Finset ℕ} {PairsOf : ℕ → Finset (ℕ × ℕ)}
    (hgk : 1 ≤ g_k) (hgkv : 1 ≤ g_kv) (hr : 1 ≤ r_eff) (hscale : 1 ≤ scale)
    (hV1 : 1 ≤ V_eff) (hGlo : 0 < G_lo) (hG_le : G_lo ≤ G_hi) (hG_rat : G_hi ≤ (3 / 2 : ℝ) * G_lo)
    (hG_3V : G_hi ≤ 3 * V_eff)
    (hKB : 1 ≤ K_B) (hB1 : 1 ≤ B) (hM1 : 1 ≤ M_dy) (hN1 : 1 ≤ N_dy)
    (hXpos : 0 < X_geom) (hε : |ε_kuz| = 1)
    (hrQ : (r_eff : ℝ) ≤ max 1 (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi / 4))
    (hMQ : M_dy ≤ max 1 (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi / 4))
    (hG : ∀ g_vv ∈ Gset, Odd g_vv ∧ 1 ≤ g_vv ∧ G_lo ≤ (g_vv : ℝ) ∧ (g_vv : ℝ) ≤ G_hi)
    (hP : ∀ g_vv ∈ Gset, ∀ p ∈ PairsOf g_vv,
      Odd p.1 ∧ Odd p.2 ∧ p.1.Coprime p.2 ∧
      V_eff ≤ ((g_vv * p.1 : ℕ) : ℝ) ∧ ((g_vv * p.1 : ℕ) : ℝ) ≤ 2 * V_eff ∧
      V_eff ≤ ((g_vv * p.2 : ℕ) : ℝ) ∧ ((g_vv * p.2 : ℕ) : ℝ) ≤ 2 * V_eff)
    (hWL_sm : ContDiff ℝ 2 (stage2WeightB M_dy (η - ζ / 2)))
    (hWL_supp : ∀ x ∉ Set.Icc (M_dy / 2) (2 * M_dy), stage2WeightB M_dy (η - ζ / 2) x = 0)
    (hWL_deriv : ∀ k ≤ 2, ∀ x, ‖iteratedDeriv k (stage2WeightB M_dy (η - ζ / 2)) x‖ ≤
      (C2 * (1 + |η|) ^ 2 * (1 + |ζ|) ^ 2) * M_dy ^ (-(k : ℤ)))
    (hχR_sm : ContDiff ℝ 2 (fun t => starRingEnd ℂ (stage2WeightUnit (-ζ / 2) t)))
    (hχR_supp : ∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, starRingEnd ℂ (stage2WeightUnit (-ζ / 2) t) = 0)
    (hχR_deriv : ∀ k ≤ 2, ∀ t, ‖iteratedDeriv k (fun t => starRingEnd ℂ (stage2WeightUnit (-ζ / 2) t)) t‖ ≤ C2 * (1 + |ζ|) ^ 2)
    (hW₁'_sm : ContDiff ℝ 4 (fun x => starRingEnd ℂ (W₁ x)))
    (hW₁'_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), starRingEnd ℂ (W₁ x) = 0)
    (hW₁'_deriv : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k (fun x => starRingEnd ℂ (W₁ x)) x‖ ≤ (C4 * (1 + |ξ|) ^ 4) * B ^ (-(k : ℤ)))
    (hW₂'_sm : ContDiff ℝ 4 (fun x => starRingEnd ℂ (W₂ x)))
    (hW₂'_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), starRingEnd ℂ (W₂ x) = 0)
    (hW₂'_deriv : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k (fun x => starRingEnd ℂ (W₂ x)) x‖ ≤ (C4 * (1 + |ξ|) ^ 4) * B ^ (-(k : ℤ)))
    (hwatt : ∀ (g_k g_kv r_nat : ℕ) (b : ℤ) (V_eff G_lo G_hi M Y₁ K : ℝ) (W : ℝ → ℂ),
      1 ≤ g_k → 1 ≤ g_kv → 1 ≤ r_nat → 1 ≤ V_eff →
      0 < G_lo → G_lo ≤ G_hi → G_hi ≤ (3 / 2 : ℝ) * G_lo → G_hi ≤ 3 * V_eff →
      let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
      let Q_min : ℝ := max 1 (S_ref / 4)
      (r_nat : ℝ) ≤ Q_min → 1 ≤ M → M ≤ Q_min → 1 ≤ Y₁ → Y₁ ≤ Q_min → 0 ≤ K →
      ContDiff ℝ 2 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
      (∀ k ≤ 2, ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) →
      ∀ (Gset : Finset ℕ) (PairsOf : ℕ → Finset (ℕ × ℕ)),
        (∀ g_vv ∈ Gset, 1 ≤ g_vv ∧ G_lo ≤ (g_vv : ℝ) ∧ (g_vv : ℝ) ≤ G_hi) →
        (∀ g_vv ∈ Gset, ∀ p ∈ PairsOf g_vv,
          V_eff ≤ ((g_vv * p.1 : ℕ) : ℝ) ∧ ((g_vv * p.1 : ℕ) : ℝ) ≤ 2 * V_eff ∧
          V_eff ≤ ((g_vv * p.2 : ℕ) : ℝ) ∧ ((g_vv * p.2 : ℕ) : ℝ) ≤ 2 * V_eff) →
      ∀ (Ω : (ℕ × ℕ) → Type) [∀ q, MeasurableSpace (Ω q)]
        (μ : ∀ q, ℕ → Measure (Ω q)) (B : ∀ q, Ω q → ℕ → ℂ) (a : ∀ q, Ω q → ℝ)
        (εq : (ℕ × ℕ) → ℤ),
        let qOf : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun x => (g_k * g_kv * x.1 * x.2.1, x.2.2)
        let Qset : Finset (ℕ × ℕ) := (Gset.sigma PairsOf).image qOf
        (∀ q ∈ Qset, |εq q| = 1) →
        (∀ q ∈ Qset, WeightedSide (q.1 * q.2) (εq q) (μ q) (B q) (a q)) →
        (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv,
          let q := (g_k * g_kv * g_vv * p.1, p.2)
          ∫ i, Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              W (m : ℝ) * crossCuspExp (((b : ℝ) * (m : ℝ)) / (r_nat : ℝ)) * B q i m‖ ^ 2 ∂(μ q 0)) ≤
          Cw * K ^ 2 * (max 1 S_ref) ^ δ * (S_ref + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁) * M)
    (hbil : ∀ (U₀ g_tot scale : ℕ) (B N₀ Y₂ Kχ Kw K_B α β : ℝ) (χ W₁ W₂ : ℝ → ℂ),
      1 ≤ U₀ → 1 ≤ g_tot → 1 ≤ scale → 1 ≤ K_B →
      let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
      1 ≤ B → B ≤ K_B * (U₀ : ℝ) → 1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) →
      1 ≤ Y₂ → Y₂ ≤ Q_lev → 0 ≤ Kχ → 0 ≤ Kw →
      ContDiff ℝ 2 χ → (∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) → (∀ k ≤ 2, ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ) →
      ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) → (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
      ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) → (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
      ∀ (Pairs : Finset (ℕ × ℕ)),
        (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2) →
      ∀ (Ω : (ℕ × ℕ) → Type) [∀ p, MeasurableSpace (Ω p)]
        (μd μc : ∀ p, ℕ → Measure (Ω p)) (Bspec : ∀ p, Ω p → ℕ → ℂ) (a : ∀ p, Ω p → ℝ) (εp : (ℕ × ℕ) → ℤ),
        (∀ p ∈ Pairs, |εp p| = 1) →
        (∀ p ∈ Pairs, WeightedSide (g_tot * p.1 * p.2) (εp p) (fun j => μd p j + μc p j) (Bspec p) (a p)) →
      (∑ p ∈ Pairs, ∫ i, Y₂ ^ (2 * a p i) *
          ‖∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊, bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n * Bspec p i n‖ ^ 2 ∂(μd p 0)) ≤
        Cb * Kχ ^ 2 * Kw ^ 4 *
          (1 + 7 * |α| * N₀ / (scale : ℝ)) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
          (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
          (K_B ^ 2 * ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) +
            (if (scale : ℝ) ≤ N₀ then K_B else K_B ^ 2) *
              (B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev)))
    (Ωq : (ℕ × ℕ) → Type) (mΩq : ∀ q, MeasurableSpace (Ωq q))
    (μq : ∀ q, ℕ → @Measure (Ωq q) (mΩq q))
    (Bq B'q : ∀ q, Ωq q → ℕ → ℂ) (aq : ∀ q, Ωq q → ℝ) (Gq : ∀ q, Ωq q → ℂ)
    (hres_spec : ∀ q ∈ (Gset.sigma PairsOf).image (fun x => (g_k * g_kv * x.1 * x.2.1, x.2.2)),
      KuzSpec ε_kuz C_ker ζ X_geom (max 1 (4 * Real.pi / X_geom))
        ((Finset.Icc 1 ⌊2 * M_dy⌋₊).filter fun m => M_dy / 2 ≤ (m : ℝ))
        ((Finset.Icc 1 ⌊2 * N_dy⌋₊).filter fun n => N_dy / 2 ≤ (n : ℝ))
        q (Ωq q) (mΩq q) (μq q) (Bq q) (B'q q) (aq q) (Gq q))
    (hpair_int_j : ∀ q ∈ (Gset.sigma PairsOf).image (fun x => (g_k * g_kv * x.1 * x.2.1, x.2.2)),
      ∀ (A_set D_set : Finset ℕ) (fA fD : ℕ → ℂ) (J_A J_D : ℝ),
        0 < J_A → 0 < J_D →
        (∀ m ∈ A_set, 0 < m ∧ J_A / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * J_A) →
        (∀ n ∈ D_set, 0 < n ∧ J_D / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * J_D) →
        let _ := mΩq q
        ∀ j : ℕ,
          Integrable (paired (Bq q) (B'q q) A_set D_set fA fD 0 0 0 (Gq q)) (μq q j) ∧
          (∫ i, ‖paired (Bq q) (B'q q) A_set D_set fA fD 0 0 0 (Gq q) i‖ ∂(μq q j)) ≤
            (C_ker * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * Real.sqrt (max 1 (4 * Real.pi / X_geom)) *
              priceConstant *
              Real.sqrt (ordinary (q.1 * q.2) J_A A_set fA) *
              Real.sqrt (ordinary (q.1 * q.2) J_D D_set fD)) * (1 / 2 : ℝ) ^ j)
    (hg_params : ∀ g_vv ∈ Gset,
      let U₀ : ℕ := max 1 ⌊V_eff / (g_vv : ℝ)⌋₊
      let g_tot : ℕ := g_k * g_kv * g_vv
      let Q_g : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
      let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
      let Q_min : ℝ := max 1 (S_ref / 4)
      let U_ref : ℝ := max 1 (V_eff / G_hi)
      (U_ref / 3 ≤ (U₀ : ℝ) ∧ (U₀ : ℝ) ≤ 3 * U_ref) ∧
      (Q_min ≤ Q_g ∧ Q_g ≤ 9 * S_ref) ∧
      B ≤ K_B * (U₀ : ℝ) ∧
      (∀ p ∈ PairsOf g_vv, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2))
    (hT1_cmp : ∀ g_vv ∈ Gset,
      let U₀ : ℕ := max 1 ⌊V_eff / (g_vv : ℝ)⌋₊
      let U_ref : ℝ := max 1 (V_eff / G_hi)
      let T₁_ref : ℝ := U_ref ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * U_ref))
      (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * (U₀ : ℝ))) ≤ 27 * T₁_ref)
    (hT2_cmp : ∀ g_vv ∈ Gset,
      let U₀ : ℕ := max 1 ⌊V_eff / (g_vv : ℝ)⌋₊
      let Q_g : ℝ := ((g_k * g_kv * g_vv : ℕ) : ℝ) * (U₀ : ℝ) ^ 2
      let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
      let Q_min : ℝ := max 1 (S_ref / 4)
      let U_ref : ℝ := max 1 (V_eff / G_hi)
      let Y₀ : ℝ := max 1 (4 * Real.pi / X_geom)
      let Y₁ : ℝ := min Q_min Y₀
      let Y₂ : ℝ := min Q_min (Y₀ ^ 2 / Y₁)
      let T₂_ref : ℝ := B ^ 2 * (max 1 (U_ref / B)) ^ 2 * (N_dy * Y₂) / S_ref
      B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N_dy * Y₂) / Q_g ≤ 36 * T₂_ref) :
    let qOf : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun x => (g_k * g_kv * x.1 * x.2.1, x.2.2)
    let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
    let Q_min : ℝ := max 1 (S_ref / 4)
    let U_ref : ℝ := max 1 (V_eff / G_hi)
    let Y₀ : ℝ := max 1 (4 * Real.pi / X_geom)
    let Y₁ : ℝ := min Q_min Y₀
    let Y₂ : ℝ := min Q_min (Y₀ ^ 2 / Y₁)
    let Y_rem : ℝ := max 1 (Y₀ ^ 2 / (Y₁ * Y₂))
    let T₁_ref : ℝ := U_ref ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * U_ref))
    let T₂_ref : ℝ := B ^ 2 * (max 1 (U_ref / B)) ^ 2 * (N_dy * Y₂) / S_ref
    let S_L : Finset ℕ := (Finset.Icc 1 ⌊2 * M_dy⌋₊).filter fun m => M_dy / 2 ≤ (m : ℝ)
    let S_R : Finset ℕ := (Finset.Icc 1 ⌊2 * N_dy⌋₊).filter fun n => N_dy / 2 ≤ (n : ℝ)
    let W_L : ℝ → ℂ := stage2WeightB M_dy (η - ζ / 2)
    let c_L : ℕ → ℂ := fun m => W_L (m : ℝ) * crossCuspExp (((b_eff : ℝ) * (m : ℝ)) / (r_eff : ℝ))
    let χ_R : ℝ → ℂ := fun t => starRingEnd ℂ (stage2WeightUnit (-ζ / 2) t)
    let W₁' : ℝ → ℂ := fun x => starRingEnd ℂ (W₁ x)
    let W₂' : ℝ → ℂ := fun x => starRingEnd ℂ (W₂ x)
    let c_R' : (ℕ × ℕ) → ℕ → ℂ := fun p n => bilDiffCoeff χ_R W₁' W₂' B N_dy 0 0 scale p.1 p.2 n
    let C_Rfac : ℝ := 36 * (9 : ℝ) ^ δ * Cb
    let C_j0 : ℝ := C_ker * Real.sqrt (Cw * C_Rfac) * C2 ^ 2 * C4 ^ 2
    (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, let q := qOf ⟨g_vv, p⟩; let _ := mΩq q
      ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q 0)‖) ≤
    C_j0 * (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (1 + |ξ|) ^ 8 *
      (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * (Y_rem ^ (1 / 4 : ℝ)) *
      ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) *
      Real.sqrt ((S_ref + (r_eff : ℝ) * M_dy + (r_eff : ℝ) ^ 2 * Y₁) * M_dy *
        ((Gset.card : ℝ) * (K_B ^ 2 * T₁_ref + (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) * T₂_ref))) := by
  intro qOf S_ref Q_min U_ref Y₀ Y₁ Y₂ Y_rem T₁_ref T₂_ref S_L S_R W_L c_L χ_R W₁' W₂' c_R' C_Rfac C_j0
  let Qset : Finset (ℕ × ℕ) := (Gset.sigma PairsOf).image qOf
  set K_L : ℝ := C2 * (1 + |η|) ^ 2 * (1 + |ζ|) ^ 2
  set Kχ : ℝ := C2 * (1 + |ζ|) ^ 2
  set Kw : ℝ := C4 * (1 + |ξ|) ^ 4
  have hBpos : 0 < B := by linarith only [hB1]
  have hMpos : 0 < M_dy := by linarith only [hM1]
  have hNpos : 0 < N_dy := by linarith only [hN1]
  have hGhi_pos : 0 < G_hi := lt_of_lt_of_le hGlo hG_le
  have hSref_pos : 0 < S_ref := by dsimp only [S_ref]; positivity
  have hQmin1 : 1 ≤ Q_min := le_max_left 1 _
  have hUref1 : 1 ≤ U_ref := le_max_left 1 _
  have hY0_1 : 1 ≤ Y₀ := le_max_left 1 _
  have hY1_1 : 1 ≤ Y₁ := le_min hQmin1 hY0_1
  have hY1_Q : Y₁ ≤ Q_min := min_le_left _ _
  have hY1_le0 : Y₁ ≤ Y₀ := min_le_right _ _
  have hY2_1 : 1 ≤ Y₂ := le_min hQmin1 ((one_le_div (by linarith only [hY1_1])).mpr (by nlinarith only [hY1_1, hY1_le0, hY0_1]))
  have hY2_Q : Y₂ ≤ Q_min := min_le_left _ _
  have hYrem1 : 1 ≤ Y_rem := le_max_left 1 _
  have hY0sq_le : Y₀ ^ 2 ≤ Y_rem * Y₁ * Y₂ := by
    have h1 : Y₀ ^ 2 / (Y₁ * Y₂) ≤ Y_rem := le_max_right _ _
    have h2 : Y₀ ^ 2 ≤ Y_rem * (Y₁ * Y₂) := (div_le_iff₀ (mul_pos (by linarith only [hY1_1]) (by linarith only [hY2_1]))).mp h1
    linarith only [h2]
  have hKL_pos : 0 < K_L := by dsimp only [K_L]; positivity
  have hKχ_pos : 0 < Kχ := by dsimp only [Kχ]; positivity
  have hKw_pos : 0 < Kw := by dsimp only [Kw]; positivity
  have hSL_pos : ∀ m ∈ S_L, 0 < m := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hSR_pos : ∀ n ∈ S_R, 0 < n := fun n hn => (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hSL_band : ∀ m ∈ S_L, M_dy / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M_dy := fun m hm =>
    ⟨(Finset.mem_filter.mp hm).2, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩
  have hSR_band : ∀ n ∈ S_R, N_dy / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N_dy := fun n hn =>
    ⟨(Finset.mem_filter.mp hn).2, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩
  have hT1ref_nn : 0 ≤ T₁_ref := mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  have hT2ref_nn : 0 ≤ T₂_ref := by dsimp only [T₂_ref]; positivity
  have hSref_le_M : max 1 S_ref ≤ max 1 S_ref * B * (scale : ℝ) := by
    calc max 1 S_ref = max 1 S_ref * 1 * 1 := by ring
      _ ≤ max 1 S_ref * B * (scale : ℝ) := by gcongr; exact_mod_cast hscale
  have hpoly_le : (1 + |ζ|) ^ 4 * (K_L * Kχ * Kw ^ 2) ≤
      C2 ^ 2 * C4 ^ 2 * (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (1 + |ξ|) ^ 8 := by
    have hη1 : 1 ≤ 1 + |η| := by linarith only [abs_nonneg η]
    have hζ1 : 1 ≤ 1 + |ζ| := by linarith only [abs_nonneg ζ]
    have hηp : (1 + |η|) ^ 2 ≤ (1 + |η|) ^ 8 := pow_le_pow_right₀ hη1 (by decide)
    have hζp : (1 + |ζ|) ^ 8 ≤ (1 + |ζ|) ^ 10 := pow_le_pow_right₀ hζ1 (by decide)
    dsimp only [K_L, Kχ, Kw]
    calc (1 + |ζ|) ^ 4 * (C2 * (1 + |η|) ^ 2 * (1 + |ζ|) ^ 2 * (C2 * (1 + |ζ|) ^ 2) * (C4 * (1 + |ξ|) ^ 4) ^ 2)
        = C2 ^ 2 * C4 ^ 2 * (1 + |η|) ^ 2 * (1 + |ζ|) ^ 8 * (1 + |ξ|) ^ 8 := by ring
      _ ≤ C2 ^ 2 * C4 ^ 2 * (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (1 + |ξ|) ^ 8 := by gcongr
  set K_0 : ℝ := C_ker * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * Y_rem ^ (1 / 4 : ℝ)
  have hK0_nn : 0 ≤ K_0 := by dsimp only [K_0]; positivity
  let A_L : (Σ _ : ℕ, ℕ × ℕ) → ℝ := fun x =>
    let q := qOf x; let _ := mΩq q
    ∫ i, Y₁ ^ (2 * aq q i) * ‖∑ m ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊, c_L m * Bq q i m‖ ^ 2 ∂(μq q 0)
  let A_R : (Σ _ : ℕ, ℕ × ℕ) → ℝ := fun x =>
    let q := qOf x; let _ := mΩq q
    ∫ i, Y₂ ^ (2 * aq q i) * ‖∑ n ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊, c_R' x.2 n * B'q q i n‖ ^ 2 ∂(μq q 0)
  have hAL_nn : ∀ x, 0 ≤ A_L x := fun x => by
    dsimp only [A_L]; let _ := mΩq (qOf x); exact integral_nonneg fun _ => by positivity
  have hAR_nn : ∀ x, 0 ≤ A_R x := fun x => by
    dsimp only [A_R]; let _ := mΩq (qOf x); exact integral_nonneg fun _ => by positivity
  have hper_x : ∀ x ∈ Gset.sigma PairsOf,
      let q := qOf x; let _ := mΩq q
      ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' x.2) 0 0 0 (Gq q) i ∂(μq q 0)‖ ≤
        K_0 * (Real.sqrt (A_L x) * Real.sqrt (A_R x)) := by
    intro x hx q _
    have hq_mem : q ∈ Qset := Finset.mem_image_of_mem qOf hx
    obtain ⟨ha_le, ha_nn, _, hG_bd, _, _, hW1, hW2, _, _⟩ := hres_spec q hq_mem
    have hhint_p := (hpair_int_j q hq_mem S_L S_R c_L (c_R' x.2) M_dy N_dy hMpos hNpos
      (fun m hm => ⟨hSL_pos m hm, hSL_band m hm⟩) (fun n hn => ⟨hSR_pos n hn, hSR_band n hn⟩) 0).1
    let f_L : Ωq q → ℝ := fun i => Y₁ ^ (aq q i) * ‖packet (Bq q) S_L c_L 0 i‖
    let f_R : Ωq q → ℝ := fun i => Y₂ ^ (aq q i) * ‖packet (B'q q) S_R (c_R' x.2) 0 i‖
    have hfL_sq_eq : (fun i => f_L i ^ 2) = fun i => Y₁ ^ (2 * aq q i) * ‖packet (Bq q) S_L c_L 0 i‖ ^ 2 := by
      funext i; dsimp only [f_L]
      rw [mul_pow, ← Real.rpow_natCast (Y₁ ^ aq q i) 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ Y₁)]
      congr 2; push_cast; ring
    have hfR_sq_eq : (fun i => f_R i ^ 2) = fun i => Y₂ ^ (2 * aq q i) * ‖packet (B'q q) S_R (c_R' x.2) 0 i‖ ^ 2 := by
      funext i; dsimp only [f_R]
      rw [mul_pow, ← Real.rpow_natCast (Y₂ ^ aq q i) 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ Y₂)]
      congr 2; push_cast; ring
    have hfL_sq : Integrable (fun i => f_L i ^ 2) (μq q 0) := by
      rw [hfL_sq_eq]; exact (hW1 Y₁ hY1_1 0 S_L hSL_pos c_L).1
    have hfR_sq : Integrable (fun i => f_R i ^ 2) (μq q 0) := by
      rw [hfR_sq_eq]; exact (hW2 Y₂ hY2_1 0 S_R hSR_pos (c_R' x.2)).1
    have hfL_meas : AEStronglyMeasurable f_L (μq q 0) := by
      have hsqrt : (fun i => Real.sqrt (f_L i ^ 2)) = f_L := funext fun i => Real.sqrt_sq (by dsimp only [f_L]; positivity)
      rw [← hsqrt]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hfL_sq.aestronglyMeasurable
    have hfR_meas : AEStronglyMeasurable f_R (μq q 0) := by
      have hsqrt : (fun i => Real.sqrt (f_R i ^ 2)) = f_R := funext fun i => Real.sqrt_sq (by dsimp only [f_R]; positivity)
      rw [← hsqrt]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hfR_sq.aestronglyMeasurable
    have hcs := integral_mul_le_sqrt_mul_sqrt
      (Filter.Eventually.of_forall fun _ => by dsimp only [f_L]; positivity)
      (Filter.Eventually.of_forall fun _ => by dsimp only [f_R]; positivity)
      hfL_meas hfR_meas hfL_sq hfR_sq
    have hpt : ∀ᵐ i ∂(μq q 0),
        ‖paired (Bq q) (B'q q) S_L S_R c_L (c_R' x.2) 0 0 0 (Gq q) i‖ ≤ K_0 * (f_L i * f_R i) := by
      filter_upwards [hG_bd 0, ha_nn 0] with i hGi hai_nn
      have heq : paired (Bq q) (B'q q) S_L S_R c_L (c_R' x.2) 0 0 0 (Gq q) i =
          Gq q i * (packet (Bq q) S_L c_L 0 i * star (packet (B'q q) S_R (c_R' x.2) 0 i)) := by
        unfold paired; simp
      rw [heq, norm_mul, norm_mul, norm_star]
      rw [pow_zero, one_pow, div_one] at hGi
      have hY_split : Y₀ ^ (2 * aq q i) ≤ Y_rem ^ (1 / 4 : ℝ) * Y₁ ^ (aq q i) * Y₂ ^ (aq q i) := by
        calc Y₀ ^ (2 * aq q i)
            = (Y₀ ^ 2) ^ (aq q i) := by
              rw [← Real.rpow_natCast Y₀ 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ Y₀)]
              norm_num
          _ ≤ (Y_rem * Y₁ * Y₂) ^ (aq q i) :=
              Real.rpow_le_rpow (sq_nonneg _) hY0sq_le hai_nn
          _ = Y_rem ^ (aq q i) * Y₁ ^ (aq q i) * Y₂ ^ (aq q i) := by
              rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
          _ ≤ Y_rem ^ (1 / 4 : ℝ) * Y₁ ^ (aq q i) * Y₂ ^ (aq q i) := by
              gcongr; exact ha_le i
      have hG_le : ‖Gq q i‖ ≤ K_0 * (Y₁ ^ (aq q i) * Y₂ ^ (aq q i)) := by
        refine hGi.trans ?_
        dsimp only [K_0]
        calc C_ker * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * Y₀ ^ (2 * aq q i)
            ≤ C_ker * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 *
                (Y_rem ^ (1 / 4 : ℝ) * Y₁ ^ (aq q i) * Y₂ ^ (aq q i)) := by gcongr
          _ = _ := by ring
      calc ‖Gq q i‖ * (‖packet (Bq q) S_L c_L 0 i‖ * ‖packet (B'q q) S_R (c_R' x.2) 0 i‖)
          ≤ K_0 * (Y₁ ^ (aq q i) * Y₂ ^ (aq q i)) *
              (‖packet (Bq q) S_L c_L 0 i‖ * ‖packet (B'q q) S_R (c_R' x.2) 0 i‖) :=
            mul_le_mul_of_nonneg_right hG_le (by positivity)
        _ = K_0 * (f_L i * f_R i) := by dsimp only [f_L, f_R]; ring
    have hpktL_eq : ∀ i, packet (Bq q) S_L c_L 0 i = ∑ m ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊, c_L m * Bq q i m := fun i => by
      unfold packet; simp only [pow_zero, one_mul]
      dsimp only [S_L]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : M_dy / 2 ≤ (m : ℝ)
      · rw [ite_eq_left hm]
      · rw [ite_eq_right hm]
        have h0 : W_L (m : ℝ) = 0 := hWL_supp _ fun h => hm h.1
        dsimp only [c_L]; rw [h0, zero_mul, zero_mul]
    have hpktR_eq : ∀ i, packet (B'q q) S_R (c_R' x.2) 0 i =
        ∑ n ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊, c_R' x.2 n * B'q q i n := fun i => by
      unfold packet; simp only [pow_zero, one_mul]
      dsimp only [S_R]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hn : N_dy / 2 ≤ (n : ℝ)
      · rw [ite_eq_left hn]
      · rw [ite_eq_right hn]
        have h0 : χ_R ((n : ℝ) / N_dy) = 0 := hχR_supp _ fun h => hn ((le_div_iff₀ hNpos).mp h.1 |>.trans_eq' (by ring))
        have hc0 : c_R' x.2 n = 0 := by dsimp only [c_R']; unfold bilDiffCoeff; rw [h0, zero_mul]
        rw [hc0, zero_mul]
    have hAL_eq : (∫ i, f_L i ^ 2 ∂(μq q 0)) = A_L x := by
      rw [hfL_sq_eq]; dsimp only [A_L]
      exact integral_congr_ae (Filter.Eventually.of_forall fun i => by dsimp only; rw [hpktL_eq i])
    have hAR_eq : (∫ i, f_R i ^ 2 ∂(μq q 0)) = A_R x := by
      rw [hfR_sq_eq]; dsimp only [A_R]
      exact integral_congr_ae (Filter.Eventually.of_forall fun i => by dsimp only; rw [hpktR_eq i])
    refine (norm_integral_le_integral_norm _).trans ?_
    refine ((integral_mono_ae hhint_p.norm (hcs.1.const_mul K_0) hpt).trans_eq (integral_const_mul K_0 _)).trans ?_
    rw [← hAL_eq, ← hAR_eq]
    exact mul_le_mul_of_nonneg_left hcs.2 hK0_nn
  have hcs_sum :
      (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, let q := qOf ⟨g_vv, p⟩; let _ := mΩq q
        ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q 0)‖) ≤
      K_0 * (Real.sqrt (∑ x ∈ Gset.sigma PairsOf, A_L x) *
        Real.sqrt (∑ x ∈ Gset.sigma PairsOf, A_R x)) := by
    have hsig_eq :
        (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, let q := qOf ⟨g_vv, p⟩; let _ := mΩq q
          ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q 0)‖) =
        ∑ x ∈ Gset.sigma PairsOf, let q := qOf x; let _ := mΩq q
          ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' x.2) 0 0 0 (Gq q) i ∂(μq q 0)‖ :=
      (Finset.sum_sigma Gset PairsOf (fun x => let q := qOf x; let _ := mΩq q
        ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' x.2) 0 0 0 (Gq q) i ∂(μq q 0)‖)).symm
    rw [hsig_eq]
    refine (Finset.sum_le_sum hper_x).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (finset_sum_sqrt_mul_sqrt_le _ (fun x _ => hAL_nn x) (fun x _ => hAR_nn x)) hK0_nn
  -- Left sum via `watt_smooth_sieve_shifted_grouped`:
  have hL_sum : (∑ x ∈ Gset.sigma PairsOf, A_L x) ≤
      Cw * K_L ^ 2 * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ *
        (S_ref + (r_eff : ℝ) * M_dy + (r_eff : ℝ) ^ 2 * Y₁) * M_dy := by
    rw [Finset.sum_sigma]
    let : ∀ q, MeasurableSpace (Ωq q) := mΩq
    have hw := hwatt g_k g_kv r_eff b_eff V_eff G_lo G_hi M_dy Y₁ K_L W_L
      hgk hgkv hr hV1 hGlo hG_le hG_rat hG_3V hrQ hM1 hMQ hY1_1 hY1_Q hKL_pos.le
      hWL_sm hWL_supp hWL_deriv Gset PairsOf
      (fun g hg => let h := hG g hg; ⟨h.2.1, h.2.2.1, h.2.2.2⟩)
      (fun g hg p hp => let h := hP g hg p hp; ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
      Ωq μq Bq aq (fun _ => 1)
      (fun _ _ => by norm_num) (fun q hq => (hres_spec q hq).2.2.2.2.2.2.1)
    have hrew_AL : (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, A_L ⟨g_vv, p⟩) =
        ∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv,
          let q := (g_k * g_kv * g_vv * p.1, p.2); let _ := mΩq q
          ∫ i, Y₁ ^ (2 * aq q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M_dy⌋₊,
              W_L (m : ℝ) * crossCuspExp ((b_eff : ℝ) * (m : ℝ) / (r_eff : ℝ)) * Bq q i m‖ ^ 2 ∂(μq q 0) := rfl
    rw [hrew_AL]
    refine hw.trans ?_
    have hrp : (max 1 S_ref) ^ δ ≤ ((max 1 S_ref) * B * (scale : ℝ)) ^ δ :=
      Real.rpow_le_rpow (by positivity) hSref_le_M hδ.le
    gcongr
  -- Right sum via `bilDiff_sieve_pairs_level_kb_scale` per `g_vv ∈ Gset` (or `0` when `16 * scale * B * U₀ < N_dy`):
  have hR_sum : (∑ x ∈ Gset.sigma PairsOf, A_R x) ≤
      C_Rfac * Kχ ^ 2 * Kw ^ 4 * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
        ((Gset.card : ℝ) * (K_B ^ 2 * T₁_ref + (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) * T₂_ref)) := by
    rw [Finset.sum_sigma]
    have hper_g : ∀ g_vv ∈ Gset,
        (∑ p ∈ PairsOf g_vv, A_R ⟨g_vv, p⟩) ≤
          C_Rfac * Kχ ^ 2 * Kw ^ 4 * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
            (K_B ^ 2 * T₁_ref + (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) * T₂_ref) := by
      intro g_vv hg_vv
      set U₀ : ℕ := max 1 ⌊V_eff / (g_vv : ℝ)⌋₊
      set g_tot : ℕ := g_k * g_kv * g_vv
      set Q_g : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
      have hU0_pos : 1 ≤ U₀ := le_max_left 1 _
      have hgtot_pos : 1 ≤ g_tot := Nat.mul_pos (Nat.mul_pos hgk hgkv) (hG g_vv hg_vv).2.1
      obtain ⟨_, ⟨hQ_lo, hQ_hi⟩, hB_U0, hP_U0⟩ := hg_params g_vv hg_vv
      by_cases hNle : N_dy ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ)
      · let : ∀ p : ℕ × ℕ, MeasurableSpace (Ωq (g_tot * p.1, p.2)) := fun p => mΩq (g_tot * p.1, p.2)
        have hb := hbil U₀ g_tot scale B N_dy Y₂ Kχ Kw K_B 0 0 χ_R W₁' W₂'
          hU0_pos hgtot_pos hscale hKB hB1 hB_U0 hN1 hNle hY2_1 (hY2_Q.trans hQ_lo) hKχ_pos.le hKw_pos.le
          hχR_sm hχR_supp hχR_deriv hW₁'_sm hW₁'_supp hW₁'_deriv hW₂'_sm hW₂'_supp hW₂'_deriv
          (PairsOf g_vv) hP_U0
          (fun p => Ωq (g_tot * p.1, p.2))
          (fun p => μq (g_tot * p.1, p.2)) (fun _ _ => 0)
          (fun p => B'q (g_tot * p.1, p.2)) (fun p => aq (g_tot * p.1, p.2)) (fun _ => ε_kuz)
          (fun _ _ => hε)
          (fun p hp => by
            have hq_mem : (g_tot * p.1, p.2) ∈ Qset :=
              Finset.mem_image.mpr ⟨⟨g_vv, p⟩, Finset.mem_sigma.mpr ⟨hg_vv, hp⟩, rfl⟩
            have hw := (hres_spec (g_tot * p.1, p.2) hq_mem).2.2.2.2.2.2.2.1
            have hadd : (fun j => μq (g_tot * p.1, p.2) j + 0) = μq (g_tot * p.1, p.2) := funext fun j => add_zero _
            rw [hadd]; exact hw)
        have hrew_AR : (∑ p ∈ PairsOf g_vv, A_R ⟨g_vv, p⟩) =
            ∑ p ∈ PairsOf g_vv, let _ := mΩq (g_tot * p.1, p.2)
              ∫ i, Y₂ ^ (2 * aq (g_tot * p.1, p.2) i) *
                ‖∑ n ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊,
                  bilDiffCoeff χ_R W₁' W₂' B N_dy 0 0 scale p.1 p.2 n * B'q (g_tot * p.1, p.2) i n‖ ^ 2 ∂(μq (g_tot * p.1, p.2) 0) := rfl
        rw [hrew_AR]
        refine hb.trans ?_
        simp only [abs_zero, mul_zero, zero_mul, zero_div, add_zero, one_pow, mul_one, sub_self]
        have hQδ : (Q_g * B * (scale : ℝ)) ^ δ ≤ (9 : ℝ) ^ δ * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
          refine Real.rpow_le_rpow (by positivity) ?_ hδ.le
          have h1 : Q_g ≤ 9 * max 1 S_ref := hQ_hi.trans (mul_le_mul_of_nonneg_left (le_max_right 1 S_ref) (by norm_num))
          calc Q_g * B * (scale : ℝ) ≤ (9 * max 1 S_ref) * B * (scale : ℝ) := by gcongr
            _ = 9 * (max 1 S_ref * B * (scale : ℝ)) := by ring
        have hT12 :
            K_B ^ 2 * ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * (U₀ : ℝ)))) +
              (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) *
                (B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N_dy * Y₂) / Q_g) ≤
            36 * (K_B ^ 2 * T₁_ref + (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) * T₂_ref) := by
          have h1 := (hT1_cmp g_vv hg_vv).trans (by linarith only [hT1ref_nn] : 27 * T₁_ref ≤ 36 * T₁_ref)
          have h2 := hT2_cmp g_vv hg_vv
          have hif_nn : 0 ≤ (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) := by split_ifs <;> positivity
          have ha := mul_le_mul_of_nonneg_left h1 (sq_nonneg K_B)
          have hb' := mul_le_mul_of_nonneg_left h2 hif_nn
          exact kuz_mul36_add ha hb'
        dsimp only [C_Rfac, Q_g] at hQδ hT12 ⊢
        calc Cb * Kχ ^ 2 * Kw ^ 4 * (((g_tot : ℝ) * (U₀ : ℝ) ^ 2) * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
              (K_B ^ 2 * ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * (U₀ : ℝ)))) +
                (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) *
                  (B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N_dy * Y₂) / ((g_tot : ℝ) * (U₀ : ℝ) ^ 2)))
            ≤ Cb * Kχ ^ 2 * Kw ^ 4 * ((9 : ℝ) ^ δ * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ) * (scale : ℝ) ^ 2 *
                (36 * (K_B ^ 2 * T₁_ref + (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) * T₂_ref)) := by
              have hnn : 0 ≤ K_B ^ 2 * ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * (U₀ : ℝ)))) +
                  (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) *
                    (B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N_dy * Y₂) / ((g_tot : ℝ) * (U₀ : ℝ) ^ 2)) := by
                exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (le_min zero_le_one (by positivity))))
                  (mul_nonneg (by split_ifs <;> positivity) (by positivity))
              gcongr
          _ = 36 * (9 : ℝ) ^ δ * Cb * Kχ ^ 2 * Kw ^ 4 * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
                (K_B ^ 2 * T₁_ref + (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) * T₂_ref) :=
              kuz_per_g_rearr Cb Kχ Kw ((9 : ℝ) ^ δ) (((max 1 S_ref) * B * (scale : ℝ)) ^ δ) (scale : ℝ) _
      · push Not at hNle
        have hzero : (∑ p ∈ PairsOf g_vv, A_R ⟨g_vv, p⟩) = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          dsimp only [A_R]; let _ := mΩq (qOf ⟨g_vv, p⟩)
          have h0 : ∀ i, Y₂ ^ (2 * aq (qOf ⟨g_vv, p⟩) i) *
              ‖∑ n ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊, c_R' p n * B'q (qOf ⟨g_vv, p⟩) i n‖ ^ 2 = 0 := fun i => by
            have hs0 : (∑ n ∈ Finset.Icc 1 ⌊2 * N_dy⌋₊, c_R' p n * B'q (qOf ⟨g_vv, p⟩) i n) = 0 :=
              Finset.sum_eq_zero fun n _ => by
                rw [show c_R' p n = 0 from bilDiff_eq_zero_of_large_N0 hBpos hNpos (hP_U0 p hp).2.1 hNle hχR_supp,
                  zero_mul]
            rw [hs0, norm_zero, zero_pow (by decide), mul_zero]
          simp_rw [h0]; simp
        rw [hzero]
        have hif_nn : 0 ≤ (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) := by split_ifs <;> positivity
        have hC_nn : 0 ≤ C_Rfac := by dsimp only [C_Rfac]; positivity
        exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (sq_nonneg _) hT1ref_nn) (mul_nonneg hif_nn hT2ref_nn))
    refine (Finset.sum_le_sum hper_g).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (kuz_sum_const_rearr (Gset.card : ℝ) _ _).le
  -- Combine `hcs_sum`, `hL_sum`, `hR_sum`!
  set L_core : ℝ := (S_ref + (r_eff : ℝ) * M_dy + (r_eff : ℝ) ^ 2 * Y₁) * M_dy
  set R_core : ℝ := (Gset.card : ℝ) * (K_B ^ 2 * T₁_ref + (if (scale : ℝ) ≤ N_dy then K_B else K_B ^ 2) * T₂_ref)
  have hLcore_nn : 0 ≤ L_core := by dsimp only [L_core]; positivity
  have hRcore_nn : 0 ≤ R_core := mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (mul_nonneg (sq_nonneg _) hT1ref_nn) (mul_nonneg (by split_ifs <;> positivity) hT2ref_nn))
  have hsqrt_prod :
      Real.sqrt (∑ x ∈ Gset.sigma PairsOf, A_L x) * Real.sqrt (∑ x ∈ Gset.sigma PairsOf, A_R x) ≤
      Real.sqrt (Cw * C_Rfac) * (K_L * Kχ * Kw ^ 2) *
        ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) * Real.sqrt (L_core * R_core) := by
    have h1 := mul_le_mul (Real.sqrt_le_sqrt hL_sum) (Real.sqrt_le_sqrt hR_sum)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine h1.trans_eq ?_
    rw [← Real.sqrt_mul (by positivity)]
    have hrew' := kuz_mul_sq_rearr Cw C_Rfac K_L Kχ Kw (((max 1 S_ref) * B * (scale : ℝ)) ^ δ) (scale : ℝ)
      (S_ref + (r_eff : ℝ) * M_dy + (r_eff : ℝ) ^ 2 * Y₁) M_dy L_core R_core rfl
    rw [hrew', Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by dsimp only [C_Rfac]; positivity)]
    have hrearr : (K_L * Kχ * Kw ^ 2 * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ)) *
        (Real.sqrt (Cw * C_Rfac) * Real.sqrt (L_core * R_core)) =
        Real.sqrt (Cw * C_Rfac) * (K_L * Kχ * Kw ^ 2) *
          ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) * Real.sqrt (L_core * R_core) := by
      have : ∀ a b c d e : ℝ, a * b * c * (d * e) = d * a * b * c * e := fun a b c d e => by ring
      exact this (K_L * Kχ * Kw ^ 2) (((max 1 S_ref) * B * (scale : ℝ)) ^ δ) (scale : ℝ)
        (Real.sqrt (Cw * C_Rfac)) (Real.sqrt (L_core * R_core))
    exact hrearr
  refine hcs_sum.trans ((mul_le_mul_of_nonneg_left hsqrt_prod hK0_nn).trans ?_)
  dsimp only [K_0, C_j0]
  have hnnA : 0 ≤ C_ker * Real.sqrt (Cw * C_Rfac) := mul_nonneg hCker_pos.le (Real.sqrt_nonneg _)
  have hnnB : 0 ≤ (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * Y_rem ^ (1 / 4 : ℝ) *
      ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) * Real.sqrt (L_core * R_core) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (add_nonneg zero_le_one (abs_nonneg _)) (pow_nonneg (by linarith only [hXpos]) _))
      (Real.rpow_nonneg (by linarith only [hYrem1]) _))
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left 1 _)) (by linarith only [hB1])) (Nat.cast_nonneg _)) _))
      (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  exact kuz_j0_final C_ker ((1 + |ζ|) ^ 4) (1 + |Real.log X_geom|) ((1 + X_geom) ^ 4)
    (Y_rem ^ (1 / 4 : ℝ)) (Real.sqrt (Cw * C_Rfac)) (K_L * Kχ * Kw ^ 2)
    (((max 1 S_ref) * B * (scale : ℝ)) ^ δ) (scale : ℝ) (Real.sqrt (L_core * R_core))
    (C2 ^ 2) (C4 ^ 2) ((1 + |η|) ^ 8) ((1 + |ζ|) ^ 10) ((1 + |ξ|) ^ 8) hnnA hnnB hpoly_le
  -- Step 5: Bound the `j ≥ 1` sum (`hS_j1`) using `ExceptionalSide` (kills `Y₀`!) + `ordinary_bound`!

set_option maxHeartbeats 1200000 in
theorem kuz_j1_core
    {δ : ℝ} (hδ : 0 < δ)
    {Cτ C2 C4 C_ker C_ord C_log : ℝ}
    (hCτ : 0 < Cτ) (hC2 : 0 < C2) (hC4 : 0 < C4) (hCker_pos : 0 < C_ker)
    (hCord_pos : 0 < C_ord) (hClog_pos : 0 < C_log)
    (hCord_eq : C_ord = 2 + 16 * Real.pi / (small * Real.exp (-8)))
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ δ)
    {g_k g_kv r_eff scale : ℕ} {b_eff ε_kuz : ℤ}
    {B ξ V_eff G_lo G_hi M_dy N_dy X_geom K_B η ζ : ℝ}
    {W₁ W₂ : ℝ → ℂ} {Gset : Finset ℕ} {PairsOf : ℕ → Finset (ℕ × ℕ)}
    (hgk : 1 ≤ g_k) (hgkv : 1 ≤ g_kv) (hscale : 1 ≤ scale)
    (hV1 : 1 ≤ V_eff) (hGlo : 0 < G_lo) (hG_le : G_lo ≤ G_hi) (hG_rat : G_hi ≤ (3 / 2 : ℝ) * G_lo)
    (hG_3V : G_hi ≤ 3 * V_eff)
    (hKB : 1 ≤ K_B) (hB1 : 1 ≤ B) (hM1 : 1 ≤ M_dy) (hN1 : 1 ≤ N_dy)
    (hXpos : 0 < X_geom) (hε : |ε_kuz| = 1)
    (hlog2B : 1 + Real.log (2 * B) ≤ C_log * (max 1 (((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi) * B * (scale : ℝ)) ^ δ)
    (hG : ∀ g_vv ∈ Gset, Odd g_vv ∧ 1 ≤ g_vv ∧ G_lo ≤ (g_vv : ℝ) ∧ (g_vv : ℝ) ≤ G_hi)
    (hP : ∀ g_vv ∈ Gset, ∀ p ∈ PairsOf g_vv,
      Odd p.1 ∧ Odd p.2 ∧ p.1.Coprime p.2 ∧
      V_eff ≤ ((g_vv * p.1 : ℕ) : ℝ) ∧ ((g_vv * p.1 : ℕ) : ℝ) ≤ 2 * V_eff ∧
      V_eff ≤ ((g_vv * p.2 : ℕ) : ℝ) ∧ ((g_vv * p.2 : ℕ) : ℝ) ≤ 2 * V_eff)
    (hWL_deriv : ∀ k ≤ 2, ∀ x, ‖iteratedDeriv k (stage2WeightB M_dy (η - ζ / 2)) x‖ ≤
      (C2 * (1 + |η|) ^ 2 * (1 + |ζ|) ^ 2) * M_dy ^ (-(k : ℤ)))
    (hχR_deriv : ∀ k ≤ 2, ∀ t, ‖iteratedDeriv k (fun t => starRingEnd ℂ (stage2WeightUnit (-ζ / 2) t)) t‖ ≤ C2 * (1 + |ζ|) ^ 2)
    (hW₁'_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), starRingEnd ℂ (W₁ x) = 0)
    (hW₁'_deriv : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k (fun x => starRingEnd ℂ (W₁ x)) x‖ ≤ (C4 * (1 + |ξ|) ^ 4) * B ^ (-(k : ℤ)))
    (hW₂'_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), starRingEnd ℂ (W₂ x) = 0)
    (hW₂'_deriv : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k (fun x => starRingEnd ℂ (W₂ x)) x‖ ≤ (C4 * (1 + |ξ|) ^ 4) * B ^ (-(k : ℤ)))
    (Ωq : (ℕ × ℕ) → Type) (mΩq : ∀ q, MeasurableSpace (Ωq q))
    (μq : ∀ q, ℕ → @Measure (Ωq q) (mΩq q))
    (Bq B'q : ∀ q, Ωq q → ℕ → ℂ) (aq : ∀ q, Ωq q → ℝ) (Gq : ∀ q, Ωq q → ℂ)
    (hQ_odd : ∀ q ∈ (Gset.sigma PairsOf).image (fun x => (g_k * g_kv * x.1 * x.2.1, x.2.2)), Odd (q.1 * q.2))
    (hres_spec : ∀ q ∈ (Gset.sigma PairsOf).image (fun x => (g_k * g_kv * x.1 * x.2.1, x.2.2)),
      KuzSpec ε_kuz C_ker ζ X_geom (max 1 (4 * Real.pi / X_geom))
        ((Finset.Icc 1 ⌊2 * M_dy⌋₊).filter fun m => M_dy / 2 ≤ (m : ℝ))
        ((Finset.Icc 1 ⌊2 * N_dy⌋₊).filter fun n => N_dy / 2 ≤ (n : ℝ))
        q (Ωq q) (mΩq q) (μq q) (Bq q) (B'q q) (aq q) (Gq q))
    (hpair_int_j : ∀ q ∈ (Gset.sigma PairsOf).image (fun x => (g_k * g_kv * x.1 * x.2.1, x.2.2)),
      ∀ (A_set D_set : Finset ℕ) (fA fD : ℕ → ℂ) (J_A J_D : ℝ),
        0 < J_A → 0 < J_D →
        (∀ m ∈ A_set, 0 < m ∧ J_A / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * J_A) →
        (∀ n ∈ D_set, 0 < n ∧ J_D / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * J_D) →
        let _ := mΩq q
        ∀ j : ℕ,
          Integrable (paired (Bq q) (B'q q) A_set D_set fA fD 0 0 0 (Gq q)) (μq q j) ∧
          (∫ i, ‖paired (Bq q) (B'q q) A_set D_set fA fD 0 0 0 (Gq q) i‖ ∂(μq q j)) ≤
            (C_ker * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * Real.sqrt (max 1 (4 * Real.pi / X_geom)) *
              priceConstant *
              Real.sqrt (ordinary (q.1 * q.2) J_A A_set fA) *
              Real.sqrt (ordinary (q.1 * q.2) J_D D_set fD)) * (1 / 2 : ℝ) ^ j)
    (hg_params : ∀ g_vv ∈ Gset,
      let U₀ : ℕ := max 1 ⌊V_eff / (g_vv : ℝ)⌋₊
      let g_tot : ℕ := g_k * g_kv * g_vv
      let Q_g : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
      let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
      let Q_min : ℝ := max 1 (S_ref / 4)
      let U_ref : ℝ := max 1 (V_eff / G_hi)
      (U_ref / 3 ≤ (U₀ : ℝ) ∧ (U₀ : ℝ) ≤ 3 * U_ref) ∧
      (Q_min ≤ Q_g ∧ Q_g ≤ 9 * S_ref) ∧
      B ≤ K_B * (U₀ : ℝ) ∧
      (∀ p ∈ PairsOf g_vv, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2))
    (hT1_cmp : ∀ g_vv ∈ Gset,
      let U₀ : ℕ := max 1 ⌊V_eff / (g_vv : ℝ)⌋₊
      let U_ref : ℝ := max 1 (V_eff / G_hi)
      let T₁_ref : ℝ := U_ref ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * U_ref))
      (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * (U₀ : ℝ))) ≤ 27 * T₁_ref) :
    let qOf : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun x => (g_k * g_kv * x.1 * x.2.1, x.2.2)
    let S_ref : ℝ := ((g_k * g_kv : ℕ) : ℝ) * V_eff ^ 2 / G_hi
    let Q_min : ℝ := max 1 (S_ref / 4)
    let U_ref : ℝ := max 1 (V_eff / G_hi)
    let Y₀ : ℝ := max 1 (4 * Real.pi / X_geom)
    let Y₁ : ℝ := min Q_min Y₀
    let Y₂ : ℝ := min Q_min (Y₀ ^ 2 / Y₁)
    let Y_rem : ℝ := max 1 (Y₀ ^ 2 / (Y₁ * Y₂))
    let T₁_ref : ℝ := U_ref ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * U_ref))
    let S_L : Finset ℕ := (Finset.Icc 1 ⌊2 * M_dy⌋₊).filter fun m => M_dy / 2 ≤ (m : ℝ)
    let S_R : Finset ℕ := (Finset.Icc 1 ⌊2 * N_dy⌋₊).filter fun n => N_dy / 2 ≤ (n : ℝ)
    let W_L : ℝ → ℂ := stage2WeightB M_dy (η - ζ / 2)
    let c_L : ℕ → ℂ := fun m => W_L (m : ℝ) * crossCuspExp (((b_eff : ℝ) * (m : ℝ)) / (r_eff : ℝ))
    let χ_R : ℝ → ℂ := fun t => starRingEnd ℂ (stage2WeightUnit (-ζ / 2) t)
    let W₁' : ℝ → ℂ := fun x => starRingEnd ℂ (W₁ x)
    let W₂' : ℝ → ℂ := fun x => starRingEnd ℂ (W₂ x)
    let c_R' : (ℕ × ℕ) → ℕ → ℂ := fun p n => bilDiffCoeff χ_R W₁' W₂' B N_dy 0 0 scale p.1 p.2 n
    let C_L1 : ℝ := Cτ * (12 : ℝ) ^ δ * (96 * 4 * C_ord * 36)
    let C_R1 : ℝ := 4 * C_ord * 18 * 432 * C_log * 27
    let C_j1 : ℝ := 2 * C_ker * priceConstant * Real.sqrt (C_L1 * C_R1) * C2 ^ 2 * C4 ^ 2
    (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, let q := qOf ⟨g_vv, p⟩; let _ := mΩq q
      ∑' j : ℕ, ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q (j + 1))‖) ≤
    C_j1 * (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (1 + |ξ|) ^ 8 *
      (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 * (Y_rem ^ (1 / 4 : ℝ)) *
      ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) *
      Real.sqrt ((S_ref + M_dy) * M_dy *
        ((Gset.card : ℝ) * (1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref)) := by
  intro qOf S_ref Q_min U_ref Y₀ Y₁ Y₂ Y_rem T₁_ref S_L S_R W_L c_L χ_R W₁' W₂' c_R' C_L1 C_R1 C_j1
  let Qset : Finset (ℕ × ℕ) := (Gset.sigma PairsOf).image qOf
  have hPC : 0 < priceConstant := priceConstant_pos
  have hsm : 0 < small := small_pos
  set K_L : ℝ := C2 * (1 + |η|) ^ 2 * (1 + |ζ|) ^ 2
  set Kχ : ℝ := C2 * (1 + |ζ|) ^ 2
  set Kw : ℝ := C4 * (1 + |ξ|) ^ 4
  have hBpos : 0 < B := by linarith only [hB1]
  have hMpos : 0 < M_dy := by linarith only [hM1]
  have hNpos : 0 < N_dy := by linarith only [hN1]
  have hGhi_pos : 0 < G_hi := lt_of_lt_of_le hGlo hG_le
  have hSref_pos : 0 < S_ref := by dsimp only [S_ref]; positivity
  have hYrem1 : 1 ≤ Y_rem := le_max_left 1 _
  have hKL_pos : 0 < K_L := by dsimp only [K_L]; positivity
  have hKχ_pos : 0 < Kχ := by dsimp only [Kχ]; positivity
  have hKw_pos : 0 < Kw := by dsimp only [Kw]; positivity
  have hSL_pos : ∀ m ∈ S_L, 0 < m := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hSR_pos : ∀ n ∈ S_R, 0 < n := fun n hn => (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hSL_band : ∀ m ∈ S_L, M_dy / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M_dy := fun m hm =>
    ⟨(Finset.mem_filter.mp hm).2, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩
  have hSR_band : ∀ n ∈ S_R, N_dy / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N_dy := fun n hn =>
    ⟨(Finset.mem_filter.mp hn).2, (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩
  have hT1ref_nn : 0 ≤ T₁_ref := mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  have hSref_le_M : max 1 S_ref ≤ max 1 S_ref * B * (scale : ℝ) := by
    calc max 1 S_ref = max 1 S_ref * 1 * 1 := by ring
      _ ≤ max 1 S_ref * B * (scale : ℝ) := by gcongr; exact_mod_cast hscale
  have hpoly_le : (1 + |ζ|) ^ 4 * (K_L * Kχ * Kw ^ 2) ≤
      C2 ^ 2 * C4 ^ 2 * (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (1 + |ξ|) ^ 8 := by
    have hη1 : 1 ≤ 1 + |η| := by linarith only [abs_nonneg η]
    have hζ1 : 1 ≤ 1 + |ζ| := by linarith only [abs_nonneg ζ]
    have hηp : (1 + |η|) ^ 2 ≤ (1 + |η|) ^ 8 := pow_le_pow_right₀ hη1 (by decide)
    have hζp : (1 + |ζ|) ^ 8 ≤ (1 + |ζ|) ^ 10 := pow_le_pow_right₀ hζ1 (by decide)
    dsimp only [K_L, Kχ, Kw]
    calc (1 + |ζ|) ^ 4 * (C2 * (1 + |η|) ^ 2 * (1 + |ζ|) ^ 2 * (C2 * (1 + |ζ|) ^ 2) * (C4 * (1 + |ξ|) ^ 4) ^ 2)
        = C2 ^ 2 * C4 ^ 2 * (1 + |η|) ^ 2 * (1 + |ζ|) ^ 8 * (1 + |ξ|) ^ 8 := by ring
      _ ≤ C2 ^ 2 * C4 ^ 2 * (1 + |η|) ^ 8 * (1 + |ζ|) ^ 10 * (1 + |ξ|) ^ 8 := by gcongr
  have hord_le : ∀ (N : ℕ) (J : ℝ) (S : Finset ℕ) (f : ℕ → ℂ),
      S_ref ≤ (N : ℝ) → 0 < J →
      ordinary N J S f ≤ 18 * C_ord * (1 + J / S_ref) * coeffSq S f := by
    intro N J S f hN hJ
    unfold ordinary lowHeight
    have hlow : 4 / ((N : ℝ) * (small * Real.exp (-8) / (4 * Real.pi * J))) =
        (16 * Real.pi / (small * Real.exp (-8))) * (J / (N : ℝ)) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hSref_pos hN
      field_simp [hNpos.ne', hsm.ne', (Real.exp_pos (-8)).ne', Real.pi_pos.ne', hJ.ne']; ring
    rw [hlow]
    have hJN : J / (N : ℝ) ≤ J / S_ref := div_le_div_of_nonneg_left hJ.le hSref_pos hN
    have hfac : 2 + 16 * Real.pi / (small * Real.exp (-8)) * (J / (N : ℝ)) ≤ C_ord * (1 + J / S_ref) := by
      have hC_ge : 16 * Real.pi / (small * Real.exp (-8)) ≤ C_ord := by rw [hCord_eq]; linarith only []
      have h2_le : 2 ≤ C_ord := by rw [hCord_eq]; linarith only [show (0 : ℝ) ≤ 16 * Real.pi / (small * Real.exp (-8)) by positivity]
      calc 2 + 16 * Real.pi / (small * Real.exp (-8)) * (J / (N : ℝ))
          ≤ C_ord * 1 + C_ord * (J / S_ref) := by
            refine add_le_add (by linarith only [h2_le]) ?_
            exact mul_le_mul hC_ge hJN (by positivity) hCord_pos.le
        _ = C_ord * (1 + J / S_ref) := by ring
    exact (mul_le_mul_of_nonneg_right hfac (mul_nonneg (by norm_num) (coeffSq_nonneg S f))).trans_eq (by ring)
  have hQ_s_lo : ∀ q ∈ Qset, S_ref ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hg_m, hp_m⟩ := Finset.mem_sigma.mp hx
    have hgp := hG x.1 hg_m
    have hpp := hP x.1 hg_m x.2 hp_m
    have hgx_pos : (0 : ℝ) < (x.1 : ℝ) := Nat.cast_pos.mpr hgp.2.1
    dsimp only [qOf, S_ref]
    have hrew : ((g_k * g_kv * x.1 * x.2.1 * x.2.2 : ℕ) : ℝ) =
        ((g_k * g_kv : ℕ) : ℝ) * (((x.1 * x.2.1 : ℕ) : ℝ) * ((x.1 * x.2.2 : ℕ) : ℝ)) / (x.1 : ℝ) := by
      push_cast; field_simp [hgx_pos.ne']
    rw [hrew]
    have hnum : V_eff ^ 2 ≤ ((x.1 * x.2.1 : ℕ) : ℝ) * ((x.1 * x.2.2 : ℕ) : ℝ) := by
      rw [sq]; exact mul_le_mul hpp.2.2.2.1 hpp.2.2.2.2.2.1 (by positivity) (by positivity)
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) hgx_pos hgp.2.2.2
  set K_1 : ℝ := C_ker * (1 + |ζ|) ^ 4 * (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4
  have hK1_nn : 0 ≤ K_1 := by dsimp only [K_1]; positivity
  have hper_x : ∀ x ∈ Gset.sigma PairsOf,
      let q := qOf x; let _ := mΩq q
      (∑' j : ℕ, ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' x.2) 0 0 0 (Gq q) i ∂(μq q (j + 1))‖) ≤
        (2 * K_1 * priceConstant) *
          (Real.sqrt (ordinary (q.1 * q.2) M_dy S_L c_L) *
           Real.sqrt (ordinary (q.1 * q.2) N_dy S_R (c_R' x.2))) := by
    intro x hx q _
    have hq_mem : q ∈ Qset := Finset.mem_image_of_mem qOf hx
    obtain ⟨_, ha_nn, _, hG_bd, hS1, hS2, _, _, hE1, _⟩ := hres_spec q hq_mem
    let : NeZero (q.1 * q.2) := ⟨(hQ_odd q hq_mem).pos.ne'⟩
    have hper_j : ∀ j : ℕ,
        ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' x.2) 0 0 0 (Gq q) i ∂(μq q (j + 1))‖ ≤
          (K_1 * priceConstant *
            Real.sqrt (ordinary (q.1 * q.2) M_dy S_L c_L) *
            Real.sqrt (ordinary (q.1 * q.2) N_dy S_R (c_R' x.2))) * (1 / 2 : ℝ) ^ (j + 1) := by
      intro j
      have hhint_p := (hpair_int_j q hq_mem S_L S_R c_L (c_R' x.2) M_dy N_dy hMpos hNpos
        (fun m hm => ⟨hSL_pos m hm, hSL_band m hm⟩) (fun n hn => ⟨hSR_pos n hn, hSR_band n hn⟩) (j + 1)).1
      have hL_bd := hS1.apply (by norm_num : |(1 : ℤ)| = 1) (ordinary_nn _ hMpos S_L c_L) hSL_pos
        (ordinary_bound (q.1 * q.2) (2 ^ (2 * (j + 1))) hMpos hSL_band c_L)
      have hR_bd := hS2.apply hε (ordinary_nn _ hNpos S_R (c_R' x.2)) hSR_pos
        (ordinary_bound (q.1 * q.2) (2 ^ (2 * (j + 1))) hNpos hSR_band (c_R' x.2))
      have hL_sq : Integrable (fun i => ‖packet (Bq q) S_L c_L 0 i‖ ^ 2) (μq q (j + 1)) :=
        (memLp_two_iff_integrable_sq_norm hL_bd.1.aestronglyMeasurable).mp hL_bd.1
      have hR_sq : Integrable (fun i => ‖packet (B'q q) S_R (c_R' x.2) 0 i‖ ^ 2) (μq q (j + 1)) :=
        (memLp_two_iff_integrable_sq_norm hR_bd.1.aestronglyMeasurable).mp hR_bd.1
      have hcs := integral_mul_le_sqrt_mul_sqrt
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        hL_bd.1.aestronglyMeasurable.norm hR_bd.1.aestronglyMeasurable.norm hL_sq hR_sq
      have hae_exc := ae_exc_packet_zero_of_j_ge_one hE1 (Nat.succ_pos j) S_L hSL_pos c_L
      have hpt : ∀ᵐ i ∂(μq q (j + 1)),
          ‖paired (Bq q) (B'q q) S_L S_R c_L (c_R' x.2) 0 0 0 (Gq q) i‖ ≤
            (K_1 / ((2 : ℝ) ^ (j + 1)) ^ 7) *
              (‖packet (Bq q) S_L c_L 0 i‖ * ‖packet (B'q q) S_R (c_R' x.2) 0 i‖) := by
        filter_upwards [hG_bd (j + 1), ha_nn (j + 1), hae_exc] with i hGi hai_nn hexc
        have heq : paired (Bq q) (B'q q) S_L S_R c_L (c_R' x.2) 0 0 0 (Gq q) i =
            Gq q i * (packet (Bq q) S_L c_L 0 i * star (packet (B'q q) S_R (c_R' x.2) 0 i)) := by
          unfold paired; simp
        rw [heq, norm_mul, norm_mul, norm_star]
        rcases lt_or_eq_of_le hai_nn with hpos | hzero
        · rw [hexc hpos, norm_zero, zero_mul, mul_zero, mul_zero]
        · rw [← hzero, mul_zero, Real.rpow_zero, mul_one] at hGi
          exact mul_le_mul_of_nonneg_right hGi (by positivity)
      refine (norm_integral_le_integral_norm _).trans ?_
      have h1 := (integral_mono_ae hhint_p.norm (hcs.1.const_mul _) hpt).trans_eq (integral_const_mul _ _)
      refine (h1.trans (mul_le_mul_of_nonneg_left hcs.2 (by positivity))).trans ?_
      have h3 := Real.sqrt_le_sqrt hL_bd.2
      have h4 := Real.sqrt_le_sqrt hR_bd.2
      have hpow6 : ((2 : ℝ) ^ (2 * (j + 1))) ^ 3 = (((2 : ℝ) ^ (j + 1)) ^ 3) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      have hprod_sqrt :
          Real.sqrt (priceConstant * ((2 : ℝ) ^ (2 * (j + 1))) ^ 3 * ordinary (q.1 * q.2) M_dy S_L c_L) *
          Real.sqrt (priceConstant * ((2 : ℝ) ^ (2 * (j + 1))) ^ 3 * ordinary (q.1 * q.2) N_dy S_R (c_R' x.2)) =
          priceConstant * ((2 : ℝ) ^ (j + 1)) ^ 6 *
            Real.sqrt (ordinary (q.1 * q.2) M_dy S_L c_L) *
            Real.sqrt (ordinary (q.1 * q.2) N_dy S_R (c_R' x.2)) := by
        have hordL := ordinary_nn (q.1 * q.2) hMpos S_L c_L
        have hordR := ordinary_nn (q.1 * q.2) hNpos S_R (c_R' x.2)
        rw [hpow6, Real.sqrt_mul (by positivity) (ordinary _ _ S_L _),
          Real.sqrt_mul (by positivity) (ordinary _ _ S_R _),
          Real.sqrt_mul hPC.le, Real.sqrt_sq (by positivity)]
        have hpsq : Real.sqrt priceConstant * Real.sqrt priceConstant = priceConstant := Real.mul_self_sqrt hPC.le
        have h26 : ((2 : ℝ) ^ (j + 1)) ^ 3 * ((2 : ℝ) ^ (j + 1)) ^ 3 = ((2 : ℝ) ^ (j + 1)) ^ 6 := by ring
        linear_combination
          (Real.sqrt (ordinary (q.1 * q.2) M_dy S_L c_L) *
            Real.sqrt (ordinary (q.1 * q.2) N_dy S_R (c_R' x.2)) * ((2 : ℝ) ^ (j + 1)) ^ 6) * hpsq +
          (Real.sqrt priceConstant * Real.sqrt priceConstant *
            Real.sqrt (ordinary (q.1 * q.2) M_dy S_L c_L) *
            Real.sqrt (ordinary (q.1 * q.2) N_dy S_R (c_R' x.2))) * h26
      refine (mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)).trans ?_
      rw [hprod_sqrt]
      have hdiv2 : ((2 : ℝ) ^ (j + 1)) ^ 6 / ((2 : ℝ) ^ (j + 1)) ^ 7 = (1 / 2 : ℝ) ^ (j + 1) := by
        rw [one_div, inv_pow]; field_simp [(by positivity : ((2 : ℝ) ^ (j + 1)) ≠ 0)]
      have hrew : K_1 / ((2 : ℝ) ^ (j + 1)) ^ 7 * (priceConstant * ((2 : ℝ) ^ (j + 1)) ^ 6 *
            Real.sqrt (ordinary (q.1 * q.2) M_dy S_L c_L) *
            Real.sqrt (ordinary (q.1 * q.2) N_dy S_R (c_R' x.2))) =
          (K_1 * priceConstant * Real.sqrt (ordinary (q.1 * q.2) M_dy S_L c_L) *
            Real.sqrt (ordinary (q.1 * q.2) N_dy S_R (c_R' x.2))) *
          (((2 : ℝ) ^ (j + 1)) ^ 6 / ((2 : ℝ) ^ (j + 1)) ^ 7) := by ring
      rw [hrew, hdiv2]
    have hsumm_rhs : Summable fun j : ℕ =>
        (K_1 * priceConstant * Real.sqrt (ordinary (q.1 * q.2) M_dy S_L c_L) *
          Real.sqrt (ordinary (q.1 * q.2) N_dy S_R (c_R' x.2))) * (1 / 2 : ℝ) ^ (j + 1) :=
      ((hasSum_geometric_two.summable.comp_injective Nat.succ_injective).mul_left _)
    have hsumm_lhs : Summable fun j : ℕ =>
        ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' x.2) 0 0 0 (Gq q) i ∂(μq q (j + 1))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hper_j hsumm_rhs
    refine (hsumm_lhs.tsum_le_tsum hper_j hsumm_rhs).trans ?_
    rw [tsum_mul_left]
    have hgeo : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) ≤ 2 := by
      have h1 : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) = (1 / 2 : ℝ) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := by
        simp_rw [pow_succ', tsum_mul_left]
      rw [h1, hasSum_geometric_two.tsum_eq]; norm_num
    have hfac_nn : 0 ≤ K_1 * priceConstant * Real.sqrt (ordinary (q.1 * q.2) M_dy S_L c_L) *
        Real.sqrt (ordinary (q.1 * q.2) N_dy S_R (c_R' x.2)) := by positivity
    exact (mul_le_mul_of_nonneg_left hgeo hfac_nn).trans_eq (by ring)
  have hcs_sum :
      (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, let q := qOf ⟨g_vv, p⟩; let _ := mΩq q
        ∑' j : ℕ, ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q (j + 1))‖) ≤
      (2 * K_1 * priceConstant) *
        (Real.sqrt (∑ x ∈ Gset.sigma PairsOf, ordinary ((qOf x).1 * (qOf x).2) M_dy S_L c_L) *
         Real.sqrt (∑ x ∈ Gset.sigma PairsOf, ordinary ((qOf x).1 * (qOf x).2) N_dy S_R (c_R' x.2))) := by
    have hsig_eq :
        (∑ g_vv ∈ Gset, ∑ p ∈ PairsOf g_vv, let q := qOf ⟨g_vv, p⟩; let _ := mΩq q
          ∑' j : ℕ, ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' p) 0 0 0 (Gq q) i ∂(μq q (j + 1))‖) =
        ∑ x ∈ Gset.sigma PairsOf, let q := qOf x; let _ := mΩq q
          ∑' j : ℕ, ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' x.2) 0 0 0 (Gq q) i ∂(μq q (j + 1))‖ :=
      (Finset.sum_sigma Gset PairsOf (fun x => let q := qOf x; let _ := mΩq q
        ∑' j : ℕ, ‖∫ i, paired (Bq q) (B'q q) S_L S_R c_L (c_R' x.2) 0 0 0 (Gq q) i ∂(μq q (j + 1))‖)).symm
    rw [hsig_eq]
    refine (Finset.sum_le_sum hper_x).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (finset_sum_sqrt_mul_sqrt_le _
      (fun x _ => ordinary_nn _ hMpos _ _) (fun x _ => ordinary_nn _ hNpos _ _)) (by positivity)
  -- Left `ordinary` sum (grouped over `Qset` with divisor multiplicity `≤ Cτ * (12 * max 1 S_ref)^δ`):
  have hL1_sum : (∑ x ∈ Gset.sigma PairsOf, ordinary ((qOf x).1 * (qOf x).2) M_dy S_L c_L) ≤
      C_L1 * K_L ^ 2 * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (S_ref + M_dy) * M_dy := by
    have hcoeff_L : coeffSq S_L c_L ≤ 2 * M_dy * K_L ^ 2 := by
      unfold coeffSq
      have hterm : ∀ m ∈ S_L, ‖c_L m‖ ^ 2 ≤ K_L ^ 2 := fun m _ => by
        have h1 : ‖c_L m‖ ≤ K_L := by
          dsimp only [c_L]; rw [norm_mul, crossCuspExp_norm, mul_one]
          simpa [iteratedDeriv_zero] using hWL_deriv 0 (by decide) (m : ℝ)
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (S_L.card : ℝ) ≤ 2 * M_dy := by
        have hsub : S_L ⊆ Finset.Icc 1 ⌊2 * M_dy⌋₊ := Finset.filter_subset _ _
        calc (S_L.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * M_dy⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ = (⌊2 * M_dy⌋₊ : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
          _ ≤ 2 * M_dy := Nat.floor_le (by positivity)
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    -- Bounds on `Qset` cardinality and fiber multiplicity:
    set V₀ : ℕ := max 1 ⌊V_eff⌋₊
    set R₁ : ℕ := g_k * g_kv * V₀
    set U₀_lo : ℕ := max 1 ⌊V_eff / G_hi⌋₊
    have hV₀_pos : 1 ≤ V₀ := le_max_left 1 _
    have hR₁_pos : 1 ≤ R₁ := Nat.mul_pos (Nat.mul_pos hgk hgkv) hV₀_pos
    have hU₀_pos : 1 ≤ U₀_lo := le_max_left 1 _
    have hV₀_le : (V₀ : ℝ) ≤ V_eff := by
      dsimp only [V₀]; rcases le_total 1 ⌊V_eff⌋₊ with h | h
      · rw [max_eq_right h]; exact Nat.floor_le (by positivity)
      · rw [max_eq_left h]; exact_mod_cast hV1
    have hV_le_2V₀ : V_eff ≤ 2 * (V₀ : ℝ) := by
      have h1 : V_eff < (⌊V_eff⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one V_eff
      have hfl1 : (1 : ℝ) ≤ (⌊V_eff⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor (by exact_mod_cast hV1))
      have hle : (⌊V_eff⌋₊ : ℝ) ≤ (V₀ : ℝ) := by exact_mod_cast le_max_right 1 ⌊V_eff⌋₊
      linarith only [h1, hfl1, hle]
    have hU₀_ge : V_eff / G_hi / 2 ≤ (U₀_lo : ℝ) := by
      by_cases h1 : 1 ≤ V_eff / G_hi
      · have hfl : V_eff / G_hi < (⌊V_eff / G_hi⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hfl1 : (1 : ℝ) ≤ (⌊V_eff / G_hi⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by exact_mod_cast h1)
        have hle : (⌊V_eff / G_hi⌋₊ : ℝ) ≤ (U₀_lo : ℝ) := by exact_mod_cast le_max_right 1 _
        linarith only [hfl, hfl1, hle]
      · push Not at h1
        have hge1 : (1 : ℝ) ≤ (U₀_lo : ℝ) := by exact_mod_cast hU₀_pos
        linarith only [h1, hge1]
    have hU₀_le : (U₀_lo : ℝ) ≤ 3 * (V_eff / G_hi) := by
      have hthird : (1 / 3 : ℝ) ≤ V_eff / G_hi := (le_div_iff₀ hGhi_pos).mpr (by linarith only [hG_3V])
      dsimp only [U₀_lo]
      rcases le_total 1 ⌊V_eff / G_hi⌋₊ with h | h
      · rw [max_eq_right h]; exact (Nat.floor_le (div_nonneg (by linarith only [hV1]) hGhi_pos.le)).trans (by linarith only [hthird])
      · rw [max_eq_left h]; push_cast; linarith only [hthird]
    have hQ0_le : ((R₁ : ℕ) : ℝ) * (U₀_lo : ℝ) ≤ 3 * S_ref := by
      dsimp only [R₁, S_ref]; rw [Nat.cast_mul, Nat.cast_mul]
      calc (g_k : ℝ) * (g_kv : ℝ) * (V₀ : ℝ) * (U₀_lo : ℝ)
          ≤ (g_k : ℝ) * (g_kv : ℝ) * V_eff * (3 * (V_eff / G_hi)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hV₀_le (by positivity)) hU₀_le (Nat.cast_nonneg _) (by positivity)
        _ = 3 * ((g_k : ℝ) * (g_kv : ℝ) * V_eff ^ 2 / G_hi) := by ring
    have hQbox : ∀ q ∈ Qset, 1 ≤ q.1 ∧ q.1 ≤ 4 * R₁ ∧ 1 ≤ q.2 ∧ q.2 ≤ 8 * U₀_lo := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hg_m, hp_m⟩ := Finset.mem_sigma.mp hx
      have hgp := hG x.1 hg_m; have hpp := hP x.1 hg_m x.2 hp_m
      dsimp only [qOf]
      refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hgk hgkv) hgp.2.1) hpp.1.pos, ?_, hpp.2.1.pos, ?_⟩
      · have hv1 : x.1 * x.2.1 ≤ 4 * V₀ := by exact_mod_cast hpp.2.2.2.2.1.trans (by push_cast; linarith only [hV_le_2V₀] : 2 * V_eff ≤ ((4 * V₀ : ℕ) : ℝ))
        calc g_k * g_kv * x.1 * x.2.1 = g_k * g_kv * (x.1 * x.2.1) := by ring
          _ ≤ g_k * g_kv * (4 * V₀) := Nat.mul_le_mul_left _ hv1
          _ = 4 * R₁ := by dsimp only [R₁]; ring
      · have hp2_le : (x.2.2 : ℝ) ≤ 3 * (V_eff / G_hi) := by
          have h1 : (x.1 : ℝ) * (x.2.2 : ℝ) ≤ 2 * V_eff := by exact_mod_cast hpp.2.2.2.2.2.2
          have h2 : G_lo * (x.2.2 : ℝ) ≤ 2 * V_eff :=
            (mul_le_mul_of_nonneg_right hgp.2.2.1 (Nat.cast_nonneg _)).trans h1
          have h3 : (x.2.2 : ℝ) ≤ 2 * V_eff / G_lo := (le_div_iff₀ hGlo).mpr (by linarith only [h2])
          refine h3.trans ?_
          rw [show 3 * (V_eff / G_hi) = (3 * V_eff) / G_hi by ring, div_le_div_iff₀ hGlo hGhi_pos]
          nlinarith only [hG_rat, hV1]
        exact_mod_cast (hp2_le.trans (by linarith only [hU₀_ge, hV1, hGhi_pos, div_nonneg (by linarith only [hV1] : (0 : ℝ) ≤ V_eff) hGhi_pos.le]) : (x.2.2 : ℝ) ≤ 8 * (U₀_lo : ℝ))
    have hQcard : (Qset.card : ℝ) ≤ 96 * S_ref := by
      have hsub : Qset ⊆ (Finset.Icc 1 (4 * R₁)) ×ˢ (Finset.Icc 1 (8 * U₀_lo)) := fun q hq => by
        have hb := hQbox q hq
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩, Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩
      calc (Qset.card : ℝ) ≤ (((Finset.Icc 1 (4 * R₁)) ×ˢ (Finset.Icc 1 (8 * U₀_lo))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = (4 * (R₁ : ℝ)) * (8 * (U₀_lo : ℝ)) := by
            rw [Finset.card_product, Nat.cast_mul, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]
            push_cast; ring
        _ = 32 * ((R₁ : ℝ) * (U₀_lo : ℝ)) := by ring
        _ ≤ 32 * (3 * S_ref) := by linarith only [hQ0_le]
        _ = 96 * S_ref := by ring
    have hmult : ∀ q ∈ Qset,
        (((Gset.sigma PairsOf).filter (fun x => qOf x = q)).card : ℝ) ≤
          Cτ * (12 : ℝ) ^ δ * (max 1 S_ref) ^ δ := by
      intro q hq
      have hqb := hQbox q hq
      have hcard_le : ((Gset.sigma PairsOf).filter (fun x => qOf x = q)).card ≤ q.1.divisors.card := by
        refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
        · intro x hx
          have hf := Finset.mem_filter.mp hx
          have hEq1 : g_k * g_kv * x.1 * x.2.1 = q.1 := congrArg Prod.fst hf.2
          refine Nat.mem_divisors.mpr ⟨⟨g_k * g_kv * x.2.1, by rw [← hEq1]; ring⟩, by omega⟩
        · intro x hx y hy hEqg
          have hfx := Finset.mem_filter.mp hx; have hfy := Finset.mem_filter.mp hy
          have hgx := (hG x.1 (Finset.mem_sigma.mp hfx.1).1).2.1
          have hx1 : g_k * g_kv * x.1 * x.2.1 = q.1 := congrArg Prod.fst hfx.2
          have hy1 : g_k * g_kv * y.1 * y.2.1 = q.1 := congrArg Prod.fst hfy.2
          have hx2 : x.2.2 = q.2 := by simpa [qOf] using congrArg Prod.snd hfx.2
          have hy2 : y.2.2 = q.2 := by simpa [qOf] using congrArg Prod.snd hfy.2
          rcases x with ⟨g1, ⟨a1, b1⟩⟩; rcases y with ⟨g2, ⟨a2, b2⟩⟩
          dsimp only at hEqg hx1 hy1 hx2 hy2 hgx; subst hEqg
          have ha_eq : a1 = a2 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hgk hgkv) hgx) (hx1.trans hy1.symm)
          rw [ha_eq, hx2, hy2]
      have hq1_le : (q.1 : ℝ) ≤ 12 * max 1 S_ref := by
        have h1 : (q.1 : ℝ) ≤ 4 * (R₁ : ℝ) := by exact_mod_cast hqb.2.1
        have h2 : (R₁ : ℝ) ≤ (R₁ : ℝ) * (U₀_lo : ℝ) := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hU₀_pos)
        calc (q.1 : ℝ) ≤ 4 * ((R₁ : ℝ) * (U₀_lo : ℝ)) := by linarith only [h1, h2]
          _ ≤ 4 * (3 * S_ref) := by linarith only [hQ0_le]
          _ ≤ 12 * max 1 S_ref := by linarith only [le_max_right (1 : ℝ) S_ref]
      refine (by exact_mod_cast hcard_le : (((Gset.sigma PairsOf).filter (fun x => qOf x = q)).card : ℝ) ≤
          (q.1.divisors.card : ℝ)).trans ((hτ q.1 hqb.1).trans ?_)
      have hrp : (q.1 : ℝ) ^ δ ≤ (12 : ℝ) ^ δ * (max 1 S_ref) ^ δ := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hq1_le hδ.le
      exact (mul_le_mul_of_nonneg_left hrp hCτ.le).trans_eq (by ring)
    rw [← Finset.sum_fiberwise_of_maps_to (g := qOf) (t := Qset) (fun x hx => Finset.mem_image_of_mem qOf hx)]
    have hper_q : ∀ q ∈ Qset,
        (∑ x ∈ (Gset.sigma PairsOf).filter (fun x => qOf x = q), ordinary ((qOf x).1 * (qOf x).2) M_dy S_L c_L) ≤
          (Cτ * (12 : ℝ) ^ δ * (max 1 S_ref) ^ δ) * (36 * C_ord * (1 + M_dy / S_ref) * M_dy * K_L ^ 2) := by
      intro q hq
      have hconst : (∑ x ∈ (Gset.sigma PairsOf).filter (fun x => qOf x = q),
          ordinary ((qOf x).1 * (qOf x).2) M_dy S_L c_L) =
          (((Gset.sigma PairsOf).filter (fun x => qOf x = q)).card : ℝ) * ordinary (q.1 * q.2) M_dy S_L c_L := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      have ho : ordinary (q.1 * q.2) M_dy S_L c_L ≤ 36 * C_ord * (1 + M_dy / S_ref) * M_dy * K_L ^ 2 :=
        (hord_le (q.1 * q.2) M_dy S_L c_L (hQ_s_lo q hq) hMpos).trans
          ((mul_le_mul_of_nonneg_left hcoeff_L (by positivity)).trans_eq (by ring))
      exact mul_le_mul (hmult q hq) ho (ordinary_nn _ hMpos _ _) (by positivity)
    refine (Finset.sum_le_sum hper_q).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hS_mul : S_ref * (1 + M_dy / S_ref) = S_ref + M_dy := by field_simp [hSref_pos.ne']
    have hrp : (max 1 S_ref) ^ δ ≤ ((max 1 S_ref) * B * (scale : ℝ)) ^ δ :=
      Real.rpow_le_rpow (by positivity) hSref_le_M hδ.le
    dsimp only [C_L1]
    have hC_nn : 0 ≤ Cτ * (12 : ℝ) ^ δ * (96 * C_ord * 36) * K_L ^ 2 *
        ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (S_ref * (1 + M_dy / S_ref)) * M_dy := by positivity
    calc (Qset.card : ℝ) * ((Cτ * (12 : ℝ) ^ δ * (max 1 S_ref) ^ δ) * (36 * C_ord * (1 + M_dy / S_ref) * M_dy * K_L ^ 2))
        ≤ (96 * S_ref) * ((Cτ * (12 : ℝ) ^ δ * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ) *
            (36 * C_ord * (1 + M_dy / S_ref) * M_dy * K_L ^ 2)) :=
          mul_le_mul hQcard (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp (by positivity)) (by positivity))
            (by positivity) (by positivity)
      _ = 1 * (Cτ * (12 : ℝ) ^ δ * (96 * C_ord * 36) * K_L ^ 2 *
            ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (S_ref * (1 + M_dy / S_ref)) * M_dy) :=
          kuz_L1_rearr1 S_ref Cτ ((12 : ℝ) ^ δ) (((max 1 S_ref) * B * (scale : ℝ)) ^ δ) C_ord M_dy K_L (1 + M_dy / S_ref)
      _ ≤ 4 * (Cτ * (12 : ℝ) ^ δ * (96 * C_ord * 36) * K_L ^ 2 *
            ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (S_ref * (1 + M_dy / S_ref)) * M_dy) :=
          mul_le_mul_of_nonneg_right (by norm_num) hC_nn
      _ = _ := by
          rw [hS_mul]
          exact kuz_L1_rearr2 Cτ ((12 : ℝ) ^ δ) C_ord K_L (((max 1 S_ref) * B * (scale : ℝ)) ^ δ) (S_ref + M_dy) M_dy
  -- Right `ordinary` sum via `bilDiff_diag_pairs_kb_scale_all` per `g_vv ∈ Gset`:
  have hR1_sum : (∑ x ∈ Gset.sigma PairsOf, ordinary ((qOf x).1 * (qOf x).2) N_dy S_R (c_R' x.2)) ≤
      C_R1 * Kχ ^ 2 * Kw ^ 4 * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
        ((Gset.card : ℝ) * (1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref) := by
    rw [Finset.sum_sigma]
    have hper_g : ∀ g_vv ∈ Gset,
        (∑ p ∈ PairsOf g_vv, ordinary ((qOf ⟨g_vv, p⟩).1 * (qOf ⟨g_vv, p⟩).2) N_dy S_R (c_R' p)) ≤
          C_R1 * Kχ ^ 2 * Kw ^ 4 * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
            ((1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref) := by
      intro g_vv hg_vv
      set U₀ : ℕ := max 1 ⌊V_eff / (g_vv : ℝ)⌋₊
      have hU0_pos : 1 ≤ U₀ := le_max_left 1 _
      obtain ⟨_, _, hB_U0, hP_U0⟩ := hg_params g_vv hg_vv
      have hper_p : ∀ p ∈ PairsOf g_vv,
          ordinary ((qOf ⟨g_vv, p⟩).1 * (qOf ⟨g_vv, p⟩).2) N_dy S_R (c_R' p) ≤
            18 * C_ord * (1 + N_dy / S_ref) * coeffSq (Finset.Icc 1 ⌊2 * N_dy⌋₊) (c_R' p) := by
        intro p hp
        have hq_mem : qOf ⟨g_vv, p⟩ ∈ Qset := Finset.mem_image_of_mem qOf (Finset.mem_sigma.mpr ⟨hg_vv, hp⟩)
        refine (hord_le _ N_dy S_R (c_R' p) (hQ_s_lo _ hq_mem) hNpos).trans ?_
        have hsub : coeffSq S_R (c_R' p) ≤ coeffSq (Finset.Icc 1 ⌊2 * N_dy⌋₊) (c_R' p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
        exact mul_le_mul_of_nonneg_left hsub (by positivity)
      have hdiag := bilDiff_diag_pairs_kb_scale_all hU0_pos hscale hB1 hKB hB_U0 hN1
        hKχ_pos.le hKw_pos.le
        (fun t => by have h := hχR_deriv 0 (by decide) t; rw [iteratedDeriv_zero] at h; exact h)
        hW₁'_supp (fun x => by simpa [iteratedDeriv_zero] using hW₁'_deriv 0 (by decide) x)
        hW₂'_supp (fun x => by simpa [iteratedDeriv_zero] using hW₂'_deriv 0 (by decide) x)
        (PairsOf g_vv) hP_U0
      refine (Finset.sum_le_sum hper_p).trans ?_
      rw [← Finset.mul_sum]
      have h1 : (∑ p ∈ PairsOf g_vv, coeffSq (Finset.Icc 1 ⌊2 * N_dy⌋₊) (c_R' p)) ≤
          432 * K_B ^ 2 * Kχ ^ 2 * Kw ^ 4 * (C_log * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ) * (27 * T₁_ref) := by
        refine hdiag.trans ?_
        have hT := hT1_cmp g_vv hg_vv
        have hlog_nn : 0 ≤ 1 + Real.log (2 * B) := add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hB1]))
        have hT1u_nn : 0 ≤ (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N_dy / ((scale : ℝ) * B * (U₀ : ℝ))) :=
          mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
        gcongr
      have hsc1 : (1 : ℝ) ≤ (scale : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hscale)
      dsimp only [C_R1]
      calc 18 * C_ord * (1 + N_dy / S_ref) * (∑ p ∈ PairsOf g_vv, coeffSq (Finset.Icc 1 ⌊2 * N_dy⌋₊) (c_R' p))
          ≤ 18 * C_ord * (1 + N_dy / S_ref) *
              (432 * K_B ^ 2 * Kχ ^ 2 * Kw ^ 4 * (C_log * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ) * (27 * T₁_ref)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 * 1) * ((C_ord * 18 * 432 * C_log * 27) * Kχ ^ 2 * Kw ^ 4 * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ *
              ((1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref)) :=
            kuz_R1_rearr1 C_ord (1 + N_dy / S_ref) K_B Kχ Kw C_log (((max 1 S_ref) * B * (scale : ℝ)) ^ δ) T₁_ref
        _ ≤ (4 * (scale : ℝ) ^ 2) * ((C_ord * 18 * 432 * C_log * 27) * Kχ ^ 2 * Kw ^ 4 * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ *
              ((1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref)) := by
            have hnn : 0 ≤ (C_ord * 18 * 432 * C_log * 27) * Kχ ^ 2 * Kw ^ 4 * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ *
                ((1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref) :=
              mul_nonneg (by positivity) (mul_nonneg (by positivity) hT1ref_nn)
            exact mul_le_mul_of_nonneg_right (by linarith only [hsc1]) hnn
        _ = (4 * C_ord * 18 * 432 * C_log * 27) * Kχ ^ 2 * Kw ^ 4 * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
              ((1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref) :=
            kuz_R1_rearr2 C_ord C_log Kχ Kw (((max 1 S_ref) * B * (scale : ℝ)) ^ δ) (scale : ℝ) _
    refine (Finset.sum_le_sum hper_g).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (kuz_sum_const_rearr4 (Gset.card : ℝ) _ (1 + N_dy / S_ref) (K_B ^ 2) T₁_ref).le
  -- Combine `hcs_sum`, `hL1_sum`, `hR1_sum`!
  set L1_core : ℝ := (S_ref + M_dy) * M_dy
  set R1_core : ℝ := (Gset.card : ℝ) * (1 + N_dy / S_ref) * K_B ^ 2 * T₁_ref
  have hL1c_nn : 0 ≤ L1_core := by dsimp only [L1_core]; positivity
  have hR1c_nn : 0 ≤ R1_core := mul_nonneg (by positivity) hT1ref_nn
  have hsqrt_prod :
      Real.sqrt (∑ x ∈ Gset.sigma PairsOf, ordinary ((qOf x).1 * (qOf x).2) M_dy S_L c_L) *
      Real.sqrt (∑ x ∈ Gset.sigma PairsOf, ordinary ((qOf x).1 * (qOf x).2) N_dy S_R (c_R' x.2)) ≤
      Real.sqrt (C_L1 * C_R1) * (K_L * Kχ * Kw ^ 2) *
        ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) * Real.sqrt (L1_core * R1_core) := by
    have h1 := mul_le_mul (Real.sqrt_le_sqrt hL1_sum) (Real.sqrt_le_sqrt hR1_sum)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine h1.trans_eq ?_
    rw [← Real.sqrt_mul (by dsimp only [C_L1]; positivity)]
    have hrew := kuz_mul_sq_rearr C_L1 C_R1 K_L Kχ Kw (((max 1 S_ref) * B * (scale : ℝ)) ^ δ) (scale : ℝ)
      (S_ref + M_dy) M_dy L1_core R1_core rfl
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by dsimp only [C_L1, C_R1]; positivity)]
    have hrearr : (K_L * Kχ * Kw ^ 2 * ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ)) *
        (Real.sqrt (C_L1 * C_R1) * Real.sqrt (L1_core * R1_core)) =
        Real.sqrt (C_L1 * C_R1) * (K_L * Kχ * Kw ^ 2) *
          ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) * Real.sqrt (L1_core * R1_core) := by
      have : ∀ a b c d e : ℝ, a * b * c * (d * e) = d * a * b * c * e := fun a b c d e => by ring
      exact this (K_L * Kχ * Kw ^ 2) (((max 1 S_ref) * B * (scale : ℝ)) ^ δ) (scale : ℝ)
        (Real.sqrt (C_L1 * C_R1)) (Real.sqrt (L1_core * R1_core))
    exact hrearr
  refine hcs_sum.trans ((mul_le_mul_of_nonneg_left hsqrt_prod (by positivity)).trans ?_)
  have hYrem_ge1 : 1 ≤ Y_rem ^ (1 / 4 : ℝ) := Real.one_le_rpow hYrem1 (by norm_num)
  dsimp only [K_1, C_j1]
  have hnnA : 0 ≤ 2 * C_ker * priceConstant * Real.sqrt (C_L1 * C_R1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCker_pos.le) hPC.le) (Real.sqrt_nonneg _)
  have hnnB : 0 ≤ (1 + |Real.log X_geom|) * (1 + X_geom) ^ 4 *
      ((max 1 S_ref) * B * (scale : ℝ)) ^ δ * (scale : ℝ) * Real.sqrt (L1_core * R1_core) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (add_nonneg zero_le_one (abs_nonneg _)) (pow_nonneg (by linarith only [hXpos]) _))
      (Real.rpow_nonneg (mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left 1 _)) (by linarith only [hB1])) (Nat.cast_nonneg _)) _))
      (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have hstep1 := mul_le_mul hpoly_le hYrem_ge1 zero_le_one
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _))
      (pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _))
      (pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _))
  exact kuz_j1_final C_ker ((1 + |ζ|) ^ 4) (1 + |Real.log X_geom|) ((1 + X_geom) ^ 4)
    priceConstant (Real.sqrt (C_L1 * C_R1)) (K_L * Kχ * Kw ^ 2)
    (((max 1 S_ref) * B * (scale : ℝ)) ^ δ) (scale : ℝ) (Real.sqrt (L1_core * R1_core))
    (C2 ^ 2) (C4 ^ 2) ((1 + |η|) ^ 8) ((1 + |ζ|) ^ 10) ((1 + |ξ|) ^ 8) (Y_rem ^ (1 / 4 : ℝ))
    hnnA hnnB hstep1


end MaynardPascadi.Part2KuzCore
end
