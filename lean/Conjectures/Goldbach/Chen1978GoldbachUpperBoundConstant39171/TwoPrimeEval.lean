import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.WeightedInequalities
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRough
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Prop1And2
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.TwoPrimeEvalRect

/-!
# Two-Prime Upper Bounds for Wu (2004) Lemma 5.2 (Eqs. (5.15)–(5.18))

Proves the triangle two-prime upper-bound engine (`sum_twoPrime_tri_engine`) and exports
the four Wu (2004) Lemma 5.2 two-prime upper bounds:
- `sum_Gamma5_upper` (eq. (5.15))
- `sum_Gamma6_upper` (eq. (5.16))
- `sum_Gamma7_upper` (eq. (5.17))
- `sum_Gamma8_upper` (eq. (5.18))
-/

open scoped BigOperators Classical
open Finset Filter Topology MeasureTheory

namespace Chen1978

/-! ### 1. Unified Triangle Two-Prime Engine (`Γ₅, Γ₇`) -/

private lemma tri_engine_split {k N : ℕ} {a b δ ε : ℝ}
    (hN4 : 4 ≤ N) (ha : 1 / 5 ≤ a) (hab : a < b) (hb : 2 * b ≤ 4 / 5) (hε : 0 < ε)
    (spec : FactorSpec k N) (hgr : GridReady2 k N spec a b a b δ)
    (z_fn : ℕ → ℕ → ℕ → ℝ)
    (hrec_d : ∀ Y c e : ℝ, (N : ℝ) ^ (δ₀ ^ (1 + k)) ≤ Y → 1 / 5 ≤ c → c ≤ e → e ≤ 4 / 5 →
      ∑ p ∈ primeBinY Y c e, (1 : ℝ) / (p : ℝ) ≤ 3)
    (hrec : ∑ p ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a 0)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b)),
        (1 : ℝ) / (p : ℝ) ≤ 3)
    (hts : ∑ p ∈ (Finset.Ico (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a
        (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b)))
        (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a
          (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b) * (Δgrid N) ^ (k + 1)))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ (ε / 48) / (Real.log (N : ℝ)) ^ 2)
    (hdg_bin : ∀ j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b),
      ∑ p ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a j / Δgrid N)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a j),
        (1 : ℝ) / (p : ℝ) ≤ (ε / 48) / (Real.log (N : ℝ)) ^ 2) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlphaA N Vbar a
    let r := gridTopIdxA N Vbar a b
    let J := (Finset.Icc 1 r ×ˢ Finset.Icc 1 r).filter (fun jm => jm.1 < jm.2)
    ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
      (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b),
        ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b)).filter (p₁ < ·),
          siftCount N (d * p₁ * p₂) (z_fn N d p₁)) ≤
    (∑ jm ∈ J, ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
      ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
        ∑ p₂ ∈ primeBand N (α jm.2 / Δgrid N) (α jm.2),
          siftCount N (d * p₁ * p₂) (z_fn N d p₁)) +
    (3 * ε / 16) * Theta N spec.Vs := by
  intro Vbar α r J
  have hN2 : 2 ≤ N := by omega
  have hr_ge : k + 2 ≤ r := hgr.hr₁_ge
  have hr_ge1 : 1 ≤ r := by omega
  have hαr_le_N : α r ≤ (N : ℝ) :=
    (le_mul_of_one_le_right (gridAlphaA_pos hN2 (by linarith [hgr.hV_gt1]) _).le
      (one_le_pow₀ (Δgrid_gt_one hN2).le)).trans hgr.hαr_mul_le_N
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [hgr.hlogN_ge4]
  have hJ_sum_eq : ∀ F : ℕ → ℕ → ℝ,
      ∑ j ∈ Finset.Icc 1 r, ∑ m ∈ Finset.Icc (j + 1) r, F j m =
        ∑ jm ∈ J, F jm.1 jm.2 := fun F => by
    dsimp only [J]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; have := (Finset.mem_Icc.mp hj).1; omega
  have hper_d : ∀ d ∈ Finset.Icc 1 N,
      sigmaWeight N spec.Vs d *
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b),
          ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b)).filter (p₁ < ·),
            siftCount N (d * p₁ * p₂) (z_fn N d p₁)) ≤
      sigmaWeight N spec.Vs d *
        (∑ jm ∈ J, ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
          ∑ p₂ ∈ primeBand N (α jm.2 / Δgrid N) (α jm.2),
            siftCount N (d * p₁ * p₂) (z_fn N d p₁)) +
      (3 * ε / 16) * (sigmaWeight N spec.Vs d * ThetaTerm N d) := fun d hd => by
    by_cases hw : sigmaWeight N spec.Vs d = 0
    · simp [hw]
    · have hw_nn : 0 ≤ sigmaWeight N spec.Vs d := sigmaWeight_nonneg N spec.Vs d
      have hdb := spec.dBar_bounds hN2 hw
      have hdBar_ge_N : (N : ℝ) ^ (δ₀ ^ (1 + k)) ≤ dBar N d := hgr.hV_ge_N.trans hdb.1
      obtain ⟨hα0_d, _, _, _, hd_αr_hi⟩ :=
        dBar_gridA_bands hN2 ha hab (by linarith) spec hgr.hV_gt1 hr_ge hw
      have hsp := twoPrime_split_tri_siftCount (d := d) (hi := (dBar N d) ^ b)
        hN2 (by linarith [hgr.hV_gt1]) hr_ge1
        hα0_d hαr_le_N (fun p₁ _ => z_fn N d p₁)
      dsimp only at hsp
      rw [hJ_sum_eq] at hsp
      have hT_nn : 0 ≤ ThetaTerm N d := ThetaTerm_nonneg hN2 spec hw
      have hrec_d' : ∑ p ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b), (1 : ℝ) / (p : ℝ) ≤ 3 :=
        (Finset.sum_le_sum_of_subset_of_nonneg siftBand_subset_primeBinY fun _ _ _ => by positivity).trans
          (hrec_d (dBar N d) a b hdBar_ge_N ha hab.le (by linarith))
      have hdg_le : ∑ j ∈ Finset.Icc 1 r,
          ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
            ∑ p₂ ∈ primeBand N (α j / Δgrid N) (α j),
              siftCount N (d * p₁ * p₂) (z_fn N d p₁) ≤ (ε / 16) * ThetaTerm N d := by
        have h1 := sum_diag_siftCount_le (fun p₁ _ => z_fn N d p₁) hN4 spec hd hw
          (by linarith [hgr.hV_gt1]) hr_ge1 hdg_bin hrec
        refine h1.trans_eq ?_
        field_simp [hlogN_pos.ne']; ring
      have hst : ∑ p ∈ siftBand N d (α r) ((dBar N d) ^ b), (1 : ℝ) / (p : ℝ) ≤
          (ε / 48) / (Real.log (N : ℝ)) ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (siftBand_subset_Ico_primes hd_αr_hi)
          fun _ _ _ => by positivity).trans hts
      have ht1 : ∑ p₁ ∈ siftBand N d (α r) ((dBar N d) ^ b),
          ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b),
            siftCount N (d * p₁ * p₂) (z_fn N d p₁) ≤ (ε / 16) * ThetaTerm N d := by
        have h1 := sum_rect_siftCount_le
          (S₁ := siftBand N d (α r) ((dBar N d) ^ b))
          (S₂ := siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b))
          (fun p₁ _ => z_fn N d p₁) hN4 spec hd hw
          (fun p hp => (mem_siftBand.mp hp).1) (fun p hp => (mem_siftBand.mp hp).1)
        calc _ ≤ (Real.log (N : ℝ)) ^ 2 * ThetaTerm N d * (((ε / 48) / (Real.log (N : ℝ)) ^ 2) * 3) :=
              h1.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul hst hrec_d' (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
                (mul_nonneg (sq_nonneg _) hT_nn))
          _ = (ε / 16) * ThetaTerm N d := by field_simp [hlogN_pos.ne']; ring
      have ht2 : ∑ p₁ ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b),
          ∑ p₂ ∈ siftBand N d (α r) ((dBar N d) ^ b),
            siftCount N (d * p₁ * p₂) (z_fn N d p₁) ≤ (ε / 16) * ThetaTerm N d := by
        have h1 := sum_rect_siftCount_le
          (S₁ := siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b))
          (S₂ := siftBand N d (α r) ((dBar N d) ^ b))
          (fun p₁ _ => z_fn N d p₁) hN4 spec hd hw
          (fun p hp => (mem_siftBand.mp hp).1) (fun p hp => (mem_siftBand.mp hp).1)
        calc _ ≤ (Real.log (N : ℝ)) ^ 2 * ThetaTerm N d * (3 * ((ε / 48) / (Real.log (N : ℝ)) ^ 2)) :=
              h1.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul hrec_d' hst (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
                (mul_nonneg (sq_nonneg _) hT_nn))
          _ = (ε / 16) * ThetaTerm N d := by field_simp [hlogN_pos.ne']; ring
      have hcomb :
          ∑ p₁ ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b),
            ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b)).filter (p₁ < ·),
              siftCount N (d * p₁ * p₂) (z_fn N d p₁) ≤
          (∑ jm ∈ J, ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
            ∑ p₂ ∈ primeBand N (α jm.2 / Δgrid N) (α jm.2),
              siftCount N (d * p₁ * p₂) (z_fn N d p₁)) +
          (3 * ε / 16) * ThetaTerm N d := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb hw_nn
      linarith
  refine (Finset.sum_le_sum hper_d).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Theta_eq_sum_ThetaTerm]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private lemma tri_engine_sieve {k N₀_ref N : ℕ} {a b : ℝ}
    (hN2 : 2 ≤ N) (hN_ref : N₀_ref ≤ N) (hEven : Even N)
    (ha : 1 / 5 ≤ a) (hab : a < b) (hb : 2 * b ≤ 4 / 5) (spec : FactorSpec k N)
    (hTh_pos : ∀ spec'' : FactorSpec (k + 2) N, 0 < Theta N spec''.Vs)
    (z_fn : ℕ → ℕ → ℕ → ℝ) (s_hi : ℕ → ℕ → ℝ)
    (hs_bd : ∀ j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b),
      ∀ m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b),
        1 ≤ s_hi j m ∧ s_hi j m ≤ 10)
    (hz_le : ∀ d p₁ p₂ : ℕ, d ∈ Finset.Icc 1 N → sigmaWeight N spec.Vs d ≠ 0 →
      ∀ j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b),
      ∀ m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b),
        p₁ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a j / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a j) →
        p₂ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a m / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a m) →
        (dBar N (d * p₁ * p₂)) ^ (1 / s_hi j m) ≤ z_fn N d p₁) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlphaA N Vbar a
    let r := gridTopIdxA N Vbar a b
    let J := (Finset.Icc 1 r ×ˢ Finset.Icc 1 r).filter (fun jm => jm.1 < jm.2)
    ∑ jm ∈ J, ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
      ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
        ∑ p₂ ∈ primeBand N (α jm.2 / Δgrid N) (α jm.2),
          siftCount N (d * p₁ * p₂) (z_fn N d p₁) ≤
    ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
      ∑ jm ∈ J, ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
        ∑ p₂ ∈ primeBand N (α jm.2 / Δgrid N) (α jm.2),
          (A_sieve (s_hi jm.1 jm.2) - H_kN (k + 2) N₀_ref (s_hi jm.1 jm.2)) *
            ThetaTerm N (d * p₁ * p₂) := by
  intro Vbar α r J
  have hcell : ∀ jm ∈ J,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
          ∑ p₂ ∈ primeBand N (α jm.2 / Δgrid N) (α jm.2),
            siftCount N (d * p₁ * p₂) (z_fn N d p₁) ≤
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
          ∑ p₂ ∈ primeBand N (α jm.2 / Δgrid N) (α jm.2),
            (A_sieve (s_hi jm.1 jm.2) - H_kN (k + 2) N₀_ref (s_hi jm.1 jm.2)) *
              ThetaTerm N (d * p₁ * p₂) := fun jm hjm => by
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hjm).1 with ⟨hj, hm⟩
    have hjr : jm.1 ≤ r := (Finset.mem_Icc.mp hj).2
    have hmr : jm.2 ≤ r := (Finset.mem_Icc.mp hm).2
    have hα_W := gridAlphaA_ge_W_succ hN2 spec ha jm.1
    have hβ_W := gridAlphaA_ge_W_succ2 hN2 spec ha jm.2
    have hα_prod := gridAlphaA_insertOne_prod_le hN2 spec hab (by linarith) hjr
    have hαβ_prod := gridAlphaA_insertTwo_prod_le hN2 spec hab hab (by linarith) hjr hmr
    have hanti :
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
            ∑ p₂ ∈ primeBand N (α jm.2 / Δgrid N) (α jm.2),
              siftCount N (d * p₁ * p₂) (z_fn N d p₁) ≤
        Phi N (α jm.2 :: α jm.1 :: spec.Vs) (s_hi jm.1 jm.2) := by
      rw [Phi_cons2_unfold spec (α jm.1) (α jm.2) (s_hi jm.1 jm.2) hN2 hα_W hβ_W hα_prod hαβ_prod]
      refine Finset.sum_le_sum fun d hd => ?_
      by_cases hw : sigmaWeight N spec.Vs d = 0
      · simp [hw]
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₁ hp₁ =>
          Finset.sum_le_sum fun p₂ hp₂ =>
            siftCount_antitone_z _ _ (hz_le d p₁ p₂ hd hw jm.1 hj jm.2 hm hp₁ hp₂))
          (sigmaWeight_nonneg N spec.Vs d)
    have hs := hs_bd jm.1 hj jm.2 hm
    have hΘ_pos : 0 < Theta N (α jm.2 :: α jm.1 :: spec.Vs) :=
      Theta_cons2_pos_of_insert hN2 spec (α jm.1) (α jm.2) hα_W hβ_W hα_prod hαβ_prod hTh_pos
    have hPhi_le := Phi_cons2_le_of_H_kN hs.1 hs.2 hN2 hN_ref hEven spec
      hα_W hβ_W hα_prod hαβ_prod hΘ_pos
    refine (hanti.trans hPhi_le).trans_eq ?_
    rw [Theta_cons2_unfold spec (α jm.1) (α jm.2) hN2 hα_W hβ_W hα_prod hαβ_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p₁ _ => Finset.mul_sum _ _ _
  refine (Finset.sum_le_sum hcell).trans_eq ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm

private theorem sum_twoPrime_tri_engine (k N₀_ref : ℕ)
    {a b C_sh ε : ℝ}
    (ha : 1 / 5 ≤ a) (hab : a < b) (hb : 2 * b ≤ 4 / 5) (hC_sh : 0 < C_sh) (hε : 0 < ε)
    (z_fn : ℕ → ℕ → ℕ → ℝ) (s_eff : ℝ → ℝ → ℝ) (s_hi : ℕ → ℝ → ℕ → ℕ → ℝ)
    (hs_eff_range : ∀ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc t b, 1 ≤ s_eff t u ∧ s_eff t u ≤ 3)
    (hs_eff_anti_t : ∀ t₁ t₂ u, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ u → u ≤ b → s_eff t₂ u ≤ s_eff t₁ u)
    (hs_eff_anti_u : ∀ t u₁ u₂, a ≤ t → t ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ b → s_eff t u₂ ≤ s_eff t u₁)
    (hs_hi_bounds : ∀ N : ℕ, 4 ≤ N → ∀ spec : FactorSpec k N, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 →
      GridReady2 k N spec a b a b δ →
      ∀ j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b),
      ∀ m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b),
        1 ≤ s_hi N (Qlevel N / spec.Vs.prod) j m ∧ s_hi N (Qlevel N / spec.Vs.prod) j m ≤ 10)
    (hz_le : ∀ N d p₁ p₂ : ℕ, 4 ≤ N → ∀ spec : FactorSpec k N, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 →
      GridReady2 k N spec a b a b δ → d ∈ Finset.Icc 1 N → sigmaWeight N spec.Vs d ≠ 0 →
      ∀ j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b),
      ∀ m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b),
        p₁ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a j / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a j) →
        p₂ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a m / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a m) →
        (dBar N (d * p₁ * p₂)) ^ (1 / s_hi N (Qlevel N / spec.Vs.prod) j m) ≤ z_fn N d p₁)
    (hs_hi_gap : ∀ N d p₁ p₂ : ℕ, 4 ≤ N → ∀ spec : FactorSpec k N, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 →
      GridReady2 k N spec a b a b δ → sigmaWeight N spec.Vs d ≠ 0 →
      ∀ j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b),
      ∀ m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a b),
        p₁ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a j / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a j) →
        p₂ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a m / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a m) →
        s_hi N (Qlevel N / spec.Vs.prod) j m ≤
          s_eff (Real.log (p₁ : ℝ) / Real.log (dBar N d))
            (Real.log (p₂ : ℝ) / Real.log (dBar N d)) + δ)
    (hcont : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 10 →
      ContinuousOn (fun t => ∫ u in t..b,
        (A_sieve (s_eff t u + δ) - H_kN (k + 2) N₀_ref (s_eff t u + δ)) / (u * (1 - t - u)))
        (Set.Icc a b))
    (hshift : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 → ∀ t ∈ Set.Icc a b,
      ∫ u in t..b,
        (A_sieve (s_eff t u + δ) - H_kN (k + 2) N₀_ref (s_eff t u + δ)) / (u * (1 - t - u)) ≤
      (∫ u in t..b,
        (A_sieve (s_eff t u) - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) +
        C_sh * (A_sieve 10 - H_kN (k + 2) N₀_ref 10 + 1) * δ) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b),
          ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b)).filter (p₁ < ·),
            siftCount N (d * p₁ * p₂) (z_fn N d p₁)) ≤
      ((∫ t in a..b, (1 / t) *
          ∫ u in t..b, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) + ε) *
        Theta N spec.Vs := by
  let f : ℝ → ℝ := fun s => A_sieve s - H_kN (k + 2) N₀_ref s
  have hf_mono : MonotoneOn f (Set.Icc 1 10) := A_sub_H_kN_monotoneOn (k + 2) N₀_ref
  have hf_nn : ∀ s ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f s := fun _ hs =>
    A_sub_H_kN_nonneg (k + 2) N₀_ref hs.1 hs.2
  set M : ℝ := f 10 + 1
  have hM : 0 < M := by have := hf_nn 10 ⟨by norm_num, le_rfl⟩; linarith
  have hf_bd : ∀ s ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f s ∧ f s ≤ M := fun s hs =>
    ⟨hf_nn s hs, by have := hf_mono hs ⟨by norm_num, le_rfl⟩ hs.2; linarith⟩
  set δ : ℝ := min (1 / 10) (ε / (16 * C_sh * M))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ10 : δ ≤ 1 / 10 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 4 := hδ10.trans (by norm_num)
  have hδ_sh : 2 * (C_sh * M * δ) ≤ ε / 8 := by
    have h1 : δ ≤ ε / (16 * C_sh * M) := min_le_right _ _
    have h2 : 2 * (C_sh * M * δ) ≤ 2 * (C_sh * M * (ε / (16 * C_sh * M))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)
    have h3 : 2 * (C_sh * M * (ε / (16 * C_sh * M))) = ε / 8 := by
      field_simp [hC_sh.ne', hM.ne']; ring
    linarith
  set α_w : ℝ := δ₀ ^ (1 + k)
  have hαw_pos : 0 < α_w := pow_pos δ₀_pos _
  set α_p : ℝ := α_w / 10
  have hαp_pos : 0 < α_p := by dsimp [α_p]; positivity
  obtain ⟨N_Th, hNTh4, hTh_pos⟩ := Theta_pos_of_lower (k + 2)
  obtain ⟨N_gr, hNgr4, hgr_all⟩ := exists_gridReady2 k ha hab ha hab (by linarith) hδ0 hδ1
  obtain ⟨N_rec, hNrec4, hrec_all⟩ := primeBinY_recip_le_three hαw_pos
  obtain ⟨N_ts, hNts4, hts_all⟩ := thin_strip_prime_recip_le hαp_pos (k + 1) (by positivity : 0 < ε / 48)
  obtain ⟨N_dg, hNdg4, hdg_all⟩ := thin_strip_prime_recip_le hαp_pos 1 (by positivity : 0 < ε / 48)
  obtain ⟨N_low, hNlow4, hlow_all⟩ := thin_strip_prime_recip_le hαp_pos k (by positivity : 0 < ε / (1920 * M))
  obtain ⟨N_2d, hN2d4, h2d_all⟩ := twoPrime_sum_tri_upper hαw_pos ha hab hb hM
    (by positivity : 0 < ε / 4)
  set N_dvd : ℕ := max 4 (Nat.ceil ((1920 * M * ((k : ℝ) + 1) / ε) ^ (α_p⁻¹)))
  set N₁ : ℕ := max (max (max (max N_Th N₀_ref) (max N_gr N_rec)) (max N_ts N_dg))
    (max N_low (max N_2d N_dvd))
  have hN₁4 : 4 ≤ N₁ := le_trans hNTh4 (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
  refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
  have hN4 : 4 ≤ N := hN₁4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hN_Th : N_Th ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN)))
  have hN_ref : N₀_ref ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN)))
  have hN_gr : N_gr ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN)))
  have hN_rec : N_rec ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN)))
  have hN_ts : N_ts ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hN_dg : N_dg ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hN_low : N_low ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_2d : N_2d ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN_dvd : N_dvd ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hgr := hgr_all N hN_gr spec
  set Vbar := Qlevel N / spec.Vs.prod
  set α := gridAlphaA N Vbar a
  set r := gridTopIdxA N Vbar a b
  have hr_ge : k + 2 ≤ r := hgr.hr₁_ge
  have hαr_le_N : α r ≤ (N : ℝ) :=
    (le_mul_of_one_le_right (gridAlphaA_pos hN2 (by linarith [hgr.hV_gt1]) _).le
      (one_le_pow₀ (Δgrid_gt_one hN2).le)).trans hgr.hαr_mul_le_N
  have hrec : ∑ p ∈ primeBand N (α 0) (α r), (1 : ℝ) / (p : ℝ) ≤ 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (primeBand_subset_primeBinY (by dsimp only [α]; rw [gridAlphaA_zero]) hgr.hαr_le_V)
      fun _ _ _ => by positivity).trans (hrec_all N hN_rec Vbar a b hgr.hV_ge_N ha hab.le (by linarith))
  have hαr_ge_N : (N : ℝ) ^ α_p ≤ α r :=
    hgr.hα0_ge_N.trans ((gridAlphaA_strictMono hN2 (by linarith [hgr.hV_gt1])).monotone (Nat.zero_le r))
  have hts := hts_all N hN_ts (α r) hαr_ge_N hgr.hαr_mul_le_N
  have hlow := hlow_all N hN_low (α 0) hgr.hα0_ge_N hgr.hα0_mul_le_N
  have hdg_bin : ∀ j ∈ Finset.Icc 1 r,
      ∑ p ∈ primeBand N (α j / Δgrid N) (α j), (1 : ℝ) / (p : ℝ) ≤
        (ε / 48) / (Real.log (N : ℝ)) ^ 2 := fun j hj => by
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
    have hdiv : α j / Δgrid N = α (j - 1) := by
      dsimp only [α]
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      exact gridAlphaA_div_Δ N hN2 Vbar a (j - 1)
    have hmul : α (j - 1) * (Δgrid N) ^ 1 = α j := by
      dsimp only [α]; rw [pow_one, ← gridAlphaA_succ, show j - 1 + 1 = j by omega]
    have hlo : (N : ℝ) ^ α_p ≤ α (j - 1) :=
      hgr.hα0_ge_N.trans ((gridAlphaA_strictMono hN2 (by linarith [hgr.hV_gt1])).monotone (Nat.zero_le (j - 1)))
    have hhi : α (j - 1) * (Δgrid N) ^ 1 ≤ (N : ℝ) := by
      rw [hmul]
      exact ((gridAlphaA_strictMono hN2 (by linarith [hgr.hV_gt1])).monotone hjr).trans hαr_le_N
    rw [hdiv]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (primeBand_subset_Ico_primes hmul.symm.le)
      fun _ _ _ => by positivity).trans (hdg_all N hN_dg (α (j - 1)) hlo hhi)
  set J : Finset (ℕ × ℕ) := (Finset.Icc 1 r ×ˢ Finset.Icc 1 r).filter (fun jm => jm.1 < jm.2)
  have hstep_split := tri_engine_split hN4 ha hab hb hε spec hgr z_fn
    (hrec_all N hN_rec) hrec hts hdg_bin
  have hstep_sieve := tri_engine_sieve (N₀_ref := N₀_ref) hN2 hN_ref hEven ha hab hb spec
    (hTh_pos N hN_Th) z_fn (s_hi N Vbar)
    (hs_hi_bounds N hN4 spec δ hδ0 hδ10 hgr)
    (fun d p₁ p₂ hd hw j hj m hm hp₁ hp₂ =>
      hz_le N d p₁ p₂ hN4 spec δ hδ0 hδ10 hgr hd hw j hj m hm hp₁ hp₂)
  let g_δ : ℝ → ℝ → ℝ := fun t u => f (s_eff t u + δ)
  have hg_bd : ∀ t ∈ Set.Icc a b, ∀ u ∈ Set.Icc t b, 0 ≤ g_δ t u ∧ g_δ t u ≤ M :=
    fun t ht u hu => hf_bd _ ⟨by linarith [(hs_eff_range t ht u hu).1], by linarith [(hs_eff_range t ht u hu).2]⟩
  have hg_t : ∀ t₁ t₂ u, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ u → u ≤ b → g_δ t₂ u ≤ g_δ t₁ u :=
    fun t₁ t₂ u ha1 h12 h2u hub => hf_mono
      ⟨by linarith [(hs_eff_range t₂ ⟨ha1.trans h12, h2u.trans hub⟩ u ⟨h2u, hub⟩).1],
       by linarith [(hs_eff_range t₂ ⟨ha1.trans h12, h2u.trans hub⟩ u ⟨h2u, hub⟩).2]⟩
      ⟨by linarith [(hs_eff_range t₁ ⟨ha1, (h12.trans h2u).trans hub⟩ u ⟨h12.trans h2u, hub⟩).1],
       by linarith [(hs_eff_range t₁ ⟨ha1, (h12.trans h2u).trans hub⟩ u ⟨h12.trans h2u, hub⟩).2]⟩
      (by linarith [hs_eff_anti_t t₁ t₂ u ha1 h12 h2u hub])
  have hg_u : ∀ t u₁ u₂, a ≤ t → t ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ b → g_δ t u₂ ≤ g_δ t u₁ :=
    fun t u₁ u₂ hat htu1 h12 hu2b => hf_mono
      ⟨by linarith [(hs_eff_range t ⟨hat, (htu1.trans h12).trans hu2b⟩ u₂ ⟨htu1.trans h12, hu2b⟩).1],
       by linarith [(hs_eff_range t ⟨hat, (htu1.trans h12).trans hu2b⟩ u₂ ⟨htu1.trans h12, hu2b⟩).2]⟩
      ⟨by linarith [(hs_eff_range t ⟨hat, (htu1.trans h12).trans hu2b⟩ u₁ ⟨htu1, h12.trans hu2b⟩).1],
       by linarith [(hs_eff_range t ⟨hat, (htu1.trans h12).trans hu2b⟩ u₁ ⟨htu1, h12.trans hu2b⟩).2]⟩
      (by linarith [hs_eff_anti_u t u₁ u₂ hat htu1 h12 hu2b])
  have hB_low_le : (ε / (1920 * M)) / (Real.log (N : ℝ)) ^ 2 ≤ ε / (1920 * M) :=
    div_le_self (by positivity) (by nlinarith [hgr.hlogN_ge4])
  have hk_Nα_le : (k : ℝ) / (N : ℝ) ^ α_p ≤ ε / (1920 * M) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 : (1920 * M * ((k : ℝ) + 1) / ε) ^ (α_p⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_dvd)
    have h2 : 1920 * M * ((k : ℝ) + 1) / ε ≤ (N : ℝ) ^ α_p := by
      calc 1920 * M * ((k : ℝ) + 1) / ε
          = ((1920 * M * ((k : ℝ) + 1) / ε) ^ (α_p⁻¹)) ^ α_p := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hαp_pos.ne', Real.rpow_one]
        _ ≤ (N : ℝ) ^ α_p := Real.rpow_le_rpow (by positivity) h1 hαp_pos.le
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos α_p) (by positivity)]
    have h3 := (div_le_iff₀ hε).mp h2
    nlinarith only [h3, hM]
  have hbad_coeff : 120 * M * ((k : ℝ) / (N : ℝ) ^ α_p + (ε / (1920 * M)) / (Real.log (N : ℝ)) ^ 2) ≤
      ε / 8 := by
    have h1 : (k : ℝ) / (N : ℝ) ^ α_p + (ε / (1920 * M)) / (Real.log (N : ℝ)) ^ 2 ≤
        2 * (ε / (1920 * M)) := by linarith
    calc _ ≤ 120 * M * (2 * (ε / (1920 * M))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 8 := by field_simp [hM.ne']; ring
  have hint_sh :
      ∫ t in a..b, (1 / t) * ∫ u in t..b, g_δ t u / (u * (1 - t - u)) ≤
      (∫ t in a..b, (1 / t) *
        ∫ u in t..b, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) + ε / 8 := by
    have hsh1 := outer_shift_le ha hab (by linarith) (by positivity)
      (hcont δ hδ0.le hδ10) (by simpa using hcont 0 le_rfl (by norm_num))
      (fun t ht => hshift δ hδ0 hδ10 t ht)
    have heq_int : (∫ t in a..b, (1 / t) * ∫ u in t..b,
          (A_sieve (s_eff t u) - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) =
        ∫ t in a..b, (1 / t) * ∫ u in t..b,
          (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab.le] at ht
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ht.2] at hu
      rw [A_sub_H_eq_one_sub_H (k + 2) N₀_ref (hs_eff_range t ht u hu).1 (hs_eff_range t ht u hu).2]
    rw [heq_int] at hsh1
    linarith
  have hstep_eval :
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ jm ∈ J, ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
          ∑ p₂ ∈ primeBand N (α jm.2 / Δgrid N) (α jm.2),
            f (s_hi N Vbar jm.1 jm.2) * ThetaTerm N (d * p₁ * p₂) ≤
      ((∫ t in a..b, (1 / t) *
          ∫ u in t..b, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) +
        5 * ε / 8) * Theta N spec.Vs := by
    rw [Theta_eq_sum_ThetaTerm, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases hw : sigmaWeight N spec.Vs d = 0
    · simp [hw]
    · rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
      have hdb := spec.dBar_bounds hN2 hw
      have hdBar_gt1 : 1 < dBar N d := lt_of_lt_of_le hgr.hV_gt1 hdb.1
      have hlogd : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
      have hJ_lt : ∀ jm ∈ J,
          ∀ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
          ∀ p₂ ∈ primeBand N (α jm.2 / Δgrid N) (α jm.2), p₁ < p₂ := fun jm hjm p₁ hp₁ p₂ hp₂ => by
        rcases Finset.mem_filter.mp hjm with ⟨hprod, hlt⟩
        have hm1 : 1 ≤ jm.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2).1
        have hp₁_hi : (p₁ : ℝ) < α jm.1 := (Finset.mem_filter.mp hp₁).2.2.2.2.2
        have hp₂_lo : α (jm.2 - 1) ≤ (p₂ : ℝ) := by
          have h1 := (Finset.mem_filter.mp hp₂).2.2.2.2.1
          dsimp only [α] at h1 ⊢
          rwa [show jm.2 = (jm.2 - 1) + 1 by omega, gridAlphaA_div_Δ N hN2] at h1
        have hmono : α jm.1 ≤ α (jm.2 - 1) :=
          (gridAlphaA_strictMono hN2 (by linarith [hgr.hV_gt1])).monotone (by omega)
        exact_mod_cast lt_of_lt_of_le hp₁_hi (hmono.trans hp₂_lo)
      have hgrid := twoPrime_Theta_grid_le hN2 ha hab ha hab (by linarith) hM spec hgr hd hw
        J (Finset.filter_subset _ _) hJ_lt
        (fun j m => f (s_hi N Vbar j m))
        (fun jm hjm => by
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hjm).1 with ⟨hj, hm⟩
          exact hf_bd _ (hs_hi_bounds N hN4 spec δ hδ0 hδ10 hgr jm.1 hj jm.2 hm))
        g_δ
        (fun p₁ hp₁ p₂ hp₂ h12 => by
          have ht := log_div_log_mem_Ico_of_mem_primeBinY hdBar_gt1 (siftBand_subset_primeBinY hp₁)
          have hu := log_div_log_mem_Ico_of_mem_primeBinY hdBar_gt1 (siftBand_subset_primeBinY hp₂)
          have htu : Real.log (p₁ : ℝ) / Real.log (dBar N d) ≤ Real.log (p₂ : ℝ) / Real.log (dBar N d) :=
            div_le_div_of_nonneg_right
              (Real.log_le_log (by exact_mod_cast (mem_siftBand.mp hp₁).1.pos) (by exact_mod_cast h12.le))
              hlogd.le
          exact (hg_bd _ ⟨ht.1, ht.2.le⟩ _ ⟨htu, hu.2.le⟩).1)
        (fun jm hjm p₁ hp₁ p₂ hp₂ _ _ hlo1 hlo2 => by
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hjm).1 with ⟨hj, hm⟩
          have hs_bd := hs_hi_bounds N hN4 spec δ hδ0 hδ10 hgr jm.1 hj jm.2 hm
          have hgap := hs_hi_gap N d p₁ p₂ hN4 spec δ hδ0 hδ10 hgr hw jm.1 hj jm.2 hm hp₁ hp₂
          have h1 := dBar_gridA_bands hN2 ha hab (by linarith) spec hgr.hV_gt1 hr_ge hw
          have hp₁_hi : (p₁ : ℝ) < (dBar N d) ^ b :=
            lt_of_lt_of_le (Finset.mem_filter.mp hp₁).2.2.2.2.2
              (((gridAlphaA_strictMono hN2 (by linarith [hgr.hV_gt1])).monotone (Finset.mem_Icc.mp hj).2).trans h1.2.2.2.1)
          have hp₂_hi : (p₂ : ℝ) < (dBar N d) ^ b :=
            lt_of_lt_of_le (Finset.mem_filter.mp hp₂).2.2.2.2.2
              (((gridAlphaA_strictMono hN2 (by linarith [hgr.hV_gt1])).monotone (Finset.mem_Icc.mp hm).2).trans h1.2.2.2.1)
          have hp₁B : p₁ ∈ primeBinY (dBar N d) a b :=
            mem_primeBinY_iff.mpr ⟨(Finset.mem_filter.mp hp₁).2.1, hlo1, hp₁_hi⟩
          have hp₂B : p₂ ∈ primeBinY (dBar N d) a b :=
            mem_primeBinY_iff.mpr ⟨(Finset.mem_filter.mp hp₂).2.1, hlo2, hp₂_hi⟩
          have ht := log_div_log_mem_Ico_of_mem_primeBinY hdBar_gt1 hp₁B
          have hu := log_div_log_mem_Ico_of_mem_primeBinY hdBar_gt1 hp₂B
          have h12 : p₁ < p₂ := hJ_lt jm hjm p₁ hp₁ p₂ hp₂
          have htu : Real.log (p₁ : ℝ) / Real.log (dBar N d) ≤ Real.log (p₂ : ℝ) / Real.log (dBar N d) :=
            div_le_div_of_nonneg_right
              (Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hp₁).2.1.pos) (by exact_mod_cast h12.le))
              hlogd.le
          have hsr := hs_eff_range _ ⟨ht.1, ht.2.le⟩ _ ⟨htu, hu.2.le⟩
          exact hf_mono hs_bd ⟨by linarith [hsr.1], by linarith [hsr.2]⟩ hgap)
        hrec hrec hlow hlow
      have h2d := h2d_all N d (dBar N d) g_δ hN_2d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
        (hgr.hV_ge_N.trans hdb.1)
        (by unfold dBar; exact (div_le_self (Qlevel_pos (by omega)).le (by exact_mod_cast (Finset.mem_Icc.mp hd).1)).trans (Qlevel_le_self (by omega)))
        hg_bd hg_t hg_u (hcont δ hδ0.le hδ10)
      have hT_nn : 0 ≤ ThetaTerm N d := ThetaTerm_nonneg hN2 spec hw
      have h2d_sh :
          ∑ p₁ ∈ siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b),
            ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a) ((dBar N d) ^ b)).filter (p₁ < ·),
              g_δ (Real.log (p₁ : ℝ) / Real.log (dBar N d))
                  (Real.log (p₂ : ℝ) / Real.log (dBar N d)) /
                (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
                  (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) -
                    Real.log (p₂ : ℝ) / Real.log (dBar N d))) ≤
          (∫ t in a..b, (1 / t) *
            ∫ u in t..b, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) +
          3 * ε / 8 := by linarith [h2d, hint_sh]
      have hmul1 := mul_le_mul_of_nonneg_right h2d_sh hT_nn
      have hmul2 := mul_le_mul_of_nonneg_right hbad_coeff hT_nn
      dsimp only at hgrid
      dsimp only [α_p, α_w] at hmul2
      have hsum_le :
          ((∫ t in a..b, (1 / t) *
              ∫ u in t..b, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) +
            3 * ε / 8) * ThetaTerm N d + (ε / 8) * ThetaTerm N d ≤
          ((∫ t in a..b, (1 / t) *
              ∫ u in t..b, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) +
            5 * ε / 8) * ThetaTerm N d := by nlinarith only [hε, hT_nn]
      linarith [hgrid, hmul1, hmul2, hsum_le]
  have hTh_nn : 0 ≤ Theta N spec.Vs := Theta_nonneg hN2 spec
  have hfin : (3 * ε / 16) * Theta N spec.Vs +
      ((∫ t in a..b, (1 / t) *
          ∫ u in t..b, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) +
        5 * ε / 8) * Theta N spec.Vs ≤
      ((∫ t in a..b, (1 / t) *
          ∫ u in t..b, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) + ε) *
        Theta N spec.Vs := by
    nlinarith only [hε, hTh_nn]
  linarith

/-! ### 2. Wu (2004) Lemma 5.2 Exported Theorems (Eqs. (5.15)–(5.18)) -/

/-- Wu (2004) Lemma 5.2, equation (5.15): two-prime fixed-level triangle upper bound for `Gamma5`. -/
theorem sum_Gamma5_upper (k N₀_ref : ℕ) {s' κ₂ ε : ℝ}
    (hk2 : 2 < κ₂) (hk2s' : κ₂ < s') (hs' : s' ≤ 5)
    (h1 : 1 ≤ s' - 2 * s' / κ₂) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma5 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / κ₂)) ≤
      ((∫ t in (1 / s')..(1 / κ₂), (1 / t) *
          ∫ u in t..(1 / κ₂),
            (1 - H_kN (k + 2) N₀_ref (s' - s' * t - s' * u)) / (u * (1 - t - u))) + ε) *
        Theta N spec.Vs := by
  have hs'0 : 0 < s' := by linarith
  have hk20 : 0 < κ₂ := by linarith
  have ha : 1 / 5 ≤ 1 / s' := one_div_le_one_div_of_le hs'0 hs'
  have hab : 1 / s' < 1 / κ₂ := one_div_lt_one_div_of_lt hk20 hk2s'
  have h1_mul : 1 ≤ s' * (1 - 1 / κ₂ - 1 / κ₂) := by
    have : s' * (1 - 1 / κ₂ - 1 / κ₂) = s' - 2 * s' / κ₂ := by ring
    linarith
  have hb : 2 * (1 / κ₂) ≤ 4 / 5 := by
    have h15 : 1 / 5 ≤ 1 - 2 * (1 / κ₂) := by nlinarith only [h1_mul, hs'0, hs']
    linarith
  have h3_hi : s' * (1 - 1 / s' - 1 / s') ≤ 3 := by
    have : s' * (1 - 1 / s' - 1 / s') = s' - 2 := by field_simp [hs'0.ne']; ring
    linarith
  have hf_mono : MonotoneOn (fun s => A_sieve s - H_kN (k + 2) N₀_ref s) (Set.Icc 1 10) :=
    A_sub_H_kN_monotoneOn (k + 2) N₀_ref
  have hf_nn : ∀ s ∈ Set.Icc (1 : ℝ) 10, 0 ≤ A_sieve s - H_kN (k + 2) N₀_ref s := fun _ hs =>
    A_sub_H_kN_nonneg (k + 2) N₀_ref hs.1 hs.2
  have hM : 0 < A_sieve 10 - H_kN (k + 2) N₀_ref 10 + 1 := by
    have := hf_nn 10 ⟨by norm_num, le_rfl⟩; linarith
  have hf_bd : ∀ s ∈ Set.Icc (1 : ℝ) 10,
      0 ≤ A_sieve s - H_kN (k + 2) N₀_ref s ∧
        A_sieve s - H_kN (k + 2) N₀_ref s ≤ A_sieve 10 - H_kN (k + 2) N₀_ref 10 + 1 := fun s hs =>
    ⟨hf_nn s hs, by have := hf_mono hs ⟨by norm_num, le_rfl⟩ hs.2; linarith⟩
  obtain ⟨N₁, hN₁4, hmain⟩ := sum_twoPrime_tri_engine k N₀_ref (a := 1 / s') (b := 1 / κ₂)
    (C_sh := 275) ha hab hb (by norm_num) hε
    (fun N d _ => (dBar N d) ^ (1 / s'))
    (fun t u => s' * (1 - t - u))
    (fun N Vbar j m => s_hi_fix k N Vbar (1 / s') (1 / s') s' j m)
    (fun t ht u hu => ⟨by
        have : s' * (1 - 1 / κ₂ - 1 / κ₂) ≤ s' * (1 - t - u) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.2, hu.2]) hs'0.le
        linarith,
      by
        have : s' * (1 - t - u) ≤ s' * (1 - 1 / s' - 1 / s') :=
          mul_le_mul_of_nonneg_left (by linarith [ht.1, hu.1]) hs'0.le
        linarith⟩)
    (fun t₁ t₂ u _ h12 _ _ => mul_le_mul_of_nonneg_left (by linarith) hs'0.le)
    (fun t u₁ u₂ _ _ h12 _ => mul_le_mul_of_nonneg_left (by linarith) hs'0.le)
    (fun N hN4 spec δ _ _ hgr j hj m hm =>
      s_hi_fix_bounds (by omega) ha hab ha hab hs'0 hs' h1_mul spec hgr hj hm)
    (fun N d p₁ p₂ hN4 spec δ _ _ hgr hd hw j hj m hm hp₁ hp₂ =>
      s_hi_fix_cutoff_le (by omega) ha hab ha hab hs'0 hs' h1_mul spec hgr hd hw hj hm hp₁ hp₂)
    (fun N d p₁ p₂ hN4 spec δ _ _ hgr hw j hj m hm hp₁ hp₂ =>
      s_hi_fix_gap_le (by omega) (by linarith) hs'0 hs' spec hgr hw hj hm hp₁ hp₂)
    (fun δ hδ0 hδ10 =>
      inner_fix_continuousOn (f := fun s => A_sieve s - H_kN (k + 2) N₀_ref s) (l := fun t => t)
        ha hab.le ha (by linarith) hs'0 h1_mul h3_hi hδ0
        (hδ10.trans (by norm_num)) hM hf_mono hf_bd (fun _ _ => le_rfl)
        (fun t ht => ht.1) (fun t ht => ht.2))
    (fun δ hδ0 hδ10 t ht =>
      inner_fix_shift_le (f := fun s => A_sieve s - H_kN (k + 2) N₀_ref s)
        ha ha (by linarith) (by linarith) h1_mul h3_hi hδ0 hδ10 hM hf_mono hf_bd
        ht ht.1 ht.2)
  refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
  unfold Gamma5
  have h := hmain N hN hEven spec
  have heq : (∫ t in (1 / s')..(1 / κ₂), (1 / t) *
        ∫ u in t..(1 / κ₂), (1 - H_kN (k + 2) N₀_ref (s' * (1 - t - u))) / (u * (1 - t - u))) =
      ∫ t in (1 / s')..(1 / κ₂), (1 / t) *
        ∫ u in t..(1 / κ₂), (1 - H_kN (k + 2) N₀_ref (s' - s' * t - s' * u)) / (u * (1 - t - u)) := by
    refine intervalIntegral.integral_congr fun t _ =>
      congrArg ((1 / t) * ·) (intervalIntegral.integral_congr fun u _ => ?_)
    have hmul : s' * (1 - t - u) = s' - s' * t - s' * u := by ring
    rw [hmul]
  rw [heq] at h
  exact h

/-- Wu (2004) Lemma 5.2, equation (5.16): two-prime fixed-level rectangle upper bound for `Gamma6`. -/
theorem sum_Gamma6_upper (k N₀_ref : ℕ) {s' κ₁ κ₂ κ₃ ε : ℝ}
    (hk3 : 2 < κ₃) (hk32 : κ₃ < κ₂) (hk21 : κ₂ < κ₁) (hk1s' : κ₁ ≤ s') (hs' : s' ≤ 5)
    (h1 : 1 ≤ s' - s' / κ₁ - s' / κ₃) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma6 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / κ₁))
          ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) ≤
      ((∫ t in (1 / s')..(1 / κ₁), (1 / t) *
          ∫ u in (1 / κ₂)..(1 / κ₃),
            (1 - H_kN (k + 2) N₀_ref (s' - s' * t - s' * u)) / (u * (1 - t - u))) + ε) *
        Theta N spec.Vs := by
  rcases eq_or_lt_of_le hk1s' with rfl | hk1s'_lt
  · refine ⟨4, le_rfl, fun N hN _ spec => ?_⟩
    have hlhs : ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma6 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₁))
          ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      have hG : Gamma6 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₁))
          ((dBar N d) ^ (1 / κ₂)) ((dBar N d) ^ (1 / κ₃)) = 0 := by
        unfold Gamma6
        refine Finset.sum_eq_zero fun p₁ hp₁ => ?_
        exfalso; have := (mem_siftBand.mp hp₁).2.2.2; linarith
      rw [hG, mul_zero]
    rw [hlhs, intervalIntegral.integral_same, zero_add]
    exact mul_nonneg hε.le (Theta_nonneg (by omega) spec)
  · have hs'0 : 0 < s' := by linarith
    have hk10 : 0 < κ₁ := by linarith
    have hk20 : 0 < κ₂ := by linarith
    have hk30 : 0 < κ₃ := by linarith
    have ha₁ : 1 / 5 ≤ 1 / s' := one_div_le_one_div_of_le hs'0 hs'
    have hab₁ : 1 / s' < 1 / κ₁ := one_div_lt_one_div_of_lt hk10 hk1s'_lt
    have ha₂ : 1 / 5 ≤ 1 / κ₂ := one_div_le_one_div_of_le hk20 (by linarith)
    have hab₂ : 1 / κ₂ < 1 / κ₃ := one_div_lt_one_div_of_lt hk30 hk32
    have hb1a2 : 1 / κ₁ ≤ 1 / κ₂ := one_div_le_one_div_of_le hk20 hk21.le
    have h1_mul : 1 ≤ s' * (1 - 1 / κ₁ - 1 / κ₃) := by
      have : s' * (1 - 1 / κ₁ - 1 / κ₃) = s' - s' / κ₁ - s' / κ₃ := by ring
      linarith
    have hb12 : 1 / κ₁ + 1 / κ₃ ≤ 4 / 5 := by
      have h15 : 1 / 5 ≤ 1 - 1 / κ₁ - 1 / κ₃ := by nlinarith only [h1_mul, hs'0, hs']
      linarith
    have h3_hi : s' * (1 - 1 / s' - 1 / κ₂) ≤ 3 := by
      have h1' : 1 ≤ s' / κ₂ := (one_le_div hk20).mpr (by linarith)
      have heq : s' * (1 - 1 / s' - 1 / κ₂) = s' - 1 - s' / κ₂ := by field_simp [hs'0.ne', hk20.ne']
      linarith
    have hf_mono : MonotoneOn (fun s => A_sieve s - H_kN (k + 2) N₀_ref s) (Set.Icc 1 10) :=
      A_sub_H_kN_monotoneOn (k + 2) N₀_ref
    have hf_nn : ∀ s ∈ Set.Icc (1 : ℝ) 10, 0 ≤ A_sieve s - H_kN (k + 2) N₀_ref s := fun _ hs =>
      A_sub_H_kN_nonneg (k + 2) N₀_ref hs.1 hs.2
    have hM : 0 < A_sieve 10 - H_kN (k + 2) N₀_ref 10 + 1 := by
      have := hf_nn 10 ⟨by norm_num, le_rfl⟩; linarith
    have hf_bd : ∀ s ∈ Set.Icc (1 : ℝ) 10,
        0 ≤ A_sieve s - H_kN (k + 2) N₀_ref s ∧
          A_sieve s - H_kN (k + 2) N₀_ref s ≤ A_sieve 10 - H_kN (k + 2) N₀_ref 10 + 1 := fun s hs =>
      ⟨hf_nn s hs, by have := hf_mono hs ⟨by norm_num, le_rfl⟩ hs.2; linarith⟩
    obtain ⟨N₁, hN₁4, hmain⟩ := sum_twoPrime_rect_engine k N₀_ref
      (a₁ := 1 / s') (b₁ := 1 / κ₁) (a₂ := 1 / κ₂) (b₂ := 1 / κ₃) (C_sh := 275)
      ha₁ hab₁ ha₂ hab₂ hb1a2 hb12 (by norm_num) hε
      (fun N d _ => (dBar N d) ^ (1 / s'))
      (fun t u => s' * (1 - t - u))
      (fun N Vbar j m => s_hi_fix k N Vbar (1 / s') (1 / κ₂) s' j m)
      (fun t ht u hu => ⟨by
          have : s' * (1 - 1 / κ₁ - 1 / κ₃) ≤ s' * (1 - t - u) :=
            mul_le_mul_of_nonneg_left (by linarith [ht.2, hu.2]) hs'0.le
          linarith,
        by
          have : s' * (1 - t - u) ≤ s' * (1 - 1 / s' - 1 / κ₂) :=
            mul_le_mul_of_nonneg_left (by linarith [ht.1, hu.1]) hs'0.le
          linarith⟩)
      (fun _ _ _ _ _ _ h12 => mul_le_mul_of_nonneg_left (by linarith) hs'0.le)
      (fun _ _ _ _ _ _ h12 => mul_le_mul_of_nonneg_left (by linarith) hs'0.le)
      (fun N hN4 spec δ _ _ hgr j hj m hm =>
        s_hi_fix_bounds (by omega) ha₁ hab₁ ha₂ hab₂ hs'0 hs' h1_mul spec hgr hj hm)
      (fun N d p₁ p₂ hN4 spec δ _ _ hgr hd hw j hj m hm hp₁ hp₂ =>
        s_hi_fix_cutoff_le (by omega) ha₁ hab₁ ha₂ hab₂ hs'0 hs' h1_mul spec hgr hd hw hj hm hp₁ hp₂)
      (fun N d p₁ p₂ hN4 spec δ _ _ hgr hw j hj m hm hp₁ hp₂ =>
        s_hi_fix_gap_le (by omega) hb12 hs'0 hs' spec hgr hw hj hm hp₁ hp₂)
      (fun δ hδ0 hδ10 =>
        inner_fix_continuousOn (f := fun s => A_sieve s - H_kN (k + 2) N₀_ref s) (l := fun _ => 1 / κ₂)
          ha₁ hab₁.le ha₂ hb12 hs'0 h1_mul h3_hi hδ0
          (hδ10.trans (by norm_num)) hM hf_mono hf_bd (fun _ _ => by simp)
          (fun _ _ => le_rfl) (fun _ _ => hab₂.le))
      (fun δ hδ0 hδ10 t ht =>
        inner_fix_shift_le (f := fun s => A_sieve s - H_kN (k + 2) N₀_ref s)
          ha₁ ha₂ hb12 (by linarith) h1_mul h3_hi hδ0 hδ10 hM hf_mono hf_bd
          ht le_rfl hab₂.le)
    refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
    unfold Gamma6
    have h := hmain N hN hEven spec
    have heq : (∫ t in (1 / s')..(1 / κ₁), (1 / t) *
          ∫ u in (1 / κ₂)..(1 / κ₃), (1 - H_kN (k + 2) N₀_ref (s' * (1 - t - u))) / (u * (1 - t - u))) =
        ∫ t in (1 / s')..(1 / κ₁), (1 / t) *
          ∫ u in (1 / κ₂)..(1 / κ₃), (1 - H_kN (k + 2) N₀_ref (s' - s' * t - s' * u)) / (u * (1 - t - u)) := by
      refine intervalIntegral.integral_congr fun t _ =>
        congrArg ((1 / t) * ·) (intervalIntegral.integral_congr fun u _ => ?_)
      have hmul : s' * (1 - t - u) = s' - s' * t - s' * u := by ring
      rw [hmul]
    rw [heq] at h
    exact h

/-- Wu (2004) Lemma 5.2, equation (5.17): two-prime variable-level triangle upper bound for `Gamma7`. -/
theorem sum_Gamma7_upper (k N₀_ref : ℕ) {s' κ₁ ε : ℝ}
    (hk1 : 3 ≤ κ₁) (hk1s' : κ₁ ≤ s') (hs' : s' ≤ 5) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma7 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / κ₁)) ≤
      ((∫ t in (1 / s')..(1 / κ₁), (1 / t) *
          ∫ u in t..(1 / κ₁),
            (1 - H_kN (k + 2) N₀_ref ((1 - t - u) / t)) / (u * (1 - t - u))) + ε) *
        Theta N spec.Vs := by
  rcases eq_or_lt_of_le hk1s' with rfl | hk1s'_lt
  · refine ⟨4, le_rfl, fun N hN _ spec => ?_⟩
    have hlhs : ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma7 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₁)) = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      have hG : Gamma7 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₁)) = 0 := by
        unfold Gamma7
        refine Finset.sum_eq_zero fun p₁ hp₁ => ?_
        exfalso; have := (mem_siftBand.mp hp₁).2.2.2; linarith
      rw [hG, mul_zero]
    rw [hlhs, intervalIntegral.integral_same, zero_add]
    exact mul_nonneg hε.le (Theta_nonneg (by omega) spec)
  · have hs'0 : 0 < s' := by linarith
    have hk10 : 0 < κ₁ := by linarith
    have ha : 1 / 5 ≤ 1 / s' := one_div_le_one_div_of_le hs'0 hs'
    have hab : 1 / s' < 1 / κ₁ := one_div_lt_one_div_of_lt hk10 hk1s'_lt
    have hb : 2 * (1 / κ₁) ≤ 4 / 5 := by
      have : 1 / κ₁ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk1
      linarith
    have h1_lo : 1 ≤ (1 - 1 / κ₁ - 1 / κ₁) / (1 / κ₁) := by
      have : (1 - 1 / κ₁ - 1 / κ₁) / (1 / κ₁) = κ₁ - 2 := by field_simp [hk10.ne']; ring
      linarith
    have h3_hi : (1 - 1 / s' - 1 / s') / (1 / s') ≤ 3 := by
      have : (1 - 1 / s' - 1 / s') / (1 / s') = s' - 2 := by field_simp [hs'0.ne']; ring
      linarith
    have hf_mono : MonotoneOn (fun s => A_sieve s - H_kN (k + 2) N₀_ref s) (Set.Icc 1 10) :=
      A_sub_H_kN_monotoneOn (k + 2) N₀_ref
    have hf_nn : ∀ s ∈ Set.Icc (1 : ℝ) 10, 0 ≤ A_sieve s - H_kN (k + 2) N₀_ref s := fun _ hs =>
      A_sub_H_kN_nonneg (k + 2) N₀_ref hs.1 hs.2
    have hM : 0 < A_sieve 10 - H_kN (k + 2) N₀_ref 10 + 1 := by
      have := hf_nn 10 ⟨by norm_num, le_rfl⟩; linarith
    have hf_bd : ∀ s ∈ Set.Icc (1 : ℝ) 10,
        0 ≤ A_sieve s - H_kN (k + 2) N₀_ref s ∧
          A_sieve s - H_kN (k + 2) N₀_ref s ≤ A_sieve 10 - H_kN (k + 2) N₀_ref 10 + 1 := fun s hs =>
      ⟨hf_nn s hs, by have := hf_mono hs ⟨by norm_num, le_rfl⟩ hs.2; linarith⟩
    obtain ⟨N₁, hN₁4, hmain⟩ := sum_twoPrime_tri_engine k N₀_ref (a := 1 / s') (b := 1 / κ₁)
      (C_sh := 15) ha hab hb (by norm_num) hε
      (fun _ _ p₁ => (p₁ : ℝ))
      (fun t u => (1 - t - u) / t)
      (fun N Vbar j m => s_hi_var k N Vbar (1 / s') (1 / s') j m)
      (fun t ht u hu => ⟨by
          have h1 : (1 - 1 / κ₁ - 1 / κ₁) / (1 / κ₁) ≤ (1 - t - u) / t := by
            rw [div_le_div_iff₀ (by positivity) (by linarith [ha, ht.1])]
            have hnb : 0 ≤ 1 - 1 / κ₁ := by linarith [hb]
            nlinarith only [ht.2, hu.2, hnb, ha, ht.1]
          linarith,
        by
          have h2 : (1 - t - u) / t ≤ (1 - 1 / s' - 1 / s') / (1 / s') := by
            rw [div_le_div_iff₀ (by linarith [ha, ht.1]) (by positivity)]
            have hna : 0 ≤ 1 - 1 / s' := by linarith [hab, hb]
            nlinarith only [ht.1, hu.1, hna, ha]
          linarith⟩)
      (fun t₁ t₂ u ha1 h12 h2u hub => by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        have hnu : 0 ≤ 1 - u := by linarith [hb]
        nlinarith only [h12, hnu])
      (fun t u₁ u₂ hat _ h12 _ => div_le_div_of_nonneg_right (by linarith) (by linarith))
      (fun N hN4 spec δ _ hδ10 hgr j hj m hm =>
        s_hi_var_bounds (by omega) ha hab h1_lo (hδ10.trans (by norm_num)) spec hgr hj hm)
      (fun N d p₁ p₂ hN4 spec δ _ hδ10 hgr hd hw j hj m hm hp₁ hp₂ =>
        s_hi_var_cutoff_le (by omega) ha hab h1_lo (hδ10.trans (by norm_num)) spec hgr hd hw hj hm hp₁ hp₂)
      (fun N d p₁ p₂ hN4 spec δ _ _ hgr hw j hj m hm hp₁ hp₂ =>
        s_hi_var_gap_le (by omega) ha (by linarith) spec hgr hw hj hm hp₁ hp₂)
      (fun δ hδ0 hδ10 =>
        inner_var_continuousOn (f := fun s => A_sieve s - H_kN (k + 2) N₀_ref s) (l := fun t => t)
          ha hab.le ha hab.le (by linarith) h1_lo h3_hi hδ0
          (hδ10.trans (by norm_num)) hM hf_mono hf_bd (fun _ _ => le_rfl)
          (fun t ht => ht.1) (fun t ht => ht.2))
      (fun δ hδ0 hδ10 t ht =>
        inner_var_shift_le (f := fun s => A_sieve s - H_kN (k + 2) N₀_ref s)
          ha ha hab.le (by linarith) h1_lo h3_hi hδ0
          (hδ10.trans (by norm_num)) hM hf_mono hf_bd ht ht.1 ht.2)
    refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
    unfold Gamma7
    exact hmain N hN hEven spec

/-- Wu (2004) Lemma 5.2, equation (5.18): two-prime variable-level rectangle upper bound for `Gamma8`. -/
theorem sum_Gamma8_upper (k N₀_ref : ℕ) {s' κ₁ κ₂ ε : ℝ}
    (hk2 : 2 < κ₂) (hk21 : κ₂ < κ₁) (hk1s' : κ₁ ≤ s') (hs' : s' ≤ 5)
    (h1 : 1 ≤ κ₁ - κ₁ / κ₂ - 1) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma8 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) ≤
      ((∫ t in (1 / s')..(1 / κ₁), (1 / t) *
          ∫ u in (1 / κ₁)..(1 / κ₂),
            (1 - H_kN (k + 2) N₀_ref ((1 - t - u) / t)) / (u * (1 - t - u))) + ε) *
        Theta N spec.Vs := by
  rcases eq_or_lt_of_le hk1s' with rfl | hk1s'_lt
  · refine ⟨4, le_rfl, fun N hN _ spec => ?_⟩
    have hlhs : ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        Gamma8 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      have hG : Gamma8 N d ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₁)) ((dBar N d) ^ (1 / κ₂)) = 0 := by
        unfold Gamma8
        refine Finset.sum_eq_zero fun p₁ hp₁ => ?_
        exfalso; have := (mem_siftBand.mp hp₁).2.2.2; linarith
      rw [hG, mul_zero]
    rw [hlhs, intervalIntegral.integral_same, zero_add]
    exact mul_nonneg hε.le (Theta_nonneg (by omega) spec)
  · have hs'0 : 0 < s' := by linarith
    have hk10 : 0 < κ₁ := by linarith
    have hk20 : 0 < κ₂ := by linarith
    have ha₁ : 1 / 5 ≤ 1 / s' := one_div_le_one_div_of_le hs'0 hs'
    have hab₁ : 1 / s' < 1 / κ₁ := one_div_lt_one_div_of_lt hk10 hk1s'_lt
    have ha₂ : 1 / 5 ≤ 1 / κ₁ := one_div_le_one_div_of_le hk10 (by linarith)
    have hab₂ : 1 / κ₁ < 1 / κ₂ := one_div_lt_one_div_of_lt hk20 hk21
    have h1_lo : 1 ≤ (1 - 1 / κ₁ - 1 / κ₂) / (1 / κ₁) := by
      have : (1 - 1 / κ₁ - 1 / κ₂) / (1 / κ₁) = κ₁ - κ₁ / κ₂ - 1 := by field_simp [hk10.ne', hk20.ne']; ring
      linarith
    have hb12 : 1 / κ₁ + 1 / κ₂ ≤ 4 / 5 := by
      have hge : 1 / κ₁ ≤ 1 - 1 / κ₁ - 1 / κ₂ := (one_le_div (by positivity)).mp h1_lo
      linarith
    have h3_hi : (1 - 1 / s' - 1 / κ₁) / (1 / s') ≤ 3 := by
      have h1' : 1 ≤ s' / κ₁ := (one_le_div hk10).mpr hk1s'_lt.le
      have : (1 - 1 / s' - 1 / κ₁) / (1 / s') = s' - 1 - s' / κ₁ := by field_simp [hs'0.ne', hk10.ne']
      linarith
    have hf_mono : MonotoneOn (fun s => A_sieve s - H_kN (k + 2) N₀_ref s) (Set.Icc 1 10) :=
      A_sub_H_kN_monotoneOn (k + 2) N₀_ref
    have hf_nn : ∀ s ∈ Set.Icc (1 : ℝ) 10, 0 ≤ A_sieve s - H_kN (k + 2) N₀_ref s := fun _ hs =>
      A_sub_H_kN_nonneg (k + 2) N₀_ref hs.1 hs.2
    have hM : 0 < A_sieve 10 - H_kN (k + 2) N₀_ref 10 + 1 := by
      have := hf_nn 10 ⟨by norm_num, le_rfl⟩; linarith
    have hf_bd : ∀ s ∈ Set.Icc (1 : ℝ) 10,
        0 ≤ A_sieve s - H_kN (k + 2) N₀_ref s ∧
          A_sieve s - H_kN (k + 2) N₀_ref s ≤ A_sieve 10 - H_kN (k + 2) N₀_ref 10 + 1 := fun s hs =>
      ⟨hf_nn s hs, by have := hf_mono hs ⟨by norm_num, le_rfl⟩ hs.2; linarith⟩
    obtain ⟨N₁, hN₁4, hmain⟩ := sum_twoPrime_rect_engine k N₀_ref
      (a₁ := 1 / s') (b₁ := 1 / κ₁) (a₂ := 1 / κ₁) (b₂ := 1 / κ₂) (C_sh := 15)
      ha₁ hab₁ ha₂ hab₂ le_rfl hb12 (by norm_num) hε
      (fun _ _ p₁ => (p₁ : ℝ))
      (fun t u => (1 - t - u) / t)
      (fun N Vbar j m => s_hi_var k N Vbar (1 / s') (1 / κ₁) j m)
      (fun t ht u hu => ⟨by
          have h1 : (1 - 1 / κ₁ - 1 / κ₂) / (1 / κ₁) ≤ (1 - t - u) / t := by
            rw [div_le_div_iff₀ (by positivity) (by linarith [ha₁, ht.1])]
            have hnb : 0 ≤ 1 - 1 / κ₂ := by linarith [ha₂, hb12]
            nlinarith only [ht.2, hu.2, hnb, ha₁, ht.1]
          linarith,
        by
          have h2 : (1 - t - u) / t ≤ (1 - 1 / s' - 1 / κ₁) / (1 / s') := by
            rw [div_le_div_iff₀ (by linarith [ha₁, ht.1]) (by positivity)]
            have hna : 0 ≤ 1 - 1 / κ₁ := by linarith [ha₂, hab₂, hb12]
            nlinarith only [ht.1, hu.1, hna, ha₁]
          linarith⟩)
      (fun u hu t₁ ht₁ t₂ ht₂ h12 => by
        rw [div_le_div_iff₀ (by linarith [ha₁, ht₂.1]) (by linarith [ha₁, ht₁.1])]
        have hnu : 0 ≤ 1 - u := by linarith [hu.2, ha₂, hb12]
        nlinarith only [h12, hnu])
      (fun t ht u₁ _ u₂ _ h12 => div_le_div_of_nonneg_right (by linarith) (by linarith [ha₁, ht.1]))
      (fun N hN4 spec δ _ hδ10 hgr j hj m hm =>
        s_hi_var_bounds (by omega) ha₁ hab₁ h1_lo (hδ10.trans (by norm_num)) spec hgr hj hm)
      (fun N d p₁ p₂ hN4 spec δ _ hδ10 hgr hd hw j hj m hm hp₁ hp₂ =>
        s_hi_var_cutoff_le (by omega) ha₁ hab₁ h1_lo (hδ10.trans (by norm_num)) spec hgr hd hw hj hm hp₁ hp₂)
      (fun N d p₁ p₂ hN4 spec δ _ _ hgr hw j hj m hm hp₁ hp₂ =>
        s_hi_var_gap_le (by omega) ha₁ (by linarith) spec hgr hw hj hm hp₁ hp₂)
      (fun δ hδ0 hδ10 =>
        inner_var_continuousOn (f := fun s => A_sieve s - H_kN (k + 2) N₀_ref s) (l := fun _ => 1 / κ₁)
          ha₁ hab₁.le ha₂ hab₂.le hb12 h1_lo h3_hi hδ0
          (hδ10.trans (by norm_num)) hM hf_mono hf_bd (fun _ _ => by simp)
          (fun _ _ => le_rfl) (fun _ _ => hab₂.le))
      (fun δ hδ0 hδ10 t ht =>
        inner_var_shift_le (f := fun s => A_sieve s - H_kN (k + 2) N₀_ref s)
          ha₁ ha₂ hab₂.le hb12 h1_lo h3_hi hδ0
          (hδ10.trans (by norm_num)) hM hf_mono hf_bd ht le_rfl hab₂.le)
    refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
    unfold Gamma8
    exact hmain N hN hEven spec

end Chen1978
