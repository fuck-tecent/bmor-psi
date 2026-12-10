import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.MuF
import Conjectures.Goldbach.R32B2gPliegoForm.LBound
import Conjectures.Goldbach.R32B2gPliegoForm.Expo

/-!
Glue: the exponent `α = (g+1)/(2g+1)` and the configuration mean bound in the form used by the
final assembly.
-/

namespace PliegoGlue

open Finset Real

lemma alpha_facts (g : ℕ) (hg : 2 ≤ g) :
    1 / 2 < ((g : ℝ) + 1) / (2 * g + 1) ∧ ((g : ℝ) + 1) / (2 * g + 1) < 1 ∧
      (g : ℝ) * (2 * (((g : ℝ) + 1) / (2 * g + 1)) - 1) = 1 - ((g : ℝ) + 1) / (2 * g + 1) := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hpos : (0 : ℝ) < 2 * g + 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_one hpos]; linarith
  · field_simp; ring

theorem hM_of (g : ℕ) (hg : 2 ≤ g) : ∃ K : ℝ, ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ u v n : ℕ, 1 ≤ u →
    v < n / 4 →
    ∑ T ∈ (PliegoFn.fam g u v n).image Prod.fst,
        ∏ x ∈ T, PliegoTriples.pw c ((g + 1) / (2 * g + 1)) x ≤
      c * K * PliegoProb.mu (PliegoTriples.pw c ((g + 1) / (2 * g + 1)))
        (PliegoTriples.tri u v n) := by
  obtain ⟨h1, h2, h3⟩ := alpha_facts g hg
  refine ⟨3 * PliegoCfg.KG (((g : ℝ) + 1) / (2 * g + 1)) g 3, ?_⟩
  intro c hc0 hc1 u v n hu hv
  exact PliegoMuF.muF_le hc0.le hc1 h1 h2 g hg h3 hu hv

open PliegoTriples PliegoCfg PliegoCaseB PliegoLBound PliegoExpo PliegoReq

lemma B2R_le {c α : ℝ} (hc0 : 0 ≤ c) (hα0 : 0 ≤ α) (hα1 : α < 1) (u v n : ℕ) (W : Finset ℕ)
    (s : ℕ) (hWs : W.card ≤ s) : B2R c α u v n W ≤ B2b c α u v n s := by
  have h1α : 0 < 1 - α := by linarith
  have hZ : 0 ≤ zeta2 α :=
    tsum_nonneg (fun k => inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg _) _))
  have hSP := SP_le hc0 hα0 hα1 n
  have hSP0 : 0 ≤ SP c α n := Finset.sum_nonneg (fun j _ => PliegoTriSum.pw_nonneg hc0 j)
  have hW : (W.card : ℝ) ≤ s := by exact_mod_cast hWs
  have hW0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  have hV : 0 ≤ c * ((v : ℝ) ^ (1 - α) / (1 - α)) :=
    mul_nonneg hc0 (div_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) h1α.le)
  have hU : 0 ≤ c * (u : ℝ) ^ (-α) := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  have hβ : 0 ≤ c * ((n / 8 : ℕ) : ℝ) ^ (-α) := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  unfold B2R B2b
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have a1 : (4 + 3 * (W.card : ℝ)) * (SP c α n + W.card + 3) ≤
      (4 + 3 * (s : ℝ)) * (c * ((2 * n : ℕ) : ℝ) ^ (1 - α) / (1 - α) + s + 3) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have a2 := mul_le_mul_of_nonneg_right a1 hV
  have a3 : c * (u : ℝ) ^ (-α) * W.card ≤ c * (u : ℝ) ^ (-α) * s :=
    mul_le_mul_of_nonneg_left hW hU
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  have a4 := mul_le_mul_of_nonneg_left (show c * ((n / 8 : ℕ) : ℝ) ^ (-α) * (1 + zeta2 α) *
      (c * ((v : ℝ) ^ (1 - α) / (1 - α))) + 3 * (c * (u : ℝ) ^ (-α) * W.card) ≤
      c * ((n / 8 : ℕ) : ℝ) ^ (-α) * (1 + zeta2 α) *
      (c * ((v : ℝ) ^ (1 - α) / (1 - α))) + 3 * (c * (u : ℝ) ^ (-α) * s) by linarith) hn
  linarith

/-- **The lpexp hypothesis of the final assembly.** -/
theorem hL_of : ∀ g : ℕ, 2 ≤ g → ∀ e : ℝ, 1 / (g : ℝ) < e → e < 1 →
      ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, ∃ N0 : ℕ, ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ n : ℕ, N0 ≤ n →
        2 ≤ PliegoTriples.vv e n ∧ PliegoTriples.vv e n < n / 8 ∧
        ∀ W ⊆ Finset.Icc 1 n, W.Nonempty → W.card ≤ 2 * g + 5 →
          PliegoProb.lpexp (PliegoTriples.pw c ((g + 1) / (2 * g + 1)))
            (PliegoFn.fam g (PliegoTriples.uu e n) (PliegoTriples.vv e n) n) W ≤
              C * (n : ℝ) ^ (-η) := by
  intro g hg e he1 he2
  obtain ⟨η, hη, C, N0, h⟩ := lp_pieces_le g hg e he1 he2
  refine ⟨η, hη, C, N0, ?_⟩
  intro c hc0 hc1 n hn
  obtain ⟨hv2, hv8, hb⟩ := h c hc0.le hc1 n hn
  refine ⟨hv2, hv8, ?_⟩
  intro W hWsub hW hWs
  obtain ⟨a1, a2, a3⟩ := alpha_facts g hg
  have hal : al g = ((g : ℝ) + 1) / (2 * g + 1) := rfl
  rw [hal] at hb
  have hκ0 : 0 < ka g := by unfold ka; have : (0 : ℝ) ≤ g := Nat.cast_nonneg g; positivity
  have hκ1 : ka g < 1 := by
    unfold ka
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    rw [div_lt_one (by positivity)]; linarith
  have hu : 1 ≤ uu e n := by unfold uu; omega
  have hL := lpexp_le hc0.le hc1 a1 a2 g (by omega) a3 hu hv8 W hWsub hW (ss g) hWs (ka g) hκ0 hκ1
  have e1 : PliegoLBound.TT c (((g : ℝ) + 1) / (2 * g + 1)) (uu e n) (vv e n) n (ss g) =
      PliegoExpo.TT c (((g : ℝ) + 1) / (2 * g + 1)) (uu e n) (vv e n) n (ss g) := rfl
  have e2 : PliegoLBound.TT c (((g : ℝ) + 1) / (2 * g + 1)) (uu e n) (vv e n) n (2 * g + 2) =
      PliegoExpo.TT c (((g : ℝ) + 1) / (2 * g + 1)) (uu e n) (vv e n) n (2 * g + 2) := rfl
  have hα0 : (0 : ℝ) ≤ ((g : ℝ) + 1) / (2 * g + 1) := by linarith
  have hZ : 0 ≤ zeta2 (((g : ℝ) + 1) / (2 * g + 1)) :=
    tsum_nonneg (fun k => inv_nonneg.mpr (rpow_nonneg (Nat.cast_nonneg _) _))
  have hK1 := KD_ge_one hα0 a2
  have hK0 : 0 ≤ KD (((g : ℝ) + 1) / (2 * g + 1)) ^ (g + 1) := pow_nonneg (by linarith) _
  have hTT : 0 ≤ PliegoLBound.TT c (((g : ℝ) + 1) / (2 * g + 1)) (uu e n) (vv e n) n (2 * g + 2) := by
    have := TT_mono hc0.le a2 (uu e n) (vv e n) n (le_refl (0 : ℝ))
      (show (0 : ℝ) ≤ 2 * g + 2 by positivity)
    have e0 : PliegoLBound.TT c (((g : ℝ) + 1) / (2 * g + 1)) (uu e n) (vv e n) n 0 = 0 := by
      unfold PliegoLBound.TT; ring
    push_cast at this
    linarith
  have hB1 : KD (((g : ℝ) + 1) / (2 * g + 1)) ^ (g + 1) *
      (2 + zeta2 (((g : ℝ) + 1) / (2 * g + 1)) + 2 * W.card + ((2 * n : ℕ) : ℝ) ^ ka g / ka g) ≤
      B1b (((g : ℝ) + 1) / (2 * g + 1)) (ka g) g (ss g) n := by
    unfold B1b
    apply mul_le_mul_of_nonneg_left _ hK0
    have : (W.card : ℝ) ≤ ss g := by exact_mod_cast hWs
    linarith
  have hB2 := B2R_le hc0.le hα0 a2 (uu e n) (vv e n) n W (ss g) hWs
  have hB20 : 0 ≤ B2R c (((g : ℝ) + 1) / (2 * g + 1)) (uu e n) (vv e n) n W := by
    unfold B2R
    have h1α : 0 < 1 - ((g : ℝ) + 1) / (2 * g + 1) := by linarith
    have hSP0 : 0 ≤ SP c (((g : ℝ) + 1) / (2 * g + 1)) n :=
      Finset.sum_nonneg (fun j _ => (pw_bounds hc0.le hc1 hα0 j).1)
    apply mul_nonneg (sq_nonneg _)
    apply add_nonneg
    · apply mul_nonneg (mul_nonneg (by positivity) (by positivity))
      exact mul_nonneg hc0.le (div_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) h1α.le)
    · apply mul_nonneg (by positivity)
      apply add_nonneg
      · exact mul_nonneg (mul_nonneg (mul_nonneg hc0.le (rpow_nonneg (Nat.cast_nonneg _) _))
          (by linarith)) (mul_nonneg hc0.le (div_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) h1α.le))
      · exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc0.le
          (rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _))
  have k1 := mul_le_mul_of_nonneg_left hB1 hTT
  have k2 := mul_le_mul_of_nonneg_left hB2 hK0
  have k3 : KD (((g : ℝ) + 1) / (2 * g + 1)) ^ (g + 1) *
      B2b c (((g : ℝ) + 1) / (2 * g + 1)) (uu e n) (vv e n) n (ss g) ≤
      3 * KD (((g : ℝ) + 1) / (2 * g + 1)) ^ (g + 1) *
      B2b c (((g : ℝ) + 1) / (2 * g + 1)) (uu e n) (vv e n) n (ss g) := by
    have : 0 ≤ KD (((g : ℝ) + 1) / (2 * g + 1)) ^ (g + 1) *
        B2b c (((g : ℝ) + 1) / (2 * g + 1)) (uu e n) (vv e n) n (ss g) :=
      le_trans (mul_nonneg hK0 hB20) k2
    linarith
  rw [e1, e2] at hL
  rw [e2] at k1
  have hcast : ((ss g : ℕ) : ℝ) = (ss g : ℝ) := rfl
  push_cast at hL hb k1 ⊢
  linarith

end PliegoGlue
