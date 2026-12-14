import Conjectures.Goldbach.Fkm2014KloostermanSumOverPrimesCancellation.KloostermanBounds

-- Adapted from Fkm2014KloostermanSumOverPrimesCancellation/KloostermanBounds.lean at 20cc8a5a in goldbach-proofs.
-- Apache License 2.0, see LICENSE at repository root.
-- The product is unrestricted and the second cutoff is truncated at p.

namespace KmsFkm.Medium
open Fkm2014Kl Finset KcSqrtLogInterval KcSqrtLogCutoff

lemma long_I2_hyperbola {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    (X' N₁ N₁' N₂ N₂' T : ℕ) (hN₁ : 1 ≤ N₁) (hN₁' : N₁' ≤ p) (hdyad : N₁' ≤ 2 * N₁)
    (hN₂' : N₂' ≤ p)
    (hT : 1 ≤ T)
    (useLog : Bool)
    {C_d ε : ℝ} (hCd : 0 < C_d) (hε : 0 < ε)
    (hDiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C_d * (m : ℝ) ^ ε) :
    ‖∑ n₁ ∈ Finset.Ico N₁ N₁',
        (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
          ∑ n₂ ∈ (Finset.Ico N₂ N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
            normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
      (1 + 2 * Real.log (p : ℝ)) *
        (4 * C_d * (p : ℝ) ^ (2 * ε) *
          ((((N₁' - N₁ : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
            (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
          2 * (((N₁' - N₁ : ℕ) : ℝ) * ((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
            (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2))) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  rcases le_or_gt N₂' N₂ with hle2 | hlt2
  · have hemp2 : Finset.Ico N₂ N₂' = ∅ := Finset.Ico_eq_empty (by omega)
    simp only [hemp2, Finset.filter_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, norm_zero]
    positivity
  rcases le_or_gt N₁' N₁ with hle | hlt
  · have hemp : Finset.Ico N₁ N₁' = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  · let L₁ := N₁' - N₁
    let step := (L₁ + T - 1) / T
    have hstep_pos : 1 ≤ step := by
      dsimp only [step, L₁]
      exact Nat.div_pos (by omega) hT
    have hstep_le : (step : ℝ) ≤ (L₁ : ℝ) / (T : ℝ) + 1 := by
      have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
      have h1 : step * T ≤ L₁ + T - 1 := Nat.div_mul_le_self (L₁ + T - 1) T
      have h2 : (step : ℝ) * (T : ℝ) ≤ (L₁ : ℝ) + (T : ℝ) := by
        exact_mod_cast le_trans h1 (by omega)
      have h3 : ((step : ℝ) - 1) * (T : ℝ) ≤ (L₁ : ℝ) := by linarith
      have h4 : (step : ℝ) - 1 ≤ (L₁ : ℝ) / (T : ℝ) := (le_div_iff₀ hTR).mpr h3
      linarith
    let subL : ℕ → ℕ := fun s => min N₁' (N₁ + s * step)
    have hsubL_mono : ∀ s₁ s₂, s₁ ≤ s₂ → subL s₁ ≤ subL s₂ := by
      intro s₁ s₂ h12; dsimp only [subL]
      exact min_le_min_left N₁' (Nat.add_le_add_left (Nat.mul_le_mul_right step h12) N₁)
    have hsubL_zero : subL 0 = N₁ := by dsimp only [subL]; omega
    have hsubL_T : subL T = N₁' := by
      dsimp only [subL]
      have hTmul : L₁ ≤ T * step := by
        dsimp only [step]
        have h1 : T * ((L₁ + T - 1) / T) + (L₁ + T - 1) % T = L₁ + T - 1 := Nat.div_add_mod (L₁ + T - 1) T
        have h2 : (L₁ + T - 1) % T < T := Nat.mod_lt (L₁ + T - 1) hT
        omega
      exact min_eq_left (by omega)
    have hpart : ∀ f : ℕ → ℂ, ∑ n₁ ∈ Finset.Ico N₁ N₁', f n₁ =
        ∑ s ∈ Finset.range T, ∑ n₁ ∈ Finset.Ico (subL s) (subL (s + 1)), f n₁ := by
      intro f
      have hind : ∀ k : ℕ, ∑ s ∈ Finset.range k, ∑ n₁ ∈ Finset.Ico (subL s) (subL (s + 1)), f n₁ =
          ∑ n₁ ∈ Finset.Ico (subL 0) (subL k), f n₁ := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          exact Finset.sum_Ico_consecutive f (hsubL_mono 0 m (Nat.zero_le m))
            (hsubL_mono m (m + 1) (Nat.le_succ m))
      rw [hind T, hsubL_zero, hsubL_T]
    rw [hpart]
    refine le_trans (norm_sum_le _ _) ?_
    have hper_s : ∀ s ∈ Finset.range T,
        ‖∑ n₁ ∈ Finset.Ico (subL s) (subL (s + 1)),
          (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
            ∑ n₂ ∈ (Finset.Ico N₂ N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
              normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
        (1 + 2 * Real.log (p : ℝ)) *
          (4 * C_d * (p : ℝ) ^ (2 * ε) *
            ((((subL (s + 1) - subL s : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
              Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
            2 * (((subL (s + 1) - subL s : ℕ) : ℝ) * ((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
              (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2))) := by
      intro s _
      let Ls := subL s
      let Rs := subL (s + 1)
      rcases le_or_gt Rs Ls with hRle | hRlt
      · have hemp : Finset.Ico Ls Rs = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, norm_zero]
        positivity
      · let Us := max N₂ (min N₂' (X' / (Rs - 1) + 1))
        have hUs_le : Us ≤ N₂' := by dsimp only [Us]; omega
        have hUs_ge : N₂ ≤ Us := le_max_left _ _
        have hsplit_inner : ∀ n₁ ∈ Finset.Ico Ls Rs,
            ∑ n₂ ∈ (Finset.Ico N₂ N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
              normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p)) =
            (∑ n₂ ∈ Finset.Ico N₂ Us, normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))) +
            (∑ n₂ ∈ (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
              normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))) := by
          intro n₁ hn₁
          have hn₁I := Finset.mem_Ico.mp hn₁
          have hdisj : Disjoint (Finset.Ico N₂ Us)
              ((Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X')) := by
            rw [Finset.disjoint_left]
            intro n₂ h1 h2
            have := (Finset.mem_Ico.mp h1).2
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
            omega
          rw [← Finset.sum_union hdisj]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext n₂
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
          constructor
          · rintro ⟨⟨h1, h2⟩, hmul⟩
            by_cases hltU : n₂ < Us
            · exact Or.inl ⟨h1, hltU⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hmul⟩
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, hmul⟩)
            · refine ⟨⟨h1, by omega⟩, ?_⟩
              have h2' : n₂ < X' / (Rs - 1) + 1 := by dsimp only [Us] at h2; omega
              have hle_div : n₂ ≤ X' / (Rs - 1) := by omega
              have hRs1 : 1 ≤ Rs - 1 := by
                have : N₁ ≤ Ls := by dsimp only [Ls, subL]; omega
                omega
              calc n₁ * n₂ ≤ (Rs - 1) * n₂ := Nat.mul_le_mul_right n₂ (by omega)
                _ ≤ (Rs - 1) * (X' / (Rs - 1)) := Nat.mul_le_mul_left (Rs - 1) hle_div
                _ ≤ X' := Nat.mul_div_le X' (Rs - 1)
            · exact ⟨⟨by omega, h2⟩, hmul⟩
        have hsplit_outer : ∑ n₁ ∈ Finset.Ico Ls Rs,
              (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ n₂ ∈ (Finset.Ico N₂ N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
                  normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p)) =
            (∑ n₁ ∈ Finset.Ico Ls Rs,
              (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ n₂ ∈ Finset.Ico N₂ Us, normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))) +
            (∑ n₁ ∈ Finset.Ico Ls Rs,
              (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ n₂ ∈ (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
                  normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun n₁ hn₁ => ?_)
          rw [hsplit_inner n₁ hn₁, mul_add]
        rw [hsplit_outer]
        refine le_trans (norm_add_le _ _) ?_
        have hLs_ge : N₁ ≤ Ls := by dsimp only [Ls, subL]; omega
        have hRs_le : Rs ≤ N₁' := by dsimp only [Rs, subL]; exact Nat.min_le_left _ _
        have hmain_bd : ‖∑ n₁ ∈ Finset.Ico Ls Rs,
              (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ n₂ ∈ Finset.Ico N₂ Us, normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
            (1 + 2 * Real.log (p : ℝ)) *
              (4 * C_d * (p : ℝ) ^ (2 * ε) *
                ((((Rs - Ls : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
                  Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)))) := by
          have hrect_t : ∀ t ∈ Finset.Icc Ls Rs,
              ‖∑ n₁ ∈ Finset.Ico Ls t,
                ∑ n₂ ∈ Finset.Ico N₂ Us, normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
              4 * C_d * (p : ℝ) ^ (2 * ε) *
                ((((Rs - Ls : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
                  Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) := by
            intro t ht
            have htI := Finset.mem_Icc.mp ht
            refine le_trans (type_I2_rect_bound hc Ls t N₂ Us (by omega) (by omega) (by omega) hCd hε hDiv) ?_
            have ht_sub : ((t - Ls : ℕ) : ℝ) ≤ ((Rs - Ls : ℕ) : ℝ) := by exact_mod_cast (show t - Ls ≤ Rs - Ls by omega)
            have hU_sub : ((Us - N₂ : ℕ) : ℝ) ≤ ((N₂' - N₂ : ℕ) : ℝ) := by exact_mod_cast (show Us - N₂ ≤ N₂' - N₂ by omega)
            gcongr
          cases useLog
          · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
            refine le_trans (hrect_t Rs (Finset.mem_Icc.mpr ⟨hRlt.le, le_rfl⟩)) ?_
            have h1 : (1 : ℝ) ≤ 1 + 2 * Real.log (p : ℝ) := by linarith
            calc _ = 1 * _ := (one_mul _).symm
              _ ≤ (1 + 2 * Real.log (p : ℝ)) * _ := mul_le_mul_of_nonneg_right h1 (by positivity)
          · simp only [↓reduceIte]
            have hab := abel_log_bound Ls Rs (p : ℝ)
              (fun n₁ => ∑ n₂ ∈ Finset.Ico N₂ Us, normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p)))
              (4 * C_d * (p : ℝ) ^ (2 * ε) *
                ((((Rs - Ls : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
                  Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))))
              (by omega) hp_ge1
              (fun n₁ hn₁ => by have := (Finset.mem_Ico.mp hn₁).2; exact_mod_cast (show n₁ ≤ p by omega))
              (by positivity) hrect_t
            refine le_trans hab ?_
            have h1 : 2 * Real.log (p : ℝ) ≤ 1 + 2 * Real.log (p : ℝ) := by linarith
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have hbdry_bd : ‖∑ n₁ ∈ Finset.Ico Ls Rs,
              (if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ n₂ ∈ (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
                  normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
            (1 + 2 * Real.log (p : ℝ)) *
              (2 * (((Rs - Ls : ℕ) : ℝ) * ((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
                (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2))) := by
          refine le_trans (norm_sum_le _ _) ?_
          have hper_n₁ : ∀ n₁ ∈ Finset.Ico Ls Rs,
              ‖(if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1) *
                ∑ n₂ ∈ (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
                  normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
              (1 + 2 * Real.log (p : ℝ)) *
                (2 * ((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) + (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2)) := by
            intro n₁ hn₁
            have hn₁I := Finset.mem_Ico.mp hn₁
            rw [norm_mul]
            have hw : ‖(if useLog then ((Real.log (n₁ : ℝ) : ℝ) : ℂ) else 1)‖ ≤ 1 + 2 * Real.log (p : ℝ) := by
              cases useLog
              · simp only [Bool.false_eq_true, ↓reduceIte, norm_one]; linarith
              · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
                have h1 : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast (show 1 ≤ n₁ by omega)
                have h2 : Real.log (n₁ : ℝ) ≤ Real.log (p : ℝ) :=
                  Real.log_le_log (by linarith) (by exact_mod_cast (show n₁ ≤ p by omega))
                rw [abs_of_nonneg (Real.log_nonneg h1)]; linarith
            have hinner_n₂ : ‖∑ n₂ ∈ (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
                  normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
                2 * (((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) + (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2)) := by
              refine le_trans (norm_sum_le _ _) ?_
              have hle2 : ∑ n₂ ∈ (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X'),
                    ‖normKl p (c * (n₁ : ZMod p) * (n₂ : ZMod p))‖ ≤
                  2 * (((Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X')).card : ℝ) := by
                refine le_trans (Finset.sum_le_sum (fun _ _ => norm_normKl_le p _)) ?_
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
              refine le_trans hle2 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
              have hsub_n₂ : (Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X') ⊆
                  Finset.Ico Us (min N₂' (X' / Ls + 1)) := by
                intro n₂ hn₂
                have ⟨hn₂I, hmul⟩ := Finset.mem_filter.mp hn₂
                have ⟨h1, h2⟩ := Finset.mem_Ico.mp hn₂I
                refine Finset.mem_Ico.mpr ⟨h1, Nat.lt_min.mpr ⟨h2, ?_⟩⟩
                have hle_Ls : Ls * n₂ ≤ X' := le_trans (Nat.mul_le_mul_right n₂ hn₁I.1) hmul
                have hdiv_le : n₂ ≤ X' / Ls := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle_Ls)
                omega
              have hcard_nat : ((Finset.Ico Us N₂').filter (fun n₂ => n₁ * n₂ ≤ X')).card ≤
                  min N₂' (X' / Ls + 1) - Us := by
                rw [← Nat.card_Ico]; exact Finset.card_le_card hsub_n₂
              have hdiff_nat : min N₂' (X' / Ls + 1) - Us ≤ X' / Ls - X' / (Rs - 1) := by
                dsimp only [Us]; omega
              have hdiff_real : ((X' / Ls - X' / (Rs - 1) : ℕ) : ℝ) ≤
                  (X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) + (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2 := by
                have hLs_pos : (0 : ℝ) < (Ls : ℝ) := by exact_mod_cast (show 0 < Ls by omega)
                have hRs1_pos : (0 : ℝ) < ((Rs - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < Rs - 1 by omega)
                have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁
                have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
                have hdiv_le : X' / (Rs - 1) ≤ X' / Ls := Nat.div_le_div_left (by omega) (by omega)
                rw [Nat.cast_sub hdiv_le]
                have ha : ((X' / Ls : ℕ) : ℝ) ≤ (X' : ℝ) / (Ls : ℝ) := by
                  rw [le_div_iff₀ hLs_pos]; exact_mod_cast Nat.div_mul_le_self X' Ls
                have hb : (X' : ℝ) / ((Rs - 1 : ℕ) : ℝ) - 1 ≤ ((X' / (Rs - 1) : ℕ) : ℝ) := by
                  rw [sub_le_iff_le_add, div_le_iff₀ hRs1_pos]
                  have h1 := Nat.div_add_mod X' (Rs - 1)
                  have h2 := Nat.mod_lt X' (show 0 < Rs - 1 by omega)
                  have h3 : X' ≤ (X' / (Rs - 1) + 1) * (Rs - 1) := by nlinarith
                  exact_mod_cast h3
                have hsub_diff : (X' : ℝ) / (Ls : ℝ) - (X' : ℝ) / ((Rs - 1 : ℕ) : ℝ) ≤
                    (X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) + (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) := by
                  have hgap : ((Rs - 1 : ℕ) : ℝ) - (Ls : ℝ) ≤ (step : ℝ) := by
                    have h1 : Rs - Ls ≤ step := by
                      dsimp only [Rs, Ls, subL]
                      have : N₁ + (s + 1) * step = N₁ + s * step + step := by ring
                      omega
                    have h2 : Rs - 1 - Ls ≤ step := by omega
                    have h3 : (Rs - 1 : ℕ) - Ls = Rs - 1 - Ls := rfl
                    rw [← Nat.cast_sub (by omega : Ls ≤ Rs - 1)]
                    exact_mod_cast h2
                  have hgap_nn : 0 ≤ ((Rs - 1 : ℕ) : ℝ) - (Ls : ℝ) :=
                    sub_nonneg.mpr (by exact_mod_cast (show Ls ≤ Rs - 1 by omega))
                  have hEq : (X' : ℝ) / (Ls : ℝ) - (X' : ℝ) / ((Rs - 1 : ℕ) : ℝ) =
                      (X' : ℝ) * (((Rs - 1 : ℕ) : ℝ) - (Ls : ℝ)) / ((Ls : ℝ) * ((Rs - 1 : ℕ) : ℝ)) := by
                    field_simp [hLs_pos.ne', hRs1_pos.ne']
                  rw [hEq]
                  have hden : (N₁ : ℝ) * (N₁ : ℝ) ≤ (Ls : ℝ) * ((Rs - 1 : ℕ) : ℝ) := by
                    have h1 : (N₁ : ℝ) ≤ (Ls : ℝ) := by exact_mod_cast hLs_ge
                    have h2 : (N₁ : ℝ) ≤ ((Rs - 1 : ℕ) : ℝ) := by exact_mod_cast (show N₁ ≤ Rs - 1 by omega)
                    exact mul_le_mul h1 h2 hN1_pos.le hLs_pos.le
                  have hnum : (X' : ℝ) * (((Rs - 1 : ℕ) : ℝ) - (Ls : ℝ)) ≤
                      (X' : ℝ) * ((L₁ : ℝ) / (T : ℝ) + 1) :=
                    mul_le_mul_of_nonneg_left (le_trans hgap hstep_le) (Nat.cast_nonneg X')
                  have hL1_le : (L₁ : ℝ) ≤ (N₁ : ℝ) := by dsimp only [L₁]; exact_mod_cast (show N₁' - N₁ ≤ N₁ by omega)
                  have hdiv1 : (X' : ℝ) * (((Rs - 1 : ℕ) : ℝ) - (Ls : ℝ)) / ((Ls : ℝ) * ((Rs - 1 : ℕ) : ℝ)) ≤
                      (X' : ℝ) * ((N₁ : ℝ) / (T : ℝ) + 1) / ((N₁ : ℝ) * (N₁ : ℝ)) := by
                    have hnum2 : (X' : ℝ) * (((Rs - 1 : ℕ) : ℝ) - (Ls : ℝ)) ≤
                        (X' : ℝ) * ((N₁ : ℝ) / (T : ℝ) + 1) :=
                      le_trans hnum (mul_le_mul_of_nonneg_left
                        (add_le_add_left (div_le_div_of_nonneg_right hL1_le hTR.le) 1) (Nat.cast_nonneg X'))
                    exact div_le_div₀ (by positivity) hnum2 (by positivity) hden
                  have halg : (X' : ℝ) * ((N₁ : ℝ) / (T : ℝ) + 1) / ((N₁ : ℝ) * (N₁ : ℝ)) =
                      (X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) + (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) := by
                    field_simp [hN1_pos.ne', hTR.ne']
                  exact halg ▸ hdiv1
                linarith
              exact le_trans (by exact_mod_cast le_trans hcard_nat hdiff_nat) hdiff_real
            exact mul_le_mul hw hinner_n₂ (norm_nonneg _) (by positivity)
          refine le_trans (Finset.sum_le_sum hper_n₁) ?_
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          ring_nf; rfl
        linarith [hmain_bd, hbdry_bd]
    refine le_trans (Finset.sum_le_sum hper_s) ?_
    have hsum_len : ∑ s ∈ Finset.range T, ((subL (s + 1) - subL s : ℕ) : ℝ) = ((N₁' - N₁ : ℕ) : ℝ) := by
      have hind : ∀ k : ℕ, ∑ s ∈ Finset.range k, ((subL (s + 1) - subL s : ℕ) : ℝ) =
          ((subL k - subL 0 : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 := hsubL_mono 0 m (Nat.zero_le m)
          have h2 := hsubL_mono m (m + 1) (Nat.le_succ m)
          rw [← Nat.cast_add]; congr 1; omega
      rw [hind T, hsubL_zero, hsubL_T]
    have hsum_const : ∑ _s ∈ Finset.range T, Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) =
        (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hsimp : ∑ s ∈ Finset.range T, (1 + 2 * Real.log (p : ℝ)) *
          (4 * C_d * (p : ℝ) ^ (2 * ε) *
            ((((subL (s + 1) - subL s : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
              Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
            2 * (((subL (s + 1) - subL s : ℕ) : ℝ) * ((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
              (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2))) =
        (1 + 2 * Real.log (p : ℝ)) *
          (4 * C_d * (p : ℝ) ^ (2 * ε) *
            ((((N₁' - N₁ : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) +
              (T : ℝ) * Real.sqrt (p : ℝ) * (1 + Real.log (p : ℝ))) +
            2 * (((N₁' - N₁ : ℕ) : ℝ) * ((X' : ℝ) / ((N₁ : ℝ) * (T : ℝ)) +
              (X' : ℝ) / ((N₁ : ℝ) * (N₁ : ℝ)) + 2))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply congrArg ((1 + 2 * Real.log (p : ℝ)) * ·)
      apply congrArg₂ (· + ·)
      · rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_const]
        apply congrArg (4 * C_d * (p : ℝ) ^ (2 * ε) * ·)
        apply congrArg₂ (· + ·) _ rfl
        have h1 : ∑ s ∈ Finset.range T,
              (((subL (s + 1) - subL s : ℕ) : ℝ) * ((N₂' - N₂ : ℕ) : ℝ)) / Real.sqrt (p : ℝ) =
            (∑ s ∈ Finset.range T, ((subL (s + 1) - subL s : ℕ) : ℝ)) *
              (((N₂' - N₂ : ℕ) : ℝ) / Real.sqrt (p : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h1, hsum_len]; ring
      · rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_len]
    exact le_of_eq hsimp


lemma long_II_hyperbola {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    (X' : ℕ)
    (I : Finset ℕ) (hI : ∀ m ∈ I, 1 ≤ m ∧ m < p)
    (A B : ℕ) (hBp : B ≤ p)
    (α β : ℕ → ℂ) (M_α M_β : ℝ) (hMα : 0 ≤ M_α) (hMβ : 0 ≤ M_β)
    (hα : ∀ m ∈ I, ‖α m‖ ≤ M_α) (hβ : ∀ n ∈ Finset.Ico A B, ‖β n‖ ≤ M_β) :
    ‖∑ m ∈ I, ∑ n ∈ Finset.Ico A B,
        if m * n ≤ X' then α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)) else 0‖ ≤
      (3 + 2 * Real.log (p : ℝ)) * M_α * M_β *
        (2 * Real.sqrt (I.card : ℝ) * ((Finset.Ico A B).card : ℝ) +
          2 * (I.card : ℝ) * Real.sqrt ((Finset.Ico A B).card : ℝ) *
            (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ))) := by
  have hp : p.Prime := Fact.out
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  let J := Finset.Ico A B
  by_cases hM0 : M_α = 0 ∨ M_β = 0
  · have hzero : ∑ m ∈ I, ∑ n ∈ J,
        (if m * n ≤ X' then α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun m hm => Finset.sum_eq_zero (fun n hn => ?_))
      split_ifs
      · rcases hM0 with h1 | h2
        · have ha0 : α m = 0 := norm_le_zero_iff.mp (h1 ▸ hα m hm)
          rw [ha0, zero_mul, zero_mul]
        · have hb0 : β n = 0 := norm_le_zero_iff.mp (h2 ▸ hβ n hn)
          rw [hb0, mul_zero, zero_mul]
      · rfl
    rw [hzero, norm_zero]
    positivity
  · push Not at hM0
    have hMα_pos : 0 < M_α := lt_of_le_of_ne hMα (Ne.symm hM0.1)
    have hMβ_pos : 0 < M_β := lt_of_le_of_ne hMβ (Ne.symm hM0.2)
    have hT_iff : ∀ m ∈ I, ∀ n ∈ J, (m * n ≤ X' ↔ n < min p (X' / m + 1)) := by
      intro m hm n hn
      have hnlt : n < p := lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hBp
      rw [lt_min_iff, and_iff_right hnlt]
      have hm1 : 0 < m := (hI m hm).1
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hm1, mul_comm]
    have hrew : ∑ m ∈ I, ∑ n ∈ J,
          (if m * n ≤ X' then α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)) else 0) =
        ∑ m ∈ I, ∑ n ∈ J,
          (if n < min p (X' / m + 1) then α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)) else 0) := by
      refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => ?_))
      simp only [hT_iff m hm n hn]
    rw [hrew]
    let Bbound : ℝ := M_α * M_β *
      (2 * Real.sqrt (I.card : ℝ) * (J.card : ℝ) +
        2 * (I.card : ℝ) * Real.sqrt (J.card : ℝ) *
          (p : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (3 + 2 * Real.log (p : ℝ)))
    have hcut := cutoff_le_rectangles I J (q := p)
      (fun n hn => lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hBp)
      (fun m => min p (X' / m + 1))
      (fun m _ => min_le_left _ _)
      (fun m n => α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p)))
      Bbound (by positivity)
      (fun a b ha hb => by
        let α' : ℕ → ℂ := fun m => ((M_α : ℂ)⁻¹) * (a m * α m)
        let β' : ℕ → ℂ := fun n => ((M_β : ℂ)⁻¹) * (b n * β n)
        have hα' : ∀ m ∈ I, ‖α' m‖ ≤ 1 := by
          intro m hm
          dsimp only [α']
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMα_pos,
              norm_mul, inv_mul_le_iff₀ hMα_pos, mul_one]
          calc ‖a m‖ * ‖α m‖ ≤ 1 * M_α := mul_le_mul (ha m hm) (hα m hm) (norm_nonneg _) zero_le_one
            _ = M_α := one_mul M_α
        have hβ' : ∀ n ∈ J, ‖β' n‖ ≤ 1 := by
          intro n hn
          dsimp only [β']
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMβ_pos,
              norm_mul, inv_mul_le_iff₀ hMβ_pos, mul_one]
          calc ‖b n‖ * ‖β n‖ ≤ 1 * M_β := mul_le_mul (hb n hn) (hβ n hn) (norm_nonneg _) zero_le_one
            _ = M_β := one_mul M_β
        have hfact : ∑ m ∈ I, a m * ∑ n ∈ J, b n * (α m * β n * normKl p (c * (m : ZMod p) * (n : ZMod p))) =
            ((M_α : ℂ) * (M_β : ℂ)) *
              ∑ m ∈ I, α' m * ∑ n ∈ J, β' n * normKl p (c * (m : ZMod p) * (n : ZMod p)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          dsimp only [α', β']
          have hMaC : (M_α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMα_pos.ne'
          have hMbC : (M_β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMβ_pos.ne'
          field_simp [hMaC, hMbC]
        rw [hfact, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hMα_pos, abs_of_pos hMβ_pos]
        exact mul_le_mul_of_nonneg_left (type_II_rect_bound hc I hI A B hBp α' β' hα' hβ') (by positivity))
    refine le_trans hcut (le_of_eq ?_)
    dsimp only [Bbound, J]; ring

end KmsFkm.Medium

namespace KmsFkm.Medium

open Fkm2014Kl Finset

variable {p : ℕ} [Fact p.Prime] {c : ZMod p}

lemma sum_residues (p : ℕ) [NeZero p] (f : ZMod p → ℂ) :
    (∑ x ∈ range p, f x) = ∑ y : ZMod p, f y := by
  symm
  refine sum_bij (fun y _ => y.val) ?_ ?_ ?_ ?_
  · exact fun y _ => mem_range.mpr (ZMod.val_lt y)
  · exact fun _ _ _ _ h => ZMod.val_injective p h
  · exact fun x hx => ⟨(x : ZMod p), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hx)⟩
  · exact fun y _ => congrArg f (ZMod.natCast_zmod_val y).symm

lemma whole_period (hc : c ≠ 0) :
    ∑ y ∈ range p, normKl p (c * (y : ZMod p)) = 0 := by
  have h := kl_sum_linear_complete hc 0
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, ite_true] at h
  rw [sum_residues p (fun y => normKl p (c * y))]
  unfold normKl
  rw [← mul_sum, h, mul_zero]

lemma rem_period (hc : c ≠ 0) (B : ℕ) :
    (∑ y ∈ range B, normKl p (c * (y : ZMod p))) =
      ∑ y ∈ range (Nat.mod B p), normKl p (c * (y : ZMod p)) := by
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    by_cases hb : B < p
    · rw [show Nat.mod B p = B from Nat.mod_eq_of_lt hb]
    have hp := (Fact.out : p.Prime).pos
    have hpb : p ≤ B := by omega
    have hs := sum_range_add (fun y => normKl p (c * (y : ZMod p))) p (B - p)
    rw [Nat.add_sub_of_le hpb, whole_period hc, zero_add] at hs
    simp only [Nat.cast_add, ZMod.natCast_self, zero_add] at hs
    rw [hs, show Nat.mod B p = Nat.mod (B - p) p from Nat.mod_eq_sub_mod hpb]
    exact ih (B - p) (by omega)

lemma long_prefix (hc : c ≠ 0) (B : ℕ) :
    ‖∑ y ∈ range B, normKl p (c * (y : ZMod p))‖ ≤
      Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ)) := by
  rw [rem_period hc, ← Nat.Ico_zero_eq_range]
  exact type_I_interval_bound hc 0 _ (Nat.mod_lt B (Fact.out : p.Prime).pos).le

lemma long_interval (hc : c ≠ 0) (A B : ℕ) :
    ‖∑ y ∈ Ico A B, normKl p (c * (y : ZMod p))‖ ≤
      2 * (Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))) := by
  rcases le_total A B with h | h
  · rw [sum_Ico_eq_sub _ h, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (long_prefix hc B) (long_prefix hc A))
  · rw [Ico_eq_empty (not_lt.mpr h), sum_empty, norm_zero]
    have : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
    positivity

lemma long_log_interval (hc : c ≠ 0) {A B : ℕ} (ha : 1 ≤ A)
    (hb : B ≤ p ^ 2 + 1) (hp : 1 ≤ Real.log (p : ℝ)) :
    ‖∑ y ∈ Ico A B, ((Real.log (y : ℝ)) : ℂ) * normKl p (c * (y : ZMod p))‖ ≤
      (1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt p * (3 + 2 * Real.log p) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hg := abel_log_bound A B ((p : ℝ) ^ 2) (fun y => normKl p (c * (y : ZMod p)))
    _ ha (one_le_pow₀ hp1) (fun y hy => by
      have := (mem_Ico.mp hy).2
      exact_mod_cast (show y ≤ p ^ 2 by omega))
    (by positivity : 0 ≤ 2 * (Real.sqrt (p : ℝ) * (3 + 2 * Real.log (p : ℝ))))
    (fun t _ => long_interval hc A t)
  rw [Real.log_pow] at hg
  norm_num only [Nat.cast_ofNat] at hg
  have hsq : 2 * (2 * Real.log (p : ℝ)) * 2 ≤ (1 + 2 * Real.log (p : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (2 * Real.log (p : ℝ) - 1)]
  refine hg.trans ?_
  rw [← mul_assoc, mul_assoc ((1 + 2 * Real.log (p : ℝ)) ^ 2)]
  exact mul_le_mul_of_nonneg_right hsq (by positivity)

lemma long_const_interval (hc : c ≠ 0) (A B r : ℕ) (hr : 1 ≤ r)
    (hrp : r ≤ p ^ 2) (hp : 1 ≤ Real.log (p : ℝ)) :
    ‖∑ y ∈ Ico A B, ((Real.log (r : ℝ)) : ℂ) * normKl p (c * (y : ZMod p))‖ ≤
      (1 + 2 * Real.log (p : ℝ)) ^ 2 * Real.sqrt p * (3 + 2 * Real.log p) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrle := Real.log_le_log (show (0 : ℝ) < r by positivity)
    (show (r : ℝ) ≤ (p : ℝ) ^ 2 by exact_mod_cast hrp)
  rw [Real.log_pow] at hrle
  norm_num only [Nat.cast_ofNat] at hrle
  rw [← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hr1)]
  refine (mul_le_mul_of_nonneg_left (long_interval hc A B) (Real.log_nonneg hr1)).trans ?_
  rw [← mul_assoc, mul_assoc ((1 + 2 * Real.log (p : ℝ)) ^ 2)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Real.log (p : ℝ))]) (by positivity)

end KmsFkm.Medium
