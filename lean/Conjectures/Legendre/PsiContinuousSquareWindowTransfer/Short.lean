import Conjectures.Legendre.PsiContinuousSquareWindowTransfer.Harmonic
import Conjectures.Legendre.PsiContinuousSquareWindowTransfer.Quadratic

noncomputable section
namespace WindowSieve
open Real Finset Filter

lemma castTop : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
lemma logTop : Tendsto (fun M : ℕ => log M) atTop atTop := tendsto_log_atTop.comp castTop

lemma existsCut : ∀ᶠ M : ℕ in atTop, ∃ u : ℕ, 1 ≤ u ∧ u ≤ M ∧
    log M ≤ 16 * total (sieve u) u ∧ (u:ℝ)^2 * log M ≤ (M:ℝ)/16 := by
  have ht : Tendsto (fun M : ℕ => log M / (M:ℝ)^((1:ℝ)/2)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp castTop
  filter_upwards [castTop.eventually (eventually_gt_atTop 1),
    logTop.eventually (eventually_ge_atTop 8),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16))] with M hm hL he
  let y := (M:ℝ)^((1:ℝ)/4)
  let u := ⌊y⌋₊
  have h0 : (0:ℝ) < M := by linarith
  have hy : 1 ≤ y := one_le_rpow hm.le (by norm_num)
  have hu : 1 ≤ u := Nat.le_floor (by simpa using hy)
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hu0 : (0:ℝ) < u := by linarith
  have h1 : (u:ℝ) ≤ y := Nat.floor_le (by linarith)
  have h2 : (u:ℝ) ≤ M := h1.trans (rpow_le_self_of_one_le hm.le (by norm_num))
  refine ⟨u,hu,by exact_mod_cast h2,?_,?_⟩
  · have h3 : y < u+1 := Nat.lt_floor_add_one _
    have h4 := log_le_log (show 0 < y by linarith) (show y ≤ 2*u by linarith)
    unfold y at h4
    rw [log_rpow h0,log_mul (by norm_num) hu0.ne'] at h4
    linarith [harmonicBound hu,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · have h3 : y*y = (M:ℝ)^((1:ℝ)/2) := by
      unfold y
      rw [← rpow_add h0]
      norm_num
    have h4 : (M:ℝ)^((1:ℝ)/2)*(M:ℝ)^((1:ℝ)/2) = M := by
      rw [← rpow_add h0]
      norm_num
    have h5 := (div_lt_iff₀ (rpow_pos_of_pos h0 ((1:ℝ)/2))).mp he
    rw [sq]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_self_le_mul_self hu0.le h1)
      (log_pos hm).le) ?_
    rw [h3]
    linarith [mul_lt_mul_of_pos_left h5 (rpow_pos_of_pos h0 ((1:ℝ)/2))]

lemma short : ∀ᶠ M : ℕ in atTop, ∀ A B : ℕ, M ≤ A → A ≤ B → B ≤ M^4 →
    (∑ p ∈ (Ioc A B).filter Nat.Prime, log p) ≤ 64*((B:ℝ)-A)+(M:ℝ)/4 := by
  filter_upwards [existsCut,castTop.eventually (eventually_gt_atTop 1)] with M h hm
  obtain ⟨u,hu,hum,hl,he⟩ := h
  intro A B ha hab hb
  have h1 := primeBound hu (hum.trans ha) hab
  have h2 := log_pos hm
  have h3 : (0:ℝ) ≤ (B:ℝ)-A := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  have hg := gpos (sieve u) hu
  have hr : (((B:ℝ)-A) / total (sieve u) u)*log M ≤ 16*((B:ℝ)-A) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hg]
    linarith [mul_le_mul_of_nonneg_left hl h3]
  calc
    _ ≤ ∑ _ ∈ (Ioc A B).filter Nat.Prime, 4*log M := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h,pp⟩ := mem_filter.mp hp
      have h4 := (mem_Ioc.mp h).2.trans hb
      have hh := log_le_log (by exact_mod_cast pp.pos : (0:ℝ)<p)
        (show (p:ℝ) ≤ (M:ℝ)^4 by exact_mod_cast h4)
      rw [log_pow] at hh
      exact_mod_cast hh
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right h1 h2.le]

end WindowSieve
