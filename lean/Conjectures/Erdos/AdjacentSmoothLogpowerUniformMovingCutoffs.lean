import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AdjacentSmoothMovingAux

open Finset

lemma boundary_card_le {H N : ℕ} (hHN : H ≤ N) :
    (((Finset.Icc 1 N).filter (fun n => n ∉ Finset.Ioo H N)).card : ℝ) ≤ (H : ℝ) + 1 := by
  have hsub : (Finset.Icc 1 N).filter (fun n => n ∉ Finset.Ioo H N) ⊆
      insert N (Finset.Icc 1 H) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, hnotIoo⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨h1, hN⟩
    rw [Finset.mem_Ioo, not_and_or] at hnotIoo
    rcases hnotIoo with hleH | hgeN
    · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
    · have hEq : n = N := by omega
      subst hEq
      exact Finset.mem_insert_self n _
  have hcard : ((Finset.Icc 1 N).filter (fun n => n ∉ Finset.Ioo H N)).card ≤ H + 1 := by
    calc
      ((Finset.Icc 1 N).filter (fun n => n ∉ Finset.Ioo H N)).card
          ≤ (insert N (Finset.Icc 1 H)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 H).card + 1 := Finset.card_insert_le N _
      _ = H + 1 := by simp
  exact_mod_cast hcard

lemma log_div_one_sub {u η : ℝ} (hu : 1 ≤ u) (hη1 : η < 1) :
    |Real.log u - Real.log (u / (1 - η))| = |Real.log (1 - η)| := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have h1η : 0 < 1 - η := by linarith
  rw [Real.log_div hu0.ne' h1η.ne']
  have heq : Real.log u - (Real.log u - Real.log (1 - η)) = Real.log (1 - η) := by ring
  rw [heq]

lemma prod_diff_le {a a' b b' : ℝ}
    (ha' : a' ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a * b - a' * b'| ≤ |a - a'| + |b - b'| := by
  have hsplit : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [hsplit]
  calc
    |(a - a') * b + a' * (b - b')|
        ≤ |(a - a') * b| + |a' * (b - b')| := abs_add_le _ _
    _ = |a - a'| * |b| + |a'| * |b - b'| := by rw [abs_mul, abs_mul]
    _ = |a - a'| * b + a' * |b - b'| := by
      rw [abs_of_nonneg hb.1, abs_of_nonneg ha'.1]
    _ ≤ |a - a'| * 1 + 1 * |b - b'| := by
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_right ha'.2 (abs_nonneg _)
    _ = |a - a'| + |b - b'| := by ring

end AdjacentSmoothMovingAux

theorem Conjectures.Erdos.AdjacentSmoothLogpowerUniformMovingCutoffs : (by
  classical
  exact ∀ (P : ℕ → ℕ) (ρ : ℝ → ℝ) (X U E T η : ℝ) (H : ℕ),
    2 ≤ X → 1 ≤ U → 0 ≤ E → 0 ≤ T → 0 ≤ η → η < 1 →
    H ≤ ⌊X⌋₊ →
    (∀ u : ℝ, 1 ≤ u → ρ u ∈ Set.Icc (0 : ℝ) 1) →
    (∀ u v : ℝ, 1 ≤ u → u ≤ v → ρ v ≤ ρ u) →
    (∀ u v : ℝ, 1 ≤ u → 1 ≤ v → |ρ u - ρ v| ≤ |Real.log u - Real.log v|) →
    let N := ⌊X⌋₊
    let count : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ → ℝ := fun b d u v =>
      ((∑ n ∈ Finset.Icc 1 N, if (P n : ℝ) ≤ (b n) ^ (1 / u) ∧
        (P (n + 1) : ℝ) ≤ (d n) ^ (1 / v) then (1 : ℝ) else 0) / X)
    let base : ℕ → ℝ := fun _ => X
    (∀ u ∈ Set.Icc (1 : ℝ) U, ∀ v ∈ Set.Icc (1 : ℝ) U,
      |count base base u v - ρ u * ρ v| ≤ E) →
    (∀ j ∈ Finset.Icc 0 1, ((∑ n ∈ Finset.Icc 1 N,
      if (P (n + j) : ℝ) ≤ X ^ (1 / U) then (1 : ℝ) else 0) / X) ≤ T) →
    ρ U ≤ T →
    ∀ u v : ℝ, 1 ≤ u → 1 ≤ v →
      |count base base u v - ρ u * ρ v| ≤ max E T ∧
      ∀ b d : ℕ → ℝ,
        (∀ n ∈ Finset.Ioo H N, b n ∈ Set.Icc (X ^ (1 - η)) X ∧
          d n ∈ Set.Icc (X ^ (1 - η)) X) →
        |count b d u v - ρ u * ρ v| ≤
          max E T + 2 * |Real.log (1 - η)| + ((H : ℝ) + 1) / X) := by
  classical
  intro P ρ X U E T η H hX2 hU1 _hE0 _hT0 hη0 hη1 hHN hρ_range hρ_anti hρ_lip
  intro N count base hbox htail hρU
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have h_part1 : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v → |count base base u v - ρ u * ρ v| ≤ max E T := by
    intro u v hu hv
    by_cases huU : u ≤ U
    · by_cases hvU : v ≤ U
      · exact (hbox u ⟨hu, huU⟩ v ⟨hv, hvU⟩).trans (le_max_left E T)
      · push_neg at hvU
        have hc_nn : 0 ≤ count base base u v := by
          refine div_nonneg ?_ hXpos.le
          exact Finset.sum_nonneg fun n _ => by split_ifs <;> norm_num
        have hc_le : count base base u v ≤ T := by
          have h1 : count base base u v ≤
              ((∑ n ∈ Finset.Icc 1 N, if (P (n + 1) : ℝ) ≤ X ^ (1 / U) then (1 : ℝ) else 0) / X) := by
            refine div_le_div_of_nonneg_right ?_ hXpos.le
            refine Finset.sum_le_sum fun n _ => ?_
            split_ifs with hA hB
            · norm_num
            · exfalso
              apply hB
              have hexp : 1 / v ≤ 1 / U := one_div_le_one_div_of_le (by linarith) hvU.le
              exact hA.2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
            · norm_num
            · norm_num
          exact h1.trans (htail 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        have hρu : ρ u ∈ Set.Icc (0 : ℝ) 1 := hρ_range u hu
        have hρv : ρ v ∈ Set.Icc (0 : ℝ) 1 := hρ_range v hv
        have hρ_nn : 0 ≤ ρ u * ρ v := mul_nonneg hρu.1 hρv.1
        have hρ_le : ρ u * ρ v ≤ T := by
          have hv_le_U : ρ v ≤ ρ U := hρ_anti U v hU1 hvU.le
          calc
            ρ u * ρ v ≤ 1 * ρ U := mul_le_mul hρu.2 hv_le_U hρv.1 zero_le_one
            _ = ρ U := one_mul _
            _ ≤ T := hρU
        have habs : |count base base u v - ρ u * ρ v| ≤ T :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        exact habs.trans (le_max_right E T)
    · push_neg at huU
      have hc_nn : 0 ≤ count base base u v := by
        refine div_nonneg ?_ hXpos.le
        exact Finset.sum_nonneg fun n _ => by split_ifs <;> norm_num
      have hc_le : count base base u v ≤ T := by
        have h1 : count base base u v ≤
            ((∑ n ∈ Finset.Icc 1 N, if (P (n + 0) : ℝ) ≤ X ^ (1 / U) then (1 : ℝ) else 0) / X) := by
          refine div_le_div_of_nonneg_right ?_ hXpos.le
          refine Finset.sum_le_sum fun n _ => ?_
          split_ifs with hA hB
          · norm_num
          · exfalso
            apply hB
            rw [Nat.add_zero]
            have hexp : 1 / u ≤ 1 / U := one_div_le_one_div_of_le (by linarith) huU.le
            exact hA.1.trans (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
          · norm_num
          · norm_num
        exact h1.trans (htail 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      have hρu : ρ u ∈ Set.Icc (0 : ℝ) 1 := hρ_range u hu
      have hρv : ρ v ∈ Set.Icc (0 : ℝ) 1 := hρ_range v hv
      have hρ_nn : 0 ≤ ρ u * ρ v := mul_nonneg hρu.1 hρv.1
      have hρ_le : ρ u * ρ v ≤ T := by
        have hu_le_U : ρ u ≤ ρ U := hρ_anti U u hU1 huU.le
        calc
          ρ u * ρ v ≤ ρ U * 1 := mul_le_mul hu_le_U hρv.2 hρv.1 ( (hρ_range U hU1).1 )
          _ = ρ U := mul_one _
          _ ≤ T := hρU
      have habs : |count base base u v - ρ u * ρ v| ≤ T :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact habs.trans (le_max_right E T)
  intro u v hu hv
  refine ⟨h_part1 u v hu hv, ?_⟩
  intro b d hbd
  have h1η_pos : 0 < 1 - η := by linarith
  have h1η_le1 : 1 - η ≤ 1 := by linarith
  let u' : ℝ := u / (1 - η)
  let v' : ℝ := v / (1 - η)
  have hu'1 : 1 ≤ u' := by
    have : 1 * (1 - η) ≤ u := by nlinarith
    exact (le_div_iff₀ h1η_pos).mpr this
  have hv'1 : 1 ≤ v' := by
    have : 1 * (1 - η) ≤ v := by nlinarith
    exact (le_div_iff₀ h1η_pos).mpr this
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have h_bdy := AdjacentSmoothMovingAux.boundary_card_le hHN
  -- Upper bound on count b d u v - count base base u v
  have h_cnt_up : count b d u v ≤ count base base u v + ((H : ℝ) + 1) / X := by
    dsimp [count, base]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
      (fun n => n ∈ Finset.Ioo H N)
      (fun n => if (P n : ℝ) ≤ (b n) ^ (1 / u) ∧ (P (n + 1) : ℝ) ≤ (d n) ^ (1 / v) then (1 : ℝ) else 0)).symm
    rw [hsplit1]
    have h_in : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∈ Finset.Ioo H N),
        (if (P n : ℝ) ≤ (b n) ^ (1 / u) ∧ (P (n + 1) : ℝ) ≤ (d n) ^ (1 / v) then (1 : ℝ) else 0) ≤
        ∑ n ∈ Finset.Icc 1 N,
        (if (P n : ℝ) ≤ X ^ (1 / u) ∧ (P (n + 1) : ℝ) ≤ X ^ (1 / v) then (1 : ℝ) else 0) := by
      calc
        _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∈ Finset.Ioo H N),
            (if (P n : ℝ) ≤ X ^ (1 / u) ∧ (P (n + 1) : ℝ) ≤ X ^ (1 / v) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hmem : n ∈ Finset.Ioo H N := (Finset.mem_filter.mp hn).2
          obtain ⟨hb_mem, hd_mem⟩ := hbd n hmem
          have hb0 : 0 ≤ b n := le_trans (Real.rpow_nonneg hXpos.le _) hb_mem.1
          have hd0 : 0 ≤ d n := le_trans (Real.rpow_nonneg hXpos.le _) hd_mem.1
          split_ifs with h1 h2
          · norm_num
          · exfalso
            apply h2
            refine ⟨h1.1.trans (Real.rpow_le_rpow hb0 hb_mem.2 (by positivity)),
                    h1.2.trans (Real.rpow_le_rpow hd0 hd_mem.2 (by positivity))⟩
          · norm_num
          · norm_num
        _ ≤ ∑ n ∈ Finset.Icc 1 N,
            (if (P n : ℝ) ≤ X ^ (1 / u) ∧ (P (n + 1) : ℝ) ≤ X ^ (1 / v) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro _ _ _; split_ifs <;> norm_num
    have h_out : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∉ Finset.Ioo H N),
        (if (P n : ℝ) ≤ (b n) ^ (1 / u) ∧ (P (n + 1) : ℝ) ≤ (d n) ^ (1 / v) then (1 : ℝ) else 0) ≤
        (H : ℝ) + 1 := by
      calc
        _ ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => n ∉ Finset.Ioo H N), (1 : ℝ) := by
          refine Finset.sum_le_sum fun _ _ => ?_
          split_ifs <;> norm_num
        _ = (((Finset.Icc 1 N).filter (fun n => n ∉ Finset.Ioo H N)).card : ℝ) := by simp
        _ ≤ (H : ℝ) + 1 := h_bdy
    linarith
  -- Lower bound on count b d u v via count base base u' v'
  have h_cnt_lo : count base base u' v' - ((H : ℝ) + 1) / X ≤ count b d u v := by
    dsimp [count, base]
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hXpos.le
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
      (fun n => n ∈ Finset.Ioo H N)
      (fun n => if (P n : ℝ) ≤ X ^ (1 / u') ∧ (P (n + 1) : ℝ) ≤ X ^ (1 / v') then (1 : ℝ) else 0)).symm
    rw [hsplit2]
    have h_in : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∈ Finset.Ioo H N),
        (if (P n : ℝ) ≤ X ^ (1 / u') ∧ (P (n + 1) : ℝ) ≤ X ^ (1 / v') then (1 : ℝ) else 0) ≤
        ∑ n ∈ Finset.Icc 1 N,
        (if (P n : ℝ) ≤ (b n) ^ (1 / u) ∧ (P (n + 1) : ℝ) ≤ (d n) ^ (1 / v) then (1 : ℝ) else 0) := by
      calc
        _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∈ Finset.Ioo H N),
            (if (P n : ℝ) ≤ (b n) ^ (1 / u) ∧ (P (n + 1) : ℝ) ≤ (d n) ^ (1 / v) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hmem : n ∈ Finset.Ioo H N := (Finset.mem_filter.mp hn).2
          obtain ⟨hb_mem, hd_mem⟩ := hbd n hmem
          have hpow_u : X ^ (1 / u') = (X ^ (1 - η)) ^ (1 / u) := by
            rw [← Real.rpow_mul hXpos.le]
            congr 1
            dsimp [u']
            field_simp [hu_pos.ne', h1η_pos.ne']
          have hpow_v : X ^ (1 / v') = (X ^ (1 - η)) ^ (1 / v) := by
            rw [← Real.rpow_mul hXpos.le]
            congr 1
            dsimp [v']
            field_simp [hv_pos.ne', h1η_pos.ne']
          split_ifs with h1 h2
          · norm_num
          · exfalso
            apply h2
            refine ⟨?_, ?_⟩
            · calc (P n : ℝ) ≤ X ^ (1 / u') := h1.1
                _ = (X ^ (1 - η)) ^ (1 / u) := hpow_u
                _ ≤ (b n) ^ (1 / u) :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hb_mem.1 (by positivity)
            · calc (P (n + 1) : ℝ) ≤ X ^ (1 / v') := h1.2
                _ = (X ^ (1 - η)) ^ (1 / v) := hpow_v
                _ ≤ (d n) ^ (1 / v) :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hd_mem.1 (by positivity)
          · norm_num
          · norm_num
        _ ≤ ∑ n ∈ Finset.Icc 1 N,
            (if (P n : ℝ) ≤ (b n) ^ (1 / u) ∧ (P (n + 1) : ℝ) ≤ (d n) ^ (1 / v) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro _ _ _; split_ifs <;> norm_num
    have h_out : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∉ Finset.Ioo H N),
        (if (P n : ℝ) ≤ X ^ (1 / u') ∧ (P (n + 1) : ℝ) ≤ X ^ (1 / v') then (1 : ℝ) else 0) ≤
        (H : ℝ) + 1 := by
      calc
        _ ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (fun n => n ∉ Finset.Ioo H N), (1 : ℝ) := by
          refine Finset.sum_le_sum fun _ _ => ?_
          split_ifs <;> norm_num
        _ = (((Finset.Icc 1 N).filter (fun n => n ∉ Finset.Ioo H N)).card : ℝ) := by simp
        _ ≤ (H : ℝ) + 1 := h_bdy
    linarith
  have h_base_uv := abs_le.mp (h_part1 u v hu hv)
  have h_base_uv' := abs_le.mp (h_part1 u' v' hu'1 hv'1)
  have h_rho_diff : |ρ u * ρ v - ρ u' * ρ v'| ≤ 2 * |Real.log (1 - η)| := by
    have h1 := AdjacentSmoothMovingAux.prod_diff_le (a := ρ u) (b' := ρ v') (hρ_range u' hu'1) (hρ_range v hv)
    have hlu := (hρ_lip u u' hu hu'1).trans_eq (AdjacentSmoothMovingAux.log_div_one_sub hu hη1)
    have hlv := (hρ_lip v v' hv hv'1).trans_eq (AdjacentSmoothMovingAux.log_div_one_sub hv hη1)
    linarith
  have h_rho_le := abs_le.mp h_rho_diff
  have h_abs_nonneg : 0 ≤ |Real.log (1 - η)| := abs_nonneg _
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [h_cnt_lo, h_base_uv'.1, h_rho_le.2]
  · linarith [h_cnt_up, h_base_uv.2, h_abs_nonneg]
