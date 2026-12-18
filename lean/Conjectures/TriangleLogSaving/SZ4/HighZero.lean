import Conjectures.TriangleLogSaving.SZ4.HighZeroBlock

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open scoped BigOperators Topology

noncomputable section

namespace TriangleLogSavingSZ4

lemma high_zero_dyadic_sum_bound {X H Y : ℝ} (hX : 10 ≤ X) (hH1 : 1 ≤ H) (hHX : H ≤ X)
    (hYlo : X ≤ Y) (hYhi : Y ≤ 2 * X) (K_dyad : ℕ) :
    let T := X / H
    let l := Real.log (2 * X)
    let lo : ℝ → ℕ → ℝ := fun Y m =>
      2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let hi : ℝ → ℕ → ℝ := fun Y m =>
      512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let idx : ℝ → Finset ℕ := fun Y => Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊
    let a_k : ℕ → ℝ := fun k => (2 : ℝ) ^ k * T
    let B_k : ℕ → ℝ := fun k => ∑ m ∈ idx Y,
      if lo Y m / 4 ≤ 2 * a_k k ∧ a_k k < 2 * hi Y m then
        min (2 * a_k k) (2 * hi Y m) * (l / (m : ℝ)) ^ 2 else 0
    let U_k : ℕ → ℝ := fun k =>
      if a_k k < Y ∧ Y / (Real.log Y) ^ 2 ≤ 4 * a_k k then min (2 * a_k k) Y * l ^ 2 else 0
    let V := H * X * (l + l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)) +
      ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
        (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)))
    (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (B_k k + U_k k)) ≤
      28 * V := by
  intro T l lo hi idx a_k B_k U_k V
  have hT_pos : 0 < T := div_pos (by linarith) (by linarith)
  have hHX_T : X ^ 2 / T = H * X := by
    dsimp [T]; field_simp [show X ≠ 0 by linarith, show H ≠ 0 by linarith]
  have hsqrt2_div : ∀ k : ℕ, (Real.sqrt 2) ^ k / (2 : ℝ) ^ k = (1 / Real.sqrt 2) ^ k := by
    intro k
    rw [div_pow, one_pow, div_eq_mul_inv, div_eq_mul_inv]
    have h2 : (2 : ℝ) ^ k = (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k := by
      rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
    rw [h2, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k (Real.sqrt_pos.mpr (by norm_num)).ne'), one_mul]
  have hsqrt2_div2 : ∀ k : ℕ, (Real.sqrt 2) ^ k / ((2 : ℝ) ^ k) ^ 2 = (Real.sqrt 2 / 4) ^ k := by
    intro k
    rw [← pow_mul, mul_comm k 2, pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num, div_pow]
  have hU_sum : (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * U_k k) ≤
      16 * V := by
    have hl1 : 1 ≤ l := log_two_X_ge_one (by linarith)
    have hl_pos : 0 < l := by linarith
    have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
    have hlogY_le : Real.log Y ≤ l := Real.log_le_log (by linarith) hYhi
    have hX_Y : X / l ^ 2 ≤ Y / (Real.log Y) ^ 2 := by
      calc X / l ^ 2 ≤ Y / l ^ 2 := div_le_div_of_nonneg_right hYlo (sq_nonneg _)
        _ ≤ Y / (Real.log Y) ^ 2 := div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hlogY_pos)
            (pow_le_pow_left₀ hlogY_pos.le hlogY_le 2)
    let M_U : ℝ := H / (4 * l ^ 2)
    have hterm_U : ∀ k : ℕ, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * U_k k ≤
        (if M_U ≤ (2 : ℝ) ^ k then 2 * H * X * l ^ 2 * (1 / Real.sqrt 2) ^ k else 0) := by
      intro k
      by_cases hcond : a_k k < Y ∧ Y / (Real.log Y) ^ 2 ≤ 4 * a_k k
      · have hM_le : M_U ≤ (2 : ℝ) ^ k := by
          have h1 : X / l ^ 2 ≤ 4 * ((2 : ℝ) ^ k * (X / H)) := hX_Y.trans hcond.2
          have h2 : H / (4 * l ^ 2) ≤ (2 : ℝ) ^ k := by
            rw [div_le_iff₀ (by positivity)]
            have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ H)
            have h4 : X / l ^ 2 * H = H * X / l ^ 2 := by ring
            have h5 : 4 * ((2 : ℝ) ^ k * (X / H)) * H = 4 * (2 : ℝ) ^ k * X := by
              field_simp [show H ≠ 0 by linarith]
            rw [h4, h5, div_le_iff₀ (sq_pos_of_pos hl_pos)] at h3
            nlinarith [show (0 : ℝ) < X by linarith]
          exact h2
        rw [if_pos hM_le]
        dsimp only [U_k]; rw [if_pos hcond]
        have hmin_le : min (2 * a_k k) Y ≤ 2 * a_k k := min_le_left _ _
        have h1 : (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (min (2 * a_k k) Y * l ^ 2) ≤
            (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (2 * a_k k * l ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmin_le (sq_nonneg _)) (by positivity)
        refine h1.trans_eq ?_
        have hane : a_k k ≠ 0 := by dsimp [a_k]; positivity
        calc (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (2 * a_k k * l ^ 2)
            = 2 * (X ^ 2 / T) * l ^ 2 * ((Real.sqrt 2) ^ k / (2 : ℝ) ^ k) := by
              dsimp only [a_k]; field_simp [hane, hT_pos.ne']
          _ = 2 * H * X * l ^ 2 * (1 / Real.sqrt 2) ^ k := by rw [hHX_T, hsqrt2_div]; ring
      · dsimp only [U_k]; rw [if_neg hcond, mul_zero]
        split_ifs <;> positivity
    have hsum_U : (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * U_k k) ≤
        2 * H * X * l ^ 2 * ∑ k ∈ (Finset.range K_dyad).filter (fun k => M_U ≤ (2 : ℝ) ^ k),
          (1 / Real.sqrt 2) ^ k := by
      refine (Finset.sum_le_sum fun k _ => hterm_U k).trans_eq ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
    have hV_ge : H * X * (l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H))) ≤ V := by
      dsimp only [V]
      have hsum_nn : 0 ≤ ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
          (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) := by
        refine Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (le_min zero_le_one (le_min (Real.sqrt_nonneg _) ?_))
        exact div_nonneg (by dsimp [hi]; positivity) hT_pos.le
      exact mul_le_mul_of_nonneg_left (by linarith [hl1]) (by positivity)
    rcases le_or_gt H (4 * l ^ 2) with hH_le | hH_gt
    · have htail : ∑ k ∈ (Finset.range K_dyad).filter (fun k => M_U ≤ (2 : ℝ) ^ k), (1 / Real.sqrt 2) ^ k ≤ 4 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
          (geom_inv_sqrt2_sum_le K_dyad)
      have hmin_ge : 1 ≤ 2 * min 1 (Real.sqrt (l ^ 2 / H)) := by
        rcases le_or_gt 1 (Real.sqrt (l ^ 2 / H)) with h1 | h1
        · rw [min_eq_left h1]; norm_num
        · rw [min_eq_right h1.le]
          have h1' : (1 / 4 : ℝ) ≤ l ^ 2 / H := (le_div_iff₀ (by positivity)).mpr (by linarith)
          have h2' : 1 / 2 ≤ Real.sqrt (l ^ 2 / H) := by
            rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
            exact Real.sqrt_le_sqrt h1'
          linarith
      calc (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * U_k k)
          ≤ 2 * H * X * l ^ 2 * 4 := hsum_U.trans (mul_le_mul_of_nonneg_left htail (by positivity))
        _ = 8 * H * X * l ^ 2 * 1 := by ring
        _ ≤ 8 * H * X * l ^ 2 * (2 * min 1 (Real.sqrt (l ^ 2 / H))) :=
            mul_le_mul_of_nonneg_left hmin_ge (by positivity)
        _ = 16 * (H * X * (l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)))) := by ring
        _ ≤ 16 * V := mul_le_mul_of_nonneg_left hV_ge (by norm_num)
    · let k₀ : ℕ := Nat.clog 2 ⌈M_U⌉₊
      have hk₀_le : M_U ≤ (2 : ℝ) ^ k₀ := by
        have h1 : ⌈M_U⌉₊ ≤ 2 ^ k₀ := Nat.le_pow_clog (by norm_num) _
        have h2 : M_U ≤ (⌈M_U⌉₊ : ℝ) := Nat.le_ceil _
        exact h2.trans (by exact_mod_cast h1)
      have hsub : (Finset.range K_dyad).filter (fun k => M_U ≤ (2 : ℝ) ^ k) ⊆ Finset.Ico k₀ K_dyad := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        rw [Finset.mem_Ico]
        refine ⟨?_, hk.1⟩
        by_contra hlt
        have hk_lt : k < Nat.clog 2 ⌈M_U⌉₊ := not_le.mp hlt
        have hpow_lt : 2 ^ k < ⌈M_U⌉₊ := by
          by_contra hge
          exact absurd ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (not_lt.mp hge)) (not_le.mpr hk_lt)
        have hpow_ltR : (2 : ℝ) ^ k < M_U := by exact_mod_cast Nat.lt_ceil.mp hpow_lt
        linarith [hk.2]
      have htail : ∑ k ∈ (Finset.range K_dyad).filter (fun k => M_U ≤ (2 : ℝ) ^ k), (1 / Real.sqrt 2) ^ k ≤
          4 * (1 / Real.sqrt 2) ^ k₀ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
          (geom_inv_sqrt2_tail_sum_le k₀ K_dyad)
      have hk₀_sqrt : (1 / Real.sqrt 2) ^ k₀ ≤ 2 * Real.sqrt (l ^ 2 / H) := by
        have hsq : ((1 / Real.sqrt 2) ^ k₀) ^ 2 ≤ (2 * Real.sqrt (l ^ 2 / H)) ^ 2 := by
          have h1 : ((1 / Real.sqrt 2) ^ k₀) ^ 2 = ((2 : ℝ) ^ k₀)⁻¹ := by
            rw [← pow_mul, mul_comm k₀ 2, pow_mul, one_div, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]
          have h2 : (2 * Real.sqrt (l ^ 2 / H)) ^ 2 = M_U⁻¹ := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            dsimp only [M_U]; field_simp [show H ≠ 0 by linarith, hl_pos.ne']; norm_num
          rw [h1, h2]
          exact inv_anti₀ (by dsimp [M_U]; positivity) hk₀_le
        exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
      have hmin_eq : min 1 (Real.sqrt (l ^ 2 / H)) = Real.sqrt (l ^ 2 / H) := by
        apply min_eq_right
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ((div_le_one (by positivity)).mpr (by linarith [sq_nonneg l]))
      calc (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * U_k k)
          ≤ 2 * H * X * l ^ 2 * (4 * (1 / Real.sqrt 2) ^ k₀) :=
            hsum_U.trans (mul_le_mul_of_nonneg_left htail (by positivity))
        _ ≤ 2 * H * X * l ^ 2 * (4 * (2 * Real.sqrt (l ^ 2 / H))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk₀_sqrt (by norm_num)) (by positivity)
        _ = 16 * (H * X * (l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)))) := by rw [hmin_eq]; ring
        _ ≤ 16 * V := mul_le_mul_of_nonneg_left hV_ge (by norm_num)
  have hB_sum : (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * B_k k) ≤
      12 * V := by
    have hswap_B : (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * B_k k) =
        ∑ m ∈ idx Y, (l / (m : ℝ)) ^ 2 *
          ∑ k ∈ Finset.range K_dyad,
            (if lo Y m / 4 ≤ 2 * a_k k ∧ a_k k < 2 * hi Y m then
              (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * min (2 * a_k k) (2 * hi Y m) else 0) := by
      simp_rw [B_k, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [hswap_B]
    have hm_bound : ∀ m ∈ idx Y,
        (∑ k ∈ Finset.range K_dyad,
          (if lo Y m / 4 ≤ 2 * a_k k ∧ a_k k < 2 * hi Y m then
            (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * min (2 * a_k k) (2 * hi Y m) else 0)) ≤
        12 * H * X * min 1 (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) := by
      intro m _
      let S_m : ℝ := ∑ k ∈ Finset.range K_dyad,
        (if lo Y m / 4 ≤ 2 * a_k k ∧ a_k k < 2 * hi Y m then
          (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * min (2 * a_k k) (2 * hi Y m) else 0)
      have hterm_le1 : ∀ k : ℕ,
          (if lo Y m / 4 ≤ 2 * a_k k ∧ a_k k < 2 * hi Y m then
            (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * min (2 * a_k k) (2 * hi Y m) else 0) ≤
          2 * H * X * (1 / Real.sqrt 2) ^ k := by
        intro k
        split_ifs
        · have h1 : (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * min (2 * a_k k) (2 * hi Y m) ≤
              (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (2 * a_k k) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          refine h1.trans_eq ?_
          have hane : a_k k ≠ 0 := by dsimp [a_k]; positivity
          calc (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (2 * a_k k)
              = 2 * (X ^ 2 / T) * ((Real.sqrt 2) ^ k / (2 : ℝ) ^ k) := by
                dsimp only [a_k]; field_simp [hane, hT_pos.ne']
            _ = 2 * H * X * (1 / Real.sqrt 2) ^ k := by rw [hHX_T, hsqrt2_div]; ring
        · positivity
      have hS1 : S_m ≤ 12 * H * X * 1 := by
        calc S_m ≤ ∑ k ∈ Finset.range K_dyad, 2 * H * X * (1 / Real.sqrt 2) ^ k :=
              Finset.sum_le_sum fun k _ => hterm_le1 k
          _ = 2 * H * X * ∑ k ∈ Finset.range K_dyad, (1 / Real.sqrt 2) ^ k := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * H * X * 4 := mul_le_mul_of_nonneg_left (geom_inv_sqrt2_sum_le K_dyad) (by positivity)
          _ ≤ 12 * H * X * 1 := by nlinarith
      have hS2 : S_m ≤ 12 * H * X * Real.sqrt (T / (lo X m / 4)) := by
        let M_B : ℝ := (lo X m / 4) / (2 * T)
        have hM_pos : 0 < M_B := by dsimp [M_B, lo]; positivity
        have hlo_le : lo X m / 4 ≤ lo Y m / 4 :=
          div_le_div_of_nonneg_right (lo_le_of_le (by linarith) hYlo) (by norm_num)
        have hterm_le2 : ∀ k : ℕ,
            (if lo Y m / 4 ≤ 2 * a_k k ∧ a_k k < 2 * hi Y m then
              (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * min (2 * a_k k) (2 * hi Y m) else 0) ≤
            (if M_B ≤ (2 : ℝ) ^ k then 2 * H * X * (1 / Real.sqrt 2) ^ k else 0) := by
          intro k
          by_cases hc : lo Y m / 4 ≤ 2 * a_k k ∧ a_k k < 2 * hi Y m
          · have hMk : M_B ≤ (2 : ℝ) ^ k := by
              dsimp only [M_B]
              rw [div_le_iff₀ (by positivity)]
              have := hlo_le.trans hc.1
              dsimp only [a_k] at this
              linarith
            rw [if_pos hMk]
            exact hterm_le1 k
          · rw [if_neg hc]; split_ifs <;> positivity
        let k₀ : ℕ := Nat.clog 2 ⌈M_B⌉₊
        have hk₀_le : M_B ≤ (2 : ℝ) ^ k₀ := by
          have h1 : ⌈M_B⌉₊ ≤ 2 ^ k₀ := Nat.le_pow_clog (by norm_num) _
          have h2 : M_B ≤ (⌈M_B⌉₊ : ℝ) := Nat.le_ceil _
          exact h2.trans (by exact_mod_cast h1)
        have hsub : (Finset.range K_dyad).filter (fun k => M_B ≤ (2 : ℝ) ^ k) ⊆ Finset.Ico k₀ K_dyad := by
          intro k hk
          rw [Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_Ico]
          refine ⟨?_, hk.1⟩
          by_contra hlt
          have hk_lt : k < Nat.clog 2 ⌈M_B⌉₊ := not_le.mp hlt
          have hpow_lt : 2 ^ k < ⌈M_B⌉₊ := by
            by_contra hge
            exact absurd ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (not_lt.mp hge)) (not_le.mpr hk_lt)
          have hpow_ltR : (2 : ℝ) ^ k < M_B := by exact_mod_cast Nat.lt_ceil.mp hpow_lt
          linarith [hk.2]
        have hk₀_sqrt : (1 / Real.sqrt 2) ^ k₀ ≤ Real.sqrt 2 * Real.sqrt (T / (lo X m / 4)) := by
          have hsq : ((1 / Real.sqrt 2) ^ k₀) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (T / (lo X m / 4))) ^ 2 := by
            have h1 : ((1 / Real.sqrt 2) ^ k₀) ^ 2 = ((2 : ℝ) ^ k₀)⁻¹ := by
              rw [← pow_mul, mul_comm k₀ 2, pow_mul, one_div, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]
            have h2 : (Real.sqrt 2 * Real.sqrt (T / (lo X m / 4))) ^ 2 = M_B⁻¹ := by
              rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by dsimp [lo]; positivity)]
              dsimp only [M_B]; field_simp
            rw [h1, h2]
            exact inv_anti₀ hM_pos hk₀_le
          exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
        have h8s2 : 8 * Real.sqrt 2 ≤ 12 := by
          have : Real.sqrt 2 ≤ 3 / 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
            exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        calc S_m ≤ ∑ k ∈ (Finset.range K_dyad).filter (fun k => M_B ≤ (2 : ℝ) ^ k),
              2 * H * X * (1 / Real.sqrt 2) ^ k := by
              refine (Finset.sum_le_sum fun k _ => hterm_le2 k).trans_eq ?_
              rw [← Finset.sum_filter]
          _ = 2 * H * X * ∑ k ∈ (Finset.range K_dyad).filter (fun k => M_B ≤ (2 : ℝ) ^ k), (1 / Real.sqrt 2) ^ k :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * H * X * (4 * (1 / Real.sqrt 2) ^ k₀) :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
                (geom_inv_sqrt2_tail_sum_le k₀ K_dyad)) (by positivity)
          _ ≤ 2 * H * X * (4 * (Real.sqrt 2 * Real.sqrt (T / (lo X m / 4)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk₀_sqrt (by norm_num)) (by positivity)
          _ = (8 * Real.sqrt 2) * (H * X * Real.sqrt (T / (lo X m / 4))) := by ring
          _ ≤ 12 * (H * X * Real.sqrt (T / (lo X m / 4))) :=
              mul_le_mul_of_nonneg_right h8s2 (by positivity)
          _ = 12 * H * X * Real.sqrt (T / (lo X m / 4)) := by ring
      have hS3 : S_m ≤ 12 * H * X * (2 * hi (2 * X) m / T) := by
        have hhi_le : hi Y m ≤ hi (2 * X) m := hi_le_of_le (by linarith) hYhi
        have hterm_le3 : ∀ k : ℕ,
            (if lo Y m / 4 ≤ 2 * a_k k ∧ a_k k < 2 * hi Y m then
              (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * min (2 * a_k k) (2 * hi Y m) else 0) ≤
            H * X * (2 * hi (2 * X) m / T) * (Real.sqrt 2 / 4) ^ k := by
          intro k
          split_ifs
          · have h1 : (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * min (2 * a_k k) (2 * hi Y m) ≤
                (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (2 * hi (2 * X) m) :=
              mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (by linarith)) (by positivity)
            refine h1.trans_eq ?_
            calc (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (2 * hi (2 * X) m)
                = (X ^ 2 / T) * (2 * hi (2 * X) m / T) * ((Real.sqrt 2) ^ k / ((2 : ℝ) ^ k) ^ 2) := by
                  dsimp only [a_k]; field_simp [hT_pos.ne']
              _ = H * X * (2 * hi (2 * X) m / T) * (Real.sqrt 2 / 4) ^ k := by rw [hHX_T, hsqrt2_div2]
          · positivity
        have hhi_nn : 0 ≤ 2 * hi (2 * X) m / T := by dsimp [hi]; positivity
        have hbase_nn : 0 ≤ H * X * (2 * hi (2 * X) m / T) := by positivity
        calc S_m ≤ ∑ k ∈ Finset.range K_dyad, H * X * (2 * hi (2 * X) m / T) * (Real.sqrt 2 / 4) ^ k :=
              Finset.sum_le_sum fun k _ => hterm_le3 k
          _ = H * X * (2 * hi (2 * X) m / T) * ∑ k ∈ Finset.range K_dyad, (Real.sqrt 2 / 4) ^ k :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ H * X * (2 * hi (2 * X) m / T) * 2 :=
              mul_le_mul_of_nonneg_left (geom_inv_two_sqrt2_sum_le K_dyad) hbase_nn
          _ ≤ 12 * H * X * (2 * hi (2 * X) m / T) := by linarith
      exact (le_min hS1 (le_min hS2 hS3)).trans_eq (by simp only [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 12 * H * X)])
    have hsum_m : (∑ m ∈ idx Y, (l / (m : ℝ)) ^ 2 *
          ∑ k ∈ Finset.range K_dyad,
            (if lo Y m / 4 ≤ 2 * a_k k ∧ a_k k < 2 * hi Y m then
              (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * min (2 * a_k k) (2 * hi Y m) else 0)) ≤
        12 * H * X * ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
          (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) := by
      calc _ ≤ ∑ m ∈ idx Y, (l / (m : ℝ)) ^ 2 *
              (12 * H * X * min 1 (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T))) :=
            Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hm_bound m hm) (sq_nonneg _)
        _ = 12 * H * X * ∑ m ∈ idx Y, (l / (m : ℝ)) ^ 2 *
              min 1 (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ 12 * H * X * ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 *
              min 1 (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg (idx_subset_of_le (by linarith) hYhi) ?_
            intro m _ _
            exact mul_nonneg (sq_nonneg _) (le_min zero_le_one (le_min (Real.sqrt_nonneg _)
              (div_nonneg (by dsimp [hi]; positivity) hT_pos.le)))
    have hV_ge : H * X * ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 *
          min 1 (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) ≤ V := by
      dsimp only [V]
      have hl_nn : 0 ≤ l := (log_two_X_ge_one (by linarith)).trans' zero_le_one
      have hu_nn : 0 ≤ l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)) :=
        mul_nonneg (sq_nonneg _) (le_min zero_le_one (Real.sqrt_nonneg _))
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hsum_m.trans (by
      rw [show 12 * H * X * ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
          (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)) =
        12 * (H * X * ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
          (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T))) by ring]
      exact mul_le_mul_of_nonneg_left hV_ge (by norm_num))
  have hdistrib : (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (B_k k + U_k k)) =
      (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * B_k k) +
      (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * U_k k) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hdistrib]
  linarith

lemma high_zero_L2_bound
    (hRH : RiemannHypothesis)
    (D : ℝ) (hDpos : 0 < D)
    (hD : ∀ Y a T : ℝ, 2 ≤ Y → 0 ≤ a → a < T → 1 ≤ T → T ≤ Y ^ 2 →
      let F : ℝ → ℂ := fun x => ∑ᶠ y : ℝ, if a < y ∧ y ≤ T then
        ((analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) : ℕ) : ℂ) *
          Complex.exp (Complex.I * ((y * Real.log x : ℝ) : ℂ)) else 0
      let l := Real.log Y
      let B := ∑ m ∈ Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊,
        if (2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))) / 4 ≤ T ∧
            a < 2 * (512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))) then
          min T (2 * (512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ)))) *
            (l / (m : ℝ)) ^ 2 else 0
      let U := if a < Y ∧ Y / l ^ 2 ≤ 2 * T then min T Y * l ^ 2 else 0
      (∫ x in Set.Icc Y (2 * Y), ‖F x‖ ^ 2 / x) ≤ D * (T * l + B + U))
    {X H : ℝ} (hX : 10 ≤ X) (hH1 : 1 ≤ H) (hHX : H ≤ X)
    (Z : Finset ℂ) (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ X ^ 2 ∧ riemannZeta s = 0) :
    let δ := 1 / (200 * X)
    let T := X / H
    let Z_hi := Z.filter (fun ρ => T < ρ.im)
    let S_hi : ℝ → ℂ := fun x =>
      ∑ ρ ∈ Z_hi, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        ((((Real.exp δ * x + Real.exp δ * H : ℝ) : ℂ) ^ ρ -
          ((Real.exp δ * x : ℝ) : ℂ) ^ ρ) * mellin δ ρ / ρ)
    let l := Real.log (2 * X)
    let lo : ℝ → ℕ → ℝ := fun Y m =>
      2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let hi : ℝ → ℕ → ℝ := fun Y m =>
      512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let idx : ℝ → Finset ℕ := fun Y => Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊
    let V := H * X * (l + l ^ 2 * min 1 (Real.sqrt (l ^ 2 / H)) +
      ∑ m ∈ idx (2 * X), (l / (m : ℝ)) ^ 2 * min 1
        (min (Real.sqrt (T / (lo X m / 4))) (2 * hi (2 * X) m / T)))
    (∫ x in Set.Icc X (2 * X), ‖S_hi x‖ ^ 2) ≤ 147456 * D * V := by
  intro δ T Z_hi S_hi l lo hi idx V
  have hT1 : 1 ≤ T := (one_le_div (by positivity : 0 < H)).mpr hHX
  have hTX : T ≤ X := div_le_self (by positivity) hH1
  have hTX2_lt : T < X ^ 2 := by nlinarith
  let K_dyad : ℕ := Nat.clog 2 ⌈X ^ 2 / T⌉₊
  let a_k : ℕ → ℝ := fun k => (2 : ℝ) ^ k * T
  let b_k : ℕ → ℝ := fun k => min ((2 : ℝ) ^ (k + 1) * T) (X ^ 2)
  let Z_k : ℕ → Finset ℂ := fun k => Z.filter (fun ρ => a_k k < ρ.im ∧ ρ.im ≤ b_k k)
  have hk_lt : ∀ k ∈ Finset.range K_dyad, a_k k < X ^ 2 := by
    intro k hk
    have hk' : k < Nat.clog 2 ⌈X ^ 2 / T⌉₊ := Finset.mem_range.mp hk
    have hpow_lt : 2 ^ k < ⌈X ^ 2 / T⌉₊ := by
      by_contra hge
      exact absurd ((Nat.clog_le_iff_le_pow (by norm_num)).mpr (not_lt.mp hge)) (not_le.mpr hk')
    have hpow_ltR : (2 : ℝ) ^ k < X ^ 2 / T := by exact_mod_cast Nat.lt_ceil.mp hpow_lt
    dsimp only [a_k]
    exact (lt_div_iff₀ (by positivity)).mp hpow_ltR
  have hK_ge : X ^ 2 ≤ a_k K_dyad := by
    have h1 : ⌈X ^ 2 / T⌉₊ ≤ 2 ^ K_dyad := Nat.le_pow_clog (by norm_num) _
    have h2 : X ^ 2 / T ≤ (⌈X ^ 2 / T⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : X ^ 2 / T ≤ (2 : ℝ) ^ K_dyad := h2.trans (by exact_mod_cast h1)
    dsimp only [a_k]
    exact (div_le_iff₀ (by positivity)).mp h3
  have hpart : Z_hi = (Finset.range K_dyad).biUnion Z_k := by
    ext ρ
    simp only [Z_hi, Z_k, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hρZ, hTρ⟩
      have hρim_le : ρ.im ≤ X ^ 2 := (abs_le.mp ((hZ ρ).mp hρZ).2.2.1).2
      have h_exists : ∃ k : ℕ, k < K_dyad ∧ a_k k < ρ.im ∧ ρ.im ≤ b_k k := by
        have hS : ((Finset.range K_dyad).filter (fun k => a_k k < ρ.im)).Nonempty := by
          refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
          · have h1 : 1 < ⌈X ^ 2 / T⌉₊ := by
              have hlt1 : (1 : ℝ) < X ^ 2 / T := (one_lt_div (by positivity)).mpr hTX2_lt
              exact Nat.one_lt_cast.mp (hlt1.trans_le (Nat.le_ceil _))
            exact Nat.clog_pos (by norm_num) h1
          · simpa [a_k] using hTρ
        obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image _ id hS
        have hk_ltK : k < K_dyad := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
        have hak_lt : a_k k < ρ.im := (Finset.mem_filter.mp hk_mem).2
        refine ⟨k, hk_ltK, hak_lt, le_min ?_ hρim_le⟩
        by_contra hgt
        have hlt_ak1 : a_k (k + 1) < ρ.im := by
          dsimp only [a_k]; exact not_le.mp hgt
        by_cases hk1_lt : k + 1 < K_dyad
        · have hmem1 : k + 1 ∈ (Finset.range K_dyad).filter (fun j => a_k j < ρ.im) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, hlt_ak1⟩
          have := hk_max (k + 1) hmem1
          dsimp only [id] at this
          omega
        · have hK_eq : K_dyad ≤ k + 1 := not_lt.mp hk1_lt
          have hpow : (2 : ℝ) ^ K_dyad ≤ (2 : ℝ) ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num) hK_eq
          have : X ^ 2 ≤ (2 : ℝ) ^ (k + 1) * T :=
            hK_ge.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
          linarith [not_le.mp hgt]
      obtain ⟨k, hk1, hk2, hk3⟩ := h_exists
      exact ⟨k, hk1, hρZ, hk2, hk3⟩
    · rintro ⟨k, _, hρZ, hak, _⟩
      refine ⟨hρZ, lt_of_le_of_lt ?_ hak⟩
      dsimp only [a_k]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
  have hdisj : Set.PairwiseDisjoint (Finset.range K_dyad : Set ℕ) Z_k := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ρ hρi hρj
    have hi := (Finset.mem_filter.mp hρi).2
    have hj := (Finset.mem_filter.mp hρj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hb : b_k i ≤ a_k j := by
        refine (min_le_left _ _).trans ?_
        dsimp only [a_k]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt) (by positivity)
      linarith [hi.2, hj.1]
    · have hb : b_k j ≤ a_k i := by
        refine (min_le_left _ _).trans ?_
        dsimp only [a_k]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hgt) (by positivity)
      linarith [hj.2, hi.1]
  let S_k : ℕ → ℝ → ℂ := fun k x =>
    ∑ ρ ∈ Z_k k, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
      ((((Real.exp δ * x + Real.exp δ * H : ℝ) : ℂ) ^ ρ -
        ((Real.exp δ * x : ℝ) : ℂ) ^ ρ) * mellin δ ρ / ρ)
  have hS_eq : ∀ x : ℝ, S_hi x = ∑ k ∈ Finset.range K_dyad, S_k k x := by
    intro x
    dsimp only [S_hi, S_k]
    rw [hpart, Finset.sum_biUnion hdisj]
  have hS_cs : ∀ x : ℝ, ‖S_hi x‖ ^ 2 ≤ 4 * ∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * ‖S_k k x‖ ^ 2 := by
    intro x
    rw [hS_eq x]
    have h1 : ‖∑ k ∈ Finset.range K_dyad, S_k k x‖ ≤
        ∑ k ∈ Finset.range K_dyad, (Real.sqrt (1 / Real.sqrt 2)) ^ k *
          ((Real.sqrt (Real.sqrt 2)) ^ k * ‖S_k k x‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have hmul : (Real.sqrt (1 / Real.sqrt 2)) ^ k * (Real.sqrt (Real.sqrt 2)) ^ k = 1 := by
        rw [← mul_pow, ← Real.sqrt_mul (by positivity), one_div_mul_cancel (Real.sqrt_pos.mpr (by norm_num)).ne',
          Real.sqrt_one, one_pow]
      rw [← mul_assoc, hmul, one_mul]
    have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K_dyad)
        (fun k => (Real.sqrt (1 / Real.sqrt 2)) ^ k)
        (fun k => (Real.sqrt (Real.sqrt 2)) ^ k * ‖S_k k x‖))
    have hsq1 : ∑ k ∈ Finset.range K_dyad, ((Real.sqrt (1 / Real.sqrt 2)) ^ k) ^ 2 ≤ 4 := by
      have : ∀ k, ((Real.sqrt (1 / Real.sqrt 2)) ^ k) ^ 2 = (1 / Real.sqrt 2) ^ k := fun k => by
        rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity)]
      simp_rw [this]
      exact geom_inv_sqrt2_sum_le K_dyad
    have hsq2 : ∑ k ∈ Finset.range K_dyad, ((Real.sqrt (Real.sqrt 2)) ^ k * ‖S_k k x‖) ^ 2 =
        ∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * ‖S_k k x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity)]
    rw [hsq2] at h2
    have hnn : 0 ≤ ∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * ‖S_k k x‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (sq_nonneg _)
    exact h2.trans (mul_le_mul_of_nonneg_right hsq1 hnn)
  let S_pt : ℝ → ℕ → ℝ → ℂ := fun d k x =>
    ∑ ρ ∈ Z_k k, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
      (((Real.exp δ * (x + d) : ℝ) : ℂ) ^ ρ * mellin δ ρ / ρ)
  have hS_k_split : ∀ k x, ‖S_k k x‖ ^ 2 ≤ 2 * ‖S_pt H k x‖ ^ 2 + 2 * ‖S_pt 0 k x‖ ^ 2 := by
    intro k x
    have heq : S_k k x = S_pt H k x - S_pt 0 k x := by
      dsimp only [S_k, S_pt]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have h1 : Real.exp δ * x + Real.exp δ * H = Real.exp δ * (x + H) := by ring
      have h2 : Real.exp δ * (x + 0) = Real.exp δ * x := by ring
      rw [h1, h2]; ring
    rw [heq]
    have hnorm := norm_sub_le (S_pt H k x) (S_pt 0 k x)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by
      calc (‖S_pt H k x‖ + ‖S_pt 0 k x‖) ^ 2 ≤ 2 * (‖S_pt H k x‖ ^ 2 + ‖S_pt 0 k x‖ ^ 2) := two_sq_le
        _ = _ := by ring)
  have hS_hi_cont : ContinuousOn (fun x => ‖S_hi x‖ ^ 2) (Set.Icc X (2 * X)) :=
    continuousOn_S_diff Z_hi (by linarith) (by linarith)
  have hS_pt_cont : ∀ d : ℝ, 0 ≤ d → ∀ k : ℕ,
      ContinuousOn (fun x => ‖S_pt d k x‖ ^ 2) (Set.Icc X (2 * X)) :=
    fun d hd k => continuousOn_S_pt (Z_k k) (by linarith) hd
  have hsum_int : IntegrableOn (fun x =>
      4 * ∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (2 * ‖S_pt H k x‖ ^ 2 + 2 * ‖S_pt 0 k x‖ ^ 2))
      (Set.Icc X (2 * X)) := by
    have hinner : IntegrableOn (fun x =>
        ∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (2 * ‖S_pt H k x‖ ^ 2 + 2 * ‖S_pt 0 k x‖ ^ 2))
        (Set.Icc X (2 * X)) :=
      integrable_finset_sum _ _ fun k _ =>
        (((hS_pt_cont H (by linarith) k).integrableOn_Icc.const_mul 2).add
          ((hS_pt_cont 0 le_rfl k).integrableOn_Icc.const_mul 2)).const_mul _
    exact hinner.const_mul 4
  have hI_split : (∫ x in Set.Icc X (2 * X), ‖S_hi x‖ ^ 2) ≤
      4 * ∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k *
        (2 * (∫ x in Set.Icc X (2 * X), ‖S_pt H k x‖ ^ 2) +
         2 * (∫ x in Set.Icc X (2 * X), ‖S_pt 0 k x‖ ^ 2)) := by
    have h1 : (∫ x in Set.Icc X (2 * X), ‖S_hi x‖ ^ 2) ≤
        ∫ x in Set.Icc X (2 * X),
          4 * ∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (2 * ‖S_pt H k x‖ ^ 2 + 2 * ‖S_pt 0 k x‖ ^ 2) := by
      refine integral_mono_ae hS_hi_cont.integrableOn_Icc hsum_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
      exact (hS_cs x).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hS_k_split k x) (by positivity)) (by norm_num))
    refine h1.trans_eq ?_
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rw [setIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add
        ((hS_pt_cont H (by linarith) k).integrableOn_Icc.const_mul 2)
        ((hS_pt_cont 0 le_rfl k).integrableOn_Icc.const_mul 2),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    · intro k _
      exact (((hS_pt_cont H (by linarith) k).integrableOn_Icc.const_mul 2).add
        ((hS_pt_cont 0 le_rfl k).integrableOn_Icc.const_mul 2)).const_mul _
  let B_k : ℝ → ℕ → ℝ := fun Y k => ∑ m ∈ idx Y,
    if lo Y m / 4 ≤ 2 * a_k k ∧ a_k k < 2 * hi Y m then
      min (2 * a_k k) (2 * hi Y m) * (l / (m : ℝ)) ^ 2 else 0
  let U_k : ℝ → ℕ → ℝ := fun Y k =>
    if a_k k < Y ∧ Y / (Real.log Y) ^ 2 ≤ 4 * a_k k then min (2 * a_k k) Y * l ^ 2 else 0
  have hend : ∀ d : ℝ, 0 ≤ d → d ≤ H → ∀ k ∈ Finset.range K_dyad,
      (∫ x in Set.Icc X (2 * X), ‖S_pt d k x‖ ^ 2) ≤
        128 * D * (X ^ 2 / (a_k k) ^ 2) *
          (2 * a_k k * l + B_k X k + U_k X k + B_k (2 * X) k + U_k (2 * X) k) := by
    intro d hd0 hdH k hk
    have ha1 : 1 ≤ a_k k := by
      dsimp only [a_k]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hab : a_k k < b_k k := lt_min (by dsimp [a_k]; rw [pow_succ']; nlinarith) (hk_lt k hk)
    have hb2a : b_k k ≤ 2 * a_k k := (min_le_left _ _).trans_eq (by dsimp [a_k]; rw [pow_succ']; ring)
    have hbX2 : b_k k ≤ X ^ 2 := min_le_right _ _
    exact high_zero_block_endpoint_bound hRH D hDpos hD hX hH1 hHX hd0 hdH ha1 hab hb2a hbX2 Z hZ
  have hsum_main : (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k *
        (2 * (∫ x in Set.Icc X (2 * X), ‖S_pt H k x‖ ^ 2) +
         2 * (∫ x in Set.Icc X (2 * X), ‖S_pt 0 k x‖ ^ 2))) ≤
      36864 * D * V := by
    have hper_k : ∀ k ∈ Finset.range K_dyad,
        (Real.sqrt 2) ^ k *
          (2 * (∫ x in Set.Icc X (2 * X), ‖S_pt H k x‖ ^ 2) +
           2 * (∫ x in Set.Icc X (2 * X), ‖S_pt 0 k x‖ ^ 2)) ≤
        512 * D * ((Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) *
          (2 * a_k k * l + (B_k X k + U_k X k) + (B_k (2 * X) k + U_k (2 * X) k))) := by
      intro k hk
      have h1 := hend H (by linarith) le_rfl k hk
      have h2 := hend 0 le_rfl (by linarith) k hk
      have hsum := add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2))
      refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
      ring
    have hT_sum : (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (2 * a_k k * l)) ≤
        8 * V := by
      have hterm : ∀ k ∈ Finset.range K_dyad,
          (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (2 * a_k k * l) =
          2 * H * X * l * (1 / Real.sqrt 2) ^ k := by
        intro k _
        have hane : a_k k ≠ 0 := by dsimp [a_k]; positivity
        have hHX_T : X ^ 2 / T = H * X := by
          dsimp [T]; field_simp [show X ≠ 0 by linarith, show H ≠ 0 by linarith]
        have hsqrt2_div : (Real.sqrt 2) ^ k / (2 : ℝ) ^ k = (1 / Real.sqrt 2) ^ k := by
          rw [div_pow, one_pow, div_eq_mul_inv, div_eq_mul_inv]
          have h2 : (2 : ℝ) ^ k = (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k := by
            rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
          rw [h2, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k (Real.sqrt_pos.mpr (by norm_num)).ne'), one_mul]
        calc (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (2 * a_k k * l)
            = 2 * (X ^ 2 / T) * l * ((Real.sqrt 2) ^ k / (2 : ℝ) ^ k) := by
              dsimp only [a_k]; field_simp [hane, (by positivity : T ≠ 0)]
          _ = 2 * H * X * l * (1 / Real.sqrt 2) ^ k := by rw [hHX_T, hsqrt2_div]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hl0 : 0 ≤ l := (log_two_X_ge_one (by linarith)).trans' zero_le_one
      have hgeom := geom_inv_sqrt2_sum_le K_dyad
      have hV := H_X_l_le_V (X := X) (H := H) (by linarith) hH1 hHX
      calc 2 * H * X * l * ∑ k ∈ Finset.range K_dyad, (1 / Real.sqrt 2) ^ k
          ≤ 2 * H * X * l * 4 := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 8 * (H * X * l) := by ring
        _ ≤ 8 * V := mul_le_mul_of_nonneg_left hV (by norm_num)
    have hU1 := high_zero_dyadic_sum_bound (X := X) (H := H) (Y := X) hX hH1 hHX le_rfl (by linarith) K_dyad
    have hU2 := high_zero_dyadic_sum_bound (X := X) (H := H) (Y := 2 * X) hX hH1 hHX (by linarith) le_rfl K_dyad
    calc (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k *
            (2 * (∫ x in Set.Icc X (2 * X), ‖S_pt H k x‖ ^ 2) +
             2 * (∫ x in Set.Icc X (2 * X), ‖S_pt 0 k x‖ ^ 2)))
        ≤ ∑ k ∈ Finset.range K_dyad, 512 * D * ((Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) *
            (2 * a_k k * l + (B_k X k + U_k X k) + (B_k (2 * X) k + U_k (2 * X) k))) :=
          Finset.sum_le_sum hper_k
      _ = 512 * D * ((∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (2 * a_k k * l)) +
            (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (B_k X k + U_k X k)) +
            (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (B_k (2 * X) k + U_k (2 * X) k))) := by
          rw [← Finset.mul_sum]; congr 1
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ 512 * D * (8 * V + 28 * V + 28 * V) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hU1' : (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (B_k X k + U_k X k)) ≤ 28 * V := hU1
          have hU2' : (∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k * (X ^ 2 / (a_k k) ^ 2) * (B_k (2 * X) k + U_k (2 * X) k)) ≤ 28 * V := hU2
          linarith [hT_sum, hU1', hU2']
      _ ≤ 36864 * D * V := by
          have hV_nn : 0 ≤ V := (H_X_l_le_V (X := X) (H := H) (by linarith) hH1 hHX).trans'
            (mul_nonneg (by positivity) ((log_two_X_ge_one (by linarith)).trans' zero_le_one))
          nlinarith
  calc (∫ x in Set.Icc X (2 * X), ‖S_hi x‖ ^ 2)
      ≤ 4 * ∑ k ∈ Finset.range K_dyad, (Real.sqrt 2) ^ k *
          (2 * (∫ x in Set.Icc X (2 * X), ‖S_pt H k x‖ ^ 2) +
           2 * (∫ x in Set.Icc X (2 * X), ‖S_pt 0 k x‖ ^ 2)) := hI_split
    _ ≤ 4 * (36864 * D * V) := mul_le_mul_of_nonneg_left hsum_main (by norm_num)
    _ = 147456 * D * V := by ring


end TriangleLogSavingSZ4

end
