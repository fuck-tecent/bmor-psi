import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.SmallPrimeSieve
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.ProductBVBounds
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.Term2Upper
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.Term3Upper
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.LargeTailUpper

theorem Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen : (by
  classical
  exact
    let good : ℕ → ℕ := fun N =>
      ((Finset.Icc (N / 3) (2 * N / 3)).filter (fun p : ℕ =>
        let m := N - p
        p.Prime ∧ (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ m = q * r) ∧
          Nat.Coprime ((p - 1) / 2) ((m - 1) / 2) ∧
          Nat.Coprime ((p + 1) / 2) ((m + 1) / 2))).card
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 12 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → 12 ∣ N →
        c * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) ≤ (good N : ℝ)) := by
  classical
  dsimp only
  let good : ℕ → ℕ := fun N =>
    ((Finset.Icc (N / 3) (2 * N / 3)).filter (fun p : ℕ =>
      let m := N - p
      p.Prime ∧ (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ m = q * r) ∧
        Nat.Coprime ((p - 1) / 2) ((m - 1) / 2) ∧
        Nat.Coprime ((p + 1) / 2) ((m + 1) / 2))).card
  -- Step 1: Positivity of the Chen weighted sieve bracket `Br ≥ 1 / 800`
  set sl := Taske724d7d203de1af512de02c5_slack
  set a1 := Taske724d7d203de1af512de02c5_a1
  set a2 := Taske724d7d203de1af512de02c5_a2
  set b3 := Taske724d7d203de1af512de02c5_b3
  set C := Taske724d7d203de1af512de02c5_C
  have hs0 : 0 ≤ sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have hs1 : 0 < 1 - sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have hs1le : 1 - sl ≤ 1 := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have hs2 : 0 < 1 - 2 * sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have ha2 : 0 ≤ a2 := by
    dsimp [a2, Taske724d7d203de1af512de02c5_a2]
    have h1 : 0 < Real.log ((8 / 3 : ℝ) * (3 - 8 * Taske724d7d203de1af512de02c5_slack) /
        (4 / 3 - 8 * Taske724d7d203de1af512de02c5_slack)) :=
      Real.log_pos (by unfold Taske724d7d203de1af512de02c5_slack; norm_num)
    have h2 : 0 < 4 - 8 * Taske724d7d203de1af512de02c5_slack := by
      unfold Taske724d7d203de1af512de02c5_slack; norm_num
    positivity
  have hb3 : 0 ≤ b3 := by dsimp [b3, Taske724d7d203de1af512de02c5_b3]; positivity
  obtain ⟨hC0, hC1, hNum⟩ := Taske724d7d203de1af512de02c5_chen_numeric
  set Br : ℝ :=
    (1 - sl) * a1 -
      (1 / 2 : ℝ) * ((1 + sl) * a2) -
      (1 / 2 : ℝ) * ((1 + sl) ^ (3 : ℕ) * b3 * C * 3 / (8 * (1 - sl) * (1 - 2 * sl)))
  have hBr_ge : (1 / 800 : ℝ) ≤ Br := by
    have h8Br : (1 / 100 : ℝ) ≤ 8 * (1 - sl) ^ (2 : ℕ) * Br := by
      have hterm2 : 4 * (1 - sl) ^ (2 : ℕ) * (1 + sl) * a2 ≤ 4 * (1 + sl) ^ (2 : ℕ) * a2 := by
        have hsq : (1 - sl) ^ (2 : ℕ) ≤ 1 + sl := by nlinarith
        have hmul : 4 * (1 - sl) ^ (2 : ℕ) * (1 + sl) ≤ 4 * (1 + sl) ^ (2 : ℕ) := by nlinarith
        exact mul_le_mul_of_nonneg_right hmul ha2
      have hterm3 : (3 / 2 : ℝ) * (1 - sl) * (1 + sl) ^ (3 : ℕ) * b3 * C / (1 - 2 * sl) ≤
          (3 / 2 : ℝ) * (1 + sl) ^ (3 : ℕ) * b3 * (3631 / 10000) / (1 - 2 * sl) := by
        have h1C : (1 - sl) * C ≤ 3631 / 10000 := by nlinarith
        have hnum_le : (3 / 2 : ℝ) * (1 - sl) * (1 + sl) ^ (3 : ℕ) * b3 * C ≤
            (3 / 2 : ℝ) * (1 + sl) ^ (3 : ℕ) * b3 * (3631 / 10000) := by
          have hfac : 0 ≤ (3 / 2 : ℝ) * (1 + sl) ^ (3 : ℕ) * b3 := by positivity
          calc (3 / 2 : ℝ) * (1 - sl) * (1 + sl) ^ (3 : ℕ) * b3 * C
              = ((3 / 2 : ℝ) * (1 + sl) ^ (3 : ℕ) * b3) * ((1 - sl) * C) := by ring
            _ ≤ ((3 / 2 : ℝ) * (1 + sl) ^ (3 : ℕ) * b3) * (3631 / 10000) :=
                mul_le_mul_of_nonneg_left h1C hfac
            _ = (3 / 2 : ℝ) * (1 + sl) ^ (3 : ℕ) * b3 * (3631 / 10000) := by ring
        exact div_le_div_of_nonneg_right hnum_le hs2.le
      have hexp : 8 * (1 - sl) ^ (2 : ℕ) * Br =
          8 * (1 - sl) ^ (3 : ℕ) * a1 -
          4 * (1 - sl) ^ (2 : ℕ) * (1 + sl) * a2 -
          (3 / 2 : ℝ) * (1 - sl) * (1 + sl) ^ (3 : ℕ) * b3 * C / (1 - 2 * sl) := by
        dsimp [Br]
        field_simp [hs1.ne', hs2.ne']
        ring
      rw [hexp]
      linarith [hNum, hterm2, hterm3]
    have h8pos : 0 < 8 * (1 - sl) ^ (2 : ℕ) := by positivity
    have h8le : 8 * (1 - sl) ^ (2 : ℕ) ≤ 8 := by nlinarith
    have hBr_nn : 0 ≤ Br := by
      by_contra hlt; push Not at hlt
      have : 8 * (1 - sl) ^ (2 : ℕ) * Br < 0 := mul_neg_of_pos_of_neg h8pos hlt
      linarith
    have h8mul : 8 * (1 - sl) ^ (2 : ℕ) * Br ≤ 8 * Br :=
      mul_le_mul_of_nonneg_right h8le hBr_nn
    linarith
  -- Step 2: Fix `K0` large enough to absorb the large-prime tail `largeTailRough K0 N`
  obtain ⟨c1, hc1, hV1rel⟩ := TwoSidedPrimitiveChen.V1_lower_relative
  obtain ⟨C_lg, hClg, hLg⟩ := TwoSidedPrimitiveChen.large_q_tail_upper
  obtain ⟨cV, hcV, hVlow⟩ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_lower
  set K0 : ℝ := max 100 (1600 * C_lg / c1)
  have hK0 : 100 ≤ K0 := le_max_left _ _
  have hK0_pos : 0 < K0 := by linarith
  have hClg_le : C_lg / K0 ≤ c1 / 1600 := by
    have hK_ge : 1600 * C_lg / c1 ≤ K0 := le_max_right _ _
    have h1 : 1600 * C_lg ≤ K0 * c1 := by
      have := (div_le_iff₀ hc1).mp hK_ge
      linarith
    rw [div_le_div_iff₀ hK0_pos (by norm_num : (0 : ℝ) < 1600)]
    linarith
  -- Step 3: Eventual dominance of `sqBadSet N` (`≤ 3 * N^(7/8)`) over the target scale
  have hsq_dom : ∀ᶠ N : ℕ in Filter.atTop,
      3 * (N : ℝ) ^ (7 / 8 : ℝ) ≤
        (c1 * cV / 9600) * (N : ℝ) /
          ((Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (Real.log (N : ℝ))) := by
    have hlog3 : ∀ᶠ N : ℕ in Filter.atTop,
        (Real.log (N : ℝ)) ^ (3 : ℕ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
      have h := tendsto_natCast_atTop_atTop.eventually
        (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 3 (by norm_num : (0 : ℝ) < 1 / 16))
      filter_upwards [h] with N hN
      simpa [Real.rpow_natCast] using hN
    have hN16 : ∀ᶠ N : ℕ in Filter.atTop,
        3 * 9600 / (c1 * cV) ≤ (N : ℝ) ^ (1 / 16 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (3 * 9600 / (c1 * cV))
    filter_upwards [hlog3, hN16, Filter.eventually_ge_atTop 1000] with N hlog3N hN16N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN_ge1 : (1 : ℝ) < Real.log (N : ℝ) := by
      have : Real.exp 1 < (N : ℝ) := by
        linarith [Real.exp_one_lt_d9, show (1000 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
      have h1 := Real.log_lt_log (Real.exp_pos 1) this
      rwa [Real.log_exp] at h1
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_ge1
    have hll_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
      (Real.log_le_sub_one_of_pos hlogN_pos).trans (by linarith)
    have hden_le : (Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (Real.log (N : ℝ)) ≤
        (Real.log (N : ℝ)) ^ (3 : ℕ) := by
      calc (Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (Real.log (N : ℝ))
          ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_left hll_le (by positivity)
        _ = (Real.log (N : ℝ)) ^ (3 : ℕ) := by ring
    have h1 : 3 * ((Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (Real.log (N : ℝ))) ≤
        (c1 * cV / 9600) * (N : ℝ) ^ (1 / 8 : ℝ) := by
      have hA : 3 ≤ (c1 * cV / 9600) * (N : ℝ) ^ (1 / 16 : ℝ) := by
        change 3 * 9600 / (c1 * cV) ≤ (N : ℝ) ^ (1 / 16 : ℝ) at hN16N
        have h' := (div_le_iff₀ (show 0 < c1 * cV by positivity)).mp hN16N
        rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 9600)]
        linarith
      have hB := mul_le_mul hA (hden_le.trans hlog3N) (by positivity) (by positivity)
      refine hB.trans_eq ?_
      rw [mul_assoc, ← Real.rpow_add hNpos]; norm_num
    rw [le_div_iff₀ (by positivity)]
    calc 3 * (N : ℝ) ^ (7 / 8 : ℝ) *
          ((Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (Real.log (N : ℝ)))
        = (N : ℝ) ^ (7 / 8 : ℝ) *
            (3 * ((Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (Real.log (N : ℝ)))) := by ring
      _ ≤ (N : ℝ) ^ (7 / 8 : ℝ) * ((c1 * cV / 9600) * (N : ℝ) ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hNpos.le _)
      _ = (c1 * cV / 9600) * ((N : ℝ) ^ (7 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ = (c1 * cV / 9600) * (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  -- Step 4: Combine all four sieve terms and `sqBadSet_card_le`
  have hev : ∀ᶠ N : ℕ in Filter.atTop, 12 ∣ N →
      (c1 * cV / 9600) * (N : ℝ) /
        ((Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (Real.log (N : ℝ))) ≤ (good N : ℝ) := by
    filter_upwards [TwoSidedPrimitiveChen.term1_lower K0 hK0,
      TwoSidedPrimitiveChen.term2_upper K0 hK0,
      TwoSidedPrimitiveChen.term3_upper K0 hK0,
      hLg K0 hK0,
      hV1rel K0 hK0,
      TwoSidedPrimitiveChen.scale_order_eventually K0 hK0,
      hsq_dom,
      Filter.eventually_ge_atTop 10000]
      with N hT1 hT2 hT3 hTL hV1 ⟨hy2, hyz, hzN3⟩ hsqd hN h12
    have hM_eq : (TwoSidedPrimitiveChen.Mof N : ℝ) / 2 = (N : ℝ) / 3 := by
      unfold TwoSidedPrimitiveChen.Mof
      obtain ⟨k, rfl⟩ := h12
      have hk : 2 * (12 * k) / 3 = 8 * k := by omega
      rw [hk]; push_cast; ring
    have hM_pos : (0 : ℝ) < (TwoSidedPrimitiveChen.Mof N : ℝ) := by
      unfold TwoSidedPrimitiveChen.Mof; exact_mod_cast (by omega : 0 < 2 * N / 3)
    have hM_le : (TwoSidedPrimitiveChen.Mof N : ℝ) ≤ (N : ℝ) := by
      unfold TwoSidedPrimitiveChen.Mof; exact_mod_cast (by omega : 2 * N / 3 ≤ N)
    have hlogM_pos : 0 < Real.log (TwoSidedPrimitiveChen.Mof N : ℝ) :=
      Real.log_pos (by unfold TwoSidedPrimitiveChen.Mof; exact_mod_cast (by omega : 1 < 2 * N / 3))
    have hlogM_le : Real.log (TwoSidedPrimitiveChen.Mof N : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hM_pos hM_le
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by
      have : Real.exp 1 < (N : ℝ) := by
        linarith [Real.exp_one_lt_d9, show (10000 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
      have h1 := Real.log_lt_log (Real.exp_pos 1) this
      rw [Real.log_exp] at h1
      exact Real.log_pos h1
    have hV2_nn : 0 ≤ TwoSidedPrimitiveChen.V2 K0 N (TwoSidedPrimitiveChen.zM N) :=
      (TwoSidedPrimitiveChen.V2_pos K0 N (TwoSidedPrimitiveChen.zM N) hy2).le
    have hV1_nn : 0 ≤ TwoSidedPrimitiveChen.V1 K0 N :=
      (TwoSidedPrimitiveChen.V1_pos (K0 := K0) h12 (by omega)).le
    have hVall_eq : TwoSidedPrimitiveChen.V1Std K0 N *
          TwoSidedPrimitiveChen.V2 K0 N (TwoSidedPrimitiveChen.zM N) =
        TwoSidedPrimitiveChen.VallNotN N (TwoSidedPrimitiveChen.zM N) :=
      TwoSidedPrimitiveChen.V1Std_mul_V2_eq_VallNotN hy2 hyz
    have hV12_ge : (c1 / Real.log (Real.log (N : ℝ))) *
          TwoSidedPrimitiveChen.VallNotN N (TwoSidedPrimitiveChen.zM N) ≤
        TwoSidedPrimitiveChen.V1 K0 N *
          TwoSidedPrimitiveChen.V2 K0 N (TwoSidedPrimitiveChen.zM N) := by
      have h1 := mul_le_mul_of_nonneg_right (hV1 h12).1 hV2_nn
      rw [mul_assoc, hVall_eq] at h1
      exact h1
    have hVall_ge : cV / Real.log (N : ℝ) ≤
        TwoSidedPrimitiveChen.VallNotN N (TwoSidedPrimitiveChen.zM N) := by
      have hz3 : 3 ≤ TwoSidedPrimitiveChen.zM N := by omega
      have h1 := (hVlow (TwoSidedPrimitiveChen.zM N) hz3).trans
        (TwoSidedPrimitiveChen.VallNotN_ge_V N (TwoSidedPrimitiveChen.zM N))
      have hlogz_pos : 0 < Real.log (TwoSidedPrimitiveChen.zM N : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < TwoSidedPrimitiveChen.zM N))
      have hlogz_le : Real.log (TwoSidedPrimitiveChen.zM N : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < TwoSidedPrimitiveChen.zM N))
          (by exact_mod_cast (by omega : TwoSidedPrimitiveChen.zM N ≤ N))
      exact (div_le_div_of_nonneg_left hcV.le hlogz_pos hlogz_le).trans h1
    have hVall_nn : 0 ≤ TwoSidedPrimitiveChen.VallNotN N (TwoSidedPrimitiveChen.zM N) :=
      (by positivity : (0 : ℝ) ≤ cV / Real.log (N : ℝ)).trans hVall_ge
    -- Combine Terms 1, 2, 3
    set X0 : ℝ := ((TwoSidedPrimitiveChen.Mof N : ℝ) / 2) *
      TwoSidedPrimitiveChen.V1 K0 N * TwoSidedPrimitiveChen.V2 K0 N (TwoSidedPrimitiveChen.zM N) /
      Real.log (TwoSidedPrimitiveChen.Mof N : ℝ)
    set Xall : ℝ := ((TwoSidedPrimitiveChen.Mof N : ℝ) / 2) *
      TwoSidedPrimitiveChen.VallNotN N (TwoSidedPrimitiveChen.zM N) /
      Real.log (TwoSidedPrimitiveChen.Mof N : ℝ)
    have hX0_nn : 0 ≤ X0 := by dsimp [X0]; positivity
    have hXall_nn : 0 ≤ Xall := by dsimp [Xall]; positivity
    have hX0_ge : (c1 / Real.log (Real.log (N : ℝ))) * Xall ≤ X0 := by
      dsimp [X0, Xall]
      have h1 : (c1 / Real.log (Real.log (N : ℝ))) *
            (((TwoSidedPrimitiveChen.Mof N : ℝ) / 2) *
              TwoSidedPrimitiveChen.VallNotN N (TwoSidedPrimitiveChen.zM N)) ≤
          ((TwoSidedPrimitiveChen.Mof N : ℝ) / 2) *
            (TwoSidedPrimitiveChen.V1 K0 N *
              TwoSidedPrimitiveChen.V2 K0 N (TwoSidedPrimitiveChen.zM N)) := by
        have h := mul_le_mul_of_nonneg_left hV12_ge
          (show 0 ≤ (TwoSidedPrimitiveChen.Mof N : ℝ) / 2 by positivity)
        linarith
      have h2 := div_le_div_of_nonneg_right h1 hlogM_pos.le
      exact (h2.trans' (le_of_eq (by ring))).trans_eq (by ring)
    have h123 : Br * X0 ≤
        ((TwoSidedPrimitiveChen.roughSet K0 N).card : ℝ) -
          (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc (TwoSidedPrimitiveChen.zM N)
            (TwoSidedPrimitiveChen.yM N)).filter (fun q => q.Prime ∧ ¬ q ∣ N),
            ((TwoSidedPrimitiveChen.sliceSet K0 N q).card : ℝ)) -
          (1 / 2 : ℝ) * ((TwoSidedPrimitiveChen.tripleSet K0 N).card : ℝ) := by
      have hT1' := hT1 h12
      have hT2' := hT2 h12
      have hT3' := hT3 h12
      have hrew1 : (1 - sl) * a1 * ((TwoSidedPrimitiveChen.Mof N : ℝ) / 2) *
            TwoSidedPrimitiveChen.V1 K0 N * TwoSidedPrimitiveChen.V2 K0 N (TwoSidedPrimitiveChen.zM N) /
            Real.log (TwoSidedPrimitiveChen.Mof N : ℝ) = (1 - sl) * a1 * X0 := by
        dsimp [X0]; ring
      have hrew2 : (1 + sl) * a2 * ((TwoSidedPrimitiveChen.Mof N : ℝ) / 2) *
            TwoSidedPrimitiveChen.V1 K0 N * TwoSidedPrimitiveChen.V2 K0 N (TwoSidedPrimitiveChen.zM N) /
            Real.log (TwoSidedPrimitiveChen.Mof N : ℝ) = (1 + sl) * a2 * X0 := by
        dsimp [X0]; ring
      have hrew3 : (1 + sl) ^ (3 : ℕ) * b3 * C * 3 / (8 * (1 - sl) * (1 - 2 * sl)) *
            ((TwoSidedPrimitiveChen.Mof N : ℝ) / 2) * TwoSidedPrimitiveChen.V1 K0 N *
            TwoSidedPrimitiveChen.V2 K0 N (TwoSidedPrimitiveChen.zM N) /
            Real.log (TwoSidedPrimitiveChen.Mof N : ℝ) =
          ((1 + sl) ^ (3 : ℕ) * b3 * C * 3 / (8 * (1 - sl) * (1 - 2 * sl))) * X0 := by
        dsimp [X0]; ring
      rw [hrew1] at hT1'
      rw [hrew2] at hT2'
      rw [hrew3] at hT3'
      have hBr_eq : Br * X0 = (1 - sl) * a1 * X0 - (1 / 2 : ℝ) * ((1 + sl) * a2 * X0) -
          (1 / 2 : ℝ) * (((1 + sl) ^ (3 : ℕ) * b3 * C * 3 / (8 * (1 - sl) * (1 - 2 * sl))) * X0) := by
        dsimp [Br]; ring
      linarith
    have hmain_ge : (c1 / (800 * Real.log (Real.log (N : ℝ)))) * Xall ≤ Br * X0 := by
      have h1 : (1 / 800 : ℝ) * X0 ≤ Br * X0 := mul_le_mul_of_nonneg_right hBr_ge hX0_nn
      have h2 : (1 / 800 : ℝ) * ((c1 / Real.log (Real.log (N : ℝ))) * Xall) ≤ (1 / 800 : ℝ) * X0 :=
        mul_le_mul_of_nonneg_left hX0_ge (by norm_num)
      refine (h2.trans h1).trans' (le_of_eq ?_)
      ring
    have hlg_le : ((TwoSidedPrimitiveChen.largeTailRough K0 N).card : ℝ) ≤
        (c1 / (1600 * Real.log (Real.log (N : ℝ)))) * Xall := by
      have hL' := hTL h12
      have hrewL : (C_lg / (K0 * Real.log (Real.log (N : ℝ)))) *
            ((TwoSidedPrimitiveChen.Mof N : ℝ) / 2) *
            TwoSidedPrimitiveChen.VallNotN N (TwoSidedPrimitiveChen.zM N) /
            Real.log (TwoSidedPrimitiveChen.Mof N : ℝ) =
          (C_lg / K0 / Real.log (Real.log (N : ℝ))) * Xall := by
        dsimp [Xall]; ring
      rw [hrewL] at hL'
      have hcoef : C_lg / K0 / Real.log (Real.log (N : ℝ)) ≤ c1 / (1600 * Real.log (Real.log (N : ℝ))) := by
        have h1 := div_le_div_of_nonneg_right hClg_le hll_pos.le
        refine h1.trans_eq ?_
        field_simp [hll_pos.ne']
      exact hL'.trans (mul_le_mul_of_nonneg_right hcoef hXall_nn)
    have hnet_ge : (c1 * cV / 4800) * (N : ℝ) /
          ((Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (Real.log (N : ℝ))) ≤
        (c1 / (1600 * Real.log (Real.log (N : ℝ)))) * Xall := by
      have hXall_ge : ((N : ℝ) / 3) * (cV / Real.log (N : ℝ)) / Real.log (N : ℝ) ≤ Xall := by
        dsimp [Xall]
        rw [hM_eq]
        have hnum : ((N : ℝ) / 3) * (cV / Real.log (N : ℝ)) ≤
            ((N : ℝ) / 3) * TwoSidedPrimitiveChen.VallNotN N (TwoSidedPrimitiveChen.zM N) :=
          mul_le_mul_of_nonneg_left hVall_ge (by positivity)
        exact (div_le_div_of_nonneg_right hnum hlogN_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hlogM_pos hlogM_le)
      have hmul := mul_le_mul_of_nonneg_left hXall_ge
        (show 0 ≤ c1 / (1600 * Real.log (Real.log (N : ℝ))) by positivity)
      refine hmul.trans' (le_of_eq ?_)
      field_simp [hlogN_pos.ne', hll_pos.ne']
      ring
    have hsq_le : ((TwoSidedPrimitiveChen.sqBadSet N).card : ℝ) ≤
        (c1 * cV / 9600) * (N : ℝ) /
          ((Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (Real.log (N : ℝ))) :=
      (TwoSidedPrimitiveChen.sqBadSet_card_le (by omega)).trans hsqd
    have hchen := TwoSidedPrimitiveChen.chen_weighted_inequality_rough (K0 := K0) h12 (by omega) hyz hzN3
    have hgood_eq : (TwoSidedPrimitiveChen.goodSet N).card = good N := by
      unfold TwoSidedPrimitiveChen.goodSet good
      congr 1
    rw [hgood_eq] at hchen
    have hhalf_sub : (c1 / (800 * Real.log (Real.log (N : ℝ)))) * Xall -
          (c1 / (1600 * Real.log (Real.log (N : ℝ)))) * Xall =
        (c1 / (1600 * Real.log (Real.log (N : ℝ)))) * Xall := by ring
    have hhalf_net : (c1 * cV / 4800) * (N : ℝ) /
          ((Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (Real.log (N : ℝ))) -
        (c1 * cV / 9600) * (N : ℝ) /
          ((Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (Real.log (N : ℝ))) =
        (c1 * cV / 9600) * (N : ℝ) /
          ((Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (Real.log (N : ℝ))) := by ring
    linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  exact ⟨c1 * cV / 9600, by positivity, max 12 N₁, le_max_left _ _,
    fun N hN h12 => hN₁ N ((le_max_right 12 N₁).trans hN) h12⟩
