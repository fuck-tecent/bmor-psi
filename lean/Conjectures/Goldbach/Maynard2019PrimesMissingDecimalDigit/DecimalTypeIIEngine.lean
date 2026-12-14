import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIIPieces

/-!
# Uncoupled Bilinear Type II Master Engine (`typeII_uncoupled_siftSet_le`)

Combines `DecimalTypeIIPieces` with `decimalHarmanWeight_fourier_discrepancy_le` and
`major_arc_coprimeGt1_sum_le` to prove the uniform uncoupled bilinear Type II theorem
covering both `[X^(36005/100000), X^(42495/100000)]` and `[X^(57505/100000), X^(63991/100000)]`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset

section EngineHelpers

/-- Helper: unify Case A (`[X^0.36005, X^0.42495]`) and Case B (`[X^0.57505, X^0.63991]`)
into a single bilinear weight `c_main + c_small` with `I_N ⊆ [X^0.36005, X^0.42495]`. -/
private lemma typeII_case_unify {k z L : ℕ} (hk500 : 500000 ≤ k)
    {C_w C_mult : ℝ} (hCw : 1 ≤ C_w) (hCmult : 1 ≤ C_mult)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ)) (hzL : z ≤ L)
    (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ)
    (hU_case : (∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧
        (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
      (∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧
        (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000)))
    (hU : ∀ u ∈ U_set, 1 ≤ u ∧ isRough z u ∧ |α_u u| ≤ C_w)
    (hV : ∀ v ∈ V_set, 1 ≤ v ∧ isRough z v ∧ |β_v v| ≤ C_w)
    (hmult : ∀ m : ℕ, m < 10 ^ k →
      ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L (m / v)), |β_v v| ≤ C_mult) :
    let X : ℝ := ((10 ^ k : ℕ) : ℝ)
    let C_B : ℝ := max C_w C_mult
    let s_sm : ℕ := k / 30000
    let c_full : ℕ → ℝ := fun x =>
      ∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
        if u * v * n = x then α_u u * β_v v else 0
    ∃ (I_M I_N : Finset ℕ) (a_M b_N c_small : ℕ → ℝ),
      (∀ m ∈ I_M, 1 ≤ m ∧ isRough z m ∧ |a_M m| ≤ C_B) ∧
      (∀ n ∈ I_N, X ^ ((36005 : ℝ) / 100000) ≤ (n : ℝ) ∧ (n : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) ∧
        isRough z n ∧ |b_N n| ≤ C_B) ∧
      (∀ x < 10 ^ k, c_full x = (∑ m ∈ I_M, ∑ n ∈ I_N, if m * n = x then a_M m * b_N n else 0) + c_small x) ∧
      (∀ x < 10 ^ k, 10 ^ (k - s_sm) ≤ x → c_small x = 0) ∧
      (∀ x < 10 ^ k, |c_small x| ≤ C_B ^ 2 * ((2 ^ 2500 : ℕ) : ℝ)) := by
  classical
  classical
  intro X C_B s_sm c_full
  have hCB : 1 ≤ C_B := le_trans hCw (le_max_left _ _)
  have hCw_CB : C_w ≤ C_B := le_max_left _ _
  have hCm_CB : C_mult ≤ C_B := le_max_right _ _
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hs_le_k : s_sm ≤ k := Nat.div_le_self k 30000
  let B_m : ℕ → ℝ := fun m => ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L (m / v)), β_v v
  have hBm_bd : ∀ m < 10 ^ k, |B_m m| ≤ C_mult := fun m hm =>
    (Finset.abs_sum_le_sum_abs _ _).trans (hmult m hm)
  have hc_full_bilin : ∀ x < 10 ^ k,
      c_full x = ∑ u ∈ U_set, ∑ m ∈ (Finset.Icc 1 (10 ^ k)).filter (isRough z),
        if u * m = x then α_u u * B_m m else 0 := by
    intro x hx
    dsimp [c_full]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu1 := (hU u hu).1
    by_cases hux : u ∣ x ∧ 1 ≤ x / u ∧ isRough z (x / u)
    · symm
      rw [Finset.sum_eq_single (x / u)]
      · rw [if_pos (Nat.mul_div_cancel' hux.1)]
        symm
        dsimp [B_m]; rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv1 := (hV v hv).1
        by_cases hvc : v ∣ x / u ∧ 2 ≤ x / u / v ∧ isRough L (x / u / v)
        · rw [if_pos hvc]
          have hEqn : u * v * (x / u / v) = x := by
            have h1 : v * (x / u / v) = x / u := Nat.mul_div_cancel' hvc.1
            have h2 : u * (x / u) = x := Nat.mul_div_cancel' hux.1
            calc u * v * (x / u / v) = u * (v * (x / u / v)) := by ring
              _ = u * (x / u) := by rw [h1]
              _ = x := h2
          have hmem_sift : x / u / v ∈ (siftSet (10 ^ k) (u * v) L).erase 1 :=
            Finset.mem_erase.mpr ⟨by omega, mem_siftSet.mpr ⟨by omega, lt_of_le_of_lt
              (Nat.le_mul_of_pos_left _ (Nat.mul_pos hu1 hv1)) (hEqn.symm ▸ hx), hEqn.symm ▸ hx, hvc.2.2⟩⟩
          rw [Finset.sum_eq_single (x / u / v)]
          · rw [if_pos hEqn]
          · intro n _ hne; rw [if_neg]; intro heq
            exact hne (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu1 hv1) (heq.trans hEqn.symm))
          · intro hnot; exact absurd hmem_sift hnot
        · rw [if_neg hvc]
          refine Finset.sum_eq_zero fun n hn => ?_
          rw [if_neg]; intro heq
          have h1 : v * n = x / u := Nat.eq_of_mul_eq_mul_left hu1 (by rw [← mul_assoc, heq, Nat.mul_div_cancel' hux.1])
          have hvd : v ∣ x / u := ⟨n, h1.symm⟩
          have hdiv : x / u / v = n := by rw [← h1, Nat.mul_div_cancel_left n hv1]
          have hn2 : 2 ≤ n := by have := (Finset.mem_erase.mp hn).1; have := (mem_siftSet.mp (Finset.mem_erase.mp hn).2).1; omega
          have hnr : isRough L n := (mem_siftSet.mp (Finset.mem_erase.mp hn).2).2.2.2
          exact hvc ⟨hvd, hdiv.symm ▸ hn2, hdiv.symm ▸ hnr⟩
      · intro m _ hne; rw [if_neg]; intro heq
        exact hne (by rw [← heq, Nat.mul_div_cancel_left m hu1])
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hux.2.1, (Nat.div_le_self x u).trans hx.le⟩, hux.2.2⟩)
    · have hlhs : ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
            (if u * v * n = x then α_u u * β_v v else 0) = 0 :=
        Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun n hn => by
          rw [if_neg]; intro heq
          have h1 : u ∣ x := ⟨v * n, by linarith⟩
          have hdiv : x / u = v * n := by rw [← heq, mul_assoc, Nat.mul_div_cancel_left _ hu1]
          have hge1 : 1 ≤ v * n := Nat.mul_pos (hV v hv).1 (mem_siftSet.mp (Finset.mem_erase.mp hn).2).1
          have hr : isRough z (v * n) := isRough_mul (hV v hv).2.1 (isRough_of_le hzL (mem_siftSet.mp (Finset.mem_erase.mp hn).2).2.2.2)
          exact hux ⟨h1, hdiv.symm ▸ hge1, hdiv.symm ▸ hr⟩
      have hrhs : ∑ m ∈ (Finset.Icc 1 (10 ^ k)).filter (isRough z), (if u * m = x then α_u u * B_m m else 0) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          rw [if_neg]; intro heq
          have h1 : u ∣ x := ⟨m, heq.symm⟩
          have hdiv : x / u = m := by rw [← heq, Nat.mul_div_cancel_left m hu1]
          exact hux ⟨h1, hdiv.symm ▸ (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
            hdiv.symm ▸ (Finset.mem_filter.mp hm).2⟩
      rw [hlhs, hrhs]
  rcases hU_case with hCaseA | hCaseB
  · refine ⟨(Finset.Icc 1 (10 ^ k - 1)).filter (isRough z), U_set, B_m, α_u, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hmr⟩
      have hlt : m < 10 ^ k := by
        have := (Finset.mem_Icc.mp hmI).2; have : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num); omega
      exact ⟨(Finset.mem_Icc.mp hmI).1, hmr, (hBm_bd m hlt).trans hCm_CB⟩
    · intro u hu
      exact ⟨(hCaseA u hu).1, (hCaseA u hu).2, (hU u hu).2.1, (hU u hu).2.2.trans hCw_CB⟩
    · intro x hx
      rw [hc_full_bilin x hx, add_zero, Finset.sum_comm]
      have hsub : (Finset.Icc 1 (10 ^ k - 1)).filter (isRough z) ⊆ (Finset.Icc 1 (10 ^ k)).filter (isRough z) :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.sub_le _ 1))
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun u _ => by
          rw [mul_comm m u, mul_comm (B_m m) (α_u u)]
      · intro m hm hnot
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [if_neg]; intro heq
        have hmle : m ≤ 10 ^ k - 1 := by
          have hu1 := (hU u hu).1
          have : m ≤ m * u := Nat.le_mul_of_pos_right m hu1
          omega
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, hmle⟩,
          (Finset.mem_filter.mp hm).2⟩)
    · intro _ _ _; rfl
    · intro _ _; rw [abs_zero]; positivity
  · set N_lo : ℕ := Nat.ceil (X ^ ((36005 : ℝ) / 100000))
    set N_hi : ℕ := ⌊X ^ ((42495 : ℝ) / 100000)⌋₊
    let I_N_B : Finset ℕ := (Finset.Icc N_lo N_hi).filter (isRough z)
    let c_sm : ℕ → ℝ := fun x =>
      ∑ u ∈ U_set, ∑ m ∈ (Finset.Icc 1 (N_lo - 1)).filter (isRough z),
        if u * m = x then α_u u * B_m m else 0
    refine ⟨U_set, I_N_B, α_u, B_m, c_sm, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; exact ⟨(hU u hu).1, (hU u hu).2.1, (hU u hu).2.2.trans hCw_CB⟩
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hmr⟩
      have hlo : X ^ ((36005 : ℝ) / 100000) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hmI).1 : (N_lo : ℝ) ≤ (m : ℝ))
      have hhi : (m : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) :=
        (by exact_mod_cast (Finset.mem_Icc.mp hmI).2 : (m : ℝ) ≤ (N_hi : ℝ)).trans (Nat.floor_le (by positivity))
      have hlt : m < 10 ^ k := by
        have h1 : (m : ℝ) < X := by
          have : X ^ ((42495 : ℝ) / 100000) < X := by
            calc X ^ ((42495 : ℝ) / 100000) < X ^ (1 : ℝ) :=
                  Real.rpow_lt_rpow_of_exponent_lt (by dsimp [X]; exact_mod_cast Nat.one_lt_pow (by omega) (by norm_num : 1 < 10)) (by norm_num)
              _ = X := Real.rpow_one X
          linarith
        dsimp [X] at h1; exact_mod_cast h1
      exact ⟨hlo, hhi, hmr, (hBm_bd m hlt).trans hCm_CB⟩
    · intro x hx
      rw [hc_full_bilin x hx]
      dsimp [c_sm, I_N_B]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hNlo1 : 1 ≤ N_lo := Nat.ceil_pos.mpr (by positivity)
      have hdisj : Disjoint ((Finset.Icc N_lo N_hi).filter (isRough z))
          ((Finset.Icc 1 (N_lo - 1)).filter (isRough z)) :=
        Finset.disjoint_left.mpr fun m hm1 hm2 => by
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).1
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).2
          omega
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro m hm
        rcases Finset.mem_union.mp hm with hm1 | hm2
        · rcases Finset.mem_filter.mp hm1 with ⟨hmI, hmr⟩
          have hNhi_le : N_hi ≤ 10 ^ k := by
            have h1 : (N_hi : ℝ) ≤ X := (Nat.floor_le (by positivity)).trans
              ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one X))
            dsimp [X] at h1; exact_mod_cast h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hNlo1 (Finset.mem_Icc.mp hmI).1,
            (Finset.mem_Icc.mp hmI).2.trans hNhi_le⟩, hmr⟩
        · rcases Finset.mem_filter.mp hm2 with ⟨hmI, hmr⟩
          have hNlo_le : N_lo - 1 ≤ 10 ^ k := by
            have h1 : (N_lo - 1 : ℕ) ≤ ⌊X ^ ((36005 : ℝ) / 100000)⌋₊ := by
              have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ X ^ ((36005 : ℝ) / 100000) by positivity)
              have hfl := Nat.lt_floor_add_one (X ^ ((36005 : ℝ) / 100000))
              have hNlo_lt : (N_lo : ℝ) < (⌊X ^ ((36005 : ℝ) / 100000)⌋₊ : ℝ) + 2 := by dsimp [N_lo]; linarith
              have hNlo_nat : N_lo < ⌊X ^ ((36005 : ℝ) / 100000)⌋₊ + 2 := by exact_mod_cast hNlo_lt
              omega
            have hfl_le : ⌊X ^ ((36005 : ℝ) / 100000)⌋₊ ≤ 10 ^ k := by
              have h2 : (⌊X ^ ((36005 : ℝ) / 100000)⌋₊ : ℝ) ≤ X := (Nat.floor_le (by positivity)).trans
                ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one X))
              dsimp [X] at h2; exact_mod_cast h2
            exact h1.trans hfl_le
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmI).1,
            (Finset.mem_Icc.mp hmI).2.trans hNlo_le⟩, hmr⟩
      · intro m hm hnot
        rw [if_neg]; intro heq
        have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        have hmr := (Finset.mem_filter.mp hm).2
        have hm_le_Nhi : m ≤ N_hi := by
          have hu_lo : X ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) := (hCaseB u hu).1
          have hum_lt : (u : ℝ) * (m : ℝ) < X := by dsimp [X]; exact_mod_cast (heq.symm ▸ hx)
          have hm_leR : (m : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) := by
            have h1 : X ^ ((57505 : ℝ) / 100000) * (m : ℝ) ≤ X := by
              have := mul_le_mul_of_nonneg_right hu_lo (Nat.cast_nonneg m); linarith
            have h2 : X = X ^ ((57505 : ℝ) / 100000) * X ^ ((42495 : ℝ) / 100000) := by
              rw [← Real.rpow_add hXpos]; norm_num
            conv_rhs at h1 => rw [h2]
            exact le_of_mul_le_mul_left h1 (by positivity)
          exact Nat.le_floor hm_leR
        by_cases hmNlo : N_lo ≤ m
        · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmNlo, hm_le_Nhi⟩, hmr⟩))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩, hmr⟩))
    · intro x _ hge
      dsimp [c_sm]
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun m hm => ?_
      rw [if_neg]; intro heq
      have hu_hi := (hCaseB u hu).2
      have hm_le : (m : ℝ) ≤ X ^ ((36005 : ℝ) / 100000) := by
        have hm1 : m ≤ N_lo - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ X ^ ((36005 : ℝ) / 100000) by positivity)
        have hNlo1 : 1 ≤ N_lo := Nat.ceil_pos.mpr (by positivity)
        have h1R : (m : ℝ) ≤ (N_lo : ℝ) - 1 := by
          have : (m : ℝ) ≤ ((N_lo - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
          rwa [Nat.cast_sub hNlo1, Nat.cast_one] at this
        dsimp [N_lo] at h1R; linarith
      have hprod_le : (x : ℝ) ≤ X ^ ((99996 : ℝ) / 100000) := by
        have hxR : (x : ℝ) = (u : ℝ) * (m : ℝ) := by exact_mod_cast heq.symm
        rw [hxR]
        calc (u : ℝ) * (m : ℝ) ≤ X ^ ((63991 : ℝ) / 100000) * X ^ ((36005 : ℝ) / 100000) :=
              mul_le_mul hu_hi hm_le (Nat.cast_nonneg _) (by positivity)
          _ = X ^ ((99996 : ℝ) / 100000) := by rw [← Real.rpow_add hXpos]; norm_num
      have hgeR : X ^ ((99996 : ℝ) / 100000) < ((10 ^ (k - s_sm) : ℕ) : ℝ) := by
        have hexp : (k : ℝ) * ((99996 : ℝ) / 100000) < ((k - s_sm : ℕ) : ℝ) := by
          rw [Nat.cast_sub hs_le_k]
          have hs_le : (s_sm : ℝ) ≤ (k : ℝ) / 30000 := by
            rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self k 30000
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          linarith
        have h1 : X ^ ((99996 : ℝ) / 100000) = (10 : ℝ) ^ ((k : ℝ) * ((99996 : ℝ) / 100000)) := by
          dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [h1, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
      have hxge : ((10 ^ (k - s_sm) : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hge
      linarith
    · intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        have h0 : c_sm 0 = 0 := Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun m hm => by
          have : u * m ≠ 0 := Nat.mul_ne_zero (by have := (hU u hu).1; omega)
            (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega)
          simp [this]
        rw [h0, abs_zero]; positivity
      · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
        by_cases hxr : isRough z x
        · have hdiv_bd : x.divisors.card ≤ 2 ^ 2500 := divisors_card_le_of_isRough_pow10 hx1 hx hz hxr
          have hcol : c_sm x = ∑ u ∈ U_set.filter (fun u => u ∣ x ∧ x / u ∈ (Finset.Icc 1 (N_lo - 1)).filter (isRough z)),
              α_u u * B_m (x / u) := by
            dsimp [c_sm]; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun u hu => ?_
            have hu1 := (hU u hu).1
            by_cases hc : u ∣ x ∧ x / u ∈ (Finset.Icc 1 (N_lo - 1)).filter (isRough z)
            · rw [if_pos hc, Finset.sum_eq_single (x / u)]
              · rw [if_pos (Nat.mul_div_cancel' hc.1)]
              · intro m _ hne; rw [if_neg]; intro heq; exact hne (by rw [← heq, Nat.mul_div_cancel_left m hu1])
              · intro hnot; exact absurd hc.2 hnot
            · rw [if_neg hc]; refine Finset.sum_eq_zero fun m hm => ?_
              rw [if_neg]; intro heq
              exact hc ⟨⟨m, heq.symm⟩, (by rw [← heq, Nat.mul_div_cancel_left m hu1] : x / u = m).symm ▸ hm⟩
          rw [hcol]
          calc |∑ u ∈ U_set.filter (fun u => u ∣ x ∧ x / u ∈ (Finset.Icc 1 (N_lo - 1)).filter (isRough z)),
                  α_u u * B_m (x / u)|
              ≤ ∑ u ∈ U_set.filter (fun u => u ∣ x ∧ x / u ∈ (Finset.Icc 1 (N_lo - 1)).filter (isRough z)),
                  |α_u u * B_m (x / u)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u ∈ U_set.filter (fun u => u ∣ x ∧ x / u ∈ (Finset.Icc 1 (N_lo - 1)).filter (isRough z)),
                  C_B ^ 2 := by
                refine Finset.sum_le_sum fun u hu => ?_
                rcases Finset.mem_filter.mp hu with ⟨huU, _, _⟩
                rw [abs_mul, sq]
                exact mul_le_mul ((hU u huU).2.2.trans hCw_CB)
                  ((hBm_bd (x / u) ((Nat.div_le_self x u).trans_lt hx)).trans hCm_CB) (abs_nonneg _) (by linarith)
            _ ≤ (x.divisors.card : ℝ) * C_B ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hsub_div : U_set.filter (fun u => u ∣ x ∧ x / u ∈ (Finset.Icc 1 (N_lo - 1)).filter (isRough z)) ⊆
                    x.divisors := fun u hu => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hu).2.1, hx0⟩
                exact_mod_cast Finset.card_le_card hsub_div
            _ ≤ C_B ^ 2 * ((2 ^ 2500 : ℕ) : ℝ) := by
                have := mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv_bd : (x.divisors.card : ℝ) ≤ ((2 ^ 2500 : ℕ) : ℝ))
                  (show (0 : ℝ) ≤ C_B ^ 2 by positivity)
                linarith
        · have h0 : c_sm x = 0 := Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun m hm => by
            rw [if_neg]; intro heq
            exact hxr (heq ▸ isRough_mul (hU u hu).2.1 (Finset.mem_filter.mp hm).2)
          rw [h0, abs_zero]; positivity

/-- Helper: bound the non-10-smooth major-arc contribution `majorArcFreqsCoprimeGt1 k Q_maj`. -/
private lemma exists_typeII_coprimeGt1_piece_le {a₀ : ℕ} (ha₀ : a₀ < 10)
    {ε C_B D_bd : ℝ} (hε : 0 < ε) (hCB : 1 ≤ C_B) (hD_pos : 0 < D_bd) :
    ∃ K_cop : ℕ, 10 ^ 8 ≤ K_cop ∧ ∀ k : ℕ, K_cop ≤ k →
      ∀ (c_box : ℕ → ℝ), (∀ x < 10 ^ k, |c_box x| ≤ C_B ^ 2 * D_bd) →
        let X : ℝ := ((10 ^ k : ℕ) : ℝ)
        let Q_maj : ℕ := 200 * k ^ (100 * 10 + 1000)
        ∑ a ∈ majorArcFreqsCoprimeGt1 k Q_maj,
            F10 a₀ k ((a : ℝ) / X) * ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))‖ ≤
          (ε / 10) * (X / (k : ℝ)) := by
  obtain ⟨K_Q, hK_Q⟩ := eventually_poly_le_pow10_rpow (400 : ℝ) 2001 (show (0 : ℝ) < 1 / 3 by norm_num)
  obtain ⟨C13, hC13_pos, hC13_eq⟩ : ∃ C : ℝ, 0 < C ∧ C = (13000 : ℝ) ^ ((13000 : ℕ) : ℝ) :=
    ⟨_, Real.rpow_pos_of_pos (by norm_num) _, rfl⟩
  set K_c1 : ℕ := Nat.ceil ((4 * (10 : ℝ) ^ 10) ^ (4 : ℕ))
  set K_c2 : ℕ := Nat.ceil (24 * 8 * (10 : ℝ) ^ 6 * C_B ^ 2 * D_bd * C13 * 10 / ε)
  refine ⟨max (max K_Q (max K_c1 K_c2)) (10 ^ 8), le_max_right _ _, fun k hk c_box hbox_bd => ?_⟩
  classical
  intro X Q_maj
  have hk_Q : K_Q ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hk_c1 : K_c1 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk_c2 : K_c2 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk))
  have hk108 : 10 ^ 8 ≤ k := le_trans (le_max_right _ _) hk
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk108R : (10 ^ 8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk108
  have hKQ : 400 * (k : ℝ) ^ (2001 : ℕ) ≤ X ^ ((1 : ℝ) / 3) := hK_Q k hk_Q
  have hk_cop1 : (4 * (10 : ℝ) ^ 10) ^ (4 : ℕ) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk_c1)
  have hk_cop2 : 24 * 8 * (10 : ℝ) ^ 6 * C_B ^ 2 * D_bd * C13 * 10 / ε ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk_c2)
  have hbox_L1 : ∀ a : ℕ, ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))‖ ≤
      C_B ^ 2 * D_bd * X := fun a => by
    calc ‖_‖ ≤ ∑ x ∈ Finset.range (10 ^ k), ‖(c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))‖ := norm_sum_le _ _
      _ = ∑ x ∈ Finset.range (10 ^ k), |c_box x| := Finset.sum_congr rfl fun x _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
      _ ≤ ∑ _x ∈ Finset.range (10 ^ k), (C_B ^ 2 * D_bd) :=
          Finset.sum_le_sum fun x hx => hbox_bd x (Finset.mem_range.mp hx)
      _ = C_B ^ 2 * D_bd * X := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [X]; ring
  set L_cop : ℕ := 2001 * (Nat.log 10 k + 1) + 4
  have hQ_pos : 1 ≤ Q_maj := by dsimp [Q_maj]; exact Nat.mul_pos (by norm_num) (pow_pos (by omega) _)
  have hQ_cast : (Q_maj : ℝ) = 200 * (k : ℝ) ^ (2000 : ℕ) := by
    dsimp [Q_maj]; rw [Nat.cast_mul, Nat.cast_pow]; norm_num
  have hQ_le_10k3 : 2 * (Q_maj : ℝ) ≤ (10 : ℝ) ^ (k / 3) := by
    have h10_div : X ^ ((1 : ℝ) / 3) ≤ 10 * (10 : ℝ) ^ (k / 3) := by
      have hdiv : k ≤ 3 * (k / 3) + 2 := by omega
      have hdivR : (k : ℝ) / 3 ≤ ((k / 3 : ℕ) : ℝ) + 1 := by
        have : (k : ℝ) ≤ 3 * ((k / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hdiv
        linarith
      dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (10 : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 3)) ≤ (10 : ℝ) ^ (((k / 3 : ℕ) : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (10 : ℝ) ^ (k / 3) * 10 := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]
        _ = 10 * (10 : ℝ) ^ (k / 3) := by ring
    have h4000 : 10 * (2 * (Q_maj : ℝ)) ≤ 400 * (k : ℝ) ^ (2001 : ℕ) := by
      have hk2000_r : (k : ℝ) ^ (2000 : ℕ) = (k : ℝ) ^ (2000 : ℝ) := (Real.rpow_natCast _ _).symm
      have hk2001_r : (k : ℝ) ^ (2001 : ℕ) = (k : ℝ) ^ (2000 : ℝ) * (k : ℝ) := by
        rw [pow_succ, hk2000_r]
      rw [hQ_cast, hk2000_r, hk2001_r]
      have hk2000 : 0 ≤ (k : ℝ) ^ (2000 : ℝ) := Real.rpow_nonneg hkpos.le _
      have h10k : (10 : ℝ) ≤ (k : ℝ) := by linarith
      calc 10 * (2 * (200 * (k : ℝ) ^ (2000 : ℝ))) = 400 * ((k : ℝ) ^ (2000 : ℝ) * 10) := by ring
        _ ≤ 400 * ((k : ℝ) ^ (2000 : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h10k hk2000) (by norm_num)
    linarith
  have hQ_L : (Q_maj : ℝ) ≤ (10 : ℝ) ^ L_cop := by
    have hk_le : k < 10 ^ (Nat.log 10 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have h1 : Q_maj ≤ 10 ^ 4 * (10 ^ (Nat.log 10 k + 1)) ^ 2000 := by
      dsimp [Q_maj]
      exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hk_le.le 2000)
    have h2 : 10 ^ 4 * (10 ^ (Nat.log 10 k + 1)) ^ 2000 ≤ 10 ^ L_cop := by
      rw [← pow_mul, ← pow_add]; apply Nat.pow_le_pow_right (by norm_num); dsimp [L_cop]; omega
    exact_mod_cast h1.trans h2
  have hdist_bd : (Q_maj : ℝ) / X ≤ (1 / 2 : ℝ) * ((10 : ℝ) ^ (k / 3))⁻¹ * ((10 : ℝ) ^ (k / 3))⁻¹ := by
    have h10k : (10 : ℝ) ^ (k / 3) * (10 : ℝ) ^ (k / 3) * (10 : ℝ) ^ (k / 3) ≤ X := by
      dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_iff₀ hXpos]
    have hpos3 : (0 : ℝ) < (10 : ℝ) ^ (k / 3) := by positivity
    calc (Q_maj : ℝ) ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ (k / 3) := by linarith
      _ = ((1 / 2 : ℝ) * ((10 : ℝ) ^ (k / 3))⁻¹ * ((10 : ℝ) ^ (k / 3))⁻¹) *
            ((10 : ℝ) ^ (k / 3) * (10 : ℝ) ^ (k / 3) * (10 : ℝ) ^ (k / 3)) := by
          field_simp [hpos3.ne']
      _ ≤ ((1 / 2 : ℝ) * ((10 : ℝ) ^ (k / 3))⁻¹ * ((10 : ℝ) ^ (k / 3))⁻¹) * X :=
          mul_le_mul_of_nonneg_left h10k (by positivity)
  have hcop_F10 := major_arc_coprimeGt1_sum_le ha₀ hQ_pos (by linarith) hQ_L hdist_bd
  have hy_ge : (k : ℝ) ^ ((1 : ℝ) / 2) ≤ ((((k / 3) / (L_cop + 1) : ℕ) : ℝ) / 800000) := by
    have hk14_big : 4 * (10 : ℝ) ^ 10 ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpow : (4 * (10 : ℝ) ^ 10) ^ (4 : ℕ) ≤ ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
        have h4 : (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 1 := by norm_num
        rw [h4, Real.rpow_one]; exact hk_cop1
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
    have hL_bd : ((L_cop + 1 : ℕ) : ℝ) ≤ 10000 * (k : ℝ) ^ ((1 : ℝ) / 4) := by
      have hlog10_le : (Nat.log 10 k : ℝ) ≤ 4 * (k : ℝ) ^ ((1 : ℝ) / 4) := by
        have hpow : ((10 ^ Nat.log 10 k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pow_log_le_self 10 (by omega)
        have hl := Real.log_le_log (by positivity) hpow
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hl
        have hlog10 := two_le_log_ten
        have hq := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 4) by positivity)
        rw [Real.log_rpow hkpos] at hq
        have hmul := mul_le_mul_of_nonneg_left hlog10 (Nat.cast_nonneg (α := ℝ) (Nat.log 10 k))
        linarith
      dsimp [L_cop]; push_cast; linarith
    have hdiv_ge : (k : ℝ) / 4 / ((L_cop + 1 : ℕ) : ℝ) - 1 ≤ (((k / 3) / (L_cop + 1) : ℕ) : ℝ) := by
      have hLposN : 0 < L_cop + 1 := Nat.succ_pos L_cop
      have h1 : k / 3 < ((k / 3) / (L_cop + 1) + 1) * (L_cop + 1) := by
        have hdm := Nat.div_add_mod (k / 3) (L_cop + 1)
        have hmd := Nat.mod_lt (k / 3) hLposN
        have hrew : ((k / 3) / (L_cop + 1) + 1) * (L_cop + 1) = (L_cop + 1) * ((k / 3) / (L_cop + 1)) + (L_cop + 1) := by ring
        omega
      have h1R : ((k / 3 : ℕ) : ℝ) < ((((k / 3) / (L_cop + 1) : ℕ) : ℝ) + 1) * ((L_cop + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have hk3_ge : (k : ℝ) / 4 ≤ ((k / 3 : ℕ) : ℝ) := by
        have : k ≤ 3 * (k / 3) + 2 := by omega
        have : (k : ℝ) ≤ 3 * ((k / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast this
        linarith
      have hLpos : (0 : ℝ) < ((L_cop + 1 : ℕ) : ℝ) := by positivity
      have hdiv : (k : ℝ) / 4 / ((L_cop + 1 : ℕ) : ℝ) ≤ (((k / 3) / (L_cop + 1) : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hLpos]; linarith
      linarith
    have hfrac : (k : ℝ) ^ ((3 : ℝ) / 4) / 40000 ≤ (k : ℝ) / 4 / ((L_cop + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hk34 : (k : ℝ) ^ ((3 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4) = (k : ℝ) := by
        rw [← Real.rpow_add hkpos]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hL_bd (show (0 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 4) by positivity)
      have hrew : (k : ℝ) ^ ((3 : ℝ) / 4) * (10000 * (k : ℝ) ^ ((1 : ℝ) / 4)) = 10000 * (k : ℝ) := by
        rw [← mul_assoc, mul_comm ((k : ℝ) ^ ((3 : ℝ) / 4)) 10000, mul_assoc, hk34]
      linarith
    have hk34_split : (k : ℝ) ^ ((3 : ℝ) / 4) = (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hkpos]; norm_num
    have hmain_y : 10 ^ 6 * (k : ℝ) ^ ((1 : ℝ) / 2) ≤ (k : ℝ) ^ ((3 : ℝ) / 4) / 40000 := by
      rw [hk34_split]
      have := mul_le_mul_of_nonneg_left hk14_big (show (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) by positivity)
      linarith
    have hk12_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hk6500_pos : (0 : ℝ) < (k : ℝ) ^ (6500 : ℝ) := Real.rpow_pos_of_pos hkpos _
  have hexp_le : Real.exp (-((((k / 3) / (L_cop + 1) : ℕ) : ℝ) / 800000)) ≤ C13 / (k : ℝ) ^ (6500 : ℝ) := by
    have h1 : Real.exp (-((((k / 3) / (L_cop + 1) : ℕ) : ℝ) / 800000)) ≤ Real.exp (-((k : ℝ) ^ ((1 : ℝ) / 2))) :=
      Real.exp_le_exp.mpr (by linarith)
    refine h1.trans ?_
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hk6500_pos, one_mul]
    have hsub : ((k : ℝ) ^ ((1 : ℝ) / 2) / 13000) ^ (13000 : ℝ) ≤ Real.exp ((k : ℝ) ^ ((1 : ℝ) / 2)) := by
      have hlin : (k : ℝ) ^ ((1 : ℝ) / 2) / 13000 ≤ Real.exp ((k : ℝ) ^ ((1 : ℝ) / 2) / 13000) := by
        linarith [Real.add_one_le_exp ((k : ℝ) ^ ((1 : ℝ) / 2) / 13000)]
      have hpow := Real.rpow_le_rpow (by positivity) hlin (show (0 : ℝ) ≤ 13000 by norm_num)
      rw [← Real.exp_mul] at hpow
      have h13 : ((k : ℝ) ^ ((1 : ℝ) / 2) / 13000) * 13000 = (k : ℝ) ^ ((1 : ℝ) / 2) := by ring
      rwa [h13] at hpow
    have hpow_k : ((k : ℝ) ^ ((1 : ℝ) / 2)) ^ (13000 : ℝ) = (k : ℝ) ^ (6500 : ℝ) := by
      rw [← Real.rpow_mul hkpos.le]; congr 1; norm_num
    have hC13_rpow : (13000 : ℝ) ^ (13000 : ℝ) = C13 := by
      rw [hC13_eq]; norm_num
    rw [Real.div_rpow (by positivity) (by norm_num), hpow_k, hC13_rpow] at hsub
    have hmul := (div_le_iff₀ hC13_pos).mp hsub
    linarith
  have hQ3_pow : (Q_maj : ℝ) ^ (3 : ℕ) = (8 * (10 : ℝ) ^ 6) * (k : ℝ) ^ (6000 : ℝ) := by
    rw [hQ_cast, mul_pow]
    have h200 : (200 : ℝ) ^ (3 : ℕ) = 8 * (10 : ℝ) ^ 6 := by norm_num
    have hk6 : ((k : ℝ) ^ (2000 : ℕ)) ^ (3 : ℕ) = (k : ℝ) ^ (6000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; congr 1; norm_num
    rw [h200, hk6]
  have hk6500_eq : (k : ℝ) ^ (6500 : ℝ) = (k : ℝ) ^ (6000 : ℝ) * ((k : ℝ) ^ (499 : ℝ) * (k : ℝ)) := by
    calc (k : ℝ) ^ (6500 : ℝ) = (k : ℝ) ^ ((6000 : ℝ) + ((499 : ℝ) + 1)) := by congr 1; norm_num
      _ = (k : ℝ) ^ (6000 : ℝ) * (k : ℝ) ^ ((499 : ℝ) + 1) := Real.rpow_add hkpos _ _
      _ = (k : ℝ) ^ (6000 : ℝ) * ((k : ℝ) ^ (499 : ℝ) * (k : ℝ)) := by rw [Real.rpow_add hkpos, Real.rpow_one]
  have hk6000_ne : (k : ℝ) ^ (6000 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hkpos _).ne'
  have hk499_pos : (0 : ℝ) < (k : ℝ) ^ (499 : ℝ) := Real.rpow_pos_of_pos hkpos _
  calc ∑ a ∈ majorArcFreqsCoprimeGt1 k Q_maj,
          F10 a₀ k ((a : ℝ) / X) * ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))‖
      ≤ ∑ a ∈ majorArcFreqsCoprimeGt1 k Q_maj, F10 a₀ k ((a : ℝ) / X) * (C_B ^ 2 * D_bd * X) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hbox_L1 a) (F10_nonneg _ _ _)
    _ = (∑ a ∈ majorArcFreqsCoprimeGt1 k Q_maj, F10 a₀ k ((a : ℝ) / X)) * (C_B ^ 2 * D_bd * X) := by
        rw [← Finset.sum_mul]
    _ ≤ (24 * (Q_maj : ℝ) ^ (3 : ℕ) * (C13 / (k : ℝ) ^ (6500 : ℝ))) * (C_B ^ 2 * D_bd * X) :=
        mul_le_mul_of_nonneg_right (hcop_F10.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))) (by positivity)
    _ = ((24 * 8 * (10 : ℝ) ^ 6 * C_B ^ 2 * D_bd * C13) / (k : ℝ) ^ (499 : ℝ)) * (X / (k : ℝ)) := by
        rw [hQ3_pow, hk6500_eq]
        field_simp [hk6000_ne, hk499_pos.ne', hkpos.ne']
    _ ≤ (ε / 10) * (X / (k : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ hk499_pos]
        have h1 : 24 * 8 * (10 : ℝ) ^ 6 * C_B ^ 2 * D_bd * C13 * 10 ≤ ε * (k : ℝ) := by
          have h := (div_le_iff₀ hε).mp hk_cop2; linarith
        have hk499 : (k : ℝ) ≤ (k : ℝ) ^ (499 : ℝ) := by
          calc (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (k : ℝ) ^ (499 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hεk : ε * (k : ℝ) ≤ ε * (k : ℝ) ^ (499 : ℝ) := mul_le_mul_of_nonneg_left hk499 hε.le
        linarith

/-- Helper: physical-space and L1 bounds for `c_tail` and `c_small` in `typeII_uncoupled_siftSet_le`. -/
private lemma typeII_tail_small_phys_and_L1_le {a₀ k Q₀ : ℕ} (ha₀ : a₀ < 10) (hQ₀1 : 1 ≤ Q₀)
    (hk108_nat : 10 ^ 8 ≤ k)
    {ε C_B C_w C_UV D_bd : ℝ} (hε : 0 < ε) (hCB : 1 ≤ C_B) (hCw : 1 ≤ C_w) (hCUV : 1 ≤ C_UV) (hD_ge1 : 1 ≤ D_bd)
    (hk_big_poly : (10 ^ 16 * (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd) / ε ≤ (k : ℝ))
    (hk_exp : (2000 * (Q₀ : ℝ) ^ 3 * C_B ^ 2 * D_bd / ε) * (k : ℝ) ^ 2 ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 40000))
    (ht_le_k : 5 * (Nat.log 10 k + 1) ≤ k)
    (ht_pow9 : (k : ℝ) ^ 4 ≤ (9 : ℝ) ^ (5 * (Nat.log 10 k + 1)))
    (ht_pow10_ge : (k : ℝ) ^ 4 ≤ (10 : ℝ) ^ (5 * (Nat.log 10 k + 1)))
    (c_tail c_small : ℕ → ℝ)
    (htail_supp : ∀ x < 10 ^ k, x < 10 ^ k - 4 * 10 ^ (k - 5 * (Nat.log 10 k + 1)) → c_tail x = 0)
    (htail_bd : ∀ x < 10 ^ k, |c_tail x| ≤ C_B ^ 2 * D_bd)
    (hsmall_supp : ∀ x < 10 ^ k, 10 ^ (k - k / 30000) ≤ x → c_small x = 0)
    (hsmall_bd : ∀ x < 10 ^ k, |c_small x| ≤ C_B ^ 2 * D_bd) :
    |∑ x ∈ Finset.range (10 ^ k), c_tail x * decimalHarmanWeight a₀ k x| ≤ (ε / 10) * ((9 : ℝ) ^ k / (k : ℝ)) ∧
    |∑ x ∈ Finset.range (10 ^ k), c_small x * decimalHarmanWeight a₀ k x| ≤ (ε / 10) * ((9 : ℝ) ^ k / (k : ℝ)) ∧
    ∑ x ∈ Finset.range (10 ^ k), |c_tail x + c_small x| ≤
      (ε / (600 * (Q₀ : ℝ) ^ 3)) * (((10 ^ k : ℕ) : ℝ) / (k : ℝ)) := by
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set t : ℕ := 5 * (Nat.log 10 k + 1)
  set s_sm : ℕ := k / 30000
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk108 : (10 ^ 8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk108_nat
  have hs_le_k : s_sm ≤ k := Nat.div_le_self k 30000
  have hD_pos : 0 < D_bd := by linarith
  have hQ1 : (1 : ℝ) ≤ (Q₀ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hQ₀1)
  have hC1 : (1 : ℝ) ≤ C_w ^ 2 * C_UV := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCw) hCUV
  have hbig : (10 ^ 16 : ℝ) * ((Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd) ≤ ε * (k : ℝ) := by
    have h := (div_le_iff₀ hε).mp hk_big_poly
    have hrew : (10 ^ 16 : ℝ) * ((Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd) =
        10 ^ 16 * (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd := by ring
    linarith
  have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h9k_eq : (9 : ℝ) ^ (k - t) = (9 : ℝ) ^ k / (9 : ℝ) ^ t := by
    rw [eq_div_iff (pow_ne_zero t (by norm_num : (9 : ℝ) ≠ 0)), ← pow_add, Nat.sub_add_cancel ht_le_k]
  have htail_phys : |∑ x ∈ Finset.range (10 ^ k), c_tail x * decimalHarmanWeight a₀ k x| ≤
      (ε / 10) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    have hrew : ∑ x ∈ Finset.range (10 ^ k), c_tail x * decimalHarmanWeight a₀ k x =
        ∑ x ∈ Finset.range (10 ^ k), (if 10 ^ k - 4 * 10 ^ (k - t) ≤ x then c_tail x else 0) *
          decimalHarmanWeight a₀ k x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      split_ifs with hge
      · rfl
      · rw [htail_supp x (Finset.mem_range.mp hx) (Nat.lt_of_not_ge hge), zero_mul]
    rw [hrew]
    have h1 := harmanWeight_tail_interval_sum_le ha₀ ht_le_k le_rfl (show 0 ≤ C_B ^ 2 * D_bd by positivity)
      c_tail (fun x hx _ => htail_bd x (Finset.mem_range.mp hx))
    refine h1.trans ?_
    rw [h9k_eq]
    have hinv9 : (9 : ℝ) ^ k / (9 : ℝ) ^ t ≤ (9 : ℝ) ^ k / (k : ℝ) ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ht_pow9
    have hinv10 : (9 : ℝ) ^ k / (10 : ℝ) ^ t ≤ (9 : ℝ) ^ k / (k : ℝ) ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ht_pow10_ge
    have hsum14 : C_B ^ 2 * D_bd * (6 * ((9 : ℝ) ^ k / (9 : ℝ) ^ t) + 8 * (9 : ℝ) ^ k / (10 : ℝ) ^ t) ≤
        (14 * C_B ^ 2 * D_bd / (k : ℝ) ^ 3) * ((9 : ℝ) ^ k / (k : ℝ)) := by
      have h14 : 6 * ((9 : ℝ) ^ k / (9 : ℝ) ^ t) + 8 * (9 : ℝ) ^ k / (10 : ℝ) ^ t ≤ 14 * ((9 : ℝ) ^ k / (k : ℝ) ^ 4) := by
        rw [mul_div_assoc]; linarith
      calc _ ≤ C_B ^ 2 * D_bd * (14 * ((9 : ℝ) ^ k / (k : ℝ) ^ 4)) :=
            mul_le_mul_of_nonneg_left h14 (by positivity)
        _ = (14 * C_B ^ 2 * D_bd / (k : ℝ) ^ 3) * ((9 : ℝ) ^ k / (k : ℝ)) := by ring
    refine hsum14.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h14le : 14 * C_B ^ 2 * D_bd / (k : ℝ) ≤ ε / 10 := by
      rw [div_le_iff₀ hkpos]
      have hQ1C1 : (1 : ℝ) ≤ (Q₀ : ℝ) ^ 3 * (C_w ^ 2 * C_UV) := one_le_mul_of_one_le_of_one_le hQ1 hC1
      have hprod : C_B ^ 2 * D_bd ≤ (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd := by
        calc C_B ^ 2 * D_bd = 1 * (C_B ^ 2 * D_bd) := (one_mul _).symm
          _ ≤ ((Q₀ : ℝ) ^ 3 * (C_w ^ 2 * C_UV)) * (C_B ^ 2 * D_bd) :=
              mul_le_mul_of_nonneg_right hQ1C1 (by positivity)
          _ = (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd := by ring
      have hnn_all : 0 ≤ (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd := by positivity
      have hrew : ε / 10 * (k : ℝ) = (1 / 10) * (ε * (k : ℝ)) := by ring
      linarith
    exact (div_le_div_of_nonneg_left (by positivity) hkpos hk3).trans h14le
  have hsmall_phys : |∑ x ∈ Finset.range (10 ^ k), c_small x * decimalHarmanWeight a₀ k x| ≤
      (ε / 10) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    have hrew : ∑ x ∈ Finset.range (10 ^ k), c_small x * decimalHarmanWeight a₀ k x =
        ∑ x ∈ Finset.range (10 ^ k), (if x < 10 ^ (k - s_sm) then c_small x else 0) *
          decimalHarmanWeight a₀ k x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      split_ifs with hlt
      · rfl
      · rw [hsmall_supp x (Finset.mem_range.mp hx) (Nat.le_of_not_lt hlt), zero_mul]
    rw [hrew]
    have h1 := harmanWeight_small_sum_le ha₀ hs_le_k (show 0 ≤ C_B ^ 2 * D_bd by positivity)
      c_small (fun x hx => hsmall_bd x (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k s_sm))))
    refine h1.trans ?_
    have h9s : (9 : ℝ) ^ (k - s_sm) = (9 : ℝ) ^ k / (9 : ℝ) ^ s_sm := by
      rw [eq_div_iff (pow_ne_zero s_sm (by norm_num : (9 : ℝ) ≠ 0)), ← pow_add, Nat.sub_add_cancel hs_le_k]
    have h10s : ((9 : ℝ) / 10) ^ k * ((10 ^ (k - s_sm) : ℕ) : ℝ) = (9 : ℝ) ^ k / (10 : ℝ) ^ s_sm := by
      have h10k : (10 : ℝ) ^ k = (10 : ℝ) ^ (k - s_sm) * (10 : ℝ) ^ s_sm := by
        rw [← pow_add, Nat.sub_add_cancel hs_le_k]
      rw [div_pow, Nat.cast_pow, Nat.cast_ofNat, h10k]
      field_simp [(pow_ne_zero (k - s_sm) (by norm_num : (10 : ℝ) ≠ 0)),
        (pow_ne_zero s_sm (by norm_num : (10 : ℝ) ≠ 0))]
    have h9_ge_exp : (1000 * C_B ^ 2 * D_bd / ε) * (k : ℝ) ^ 2 ≤ (9 : ℝ) ^ s_sm := by
      have hexp : (1000 * C_B ^ 2 * D_bd / ε) * (k : ℝ) ^ 2 ≤ X ^ ((1 : ℝ) / 40000) := by
        have h2 : 1000 * C_B ^ 2 * D_bd / ε ≤ 2000 * (Q₀ : ℝ) ^ 3 * C_B ^ 2 * D_bd / ε := by
          have hnn : 0 ≤ 1000 * C_B ^ 2 * D_bd / ε := by positivity
          have : 2000 * (Q₀ : ℝ) ^ 3 * C_B ^ 2 * D_bd / ε = (2 * (Q₀ : ℝ) ^ 3) * (1000 * C_B ^ 2 * D_bd / ε) := by ring
          rw [this]; exact le_mul_of_one_le_left hnn (by linarith)
        exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans hk_exp
      refine hexp.trans ?_
      have hs_ge : (k : ℝ) / 30000 - 1 ≤ (s_sm : ℝ) := by
        have h1 : k < (s_sm + 1) * 30000 := by dsimp [s_sm]; omega
        have h1R : (k : ℝ) < ((s_sm : ℝ) + 1) * 30000 := by exact_mod_cast h1
        linarith
      have h1 : X ^ ((1 : ℝ) / 40000) = ((10 : ℝ) ^ (3 : ℕ)) ^ ((k : ℝ) / 120000) := by
        dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have h2 : (9 : ℝ) ^ ((k : ℝ) / 30000 - 1) ≤ (9 : ℝ) ^ (s_sm : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_ge
      have h3 : (9 : ℝ) ^ ((k : ℝ) / 30000 - 1) = (9 : ℝ) ^ ((k : ℝ) / 30000) / 9 := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one]
      have h4 : (9 : ℝ) ^ ((k : ℝ) / 30000) = ((9 : ℝ) ^ (4 : ℕ)) ^ ((k : ℝ) / 120000) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have h6 : 9 * ((10 : ℝ) ^ (3 : ℕ)) ^ ((k : ℝ) / 120000) ≤ ((9 : ℝ) ^ (4 : ℕ)) ^ ((k : ℝ) / 120000) := by
        have hk4 : (2 : ℝ) ≤ (k : ℝ) / 120000 := by linarith
        have h9_le : (9 : ℝ) ≤ (6 : ℝ) ^ ((k : ℝ) / 120000) := by
          calc (9 : ℝ) ≤ (6 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (6 : ℝ) ^ ((k : ℝ) / 120000) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk4
        calc 9 * ((10 : ℝ) ^ (3 : ℕ)) ^ ((k : ℝ) / 120000)
            ≤ (6 : ℝ) ^ ((k : ℝ) / 120000) * ((10 : ℝ) ^ (3 : ℕ)) ^ ((k : ℝ) / 120000) :=
              mul_le_mul_of_nonneg_right h9_le (by positivity)
          _ = (6 * (10 : ℝ) ^ (3 : ℕ)) ^ ((k : ℝ) / 120000) := (Real.mul_rpow (by norm_num) (by positivity)).symm
          _ ≤ ((9 : ℝ) ^ (4 : ℕ)) ^ ((k : ℝ) / 120000) := Real.rpow_le_rpow (by positivity) (by norm_num) (by positivity)
      rw [Real.rpow_natCast] at h2
      rw [h1]; linarith
    have h10_ge_9 : (9 : ℝ) ^ s_sm ≤ (10 : ℝ) ^ s_sm := pow_le_pow_left₀ (by norm_num) (by norm_num) s_sm
    rw [h9s, mul_assoc (2 : ℝ), h10s]
    have hinv : (9 : ℝ) ^ k / (9 : ℝ) ^ s_sm + 2 * ((9 : ℝ) ^ k / (10 : ℝ) ^ s_sm) ≤
        3 * ((9 : ℝ) ^ k / ((1000 * C_B ^ 2 * D_bd / ε) * (k : ℝ) ^ 2)) := by
      have h1 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ (9 : ℝ) ^ k by positivity) (by positivity) h9_ge_exp
      have h2 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ (9 : ℝ) ^ k by positivity) (by positivity) (h9_ge_exp.trans h10_ge_9)
      linarith
    calc C_B ^ 2 * D_bd * ((9 : ℝ) ^ k / (9 : ℝ) ^ s_sm + 2 * ((9 : ℝ) ^ k / (10 : ℝ) ^ s_sm))
        ≤ C_B ^ 2 * D_bd * (3 * ((9 : ℝ) ^ k / ((1000 * C_B ^ 2 * D_bd / ε) * (k : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (3 * ε / (1000 * (k : ℝ))) * ((9 : ℝ) ^ k / (k : ℝ)) := by
          have hCB0 : C_B ≠ 0 := by linarith
          field_simp [hCB0, hD_pos.ne', hε.ne', hkpos.ne']
      _ ≤ (ε / 10) * ((9 : ℝ) ^ k / (k : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          have hk100 : (100 : ℝ) ≤ (k : ℝ) := by linarith
          have hmul := mul_le_mul_of_nonneg_left hk100 hε.le
          linarith
  have hL1_diff : ∑ x ∈ Finset.range (10 ^ k), |c_tail x + c_small x| ≤
      (ε / (600 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ)) := by
    have hL1_tail : ∑ x ∈ Finset.range (10 ^ k), |c_tail x| ≤ (C_B ^ 2 * D_bd * 4) * (X / (k : ℝ) ^ 4) := by
      set St := (Finset.range (10 ^ k)).filter (fun x => 10 ^ k - 4 * 10 ^ (k - t) ≤ x)
      have hrew : ∑ x ∈ Finset.range (10 ^ k), |c_tail x| = ∑ x ∈ St, |c_tail x| := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x hx => ?_
        split_ifs with hge
        · rfl
        · rw [htail_supp x (Finset.mem_range.mp hx) (Nat.lt_of_not_ge hge), abs_zero]
      have hcard : St.card ≤ 4 * 10 ^ (k - t) := by
        have hsub : St ⊆ Finset.Ico (10 ^ k - 4 * 10 ^ (k - t)) (10 ^ k) := fun x hx =>
          Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2, Finset.mem_range.mp (Finset.mem_filter.mp hx).1⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
      have hpow10 : ((10 ^ (k - t) : ℕ) : ℝ) = X / (10 : ℝ) ^ t := by
        rw [eq_div_iff (pow_ne_zero t (by norm_num : (10 : ℝ) ≠ 0))]
        dsimp [X]; rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel ht_le_k]
      rw [hrew]
      calc ∑ x ∈ St, |c_tail x| ≤ ∑ _x ∈ St, (C_B ^ 2 * D_bd) :=
            Finset.sum_le_sum fun x hx => htail_bd x (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
        _ = (St.card : ℝ) * (C_B ^ 2 * D_bd) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * ((10 ^ (k - t) : ℕ) : ℝ)) * (C_B ^ 2 * D_bd) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (C_B ^ 2 * D_bd * 4) * (X / (10 : ℝ) ^ t) := by rw [hpow10]; ring
        _ ≤ (C_B ^ 2 * D_bd * 4) * (X / (k : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hXpos.le (by positivity) ht_pow10_ge) (by positivity)
    have hL1_small : ∑ x ∈ Finset.range (10 ^ k), |c_small x| ≤ (ε / (1200 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ)) := by
      have hrew : ∑ x ∈ Finset.range (10 ^ k), |c_small x| = ∑ x ∈ Finset.range (10 ^ (k - s_sm)), |c_small x| := by
        refine (Finset.sum_subset (Finset.range_mono (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k s_sm)))
          fun x hx hnot => ?_).symm
        have hge : 10 ^ (k - s_sm) ≤ x := by simpa [Finset.mem_range] using hnot
        rw [hsmall_supp x (Finset.mem_range.mp hx) hge, abs_zero]
      rw [hrew]
      have hpow10 : ((10 ^ (k - s_sm) : ℕ) : ℝ) = X / (10 : ℝ) ^ s_sm := by
        rw [eq_div_iff (pow_ne_zero s_sm (by norm_num : (10 : ℝ) ≠ 0))]
        dsimp [X]; rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel hs_le_k]
      have h10s_ge : (2000 * (Q₀ : ℝ) ^ 3 * C_B ^ 2 * D_bd / ε) * (k : ℝ) ^ 2 ≤ (10 : ℝ) ^ s_sm := by
        refine hk_exp.trans ?_
        have hs_ge : (k : ℝ) / 40000 ≤ (s_sm : ℝ) := by
          have h1 : k < (s_sm + 1) * 30000 := by dsimp [s_sm]; omega
          have h1R : (k : ℝ) < ((s_sm : ℝ) + 1) * 30000 := by exact_mod_cast h1
          linarith
        dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc ∑ x ∈ Finset.range (10 ^ (k - s_sm)), |c_small x|
          ≤ ∑ _x ∈ Finset.range (10 ^ (k - s_sm)), (C_B ^ 2 * D_bd) :=
            Finset.sum_le_sum fun x hx => hsmall_bd x ((Finset.mem_range.mp hx).trans_le
              (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k s_sm)))
        _ = (C_B ^ 2 * D_bd) * (X / (10 : ℝ) ^ s_sm) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hpow10]; ring
        _ ≤ (C_B ^ 2 * D_bd) * (X / ((2000 * (Q₀ : ℝ) ^ 3 * C_B ^ 2 * D_bd / ε) * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hXpos.le (by positivity) h10s_ge) (by positivity)
        _ = (ε / (2000 * (Q₀ : ℝ) ^ 3 * (k : ℝ))) * (X / (k : ℝ)) := by
            have hCB0 : C_B ≠ 0 := by linarith
            have hQ0 : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast (show Q₀ ≠ 0 by omega)
            field_simp [hCB0, hD_pos.ne', hε.ne', hkpos.ne', hQ0]
        _ ≤ (ε / (1200 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine div_le_div_of_nonneg_left hε.le (by positivity) ?_
            have h1k : (1 : ℝ) ≤ (k : ℝ) := by linarith
            have hQpos : (0 : ℝ) < (Q₀ : ℝ) ^ 3 := pow_pos (by exact_mod_cast hQ₀1) 3
            have hmul := mul_le_mul_of_nonneg_left h1k hQpos.le
            linarith
    have hL1_tail2 : (C_B ^ 2 * D_bd * 4) * (X / (k : ℝ) ^ 4) ≤ (ε / (1200 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ)) := by
      have hrew : (C_B ^ 2 * D_bd * 4) * (X / (k : ℝ) ^ 4) =
          (4 * C_B ^ 2 * D_bd / (k : ℝ) ^ 3) * (X / (k : ℝ)) := by ring
      rw [hrew]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : C_B ^ 2 * D_bd * (Q₀ : ℝ) ^ 3 ≤ (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd := by
        calc C_B ^ 2 * D_bd * (Q₀ : ℝ) ^ 3 = 1 * (C_B ^ 2 * D_bd * (Q₀ : ℝ) ^ 3) := (one_mul _).symm
          _ ≤ (C_w ^ 2 * C_UV) * (C_B ^ 2 * D_bd * (Q₀ : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hC1 (by positivity)
          _ = (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd := by ring
      have hnn_all : 0 ≤ (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd := by positivity
      have hεk : ε * (k : ℝ) ≤ ε * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hk3 hε.le
      have hrew2 : 4 * C_B ^ 2 * D_bd * (1200 * (Q₀ : ℝ) ^ 3) = 4800 * (C_B ^ 2 * D_bd * (Q₀ : ℝ) ^ 3) := by ring
      linarith
    calc ∑ x ∈ Finset.range (10 ^ k), |c_tail x + c_small x|
        ≤ ∑ x ∈ Finset.range (10 ^ k), (|c_tail x| + |c_small x|) :=
          Finset.sum_le_sum fun x _ => abs_add_le _ _
      _ = (∑ x ∈ Finset.range (10 ^ k), |c_tail x|) + ∑ x ∈ Finset.range (10 ^ k), |c_small x| :=
          Finset.sum_add_distrib
      _ ≤ (ε / (1200 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ)) + (ε / (1200 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ)) := by
          exact add_le_add (hL1_tail.trans hL1_tail2) hL1_small
      _ = (ε / (600 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ)) := by ring
  exact ⟨htail_phys, hsmall_phys, hL1_diff⟩

/-- Helper: small smooth major-arc bound `S_small = majorArcFreqsSmooth10 k Q₀` in `typeII_uncoupled_siftSet_le`. -/
private lemma typeII_small_smooth_major_le {a₀ k Q₀ z L : ℕ} (ha₀ : a₀ < 10) (hQ₀1 : 1 ≤ Q₀)
    (hk500 : 500000 ≤ k) (hk108_nat : 10 ^ 8 ≤ k)
    {ε ε_m C_B C_w C_UV D_bd : ℝ} (hε : 0 < ε) (hε_m : 0 < ε_m)
    (hε_m_eq : ε_m = ε / (2400 * (Q₀ : ℝ) ^ 3 * C_w ^ 2 * C_UV))
    (hCB : 1 ≤ C_B) (hCw : 1 ≤ C_w) (hCUV : 1 ≤ C_UV) (hD_ge1 : 1 ≤ D_bd)
    (hk_sqrt_poly : (10 ^ 16 * (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd) / ε ≤ (k : ℝ) ^ ((1 : ℝ) / 2))
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ))
    (hz11 : 11 ≤ z) (hL_m : (k : ℝ) / ε_m ≤ (L : ℝ)) (hLk : k ≤ L) (hzL : z ≤ L)
    (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ)
    (hU : ∀ u ∈ U_set, k ≤ u ∧ isRough z u ∧ |α_u u| ≤ C_w)
    (hV : ∀ v ∈ V_set, 1 ≤ v ∧ isRough z v ∧ |β_v v| ≤ C_w)
    (hUV : (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ C_UV)
    (hV_inv : (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ C_UV)
    (hfix : ∀ a ∈ majorArcFreqsSmooth10 k Q₀, ∀ d : ℕ, 1 ≤ d → d * L * k ≤ 10 ^ k → Nat.Coprime d 10 →
      ‖∑ n ∈ siftSet (10 ^ k) d L, e (-(((a * (d * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ ≤
        ε_m * (((10 ^ k : ℕ) : ℝ) / (d : ℝ)) / (k : ℝ))
    (c_box c_tail c_small : ℕ → ℝ)
    (hsplit_pt : ∀ x < 10 ^ k,
      (∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
        if u * v * n = x then α_u u * β_v v else 0) = c_box x + (c_tail x + c_small x))
    (hL1_diff : ∑ x ∈ Finset.range (10 ^ k), |c_tail x + c_small x| ≤
      (ε / (600 * (Q₀ : ℝ) ^ 3)) * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) :
    let X : ℝ := ((10 ^ k : ℕ) : ℝ)
    ∑ a ∈ majorArcFreqsSmooth10 k Q₀,
      F10 a₀ k ((a : ℝ) / X) * ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))‖ ≤
      (ε / 10) * (X / (k : ℝ)) := by
  classical
  intro X
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk108 : (10 ^ 8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk108_nat
  set S_small := majorArcFreqsSmooth10 k Q₀
  let c_full : ℕ → ℝ := fun x =>
    ∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
      if u * v * n = x then α_u u * β_v v else 0
  have hcard_sm : (S_small.card : ℝ) ≤ 24 * (Q₀ : ℝ) ^ 3 := by
    have hsub : S_small ⊆ majorArcFreqs k Q₀ := fun a ha => by
      rcases Finset.mem_filter.mp ha with ⟨hant, q, b, hq1, hqle, _, hdist⟩
      exact Finset.mem_filter.mpr ⟨hant, q, b, hq1, hqle, hdist⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : (S_small.card : ℝ) ≤ _).trans (card_majorArcFreqs_le hQ₀1)
  have hlog_le : ((Nat.log 2 (2 * k) + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
    have h2 : ((Nat.log 2 (2 * k) : ℕ) : ℝ) ≤ Real.log (2 * (k : ℝ)) / Real.log 2 := by
      have hpow : ((2 ^ Nat.log 2 (2 * k) : ℕ) : ℝ) ≤ (2 * k : ℕ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hl
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]
      push_cast at hl; linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 := Real.log_le_log (Real.exp_pos _) (show (2 : ℝ) ≥ Real.exp (1 / 2) by
        have := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2)])
      rwa [Real.log_exp] at h1
    have hq := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 * (k : ℝ)) ^ ((1 : ℝ) / 4) by positivity)
    rw [Real.log_rpow (by positivity)] at hq
    have h24 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
    have hmul : (2 * (k : ℝ)) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.mul_rpow (by norm_num) hkpos.le
    have hlog_bd : Real.log (2 * (k : ℝ)) / Real.log 2 ≤ 16 * (k : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : Real.log (2 * (k : ℝ)) ≤ 8 * (k : ℝ) ^ ((1 : ℝ) / 4) := by
        have : (2 * (k : ℝ)) ^ ((1 : ℝ) / 4) ≤ 2 * (k : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [hmul]; exact mul_le_mul_of_nonneg_right h24 (by positivity)
        linarith
      have h2' : 8 * (k : ℝ) ^ ((1 : ℝ) / 4) = 16 * (k : ℝ) ^ ((1 : ℝ) / 4) * (1 / 2) := by ring
      have hmul := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 16 * (k : ℝ) ^ ((1 : ℝ) / 4) by positivity)
      linarith
    have hk14 : (100 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpow : (100 : ℝ) ^ (4 : ℕ) ≤ ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
        have h4 : (1 : ℝ) / 4 * ((4 : ℕ) : ℝ) = 1 := by norm_num
        rw [h4, Real.rpow_one]; norm_num; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
    have hsq14 : (k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4) = (k : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hkpos]; norm_num
    have hmul14 : 100 * (k : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← hsq14]; exact mul_le_mul_of_nonneg_right hk14 (by positivity)
    push_cast; linarith
  have ht2 : C_w ^ 2 * C_UV * 100002 * 200003 * ((Nat.log 2 (2 * k) + 1 : ℕ) : ℝ) / (k : ℝ) ≤
      ε / (1200 * (Q₀ : ℝ) ^ 3) := by
    have hdiv_sq : ((Nat.log 2 (2 * k) + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 / (k : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [div_le_div_iff₀ hkpos (by positivity), one_mul]
      have hsq : (k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) = (k : ℝ) := by
        rw [← Real.rpow_add hkpos]; norm_num
      conv_rhs => rw [← hsq]
      exact mul_le_mul_of_nonneg_right hlog_le (by positivity)
    have hbig_sq : (10 ^ 16 : ℝ) * ((Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd) ≤ ε * (k : ℝ) ^ ((1 : ℝ) / 2) := by
      have h := (div_le_iff₀ hε).mp hk_sqrt_poly
      have hrew : (10 ^ 16 : ℝ) * ((Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd) =
          10 ^ 16 * (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd := by ring
      linarith
    have hD1 : (1 : ℝ) ≤ C_B ^ 2 * D_bd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCB) hD_ge1
    have hcoeff : C_w ^ 2 * C_UV * 100002 * 200003 * (1200 * (Q₀ : ℝ) ^ 3) ≤
        (10 ^ 16 : ℝ) * ((Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd) := by
      have h1 : (100002 * 200003 * 1200 : ℝ) ≤ 10 ^ 16 := by norm_num
      calc C_w ^ 2 * C_UV * 100002 * 200003 * (1200 * (Q₀ : ℝ) ^ 3)
          = (100002 * 200003 * 1200 : ℝ) * ((Q₀ : ℝ) ^ 3 * C_w ^ 2 * C_UV) := by ring
        _ ≤ (10 ^ 16 : ℝ) * ((Q₀ : ℝ) ^ 3 * C_w ^ 2 * C_UV) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (10 ^ 16 : ℝ) * (1 * ((Q₀ : ℝ) ^ 3 * C_w ^ 2 * C_UV)) := by ring
        _ ≤ (10 ^ 16 : ℝ) * ((C_B ^ 2 * D_bd) * ((Q₀ : ℝ) ^ 3 * C_w ^ 2 * C_UV)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD1 (by positivity)) (by positivity)
        _ = (10 ^ 16 : ℝ) * ((Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_bd) := by ring
    calc C_w ^ 2 * C_UV * 100002 * 200003 * ((Nat.log 2 (2 * k) + 1 : ℕ) : ℝ) / (k : ℝ)
        = (C_w ^ 2 * C_UV * 100002 * 200003) * (((Nat.log 2 (2 * k) + 1 : ℕ) : ℝ) / (k : ℝ)) := by ring
      _ ≤ (C_w ^ 2 * C_UV * 100002 * 200003) * (1 / (k : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hdiv_sq (by positivity)
      _ ≤ ε / (1200 * (Q₀ : ℝ) ^ 3) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  have hpt : ∀ a ∈ S_small,
      F10 a₀ k ((a : ℝ) / X) * ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))‖ ≤
      (ε / (240 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ)) := by
    intro a ha
    have hF1 : F10 a₀ k ((a : ℝ) / X) ≤ 1 := F10_le_one ha₀ k _
    have hnorm_diff : ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))‖ ≤
        ‖∑ x ∈ Finset.range (10 ^ k), (c_full x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))‖ +
        ∑ x ∈ Finset.range (10 ^ k), |c_tail x + c_small x| := by
      have hrew : ∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X)) =
          (∑ x ∈ Finset.range (10 ^ k), (c_full x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))) -
          ∑ x ∈ Finset.range (10 ^ k), ((c_tail x + c_small x : ℝ) : ℂ) * e (-(((a * x : ℕ) : ℝ) / X)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x hx => ?_
        have h1 : c_full x = c_box x + (c_tail x + c_small x) := hsplit_pt x (Finset.mem_range.mp hx)
        have hR : c_box x = c_full x - (c_tail x + c_small x) := by linarith
        rw [hR]; push_cast; ring
      rw [hrew]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
    have hfull_eqC : ∑ x ∈ Finset.range (10 ^ k), (c_full x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X)) =
        ∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
          ((α_u u * β_v v : ℝ) : ℂ) * e (-(((a * (u * v * n) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) := by
      dsimp [c_full, X]; simp_rw [Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n hn => ?_
      have hlt : u * v * n < 10 ^ k := (mem_siftSet.mp (Finset.mem_erase.mp hn).2).2.2.1
      rw [Finset.sum_eq_single (u * v * n)]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    have hfull_sm : ‖∑ x ∈ Finset.range (10 ^ k), (c_full x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))‖ ≤
        (ε / (600 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ)) := by
      rw [hfull_eqC]
      have h1 := typeII_major_small_full_le hk500 hε_m hCw hz hz11 hL_m hLk hzL U_set V_set α_u β_v
        hU hV hUV hV_inv (hfix a ha)
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have ht1 : 2 * C_w ^ 2 * C_UV * ε_m = ε / (1200 * (Q₀ : ℝ) ^ 3) := by
        rw [hε_m_eq]; field_simp [(show C_w ≠ 0 by linarith), (show C_UV ≠ 0 by linarith),
          (show (Q₀ : ℝ) ≠ 0 by exact_mod_cast (show Q₀ ≠ 0 by omega))]; ring
      have hsum : ε / (1200 * (Q₀ : ℝ) ^ 3) + ε / (1200 * (Q₀ : ℝ) ^ 3) = ε / (600 * (Q₀ : ℝ) ^ 3) := by ring
      linarith
    calc F10 a₀ k ((a : ℝ) / X) * ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))‖
        ≤ 1 * (‖∑ x ∈ Finset.range (10 ^ k), (c_full x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))‖ +
            ∑ x ∈ Finset.range (10 ^ k), |c_tail x + c_small x|) :=
          mul_le_mul hF1 hnorm_diff (norm_nonneg _) zero_le_one
      _ ≤ (ε / (600 * (Q₀ : ℝ) ^ 3) + ε / (600 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ)) := by linarith
      _ ≤ (ε / (240 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hrew : ε / (600 * (Q₀ : ℝ) ^ 3) + ε / (600 * (Q₀ : ℝ) ^ 3) = ε / (300 * (Q₀ : ℝ) ^ 3) := by ring
          rw [hrew]
          have hQpos : (0 : ℝ) < (Q₀ : ℝ) ^ 3 := pow_pos (by exact_mod_cast hQ₀1) 3
          exact div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
  calc ∑ a ∈ S_small, F10 a₀ k ((a : ℝ) / X) * ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))‖
      ≤ ∑ _a ∈ S_small, ((ε / (240 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ))) := Finset.sum_le_sum hpt
    _ = (S_small.card : ℝ) * ((ε / (240 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (24 * (Q₀ : ℝ) ^ 3) * ((ε / (240 * (Q₀ : ℝ) ^ 3)) * (X / (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_sm (by positivity)
    _ = (ε / 10) * (X / (k : ℝ)) := by
        have hQ0 : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast (show Q₀ ≠ 0 by omega)
        field_simp [hQ0]; ring

/-- Helper: bound the dyadic block count for `[X^{0.36005}, X^{0.42495}]` by `k`. -/
private lemma typeII_dyadic_count_le {k : ℕ} (hk500 : 500000 ≤ k) :
    let X : ℝ := ((10 ^ k : ℕ) : ℝ)
    Nat.log 2 (⌊X ^ ((42495 : ℝ) / 100000)⌋₊ / Nat.ceil (X ^ ((36005 : ℝ) / 100000)) + 1) + 1 ≤ k := by
  intro X
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hdiv_le : ⌊X ^ ((42495 : ℝ) / 100000)⌋₊ / Nat.ceil (X ^ ((36005 : ℝ) / 100000)) + 1 < 2 ^ (k - 1) := by
    have hceil_pos : 0 < Nat.ceil (X ^ ((36005 : ℝ) / 100000)) := Nat.ceil_pos.mpr (by positivity)
    have hfl_le : (⌊X ^ ((42495 : ℝ) / 100000)⌋₊ : ℝ) ≤ X ^ ((42495 : ℝ) / 100000) := Nat.floor_le (by positivity)
    have hquo2 : ((⌊X ^ ((42495 : ℝ) / 100000)⌋₊ / Nat.ceil (X ^ ((36005 : ℝ) / 100000)) + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (k - 1) := by
      have hquo : ((⌊X ^ ((42495 : ℝ) / 100000)⌋₊ / Nat.ceil (X ^ ((36005 : ℝ) / 100000)) : ℕ) : ℝ) ≤
          X ^ ((42495 : ℝ) / 100000 - (36005 : ℝ) / 100000) := by
        rw [Real.rpow_sub hXpos]
        calc ((⌊X ^ ((42495 : ℝ) / 100000)⌋₊ / Nat.ceil (X ^ ((36005 : ℝ) / 100000)) : ℕ) : ℝ)
            ≤ (⌊X ^ ((42495 : ℝ) / 100000)⌋₊ : ℝ) / (Nat.ceil (X ^ ((36005 : ℝ) / 100000)) : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast hceil_pos)]
              exact_mod_cast Nat.div_mul_le_self _ _
          _ ≤ X ^ ((42495 : ℝ) / 100000) / X ^ ((36005 : ℝ) / 100000) :=
              div_le_div₀ (by positivity) hfl_le (by positivity) (Nat.le_ceil _)
      have h10_2 : X ^ ((42495 : ℝ) / 100000 - (36005 : ℝ) / 100000) ≤ (2 : ℝ) ^ (k / 2) := by
        have h10_le : (10 : ℝ) ^ ((649 : ℝ) / 10000) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) := by
          have h10_3 : (10 : ℝ) ^ ((649 : ℝ) / 10000) ≤ (10 : ℝ) ^ ((3 : ℝ) / 40) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          refine h10_3.trans ?_
          have hpow : ((10 : ℝ) ^ ((3 : ℝ) / 40)) ^ (40 : ℕ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (40 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
        calc X ^ ((42495 : ℝ) / 100000 - (36005 : ℝ) / 100000)
            = ((10 : ℝ) ^ ((649 : ℝ) / 10000)) ^ (k : ℕ) := by
              dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; congr 1; ring
          _ ≤ ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ (k : ℕ) := pow_le_pow_left₀ (by positivity) h10_le k
          _ = (2 : ℝ) ^ ((k : ℝ) / 4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ ((k / 2 : ℕ) : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hdiv : k ≤ 2 * (k / 2) + 1 := by omega
              have hdivR : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
              have hk500R : (500000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk500
              linarith
          _ = (2 : ℝ) ^ (k / 2) := Real.rpow_natCast 2 (k / 2)
      have hlt2 : (2 : ℝ) ^ (k / 2) + 1 < (2 : ℝ) ^ (k - 1) := by
        have hpow : (2 : ℝ) ^ (k / 2 + 1) ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hpos2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k / 2) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (k / 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ'] at hpow; linarith
      push_cast; linarith
    exact_mod_cast hquo2
  have hlog := Nat.log_lt_of_lt_pow (Nat.add_one_ne_zero _) hdiv_le
  have hk1 : 1 ≤ k := by omega
  omega

/-- Helper: `u10` piece for `c_box` in `typeII_uncoupled_siftSet_le`. -/
private lemma typeII_u10_box_le {a₀ k Q₀ z L : ℕ} (ha₀ : a₀ < 10) (hQ₀1 : 1 ≤ Q₀) (hk1 : 1 ≤ k)
    {ε ε_u C_w C_UV : ℝ} (hε : 0 < ε) (hε_u : 0 < ε_u) (hε_u_eq : ε_u = ε / (40 * C_w ^ 2 * C_UV))
    (hCw : 1 ≤ C_w) (hCUV : 1 ≤ C_UV) (hz11 : 11 ≤ z) (hL_u : 11 * (k : ℝ) / ε_u ≤ (L : ℝ)) (hzL : z ≤ L)
    (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ)
    (hU : ∀ u ∈ U_set, 1 ≤ u ∧ isRough z u ∧ |α_u u| ≤ C_w)
    (hV : ∀ v ∈ V_set, 1 ≤ v ∧ isRough z v ∧ |β_v v| ≤ C_w)
    (hUV : (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ C_UV)
    (hu10_d : ∀ d : ℕ, 1 ≤ d → d < 10 ^ k → Nat.Coprime d 10 →
      |∑ n ∈ siftSet (10 ^ k) d L, u10 a₀ (d * n)| ≤ 10 + ε_u * (((10 ^ k : ℕ) : ℝ) / (d : ℝ)) / (k : ℝ))
    (c_box c_tail c_small : ℕ → ℝ)
    (hsplit_pt : ∀ x < 10 ^ k,
      (∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
        if u * v * n = x then α_u u * β_v v else 0) = c_box x + (c_tail x + c_small x))
    (hL1_diff : ∑ x ∈ Finset.range (10 ^ k), |c_tail x + c_small x| ≤
      (ε / (600 * (Q₀ : ℝ) ^ 3)) * (((10 ^ k : ℕ) : ℝ) / (k : ℝ))) :
    ((9 : ℝ) / 10) ^ (k - 1) * |∑ x ∈ Finset.range (10 ^ k), c_box x * u10 a₀ x| ≤
      (ε / 10) * ((9 : ℝ) ^ k / (k : ℝ)) := by
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have h9X : ((9 : ℝ) / 10) ^ k * X = (9 : ℝ) ^ k := by
    dsimp [X]; rw [div_pow, Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ (pow_ne_zero k (by norm_num))]
  let c_full : ℕ → ℝ := fun x =>
    ∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
      if u * v * n = x then α_u u * β_v v else 0
  have hfull_eq_sum : ∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
      α_u u * β_v v * u10 a₀ (u * v * n) = ∑ x ∈ Finset.range (10 ^ k), c_full x * u10 a₀ x := by
    dsimp [c_full]; simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hlt : u * v * n < 10 ^ k := (mem_siftSet.mp (Finset.mem_erase.mp hn).2).2.2.1
    symm; rw [Finset.sum_eq_single (u * v * n)]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  have hdiff_u10 : |∑ x ∈ Finset.range (10 ^ k), c_box x * u10 a₀ x| ≤
      |∑ x ∈ Finset.range (10 ^ k), c_full x * u10 a₀ x| +
      ∑ x ∈ Finset.range (10 ^ k), |c_tail x + c_small x| := by
    have hrew : ∑ x ∈ Finset.range (10 ^ k), c_box x * u10 a₀ x =
        (∑ x ∈ Finset.range (10 ^ k), c_full x * u10 a₀ x) -
        ∑ x ∈ Finset.range (10 ^ k), (c_tail x + c_small x) * u10 a₀ x := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x hx => ?_
      have h1 : c_full x = c_box x + (c_tail x + c_small x) := hsplit_pt x (Finset.mem_range.mp hx)
      have hR : c_box x = c_full x - (c_tail x + c_small x) := by linarith
      rw [hR]; ring
    rw [hrew]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    calc |∑ x ∈ Finset.range (10 ^ k), (c_tail x + c_small x) * u10 a₀ x|
        ≤ ∑ x ∈ Finset.range (10 ^ k), |(c_tail x + c_small x) * u10 a₀ x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ Finset.range (10 ^ k), |c_tail x + c_small x| := Finset.sum_le_sum fun x _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_u10_le_one ha₀ x)
  have hfull_u10 : |∑ x ∈ Finset.range (10 ^ k), c_full x * u10 a₀ x| ≤ (ε / 20) * (X / (k : ℝ)) := by
    rw [← hfull_eq_sum]
    have h1 := typeII_u10_full_le ha₀ hε_u hCw hz11 hL_u hzL U_set V_set α_u β_v hU hV hUV hu10_d
    refine h1.trans_eq ?_
    rw [hε_u_eq]; dsimp [X]; field_simp [(show C_w ≠ 0 by linarith), (show C_UV ≠ 0 by linarith)]; ring
  have hQ1 : (1 : ℝ) ≤ (Q₀ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hQ₀1)
  have hdiff_le : ∑ x ∈ Finset.range (10 ^ k), |c_tail x + c_small x| ≤ (ε / 200) * (X / (k : ℝ)) :=
    hL1_diff.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)) (by positivity))
  have h910 : ((9 : ℝ) / 10) ^ (k - 1) = (10 / 9) * ((9 : ℝ) / 10) ^ k := by
    have h1 : ((9 : ℝ) / 10) ^ k = ((9 : ℝ) / 10) * ((9 : ℝ) / 10) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
    linarith
  calc ((9 : ℝ) / 10) ^ (k - 1) * |∑ x ∈ Finset.range (10 ^ k), c_box x * u10 a₀ x|
      ≤ ((10 / 9) * ((9 : ℝ) / 10) ^ k) * ((ε / 20 + ε / 200) * (X / (k : ℝ))) := by
        rw [h910]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((11 / 180) * ε) * ((((9 : ℝ) / 10) ^ k * X) / (k : ℝ)) := by ring
    _ ≤ (ε / 10) * ((9 : ℝ) ^ k / (k : ℝ)) := by
        rw [h9X]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end EngineHelpers

section MasterTheorem

/-- **Uncoupled Bilinear Type II Master Theorem**:
Uniformly bounds `∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10^k) (u*v) L).erase 1, α_u u * β_v v * decimalHarmanWeight a₀ k (u*v*n)`
by `ε * (9^k / k)` for BOTH Case A (`U_set ⊆ [X^(36005/100000), X^(42495/100000)]`) AND Case B
(`U_set ⊆ [X^(57505/100000), X^(63991/100000)]`), covering every off-diagonal Type II and Type I exit term. -/
theorem typeII_uncoupled_siftSet_le {a₀ : ℕ} (ha₀ : a₀ < 10)
    {ε C_w C_mult C_UV : ℝ} (hε : 0 < ε) (hCw : 1 ≤ C_w) (hCmult : 1 ≤ C_mult) (hCUV : 1 ≤ C_UV) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ (z L : ℕ) (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ),
        ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) →
        z ≤ L →
        ((∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧
            (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
         (∀ u ∈ U_set, ((10 ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧
            (u : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))) →
        (∀ u ∈ U_set, 1 ≤ u ∧ isRough z u ∧ |α_u u| ≤ C_w) →
        (∀ v ∈ V_set, 1 ≤ v ∧ isRough z v ∧ |β_v v| ≤ C_w) →
        (∀ m : ℕ, m < 10 ^ k →
          ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L (m / v)), |β_v v| ≤ C_mult) →
        (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ C_UV →
        (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ C_UV →
        |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
            α_u u * β_v v * decimalHarmanWeight a₀ k (u * v * n)| ≤
          ε * ((9 : ℝ) ^ k / (k : ℝ)) := by
  classical
  set C_B : ℝ := max C_w C_mult
  have hCB : 1 ≤ C_B := le_trans hCw (le_max_left _ _)
  have h2_2500 : (1 : ℝ) ≤ ((2 ^ 2500 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact one_le_pow₀ (by norm_num)
  obtain ⟨D_max2500, hD_ge1, hD_eq⟩ : ∃ D : ℝ, 1 ≤ D ∧ D = ((2 ^ 2500 : ℕ) : ℝ) :=
    ⟨((2 ^ 2500 : ℕ) : ℝ), h2_2500, rfl⟩
  clear h2_2500
  have hD_pos : 0 < D_max2500 := by linarith
  set ε_med : ℝ := ε / (20 * C_B ^ 2)
  have hε_med : 0 < ε_med := by dsimp [ε_med]; positivity
  obtain ⟨Q₀, K_med, hQ₀1, hK_med⟩ := typeII_dyadic_smooth_major_tail_le ha₀ 10 hε_med
  obtain ⟨K_box, hK_box⟩ := typeII_box_minor_arcs_le ha₀ 10
  set ε_u : ℝ := ε / (40 * C_w ^ 2 * C_UV)
  have hε_u : 0 < ε_u := by dsimp [ε_u]; positivity
  obtain ⟨K_u10, _, hK_u10⟩ := u10_siftSet_le ha₀ hε_u
  set ε_m : ℝ := ε / (2400 * (Q₀ : ℝ) ^ 3 * C_w ^ 2 * C_UV)
  have hε_m : 0 < ε_m := by dsimp [ε_m]; positivity
  obtain ⟨K_fix, _, hK_fix⟩ := fixed_smooth_major_siftSet_le hQ₀1 hε_m
  obtain ⟨K_z1, hK_z1⟩ := eventually_poly_le_pow10_rpow (max (11 / ε_u) (max (1 / ε_m) 100)) 1
    (show (0 : ℝ) < 1 / 2500 by norm_num)
  obtain ⟨K_N1, hK_N1⟩ := eventually_poly_le_pow10_rpow (10 : ℝ) 1 (show (0 : ℝ) < 36005 / 100000 - 35 / 100 by norm_num)
  obtain ⟨K_N2, hK_N2⟩ := eventually_poly_le_pow10_rpow (10 : ℝ) 0 (show (0 : ℝ) < 45 / 100 - 42495 / 100000 by norm_num)
  obtain ⟨K_T, hK_T⟩ := eventually_poly_le_pow10_rpow (10 ^ 6 : ℝ) 5 (show (0 : ℝ) < 36005 / 100000 by norm_num)
  set B_poly : ℝ := (10 ^ 16 * (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_max2500) / ε
  set K_poly : ℕ := Nat.ceil (B_poly ^ 2) + Nat.ceil B_poly + 10 ^ 8
  obtain ⟨K_exp, hK_exp⟩ := eventually_poly_le_pow10_rpow
    (2000 * (Q₀ : ℝ) ^ 3 * C_B ^ 2 * D_max2500 / ε) 2 (show (0 : ℝ) < 1 / 40000 by norm_num)
  obtain ⟨K_cop, _, hK_cop⟩ := exists_typeII_coprimeGt1_piece_le ha₀ hε hCB hD_pos
  set K_all : ℕ := max (max (max K_med K_box) (max K_u10 K_fix))
    (max (max (max K_z1 K_N1) (max K_N2 K_T)) (max K_exp (max K_poly K_cop)))
  refine ⟨max K_all 500000, le_max_right _ _, fun k hk z L U_set V_set α_u β_v hz hzL hU_case hU hV hmult hUV hV_inv => ?_⟩
  have hk_all : K_all ≤ k := le_trans (le_max_left _ _) hk
  have hk500 : 500000 ≤ k := le_trans (le_max_right _ _) hk
  have hk_med : K_med ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk_all)
  have hk_box : K_box ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hk_all)
  have hk_u10 : K_u10 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk_all)
  have hk_fix : K_fix ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hk_all)
  have hk_z1 : K_z1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk_all))
  have hk_N1 : K_N1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk_all))
  have hk_N2 : K_N2 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk_all))
  have hk_T : K_T ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk_all))
  have hk_exp : K_exp ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk_all))
  have hk_poly : K_poly ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk_all)))
  have hk_cop : K_cop ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk_all)))
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_big_poly : B_poly ≤ (k : ℝ) := by
    have h1 : (K_poly : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_poly
    have h2 : B_poly ≤ (K_poly : ℝ) := by
      dsimp [K_poly]; push_cast; linarith [Nat.le_ceil B_poly, Nat.cast_nonneg (α := ℝ) (Nat.ceil (B_poly ^ 2))]
    linarith
  have hk_sqrt_poly : B_poly ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : B_poly ^ 2 ≤ (k : ℝ) := by
      have hle : (K_poly : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_poly
      have h2 : B_poly ^ 2 ≤ (K_poly : ℝ) := by
        dsimp [K_poly]; push_cast; linarith [Nat.le_ceil (B_poly ^ 2), Nat.cast_nonneg (α := ℝ) (Nat.ceil B_poly)]
      linarith
    have hpow : B_poly ^ (2 : ℕ) ≤ ((k : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
      have h2 : (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 := by norm_num
      rw [h2, Real.rpow_one]; exact h1
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  have hk108_nat : 10 ^ 8 ≤ k := le_trans (by dsimp [K_poly]; omega) hk_poly
  have hk108 : (10 ^ 8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk108_nat
  have hz_poly : max (11 / ε_u) (max (1 / ε_m) 100) * (k : ℝ) ≤ (z : ℝ) := by
    have h1 := hK_z1 k hk_z1; rw [pow_one] at h1; exact h1.trans hz
  have hz11 : 11 ≤ z := by
    have h1 : (100 : ℝ) ≤ max (11 / ε_u) (max (1 / ε_m) 100) := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : (11 : ℝ) ≤ (z : ℝ) := by nlinarith
    exact_mod_cast h2
  have hL_ge_z : (z : ℝ) ≤ (L : ℝ) := by exact_mod_cast hzL
  have hL_u : 11 * (k : ℝ) / ε_u ≤ (L : ℝ) := by
    have h1 : 11 / ε_u ≤ max (11 / ε_u) (max (1 / ε_m) 100) := le_max_left _ _
    have h2 : (11 / ε_u) * (k : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right h1 hkpos.le).trans (hz_poly.trans hL_ge_z)
    rwa [div_mul_eq_mul_div] at h2
  have hL_m : (k : ℝ) / ε_m ≤ (L : ℝ) := by
    have h1 : 1 / ε_m ≤ max (11 / ε_u) (max (1 / ε_m) 100) := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : (1 / ε_m) * (k : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right h1 hkpos.le).trans (hz_poly.trans hL_ge_z)
    rwa [div_mul_eq_mul_div, one_mul] at h2
  have hLk : k ≤ L := by
    have h1 : (100 : ℝ) ≤ max (11 / ε_u) (max (1 / ε_m) 100) := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : (k : ℝ) ≤ (L : ℝ) := by nlinarith
    exact_mod_cast h2
  set t : ℕ := 5 * (Nat.log 10 k + 1)
  have ht_pow10 : ((10 ^ t : ℕ) : ℝ) ≤ 10 ^ 5 * (k : ℝ) ^ 5 := by
    have h1 : 10 ^ (Nat.log 10 k + 1) ≤ 10 * k := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 10 (Nat.pow_log_le_self 10 (by omega))
    have h2 : 10 ^ t ≤ (10 * k) ^ 5 := by
      dsimp [t]; rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h1 5
    have h2R : ((10 ^ t : ℕ) : ℝ) ≤ ((10 * k) ^ 5 : ℕ) := by exact_mod_cast h2
    have h3R : (((10 * k) ^ 5 : ℕ) : ℝ) = (10 : ℝ) ^ 5 * (k : ℝ) ^ 5 := by push_cast; rw [mul_pow]
    linarith
  have ht_pow9 : (k : ℝ) ^ 4 ≤ (9 : ℝ) ^ t := by
    have h1 : k < 10 ^ (Nat.log 10 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have h2 : k ^ 4 ≤ (10 ^ 4) ^ (Nat.log 10 k + 1) := by
      rw [← pow_mul, mul_comm 4, pow_mul]; exact Nat.pow_le_pow_left h1.le 4
    have h3 : (10 ^ 4) ^ (Nat.log 10 k + 1) ≤ (9 ^ 5) ^ (Nat.log 10 k + 1) :=
      Nat.pow_le_pow_left (show 10 ^ 4 ≤ 9 ^ 5 by norm_num) _
    have h4 : k ^ 4 ≤ 9 ^ t := by
      have h95 : (9 ^ 5 : ℕ) ^ (Nat.log 10 k + 1) = 9 ^ t := by
        dsimp [t]; exact (pow_mul 9 5 (Nat.log 10 k + 1)).symm
      exact (h2.trans h3).trans_eq h95
    exact_mod_cast h4
  have ht_pow10_ge : (k : ℝ) ^ 4 ≤ (10 : ℝ) ^ t :=
    ht_pow9.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) t)
  have hX_T : 10 * ((10 ^ t : ℕ) : ℝ) ≤ X ^ ((36005 : ℝ) / 100000) := by
    have h1 := hK_T k hk_T
    have h2 : 10 * ((10 ^ t : ℕ) : ℝ) ≤ (10 ^ 6 : ℝ) * (k : ℝ) ^ 5 := by linarith
    exact h2.trans h1
  have ht_le_k : t ≤ k := by
    have h1 : ((10 ^ t : ℕ) : ℝ) ≤ X := by
      have hX36 : X ^ ((36005 : ℝ) / 100000) ≤ X := by
        calc X ^ ((36005 : ℝ) / 100000) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          _ = X := Real.rpow_one X
      linarith [hX_T]
    have hnat : 10 ^ t ≤ 10 ^ k := by dsimp [X] at h1; exact_mod_cast h1
    by_contra hgt
    have : 10 ^ k < 10 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hX_35 : X ^ ((35 : ℝ) / 100) ≤ (Nat.ceil (X ^ ((36005 : ℝ) / 100000)) : ℝ) := by
    have h1 : X ^ ((35 : ℝ) / 100) ≤ X ^ ((36005 : ℝ) / 100000) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    exact h1.trans (Nat.le_ceil _)
  have hX_45 : 4 * X ^ ((42495 : ℝ) / 100000) ≤ X ^ ((45 : ℝ) / 100) := by
    have h1 := hK_N2 k hk_N2; rw [pow_zero, mul_one] at h1
    have h2 : 4 * X ^ ((42495 : ℝ) / 100000) ≤ X ^ ((45 : ℝ) / 100 - (42495 : ℝ) / 100000) * X ^ ((42495 : ℝ) / 100000) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rwa [← Real.rpow_add hXpos, sub_add_cancel] at h2
  have hJ_le : Nat.log 2 (⌊X ^ ((42495 : ℝ) / 100000)⌋₊ /
      Nat.ceil (X ^ ((36005 : ℝ) / 100000)) + 1) + 1 ≤ k := typeII_dyadic_count_le hk500
  -- Define c_full and unify Case A / Case B
  set s_sm : ℕ := k / 30000
  have hs_le_k : s_sm ≤ k := Nat.div_le_self k 30000
  let c_full : ℕ → ℝ := fun x =>
    ∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
      if u * v * n = x then α_u u * β_v v else 0
  have hfull_eq_sum : ∀ f : ℕ → ℝ,
      ∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1, α_u u * β_v v * f (u * v * n) =
      ∑ x ∈ Finset.range (10 ^ k), c_full x * f x := by
    intro f; dsimp [c_full]
    simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hlt : u * v * n < 10 ^ k := (mem_siftSet.mp (Finset.mem_erase.mp hn).2).2.2.1
    symm
    rw [Finset.sum_eq_single (u * v * n)]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  obtain ⟨I_M, I_N, a_M, b_N, c_small, hIM, hIN, hfull_split, hsmall_supp, hsmall_bd⟩ :=
    typeII_case_unify hk500 hCw hCmult hz hzL U_set V_set α_u β_v hU_case hU hV hmult
  obtain ⟨c_box, c_tail, hmain_split, htail_supp, htail_bd, hbox_bd, hmed_bd, hminor_bd⟩ :=
    typeII_dyadic_box_decomp ha₀ hk500 hε_med hCB hz hX_35 hX_45 hX_T hJ_le I_M I_N a_M b_N hIM hIN
      (fun N₀ JM JN U α β h1 h2 h3 h4 h5 h6 h7 => hK_med k hk_med z N₀ JM JN U α β hz h1 h2 h3 h4 h5 h6 h7)
      (fun M₁ M₂ N_max JN α β h1 h2 h3 h4 h5 h6 h7 h8 h9 => hK_box k hk_box M₁ M₂ N_max JN α β h1 h2 h3 h4 h5 h6 h7 h8 h9)
  rw [← hD_eq] at hsmall_bd htail_bd hbox_bd
  clear hD_eq
  rw [hfull_eq_sum (decimalHarmanWeight a₀ k)]
  have hsplit3 : ∑ x ∈ Finset.range (10 ^ k), c_full x * decimalHarmanWeight a₀ k x =
      (∑ x ∈ Finset.range (10 ^ k), c_box x * decimalHarmanWeight a₀ k x) +
      (∑ x ∈ Finset.range (10 ^ k), c_tail x * decimalHarmanWeight a₀ k x) +
      (∑ x ∈ Finset.range (10 ^ k), c_small x * decimalHarmanWeight a₀ k x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxlt := Finset.mem_range.mp hx
    have h1 : c_full x = (∑ m ∈ I_M, ∑ n ∈ I_N, if m * n = x then a_M m * b_N n else 0) + c_small x := hfull_split x hxlt
    have h2 : (∑ m ∈ I_M, ∑ n ∈ I_N, if m * n = x then a_M m * b_N n else 0) = c_box x + c_tail x := hmain_split x hxlt
    rw [h1, h2]; ring
  rw [hsplit3]
  have ⟨htail_phys, hsmall_phys, hL1_diff⟩ :=
    typeII_tail_small_phys_and_L1_le ha₀ hQ₀1 hk108_nat hε hCB hCw hCUV hD_ge1 hk_big_poly
      (hK_exp k hk_exp) ht_le_k ht_pow9 ht_pow10_ge c_tail c_small htail_supp htail_bd hsmall_supp hsmall_bd
  have hbox_fourier := decimalHarmanWeight_fourier_discrepancy_le ha₀ (by omega : 1 ≤ k) c_box
  have h9X : ((9 : ℝ) / 10) ^ k * X = (9 : ℝ) ^ k := by
    dsimp [X]; rw [div_pow, Nat.cast_pow, Nat.cast_ofNat, div_mul_cancel₀ _ (pow_ne_zero k (by norm_num))]
  have hsplit_pt : ∀ x < 10 ^ k,
      (∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (10 ^ k) (u * v) L).erase 1,
        if u * v * n = x then α_u u * β_v v else 0) = c_box x + (c_tail x + c_small x) := fun x hxlt => by
    have h1 := hfull_split x hxlt
    have h2 := hmain_split x hxlt
    dsimp only at h1 h2
    rw [h1, h2]; ring
  have hu10_box : ((9 : ℝ) / 10) ^ (k - 1) * |∑ x ∈ Finset.range (10 ^ k), c_box x * u10 a₀ x| ≤
      (ε / 10) * ((9 : ℝ) ^ k / (k : ℝ)) :=
    typeII_u10_box_le ha₀ hQ₀1 (by omega) hε hε_u rfl hCw hCUV hz11 hL_u hzL U_set V_set α_u β_v hU hV hUV
      (fun d hd1 hdlt hcop => hK_u10 k hk_u10 d L hd1 hdlt (hz.trans hL_ge_z) hcop)
      c_box c_tail c_small hsplit_pt hL1_diff
  obtain ⟨Q_maj, hQ_maj_eq⟩ : ∃ q : ℕ, q = 200 * k ^ (100 * 10 + 1000) := ⟨_, rfl⟩
  rw [← hQ_maj_eq] at hmed_bd hminor_bd
  set S_small := majorArcFreqsSmooth10 k Q₀
  set S_med := majorArcFreqsSmooth10 k Q_maj \ majorArcFreqsSmooth10 k Q₀
  set S_cop := majorArcFreqsCoprimeGt1 k Q_maj
  set S_minor := nonTenFreqs k \ majorArcFreqs k Q_maj
  have hfreq_cover : nonTenFreqs k ⊆ S_small ∪ S_med ∪ S_cop ∪ S_minor := by
    intro a ha
    by_cases hmaj : a ∈ majorArcFreqs k Q_maj
    · by_cases hsm : a ∈ majorArcFreqsSmooth10 k Q_maj
      · by_cases hQ0 : a ∈ majorArcFreqsSmooth10 k Q₀
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hQ0))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hsm, hQ0⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmaj, hsm⟩))
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, hmaj⟩)
  let g_freq : ℕ → ℝ := fun a =>
    F10 a₀ k ((a : ℝ) / X) * ‖∑ x ∈ Finset.range (10 ^ k), (c_box x : ℂ) * e (-(((a * x : ℕ) : ℝ) / X))‖
  have hg_nn : ∀ a, 0 ≤ g_freq a := fun a => mul_nonneg (F10_nonneg _ _ _) (norm_nonneg _)
  have hsum_union_le : ∀ A B : Finset ℕ, ∑ a ∈ A ∪ B, g_freq a ≤ (∑ a ∈ A, g_freq a) + ∑ a ∈ B, g_freq a := fun A B => by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g_freq)
    have hnn : 0 ≤ ∑ a ∈ A ∩ B, g_freq a := Finset.sum_nonneg fun a _ => hg_nn a
    linarith
  have hU_ge_k : ∀ u ∈ U_set, k ≤ u := fun u hu => by
    have hlo : X ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) := by
      rcases hU_case with hA | hB
      · exact (hA u hu).1
      · exact (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans (hB u hu).1
    have h1 := hK_N1 k hk_N1; rw [pow_one] at h1
    have h2 : (k : ℝ) ≤ X ^ ((36005 : ℝ) / 100000) := by
      have h3 : (k : ℝ) ≤ X ^ ((36005 : ℝ) / 100000 - (35 : ℝ) / 100) := by linarith
      exact h3.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    exact_mod_cast h2.trans hlo
  have hS_small_bd : ∑ a ∈ S_small, g_freq a ≤ (ε / 10) * (X / (k : ℝ)) :=
    typeII_small_smooth_major_le ha₀ hQ₀1 hk500 hk108_nat hε hε_m rfl hCB hCw hCUV hD_ge1 hk_sqrt_poly
      hz hz11 hL_m hLk hzL U_set V_set α_u β_v
      (fun u hu => ⟨hU_ge_k u hu, (hU u hu).2.1, (hU u hu).2.2⟩) hV hUV hV_inv
      (fun a ha d hd1 hle hcop => hK_fix k hk_fix a ha d L hd1 hle (hz.trans hL_ge_z) hcop)
      c_box c_tail c_small hsplit_pt hL1_diff
  have hS_med_bd : ∑ a ∈ S_med, g_freq a ≤ (ε / 20) * (X / (k : ℝ)) := by
    refine hmed_bd.trans_eq ?_
    dsimp [ε_med, X]; field_simp [(show C_B ≠ 0 by linarith)]
  have hS_cop_bd : ∑ a ∈ S_cop, g_freq a ≤ (ε / 10) * (X / (k : ℝ)) := by
    dsimp only [S_cop, g_freq]; rw [hQ_maj_eq]
    exact hK_cop k hk_cop c_box hbox_bd
  have hS_minor_bd : ∑ a ∈ S_minor, g_freq a ≤ (ε / 10) * (X / (k : ℝ)) := by
    refine hminor_bd.trans ?_
    have h1 : ((k * 10 ^ t : ℕ) : ℝ) * C_B ^ 2 * (X / (k : ℝ) ^ 10) ≤
        (10 ^ 5 * C_B ^ 2 / (k : ℝ) ^ 3) * (X / (k : ℝ)) := by
      have hkt : ((k * 10 ^ t : ℕ) : ℝ) ≤ 10 ^ 5 * (k : ℝ) ^ 6 := by
        rw [Nat.cast_mul]
        calc (k : ℝ) * ((10 ^ t : ℕ) : ℝ) ≤ (k : ℝ) * (10 ^ 5 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left ht_pow10 hkpos.le
          _ = 10 ^ 5 * (k : ℝ) ^ 6 := by ring
      calc ((k * 10 ^ t : ℕ) : ℝ) * C_B ^ 2 * (X / (k : ℝ) ^ 10)
          ≤ (10 ^ 5 * (k : ℝ) ^ 6) * C_B ^ 2 * (X / (k : ℝ) ^ 10) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkt (by positivity)) (by positivity)
        _ = (10 ^ 5 * C_B ^ 2 / (k : ℝ) ^ 3) * (X / (k : ℝ)) := by field_simp [hkpos.ne']
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [div_le_iff₀ (by positivity)]
    have hbig : (10 ^ 16 : ℝ) * ((Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_max2500) ≤ ε * (k : ℝ) := by
      have h := (div_le_iff₀ hε).mp hk_big_poly
      have hrew : (10 ^ 16 : ℝ) * ((Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_max2500) =
          10 ^ 16 * (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_max2500 := by ring
      linarith
    have hQ1 : (1 : ℝ) ≤ (Q₀ : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hQ₀1)
    have hC1 : (1 : ℝ) ≤ C_w ^ 2 * C_UV := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCw) hCUV
    have hprod : C_B ^ 2 ≤ (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_max2500 := by
      have h1' : (1 : ℝ) ≤ (Q₀ : ℝ) ^ 3 * (C_w ^ 2 * C_UV) * D_max2500 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ1 hC1) hD_ge1
      calc C_B ^ 2 = 1 * C_B ^ 2 := (one_mul _).symm
        _ ≤ ((Q₀ : ℝ) ^ 3 * (C_w ^ 2 * C_UV) * D_max2500) * C_B ^ 2 := mul_le_mul_of_nonneg_right h1' (by positivity)
        _ = (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_max2500 := by ring
    have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hnn_all : 0 ≤ (Q₀ : ℝ) ^ 3 * C_B ^ 2 * C_w ^ 2 * C_UV * D_max2500 := by positivity
    have hεk : ε * (k : ℝ) ≤ ε * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hk3 hε.le
    have hrew2 : ε / 10 * (k : ℝ) ^ 3 = (1 / 10) * (ε * (k : ℝ) ^ 3) := by ring
    linarith
  have hfreq_tot : ∑ a ∈ nonTenFreqs k, g_freq a ≤ (7 / 20 * ε) * (X / (k : ℝ)) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hfreq_cover fun a _ _ => hg_nn a
    have hu1 := hsum_union_le (S_small ∪ S_med ∪ S_cop) S_minor
    have hu2 := hsum_union_le (S_small ∪ S_med) S_cop
    have hu3 := hsum_union_le S_small S_med
    linarith [hsub, hu1, hu2, hu3, hS_small_bd, hS_med_bd, hS_cop_bd, hS_minor_bd]
  have hbox_tot : |∑ x ∈ Finset.range (10 ^ k), c_box x * decimalHarmanWeight a₀ k x| ≤
      (9 / 20 * ε) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    have h2 : ((9 : ℝ) / 10) ^ k * ∑ a ∈ nonTenFreqs k, g_freq a ≤ (7 / 20 * ε) * ((9 : ℝ) ^ k / (k : ℝ)) := by
      calc ((9 : ℝ) / 10) ^ k * ∑ a ∈ nonTenFreqs k, g_freq a
          ≤ ((9 : ℝ) / 10) ^ k * ((7 / 20 * ε) * (X / (k : ℝ))) := mul_le_mul_of_nonneg_left hfreq_tot (by positivity)
        _ = (7 / 20 * ε) * ((((9 : ℝ) / 10) ^ k * X) / (k : ℝ)) := by ring
        _ = (7 / 20 * ε) * ((9 : ℝ) ^ k / (k : ℝ)) := by rw [h9X]
    linarith [hbox_fourier, hu10_box, h2]
  have htri3 : |(∑ x ∈ Finset.range (10 ^ k), c_box x * decimalHarmanWeight a₀ k x) +
        (∑ x ∈ Finset.range (10 ^ k), c_tail x * decimalHarmanWeight a₀ k x) +
        (∑ x ∈ Finset.range (10 ^ k), c_small x * decimalHarmanWeight a₀ k x)| ≤
      |∑ x ∈ Finset.range (10 ^ k), c_box x * decimalHarmanWeight a₀ k x| +
      |∑ x ∈ Finset.range (10 ^ k), c_tail x * decimalHarmanWeight a₀ k x| +
      |∑ x ∈ Finset.range (10 ^ k), c_small x * decimalHarmanWeight a₀ k x| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have h9k_nn : 0 ≤ (9 : ℝ) ^ k / (k : ℝ) := by positivity
  have hsum_eps : (9 / 20 * ε + ε / 10 + ε / 10) * ((9 : ℝ) ^ k / (k : ℝ)) ≤ ε * ((9 : ℝ) ^ k / (k : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) h9k_nn
  linarith [htri3, hbox_tot, htail_phys, hsmall_phys, hsum_eps]

end MasterTheorem

end Maynard2019PrimesMissingDecimalDigit
