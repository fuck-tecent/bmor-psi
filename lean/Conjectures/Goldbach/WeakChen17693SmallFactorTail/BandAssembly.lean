import Mathlib
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.BandCount

open Finset BigOperators
open scoped Classical

namespace WeakChen17693

/-! ### 1. Singular Series Matching & Uniform Quarter-Sifted Single-Band Bound -/

noncomputable def officialBase : ℝ :=
  ∏' l : Nat.Primes, if 2 < l.1 then 1 - 1 / ((l.1 : ℝ) - 1) ^ 2 else 1

noncomputable def officialTheta (N : ℕ) : ℝ :=
  officialBase * ((N.primeFactors.filter (fun l => 2 < l)).prod
    (fun l => ((l : ℝ) - 1) / ((l : ℝ) - 2))) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2

lemma singularFactor_one_eq_officialTheta (N : ℕ) :
    ChenCore.singularFactor N 1 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 = officialTheta N := by
  unfold ChenCore.singularFactor ChenCore.twinConst officialTheta officialBase
  rw [mul_one]

private lemma one_le_real_prod {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 1 ≤ f x) : (1 : ℝ) ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a t)
    have h2 : 1 ≤ ∏ x ∈ t, f x := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

lemma singularFactor_one_ge_half (N : ℕ) :
    (1 / 2 : ℝ) ≤ ChenCore.singularFactor N 1 := by
  unfold ChenCore.singularFactor
  have hprod : (1 : ℝ) ≤
      ∏ p ∈ (N * 1).primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    refine one_le_real_prod _ _ fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have hgt : 2 < p := (Finset.mem_filter.mp hp).2
      exact_mod_cast hgt
    rw [one_le_div (by linarith)]
    linarith
  calc (1 / 2 : ℝ) = (1 / 2 : ℝ) * 1 := (mul_one _).symm
    _ ≤ ChenCore.twinConst *
          ∏ p ∈ (N * 1).primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
        mul_le_mul ChenCore.twinConst_ge_half hprod zero_le_one
          (le_trans (by norm_num) ChenCore.twinConst_ge_half)

lemma half_N_div_log_sq_le_officialTheta {N : ℕ} (hN : 4 ≤ N) :
    (1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ officialTheta N := by
  rw [← singularFactor_one_eq_officialTheta]
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (singularFactor_one_ge_half N) (Nat.cast_nonneg N)

def isQuarterSifted (N : ℕ) (v : ℕ × ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → (l : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) → (v.1 * v.2) % l ≠ N % l

theorem single_band_quarter_sifted_bound (j : ℕ) (hj : j < 64) :
    ∃ N_j : ℕ, 64 ≤ N_j ∧ ∀ N : ℕ, N_j ≤ N → Even N →
      let K_cut := Nat.floor ((Real.log (N : ℝ)) ^ 3)
      let T := bandPairs N K_cut (bandU j) (bandV j)
      (((T.filter (isQuarterSifted N)).card : ℝ)) ≤
        (1001 / 1000 : ℝ) * (4 / bandTheta j + 1 / 1000) * bandDens j * officialTheta N +
        (N : ℝ) / (Real.log (N : ℝ)) ^ 4 := by
  obtain ⟨hu_lo, huv, hv_hi, hσ₁_lo, hσ₁_hi, hσ₂_lo, hσ₂_hi,
    hϑ_lo, hϑ_hi, hsum, hbudget, hdens_pos, _hdens_hi⟩ := band_params_valid j hj
  obtain ⟨J, K_cost, N₀_sv, C_cost, hJ, hC_cost, hN0_64, hSieve⟩ :=
    well_factorable_upper_sieve_band (bandTheta j) (bandSigma1 j) (bandSigma2 j) (1 / 1000)
      hϑ_lo hϑ_hi hσ₁_lo hσ₂_lo hsum (by norm_num)
  obtain ⟨N₁_dp, _, hDisp⟩ :=
    two_factor_band_dispersion_bound (bandU j) (bandV j) (bandSigma1 j) (bandSigma2 j)
      C_cost J K_cost hu_lo huv hv_hi hσ₁_lo hσ₁_hi hσ₂_lo hσ₂_hi hbudget hJ hC_cost
  obtain ⟨N_cnt, _, hCnt⟩ :=
    bandPairs_card_le (u := bandU j) (v := bandV j) (δ := 1 / 1000)
      (by linarith) huv hv_hi (by norm_num)
  refine ⟨max N₀_sv (max N₁_dp N_cnt), hN0_64.trans (le_max_left _ _), ?_⟩
  intro N hN hEven K_cut T
  have hN_sv : N₀_sv ≤ N := (le_max_left _ _).trans hN
  have hN_dp : N₁_dp ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_ct : N_cnt ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN64 : 64 ≤ N := hN0_64.trans hN_sv
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨z₁, w, _hz1_2, hz1_hi, _hw_supp, hexp, hT_sieve⟩ := hSieve N hN_sv hEven
  have hT_z1 : ∀ v ∈ T, z₁ ≤ v.1 ∧ z₁ ≤ v.2 ∧ v.1.Prime ∧ v.2.Prime ∧ v.1 * v.2 < N := by
    intro v hv
    obtain ⟨hv_box, hp1, hp2, hlt, _, hprod⟩ := Finset.mem_filter.mp hv
    have hr_lo : bandRMin N (bandU j) ≤ v.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hv_box).1).1
    have hz1_r : (z₁ : ℝ) ≤ (v.1 : ℝ) := by
      calc (z₁ : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hz1_hi
        _ ≤ (N : ℝ) ^ bandU j := Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
        _ ≤ (bandRMin N (bandU j) : ℝ) := Nat.le_ceil _
        _ ≤ (v.1 : ℝ) := by exact_mod_cast hr_lo
    have hz1_nat : z₁ ≤ v.1 := by exact_mod_cast hz1_r
    exact ⟨hz1_nat, hz1_nat.trans hlt.le, hp1, hp2, hprod⟩
  have hsub_sift : T.filter (isQuarterSifted N) ⊆
      T.filter (fun v => ∀ p ∈ ChenCore.siftPrimes N 1 (z₁ : ℝ), (v.1 * v.2) % p ≠ N % p) := by
    intro v hv
    obtain ⟨hvT, hqs⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hvT, fun l hl => ?_⟩
    have hl_lt : l < Nat.ceil (z₁ : ℝ) := (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
    rw [Nat.ceil_natCast] at hl_lt
    have hl_pr : l.Prime := (Finset.mem_filter.mp hl).2.1
    have hl_N14 : (l : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      (by exact_mod_cast hl_lt.le : (l : ℝ) ≤ (z₁ : ℝ)).trans hz1_hi
    exact hqs l hl_pr hl_N14
  have hcard_le : (((T.filter (isQuarterSifted N)).card : ℝ)) ≤
      (((T.filter (fun v => ∀ p ∈ ChenCore.siftPrimes N 1 (z₁ : ℝ),
        (v.1 * v.2) % p ≠ N % p)).card : ℝ)) := by
    exact_mod_cast Finset.card_le_card hsub_sift
  have hsv := hcard_le.trans (hT_sieve T hT_z1)
  have hdp_abs := hDisp N hN_dp w hexp
  have hdp : ∑ d ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ bandSigma1 j) *
        Nat.floor ((N : ℝ) ^ bandSigma2 j))).filter
          (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N),
      w d * discN T N d ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 4 :=
    (le_abs_self _).trans hdp_abs
  have hcnt := hCnt N hN_ct K_cut
  have hfac_nn : 0 ≤ (4 / bandTheta j + 1 / 1000) * ChenCore.singularFactor N 1 /
      Real.log (N : ℝ) := by
    have hsf_nn : 0 ≤ ChenCore.singularFactor N 1 :=
      le_trans (by norm_num) (singularFactor_one_ge_half N)
    have hth_pos : 0 < bandTheta j := by linarith
    positivity
  have hmain_mul : (T.card : ℝ) *
      ((4 / bandTheta j + 1 / 1000) * ChenCore.singularFactor N 1 / Real.log (N : ℝ)) ≤
      (1001 / 1000 : ℝ) * (4 / bandTheta j + 1 / 1000) * bandDens j * officialTheta N := by
    calc (T.card : ℝ) *
          ((4 / bandTheta j + 1 / 1000) * ChenCore.singularFactor N 1 / Real.log (N : ℝ))
        ≤ ((1 + 1 / 1000 : ℝ) * ((bandV j - bandU j) / (bandU j * (1 - bandV j))) *
            (N : ℝ) / Real.log (N : ℝ)) *
          ((4 / bandTheta j + 1 / 1000) * ChenCore.singularFactor N 1 / Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcnt hfac_nn
      _ = (1001 / 1000 : ℝ) * (4 / bandTheta j + 1 / 1000) * bandDens j *
          (ChenCore.singularFactor N 1 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
          unfold bandDens
          field_simp [hL_pos.ne']
          ring
      _ = (1001 / 1000 : ℝ) * (4 / bandTheta j + 1 / 1000) * bandDens j * officialTheta N := by
          rw [singularFactor_one_eq_officialTheta]
  linarith

/-! ### 2. Small-Factor Tail Exponent Lemma & Complement Cardinality Helpers -/

private lemma card_sub_le_bound (N M : ℕ) :
    (((Finset.range (N + 1)).filter (fun p => N - p ≤ M)).card : ℝ) ≤ (M : ℝ) + 1 := by
  have hsub : (Finset.range (N + 1)).filter (fun p => N - p ≤ M) ⊆
      (Finset.range (M + 1)).image (fun m => N - m) := by
    intro p hp
    obtain ⟨hp_lt, hNp⟩ := Finset.mem_filter.mp hp
    have hpN : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_lt)
    exact Finset.mem_image.mpr ⟨N - p, Finset.mem_range.mpr (Nat.lt_succ_of_le hNp), by omega⟩
  have h1 : ((Finset.range (N + 1)).filter (fun p => N - p ≤ M)).card ≤ M + 1 := by
    calc ((Finset.range (N + 1)).filter (fun p => N - p ≤ M)).card
        ≤ ((Finset.range (M + 1)).image (fun m => N - m)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (M + 1)).card := Finset.card_image_le
      _ = M + 1 := Finset.card_range _
  exact_mod_cast h1

private lemma small_factor_tail_prod_le
    {N r q : ℕ} (hN1 : 1 ≤ N) (_hr1 : 1 ≤ r)
    (hr_lt : r < bandRMin N (1087 / 2500))
    (hrq_exp : q ^ 7693 < r ^ 10000) :
    r * q ≤ Nat.floor ((N : ℝ) ^ (19232291 / 19232500 : ℝ)) := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hr_R : (r : ℝ) < (N : ℝ) ^ (1087 / 2500 : ℝ) := by
    by_contra hge
    have hceil : bandRMin N (1087 / 2500) ≤ r := Nat.ceil_le.mpr (not_lt.mp hge)
    omega
  have hpow_nat : (r * q) ^ 7693 ≤ r ^ 17693 := by
    calc (r * q) ^ 7693 = r ^ 7693 * q ^ 7693 := mul_pow r q 7693
      _ ≤ r ^ 7693 * r ^ 10000 := Nat.mul_le_mul_left (r ^ 7693) hrq_exp.le
      _ = r ^ 17693 := by rw [← pow_add]
  have hpow_R : ((r * q : ℕ) : ℝ) ^ ((7693 : ℕ) : ℝ) ≤ (N : ℝ) ^ (19232291 / 2500 : ℝ) := by
    have h1 : (((r * q) ^ 7693 : ℕ) : ℝ) ≤ ((r ^ 17693 : ℕ) : ℝ) := by exact_mod_cast hpow_nat
    push_cast at h1
    calc ((r * q : ℕ) : ℝ) ^ ((7693 : ℕ) : ℝ)
        = ((r : ℝ) * (q : ℝ)) ^ (7693 : ℕ) := by rw [Real.rpow_natCast]; push_cast; rfl
      _ ≤ (r : ℝ) ^ (17693 : ℕ) := h1
      _ ≤ ((N : ℝ) ^ (1087 / 2500 : ℝ)) ^ (17693 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg r) hr_R.le 17693
      _ = (N : ℝ) ^ (19232291 / 2500 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNR_pos.le]; norm_num
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hpow_R
    (by norm_num : (0 : ℝ) ≤ 1 / 7693)
  rw [← Real.rpow_mul (Nat.cast_nonneg (r * q)), ← Real.rpow_mul hNR_pos.le] at hroot
  have he1 : ((7693 : ℕ) : ℝ) * (1 / 7693) = 1 := by norm_num
  have he2 : (19232291 / 2500 : ℝ) * (1 / 7693) = 19232291 / 19232500 := by norm_num
  rw [he1, Real.rpow_one, he2] at hroot
  exact Nat.le_floor hroot

private lemma mod_ne_of_prime_gt_quarter
    {N p r q : ℕ} (hp : p.Prime) (hN_eq : N = p + r * q)
    (hp_gt : (N : ℝ) ^ (1 / 4 : ℝ) < (p : ℝ)) :
    isQuarterSifted N (r, q) := by
  intro l hl_pr hl_hi hmod
  have hl_lt_p : l < p := by
    have : (l : ℝ) < (p : ℝ) := hl_hi.trans_lt hp_gt
    exact_mod_cast this
  have hzmod : ((r * q : ℕ) : ZMod l) = (N : ZMod l) := by
    have : NeZero l := ⟨hl_pr.ne_zero⟩
    rw [← ZMod.val_natCast l (r * q), ← ZMod.val_natCast l N] at hmod
    exact ZMod.val_injective l hmod
  push_cast at hzmod
  exact zmod_mul_ne_of_prime_gt hp hl_pr.one_lt hl_lt_p hN_eq hzmod

/-! ### 3. Full 64-Band + Small-Factor Tail Assembly -/

theorem weak_chen_17693_small_factor_tail_proved :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      let bad := (Finset.range (N + 1)).filter (fun p => p.Prime ∧
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N = p + r * q ∧ q ^ 7693 < r ^ 10000)
      (bad.card : ℝ) ≤ ((197221 / 100000 : ℝ) + ε) * officialTheta N := by
  intro ε hε
  -- Uniform threshold across all 64 bands
  let bandThr : ℕ → ℕ := fun j =>
    if hj : j < 64 then Classical.choose (single_band_quarter_sifted_bound j hj) else 64
  let N_bands : ℕ := (Finset.range 64).sup bandThr
  -- Divisor bound for `#N.primeFactors ≤ #N.divisors ≤ C_div * N^(1/2)`
  obtain ⟨C_div, hCdiv_pos, hdiv_half⟩ :=
    ExceptionalModuli.divisors_card_pow_le_rpow 1 (ε := (1 / 2 : ℝ)) (by norm_num)
  -- Power-saving threshold for `(C_div + 4) * N^(19232291/19232500) ≤ (1/2000) * N / (log N)^2`
  obtain ⟨N_tail, hNtail⟩ := eventually_log_pow_le_rpow 2
    (c := (1 / 2000 : ℝ) / (C_div + 4)) (δ := 209 / 19232500)
    (by positivity) (by norm_num)
  let N_expL : ℕ := Nat.ceil (Real.exp 200000) + 1
  refine ⟨max 64 (max N_bands (max N_tail N_expL)),
    le_trans (by omega : 4 ≤ 64) (le_max_left _ _), ?_⟩
  intro N hN hEven bad
  have hN64 : 64 ≤ N := (le_max_left _ _).trans hN
  have hN_b : N_bands ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_t : N_tail ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_e : N_expL ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set L : ℝ := Real.log (N : ℝ)
  have hL_big : (200000 : ℝ) ≤ L := by
    dsimp [L]
    have h1 : Real.exp 200000 ≤ (N : ℝ) := by
      have : (Nat.ceil (Real.exp 200000) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_e
      linarith [Nat.le_ceil (Real.exp 200000)]
    rw [← Real.log_exp 200000]
    exact Real.log_le_log (Real.exp_pos 200000) h1
  have hL_pos : 0 < L := by linarith
  let K_cut : ℕ := Nat.floor (L ^ 3)
  let M₃ : ℕ := Nat.floor ((N : ℝ) ^ (19232291 / 19232500 : ℝ))
  let M₅ : ℕ := Nat.floor ((N : ℝ) ^ (1 / 4 : ℝ))
  -- Define the 5 exceptional subsets + main sifted set
  let E₁ := (Finset.range (N + 1)).filter (fun p => p.Prime ∧ ∃ r : ℕ, r.Prime ∧ N = p + r * r)
  let E₂ := N.primeFactors
  let E₃ := (Finset.range (N + 1)).filter (fun p => N - p ≤ M₃)
  let E₄ := (Finset.range (N + 1)).filter (fun p => N - p ≤ N / K_cut)
  let E₅ := Finset.range (M₅ + 1)
  let S_main := bad \ (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅)
  have hbad_sub : bad ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ S_main := by
    intro p hp
    by_cases hmem : p ∈ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hmem⟩)
  have hbad_card : (bad.card : ℝ) ≤
      (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) +
      (E₄.card : ℝ) + (E₅.card : ℝ) + (S_main.card : ℝ) := by
    have hc : bad.card ≤ E₁.card + E₂.card + E₃.card + E₄.card + E₅.card + S_main.card := by
      calc bad.card ≤ (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ S_main).card := Finset.card_le_card hbad_sub
        _ ≤ (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅).card + S_main.card := Finset.card_union_le _ _
        _ ≤ ((E₁ ∪ E₂ ∪ E₃ ∪ E₄).card + E₅.card) + S_main.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (((E₁ ∪ E₂ ∪ E₃).card + E₄.card) + E₅.card) + S_main.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ ((((E₁ ∪ E₂).card + E₃.card) + E₄.card) + E₅.card) + S_main.card :=
            Nat.add_le_add_right (Nat.add_le_add_right
              (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
        _ ≤ ((((E₁.card + E₂.card) + E₃.card) + E₄.card) + E₅.card) + S_main.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
              (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _) _
    exact_mod_cast hc
  -- Bound `S_main.card` by mapping `p ↦ (r, q)` into the 64 quarter-sifted bands
  have hSmain_witness : ∀ p ∈ S_main,
      ∃ rq : ℕ × ℕ,
        N = p + rq.1 * rq.2 ∧
        ∃ j ∈ Finset.range 64,
          rq ∈ (bandPairs N K_cut (bandU j) (bandV j)).filter (isQuarterSifted N) := by
    intro p hpS
    obtain ⟨hp_bad, hp_not⟩ := Finset.mem_sdiff.mp hpS
    simp only [Finset.mem_union, not_or] at hp_not
    obtain ⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5⟩ := hp_not
    obtain ⟨hp_rng, hp_pr, r, q, hr_pr, hq_pr, hrq_le, hN_eq, hrq_exp⟩ := Finset.mem_filter.mp hp_bad
    have hr_lt_q : r < q := by
      rcases eq_or_lt_of_le hrq_le with rfl | hlt
      · exfalso; exact hn1 (Finset.mem_filter.mpr ⟨hp_rng, hp_pr, r, hr_pr, hN_eq⟩)
      · exact hlt
    have _hcop : Nat.Coprime (r * q) N := by
      by_contra hnc
      exact hn2 (noncoprime_semiprime_mem_primeFactors (by omega) hp_pr hr_pr hq_pr hN_eq hnc)
    have hr_ge_min : bandRMin N (1087 / 2500) ≤ r := by
      by_contra hlt
      have hprod_le := small_factor_tail_prod_le (by omega) hr_pr.pos (not_le.mp hlt) hrq_exp
      exact hn3 (Finset.mem_filter.mpr ⟨hp_rng, by omega⟩)
    have hrq_lt_N : r * q < N := by have := hp_pr.pos; omega
    have hr_le_max : r ≤ bandRMax N (1 / 2) := by
      have hr2_lt : r * r < N := (Nat.mul_lt_mul_of_pos_left hr_lt_q hr_pr.pos).trans hrq_lt_N
      have hr2_R : (r : ℝ) ^ 2 ≤ (N : ℝ) := by
        have : ((r * r : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr2_lt.le
        push_cast at this; linarith
      have hr_sqrt : (r : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (Nat.cast_nonneg r)]
        exact Real.sqrt_le_sqrt hr2_R
      exact Nat.le_floor hr_sqrt
    obtain ⟨j, hj_rng, hr_uj, hr_vj⟩ := band_intervals_cover hr_ge_min hr_le_max
    have hNK_lt : N / K_cut < r * q := by
      by_contra hle
      have h1 : N - p ≤ N / K_cut := by have := not_lt.mp hle; omega
      exact hn4 (Finset.mem_filter.mpr ⟨hp_rng, h1⟩)
    have hq_box : q ∈ Finset.Icc 2 N :=
      Finset.mem_Icc.mpr ⟨hq_pr.two_le, (Nat.le_mul_of_pos_left q hr_pr.pos).trans hrq_lt_N.le⟩
    have hbp : (r, q) ∈ bandPairs N K_cut (bandU j) (bandV j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hr_uj, hr_vj⟩, hq_box⟩,
        hr_pr, hq_pr, hr_lt_q, hNK_lt, hrq_lt_N⟩
    have hp_gt_14 : (N : ℝ) ^ (1 / 4 : ℝ) < (p : ℝ) := by
      by_contra hle
      have hp_M5 : p ≤ M₅ := Nat.le_floor (not_lt.mp hle)
      exact hn5 (Finset.mem_range.mpr (Nat.lt_succ_of_le hp_M5))
    exact ⟨(r, q), hN_eq, j, hj_rng,
      Finset.mem_filter.mpr ⟨hbp, mod_ne_of_prime_gt_quarter hp_pr hN_eq hp_gt_14⟩⟩
  let pairMap : ℕ → ℕ × ℕ := fun p =>
    if hp : p ∈ S_main then Classical.choose (hSmain_witness p hp) else (0, 0)
  have hinj : Set.InjOn pairMap (S_main : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp1S : p₁ ∈ S_main := Finset.mem_coe.mp hp₁
    have hp2S : p₂ ∈ S_main := Finset.mem_coe.mp hp₂
    have h1 : N = p₁ + (pairMap p₁).1 * (pairMap p₁).2 := by
      dsimp [pairMap]; rw [dif_pos hp1S]; exact (Classical.choose_spec (hSmain_witness p₁ hp1S)).1
    have h2 : N = p₂ + (pairMap p₂).1 * (pairMap p₂).2 := by
      dsimp [pairMap]; rw [dif_pos hp2S]; exact (Classical.choose_spec (hSmain_witness p₂ hp2S)).1
    rw [heq] at h1
    omega
  have himg_sub : S_main.image pairMap ⊆
      (Finset.range 64).biUnion (fun j =>
        (bandPairs N K_cut (bandU j) (bandV j)).filter (isQuarterSifted N)) := by
    intro rq hrq
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hrq
    have hspec : ∃ j ∈ Finset.range 64,
        pairMap p ∈ (bandPairs N K_cut (bandU j) (bandV j)).filter (isQuarterSifted N) := by
      dsimp [pairMap]; rw [dif_pos hpS]; exact (Classical.choose_spec (hSmain_witness p hpS)).2
    exact Finset.mem_biUnion.mpr hspec
  have hSmain_le_sum : (S_main.card : ℝ) ≤
      ∑ j ∈ Finset.range 64,
        ((((bandPairs N K_cut (bandU j) (bandV j)).filter (isQuarterSifted N)).card : ℝ)) := by
    have h1 : S_main.card = (S_main.image pairMap).card :=
      (Finset.card_image_of_injOn hinj).symm
    have h2 : (S_main.image pairMap).card ≤
        ∑ j ∈ Finset.range 64,
          ((bandPairs N K_cut (bandU j) (bandV j)).filter (isQuarterSifted N)).card :=
      (Finset.card_le_card himg_sub).trans Finset.card_biUnion_le
    rw [← h1] at h2
    exact_mod_cast h2
  have hband_sum_le :
      ∑ j ∈ Finset.range 64,
        ((((bandPairs N K_cut (bandU j) (bandV j)).filter (isQuarterSifted N)).card : ℝ)) ≤
      (1969968 / 1000000 : ℝ) * officialTheta N + 64 * ((N : ℝ) / L ^ 4) := by
    have hper_j : ∀ j ∈ Finset.range 64,
        ((((bandPairs N K_cut (bandU j) (bandV j)).filter (isQuarterSifted N)).card : ℝ)) ≤
        (1001 / 1000 : ℝ) * (4 / bandTheta j + 1 / 1000) * bandDens j * officialTheta N +
        (N : ℝ) / L ^ 4 := by
      intro j hj
      have hj_lt : j < 64 := Finset.mem_range.mp hj
      have hNj_le : Classical.choose (single_band_quarter_sifted_bound j hj_lt) ≤ N := by
        have hsup : bandThr j ≤ N_bands := Finset.le_sup (f := bandThr) hj
        dsimp [bandThr] at hsup
        rw [dif_pos hj_lt] at hsup
        exact hsup.trans hN_b
      exact (Classical.choose_spec (single_band_quarter_sifted_bound j hj_lt)).2 N hNj_le hEven
    have hcoeff_sum :
        ∑ j ∈ Finset.range 64, (1001 / 1000 : ℝ) * (4 / bandTheta j + 1 / 1000) * bandDens j ≤
        1969968 / 1000000 := by
      have hsplit :
          (∑ j ∈ Finset.range 64, (1001 / 1000 : ℝ) * (4 / bandTheta j + 1 / 1000) * bandDens j) =
          (1001 / 1000 : ℝ) * ((∑ j ∈ Finset.range 64, (4 / bandTheta j) * bandDens j) +
            (1 / 1000 : ℝ) * (∑ j ∈ Finset.range 64, bandDens j)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hsplit]
      linarith [band_riemann_sum_le, sum_bandDens_le_one]
    have htheta_nn : 0 ≤ officialTheta N :=
      le_trans (by positivity) (half_N_div_log_sq_le_officialTheta (show 4 ≤ N by omega))
    calc ∑ j ∈ Finset.range 64,
            ((((bandPairs N K_cut (bandU j) (bandV j)).filter (isQuarterSifted N)).card : ℝ))
        ≤ ∑ j ∈ Finset.range 64,
            ((1001 / 1000 : ℝ) * (4 / bandTheta j + 1 / 1000) * bandDens j * officialTheta N +
             (N : ℝ) / L ^ 4) := Finset.sum_le_sum hper_j
      _ = (∑ j ∈ Finset.range 64,
            (1001 / 1000 : ℝ) * (4 / bandTheta j + 1 / 1000) * bandDens j) * officialTheta N +
          64 * ((N : ℝ) / L ^ 4) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          norm_num
      _ ≤ (1969968 / 1000000 : ℝ) * officialTheta N + 64 * ((N : ℝ) / L ^ 4) :=
          (add_le_add_left (mul_le_mul_of_nonneg_right hcoeff_sum htheta_nn) _)
  -- Bound the 5 exceptional pieces + `64 * N / L ^ 4` by `(2 / 1000) * officialTheta N`
  have hE1_bd : (E₁.card : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) + 1 := by
    have h1 : (E₁.card : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by
      exact_mod_cast card_square_complement_le N
    have hsq : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast Nat.sqrt_le N)
    linarith
  have hE2_bd : (E₂.card : ℝ) ≤ C_div * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hsub : N.primeFactors ⊆ N.divisors := fun l hl =>
      Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hl).2.1, by omega⟩
    have hc : (N.primeFactors.card : ℝ) ≤ (N.divisors.card : ℝ) ^ 1 := by
      rw [pow_one]; exact_mod_cast Finset.card_le_card hsub
    exact hc.trans (hdiv_half N (by omega))
  have hE3_bd : (E₃.card : ℝ) ≤ (N : ℝ) ^ (19232291 / 19232500 : ℝ) + 1 :=
    (card_sub_le_bound N M₃).trans (by linarith [Nat.floor_le (Real.rpow_nonneg hNR_pos.le (19232291 / 19232500 : ℝ))])
  have hE5_bd : (E₅.card : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) + 1 := by
    dsimp [E₅]; rw [Finset.card_range]; push_cast
    linarith [Nat.floor_le (Real.rpow_nonneg hNR_pos.le (1 / 4 : ℝ))]
  have htail_power : (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) + (E₅.card : ℝ) ≤
      (1 / 1000 : ℝ) * officialTheta N := by
    have hr12 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (19232291 / 19232500 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)
    have hr14 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (19232291 / 19232500 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNR1 (by norm_num)
    have hr8 : (8 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h64 : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN64
      have hr := Real.rpow_le_rpow (by norm_num) h64 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h8 : (64 : ℝ) ^ (1 / 2 : ℝ) = 8 := by
        rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hsum4 : (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) + (E₅.card : ℝ) ≤
        (C_div + 4) * (N : ℝ) ^ (19232291 / 19232500 : ℝ) := by
      have hCmul : C_div * (N : ℝ) ^ (1 / 2 : ℝ) ≤
          C_div * (N : ℝ) ^ (19232291 / 19232500 : ℝ) :=
        mul_le_mul_of_nonneg_left hr12 hCdiv_pos.le
      linarith
    have hp := hNtail N hN_t
    have hC4_pos : 0 < C_div + 4 := by linarith
    have hm1 : (C_div + 4) * L ^ 2 ≤ (1 / 2000 : ℝ) * (N : ℝ) ^ (209 / 19232500 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hp hC4_pos.le
      have hc : (C_div + 4) * ((1 / 2000 : ℝ) / (C_div + 4) * (N : ℝ) ^ (209 / 19232500 : ℝ)) =
          (1 / 2000 : ℝ) * (N : ℝ) ^ (209 / 19232500 : ℝ) := by field_simp [hC4_pos.ne']
      dsimp [L]; linarith
    have hm2 := mul_le_mul_of_nonneg_right hm1
      (Real.rpow_nonneg hNR_pos.le (19232291 / 19232500 : ℝ))
    have hN_split : (N : ℝ) ^ (209 / 19232500 : ℝ) * (N : ℝ) ^ (19232291 / 19232500 : ℝ) =
        (N : ℝ) := by
      rw [← Real.rpow_add hNR_pos]; norm_num
    have hdiv_le : (C_div + 4) * (N : ℝ) ^ (19232291 / 19232500 : ℝ) ≤
        (1 / 2000 : ℝ) * ((N : ℝ) / L ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith [show (C_div + 4) * (N : ℝ) ^ (19232291 / 19232500 : ℝ) * L ^ 2 =
          (C_div + 4) * L ^ 2 * (N : ℝ) ^ (19232291 / 19232500 : ℝ) by ring,
        show (1 / 2000 : ℝ) * (N : ℝ) ^ (209 / 19232500 : ℝ) *
            (N : ℝ) ^ (19232291 / 19232500 : ℝ) = (1 / 2000 : ℝ) * (N : ℝ) by
          rw [mul_assoc, hN_split]]
    have hth_lb := half_N_div_log_sq_le_officialTheta (show 4 ≤ N by omega)
    dsimp [L] at hdiv_le
    linarith [show (1 / 2000 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        (1 / 1000 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) by ring]
  have htail_log : (E₄.card : ℝ) + 64 * ((N : ℝ) / L ^ 4) ≤
      (1 / 1000 : ℝ) * officialTheta N := by
    have hKc_lb : (1 / 2 : ℝ) * L ^ 3 ≤ (K_cut : ℝ) := by
      have hlt : L ^ 3 - 1 < (K_cut : ℝ) := by
        dsimp [K_cut]; linarith [Nat.lt_floor_add_one (L ^ 3)]
      have hL3 : (8 : ℝ) ≤ L ^ 3 := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith
    have hKc_pos : (0 : ℝ) < (K_cut : ℝ) := lt_of_lt_of_le (by positivity) hKc_lb
    have hE4_1 : (E₄.card : ℝ) ≤ 2 * (N : ℝ) / L ^ 3 + 1 := by
      have hc := card_sub_le_bound N (N / K_cut)
      have hdiv_nat : ((N / K_cut : ℕ) : ℝ) ≤ (N : ℝ) / (K_cut : ℝ) := by
        rw [le_div_iff₀ hKc_pos]; exact_mod_cast Nat.div_mul_le_self N K_cut
      have hdiv_L : (N : ℝ) / (K_cut : ℝ) ≤ 2 * (N : ℝ) / L ^ 3 := by
        calc (N : ℝ) / (K_cut : ℝ) ≤ (N : ℝ) / ((1 / 2 : ℝ) * L ^ 3) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hKc_lb
          _ = 2 * (N : ℝ) / L ^ 3 := by ring
      linarith
    have hone_le : (1 : ℝ) ≤ (N : ℝ) / L ^ 3 := by
      rw [one_le_div (by positivity)]
      have h1 : L ^ 3 ≤ (1 / 2000 : ℝ) * (N : ℝ) := by
        -- From `L <= (N : ℝ)^(1/8) * 8`, or directly `Real.exp L = N`:
        have hexp_N : Real.exp L = (N : ℝ) := Real.exp_log hNR_pos
        have hsum4 := Real.sum_le_exp_of_nonneg hL_pos.le 5
        simp [Finset.sum_range_succ, Nat.factorial] at hsum4
        rw [hexp_N] at hsum4
        have hL4 : 2000 * L ^ 3 ≤ L ^ 4 / 24 := by
          have : (48000 : ℝ) * L ^ 3 ≤ L * L ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith only [hL_big]) (by positivity)
          linarith [show L * L ^ 3 = L ^ 4 by ring]
        have hnn : 0 ≤ L + L ^ 2 / 2 + L ^ 3 / 6 := by positivity
        linarith
      linarith
    have h64_L3 : 64 * ((N : ℝ) / L ^ 4) ≤ 64 * ((N : ℝ) / L ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have hsum67 : (E₄.card : ℝ) + 64 * ((N : ℝ) / L ^ 4) ≤ 67 * ((N : ℝ) / L ^ 3) := by
      linarith [show 2 * (N : ℝ) / L ^ 3 = 2 * ((N : ℝ) / L ^ 3) by ring]
    have h67_le : 67 * ((N : ℝ) / L ^ 3) ≤ (1 / 2000 : ℝ) * ((N : ℝ) / L ^ 2) := by
      have hrat : (67 : ℝ) / L ≤ 1 / 2000 := by
        rw [div_le_iff₀ hL_pos]; linarith only [hL_big]
      calc 67 * ((N : ℝ) / L ^ 3) = (67 / L) * ((N : ℝ) / L ^ 2) := by
            field_simp [hL_pos.ne']
        _ ≤ (1 / 2000 : ℝ) * ((N : ℝ) / L ^ 2) :=
            mul_le_mul_of_nonneg_right hrat (by positivity)
    have hth_lb := half_N_div_log_sq_le_officialTheta (show 4 ≤ N by omega)
    have hstep := hsum67.trans h67_le
    dsimp [L] at hstep
    linarith [show (1 / 2000 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        (1 / 1000 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) by ring]
  have htheta_pos : 0 < officialTheta N :=
    lt_of_lt_of_le (by positivity) (half_N_div_log_sq_le_officialTheta (show 4 ≤ N by omega))
  have hε_theta : 0 ≤ ε * officialTheta N := mul_nonneg hε.le htheta_pos.le
  have htot197 : (bad.card : ℝ) ≤ (1971968 / 1000000 : ℝ) * officialTheta N := by
    linarith [hbad_card, hSmain_le_sum, hband_sum_le, htail_power, htail_log]
  have hgap : (1971968 / 1000000 : ℝ) * officialTheta N ≤
      ((197221 / 100000 : ℝ) + ε) * officialTheta N := by
    nlinarith only [htheta_pos, hε_theta]
  exact htot197.trans hgap

end WeakChen17693
