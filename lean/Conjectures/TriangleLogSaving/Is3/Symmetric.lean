import Conjectures.TriangleLogSaving.Is3.Blocks

namespace Conjectures.TriangleLogSaving.Is3Aux

lemma sum_wFn_neg_block {Add Rem B_set S : Finset ℕ}
    (hdisj : Disjoint Add Rem)
    (hAdd : ∀ c ∈ Add, ¬ Nat.Prime c) (hRem : ∀ p ∈ Rem, Nat.Prime p)
    (hS_sub : S ⊆ B_set)
    (hAdd_disj : ∀ x ∈ B_set, x ∉ Add)
    (hRem_inter : ∀ x ∈ B_set, x ∈ Rem ↔ x ∈ S) :
    ∑ a ∈ B_set, wFn (mkPerturb Add Rem) a = - ∑ p ∈ S, Real.log (p : ℝ) := by
  have hcongr : ∑ a ∈ B_set, wFn (mkPerturb Add Rem) a =
      ∑ a ∈ B_set, if a ∈ S then -Real.log (a : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    unfold wFn
    rw [deltaFn_mkPerturb hdisj hAdd hRem]
    have haA : a ∉ Add := hAdd_disj a ha
    have haRS := hRem_inter a ha
    by_cases haS : a ∈ S
    · have haR : a ∈ Rem := haRS.mpr haS
      simp [haS, haA, haR]
    · have haR : a ∉ Rem := fun h => haS (haRS.mp h)
      simp [haS, haA, haR]
  rw [hcongr, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.ext fun x => ⟨fun hx => (Finset.mem_filter.mp hx).2,
    fun hx => Finset.mem_filter.mpr ⟨hS_sub hx, hx⟩⟩

lemma block_log_sum_bounds {L1 r B : ℕ} {S : Finset ℕ}
    (hr : 1 ≤ r) (hL1 : 4 ≤ L1) (hsub : S ⊆ blockFn L1 r) (hcard : S.card = B) :
    (B : ℝ) * Real.log ((r * L1 : ℕ) : ℝ) ≤ ∑ x ∈ S, Real.log (x : ℝ) ∧
    ∑ x ∈ S, Real.log (x : ℝ) ≤ (B : ℝ) * Real.log (((r + 1) * L1 : ℕ) : ℝ) := by
  have hrL_pos : 0 < r * L1 := Nat.mul_pos (by omega) (by omega)
  constructor
  · calc (B : ℝ) * Real.log ((r * L1 : ℕ) : ℝ)
      _ = ∑ _x ∈ S, Real.log ((r * L1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, Real.log (x : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx1 := (Finset.mem_Icc.mp (hsub hx)).1
          exact Real.log_le_log (by exact_mod_cast hrL_pos) (by exact_mod_cast (by omega : r * L1 ≤ x))
  · calc ∑ x ∈ S, Real.log (x : ℝ)
      _ ≤ ∑ _x ∈ S, Real.log (((r + 1) * L1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp (hsub hx)
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < x))
            (by exact_mod_cast (by omega : x ≤ (r + 1) * L1))
      _ = (B : ℝ) * Real.log (((r + 1) * L1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]

lemma paired_block_sum_abs_le {K0 : ℕ} (L1 B : ℕ) {a b : ℕ} {bs_a bs_b : ℝ}
    (hK_pos : 1 ≤ K0 / 2) (hK_even : 2 * (K0 / 2) = K0) (hL1 : 4 ≤ L1)
    (ha_lo : K0 / 2 ≤ a) (hab : a ≤ b)
    (hbounds :
      (((B : ℝ) * Real.log ((a * L1 : ℕ) : ℝ) ≤ bs_a ∧
        bs_a ≤ (B : ℝ) * Real.log (((a + 1) * L1 : ℕ) : ℝ) ∧
        -(B : ℝ) * Real.log (((b + 1) * L1 : ℕ) : ℝ) ≤ bs_b ∧
        bs_b ≤ -(B : ℝ) * Real.log ((b * L1 : ℕ) : ℝ)) ∨
       (-(B : ℝ) * Real.log (((a + 1) * L1 : ℕ) : ℝ) ≤ bs_a ∧
        bs_a ≤ -(B : ℝ) * Real.log ((a * L1 : ℕ) : ℝ) ∧
        (B : ℝ) * Real.log ((b * L1 : ℕ) : ℝ) ≤ bs_b ∧
        bs_b ≤ (B : ℝ) * Real.log (((b + 1) * L1 : ℕ) : ℝ)))) :
    |bs_a + bs_b| ≤ (2 * (B : ℝ) / (K0 : ℝ)) * ((b + 1 - a : ℕ) : ℝ) := by
  have haL_pos : 0 < a * L1 := Nat.mul_pos (by omega) (by omega)
  have ha1_le_b1 : (a + 1) * L1 ≤ (b + 1) * L1 := Nat.mul_le_mul_right L1 (by omega)
  have ha_le_b : a * L1 ≤ b * L1 := Nat.mul_le_mul_right L1 hab
  have hlog_a_a1 : Real.log ((a * L1 : ℕ) : ℝ) ≤ Real.log (((a + 1) * L1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast haL_pos) (by exact_mod_cast (Nat.mul_le_mul_right L1 (by omega)))
  have hlog_a1_b1 : Real.log (((a + 1) * L1 : ℕ) : ℝ) ≤ Real.log (((b + 1) * L1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast ha1_le_b1)
  have hlog_a_b : Real.log ((a * L1 : ℕ) : ℝ) ≤ Real.log ((b * L1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast haL_pos) (by exact_mod_cast ha_le_b)
  have hlog_b_b1 : Real.log ((b * L1 : ℕ) : ℝ) ≤ Real.log (((b + 1) * L1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le haL_pos ha_le_b))
      (by exact_mod_cast (Nat.mul_le_mul_right L1 (by omega)))
  have hB_nn : (0 : ℝ) ≤ (B : ℝ) := by positivity
  have habs_log : |bs_a + bs_b| ≤
      (B : ℝ) * (Real.log (((b + 1) * L1 : ℕ) : ℝ) - Real.log ((a * L1 : ℕ) : ℝ)) := by
    refine abs_le.mpr ?_
    rcases hbounds with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  let X : ℕ := (K0 / 2) * L1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have : 0 < X := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hX_le_a : (X : ℝ) ≤ ((a * L1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right L1 ha_lo
  have ha_le_b1 : ((a * L1 : ℕ) : ℝ) ≤ (((b + 1) * L1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right L1 (by omega : a ≤ b + 1)
  have haL_pos_r : (0 : ℝ) < ((a * L1 : ℕ) : ℝ) := by exact_mod_cast haL_pos
  have hlog_diff : Real.log (((b + 1) * L1 : ℕ) : ℝ) - Real.log ((a * L1 : ℕ) : ℝ) ≤
      ((((b + 1) * L1 : ℕ) : ℝ) - ((a * L1 : ℕ) : ℝ)) / (X : ℝ) :=
    (log_sub_log_le haL_pos_r ha_le_b1).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr ha_le_b1) hX_pos hX_le_a)
  have hdiff_eq : (((b + 1) * L1 : ℕ) : ℝ) - ((a * L1 : ℕ) : ℝ) =
      ((b + 1 - a : ℕ) : ℝ) * (L1 : ℝ) := by
    have hnat : (b + 1 - a) * L1 + a * L1 = (b + 1) * L1 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hreal : (((b + 1 - a) * L1 + a * L1 : ℕ) : ℝ) = (((b + 1) * L1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal ⊢
    linarith
  have h2X_eq : 2 * (X : ℝ) = (K0 : ℝ) * (L1 : ℝ) := by
    have hnat : 2 * X = K0 * L1 := by
      dsimp only [X]
      calc 2 * ((K0 / 2) * L1) = (2 * (K0 / 2)) * L1 := (Nat.mul_assoc _ _ _).symm
        _ = K0 * L1 := by rw [hK_even]
    exact_mod_cast hnat
  have hL1_ne : (L1 : ℝ) ≠ 0 := by positivity
  have hK0_ne : (K0 : ℝ) ≠ 0 := by
    have : 0 < K0 := by omega
    exact_mod_cast this.ne'
  calc |bs_a + bs_b|
    _ ≤ (B : ℝ) * (Real.log (((b + 1) * L1 : ℕ) : ℝ) - Real.log ((a * L1 : ℕ) : ℝ)) := habs_log
    _ ≤ (B : ℝ) * (((((b + 1) * L1 : ℕ) : ℝ) - ((a * L1 : ℕ) : ℝ)) / (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_diff hB_nn
    _ = (B : ℝ) * (((b + 1 - a : ℕ) : ℝ) * (L1 : ℝ) / ((K0 : ℝ) * (L1 : ℝ) / 2)) := by
        rw [hdiff_eq, show (X : ℝ) = (K0 : ℝ) * (L1 : ℝ) / 2 by linarith]
    _ = (2 * (B : ℝ) / (K0 : ℝ)) * ((b + 1 - a : ℕ) : ℝ) := by
        field_simp [hL1_ne, hK0_ne]

lemma case1_final_arith {k T_tup : ℕ} (hk : 20 ≤ k)
    (hpow_k : 1024 * k ≤ 2 ^ k)
    (hT_card : 2 ^ (16 * k) ≤ T_tup * (1344 * k))
    {L1_lin L2_lin Q1 Q2 S1 S2 S0 : ℝ}
    (hS1 : S1 - S0 = 2 * L1_lin + Q1)
    (hS2 : S2 - S0 = 2 * L2_lin + Q2)
    (hLLin : |L1_lin + L2_lin| ≤
      500 * (k : ℝ) ^ 2 * ((2 ^ (16 * k) : ℕ) : ℝ) * ((2 ^ (3 * k) : ℕ) : ℝ))
    (hQ1 : 2 * (T_tup : ℝ) * (((2 ^ (3 * k) : ℕ) : ℝ) * (9 * (k : ℝ))) ^ 2 -
      100 * (k : ℝ) * ((2 ^ (3 * k) : ℕ) : ℝ) ^ 2 ≤ Q1)
    (hQ2 : 2 * (T_tup : ℝ) * (((2 ^ (3 * k) : ℕ) : ℝ) * (9 * (k : ℝ))) ^ 2 -
      100 * (k : ℝ) * ((2 ^ (3 * k) : ℕ) : ℝ) ^ 2 ≤ Q2) :
    (2 : ℝ) ^ (22 * k) ≤ S1 - S0 ∨ (2 : ℝ) ^ (22 * k) ≤ S2 - S0 := by
  let K0 : ℕ := 2 ^ (16 * k)
  let B : ℕ := 2 ^ (3 * k)
  have hK0B2_eq : (K0 : ℝ) * (B : ℝ) ^ 2 = (2 : ℝ) ^ (22 * k) := by
    dsimp only [K0, B]; push_cast
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hmain_lb : 4 * (2 : ℝ) ^ (22 * k) ≤ 324 * (T_tup : ℝ) * (k : ℝ) ^ 2 * (B : ℝ) ^ 2 := by
    have hT_r : (K0 : ℝ) ≤ (T_tup : ℝ) * (1344 * (k : ℝ)) := by exact_mod_cast hT_card
    have hk_r : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hB2_nn : 0 ≤ (B : ℝ) ^ 2 := sq_nonneg _
    rw [← hK0B2_eq]
    have h1 : 4 * 1344 * (K0 : ℝ) ≤ 324 * ((T_tup : ℝ) * (1344 * (k : ℝ))) * (k : ℝ) := by
      have : 4 * 1344 ≤ 324 * (k : ℝ) := by linarith
      have hK_nn : 0 ≤ (K0 : ℝ) := by positivity
      calc 4 * 1344 * (K0 : ℝ) ≤ (324 * (k : ℝ)) * (K0 : ℝ) :=
            mul_le_mul_of_nonneg_right this hK_nn
        _ ≤ (324 * (k : ℝ)) * ((T_tup : ℝ) * (1344 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hT_r (by positivity)
        _ = 324 * ((T_tup : ℝ) * (1344 * (k : ℝ))) * (k : ℝ) := by ring
    nlinarith
  have herr1_ub : 1000 * (k : ℝ) ^ 2 * (K0 : ℝ) * (B : ℝ) ≤ (2 : ℝ) ^ (22 * k) := by
    have hnat : 1000 * k ^ 2 ≤ B := by
      dsimp only [B]
      calc 1000 * k ^ 2 ≤ (1024 * k) * (1024 * k) := by nlinarith
        _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hpow_k hpow_k
        _ = 2 ^ (k + k) := (pow_add 2 k k).symm
        _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : 1000 * (k : ℝ) ^ 2 ≤ (B : ℝ) := by exact_mod_cast hnat
    rw [← hK0B2_eq]
    calc 1000 * (k : ℝ) ^ 2 * (K0 : ℝ) * (B : ℝ)
      _ = (1000 * (k : ℝ) ^ 2) * ((K0 : ℝ) * (B : ℝ)) := by ring
      _ ≤ (B : ℝ) * ((K0 : ℝ) * (B : ℝ)) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = (K0 : ℝ) * (B : ℝ) ^ 2 := by ring
  have herr2_ub : 200 * (k : ℝ) * (B : ℝ) ^ 2 ≤ (2 : ℝ) ^ (22 * k) := by
    have hnat : 200 * k ≤ K0 := by
      dsimp only [K0]
      calc 200 * k ≤ 1024 * k := by omega
        _ ≤ 2 ^ k := hpow_k
        _ ≤ 2 ^ (16 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : 200 * (k : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hnat
    rw [← hK0B2_eq]
    exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  have hlin_lb : -(500 * (k : ℝ) ^ 2 * (K0 : ℝ) * (B : ℝ)) ≤ L1_lin + L2_lin :=
    (abs_le.mp hLLin).1
  have hQ1' : 162 * (T_tup : ℝ) * (k : ℝ) ^ 2 * (B : ℝ) ^ 2 - 100 * (k : ℝ) * (B : ℝ) ^ 2 ≤ Q1 := by
    dsimp only [B]; linarith [hQ1]
  have hQ2' : 162 * (T_tup : ℝ) * (k : ℝ) ^ 2 * (B : ℝ) ^ 2 - 100 * (k : ℝ) * (B : ℝ) ^ 2 ≤ Q2 := by
    dsimp only [B]; linarith [hQ2]
  have hsum : 2 * (2 : ℝ) ^ (22 * k) ≤ (S1 - S0) + (S2 - S0) := by
    rw [hS1, hS2]; linarith
  by_cases h1 : (2 : ℝ) ^ (22 * k) ≤ S1 - S0
  · exact Or.inl h1
  · exact Or.inr (by linarith)

theorem case1_symmetric {k : ℕ} (hk : 20 ≤ k)
    (S_sym : Finset ℕ)
    (hS_sub : S_sym ⊆ Finset.Ico (2 ^ (16 * k) / 2) (2 ^ (16 * k)))
    (hS_card : 2 ^ (16 * k) ≤ S_sym.card * (168 * k))
    (hS_lo : ∀ r ∈ S_sym, r ∈ heavyBlocks k)
    (hS_hi : ∀ r ∈ S_sym, 2 * 2 ^ (16 * k) - 1 - r ∈ heavyBlocks k)
    (hE0 : ∀ m : ℕ, m ≤ 2 ^ (20 * k + 1) → |E0Fn m| ≤ ((2 ^ (20 * k + 1) : ℕ) : ℝ)) :
    let N : ℕ := 2 ^ (20 * k + 1)
    ∃ P Q : ℕ → Bool,
      ((∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), P n = true ↔ Nat.Prime n) ∧
       (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn P x - x| ≤ 100 * x ^ (1 / 5 : ℝ))) ∧
      ((∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), Q n = true ↔ Nat.Prime n) ∧
       (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn Q x - x| ≤ 100 * x ^ (1 / 5 : ℝ))) ∧
      (2 : ℝ) ^ (22 * k) ≤ SFn (LFn P) N - SFn (LFn Q) N := by
  intro N
  let K0 : ℕ := 2 ^ (16 * k)
  let L1 : ℕ := 2 ^ (4 * k)
  let B : ℕ := 2 ^ (3 * k)
  let Y0 : ℕ := 2 ^ (20 * k - 1)
  have hN_eq : N = 2 * K0 * L1 := by
    dsimp only [N, K0, L1]
    calc 2 ^ (20 * k + 1) = 2 ^ 1 * 2 ^ (16 * k) * 2 ^ (4 * k) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ = 2 * 2 ^ (16 * k) * 2 ^ (4 * k) := by norm_num
  have hK_div : K0 / 2 = 2 ^ (16 * k - 1) := by
    dsimp only [K0]
    conv_lhs => rw [show 16 * k = (16 * k - 1) + 1 by omega, pow_add, pow_one,
      Nat.mul_div_cancel _ (by norm_num)]
  have hK_even : 2 * (K0 / 2) = K0 := by
    rw [hK_div]; dsimp only [K0]
    calc 2 * 2 ^ (16 * k - 1) = 2 ^ 1 * 2 ^ (16 * k - 1) := by norm_num
      _ = 2 ^ (16 * k) := by rw [← pow_add]; congr 1; omega
  have hY0_eq : Y0 = (K0 / 2) * L1 := by
    dsimp only [Y0, L1]
    rw [hK_div, ← pow_add]; congr 1; omega
  have hL1_ge16 : 16 ≤ L1 := by
    dsimp only [L1]
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK_pos : 1 ≤ K0 / 2 := by
    rw [hK_div]; exact Nat.one_le_pow _ _ (by norm_num)
  have hpow_k : 1024 * k ≤ 2 ^ k := by
    have hind : ∀ m : ℕ, 20 ≤ m → 1024 * m ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ n _ ih =>
        calc 1024 * (n + 1) ≤ 2 * (1024 * n) := by omega
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (n + 1) := by ring
    exact hind k hk
  have hS_ge8 : 8 ≤ S_sym.card := by
    by_contra hlt
    have h1 : S_sym.card * (168 * k) < 8 * 2 ^ k := by nlinarith
    have h2 : 8 * 2 ^ k ≤ K0 := by
      dsimp only [K0]
      calc 8 * 2 ^ k = 2 ^ 3 * 2 ^ k := by norm_num
        _ = 2 ^ (3 + k) := (pow_add 2 3 k).symm
        _ ≤ 2 ^ (16 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hS_le_K0 : S_sym.card ≤ K0 := by
    calc S_sym.card ≤ (Finset.Ico (K0 / 2) K0).card := Finset.card_le_card hS_sub
      _ = K0 - K0 / 2 := Nat.card_Ico _ _
      _ ≤ K0 := Nat.sub_le _ _
  let T_tup : ℕ := S_sym.card / 4
  have hT_pos : 1 ≤ T_tup := by dsimp only [T_tup]; omega
  have h4T_le_K0 : 4 * T_tup ≤ K0 := by dsimp only [T_tup]; omega
  have hT_card : K0 ≤ T_tup * (1344 * k) := by
    have h1 : S_sym.card ≤ 8 * T_tup := by dsimp only [T_tup]; omega
    dsimp only [K0]
    calc 2 ^ (16 * k) ≤ S_sym.card * (168 * k) := hS_card
      _ ≤ (8 * T_tup) * (168 * k) := Nat.mul_le_mul_right _ h1
      _ = T_tup * (1344 * k) := by ring
  let emb := S_sym.orderEmbOfFin rfl
  let r1 : Fin T_tup → ℕ := fun t => emb ⟨4 * t.val, by dsimp only [T_tup] at t; omega⟩
  let r2 : Fin T_tup → ℕ := fun t => emb ⟨4 * t.val + 1, by dsimp only [T_tup] at t; omega⟩
  let r3 : Fin T_tup → ℕ := fun t => emb ⟨4 * t.val + 2, by dsimp only [T_tup] at t; omega⟩
  let r4 : Fin T_tup → ℕ := fun t => emb ⟨4 * t.val + 3, by dsimp only [T_tup] at t; omega⟩
  let r2' : Fin T_tup → ℕ := fun t => 2 * K0 - 1 - r2 t
  let r4' : Fin T_tup → ℕ := fun t => 2 * K0 - 1 - r4 t
  have hr_mem : ∀ t : Fin T_tup, r1 t ∈ S_sym ∧ r2 t ∈ S_sym ∧ r3 t ∈ S_sym ∧ r4 t ∈ S_sym :=
    fun _ => ⟨S_sym.orderEmbOfFin_mem rfl _, S_sym.orderEmbOfFin_mem rfl _,
      S_sym.orderEmbOfFin_mem rfl _, S_sym.orderEmbOfFin_mem rfl _⟩
  have hr_ord : ∀ t : Fin T_tup, K0 / 2 ≤ r1 t ∧ r1 t < r2 t ∧ r2 t < r3 t ∧
      r3 t < r4 t ∧ r4 t < K0 := by
    intro t
    have h1 := Finset.mem_Ico.mp (hS_sub (hr_mem t).1)
    have h4 := Finset.mem_Ico.mp (hS_sub (hr_mem t).2.2.2)
    refine ⟨h1.1, ?_, ?_, ?_, h4.2⟩
    · exact emb.strictMono (by simp [Fin.lt_def])
    · exact emb.strictMono (by simp [Fin.lt_def])
    · exact emb.strictMono (by simp [Fin.lt_def])
  have hr_step : ∀ s t : Fin T_tup, s < t → r4 s < r1 t := by
    intro s t hst
    exact emb.strictMono (by simp [Fin.lt_def]; omega)
  let blkOf : Fin 4 × Fin T_tup → ℕ := fun ⟨c, t⟩ =>
    if c.val = 0 then r1 t
    else if c.val = 1 then r3 t
    else if c.val = 2 then r4' t
    else r2' t
  have hblk_inj : Function.Injective blkOf := by
    rintro ⟨⟨c1, hc1⟩, t1⟩ ⟨⟨c2, hc2⟩, t2⟩ heq
    obtain ⟨_, h1b, h1c, h1d, h1e⟩ := hr_ord t1
    obtain ⟨_, h2b, h2c, h2d, h2e⟩ := hr_ord t2
    interval_cases c1 <;> interval_cases c2 <;>
      simp only [blkOf, r4', r2', ↓reduceIte, Nat.reduceEqDiff] at heq
    · have ht : t1 = t2 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · have := hr_step t1 t2 h; omega
        · have := hr_step t2 t1 h; omega
      subst ht; rfl
    · exfalso; rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · omega
    · omega
    · exfalso; rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · have ht : t1 = t2 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · have := hr_step t1 t2 h; omega
        · have := hr_step t2 t1 h; omega
      subst ht; rfl
    · omega
    · omega
    · omega
    · omega
    · have ht : t1 = t2 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · have := hr_step t1 t2 h; omega
        · have := hr_step t2 t1 h; omega
      subst ht; rfl
    · exfalso; rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · omega
    · omega
    · exfalso; rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · have ht : t1 = t2 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · have := hr_step t1 t2 h; omega
        · have := hr_step t2 t1 h; omega
      subst ht; rfl
  have hblk_disj : ∀ i j : Fin 4 × Fin T_tup, i ≠ j →
      Disjoint (blockFn L1 (blkOf i)) (blockFn L1 (blkOf j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (hblk_inj h)) with h | h
    · exact blockFn_disjoint_of_lt (by omega) h
    · exact (blockFn_disjoint_of_lt (by omega) h).symm
  have hblk_hb : ∀ idx : Fin 4 × Fin T_tup, blkOf idx ∈ heavyBlocks k := by
    rintro ⟨⟨c, hc⟩, t⟩
    interval_cases c <;> simp only [blkOf, r4', r2', ↓reduceIte, Nat.reduceEqDiff]
    · exact hS_lo _ (hr_mem t).1
    · exact hS_lo _ (hr_mem t).2.2.1
    · exact hS_hi _ (hr_mem t).2.2.2
    · exact hS_hi _ (hr_mem t).2.1
  have hblk_range : ∀ idx : Fin 4 × Fin T_tup,
      K0 / 2 ≤ blkOf idx ∧ blkOf idx < 3 * (K0 / 2) ∧
      B ≤ ((blockFn L1 (blkOf idx)).filter Nat.Prime).card := by
    intro idx
    have hmem := Finset.mem_filter.mp (hblk_hb idx)
    have hico := Finset.mem_Ico.mp hmem.1
    refine ⟨hico.1, hico.2, ?_⟩
    have h2 := hmem.2
    dsimp only [B, L1] at h2 ⊢
    omega
  have hbc : ∀ idx : Fin 4 × Fin T_tup,
      primesB k (blkOf idx) ⊆ blockFn L1 (blkOf idx) ∧
      compsB k (blkOf idx) ⊆ blockFn L1 (blkOf idx) ∧
      (primesB k (blkOf idx)).card = B ∧
      (compsB k (blkOf idx)).card = B ∧
      Disjoint (primesB k (blkOf idx)) (compsB k (blkOf idx)) ∧
      (∀ p ∈ primesB k (blkOf idx), Nat.Prime p) ∧
      (∀ c ∈ compsB k (blkOf idx), ¬ Nat.Prime c) := by
    intro idx
    obtain ⟨h1, _, h3⟩ := hblk_range idx
    exact primesB_compsB_props hk (by omega) h3
  -- Define P1 and P2 via Bool × Fin T_tup balanced intervals!
  let Idx : Finset (Bool × Fin T_tup) := Finset.univ
  let lo : Bool × Fin T_tup → ℕ := fun ⟨b, t⟩ =>
    if b then r4' t * L1 + 2 else r1 t * L1 + 2
  let hi : Bool × Fin T_tup → ℕ := fun ⟨b, t⟩ =>
    if b then (r2' t + 1) * L1 - 2 else (r3 t + 1) * L1 - 2
  let i0 : Fin T_tup → Fin 4 × Fin T_tup := fun t => (⟨0, by omega⟩, t)
  let i1 : Fin T_tup → Fin 4 × Fin T_tup := fun t => (⟨1, by omega⟩, t)
  let i2 : Fin T_tup → Fin 4 × Fin T_tup := fun t => (⟨2, by omega⟩, t)
  let i3 : Fin T_tup → Fin 4 × Fin T_tup := fun t => (⟨3, by omega⟩, t)
  have hi0_eq : ∀ t : Fin T_tup, blkOf (i0 t) = r1 t := fun _ => by simp [blkOf, i0]
  have hi1_eq : ∀ t : Fin T_tup, blkOf (i1 t) = r3 t := fun _ => by simp [blkOf, i1]
  have hi2_eq : ∀ t : Fin T_tup, blkOf (i2 t) = r4' t := fun _ => by simp [blkOf, i2]
  have hi3_eq : ∀ t : Fin T_tup, blkOf (i3 t) = r2' t := fun _ => by simp [blkOf, i3]
  have hbc0 : ∀ t : Fin T_tup,
      primesB k (r1 t) ⊆ blockFn L1 (r1 t) ∧ compsB k (r1 t) ⊆ blockFn L1 (r1 t) ∧
      (primesB k (r1 t)).card = B ∧ (compsB k (r1 t)).card = B := by
    intro t; have h := hbc (i0 t); rw [hi0_eq t] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hbc1 : ∀ t : Fin T_tup,
      primesB k (r3 t) ⊆ blockFn L1 (r3 t) ∧ compsB k (r3 t) ⊆ blockFn L1 (r3 t) ∧
      (primesB k (r3 t)).card = B ∧ (compsB k (r3 t)).card = B := by
    intro t; have h := hbc (i1 t); rw [hi1_eq t] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hbc2 : ∀ t : Fin T_tup,
      primesB k (r4' t) ⊆ blockFn L1 (r4' t) ∧ compsB k (r4' t) ⊆ blockFn L1 (r4' t) ∧
      (primesB k (r4' t)).card = B ∧ (compsB k (r4' t)).card = B := by
    intro t; have h := hbc (i2 t); rw [hi2_eq t] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hbc3 : ∀ t : Fin T_tup,
      primesB k (r2' t) ⊆ blockFn L1 (r2' t) ∧ compsB k (r2' t) ⊆ blockFn L1 (r2' t) ∧
      (primesB k (r2' t)).card = B ∧ (compsB k (r2' t)).card = B := by
    intro t; have h := hbc (i3 t); rw [hi3_eq t] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  let Add1_i : Bool × Fin T_tup → Finset ℕ := fun ⟨b, t⟩ =>
    if b then compsB k (r4' t) else compsB k (r3 t)
  let Rem1_i : Bool × Fin T_tup → Finset ℕ := fun ⟨b, t⟩ =>
    if b then primesB k (r2' t) else primesB k (r1 t)
  let Add2_i : Bool × Fin T_tup → Finset ℕ := fun ⟨b, t⟩ =>
    if b then compsB k (r2' t) else compsB k (r1 t)
  let Rem2_i : Bool × Fin T_tup → Finset ℕ := fun ⟨b, t⟩ =>
    if b then primesB k (r4' t) else primesB k (r3 t)
  let Add1 := Idx.biUnion Add1_i
  let Rem1 := Idx.biUnion Rem1_i
  let Add2 := Idx.biUnion Add2_i
  let Rem2 := Idx.biUnion Rem2_i
  let P1 := mkPerturb Add1 Rem1
  let P2 := mkPerturb Add2 Rem2
  have hY_lo : ∀ idx ∈ Idx, Y0 < lo idx := by
    rintro ⟨b, t⟩ _
    obtain ⟨h1, _, _, _, h5⟩ := hr_ord t
    rw [hY0_eq]
    cases b <;> dsimp only [lo] <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have := Nat.mul_le_mul_right L1 h1; omega
    · have hr4' : K0 / 2 ≤ r4' t := by dsimp only [r4']; omega
      have := Nat.mul_le_mul_right L1 hr4'; omega
  have hnonov : ∀ i ∈ Idx, ∀ j ∈ Idx, i ≠ j → hi i < lo j ∨ hi j < lo i := by
    rintro ⟨b1, t1⟩ _ ⟨b2, t2⟩ _ hij
    obtain ⟨_, h1b, h1c, h1d, h1e⟩ := hr_ord t1
    obtain ⟨_, h2b, h2c, h2d, h2e⟩ := hr_ord t2
    cases b1 <;> cases b2 <;> dsimp only [hi, lo] <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rcases lt_or_gt_of_ne (fun h => hij (congrArg _ h)) with hlt | hgt
      · left; exact mul_add_sub_two_lt_mul_add_two (by omega) (lt_trans h1d (hr_step t1 t2 hlt))
      · right; exact mul_add_sub_two_lt_mul_add_two (by omega) (lt_trans h2d (hr_step t2 t1 hgt))
    · left; exact mul_add_sub_two_lt_mul_add_two (by omega) (by dsimp only [r4']; omega)
    · right; exact mul_add_sub_two_lt_mul_add_two (by omega) (by dsimp only [r4']; omega)
    · rcases lt_or_gt_of_ne (fun h => hij (congrArg _ h)) with hlt | hgt
      · right
        have := hr_step t1 t2 hlt
        exact mul_add_sub_two_lt_mul_add_two (by omega) (by dsimp only [r2', r4']; omega)
      · left
        have := hr_step t2 t1 hgt
        exact mul_add_sub_two_lt_mul_add_two (by omega) (by dsimp only [r2', r4']; omega)
  have hblock_in_lohi_lo : ∀ t : Fin T_tup,
      blockFn L1 (r1 t) ⊆ Finset.Icc (lo (false, t)) (hi (false, t)) ∧
      blockFn L1 (r3 t) ⊆ Finset.Icc (lo (false, t)) (hi (false, t)) := by
    intro t
    obtain ⟨_, h2, h3, _, _⟩ := hr_ord t
    have hle1 : r1 t * L1 ≤ r3 t * L1 := Nat.mul_le_mul_right L1 (le_of_lt (lt_trans h2 h3))
    have hle2 : (r1 t + 1) * L1 ≤ (r3 t + 1) * L1 := Nat.mul_le_mul_right L1 (by omega)
    constructor <;> intro x hx <;> obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx <;>
      dsimp only [lo, hi] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hblock_in_lohi_hi : ∀ t : Fin T_tup,
      blockFn L1 (r4' t) ⊆ Finset.Icc (lo (true, t)) (hi (true, t)) ∧
      blockFn L1 (r2' t) ⊆ Finset.Icc (lo (true, t)) (hi (true, t)) := by
    intro t
    obtain ⟨_, _, h3, h4, h5⟩ := hr_ord t
    have hr : r4' t < r2' t := by dsimp only [r4', r2']; omega
    have hle1 : r4' t * L1 ≤ r2' t * L1 := Nat.mul_le_mul_right L1 hr.le
    have hle2 : (r4' t + 1) * L1 ≤ (r2' t + 1) * L1 := Nat.mul_le_mul_right L1 (by omega)
    constructor <;> intro x hx <;> obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx <;>
      dsimp only [lo, hi] <;> simp only [↓reduceIte] <;>
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hgood_P1 : (∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), P1 n = true ↔ Nat.Prime n) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn P1 x - x| ≤ 100 * x ^ (1 / 5 : ℝ)) := by
    refine good_of_balanced_intervals hk Idx lo hi Add1_i Rem1_i hY_lo ?_ ?_ ?_ ?_ ?_ hnonov ?_ ?_
    · rintro ⟨b, t⟩ _; cases b
      · exact (hbc (i1 t)).2.1.trans (hblock_in_lohi_lo t).2
      · exact (hbc (i2 t)).2.1.trans (hblock_in_lohi_hi t).1
    · rintro ⟨b, t⟩ _; cases b
      · exact (hbc (i0 t)).1.trans (hblock_in_lohi_lo t).1
      · exact (hbc (i3 t)).1.trans (hblock_in_lohi_hi t).2
    · rintro ⟨b, t⟩ _; cases b
      · exact (hbc (i1 t)).2.2.2.1
      · exact (hbc (i2 t)).2.2.2.1
    · rintro ⟨b, t⟩ _; cases b
      · exact (hbc (i0 t)).2.2.1
      · exact (hbc (i3 t)).2.2.1
    · rintro ⟨b, t⟩ _; cases b
      · exact Disjoint.mono (hbc (i1 t)).2.1 (hbc (i0 t)).1
          (hblk_disj (i1 t) (i0 t) (by simp [i1, i0]))
      · exact Disjoint.mono (hbc (i2 t)).2.1 (hbc (i3 t)).1
          (hblk_disj (i2 t) (i3 t) (by simp [i2, i3]))
    · rintro ⟨b, t⟩ _; cases b
      · exact (hbc (i1 t)).2.2.2.2.2.2
      · exact (hbc (i2 t)).2.2.2.2.2.2
    · rintro ⟨b, t⟩ _; cases b
      · exact (hbc (i0 t)).2.2.2.2.2.1
      · exact (hbc (i3 t)).2.2.2.2.2.1
  have hgood_P2 : (∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), P2 n = true ↔ Nat.Prime n) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn P2 x - x| ≤ 100 * x ^ (1 / 5 : ℝ)) := by
    refine good_of_balanced_intervals hk Idx lo hi Add2_i Rem2_i hY_lo ?_ ?_ ?_ ?_ ?_ hnonov ?_ ?_
    · rintro ⟨b, t⟩ _; cases b
      · exact (hbc (i0 t)).2.1.trans (hblock_in_lohi_lo t).1
      · exact (hbc (i3 t)).2.1.trans (hblock_in_lohi_hi t).2
    · rintro ⟨b, t⟩ _; cases b
      · exact (hbc (i1 t)).1.trans (hblock_in_lohi_lo t).2
      · exact (hbc (i2 t)).1.trans (hblock_in_lohi_hi t).1
    · rintro ⟨b, t⟩ _; cases b
      · exact (hbc (i0 t)).2.2.2.1
      · exact (hbc (i3 t)).2.2.2.1
    · rintro ⟨b, t⟩ _; cases b
      · exact (hbc (i1 t)).2.2.1
      · exact (hbc (i2 t)).2.2.1
    · rintro ⟨b, t⟩ _; cases b
      · exact Disjoint.mono (hbc (i0 t)).2.1 (hbc (i1 t)).1
          (hblk_disj (i0 t) (i1 t) (by simp [i0, i1]))
      · exact Disjoint.mono (hbc (i3 t)).2.1 (hbc (i2 t)).1
          (hblk_disj (i3 t) (i2 t) (by simp [i3, i2]))
    · rintro ⟨b, t⟩ _; cases b
      · exact (hbc (i0 t)).2.2.2.2.2.2
      · exact (hbc (i3 t)).2.2.2.2.2.2
    · rintro ⟨b, t⟩ _; cases b
      · exact (hbc (i1 t)).2.2.2.2.2.1
      · exact (hbc (i2 t)).2.2.2.2.2.1
  have hgood_P0 : (∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), P0 n = true ↔ Nat.Prime n) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn P0 x - x| ≤ 100 * x ^ (1 / 5 : ℝ)) :=
    good_AFn_of_perturbation hk (fun _ _ => rfl) (fun u => by simp [deltaFn])
  -- Disjointness & primality properties of Add1, Rem1, Add2, Rem2!
  have hAdd1_np : ∀ c ∈ Add1, ¬ Nat.Prime c := by
    intro c hc; obtain ⟨⟨b, t⟩, _, hci⟩ := Finset.mem_biUnion.mp hc
    cases b
    · exact (hbc (i1 t)).2.2.2.2.2.2 c hci
    · exact (hbc (i2 t)).2.2.2.2.2.2 c hci
  have hRem1_p : ∀ p ∈ Rem1, Nat.Prime p := by
    intro p hp; obtain ⟨⟨b, t⟩, _, hpi⟩ := Finset.mem_biUnion.mp hp
    cases b
    · exact (hbc (i0 t)).2.2.2.2.2.1 p hpi
    · exact (hbc (i3 t)).2.2.2.2.2.1 p hpi
  have hdisj_AR1 : Disjoint Add1 Rem1 :=
    Finset.disjoint_left.mpr fun x hxA hxR => hAdd1_np x hxA (hRem1_p x hxR)
  have hAdd2_np : ∀ c ∈ Add2, ¬ Nat.Prime c := by
    intro c hc; obtain ⟨⟨b, t⟩, _, hci⟩ := Finset.mem_biUnion.mp hc
    cases b
    · exact (hbc (i0 t)).2.2.2.2.2.2 c hci
    · exact (hbc (i3 t)).2.2.2.2.2.2 c hci
  have hRem2_p : ∀ p ∈ Rem2, Nat.Prime p := by
    intro p hp; obtain ⟨⟨b, t⟩, _, hpi⟩ := Finset.mem_biUnion.mp hp
    cases b
    · exact (hbc (i1 t)).2.2.2.2.2.1 p hpi
    · exact (hbc (i2 t)).2.2.2.2.2.1 p hpi
  have hdisj_AR2 : Disjoint Add2 Rem2 :=
    Finset.disjoint_left.mpr fun x hxA hxR => hAdd2_np x hxA (hRem2_p x hxR)
  -- Helper: membership of x ∈ blockFn L1 (blkOf idx) in Add1, Rem1, Add2, Rem2!
  have hmem_in_block : ∀ (idx : Fin 4 × Fin T_tup) (x : ℕ), x ∈ blockFn L1 (blkOf idx) →
      ∀ idx' : Fin 4 × Fin T_tup, (x ∈ primesB k (blkOf idx') ∨ x ∈ compsB k (blkOf idx')) →
        idx' = idx := by
    intro idx x hx idx' hmem'
    by_contra hne
    have hdisj := hblk_disj idx' idx hne
    have hx' : x ∈ blockFn L1 (blkOf idx') := by
      rcases hmem' with hp | hc
      · exact (hbc idx').1 hp
      · exact (hbc idx').2.1 hc
    exact Finset.disjoint_left.mp hdisj hx' hx
  -- Exact block sums for wFn P1!
  have hbs1_0 : ∀ t : Fin T_tup, ∑ a ∈ blockFn L1 (r1 t), wFn P1 a =
      - ∑ p ∈ primesB k (r1 t), Real.log (p : ℝ) := by
    intro t
    refine sum_wFn_neg_block hdisj_AR1 hAdd1_np hRem1_p (hbc (i0 t)).1 ?_ ?_
    · intro x hx hmem
      obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
      cases b
      · have := hmem_in_block (i0 t) x hx (i1 u) (Or.inr hxi); simp [i0, i1] at this
      · have := hmem_in_block (i0 t) x hx (i2 u) (Or.inr hxi); simp [i0, i2] at this
    · intro x hx; constructor
      · intro hmem
        obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
        cases b
        · have heq := hmem_in_block (i0 t) x hx (i0 u) (Or.inl hxi)
          have hu : u = t := by simpa [i0] using heq
          subst hu; exact hxi
        · have := hmem_in_block (i0 t) x hx (i3 u) (Or.inl hxi); simp [i0, i3] at this
      · intro hxS; exact Finset.mem_biUnion.mpr ⟨(false, t), Finset.mem_univ _, hxS⟩
  have hbs1_1 : ∀ t : Fin T_tup, ∑ a ∈ blockFn L1 (r3 t), wFn P1 a =
      ∑ c ∈ compsB k (r3 t), Real.log (c : ℝ) := by
    intro t
    refine sum_wFn_pos_block hdisj_AR1 hAdd1_np hRem1_p (hbc (i1 t)).2.1 ?_ ?_
    · intro x hx; constructor
      · intro hmem
        obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
        cases b
        · have heq := hmem_in_block (i1 t) x hx (i1 u) (Or.inr hxi)
          have hu : u = t := by simpa [i1] using heq
          subst hu; exact hxi
        · have := hmem_in_block (i1 t) x hx (i2 u) (Or.inr hxi); simp [i1, i2] at this
      · intro hxS; exact Finset.mem_biUnion.mpr ⟨(false, t), Finset.mem_univ _, hxS⟩
    · intro x hx hmem
      obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
      cases b
      · have := hmem_in_block (i1 t) x hx (i0 u) (Or.inl hxi); simp [i1, i0] at this
      · have := hmem_in_block (i1 t) x hx (i3 u) (Or.inl hxi); simp [i1, i3] at this
  have hbs1_2 : ∀ t : Fin T_tup, ∑ a ∈ blockFn L1 (r4' t), wFn P1 a =
      ∑ c ∈ compsB k (r4' t), Real.log (c : ℝ) := by
    intro t
    refine sum_wFn_pos_block hdisj_AR1 hAdd1_np hRem1_p (hbc (i2 t)).2.1 ?_ ?_
    · intro x hx; constructor
      · intro hmem
        obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
        cases b
        · have := hmem_in_block (i2 t) x hx (i1 u) (Or.inr hxi); simp [i2, i1] at this
        · have heq := hmem_in_block (i2 t) x hx (i2 u) (Or.inr hxi)
          have hu : u = t := by simpa [i2] using heq
          subst hu; exact hxi
      · intro hxS; exact Finset.mem_biUnion.mpr ⟨(true, t), Finset.mem_univ _, hxS⟩
    · intro x hx hmem
      obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
      cases b
      · have := hmem_in_block (i2 t) x hx (i0 u) (Or.inl hxi); simp [i2, i0] at this
      · have := hmem_in_block (i2 t) x hx (i3 u) (Or.inl hxi); simp [i2, i3] at this
  have hbs1_3 : ∀ t : Fin T_tup, ∑ a ∈ blockFn L1 (r2' t), wFn P1 a =
      - ∑ p ∈ primesB k (r2' t), Real.log (p : ℝ) := by
    intro t
    refine sum_wFn_neg_block hdisj_AR1 hAdd1_np hRem1_p (hbc (i3 t)).1 ?_ ?_
    · intro x hx hmem
      obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
      cases b
      · have := hmem_in_block (i3 t) x hx (i1 u) (Or.inr hxi); simp [i3, i1] at this
      · have := hmem_in_block (i3 t) x hx (i2 u) (Or.inr hxi); simp [i3, i2] at this
    · intro x hx; constructor
      · intro hmem
        obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
        cases b
        · have := hmem_in_block (i3 t) x hx (i0 u) (Or.inl hxi); simp [i3, i0] at this
        · have heq := hmem_in_block (i3 t) x hx (i3 u) (Or.inl hxi)
          have hu : u = t := by simpa [i3] using heq
          subst hu; exact hxi
      · intro hxS; exact Finset.mem_biUnion.mpr ⟨(true, t), Finset.mem_univ _, hxS⟩
  -- Exact block sums for wFn P2!
  have hbs2_0 : ∀ t : Fin T_tup, ∑ a ∈ blockFn L1 (r1 t), wFn P2 a =
      ∑ c ∈ compsB k (r1 t), Real.log (c : ℝ) := by
    intro t
    refine sum_wFn_pos_block hdisj_AR2 hAdd2_np hRem2_p (hbc (i0 t)).2.1 ?_ ?_
    · intro x hx; constructor
      · intro hmem
        obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
        cases b
        · have heq := hmem_in_block (i0 t) x hx (i0 u) (Or.inr hxi)
          have hu : u = t := by simpa [i0] using heq
          subst hu; exact hxi
        · have := hmem_in_block (i0 t) x hx (i3 u) (Or.inr hxi); simp [i0, i3] at this
      · intro hxS; exact Finset.mem_biUnion.mpr ⟨(false, t), Finset.mem_univ _, hxS⟩
    · intro x hx hmem
      obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
      cases b
      · have := hmem_in_block (i0 t) x hx (i1 u) (Or.inl hxi); simp [i0, i1] at this
      · have := hmem_in_block (i0 t) x hx (i2 u) (Or.inl hxi); simp [i0, i2] at this
  have hbs2_1 : ∀ t : Fin T_tup, ∑ a ∈ blockFn L1 (r3 t), wFn P2 a =
      - ∑ p ∈ primesB k (r3 t), Real.log (p : ℝ) := by
    intro t
    refine sum_wFn_neg_block hdisj_AR2 hAdd2_np hRem2_p (hbc (i1 t)).1 ?_ ?_
    · intro x hx hmem
      obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
      cases b
      · have := hmem_in_block (i1 t) x hx (i0 u) (Or.inr hxi); simp [i1, i0] at this
      · have := hmem_in_block (i1 t) x hx (i3 u) (Or.inr hxi); simp [i1, i3] at this
    · intro x hx; constructor
      · intro hmem
        obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
        cases b
        · have heq := hmem_in_block (i1 t) x hx (i1 u) (Or.inl hxi)
          have hu : u = t := by simpa [i1] using heq
          subst hu; exact hxi
        · have := hmem_in_block (i1 t) x hx (i2 u) (Or.inl hxi); simp [i1, i2] at this
      · intro hxS; exact Finset.mem_biUnion.mpr ⟨(false, t), Finset.mem_univ _, hxS⟩
  have hbs2_2 : ∀ t : Fin T_tup, ∑ a ∈ blockFn L1 (r4' t), wFn P2 a =
      - ∑ p ∈ primesB k (r4' t), Real.log (p : ℝ) := by
    intro t
    refine sum_wFn_neg_block hdisj_AR2 hAdd2_np hRem2_p (hbc (i2 t)).1 ?_ ?_
    · intro x hx hmem
      obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
      cases b
      · have := hmem_in_block (i2 t) x hx (i0 u) (Or.inr hxi); simp [i2, i0] at this
      · have := hmem_in_block (i2 t) x hx (i3 u) (Or.inr hxi); simp [i2, i3] at this
    · intro x hx; constructor
      · intro hmem
        obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
        cases b
        · have := hmem_in_block (i2 t) x hx (i1 u) (Or.inl hxi); simp [i2, i1] at this
        · have heq := hmem_in_block (i2 t) x hx (i2 u) (Or.inl hxi)
          have hu : u = t := by simpa [i2] using heq
          subst hu; exact hxi
      · intro hxS; exact Finset.mem_biUnion.mpr ⟨(true, t), Finset.mem_univ _, hxS⟩
  have hbs2_3 : ∀ t : Fin T_tup, ∑ a ∈ blockFn L1 (r2' t), wFn P2 a =
      ∑ c ∈ compsB k (r2' t), Real.log (c : ℝ) := by
    intro t
    refine sum_wFn_pos_block hdisj_AR2 hAdd2_np hRem2_p (hbc (i3 t)).2.1 ?_ ?_
    · intro x hx; constructor
      · intro hmem
        obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
        cases b
        · have := hmem_in_block (i3 t) x hx (i0 u) (Or.inr hxi); simp [i3, i0] at this
        · have heq := hmem_in_block (i3 t) x hx (i3 u) (Or.inr hxi)
          have hu : u = t := by simpa [i3] using heq
          subst hu; exact hxi
      · intro hxS; exact Finset.mem_biUnion.mpr ⟨(true, t), Finset.mem_univ _, hxS⟩
    · intro x hx hmem
      obtain ⟨⟨b, u⟩, _, hxi⟩ := Finset.mem_biUnion.mp hmem
      cases b
      · have := hmem_in_block (i3 t) x hx (i1 u) (Or.inl hxi); simp [i3, i1] at this
      · have := hmem_in_block (i3 t) x hx (i2 u) (Or.inl hxi); simp [i3, i2] at this
  -- Telescoping interval length sums on lower and upper sides!
  have hlen_lo : (∑ t : Fin T_tup, (r3 t + 1 - r1 t)) ≤ K0 := by
    refine (sum_disjoint_Ico_lengths_le r1 r3 ?_ ?_).trans (Nat.sub_le K0 (K0 / 2))
    · intro t; obtain ⟨h1, h2, h3, h4, h5⟩ := hr_ord t; exact ⟨h1, by omega, by omega⟩
    · intro s t hst; rw [Finset.disjoint_left]; intro x hxs hxt
      obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hxs
      obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp hxt
      obtain ⟨_, _, _, hd_s, _⟩ := hr_ord s
      obtain ⟨_, _, _, hd_t, _⟩ := hr_ord t
      rcases lt_or_gt_of_ne hst with h | h
      · have := hr_step s t h; omega
      · have := hr_step t s h; omega
  have hlen_hi : (∑ t : Fin T_tup, (r2' t + 1 - r4' t)) ≤ K0 := by
    refine (sum_disjoint_Ico_lengths_le r4' r2' (lo_b := K0) (hi_b := 2 * K0 - K0 / 2) ?_ ?_).trans
      (by omega)
    · intro t; obtain ⟨h1, h2, h3, h4, h5⟩ := hr_ord t
      dsimp only [r4', r2']; exact ⟨by omega, by omega, by omega⟩
    · intro s t hst; rw [Finset.disjoint_left]; intro x hxs hxt
      obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hxs
      obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp hxt
      obtain ⟨_, hb_s, hc_s, hd_s, he_s⟩ := hr_ord s
      obtain ⟨_, hb_t, hc_t, hd_t, he_t⟩ := hr_ord t
      dsimp only [r4', r2'] at hs1 hs2 ht1 ht2
      rcases lt_or_gt_of_ne hst with h | h
      · have := hr_step s t h; omega
      · have := hr_step t s h; omega
  -- Log bounds: 9 * k ≤ log Y0 and log N ≤ 21 * k!
  have hlog_Y0_ge : 9 * (k : ℝ) ≤ Real.log (Y0 : ℝ) := by
    dsimp only [Y0]
    push_cast; rw [Real.log_pow]
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h19 : (18 * (k : ℝ)) ≤ ((20 * k - 1 : ℕ) : ℝ) := by
      have : 18 * k ≤ 20 * k - 1 := by omega
      exact_mod_cast this
    nlinarith
  have hlog_N_le : Real.log (N : ℝ) ≤ 21 * (k : ℝ) := by
    dsimp only [N]
    push_cast; rw [Real.log_pow]
    have hl2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    push_cast; nlinarith
  have hlog_r_ge : ∀ idx : Fin 4 × Fin T_tup,
      9 * (k : ℝ) ≤ Real.log ((blkOf idx * L1 : ℕ) : ℝ) := by
    intro idx
    obtain ⟨h1, _, _⟩ := hblk_range idx
    have hY_pos : (0 : ℝ) < (Y0 : ℝ) := by positivity
    have hle : (Y0 : ℝ) ≤ ((blkOf idx * L1 : ℕ) : ℝ) := by
      rw [hY0_eq]; exact_mod_cast Nat.mul_le_mul_right L1 h1
    exact hlog_Y0_ge.trans (Real.log_le_log hY_pos hle)
  have hlog_r1_le : ∀ t : Fin T_tup,
      Real.log (((r1 t + 1) * L1 : ℕ) : ℝ) ≤ 21 * (k : ℝ) := by
    intro t
    obtain ⟨h1, _, _, _, h5⟩ := hr_ord t
    have hpos : (0 : ℝ) < (((r1 t + 1) * L1 : ℕ) : ℝ) := by
      have : 0 < (r1 t + 1) * L1 := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hle : (((r1 t + 1) * L1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [hN_eq]; exact_mod_cast Nat.mul_le_mul_right L1 (by omega : r1 t + 1 ≤ 2 * K0)
    exact (Real.log_le_log hpos hle).trans hlog_N_le
  -- Apply QQuad_four_tuple_lb to wFn P1!
  have hQ_P1 : 2 * (T_tup : ℝ) * ((B : ℝ) * (9 * (k : ℝ))) ^ 2 - 100 * (k : ℝ) * (B : ℝ) ^ 2 ≤
      QQuad (wFn P1) N := by
    refine QQuad_four_tuple_lb hN_eq hL1_ge16 hk r1 r2 r3 r4 hr_ord hr_step (wFn P1)
      ?_ ?_ ?_ ?_ ?_
    · intro n hwn
      have hmem : n ∈ Add1 ∨ n ∈ Rem1 := by
        by_contra hnot
        have hnA : n ∉ Add1 := fun h => hnot (Or.inl h)
        have hnR : n ∉ Rem1 := fun h => hnot (Or.inr h)
        apply hwn; unfold wFn P1
        rw [deltaFn_mkPerturb hdisj_AR1 hAdd1_np hRem1_p]
        simp only [hnA, hnR, ↓reduceIte]; ring
      rcases hmem with hA | hR
      · obtain ⟨⟨b, t⟩, _, hni⟩ := Finset.mem_biUnion.mp hA
        cases b
        · exact ⟨t, Or.inr (Or.inl ((hbc1 t).2.1 hni))⟩
        · exact ⟨t, Or.inr (Or.inr (Or.inl ((hbc2 t).2.1 hni)))⟩
      · obtain ⟨⟨b, t⟩, _, hni⟩ := Finset.mem_biUnion.mp hR
        cases b
        · exact ⟨t, Or.inl ((hbc0 t).1 hni)⟩
        · exact ⟨t, Or.inr (Or.inr (Or.inr ((hbc3 t).1 hni)))⟩
    · have hterm : ∀ t : Fin T_tup,
          |(∑ a ∈ blockFn L1 (r1 t), wFn P1 a) + (∑ a ∈ blockFn L1 (r3 t), wFn P1 a)| ≤
            (2 * (B : ℝ) / (K0 : ℝ)) * ((r3 t + 1 - r1 t : ℕ) : ℝ) := by
        intro t; obtain ⟨h1, h2, h3, _, _⟩ := hr_ord t
        obtain ⟨hb0a, hb0b⟩ := block_log_sum_bounds (by omega) (by omega)
          (hbc0 t).1 (hbc0 t).2.2.1
        obtain ⟨hb1a, hb1b⟩ := block_log_sum_bounds (by omega) (by omega)
          (hbc1 t).2.1 (hbc1 t).2.2.2
        refine paired_block_sum_abs_le L1 B hK_pos hK_even (by omega) h1
          (le_of_lt (lt_trans h2 h3)) (Or.inr ?_)
        rw [hbs1_0 t, hbs1_1 t]
        exact ⟨by linarith, by linarith, hb1a, hb1b⟩
      have hK0_pos : (0 : ℝ) < (K0 : ℝ) := by positivity
      calc (∑ t : Fin T_tup, |(∑ a ∈ blockFn L1 (r1 t), wFn P1 a) +
              (∑ a ∈ blockFn L1 (r3 t), wFn P1 a)|)
        _ ≤ ∑ t : Fin T_tup, (2 * (B : ℝ) / (K0 : ℝ)) * ((r3 t + 1 - r1 t : ℕ) : ℝ) :=
            Finset.sum_le_sum fun t _ => hterm t
        _ = (2 * (B : ℝ) / (K0 : ℝ)) * ((∑ t : Fin T_tup, (r3 t + 1 - r1 t) : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
        _ ≤ (2 * (B : ℝ) / (K0 : ℝ)) * (K0 : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hlen_lo) (by positivity)
        _ = 2 * (B : ℝ) := div_mul_cancel₀ _ hK0_pos.ne'
    · have hterm : ∀ t : Fin T_tup,
          |(∑ a ∈ blockFn L1 (r4' t), wFn P1 a) + (∑ a ∈ blockFn L1 (r2' t), wFn P1 a)| ≤
            (2 * (B : ℝ) / (K0 : ℝ)) * ((r2' t + 1 - r4' t : ℕ) : ℝ) := by
        intro t; obtain ⟨h1, h2, h3, h4, h5⟩ := hr_ord t
        have hr4_lo : K0 / 2 ≤ r4' t := by dsimp only [r4']; omega
        have hr42 : r4' t ≤ r2' t := by dsimp only [r4', r2']; omega
        obtain ⟨hb2a, hb2b⟩ := block_log_sum_bounds (by omega) (by omega)
          (hbc2 t).2.1 (hbc2 t).2.2.2
        obtain ⟨hb3a, hb3b⟩ := block_log_sum_bounds (by omega) (by omega)
          (hbc3 t).1 (hbc3 t).2.2.1
        refine paired_block_sum_abs_le L1 B hK_pos hK_even (by omega) hr4_lo hr42 (Or.inl ?_)
        rw [hbs1_2 t, hbs1_3 t]
        exact ⟨hb2a, hb2b, by linarith, by linarith⟩
      have hK0_pos : (0 : ℝ) < (K0 : ℝ) := by positivity
      calc (∑ t : Fin T_tup, |(∑ a ∈ blockFn L1 (r4' t), wFn P1 a) +
              (∑ a ∈ blockFn L1 (r2' t), wFn P1 a)|)
        _ ≤ ∑ t : Fin T_tup, (2 * (B : ℝ) / (K0 : ℝ)) * ((r2' t + 1 - r4' t : ℕ) : ℝ) :=
            Finset.sum_le_sum fun t _ => hterm t
        _ = (2 * (B : ℝ) / (K0 : ℝ)) * ((∑ t : Fin T_tup, (r2' t + 1 - r4' t) : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
        _ ≤ (2 * (B : ℝ) / (K0 : ℝ)) * (K0 : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hlen_hi) (by positivity)
        _ = 2 * (B : ℝ) := div_mul_cancel₀ _ hK0_pos.ne'
    · intro t
      obtain ⟨h1, _, _, _, _⟩ := hr_ord t
      obtain ⟨hb0a, hb0b⟩ := block_log_sum_bounds (by omega) (by omega)
        (hbc0 t).1 (hbc0 t).2.2.1
      have hnn : 0 ≤ (B : ℝ) * Real.log ((r1 t * L1 : ℕ) : ℝ) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by
          have : 1 ≤ r1 t * L1 := Nat.mul_pos (by omega) (by omega); exact_mod_cast this))
      have hub : (B : ℝ) * Real.log (((r1 t + 1) * L1 : ℕ) : ℝ) ≤ (B : ℝ) * (21 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (hlog_r1_le t) (by positivity)
      rw [hbs1_0 t, abs_neg, abs_of_nonneg (hnn.trans hb0a)]
      exact hb0b.trans hub
    · intro t
      obtain ⟨h1, h2, h3, h4, h5⟩ := hr_ord t
      have hr4_pos : 1 ≤ r4' t := by dsimp only [r4']; omega
      obtain ⟨hb1a, _⟩ := block_log_sum_bounds (by omega) (by omega)
        (hbc1 t).2.1 (hbc1 t).2.2.2
      obtain ⟨hb2a, _⟩ := block_log_sum_bounds hr4_pos (by omega)
        (hbc2 t).2.1 (hbc2 t).2.2.2
      have hlr1 := hlog_r_ge (i1 t); rw [hi1_eq t] at hlr1
      have hlr2 := hlog_r_ge (i2 t); rw [hi2_eq t] at hlr2
      have hl1 : (B : ℝ) * (9 * (k : ℝ)) ≤ ∑ a ∈ blockFn L1 (r3 t), wFn P1 a := by
        rw [hbs1_1 t]
        exact (mul_le_mul_of_nonneg_left hlr1 (by positivity)).trans hb1a
      have hl2 : (B : ℝ) * (9 * (k : ℝ)) ≤ ∑ a ∈ blockFn L1 (r4' t), wFn P1 a := by
        rw [hbs1_2 t]
        exact (mul_le_mul_of_nonneg_left hlr2 (by positivity)).trans hb2a
      rw [sq]
      exact mul_le_mul hl1 hl2 (by positivity) (le_trans (by positivity) hl1)
  -- Apply QQuad_four_tuple_lb to wFn P2!
  have hQ_P2 : 2 * (T_tup : ℝ) * ((B : ℝ) * (9 * (k : ℝ))) ^ 2 - 100 * (k : ℝ) * (B : ℝ) ^ 2 ≤
      QQuad (wFn P2) N := by
    refine QQuad_four_tuple_lb hN_eq hL1_ge16 hk r1 r2 r3 r4 hr_ord hr_step (wFn P2)
      ?_ ?_ ?_ ?_ ?_
    · intro n hwn
      have hmem : n ∈ Add2 ∨ n ∈ Rem2 := by
        by_contra hnot
        have hnA : n ∉ Add2 := fun h => hnot (Or.inl h)
        have hnR : n ∉ Rem2 := fun h => hnot (Or.inr h)
        apply hwn; unfold wFn P2
        rw [deltaFn_mkPerturb hdisj_AR2 hAdd2_np hRem2_p]
        simp only [hnA, hnR, ↓reduceIte]; ring
      rcases hmem with hA | hR
      · obtain ⟨⟨b, t⟩, _, hni⟩ := Finset.mem_biUnion.mp hA
        cases b
        · exact ⟨t, Or.inl ((hbc0 t).2.1 hni)⟩
        · exact ⟨t, Or.inr (Or.inr (Or.inr ((hbc3 t).2.1 hni)))⟩
      · obtain ⟨⟨b, t⟩, _, hni⟩ := Finset.mem_biUnion.mp hR
        cases b
        · exact ⟨t, Or.inr (Or.inl ((hbc1 t).1 hni))⟩
        · exact ⟨t, Or.inr (Or.inr (Or.inl ((hbc2 t).1 hni)))⟩
    · have hterm : ∀ t : Fin T_tup,
          |(∑ a ∈ blockFn L1 (r1 t), wFn P2 a) + (∑ a ∈ blockFn L1 (r3 t), wFn P2 a)| ≤
            (2 * (B : ℝ) / (K0 : ℝ)) * ((r3 t + 1 - r1 t : ℕ) : ℝ) := by
        intro t; obtain ⟨h1, h2, h3, _, _⟩ := hr_ord t
        obtain ⟨hb0a, hb0b⟩ := block_log_sum_bounds (by omega) (by omega)
          (hbc0 t).2.1 (hbc0 t).2.2.2
        obtain ⟨hb1a, hb1b⟩ := block_log_sum_bounds (by omega) (by omega)
          (hbc1 t).1 (hbc1 t).2.2.1
        refine paired_block_sum_abs_le L1 B hK_pos hK_even (by omega) h1
          (le_of_lt (lt_trans h2 h3)) (Or.inl ?_)
        rw [hbs2_0 t, hbs2_1 t]
        exact ⟨hb0a, hb0b, by linarith, by linarith⟩
      have hK0_pos : (0 : ℝ) < (K0 : ℝ) := by positivity
      calc (∑ t : Fin T_tup, |(∑ a ∈ blockFn L1 (r1 t), wFn P2 a) +
              (∑ a ∈ blockFn L1 (r3 t), wFn P2 a)|)
        _ ≤ ∑ t : Fin T_tup, (2 * (B : ℝ) / (K0 : ℝ)) * ((r3 t + 1 - r1 t : ℕ) : ℝ) :=
            Finset.sum_le_sum fun t _ => hterm t
        _ = (2 * (B : ℝ) / (K0 : ℝ)) * ((∑ t : Fin T_tup, (r3 t + 1 - r1 t) : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
        _ ≤ (2 * (B : ℝ) / (K0 : ℝ)) * (K0 : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hlen_lo) (by positivity)
        _ = 2 * (B : ℝ) := div_mul_cancel₀ _ hK0_pos.ne'
    · have hterm : ∀ t : Fin T_tup,
          |(∑ a ∈ blockFn L1 (r4' t), wFn P2 a) + (∑ a ∈ blockFn L1 (r2' t), wFn P2 a)| ≤
            (2 * (B : ℝ) / (K0 : ℝ)) * ((r2' t + 1 - r4' t : ℕ) : ℝ) := by
        intro t; obtain ⟨h1, h2, h3, h4, h5⟩ := hr_ord t
        have hr4_lo : K0 / 2 ≤ r4' t := by dsimp only [r4']; omega
        have hr42 : r4' t ≤ r2' t := by dsimp only [r4', r2']; omega
        obtain ⟨hb2a, hb2b⟩ := block_log_sum_bounds (by omega) (by omega)
          (hbc2 t).1 (hbc2 t).2.2.1
        obtain ⟨hb3a, hb3b⟩ := block_log_sum_bounds (by omega) (by omega)
          (hbc3 t).2.1 (hbc3 t).2.2.2
        refine paired_block_sum_abs_le L1 B hK_pos hK_even (by omega) hr4_lo hr42 (Or.inr ?_)
        rw [hbs2_2 t, hbs2_3 t]
        exact ⟨by linarith, by linarith, hb3a, hb3b⟩
      have hK0_pos : (0 : ℝ) < (K0 : ℝ) := by positivity
      calc (∑ t : Fin T_tup, |(∑ a ∈ blockFn L1 (r4' t), wFn P2 a) +
              (∑ a ∈ blockFn L1 (r2' t), wFn P2 a)|)
        _ ≤ ∑ t : Fin T_tup, (2 * (B : ℝ) / (K0 : ℝ)) * ((r2' t + 1 - r4' t : ℕ) : ℝ) :=
            Finset.sum_le_sum fun t _ => hterm t
        _ = (2 * (B : ℝ) / (K0 : ℝ)) * ((∑ t : Fin T_tup, (r2' t + 1 - r4' t) : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
        _ ≤ (2 * (B : ℝ) / (K0 : ℝ)) * (K0 : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hlen_hi) (by positivity)
        _ = 2 * (B : ℝ) := div_mul_cancel₀ _ hK0_pos.ne'
    · intro t
      obtain ⟨h1, _, _, _, _⟩ := hr_ord t
      obtain ⟨hb0a, hb0b⟩ := block_log_sum_bounds (by omega) (by omega)
        (hbc0 t).2.1 (hbc0 t).2.2.2
      have hnn : 0 ≤ (B : ℝ) * Real.log ((r1 t * L1 : ℕ) : ℝ) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by
          have : 1 ≤ r1 t * L1 := Nat.mul_pos (by omega) (by omega); exact_mod_cast this))
      have hub : (B : ℝ) * Real.log (((r1 t + 1) * L1 : ℕ) : ℝ) ≤ (B : ℝ) * (21 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (hlog_r1_le t) (by positivity)
      rw [hbs2_0 t, abs_of_nonneg (hnn.trans hb0a)]
      exact hb0b.trans hub
    · intro t
      obtain ⟨h1, h2, h3, h4, h5⟩ := hr_ord t
      have hr4_pos : 1 ≤ r4' t := by dsimp only [r4']; omega
      obtain ⟨hb1a, _⟩ := block_log_sum_bounds (by omega) (by omega)
        (hbc1 t).1 (hbc1 t).2.2.1
      obtain ⟨hb2a, _⟩ := block_log_sum_bounds hr4_pos (by omega)
        (hbc2 t).1 (hbc2 t).2.2.1
      have hlr1 := hlog_r_ge (i1 t); rw [hi1_eq t] at hlr1
      have hlr2 := hlog_r_ge (i2 t); rw [hi2_eq t] at hlr2
      have hl1 : (B : ℝ) * (9 * (k : ℝ)) ≤ -(∑ a ∈ blockFn L1 (r3 t), wFn P2 a) := by
        rw [hbs2_1 t, neg_neg]
        exact (mul_le_mul_of_nonneg_left hlr1 (by positivity)).trans hb1a
      have hl2 : (B : ℝ) * (9 * (k : ℝ)) ≤ -(∑ a ∈ blockFn L1 (r4' t), wFn P2 a) := by
        rw [hbs2_2 t, neg_neg]
        exact (mul_le_mul_of_nonneg_left hlr2 (by positivity)).trans hb2a
      have hprod := mul_le_mul hl1 hl2 (by positivity) (le_trans (by positivity) hl1)
      linarith
  -- Linear cancellation: |LLin (wFn P1) N + LLin (wFn P2) N| ≤ 500 * k^2 * K0 * B!
  have hsub_N : ∀ idx : Fin 4 × Fin T_tup, blockFn L1 (blkOf idx) ⊆ Finset.Icc 1 N := by
    intro idx x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
    obtain ⟨_, hr_hi, _⟩ := hblk_range idx
    have hle : (blkOf idx + 1) * L1 ≤ 2 * K0 * L1 :=
      Nat.mul_le_mul_right L1 (by omega : blkOf idx + 1 ≤ 2 * K0)
    rw [hN_eq]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hAdd1_N : Add1 ⊆ Finset.Icc 1 N := by
    intro x hx; obtain ⟨⟨b, t⟩, _, hxi⟩ := Finset.mem_biUnion.mp hx
    cases b
    · exact hsub_N (i1 t) ((hbc (i1 t)).2.1 hxi)
    · exact hsub_N (i2 t) ((hbc (i2 t)).2.1 hxi)
  have hRem1_N : Rem1 ⊆ Finset.Icc 1 N := by
    intro x hx; obtain ⟨⟨b, t⟩, _, hxi⟩ := Finset.mem_biUnion.mp hx
    cases b
    · exact hsub_N (i0 t) ((hbc (i0 t)).1 hxi)
    · exact hsub_N (i3 t) ((hbc (i3 t)).1 hxi)
  have hAdd2_N : Add2 ⊆ Finset.Icc 1 N := by
    intro x hx; obtain ⟨⟨b, t⟩, _, hxi⟩ := Finset.mem_biUnion.mp hx
    cases b
    · exact hsub_N (i0 t) ((hbc (i0 t)).2.1 hxi)
    · exact hsub_N (i3 t) ((hbc (i3 t)).2.1 hxi)
  have hRem2_N : Rem2 ⊆ Finset.Icc 1 N := by
    intro x hx; obtain ⟨⟨b, t⟩, _, hxi⟩ := Finset.mem_biUnion.mp hx
    cases b
    · exact hsub_N (i1 t) ((hbc (i1 t)).1 hxi)
    · exact hsub_N (i2 t) ((hbc (i2 t)).1 hxi)
  have hLLin_sum : |LLin (wFn P1) N + LLin (wFn P2) N| ≤
      500 * (k : ℝ) ^ 2 * (K0 : ℝ) * (B : ℝ) := by
    let f : ℕ → ℝ := fun n => Real.log (n : ℝ) * E0Fn (N - n)
    have hL1 : LLin (wFn P1) N = (∑ c ∈ Add1, f c) - (∑ p ∈ Rem1, f p) :=
      wFn_mkPerturb_mul_sum hdisj_AR1 hAdd1_N hRem1_N hAdd1_np hRem1_p (fun n => E0Fn (N - n))
    have hL2 : LLin (wFn P2) N = (∑ c ∈ Add2, f c) - (∑ p ∈ Rem2, f p) :=
      wFn_mkPerturb_mul_sum hdisj_AR2 hAdd2_N hRem2_N hAdd2_np hRem2_p (fun n => E0Fn (N - n))
    have hbool_sum : ∀ g : Bool × Fin T_tup → ℝ,
        (∑ x ∈ Idx, g x) = ∑ t : Fin T_tup, (g (false, t) + g (true, t)) := by
      intro g
      dsimp only [Idx]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ =>
        (Fintype.sum_bool (fun b => g (b, t))).trans (add_comm _ _)
    have hsA1 : ∑ c ∈ Add1, f c =
        ∑ t : Fin T_tup, ((∑ c ∈ compsB k (r3 t), f c) + (∑ c ∈ compsB k (r4' t), f c)) := by
      dsimp only [Add1]
      rw [Finset.sum_biUnion, hbool_sum]
      · rfl
      · rintro ⟨b1, t1⟩ _ ⟨b2, t2⟩ _ hij
        cases b1 <;> cases b2 <;> dsimp only [Add1_i]
        · exact Disjoint.mono (hbc (i1 t1)).2.1 (hbc (i1 t2)).2.1
            (hblk_disj (i1 t1) (i1 t2) (by intro h; apply hij; simpa [i1] using h))
        · exact Disjoint.mono (hbc (i1 t1)).2.1 (hbc (i2 t2)).2.1
            (hblk_disj (i1 t1) (i2 t2) (by simp [i1, i2]))
        · exact Disjoint.mono (hbc (i2 t1)).2.1 (hbc (i1 t2)).2.1
            (hblk_disj (i2 t1) (i1 t2) (by simp [i2, i1]))
        · exact Disjoint.mono (hbc (i2 t1)).2.1 (hbc (i2 t2)).2.1
            (hblk_disj (i2 t1) (i2 t2) (by intro h; apply hij; simpa [i2] using h))
    have hsR1 : ∑ p ∈ Rem1, f p =
        ∑ t : Fin T_tup, ((∑ p ∈ primesB k (r1 t), f p) + (∑ p ∈ primesB k (r2' t), f p)) := by
      dsimp only [Rem1]
      rw [Finset.sum_biUnion, hbool_sum]
      · rfl
      · rintro ⟨b1, t1⟩ _ ⟨b2, t2⟩ _ hij
        cases b1 <;> cases b2 <;> dsimp only [Rem1_i]
        · exact Disjoint.mono (hbc (i0 t1)).1 (hbc (i0 t2)).1
            (hblk_disj (i0 t1) (i0 t2) (by intro h; apply hij; simpa [i0] using h))
        · exact Disjoint.mono (hbc (i0 t1)).1 (hbc (i3 t2)).1
            (hblk_disj (i0 t1) (i3 t2) (by simp [i0, i3]))
        · exact Disjoint.mono (hbc (i3 t1)).1 (hbc (i0 t2)).1
            (hblk_disj (i3 t1) (i0 t2) (by simp [i3, i0]))
        · exact Disjoint.mono (hbc (i3 t1)).1 (hbc (i3 t2)).1
            (hblk_disj (i3 t1) (i3 t2) (by intro h; apply hij; simpa [i3] using h))
    have hsA2 : ∑ c ∈ Add2, f c =
        ∑ t : Fin T_tup, ((∑ c ∈ compsB k (r1 t), f c) + (∑ c ∈ compsB k (r2' t), f c)) := by
      dsimp only [Add2]
      rw [Finset.sum_biUnion, hbool_sum]
      · rfl
      · rintro ⟨b1, t1⟩ _ ⟨b2, t2⟩ _ hij
        cases b1 <;> cases b2 <;> dsimp only [Add2_i]
        · exact Disjoint.mono (hbc (i0 t1)).2.1 (hbc (i0 t2)).2.1
            (hblk_disj (i0 t1) (i0 t2) (by intro h; apply hij; simpa [i0] using h))
        · exact Disjoint.mono (hbc (i0 t1)).2.1 (hbc (i3 t2)).2.1
            (hblk_disj (i0 t1) (i3 t2) (by simp [i0, i3]))
        · exact Disjoint.mono (hbc (i3 t1)).2.1 (hbc (i0 t2)).2.1
            (hblk_disj (i3 t1) (i0 t2) (by simp [i3, i0]))
        · exact Disjoint.mono (hbc (i3 t1)).2.1 (hbc (i3 t2)).2.1
            (hblk_disj (i3 t1) (i3 t2) (by intro h; apply hij; simpa [i3] using h))
    have hsR2 : ∑ p ∈ Rem2, f p =
        ∑ t : Fin T_tup, ((∑ p ∈ primesB k (r3 t), f p) + (∑ p ∈ primesB k (r4' t), f p)) := by
      dsimp only [Rem2]
      rw [Finset.sum_biUnion, hbool_sum]
      · rfl
      · rintro ⟨b1, t1⟩ _ ⟨b2, t2⟩ _ hij
        cases b1 <;> cases b2 <;> dsimp only [Rem2_i]
        · exact Disjoint.mono (hbc (i1 t1)).1 (hbc (i1 t2)).1
            (hblk_disj (i1 t1) (i1 t2) (by intro h; apply hij; simpa [i1] using h))
        · exact Disjoint.mono (hbc (i1 t1)).1 (hbc (i2 t2)).1
            (hblk_disj (i1 t1) (i2 t2) (by simp [i1, i2]))
        · exact Disjoint.mono (hbc (i2 t1)).1 (hbc (i1 t2)).1
            (hblk_disj (i2 t1) (i1 t2) (by simp [i2, i1]))
        · exact Disjoint.mono (hbc (i2 t1)).1 (hbc (i2 t2)).1
            (hblk_disj (i2 t1) (i2 t2) (by intro h; apply hij; simpa [i2] using h))
    let D : ℕ → ℝ := fun r => (∑ c ∈ compsB k r, f c) - (∑ p ∈ primesB k r, f p)
    have hsum_D : LLin (wFn P1) N + LLin (wFn P2) N =
        ∑ t : Fin T_tup, (D (r1 t) + D (r3 t) + D (r4' t) + D (r2' t)) := by
      rw [hL1, hL2, hsA1, hsR1, hsA2, hsR2]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [D]; ring
    have hD_le : ∀ idx : Fin 4 × Fin T_tup, |D (blkOf idx)| ≤ 500 * (k : ℝ) ^ 2 * (B : ℝ) := by
      intro idx
      obtain ⟨h1, h2, h3⟩ := hblk_range idx
      exact case1_block_lin_diff_le hk h1 h2 h3 hE0
    rw [hsum_D]
    calc |∑ t : Fin T_tup, (D (r1 t) + D (r3 t) + D (r4' t) + D (r2' t))|
      _ ≤ ∑ t : Fin T_tup, |D (r1 t) + D (r3 t) + D (r4' t) + D (r2' t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin T_tup, 4 * (500 * (k : ℝ) ^ 2 * (B : ℝ)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have b0 := hD_le (i0 t); rw [hi0_eq t] at b0
          have b1 := hD_le (i1 t); rw [hi1_eq t] at b1
          have b2 := hD_le (i2 t); rw [hi2_eq t] at b2
          have b3 := hD_le (i3 t); rw [hi3_eq t] at b3
          have htri : |D (r1 t) + D (r3 t) + D (r4' t) + D (r2' t)| ≤
              |D (r1 t)| + |D (r3 t)| + |D (r4' t)| + |D (r2' t)| := by
            linarith [abs_add_le (D (r1 t) + D (r3 t) + D (r4' t)) (D (r2' t)),
              abs_add_le (D (r1 t) + D (r3 t)) (D (r4' t)),
              abs_add_le (D (r1 t)) (D (r3 t))]
          linarith
      _ = 500 * (k : ℝ) ^ 2 * ((4 * T_tup : ℕ) : ℝ) * (B : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 500 * (k : ℝ) ^ 2 * (K0 : ℝ) * (B : ℝ) := by
          have hle : ((4 * T_tup : ℕ) : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast h4T_le_K0
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
  -- Expand SFn (LFn P1) N - SFn (LFn P0) N and SFn (LFn P2) N - SFn (LFn P0) N!
  have hP1_agree : ∀ m : ℕ, m ≤ Y0 → P1 m = P0 m := by
    intro m hm
    have hmA : m ∉ Add1 := by
      intro hmem; obtain ⟨idx, hidx, hmi⟩ := Finset.mem_biUnion.mp hmem
      have h1 : lo idx ≤ m := by
        rcases idx with ⟨b, t⟩; cases b
        · exact (Finset.mem_Icc.mp ((hblock_in_lohi_lo t).2 ((hbc (i1 t)).2.1 hmi))).1
        · exact (Finset.mem_Icc.mp ((hblock_in_lohi_hi t).1 ((hbc (i2 t)).2.1 hmi))).1
      have h2 := hY_lo idx hidx; omega
    have hmR : m ∉ Rem1 := by
      intro hmem; obtain ⟨idx, hidx, hmi⟩ := Finset.mem_biUnion.mp hmem
      have h1 : lo idx ≤ m := by
        rcases idx with ⟨b, t⟩; cases b
        · exact (Finset.mem_Icc.mp ((hblock_in_lohi_lo t).1 ((hbc (i0 t)).1 hmi))).1
        · exact (Finset.mem_Icc.mp ((hblock_in_lohi_hi t).2 ((hbc (i3 t)).1 hmi))).1
      have h2 := hY_lo idx hidx; omega
    dsimp only [P1, mkPerturb]; simp only [hmA, hmR, ↓reduceIte]
  have hP2_agree : ∀ m : ℕ, m ≤ Y0 → P2 m = P0 m := by
    intro m hm
    have hmA : m ∉ Add2 := by
      intro hmem; obtain ⟨idx, hidx, hmi⟩ := Finset.mem_biUnion.mp hmem
      have h1 : lo idx ≤ m := by
        rcases idx with ⟨b, t⟩; cases b
        · exact (Finset.mem_Icc.mp ((hblock_in_lohi_lo t).1 ((hbc (i0 t)).2.1 hmi))).1
        · exact (Finset.mem_Icc.mp ((hblock_in_lohi_hi t).2 ((hbc (i3 t)).2.1 hmi))).1
      have h2 := hY_lo idx hidx; omega
    have hmR : m ∉ Rem2 := by
      intro hmem; obtain ⟨idx, hidx, hmi⟩ := Finset.mem_biUnion.mp hmem
      have h1 : lo idx ≤ m := by
        rcases idx with ⟨b, t⟩; cases b
        · exact (Finset.mem_Icc.mp ((hblock_in_lohi_lo t).2 ((hbc (i1 t)).1 hmi))).1
        · exact (Finset.mem_Icc.mp ((hblock_in_lohi_hi t).1 ((hbc (i2 t)).1 hmi))).1
      have h2 := hY_lo idx hidx; omega
    dsimp only [P2, mkPerturb]; simp only [hmA, hmR, ↓reduceIte]
  have hN_le_Y0sq : N ≤ Y0 * Y0 := by
    dsimp only [N, Y0]; rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hY0_ge2 : 2 ≤ Y0 := by
    dsimp only [Y0]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (20 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hS1 := SFn_sub_P0_eq hY0_ge2 (fun m hm => hP1_agree m (Finset.mem_Icc.mp hm).2) hN_le_Y0sq
  have hS2 := SFn_sub_P0_eq hY0_ge2 (fun m hm => hP2_agree m (Finset.mem_Icc.mp hm).2) hN_le_Y0sq
  rcases case1_final_arith hk hpow_k hT_card hS1 hS2 hLLin_sum hQ_P1 hQ_P2 with h1 | h2
  · exact ⟨P1, P0, hgood_P1, hgood_P0, h1⟩
  · exact ⟨P2, P0, hgood_P2, hgood_P0, h2⟩

end Conjectures.TriangleLogSaving.Is3Aux
