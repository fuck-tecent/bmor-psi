import Mathlib
import Conjectures.Goldbach.ChowlaMajorArcRoughMoebius

namespace KcRadShortV2

private lemma char_sum_Icc_bound {eps C : ℝ} (heps : 0 < eps) (hC : 1 ≤ C)
    (hqd : ∀ (q H X : ℕ) [NeZero q] [NeZero H], 1 ≤ X →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc 1 X, χ (n : ZMod q) * (if n.Coprime H then (1 : ℂ) else 0)‖ ≤
          C * ((q : ℝ) * (H : ℝ)) ^ eps * (X : ℝ) ^ (GoldbachQuasiRh.q0a (1 / 2 : ℝ) + eps))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ‖∑ n ∈ Finset.Icc a b, (χ (n : ZMod q) : ℂ)‖ ≤
      2 * C * (q : ℝ) ^ eps * (b : ℝ) ^ ((3 : ℝ) / 4 + eps) := by
  have hq0a : GoldbachQuasiRh.q0a (1 / 2 : ℝ) = 3 / 4 := by
    unfold GoldbachQuasiRh.q0a
    norm_num
  have hclean : ∀ X : ℕ, 1 ≤ X →
      ‖∑ n ∈ Finset.Icc 1 X, (χ (n : ZMod q) : ℂ)‖ ≤
        C * (q : ℝ) ^ eps * (X : ℝ) ^ ((3 : ℝ) / 4 + eps) := by
    intro X hX
    have h1 := hqd q 1 X hX χ hχ
    rw [hq0a, Nat.cast_one, mul_one] at h1
    refine le_trans (le_of_eq (congrArg norm ?_)) h1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Nat.coprime_one_right]
  have hb1 : 1 ≤ b := le_trans ha hab
  by_cases ha1 : a = 1
  · subst ha1
    have h1 := hclean b hb1
    have hnn : 0 ≤ C * (q : ℝ) ^ eps * (b : ℝ) ^ ((3 : ℝ) / 4 + eps) := by positivity
    linarith
  · have ha2 : 2 ≤ a := by omega
    have ham1 : 1 ≤ a - 1 := by omega
    have hsplit : Finset.Icc 1 b = Finset.Icc 1 (a - 1) ∪ Finset.Icc a b := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a b) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_Icc] at h1 h2
      omega
    have hsum_split : (∑ n ∈ Finset.Icc 1 b, (χ (n : ZMod q) : ℂ)) =
        (∑ n ∈ Finset.Icc 1 (a - 1), (χ (n : ZMod q) : ℂ)) +
          (∑ n ∈ Finset.Icc a b, (χ (n : ZMod q) : ℂ)) := by
      rw [hsplit, Finset.sum_union hdisj]
    have hsub : (∑ n ∈ Finset.Icc a b, (χ (n : ZMod q) : ℂ)) =
        (∑ n ∈ Finset.Icc 1 b, (χ (n : ZMod q) : ℂ)) -
          (∑ n ∈ Finset.Icc 1 (a - 1), (χ (n : ZMod q) : ℂ)) := by
      rw [hsum_split]; ring
    rw [hsub]
    have h1 := hclean b hb1
    have h2 := hclean (a - 1) ham1
    have hmono : ((a - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ (b : ℝ) ^ ((3 : ℝ) / 4 + eps) := by
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
      exact_mod_cast (show a - 1 ≤ b by omega)
    have h2' : C * (q : ℝ) ^ eps * ((a - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤
        C * (q : ℝ) ^ eps * (b : ℝ) ^ ((3 : ℝ) / 4 + eps) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    exact (norm_sub_le _ _).trans (by linarith)

private lemma cb_le_small (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 / (8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ))) ≤ 1 / 100 := by
  have h2400 : (4800 : ℝ) ≤ 2400 / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have hlog : (1 : ℝ) ≤ Real.log (6 * (2400 / δ)) := by
    have h1 : Real.exp 1 ≤ 6 * (2400 / δ) := by linarith [Real.exp_one_lt_three]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hden : (100 : ℝ) ≤ 8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ)) := by
    have hsq : (100 : ℝ) ≤ 8 * (3 * (2400 / δ)) ^ 2 := by nlinarith
    nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hden

theorem core : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    let cb : ℝ → ℝ := fun δ => 1 / (8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ)))
    ∀ As : ℝ, 1 ≤ As → ∀ A₀ : ℝ, 0 < A₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → rad N ≤ (Real.log (N : ℝ)) ^ As →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ →
        ∀ M : ℝ, (N : ℝ) ^ δ ≤ M → M ≤ (N : ℝ) →
        ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
        ∀ a b : ℕ, M < (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * M →
        ‖∑ n ∈ Finset.Icc a b, (χ ((n : ℕ) : ZMod (N * κ)) : ℂ)‖ ≤ M ^ (1 - 2 * cb δ)) := by
  classical
  dsimp only
  intro As hAs A₀ hA₀ δ hδ0 hδ1
  let eps : ℝ := δ / 16
  have heps : 0 < eps := by positivity
  obtain ⟨C, hC, hqd⟩ := GoldbachQuasiRh.qd8 (Θ := (1 / 2 : ℝ)) (eps := eps)
    (by norm_num) (by norm_num) ChowlaMajorArcRM.cm_q7f heps
  -- Need 4 * C * (L ^ A₀) ^ eps * M ^ (27/32) ≤ M ^ (49/50) where M ≥ N^δ
  -- Note 49/50 - 27/32 = (784 - 675)/800 = 109/800 > 1/10
  have ht1 : Filter.Tendsto (fun L : ℝ => L ^ (A₀ * eps) * Real.exp (-(δ / 10) * L))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A₀ * eps) (δ / 10) (by positivity)
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      L ^ (A₀ * eps) * Real.exp (-(δ / 10) * L) ≤ 1 / (4 * C) ∧ 1 ≤ L :=
    (ht1.eventually (ge_mem_nhds (by positivity))).and (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨⌈Real.exp (max L₀ 1)⌉₊ + 3, by omega, ?_⟩
  intro N hN _hrad κ hκ1 hκL M hMlo hMhi inst χ hχ a b ha hab hb
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hLge : max L₀ 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have h1 : Real.exp (max L₀ 1) ≤ (⌈Real.exp (max L₀ 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (max L₀ 1)⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show ⌈Real.exp (max L₀ 1)⌉₊ ≤ N by omega)
    linarith
  obtain ⟨hdec_L, hL1⟩ := hL₀ (Real.log (N : ℝ)) (le_trans (le_max_left _ _) hLge)
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hM1 : (1 : ℝ) ≤ M := le_trans (Real.one_le_rpow (by linarith) hδ0.le) hMlo
  have hMpos : 0 < M := by linarith
  have ha1 : 1 ≤ a := by
    have : (1 : ℝ) < (a : ℝ) := lt_of_le_of_lt hM1 ha
    have : (1 : ℝ) ≤ (a : ℝ) := this.le
    exact_mod_cast this
  have hcb := cb_le_small δ hδ0 hδ1
  have hcs := char_sum_Icc_bound heps hC hqd χ hχ ha1 hab
  refine hcs.trans ?_
  have hb_rpow : (b : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ 2 * M ^ ((3 : ℝ) / 4 + eps) := by
    have h1 : (b : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ (2 * M) ^ ((3 : ℝ) / 4 + eps) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hb (by positivity)
    rw [Real.mul_rpow (by norm_num) hMpos.le] at h1
    have h2 : (2 : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ 2 := by
      have : (2 : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [eps]; linarith)
      rwa [Real.rpow_one] at this
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hMpos.le _))
  have hq_rpow : ((N * κ : ℕ) : ℝ) ^ eps ≤ M ^ ((1 : ℝ) / 16) * (Real.log (N : ℝ)) ^ (A₀ * eps) := by
    rw [Nat.cast_mul, Real.mul_rpow hNpos.le (Nat.cast_nonneg κ)]
    have h1 : (N : ℝ) ^ eps ≤ M ^ ((1 : ℝ) / 16) := by
      calc (N : ℝ) ^ eps = ((N : ℝ) ^ δ) ^ ((1 : ℝ) / 16) := by
            rw [← Real.rpow_mul hNpos.le]; congr 1; dsimp only [eps]; ring
        _ ≤ M ^ ((1 : ℝ) / 16) := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hMlo (by norm_num)
    have h2 : (κ : ℝ) ^ eps ≤ (Real.log (N : ℝ)) ^ (A₀ * eps) := by
      calc (κ : ℝ) ^ eps ≤ ((Real.log (N : ℝ)) ^ A₀) ^ eps :=
            Real.rpow_le_rpow (Nat.cast_nonneg κ) hκL heps.le
        _ = (Real.log (N : ℝ)) ^ (A₀ * eps) := by rw [← Real.rpow_mul hLpos.le]
    exact mul_le_mul h1 h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hMpos.le _)
  have hexp_M : M ^ ((1 : ℝ) / 16) * M ^ ((3 : ℝ) / 4 + eps) ≤ M ^ ((27 : ℝ) / 32) := by
    rw [← Real.rpow_add hMpos]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by dsimp only [eps]; linarith)
  have hM_save : M ^ (-(1 : ℝ) / 10) ≤ Real.exp (-(δ / 10) * Real.log (N : ℝ)) := by
    calc M ^ (-(1 : ℝ) / 10) ≤ ((N : ℝ) ^ δ) ^ (-(1 : ℝ) / 10) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos δ) hMlo (by norm_num)
      _ = (N : ℝ) ^ (-(δ / 10)) := by rw [← Real.rpow_mul hNpos.le]; congr 1; ring
      _ = Real.exp (-(δ / 10) * Real.log (N : ℝ)) := by rw [Real.rpow_def_of_pos hNpos]; ring_nf
  have hsmall : 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * M ^ (-(1 : ℝ) / 10) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hM_save (show 0 ≤ 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) by positivity)
    refine h1.trans ?_
    calc 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * Real.exp (-(δ / 10) * Real.log (N : ℝ))
        = (4 * C) * ((Real.log (N : ℝ)) ^ (A₀ * eps) * Real.exp (-(δ / 10) * Real.log (N : ℝ))) := by ring
      _ ≤ (4 * C) * (1 / (4 * C)) := mul_le_mul_of_nonneg_left hdec_L (by positivity)
      _ = 1 := by field_simp [(show (4 * C : ℝ) ≠ 0 by linarith)]
  have hfinal_exp : M ^ ((27 : ℝ) / 32) = M ^ (-(1 : ℝ) / 10) * M ^ ((151 : ℝ) / 160) := by
    rw [← Real.rpow_add hMpos]; congr 1; norm_num
  have htarget_exp : M ^ ((151 : ℝ) / 160) ≤
      M ^ (1 - 2 * (1 / (8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ))))) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc 2 * C * ((N * κ : ℕ) : ℝ) ^ eps * (b : ℝ) ^ ((3 : ℝ) / 4 + eps)
      ≤ 2 * C * (M ^ ((1 : ℝ) / 16) * (Real.log (N : ℝ)) ^ (A₀ * eps)) * (2 * M ^ ((3 : ℝ) / 4 + eps)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hq_rpow (by positivity)) hb_rpow
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _ = 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * (M ^ ((1 : ℝ) / 16) * M ^ ((3 : ℝ) / 4 + eps)) := by ring
    _ ≤ 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * M ^ ((27 : ℝ) / 32) :=
        mul_le_mul_of_nonneg_left hexp_M (by positivity)
    _ = (4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * M ^ (-(1 : ℝ) / 10)) * M ^ ((151 : ℝ) / 160) := by
        rw [hfinal_exp]; ring
    _ ≤ 1 * M ^ ((151 : ℝ) / 160) := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hMpos.le _)
    _ = M ^ ((151 : ℝ) / 160) := one_mul _
    _ ≤ M ^ (1 - 2 * (1 / (8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ))))) := htarget_exp

end KcRadShortV2

theorem Conjectures.Goldbach.KcRadicalShortCharSumsV2 : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    let cb : ℝ → ℝ := fun δ => 1 / (8 * (3 * (2400 / δ)) ^ 2 * Real.log (6 * (2400 / δ)))
    ∀ As : ℝ, 1 ≤ As → ∀ A₀ : ℝ, 0 < A₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → rad N ≤ (Real.log (N : ℝ)) ^ As →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ →
        ∀ M : ℝ, (N : ℝ) ^ δ ≤ M → M ≤ (N : ℝ) →
        ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
        ∀ a b : ℕ, M < (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * M →
        ‖∑ n ∈ Finset.Icc a b, (χ ((n : ℕ) : ZMod (N * κ)) : ℂ)‖ ≤ M ^ (1 - 2 * cb δ)) := by
  exact KcRadShortV2.core
