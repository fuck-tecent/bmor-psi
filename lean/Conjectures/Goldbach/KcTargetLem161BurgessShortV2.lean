import Mathlib
import Conjectures.Goldbach.ChowlaMajorArcRoughMoebius

namespace KcLem161V2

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

theorem core : (∀ A₀ : ℝ, 0 < A₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
  let L := Real.log (N : ℝ);
  ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
    ∀ M : ℝ, (N : ℝ) ^ ((39 : ℝ) / 100) ≤ M → M ≤ (N : ℝ) →
      ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
        ∀ u v : ℕ, u ≤ v → M < (u : ℝ) → (v : ℝ) ≤ 2 * M →
          ‖∑ n ∈ Finset.Icc u v, χ (n : ZMod (N * κ))‖ ≤ M * (N : ℝ) ^ (-((1 : ℝ) / 200))) := by
  intro A₀ hA₀
  let eps : ℝ := 1 / 200
  have heps : 0 < eps := by norm_num
  obtain ⟨C, hC, hqd⟩ := GoldbachQuasiRh.qd8 (Θ := (1 / 2 : ℝ)) (eps := eps)
    (by norm_num) (by norm_num) ChowlaMajorArcRM.cm_q7f heps
  -- Margin: q^eps * (2 M)^(3/4+eps) / M ≤ 4 * C * L^(A₀/200) * N^(1/200 - 0.245 * 0.39)
  -- 0.245 * 0.39 = 0.09555; 0.09555 - 0.005 = 0.09055 > 0.085 + 0.005 = 0.09!
  have ht1 : Filter.Tendsto (fun L : ℝ => L ^ (A₀ * eps) * Real.exp (-(1 / 20 : ℝ) * L))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A₀ * eps) (1 / 20 : ℝ) (by norm_num)
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      L ^ (A₀ * eps) * Real.exp (-(1 / 20 : ℝ) * L) ≤ 1 / (4 * C) ∧ 1 ≤ L :=
    (ht1.eventually (ge_mem_nhds (by positivity))).and (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨⌈Real.exp (max L₀ 1)⌉₊ + 3, fun N hN hN3 => ?_⟩
  intro L κ hκ1 hκL M hMlo hMhi inst χ hχ u v huv hu hv
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hLge : max L₀ 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have h1 : Real.exp (max L₀ 1) ≤ (⌈Real.exp (max L₀ 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (max L₀ 1)⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show ⌈Real.exp (max L₀ 1)⌉₊ ≤ N by omega)
    linarith
  obtain ⟨hdec_L, hL1⟩ := hL₀ (Real.log (N : ℝ)) (le_trans (le_max_left _ _) hLge)
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hM1 : (1 : ℝ) ≤ M := le_trans (Real.one_le_rpow hN1 (by norm_num)) hMlo
  have hMpos : 0 < M := by linarith
  have hu1 : 1 ≤ u := by
    have : (1 : ℝ) ≤ (u : ℝ) := (lt_of_le_of_lt hM1 hu).le
    exact_mod_cast this
  refine (char_sum_Icc_bound heps hC hqd χ hχ hu1 huv).trans ?_
  have hv_rpow : (v : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ 2 * M ^ ((3 : ℝ) / 4 + eps) := by
    have h1 : (v : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ (2 * M) ^ ((3 : ℝ) / 4 + eps) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hv (by positivity)
    rw [Real.mul_rpow (by norm_num) hMpos.le] at h1
    have h2 : (2 : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ 2 := by
      have : (2 : ℝ) ^ ((3 : ℝ) / 4 + eps) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [eps]; norm_num)
      rwa [Real.rpow_one] at this
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hMpos.le _))
  have hq_rpow : ((N * κ : ℕ) : ℝ) ^ eps ≤ (N : ℝ) ^ eps * (Real.log (N : ℝ)) ^ (A₀ * eps) := by
    rw [Nat.cast_mul, Real.mul_rpow hNpos.le (Nat.cast_nonneg κ)]
    have h2 : (κ : ℝ) ^ eps ≤ (Real.log (N : ℝ)) ^ (A₀ * eps) := by
      calc (κ : ℝ) ^ eps ≤ ((Real.log (N : ℝ)) ^ A₀) ^ eps :=
            Real.rpow_le_rpow (Nat.cast_nonneg κ) hκL heps.le
        _ = (Real.log (N : ℝ)) ^ (A₀ * eps) := by rw [← Real.rpow_mul hLpos.le]
    exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hNpos.le _)
  have hM_split : M ^ ((3 : ℝ) / 4 + eps) = M * M ^ (-(49 : ℝ) / 200) := by
    rw [← Real.rpow_one_add' hMpos.le (by norm_num)]
    congr 1; dsimp only [eps]; norm_num
  have hM_neg : M ^ (-(49 : ℝ) / 200) ≤ (N : ℝ) ^ (-(39 * 49 : ℝ) / 20000) := by
    calc M ^ (-(49 : ℝ) / 200) ≤ ((N : ℝ) ^ ((39 : ℝ) / 100)) ^ (-(49 : ℝ) / 200) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos _) hMlo (by norm_num)
      _ = (N : ℝ) ^ (-(39 * 49 : ℝ) / 20000) := by rw [← Real.rpow_mul hNpos.le]; congr 1; norm_num
  have hN_combine : (N : ℝ) ^ eps * (N : ℝ) ^ (-(39 * 49 : ℝ) / 20000) ≤
      Real.exp (-(1 / 20 : ℝ) * Real.log (N : ℝ)) * (N : ℝ) ^ (-((1 : ℝ) / 200)) := by
    rw [← Real.rpow_add hNpos]
    have hexp_eq : Real.exp (-(1 / 20 : ℝ) * Real.log (N : ℝ)) = (N : ℝ) ^ (-(1 / 20 : ℝ)) := by
      rw [Real.rpow_def_of_pos hNpos]; ring_nf
    rw [hexp_eq, ← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [eps]; norm_num)
  have hsmall : 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * Real.exp (-(1 / 20 : ℝ) * Real.log (N : ℝ)) ≤ 1 := by
    calc 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * Real.exp (-(1 / 20 : ℝ) * Real.log (N : ℝ))
        = (4 * C) * ((Real.log (N : ℝ)) ^ (A₀ * eps) * Real.exp (-(1 / 20 : ℝ) * Real.log (N : ℝ))) := by ring
      _ ≤ (4 * C) * (1 / (4 * C)) := mul_le_mul_of_nonneg_left hdec_L (by positivity)
      _ = 1 := by field_simp [(show (4 * C : ℝ) ≠ 0 by linarith)]
  calc 2 * C * ((N * κ : ℕ) : ℝ) ^ eps * (v : ℝ) ^ ((3 : ℝ) / 4 + eps)
      ≤ 2 * C * ((N : ℝ) ^ eps * (Real.log (N : ℝ)) ^ (A₀ * eps)) * (2 * M ^ ((3 : ℝ) / 4 + eps)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq_rpow (by positivity)) hv_rpow
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _ = 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * M * ((N : ℝ) ^ eps * M ^ (-(49 : ℝ) / 200)) := by
        rw [hM_split]; ring
    _ ≤ 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * M * ((N : ℝ) ^ eps * (N : ℝ) ^ (-(39 * 49 : ℝ) / 20000)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_neg (Real.rpow_nonneg hNpos.le _)) (by positivity)
    _ ≤ 4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * M *
          (Real.exp (-(1 / 20 : ℝ) * Real.log (N : ℝ)) * (N : ℝ) ^ (-((1 : ℝ) / 200))) :=
        mul_le_mul_of_nonneg_left hN_combine (by positivity)
    _ = (4 * C * (Real.log (N : ℝ)) ^ (A₀ * eps) * Real.exp (-(1 / 20 : ℝ) * Real.log (N : ℝ))) *
          (M * (N : ℝ) ^ (-((1 : ℝ) / 200))) := by ring
    _ ≤ 1 * (M * (N : ℝ) ^ (-((1 : ℝ) / 200))) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = M * (N : ℝ) ^ (-((1 : ℝ) / 200)) := one_mul _

end KcLem161V2

theorem Conjectures.Goldbach.KcTargetLem161BurgessShortV2 : (∀ A₀ : ℝ, 0 < A₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
  let L := Real.log (N : ℝ);
  ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
    ∀ M : ℝ, (N : ℝ) ^ ((39 : ℝ) / 100) ≤ M → M ≤ (N : ℝ) →
      ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
        ∀ u v : ℕ, u ≤ v → M < (u : ℝ) → (v : ℝ) ≤ 2 * M →
          ‖∑ n ∈ Finset.Icc u v, χ (n : ZMod (N * κ))‖ ≤ M * (N : ℝ) ^ (-((1 : ℝ) / 200))) := by
  exact KcLem161V2.core
