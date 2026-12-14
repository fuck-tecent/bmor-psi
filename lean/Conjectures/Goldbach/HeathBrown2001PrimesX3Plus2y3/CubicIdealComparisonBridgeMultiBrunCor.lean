import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeMultiBrun

/-!
# Multi-Interval Brun-Hooley Fundamental Lemma & Thin-Strip Corollaries

Exports `exists_multi_brun_fundamental_lemma` and `exists_multi_brun_thin_strip_upper`.
-/

namespace HeathBrown2001

open scoped BigOperators
open Filter Topology

noncomputable section

/-! ## Section 3: Universal Multi-Interval Fundamental Lemma & Thin-Strip Upper Bound -/

/-- Universal-constant multi-interval Brun-Hooley Fundamental Lemma for `idealDiffWeight N Y`
    with `z₀ = floor((3 * N^3)^alpha)` and `d <= 2 * N`. -/
theorem exists_multi_brun_fundamental_lemma :
    ∃ (C_eu C_tail : ℝ), 0 < C_eu ∧ 0 < C_tail ∧
      ∀ {Y : ℕ}, 24 ≤ Y →
      ∀ {α : ℝ}, 0 < α → α ≤ 1 / 12000 →
      ∃ (C_rem θ : ℝ) (N₀ : ℕ), 0 < C_rem ∧ 0 < θ ∧ 16 ≤ N₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          let z₀ : ℕ := ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊
          ∀ (Dset : Finset ℕ),
            (∀ d ∈ Dset, 1 ≤ d ∧ d ≤ 2 * N ∧ Squarefree d ∧
              Nat.Coprime d (primorial Y) ∧
              ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d) →
            (∑ d ∈ Dset,
              |harmanSiftSum (3 * N ^ 3 / d) (fun m => idealDiffWeight N Y (d * m)) z₀|) ≤
              (coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ))) *
                ((∑ d ∈ Dset, (∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) *
                    (∏ p ∈ d.primeFactors, (6 / (p : ℝ)))) +
                 (24 / (Y : ℝ)) * (∑ d ∈ Dset, idealTypeIDensityMul d) +
                 (C_tail * (12000 * α) ^ (⌊1 / (100 * α)⌋₊)) *
                   (∑ d ∈ Dset, (typeIDensity d + idealTypeIDensityMul d))) +
              C_rem * (N : ℝ) ^ (2 - θ) := by
  obtain ⟨C_eu, hCeu_pos, hCeu⟩ := exists_univ_prod_one_sub_typeIDensity_le
  refine ⟨C_eu, 100 * Real.exp 120, hCeu_pos, by positivity, ?_⟩
  intro Y hY α hα0 hα1
  set r_top : ℕ := ⌊1 / (100 * α)⌋₊
  have hr_top : 120 ≤ r_top := by
    have h1 : (120 : ℝ) ≤ 1 / (100 * α) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact Nat.le_floor h1
  set z_exp : ℝ := 4 * α
  set D_exp : ℝ := 11 / 10
  set η : ℝ := 1 / 5
  have hlevel : D_exp + (6 * (r_top : ℝ) + 19) * z_exp + 1 / 4 ≤ 2 - η := by
    have hr_le : (r_top : ℝ) ≤ 1 / (100 * α) := Nat.floor_le (by positivity)
    have h1 : 6 * (r_top : ℝ) * (4 * α) ≤ 24 / 100 := by
      have := mul_le_mul_of_nonneg_right hr_le (show 0 ≤ 24 * α by positivity)
      have heq : 1 / (100 * α) * (24 * α) = 24 / 100 := by field_simp [hα0.ne']
      linarith
    dsimp only [D_exp, z_exp, η]
    linarith
  obtain ⟨C_rem, θ, N₁, hCrem_pos, hθ_pos, hN₁16, hmaster⟩ :=
    multi_brun_sifted_master hCeu_pos hCeu hY (z_exp := z_exp) (D_exp := D_exp) (η := η)
      (by positivity) (by norm_num) (by norm_num) (by norm_num) hr_top hlevel
  set N₂ : ℕ := max N₁ (max (⌈(2 : ℝ) ^ (10 : ℝ)⌉₊)
    (max (⌈Real.exp (2 / α)⌉₊) (⌈((Y + 2 : ℕ) : ℝ) ^ (1 / α)⌉₊)))
  refine ⟨2 * C_rem, θ, N₂, by positivity, hθ_pos,
    le_trans hN₁16 (le_max_left _ _), ?_⟩
  intro N hN z₀ Dset hDset
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := le_trans hN₁16 hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge_2pow10 : (2 : ℝ) ^ (10 : ℝ) ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil ((2 : ℝ) ^ (10 : ℝ))
    have h2 : ⌈(2 : ℝ) ^ (10 : ℝ)⌉₊ ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    exact le_trans h1 (by exact_mod_cast h2)
  -- Verify `N ^ (z_exp / 2) <= z₀ <= N ^ z_exp` and `d <= N ^ D_exp`.
  have hz₀_hi : (z₀ : ℝ) ≤ (N : ℝ) ^ z_exp := by
    have h3N3 : ((3 * N ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 : ℝ) := by
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
      push_cast
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      nlinarith [pow_nonneg hNpos.le 3]
    calc (z₀ : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ α := Nat.floor_le (by positivity)
      _ ≤ ((N : ℝ) ^ (4 : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) h3N3 hα0.le
      _ = (N : ℝ) ^ z_exp := by rw [← Real.rpow_mul hNpos.le]
  have hz₀_lo : (N : ℝ) ^ (z_exp / 2) ≤ (z₀ : ℝ) := by
    have hN_exp : Real.exp (2 / α) ≤ (N : ℝ) := by
      have h1 := Nat.le_ceil (Real.exp (2 / α))
      have h2 : ⌈Real.exp (2 / α)⌉₊ ≤ N :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
      exact le_trans h1 (by exact_mod_cast h2)
    have hN_pow_ge : (2 : ℝ) ≤ (N : ℝ) ^ α := by
      have h1 : Real.exp 2 ≤ (N : ℝ) ^ α := by
        calc Real.exp 2 = (Real.exp (2 / α)) ^ α := by
              rw [← Real.exp_mul]; congr 1; field_simp [hα0.ne']
          _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (Real.exp_pos _).le hN_exp hα0.le
      have he2 : (2 : ℝ) ≤ Real.exp 2 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
        linarith
      linarith
    have hfl : ((3 * N ^ 3 : ℕ) : ℝ) ^ α - 1 ≤ (z₀ : ℝ) := by
      linarith [Nat.lt_floor_add_one (((3 * N ^ 3 : ℕ) : ℝ) ^ α)]
    have hN3_ge : (N : ℝ) ^ (3 * α) ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ α := by
      have hle : (N : ℝ) ^ (3 : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) := by
        push_cast; rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num; nlinarith [pow_nonneg hNpos.le 3]
      calc (N : ℝ) ^ (3 * α) = ((N : ℝ) ^ (3 : ℝ)) ^ α := by rw [← Real.rpow_mul hNpos.le]
        _ ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hle hα0.le
    have hgap : (N : ℝ) ^ (2 * α) + 1 ≤ (N : ℝ) ^ (3 * α) := by
      have hprod : (N : ℝ) ^ (2 * α) * (N : ℝ) ^ α = (N : ℝ) ^ (3 * α) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * α) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity)
      nlinarith
    have hzeq : z_exp / 2 = 2 * α := by dsimp only [z_exp]; ring
    rw [hzeq]; linarith
  have hD_le : ∀ d ∈ Dset, (d : ℝ) ≤ (N : ℝ) ^ D_exp := by
    intro d hd
    have hd2N : (d : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (hDset d hd).2.1
    have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (10 : ℝ)) ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) hN_ge_2pow10 (by norm_num)
    calc (d : ℝ) ≤ 2 * (N : ℝ) := hd2N
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 10) * (N : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h2_le hNpos.le
      _ = (N : ℝ) ^ D_exp := by rw [← Real.rpow_add hNpos]; congr 1; dsimp only [D_exp]; norm_num
  have ⟨hA_bd, hB_bd⟩ := hmaster N z₀ hN1 hz₀_lo hz₀_hi Dset (fun d hd =>
    let ⟨h1, _, h3, h4, h5⟩ := hDset d hd
    ⟨h1, hD_le d hd, h3, h4, h5⟩)
  -- Compare main terms `M0 * typeIDensity d * ∏ (1 - typeIDensity)` vs `M0 * idealTypeIDensityMul d * ∏ (1 - idealTypeIDensity)`.
  set P := (Finset.Ico (Y + 1) z₀).filter Nat.Prime
  set M0 := coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (∏ p ∈ primeSet Y, (1 - typeIDensity p))
  have hM0_nn : 0 ≤ M0 := by
    have h1 : 0 ≤ coprimeLatticeDensity 1 := coprimeLatticeDensity_one_pos.le
    have h2 : 0 ≤ ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
      Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
    positivity
  have hYz₀ : Y + 2 ≤ z₀ := by
    have h1 : ((Y + 2 : ℕ) : ℝ) ^ (1 / α) ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil (((Y + 2 : ℕ) : ℝ) ^ (1 / α))
      have h2 : ⌈((Y + 2 : ℕ) : ℝ) ^ (1 / α)⌉₊ ≤ N :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
      exact le_trans hceil (by exact_mod_cast h2)
    have h2 : ((Y + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ α := by
      calc ((Y + 2 : ℕ) : ℝ) = (((Y + 2 : ℕ) : ℝ) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul (by positivity)]; field_simp [hα0.ne']; norm_num
        _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h1 hα0.le
    have h3 : (N : ℝ) ^ α ≤ (N : ℝ) ^ (z_exp / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
        (by dsimp only [z_exp]; linarith)
    exact_mod_cast (le_trans h2 (le_trans h3 hz₀_lo))
  have hP_spec : ∀ p ∈ P, p.Prime ∧ Y < p := fun p hp => by
    have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
    exact ⟨hpr, by have := (Finset.mem_Ico.mp hIco).1; omega⟩
  have htri : ∀ d ∈ Dset,
      |harmanSiftSum (3 * N ^ 3 / d) (fun m => idealDiffWeight N Y (d * m)) z₀| ≤
      |harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀ -
        M0 * typeIDensity d * (∏ p ∈ P, (1 - typeIDensity p))| +
      |harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀ -
        M0 * idealTypeIDensityMul d * (∏ p ∈ P, (1 - idealTypeIDensity p))| +
      (coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ))) *
        ((∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) * (∏ p ∈ d.primeFactors, (6 / (p : ℝ))) +
          (24 / (Y : ℝ)) * idealTypeIDensityMul d) := by
    intro d hd
    have ⟨_, _, hd_sqf, hd_cop, _⟩ := hDset d hd
    have hdiff_eq :
        harmanSiftSum (3 * N ^ 3 / d) (fun m => idealDiffWeight N Y (d * m)) z₀ =
        harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀ -
        harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀ := by
      unfold harmanSiftSum idealDiffWeight; rw [Finset.sum_sub_distrib]
    rw [hdiff_eq]
    set Sa := harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀
    set Sb := harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀
    set Ma := M0 * typeIDensity d * (∏ p ∈ P, (1 - typeIDensity p))
    set Mb := M0 * idealTypeIDensityMul d * (∏ p ∈ P, (1 - idealTypeIDensity p))
    have h1 : |Sa - Sb| ≤ |Sa - Ma| + |Sb - Mb| + |Ma - Mb| := by
      have hs : Sa - Sb = (Sa - Ma) - (Sb - Mb) + (Ma - Mb) := by ring
      rw [hs]
      linarith [abs_add_le ((Sa - Ma) - (Sb - Mb)) (Ma - Mb), abs_sub (Sa - Ma) (Sb - Mb)]
    have hprod_a_nn : 0 ≤ ∏ p ∈ P, (1 - typeIDensity p) :=
      Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (hP_spec p hp).1).le
    have hid_nn : 0 ≤ idealTypeIDensityMul d :=
      Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
    have hMaMb : |Ma - Mb| ≤
        (coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ))) *
          ((∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) * (∏ p ∈ d.primeFactors, (6 / (p : ℝ))) +
            (24 / (Y : ℝ)) * idealTypeIDensityMul d) := by
      have hms : Ma - Mb =
          M0 * (typeIDensity d - idealTypeIDensityMul d) * (∏ p ∈ P, (1 - typeIDensity p)) +
          M0 * idealTypeIDensityMul d *
            ((∏ p ∈ P, (1 - typeIDensity p)) - (∏ p ∈ P, (1 - idealTypeIDensity p))) := by
        dsimp only [Ma, Mb]; ring
      rw [hms]
      have ht := abs_add_le
        (M0 * (typeIDensity d - idealTypeIDensityMul d) * (∏ p ∈ P, (1 - typeIDensity p)))
        (M0 * idealTypeIDensityMul d *
          ((∏ p ∈ P, (1 - typeIDensity p)) - (∏ p ∈ P, (1 - idealTypeIDensity p))))
      have heu1 := (hCeu hY hYz₀).1
      have heu2 := (hCeu hY hYz₀).2
      have hM0_prod_le : M0 * (∏ p ∈ P, (1 - typeIDensity p)) ≤
          coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) := by
        dsimp only [M0]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left heu1 (mul_nonneg coprimeLatticeDensity_one_pos.le (by positivity))
      have hM0_prod_b_le : M0 * (∏ p ∈ P, (1 - idealTypeIDensity p)) ≤
          coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) := by
        dsimp only [M0]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left heu2 (mul_nonneg coprimeLatticeDensity_one_pos.le (by positivity))
      have hterm1 : |M0 * (typeIDensity d - idealTypeIDensityMul d) * (∏ p ∈ P, (1 - typeIDensity p))| ≤
          (coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ))) *
            ((∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) * (∏ p ∈ d.primeFactors, (6 / (p : ℝ)))) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hM0_nn, abs_of_nonneg hprod_a_nn]
        have hd_bd := abs_typeIDensity_sub_idealTypeIDensityMul_le hY hd_sqf hd_cop
        calc M0 * |typeIDensity d - idealTypeIDensityMul d| * (∏ p ∈ P, (1 - typeIDensity p))
            = (M0 * (∏ p ∈ P, (1 - typeIDensity p))) * |typeIDensity d - idealTypeIDensityMul d| := by ring
          _ ≤ (coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ))) *
                ((∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) * (∏ p ∈ d.primeFactors, (6 / (p : ℝ)))) :=
              mul_le_mul hM0_prod_le hd_bd (abs_nonneg _)
                (mul_nonneg (mul_nonneg coprimeLatticeDensity_one_pos.le (by positivity))
                  (div_nonneg hCeu_pos.le (Real.log_pos (by exact_mod_cast (show 1 < z₀ - 1 by omega))).le))
      have hterm2 : |M0 * idealTypeIDensityMul d *
            ((∏ p ∈ P, (1 - typeIDensity p)) - (∏ p ∈ P, (1 - idealTypeIDensity p)))| ≤
          (coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ))) *
            ((24 / (Y : ℝ)) * idealTypeIDensityMul d) := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hM0_nn hid_nn)]
        have hp_bd := abs_prod_one_sub_typeIDensity_sub_ideal_le hY P hP_spec
        calc M0 * idealTypeIDensityMul d *
              |(∏ p ∈ P, (1 - typeIDensity p)) - (∏ p ∈ P, (1 - idealTypeIDensity p))|
            ≤ M0 * idealTypeIDensityMul d * ((∏ p ∈ P, (1 - idealTypeIDensity p)) * (24 / (Y : ℝ))) :=
              mul_le_mul_of_nonneg_left hp_bd (mul_nonneg hM0_nn hid_nn)
          _ = (M0 * (∏ p ∈ P, (1 - idealTypeIDensity p))) * ((24 / (Y : ℝ)) * idealTypeIDensityMul d) := by ring
          _ ≤ (coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ))) *
                ((24 / (Y : ℝ)) * idealTypeIDensityMul d) :=
              mul_le_mul_of_nonneg_right hM0_prod_b_le (mul_nonneg (by positivity) hid_nn)
      linarith
    linarith
  -- Bound `tail_val = 100 * exp 120 * (120 / (2 * r_top)) ^ (2 * r_top) <= 100 * exp 120 * (12000 * α) ^ r_top`.
  have htail_le :
      100 * Real.exp 120 * ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r_top) ≤
      100 * Real.exp 120 * (12000 * α) ^ r_top := by
    have hbase : (120 : ℝ) / (2 * (r_top : ℝ)) ≤ 12000 * α := by
      have hr_ge : 1 / (200 * α) ≤ (r_top : ℝ) := by
        have hfl := Nat.lt_floor_add_one (1 / (100 * α))
        have h2 : (2 : ℝ) ≤ 1 / (100 * α) := by rw [le_div_iff₀ (by positivity)]; linarith
        have : 1 / (100 * α) - 1 ≥ 1 / (200 * α) := by
          have heq : 1 / (100 * α) - 1 / (200 * α) = 1 / (200 * α) := by field_simp [hα0.ne']; ring
          have h1 : (1 : ℝ) ≤ 1 / (200 * α) := by rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        linarith
      have h2r_ge : 1 / (100 * α) ≤ 2 * (r_top : ℝ) := by
        have heq : 2 * (1 / (200 * α)) = 1 / (100 * α) := by field_simp [hα0.ne']; ring
        linarith
      have hr_pos : (0 : ℝ) < (r_top : ℝ) := by exact_mod_cast (show 0 < r_top by omega)
      calc (120 : ℝ) / (2 * (r_top : ℝ))
          ≤ 120 / (1 / (100 * α)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2r_ge
        _ = 12000 * α := by field_simp [hα0.ne']; ring
    have hle1 : 12000 * α ≤ 1 := by linarith
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r_top)
        ≤ (12000 * α) ^ (2 * r_top) := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ (12000 * α) ^ r_top := pow_le_pow_of_le_one (by positivity) hle1 (by omega)
  have hsum_tri := Finset.sum_le_sum htri
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_tri
  have hlogz0_pos : 0 < Real.log ((z₀ - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z₀ - 1 by omega))
  have htd_nn : 0 ≤ ∑ d ∈ Dset, typeIDensity d := Finset.sum_nonneg fun d _ => typeIDensity_nonneg d
  have hid_nn : 0 ≤ ∑ d ∈ Dset, idealTypeIDensityMul d :=
    Finset.sum_nonneg fun d _ => Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
  have hcomb_tail :
      coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) *
          (100 * Real.exp 120 * ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r_top)) * (∑ d ∈ Dset, typeIDensity d) +
      coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) *
          (100 * Real.exp 120 * ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r_top)) * (∑ d ∈ Dset, idealTypeIDensityMul d) ≤
      (coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ))) *
        ((100 * Real.exp 120 * (12000 * α) ^ r_top) *
          (∑ d ∈ Dset, (typeIDensity d + idealTypeIDensityMul d))) := by
    rw [Finset.sum_add_distrib]
    have hfac_nn : 0 ≤ coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) :=
      mul_nonneg (mul_nonneg coprimeLatticeDensity_one_pos.le (by positivity)) (div_nonneg hCeu_pos.le hlogz0_pos.le)
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right htail_le (add_nonneg htd_nn hid_nn)) hfac_nn
    linarith
  linarith

/-- Universal-constant multi-interval Brun upper bound for `idealDiffWeight N Y` on thin strips
    `d <= N ^ (8 / 5)` (covering `X^(1/3 +- tau)` and `X^(1/2 +- tau)` for `tau < 1/30`). -/
theorem exists_multi_brun_thin_strip_upper_ab :
    ∃ C_strip : ℝ, 0 < C_strip ∧
      ∀ {Y : ℕ}, 24 ≤ Y →
      ∀ {α : ℝ}, 0 < α → α ≤ 1 / 12000 →
      ∃ (C_rem θ : ℝ) (N₀ : ℕ), 0 < C_rem ∧ 0 < θ ∧ 16 ≤ N₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          let z₀ : ℕ := ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊
          ∀ (Dset : Finset ℕ),
            (∀ d ∈ Dset, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) ∧ Squarefree d ∧
              Nat.Coprime d (primorial Y) ∧
              ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d) →
            (∑ d ∈ Dset,
              (harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀ +
               harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀)) ≤
              (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
                (∑ d ∈ Dset, (typeIDensity d + idealTypeIDensityMul d)) +
              C_rem * (N : ℝ) ^ (2 - θ) := by
  obtain ⟨C_eu, hCeu_pos, hCeu⟩ := exists_univ_prod_one_sub_typeIDensity_le
  set C_strip : ℝ := 4 * coprimeLatticeDensity 1 * C_eu * (1 + 100 * Real.exp 120)
  have hCstrip_pos : 0 < C_strip :=
    mul_pos (mul_pos (mul_pos (by norm_num) coprimeLatticeDensity_one_pos) hCeu_pos) (by positivity)
  refine ⟨C_strip, hCstrip_pos, ?_⟩
  intro Y hY α hα0 hα1
  set z_exp : ℝ := α
  have hα_ne : α ≠ 0 := hα0.ne'
  set D_exp : ℝ := 8 / 5
  set η : ℝ := 1 / 20
  set r_top : ℕ := 120
  have hlevel : D_exp + (6 * (r_top : ℝ) + 19) * z_exp + 1 / 4 ≤ 2 - η := by
    dsimp only [D_exp, r_top, z_exp, η]
    norm_num at hα1 ⊢
    linarith
  obtain ⟨C_rem, θ, N₁, hCrem_pos, hθ_pos, hN₁16, hmaster⟩ :=
    multi_brun_sifted_master hCeu_pos hCeu hY (z_exp := z_exp) (D_exp := D_exp) (η := η)
      hα0 (by norm_num) (by norm_num) (by norm_num) le_rfl hlevel
  set N₂ : ℕ := max N₁ (max (⌈Real.exp (10 / α)⌉₊) (⌈((Y + 2 : ℕ) : ℝ) ^ (2 / α)⌉₊))
  refine ⟨2 * C_rem, θ, N₂, by positivity, hθ_pos, le_trans hN₁16 (le_max_left _ _), ?_⟩
  intro N hN z₀ Dset hDset
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := le_trans hN₁16 hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  set z_s : ℕ := ⌊(N : ℝ) ^ α⌋₊
  have hz_s_le_z0 : z_s ≤ z₀ := by
    refine Nat.floor_mono (Real.rpow_le_rpow hNpos.le ?_ hα0.le)
    have h1 : (N : ℝ) ≤ (N : ℝ) ^ 3 := le_self_pow₀ hNge1 (by norm_num)
    push_cast; nlinarith
  have hz_s_hi : (z_s : ℝ) ≤ (N : ℝ) ^ z_exp := Nat.floor_le (by positivity)
  have hz_s_lo : (N : ℝ) ^ (z_exp / 2) ≤ (z_s : ℝ) := by
    have hN_exp : Real.exp (10 / α) ≤ (N : ℝ) := by
      have h1 := Nat.le_ceil (Real.exp (10 / α))
      have h2 : ⌈Real.exp (10 / α)⌉₊ ≤ N :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
      exact le_trans h1 (by exact_mod_cast h2)
    have hpow_ge : (2 : ℝ) ≤ (N : ℝ) ^ (α / 2) := by
      have h1 : Real.exp 5 ≤ (N : ℝ) ^ (α / 2) := by
        calc Real.exp 5 = (Real.exp (10 / α)) ^ (α / 2) := by
              rw [← Real.exp_mul]; congr 1; field_simp [hα_ne]; norm_num
          _ ≤ (N : ℝ) ^ (α / 2) := Real.rpow_le_rpow (Real.exp_pos _).le hN_exp (by positivity)
      have he5 : (2 : ℝ) ≤ Real.exp 5 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact le_trans this (Real.exp_le_exp.mpr (by norm_num))
      linarith
    have hfl : (N : ℝ) ^ α - 1 ≤ (z_s : ℝ) := by linarith [Nat.lt_floor_add_one ((N : ℝ) ^ α)]
    have hprod : (N : ℝ) ^ (α / 2) * (N : ℝ) ^ (α / 2) = (N : ℝ) ^ α := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (α / 2) := Real.one_le_rpow hNge1 (by positivity)
    dsimp only [z_exp]; nlinarith
  have hYzs : Y + 2 ≤ z_s := by
    have h1 : ((Y + 2 : ℕ) : ℝ) ^ (2 / α) ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil (((Y + 2 : ℕ) : ℝ) ^ (2 / α))
      have h2 : ⌈((Y + 2 : ℕ) : ℝ) ^ (2 / α)⌉₊ ≤ N :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
      exact le_trans hceil (by exact_mod_cast h2)
    have h2 : ((Y + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (α / 2) := by
      calc ((Y + 2 : ℕ) : ℝ) = (((Y + 2 : ℕ) : ℝ) ^ (2 / α)) ^ (α / 2) := by
            rw [← Real.rpow_mul (by positivity),
              show (2 / α) * (α / 2) = 1 by field_simp [hα_ne], Real.rpow_one]
        _ ≤ (N : ℝ) ^ (α / 2) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    exact_mod_cast (le_trans h2 hz_s_lo)
  have hDset_zs : ∀ d ∈ Dset, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ D_exp ∧ Squarefree d ∧
      Nat.Coprime d (primorial Y) ∧
      ∀ p ∈ (Finset.Ico (Y + 1) z_s).filter Nat.Prime, ¬ p ∣ d := by
    intro d hd
    have ⟨h1, h2, h3, h4, h5⟩ := hDset d hd
    refine ⟨h1, h2, h3, h4, fun p hp => h5 p ?_⟩
    have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hIco).1, lt_of_lt_of_le (Finset.mem_Ico.mp hIco).2 hz_s_le_z0⟩, hpr⟩
  have ⟨hA_bd, hB_bd⟩ := hmaster N z_s hN1 hz_s_lo hz_s_hi Dset hDset_zs
  have hmono_ab : ∀ d ∈ Dset,
      harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀ +
      harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀ ≤
      harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z_s +
      harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z_s := by
    intro d _
    have hsub : harmanSiftSet (3 * N ^ 3 / d) z₀ ⊆ harmanSiftSet (3 * N ^ 3 / d) z_s := by
      intro m hm
      rw [mem_harmanSiftSet_iff] at hm ⊢
      exact ⟨hm.1, hm.2.1, fun p hp hp_lt => hm.2.2 p hp (lt_of_lt_of_le hp_lt hz_s_le_z0)⟩
    have ha_le : harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀ ≤
        harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z_s :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => aIdealWeight_nonneg N Y (d * m)
    have hb_le : harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀ ≤
        harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z_s :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => bIdealWeight_nonneg N Y (d * m)
    linarith
  -- Compare `1 / log(z_s - 1) <= 4 / (α * log N)`.
  have hlog_zs_ge : (α / 4) * Real.log (N : ℝ) ≤ Real.log ((z_s - 1 : ℕ) : ℝ) := by
    have hzs_ge4 : 4 ≤ z_s := by omega
    have hsq : (z_s : ℝ) ≤ ((z_s - 1 : ℕ) : ℝ) ^ 2 := by
      have hnat : z_s ≤ (z_s - 1) ^ 2 := by nlinarith [show z_s - 1 + 1 = z_s by omega]
      exact_mod_cast hnat
    have h1 : Real.log (z_s : ℝ) ≤ 2 * Real.log ((z_s - 1 : ℕ) : ℝ) := by
      calc Real.log (z_s : ℝ) ≤ Real.log (((z_s - 1 : ℕ) : ℝ) ^ 2) :=
            Real.log_le_log (by exact_mod_cast (show 0 < z_s by omega)) hsq
        _ = 2 * Real.log ((z_s - 1 : ℕ) : ℝ) := by rw [Real.log_pow]; ring
    have h2 : (α / 2) * Real.log (N : ℝ) ≤ Real.log (z_s : ℝ) := by
      have := Real.log_le_log (by positivity) hz_s_lo
      rwa [Real.log_rpow hNpos] at this
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog_zs_pos : 0 < Real.log ((z_s - 1 : ℕ) : ℝ) := by nlinarith
  have hCeu_div : C_eu / Real.log ((z_s - 1 : ℕ) : ℝ) ≤ 4 * C_eu / (α * Real.log (N : ℝ)) := by
    rw [div_le_div_iff₀ hlog_zs_pos (by positivity)]
    nlinarith
  set Ps := (Finset.Ico (Y + 1) z_s).filter Nat.Prime
  set M0 := coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (∏ p ∈ primeSet Y, (1 - typeIDensity p))
  have hsum_a_upper :
      ∑ d ∈ Dset, harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z_s ≤
      (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * (∑ d ∈ Dset, typeIDensity d) +
      C_rem * (N : ℝ) ^ (2 - θ) := by
    have h1 : ∀ d ∈ Dset,
        harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z_s ≤
        M0 * typeIDensity d * (∏ p ∈ Ps, (1 - typeIDensity p)) +
        |harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z_s -
          M0 * typeIDensity d * (∏ p ∈ Ps, (1 - typeIDensity p))| := fun d _ => by
      linarith [le_abs_self (harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z_s -
        M0 * typeIDensity d * (∏ p ∈ Ps, (1 - typeIDensity p)))]
    have hsum1 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib] at hsum1
    have hmain_a : ∑ d ∈ Dset, M0 * typeIDensity d * (∏ p ∈ Ps, (1 - typeIDensity p)) ≤
        coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z_s - 1 : ℕ) : ℝ)) *
          (∑ d ∈ Dset, typeIDensity d) := by
      have heq : ∑ d ∈ Dset, M0 * typeIDensity d * (∏ p ∈ Ps, (1 - typeIDensity p)) =
          coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
            ((∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ Ps, (1 - typeIDensity p))) *
            (∑ d ∈ Dset, typeIDensity d) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by dsimp only [M0]; ring
      rw [heq]
      have htd_nn : 0 ≤ ∑ d ∈ Dset, typeIDensity d := Finset.sum_nonneg fun d _ => typeIDensity_nonneg d
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hCeu hY hYzs).1 (mul_nonneg coprimeLatticeDensity_one_pos.le (by positivity))) htd_nn
    have htail_le1 : ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r_top) ≤ 1 :=
      pow_le_one₀ (by positivity) (by dsimp only [r_top]; norm_num)
    have htd_nn : 0 ≤ ∑ d ∈ Dset, typeIDensity d := Finset.sum_nonneg fun d _ => typeIDensity_nonneg d
    have hA_bd' : ∑ d ∈ Dset,
        |harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z_s -
          M0 * typeIDensity d * (∏ p ∈ Ps, (1 - typeIDensity p))| ≤
        coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z_s - 1 : ℕ) : ℝ)) *
          (100 * Real.exp 120) * (∑ d ∈ Dset, typeIDensity d) + C_rem * (N : ℝ) ^ (2 - θ) := by
      have h1 : 100 * Real.exp 120 * ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r_top) ≤ 100 * Real.exp 120 := by
        simpa using mul_le_mul_of_nonneg_left htail_le1 (show 0 ≤ 100 * Real.exp 120 by positivity)
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1
          (mul_nonneg (mul_nonneg coprimeLatticeDensity_one_pos.le (sq_nonneg (N : ℝ)))
            (div_nonneg hCeu_pos.le hlog_zs_pos.le))) htd_nn
      linarith
    have hfac : coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z_s - 1 : ℕ) : ℝ)) *
          (1 + 100 * Real.exp 120) * (∑ d ∈ Dset, typeIDensity d) ≤
        (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * (∑ d ∈ Dset, typeIDensity d) := by
      have hmul := mul_le_mul_of_nonneg_left hCeu_div (mul_nonneg coprimeLatticeDensity_one_pos.le (sq_nonneg (N : ℝ)))
      have hmul2 := mul_le_mul_of_nonneg_right hmul (show 0 ≤ 1 + 100 * Real.exp 120 by positivity)
      have hmul3 := mul_le_mul_of_nonneg_right hmul2 htd_nn
      have hrhs_eq : coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (4 * C_eu / (α * Real.log (N : ℝ))) *
            (1 + 100 * Real.exp 120) * (∑ d ∈ Dset, typeIDensity d) =
          (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * (∑ d ∈ Dset, typeIDensity d) := by
        dsimp only [C_strip]; field_simp [hα0.ne', hlogN_pos.ne']
      linarith
    linarith
  have hsum_b_upper :
      ∑ d ∈ Dset, harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z_s ≤
      (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * (∑ d ∈ Dset, idealTypeIDensityMul d) +
      C_rem * (N : ℝ) ^ (2 - θ) := by
    have h1 : ∀ d ∈ Dset,
        harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z_s ≤
        M0 * idealTypeIDensityMul d * (∏ p ∈ Ps, (1 - idealTypeIDensity p)) +
        |harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z_s -
          M0 * idealTypeIDensityMul d * (∏ p ∈ Ps, (1 - idealTypeIDensity p))| := fun d _ => by
      linarith [le_abs_self (harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z_s -
        M0 * idealTypeIDensityMul d * (∏ p ∈ Ps, (1 - idealTypeIDensity p)))]
    have hsum1 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib] at hsum1
    have hid_nn : 0 ≤ ∑ d ∈ Dset, idealTypeIDensityMul d :=
      Finset.sum_nonneg fun d _ => Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
    have hmain_b : ∑ d ∈ Dset, M0 * idealTypeIDensityMul d * (∏ p ∈ Ps, (1 - idealTypeIDensity p)) ≤
        coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z_s - 1 : ℕ) : ℝ)) *
          (∑ d ∈ Dset, idealTypeIDensityMul d) := by
      have heq : ∑ d ∈ Dset, M0 * idealTypeIDensityMul d * (∏ p ∈ Ps, (1 - idealTypeIDensity p)) =
          coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
            ((∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ Ps, (1 - idealTypeIDensity p))) *
            (∑ d ∈ Dset, idealTypeIDensityMul d) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by dsimp only [M0]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hCeu hY hYzs).2 (mul_nonneg coprimeLatticeDensity_one_pos.le (by positivity))) hid_nn
    have htail_le1 : ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r_top) ≤ 1 :=
      pow_le_one₀ (by positivity) (by dsimp only [r_top]; norm_num)
    have hB_bd' : ∑ d ∈ Dset,
        |harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z_s -
          M0 * idealTypeIDensityMul d * (∏ p ∈ Ps, (1 - idealTypeIDensity p))| ≤
        coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z_s - 1 : ℕ) : ℝ)) *
          (100 * Real.exp 120) * (∑ d ∈ Dset, idealTypeIDensityMul d) + C_rem * (N : ℝ) ^ (2 - θ) := by
      have h1 : 100 * Real.exp 120 * ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r_top) ≤ 100 * Real.exp 120 := by
        simpa using mul_le_mul_of_nonneg_left htail_le1 (show 0 ≤ 100 * Real.exp 120 by positivity)
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1
          (mul_nonneg (mul_nonneg coprimeLatticeDensity_one_pos.le (sq_nonneg (N : ℝ)))
            (div_nonneg hCeu_pos.le hlog_zs_pos.le))) hid_nn
      linarith
    have hfac : coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z_s - 1 : ℕ) : ℝ)) *
          (1 + 100 * Real.exp 120) * (∑ d ∈ Dset, idealTypeIDensityMul d) ≤
        (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * (∑ d ∈ Dset, idealTypeIDensityMul d) := by
      have hmul := mul_le_mul_of_nonneg_left hCeu_div (mul_nonneg coprimeLatticeDensity_one_pos.le (sq_nonneg (N : ℝ)))
      have hmul2 := mul_le_mul_of_nonneg_right hmul (show 0 ≤ 1 + 100 * Real.exp 120 by positivity)
      have hmul3 := mul_le_mul_of_nonneg_right hmul2 hid_nn
      have hrhs_eq : coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (4 * C_eu / (α * Real.log (N : ℝ))) *
            (1 + 100 * Real.exp 120) * (∑ d ∈ Dset, idealTypeIDensityMul d) =
          (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * (∑ d ∈ Dset, idealTypeIDensityMul d) := by
        dsimp only [C_strip]; field_simp [hα0.ne', hlogN_pos.ne']
      linarith
    linarith
  have hsum_ab := Finset.sum_le_sum hmono_ab
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_ab
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  dsimp only [z_exp]
  linarith

/-- Universal-constant multi-interval Brun upper bound for `idealDiffWeight N Y` on thin strips
    `d <= N ^ (8 / 5)`. -/
theorem exists_multi_brun_thin_strip_upper :
    ∃ C_strip : ℝ, 0 < C_strip ∧
      ∀ {Y : ℕ}, 24 ≤ Y →
      ∀ {α : ℝ}, 0 < α → α ≤ 1 / 12000 →
      ∃ (C_rem θ : ℝ) (N₀ : ℕ), 0 < C_rem ∧ 0 < θ ∧ 16 ≤ N₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          let z₀ : ℕ := ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊
          ∀ (Dset : Finset ℕ),
            (∀ d ∈ Dset, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) ∧ Squarefree d ∧
              Nat.Coprime d (primorial Y) ∧
              ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d) →
            (∑ d ∈ Dset,
              |harmanSiftSum (3 * N ^ 3 / d) (fun m => idealDiffWeight N Y (d * m)) z₀|) ≤
              (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
                (∑ d ∈ Dset, (typeIDensity d + idealTypeIDensityMul d)) +
              C_rem * (N : ℝ) ^ (2 - θ) := by
  obtain ⟨C_strip, hCstrip, hab⟩ := exists_multi_brun_thin_strip_upper_ab
  refine ⟨C_strip, hCstrip, fun {Y} hY {α} hα0 hα1 => ?_⟩
  obtain ⟨C_rem, θ, N₀, hCrem, hθ, hN₀, hbd⟩ := hab hY hα0 hα1
  refine ⟨C_rem, θ, N₀, hCrem, hθ, hN₀, fun N hN Dset hDset => ?_⟩
  set z₀ : ℕ := ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊
  refine le_trans ?_ (hbd N hN Dset hDset)
  refine Finset.sum_le_sum fun d _ => ?_
  have hdiff : harmanSiftSum (3 * N ^ 3 / d) (fun m => idealDiffWeight N Y (d * m)) z₀ =
      harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀ -
      harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀ := by
    unfold harmanSiftSum idealDiffWeight; rw [Finset.sum_sub_distrib]
  rw [hdiff]
  have ha_nn : 0 ≤ harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀ :=
    Finset.sum_nonneg fun m _ => aIdealWeight_nonneg N Y (d * m)
  have hb_nn : 0 ≤ harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀ :=
    Finset.sum_nonneg fun m _ => bIdealWeight_nonneg N Y (d * m)
  have h1 := abs_sub (harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀)
    (harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀)
  rw [abs_of_nonneg ha_nn, abs_of_nonneg hb_nn] at h1
  exact h1

end

end HeathBrown2001

