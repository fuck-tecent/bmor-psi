import Conjectures.TriangleLogSaving.K072.Helpers

open scoped BigOperators
open MeasureTheory Set

namespace K072Proof

private lemma main_bound {N : ℝ} (hN : Real.exp 20 ≤ N) :
    let L : ℝ := L_of N
    let b : ℝ := b_of N
    let γ : ℕ → ℝ := γ_of N
    let ρ : ℝ → ℝ := ρ_of N
    let S : Finset ℕ := S_of N
    let H : ℕ → ℕ → ℂ := fun i j =>
      (Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) *
        Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) /
        Complex.Gamma ((2 : ℂ) + Complex.I * ((γ i + γ j : ℝ) : ℂ))) *
      Complex.exp (Complex.I * (((γ i + γ j) * Real.log N : ℝ) : ℂ))
    |2 * (∑ i ∈ S, ∑ j ∈ S, H i j * ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ)).re
      - (L ^ 2 / (2 * Real.pi)) * (∫ u in Icc (10 : ℝ) b, (ρ u) ^ 2 / u)| ≤ 14 * L ^ 2 := by
  intro L b γ ρ S H
  obtain ⟨hL19, _, _, _, _⟩ := S_eq_Icc_and_bounds hN
  have hLpos : 0 < L := by linarith
  have hN2 : 2 < N := by
    have : (2 : ℝ) < Real.exp 20 := by have := Real.add_one_le_exp (20 : ℝ); linarith
    linarith
  let g : ℝ × ℝ → ℂ := fun p =>
    Gfun N p.1 * Gfun N p.2 * ((Real.exp ((p.1 + p.2) / 2) : ℝ) : ℂ)
  have hg_expand : ∀ p : ℝ × ℝ,
      g p = ∑ i ∈ S, ∑ j ∈ S, ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ) *
        Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) * (p.1 : ℂ) +
          ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) * (p.2 : ℂ)) := by
    intro p
    dsimp only [g, Gfun, S, ρ, γ]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp_split : Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ_of N i : ℂ)) * (p.1 : ℂ) +
        ((1 / 2 : ℂ) + Complex.I * (γ_of N j : ℂ)) * (p.2 : ℂ)) =
        Complex.exp (Complex.I * ((γ_of N i * p.1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((γ_of N j * p.2 : ℝ) : ℂ)) *
        ((Real.exp ((p.1 + p.2) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp_split]
    push_cast; ring
  have hg_norm : ∀ p : ℝ × ℝ, ‖g p‖ = ‖Gfun N p.1‖ * ‖Gfun N p.2‖ * Real.exp ((p.1 + p.2) / 2) := by
    intro p
    dsimp only [g]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hint_pair_D1 : ∀ i j : ℕ, IntegrableOn
      (fun p : ℝ × ℝ => ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ) *
        Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) * (p.1 : ℂ) +
          ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) * (p.2 : ℂ))) D1 := fun i j =>
    (integrableOn_exp_pair_D1 _ _ (by simp) (by simp)).const_mul _
  have hint_pair_D2 : ∀ i j : ℕ, IntegrableOn
      (fun p : ℝ × ℝ => ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ) *
        Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) * (p.1 : ℂ) +
          ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) * (p.2 : ℂ))) (D2 L) := fun i j => by
    have hbase : IntegrableOn
        (fun p : ℝ × ℝ => Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) * (p.1 : ℂ) +
          ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) * (p.2 : ℂ))) (D2 L) := by
      refine (integrableOn_exp_half_D2 hLpos).mono' ?_ (ae_of_all _ fun p => ?_)
      · exact (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
           (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).aestronglyMeasurable
      · rw [Complex.norm_exp]
        have hre : (((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) * (p.1 : ℂ) +
            ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) * (p.2 : ℂ)).re = (p.1 + p.2) / 2 := by
          simp; ring
        rw [hre]
    exact hbase.const_mul _
  have hg_eq : g = fun p : ℝ × ℝ => ∑ i ∈ S, ∑ j ∈ S, ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ) *
      Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) * (p.1 : ℂ) +
        ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) * (p.2 : ℂ)) := funext hg_expand
  have hint_g_D1 : IntegrableOn g D1 := by
    rw [hg_eq]
    exact integrable_finsetSum S fun i _ => integrable_finsetSum S fun j _ => hint_pair_D1 i j
  have hint_g_D2 : IntegrableOn g (D2 L) := by
    rw [hg_eq]
    exact integrable_finsetSum S fun i _ => integrable_finsetSum S fun j _ => hint_pair_D2 i j
  -- Step 1: 2 * Re(∑ H i j ρ_i ρ_j) = -(∫_{D1} g).im
  have hlhs_eq : 2 * (∑ i ∈ S, ∑ j ∈ S, H i j * ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ)).re =
      -(∫ p in D1, g p).im := by
    have hsum_eq : ∑ i ∈ S, ∑ j ∈ S, H i j * ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ) =
        (Complex.I / 2) * ∫ p in D1, g p := by
      have hterm : ∀ i ∈ S, ∀ j ∈ S,
          H i j * ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ) =
          (Complex.I / 2) * ∫ p in D1, ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ) *
            Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) * (p.1 : ℂ) +
              ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) * (p.2 : ℂ)) := fun i _ j _ => by
        dsimp only [H, γ]
        rw [integral_const_mul, H_eq_D1_integral hN2 i j]
        ring
      calc ∑ i ∈ S, ∑ j ∈ S, H i j * ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ)
          = ∑ i ∈ S, ∑ j ∈ S, (Complex.I / 2) * ∫ p in D1, ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ) *
              Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) * (p.1 : ℂ) +
                ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) * (p.2 : ℂ)) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
        _ = (Complex.I / 2) * ∑ i ∈ S, ∑ j ∈ S, ∫ p in D1, ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ) *
              Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) * (p.1 : ℂ) +
                ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) * (p.2 : ℂ)) := by
            simp_rw [← Finset.mul_sum]
        _ = (Complex.I / 2) * ∫ p in D1, g p := by
            congr 1
            simp_rw [hg_expand]
            rw [integral_finsetSum S fun i _ => integrable_finsetSum S fun j _ => hint_pair_D1 i j]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_finsetSum S fun j _ => hint_pair_D1 i j]
    rw [hsum_eq]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  -- Step 2: -(∫_{D2 L} g).im = J0
  have hJ0_eq : -(∫ p in D2 L, g p).im =
      L * ∑ k ∈ S, (ρ (γ k)) ^ 2 * (4 * γ k / (1 + 4 * (γ k) ^ 2)) := by
    have hint_eval : ∫ p in D2 L, g p =
        ∑ k ∈ S, (((ρ (γ k)) ^ 2 : ℝ) : ℂ) * ((L : ℂ) / ((1 / 2 : ℂ) + Complex.I * (γ k : ℂ))) := by
      simp_rw [hg_expand]
      rw [integral_finsetSum S fun i _ => integrable_finsetSum S fun j _ => hint_pair_D2 i j]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_finsetSum S fun j _ => hint_pair_D2 i j]
      have hterm : ∀ j ∈ S,
          ∫ p in D2 L, ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ) *
            Complex.exp (((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) * (p.1 : ℂ) +
              ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) * (p.2 : ℂ)) =
          if j = i then (((ρ (γ i)) ^ 2 : ℝ) : ℂ) * ((L : ℂ) / ((1 / 2 : ℂ) + Complex.I * (γ i : ℂ))) else 0 := by
        intro j _
        rw [integral_const_mul, orthogonality_D2_pair hN2 i j]
        by_cases hij : j = i
        · subst hij; dsimp only [L, γ]; simp [sq]
        · have hji : i ≠ j := Ne.symm hij
          simp [hij, hji]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S i]
      simp only [hi, ↓reduceIte]
    rw [hint_eval, Complex.im_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hden_ne : (1 / 4 : ℝ) + (γ k) ^ 2 ≠ 0 := by positivity
    have hdiv_im : ((L : ℂ) / ((1 / 2 : ℂ) + Complex.I * (γ k : ℂ))).im =
        -(L * (4 * γ k / (1 + 4 * (γ k) ^ 2))) := by
      have hnorm : Complex.normSq ((1 / 2 : ℂ) + Complex.I * (γ k : ℂ)) = 1 / 4 + (γ k) ^ 2 := by
        simp [Complex.normSq_apply]; ring
      have hre : ((1 / 2 : ℂ) + Complex.I * (γ k : ℂ)).re = 1 / 2 := by simp
      have him : ((1 / 2 : ℂ) + Complex.I * (γ k : ℂ)).im = γ k := by simp
      rw [Complex.div_im, hnorm, hre, him, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hden_ne, (show 1 + 4 * (γ k) ^ 2 ≠ 0 by positivity)]
      ring
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hdiv_im]
    ring
  -- Step 3: |-(∫_{D1} g).im - (-(∫_{D2 L} g).im)| ≤ 8 * L^2
  have hD1_D2 : |-(∫ p in D1, g p).im - (-(∫ p in D2 L, g p).im)| ≤ 8 * L ^ 2 := by
    have hsplit1 : ∫ p in D1, g p = (∫ p in D1 ∩ D2 L, g p) + (∫ p in D1 \ D2 L, g p) := by
      rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (measurableSet_D1.diff (measurableSet_D2 L))
        (hint_g_D1.mono_set inter_subset_left) (hint_g_D1.mono_set sdiff_subset),
        inter_union_sdiff]
    have hsplit2 : ∫ p in D2 L, g p = (∫ p in D1 ∩ D2 L, g p) + (∫ p in D2 L \ D1, g p) := by
      rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_left)
        ((measurableSet_D2 L).diff measurableSet_D1)
        (hint_g_D2.mono_set inter_subset_right) (hint_g_D2.mono_set sdiff_subset),
        inter_comm, inter_union_sdiff]
    have hsub : (∫ p in D1, g p) - (∫ p in D2 L, g p) =
        (∫ p in D1 \ D2 L, g p) - (∫ p in D2 L \ D1, g p) := by
      rw [hsplit1, hsplit2]; ring
    have him_le : |-(∫ p in D1, g p).im - (-(∫ p in D2 L, g p).im)| ≤
        ‖(∫ p in D1, g p) - (∫ p in D2 L, g p)‖ := by
      rw [show -(∫ p in D1, g p).im - (-(∫ p in D2 L, g p).im) = -((∫ p in D1, g p) - (∫ p in D2 L, g p)).im by
        simp [Complex.sub_im]; ring, abs_neg]
      exact Complex.abs_im_le_norm _
    have h1 := err_D1_sdiff_D2_le hN
    have h2 := err_D2_sdiff_D1_le hN
    calc |-(∫ p in D1, g p).im - (-(∫ p in D2 L, g p).im)|
        ≤ ‖(∫ p in D1 \ D2 L, g p) - (∫ p in D2 L \ D1, g p)‖ := by rwa [hsub] at him_le
      _ ≤ ‖∫ p in D1 \ D2 L, g p‖ + ‖∫ p in D2 L \ D1, g p‖ := norm_sub_le _ _
      _ ≤ (∫ p in D1 \ D2 L, ‖g p‖) + (∫ p in D2 L \ D1, ‖g p‖) := by
          exact add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
      _ ≤ 2 * L ^ 2 + 6 * L ^ 2 := by
          simp_rw [hg_norm]
          exact add_le_add h1 h2
      _ = 8 * L ^ 2 := by ring
  -- Step 4: Combine with J0_vs_riemann_le and riemann_vs_integral_le
  have hJ_R := J0_vs_riemann_le hN
  have hR_I := riemann_vs_integral_le hN
  rw [hlhs_eq]
  rw [hJ0_eq] at hD1_D2
  have htri1 : |-(∫ p in D1, g p).im - (L ^ 2 / (2 * Real.pi)) * (∫ u in Icc (10 : ℝ) b, (ρ u) ^ 2 / u)| ≤
      |-(∫ p in D1, g p).im - L * ∑ k ∈ S, (ρ (γ k)) ^ 2 * (4 * γ k / (1 + 4 * (γ k) ^ 2))| +
      |L * ∑ k ∈ S, (ρ (γ k)) ^ 2 * (4 * γ k / (1 + 4 * (γ k) ^ 2)) - L * ∑ k ∈ S, (ρ (γ k)) ^ 2 / γ k| +
      |L * ∑ k ∈ S, (ρ (γ k)) ^ 2 / γ k - (L ^ 2 / (2 * Real.pi)) * (∫ u in Icc (10 : ℝ) b, (ρ u) ^ 2 / u)| := by
    have h1 := abs_sub_le (-(∫ p in D1, g p).im)
      (L * ∑ k ∈ S, (ρ (γ k)) ^ 2 * (4 * γ k / (1 + 4 * (γ k) ^ 2)))
      ((L ^ 2 / (2 * Real.pi)) * (∫ u in Icc (10 : ℝ) b, (ρ u) ^ 2 / u))
    have h2 := abs_sub_le (L * ∑ k ∈ S, (ρ (γ k)) ^ 2 * (4 * γ k / (1 + 4 * (γ k) ^ 2)))
      (L * ∑ k ∈ S, (ρ (γ k)) ^ 2 / γ k)
      ((L ^ 2 / (2 * Real.pi)) * (∫ u in Icc (10 : ℝ) b, (ρ u) ^ 2 / u))
    linarith
  linarith

end K072Proof

theorem Conjectures.TriangleLogSaving.K072 : (∀ ε : ℝ, 0 < ε →
  ∃ N0 : ℝ, Real.exp 20 ≤ N0 ∧
    ∀ N : ℝ, N0 ≤ N →
      let L : ℝ := Real.log (N / 2)
      let b : ℝ := Real.sqrt (N / 2) / L
      let γ : ℕ → ℝ := fun i => 2 * Real.pi * ((i : ℝ) + 1 / 8) / L
      let ρ : ℝ → ℝ := fun u => Real.log (u / (2 * Real.pi)) / L
      let S : Finset ℕ := (Finset.range (⌊b * L / (2 * Real.pi)⌋₊ + 2)).filter
        (fun i => 10 ≤ γ i ∧ γ i ≤ b)
      let H : ℕ → ℕ → ℂ := fun i j =>
        (Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) *
          Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) /
          Complex.Gamma ((2 : ℂ) + Complex.I * ((γ i + γ j : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (((γ i + γ j) * Real.log N : ℝ) : ℂ))
      |2 * (∑ i ∈ S, ∑ j ∈ S, H i j * ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ)).re
        - (L ^ 2 / (2 * Real.pi)) * (∫ u in Set.Icc (10 : ℝ) b, (ρ u) ^ 2 / u)|
        ≤ ε * L ^ 3) := by
  intro ε hε
  refine ⟨max (Real.exp 20) (2 * Real.exp (14 / ε)), le_max_left _ _, ?_⟩
  intro N hN L b γ ρ S H
  have hN20 : Real.exp 20 ≤ N := (le_max_left _ _).trans hN
  have hNε : 2 * Real.exp (14 / ε) ≤ N := (le_max_right _ _).trans hN
  have hL_ge : 14 / ε ≤ L := by
    dsimp only [L]
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos (14 / ε)])]
    linarith
  have h14 : 14 ≤ ε * L := by
    have := (div_le_iff₀ hε).mp hL_ge
    linarith
  have hbd := K072Proof.main_bound hN20
  dsimp only [K072Proof.L_of, K072Proof.b_of, K072Proof.γ_of, K072Proof.ρ_of, K072Proof.S_of] at hbd
  calc |2 * (∑ i ∈ S, ∑ j ∈ S, H i j * ((ρ (γ i) * ρ (γ j) : ℝ) : ℂ)).re
        - (L ^ 2 / (2 * Real.pi)) * (∫ u in Set.Icc (10 : ℝ) b, (ρ u) ^ 2 / u)|
      ≤ 14 * L ^ 2 := hbd
    _ ≤ (ε * L) * L ^ 2 := mul_le_mul_of_nonneg_right h14 (sq_nonneg L)
    _ = ε * L ^ 3 := by ring
