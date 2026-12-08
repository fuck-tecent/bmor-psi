import Mathlib

theorem Conjectures.Goldbach.KcOmegaDirichletPolyLarge : (by
  classical
  exact
    ∀ K η : ℝ, 1 ≤ K → 0 < η → η ≤ 1 → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      let L : ℝ := Real.log X
      ∀ B' P : ℝ, (4 * K + 5) / η ≤ B' → L^B' ≤ P → P ≤ X →
      ∀ c : ℕ → ℂ, (∀ r : ℕ, Nat.Prime r → P < (r:ℝ) → (r:ℝ) ≤ 2 * P → ‖c r‖ ≤ 1) →
      ∀ a b : ℝ, b - a ≤ 5 * X^2 →
        MeasureTheory.volume.real {t : ℝ | a ≤ t ∧ t ≤ b ∧ ‖∑ r ∈ (Finset.range (Nat.floor (2 * P) + 1)).filter (fun r => Nat.Prime r ∧ P < (r:ℝ) ∧ (r:ℝ) ≤ 2 * P), c r * Complex.exp (-(1 + Complex.I * (t:ℂ)) * (Real.log (r:ℝ) : ℂ))‖ > L^(-K)} ≤ X^η) := by
  classical
  intro K η hK hη hη1
  obtain ⟨X0, hX0⟩ := choose_moment K η 17 hK hη hη1 (by norm_num)
  refine ⟨X0, ?_⟩
  intro X hX
  dsimp only
  intro B P hB hBP hPX c hc a b hlen
  obtain ⟨k, hP, hL, hk, hfinal⟩ := hX0 X hX B P hB hBP hPX
  have hXpos : 0 < X := zero_lt_one.trans_le (hP.trans hPX)
  let S := (Finset.range (Nat.floor (2 * P) + 1)).filter
    (fun r => Nat.Prime r ∧ P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P)
  have hS (r : ℕ) (hr : r ∈ S) := (Finset.mem_filter.mp hr).2
  let M : ℝ → ℂ := fun t => ∑ r ∈ S, c r * Complex.exp
    (-(1 + Complex.I * (t : ℂ)) * (Real.log (r : ℝ) : ℂ))
  let q := (Real.log X) ^ (-K)
  change MeasureTheory.volume.real {t : ℝ | a ≤ t ∧ t ≤ b ∧ ‖M t‖ > q} ≤ X ^ η
  by_cases hab : a ≤ b
  · -- Conjugation puts the phase in the sign convention of the mean-square estimate.
    let d : ℕ → ℂ := fun r => starRingEnd ℂ (c r) / (r : ℂ)
    have hnorm (t : ℝ) : ‖M t‖ = ‖∑ r ∈ S, d r * (r : ℂ) ^ (Complex.I * (t : ℂ))‖ := by
      rw [← Complex.norm_conj (M t)]
      congr 1
      unfold M
      rw [map_sum]
      exact Finset.sum_congr rfl (fun r hr => conjugate_prime_term r (hS r hr).1 (c r) t)
    have hmass : (∑ r ∈ S, ‖d r‖ ^ 2) ≤ 2 / P :=
      coefficient_mass S P hP hS c (fun r hr => hc r (hS r hr).1 (hS r hr).2.1 (hS r hr).2.2)
    obtain ⟨A, hA, hAsq⟩ := moment_expansion S (fun r hr => (hS r hr).1) k P hP
      (fun r hr => (hS r hr).2.2) d
    let U := (2 * P) ^ k
    have hU : 1 ≤ U := one_le_pow₀ (by linarith only [hP] : 1 ≤ 2 * P)
    have havg := dirichlet_mean_square a (b - a) U (sub_nonneg.mpr hab) hU A
    rw [show a + (b - a) = b by ring] at havg
    have hm (t : ℝ) : ‖M t‖ ^ (2 * k) =
        ‖∑ n ∈ Finset.Icc 1 (Nat.floor U), A n * (n : ℂ) ^ (Complex.I * (t : ℂ))‖ ^ 2 := by
      rw [hnorm, Nat.mul_comm, pow_mul, ← norm_pow, hA]
    have hcont : Continuous M := by unfold M; fun_prop
    -- Markov bounds the exceptional set by the integral of the chosen moment.
    have hq : 0 < q := Real.rpow_pos_of_pos hL _
    have hpos : 0 < q ^ (2 * k) := pow_pos hq _
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ ∫ t in Set.Icc a b, ‖M t‖ ^ (2 * k) := markov_on_interval a b q hq.le M hcont k
      _ = ∫ t in Set.Icc a b,
          ‖∑ n ∈ Finset.Icc 1 (Nat.floor U), A n * (n : ℂ) ^ (Complex.I * (t : ℂ))‖ ^ 2 := by
            simp_rw [hm]
      _ ≤ _ := havg
      _ ≤ (b - a + 12 * U) * ((k.factorial : ℝ) * (2 / P) ^ k) := by
        have hdiff : 0 ≤ b - a := sub_nonneg.mpr hab
        apply mul_le_mul_of_nonneg_left _ (by linarith only [hdiff, hU])
        exact hAsq.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hmass _) (by positivity))
      _ ≤ 17 * (4 * (k : ℝ)) ^ k := moment_bound k P X (b - a) hP hlen hk
      _ ≤ _ := hfinal
  · have he : {t : ℝ | a ≤ t ∧ t ≤ b ∧ ‖M t‖ > q} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact hab (ht.1.trans ht.2.1)
    rw [he]
    simpa using (Real.rpow_nonneg hXpos.le η)
where
  -- Mean-value estimate adapted from KcShiftLem42DirichletMeanValue by l1ssandra.

  cpow_I_mul_eq_exp {u : ℕ} (hu : 1 ≤ u) (τ : ℝ) :
      (u : ℂ) ^ (Complex.I * (τ : ℂ)) =
        Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (τ : ℂ)) := by
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
    have hu_ne : (u : ℂ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
    rw [Complex.cpow_def_of_ne_zero hu_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hu_pos.le]
    congr 1
    ring

  integral_exp_I_mul_bound {a b ξ : ℝ} (hξ : ξ ≠ 0) :
      ‖∫ t in a..b, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))‖ ≤ 2 / |ξ| := open MeasureTheory in by
    have hIξ : Complex.I * (ξ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) / (Complex.I * (ξ : ℂ)))
          (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => Complex.I * (ξ : ℂ) * (x : ℂ)) (Complex.I * (ξ : ℂ)) t := by
        simpa using h1.const_mul (Complex.I * (ξ : ℂ))
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)))
          (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * (Complex.I * (ξ : ℂ))) t := h2.cexp
      simpa [mul_div_cancel_right₀ _ hIξ] using h3.div_const (Complex.I * (ξ : ℂ))
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) volume a b :=
      (Continuous.intervalIntegrable (by fun_prop) a b)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← sub_div, norm_div,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb : ‖Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ))‖ = 1 := by
      rw [show Complex.I * (ξ : ℂ) * (b : ℂ) = ((ξ * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (ξ * b)
    have ha : ‖Complex.exp (Complex.I * (ξ : ℂ) * (a : ℂ))‖ = 1 := by
      rw [show Complex.I * (ξ : ℂ) * (a : ℂ) = ((ξ * a : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (ξ * a)
    have htri : ‖Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ)) -
        Complex.exp (Complex.I * (ξ : ℂ) * (a : ℂ))‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp (Complex.I * (ξ : ℂ) * (b : ℂ))‖ +
            ‖Complex.exp (Complex.I * (ξ : ℂ) * (a : ℂ))‖ := norm_sub_le _ _
        _ = 2 := by rw [hb, ha]; norm_num
    exact div_le_div_of_nonneg_right htri (abs_nonneg ξ)

  log_diff_ge {u v : ℕ} {U : ℝ} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v)
      (huU : (u : ℝ) ≤ U) (hvU : (v : ℝ) ≤ U) (huv : u ≠ v) :
      ((Nat.dist u v : ℕ) : ℝ) / U ≤ |Real.log (u : ℝ) - Real.log (v : ℝ)| := by
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
    have hU_pos : (0 : ℝ) < U := lt_of_lt_of_le hu_pos huU
    suffices hlt : ∀ {a b : ℕ}, 1 ≤ a → a < b → (b : ℝ) ≤ U →
        ((b - a : ℕ) : ℝ) / U ≤ Real.log (b : ℝ) - Real.log (a : ℝ) by
      rcases lt_or_gt_of_ne huv with h | h
      · have hle : Real.log (u : ℝ) ≤ Real.log (v : ℝ) :=
          Real.log_le_log hu_pos (by exact_mod_cast h.le)
        rw [abs_of_nonpos (by linarith), neg_sub, Nat.dist_eq_sub_of_le h.le]
        exact hlt hu1 h hvU
      · have hle : Real.log (v : ℝ) ≤ Real.log (u : ℝ) :=
          Real.log_le_log hv_pos (by exact_mod_cast h.le)
        rw [abs_of_nonneg (by linarith), Nat.dist_eq_sub_of_le_right h.le]
        exact hlt hv1 h huU
    intro a b ha hab hbU
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hlog : 1 - ((b : ℝ) / (a : ℝ))⁻¹ ≤ Real.log ((b : ℝ) / (a : ℝ)) :=
      Real.one_sub_inv_le_log_of_pos (div_pos hb_pos ha_pos)
    rw [Real.log_div hb_pos.ne' ha_pos.ne', inv_div] at hlog
    have h1 : 1 - (a : ℝ) / (b : ℝ) = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
      rw [Nat.cast_sub hab.le]
      field_simp [hb_pos.ne']
    have h2 : ((b - a : ℕ) : ℝ) / U ≤ ((b - a : ℕ) : ℝ) / (b : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb_pos hbU
    linarith

  sum_inv_cube_le (N : ℕ) :
      ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 3) ≤ 2 := by
    suffices h : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 3) ≤ 2 - 1 / (n : ℝ) by
      by_cases hN : N = 0
      · subst hN; simp
      · have h1 := h N (by omega)
        have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        linarith
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; norm_num
      · have hm1 : 1 ≤ m := by omega
        have ihm := ih hm1
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 3) ≤
            1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          have hdiff : (1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [hm_pos.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]
            ring
          rw [hdiff]
          apply one_div_le_one_div_of_le (by positivity)
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          nlinarith [sq_nonneg ((m : ℝ) + 1)]
        linarith

  sum_inv_dist_cube_le {N u : ℕ} (hu : u ∈ Finset.Icc 1 N) :
      ∑ v ∈ (Finset.Icc 1 N).erase u, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 ≤ 4 := by
    let Slt := ((Finset.Icc 1 N).erase u).filter (fun v => v < u)
    let Sgt := ((Finset.Icc 1 N).erase u).filter (fun v => ¬ v < u)
    have hsplit : ∑ v ∈ (Finset.Icc 1 N).erase u, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 =
        (∑ v ∈ Slt, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3) +
        (∑ v ∈ Sgt, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hlt_le : ∑ v ∈ Slt, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 ≤ 2 := by
      have heq : ∑ v ∈ Slt, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 =
          ∑ k ∈ Slt.image (fun v => u - v), (1 : ℝ) / (k : ℝ) ^ 3 := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro v hv
          simp only [Slt, Finset.mem_filter] at hv
          rw [Nat.dist_eq_sub_of_le_right hv.2.le]
        · intro v1 hv1 v2 hv2 h
          have hv1' : v1 < u := (Finset.mem_filter.mp hv1).2
          have hv2' : v2 < u := (Finset.mem_filter.mp hv2).2
          dsimp only at h
          omega
      have hsub : Slt.image (fun v => u - v) ⊆ Finset.Icc 1 N := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
        simp only [Slt, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hv
        simp only [Finset.mem_Icc] at hu ⊢
        omega
      rw [heq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_inv_cube_le N)
    have hgt_le : ∑ v ∈ Sgt, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 ≤ 2 := by
      have heq : ∑ v ∈ Sgt, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 =
          ∑ k ∈ Sgt.image (fun v => v - u), (1 : ℝ) / (k : ℝ) ^ 3 := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro v hv
          simp only [Sgt, Finset.mem_filter, Finset.mem_erase] at hv
          rw [Nat.dist_eq_sub_of_le (by omega)]
        · intro v1 hv1 v2 hv2 h
          have hv1' : ¬ v1 < u := (Finset.mem_filter.mp hv1).2
          have hv2' : ¬ v2 < u := (Finset.mem_filter.mp hv2).2
          dsimp only at h
          omega
      have hsub : Sgt.image (fun v => v - u) ⊆ Finset.Icc 1 N := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
        simp only [Sgt, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hv
        simp only [Finset.mem_Icc] at hu ⊢
        omega
      rw [heq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_inv_cube_le N)
    linarith

  triple_avg_ge {T₀ T δ : ℝ} (_hT : 0 ≤ T) (hδ : 0 < δ)
      (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) :
      (∫ τ in T₀..(T₀ + T), g τ) ≤
        (1 / (4 * δ ^ 2)) *
          ∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y) := open MeasureTheory in by
    have hinner : ∀ x ∈ Set.uIcc (-δ) δ, ∀ y ∈ Set.uIcc (-δ) δ,
        (∫ τ in T₀..(T₀ + T), g τ) ≤ ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y) := by
      intro x hx y hy
      rw [Set.uIcc_of_le (by linarith)] at hx hy
      have hshift : (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y)) =
          ∫ τ in (T₀ - 2 * δ + (x + y))..(T₀ + T + 2 * δ + (x + y)), g τ := by
        have hfn : (fun s : ℝ => g (s + x + y)) = fun s : ℝ => g (s + (x + y)) := by
          ext s; ring_nf
        rw [hfn, intervalIntegral.integral_comp_add_right]
      rw [hshift]
      have hlo : T₀ - 2 * δ + (x + y) ≤ T₀ := by linarith [hx.2, hy.2]
      have hhi : T₀ + T ≤ T₀ + T + 2 * δ + (x + y) := by linarith [hx.1, hy.1]
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (T₀ - 2 * δ + (x + y)) T₀)
        (hg_cont.intervalIntegrable (μ := volume) T₀ (T₀ + T))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (T₀ - 2 * δ + (x + y)) (T₀ + T))
        (hg_cont.intervalIntegrable (μ := volume) (T₀ + T) (T₀ + T + 2 * δ + (x + y)))
      have hnn1 : 0 ≤ ∫ τ in (T₀ - 2 * δ + (x + y))..T₀, g τ :=
        intervalIntegral.integral_nonneg hlo (fun t _ => hg_nn t)
      have hnn2 : 0 ≤ ∫ τ in (T₀ + T)..(T₀ + T + 2 * δ + (x + y)), g τ :=
        intervalIntegral.integral_nonneg hhi (fun t _ => hg_nn t)
      linarith
    let I0 := ∫ τ in T₀..(T₀ + T), g τ
    have hcont_xy : ∀ x : ℝ, Continuous (fun y : ℝ =>
        ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y)) := by
      intro x
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      fun_prop
    have hcont_x : Continuous (fun x : ℝ =>
        ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y)) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      fun_prop
    have hstep1 : ∀ x ∈ Set.uIcc (-δ) δ,
        (2 * δ) * I0 ≤ ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y) := by
      intro x hx
      have hconst : (2 * δ) * I0 = ∫ _y in (-δ)..δ, I0 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hconst]
      apply intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _) ((hcont_xy x).intervalIntegrable _ _)
      intro y hy
      exact hinner x hx y (by rw [Set.uIcc_of_le (by linarith)]; exact hy)
    have hstep2 : (4 * δ ^ 2) * I0 ≤
        ∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), g (s + x + y) := by
      have hconst : (4 * δ ^ 2) * I0 = ∫ _x in (-δ)..δ, (2 * δ) * I0 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hconst]
      apply intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _) (hcont_x.intervalIntegrable _ _)
      intro x hx
      exact hstep1 x (by rw [Set.uIcc_of_le (by linarith)]; exact hx)
    have hmul := mul_le_mul_of_nonneg_left hstep2 (by positivity : (0 : ℝ) ≤ 1 / (4 * δ ^ 2))
    have hcancel : (1 / (4 * δ ^ 2)) * ((4 * δ ^ 2) * I0) = I0 := by
      field_simp [hδ.ne']
    linarith

  intervalIntegrable_finset_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
      {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
      IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := open MeasureTheory in by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (hf k (Finset.mem_insert_self k s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

  intervalIntegral_finset_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
      {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := open MeasureTheory in by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s))
        (intervalIntegrable_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi)))]
      rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

  dirichlet_mean_square (T₀ T U : ℝ) (hT : 0 ≤ T) (hU : 1 ≤ U) (c : ℕ → ℂ) :
      ∫ τ in Set.Icc T₀ (T₀ + T),
          ‖∑ u ∈ Finset.Icc 1 (Nat.floor U), c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤
          (T + 12 * U) * ∑ u ∈ Finset.Icc 1 (Nat.floor U), ‖c u‖ ^ 2 := open MeasureTheory in by
    let kernelVal (T₀ T δ ξ : ℝ) : ℂ :=
      ((1 / (4 * δ ^ 2) : ℝ) : ℂ) *
        (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) *
        (∫ x in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) *
        (∫ y in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)))

    have kernelVal_zero {T₀ T δ : ℝ} (hδ : 0 < δ) :
        kernelVal T₀ T δ 0 = ((T + 4 * δ : ℝ) : ℂ) := by
      unfold kernelVal
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, Complex.real_smul, mul_one]
      push_cast
      have hδne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
      field_simp [hδne]
      ring

    have kernelVal_norm_le {T₀ T δ ξ : ℝ} (hδ : 0 < δ) (hξ : ξ ≠ 0) :
        ‖kernelVal T₀ T δ ξ‖ ≤ 2 / (δ ^ 2 * |ξ| ^ 3) := by
      unfold kernelVal
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * δ ^ 2))]
      have h1 := integral_exp_I_mul_bound (a := T₀ - 2 * δ) (b := T₀ + T + 2 * δ) hξ
      have h2 := integral_exp_I_mul_bound (a := -δ) (b := δ) hξ
      have hbd1 : (1 / (4 * δ ^ 2)) *
          ‖∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))‖ *
          ‖∫ x in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ *
          ‖∫ y in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))‖ ≤
          (1 / (4 * δ ^ 2)) * (2 / |ξ|) * (2 / |ξ|) * (2 / |ξ|) := by
        gcongr
      have heq : (1 / (4 * δ ^ 2)) * (2 / |ξ|) * (2 / |ξ|) * (2 / |ξ|) = 2 / (δ ^ 2 * |ξ| ^ 3) := by
        have hξa : |ξ| ≠ 0 := abs_ne_zero.mpr hξ
        field_simp [hδ.ne', hξa]
        ring
      linarith

    have triple_exp_integral (T₀ T δ ξ : ℝ) :
        ((1 / (4 * δ ^ 2) : ℝ) : ℂ) *
          (∫ x in (-δ)..δ, ∫ y in (-δ)..δ, ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ),
            Complex.exp (Complex.I * (ξ : ℂ) * ((s + x + y : ℝ) : ℂ))) =
          kernelVal T₀ T δ ξ := by
      have hsplit : ∀ x y s : ℝ,
          Complex.exp (Complex.I * (ξ : ℂ) * ((s + x + y : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
            (Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) *
            Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) := by
        intro x y s
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp_rw [hsplit, intervalIntegral.integral_const_mul]
      have hpull1 : (∫ y in (-δ)..δ,
          Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) *
            ∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) =
          (∫ y in (-δ)..δ, Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) *
            (∫ s in (T₀ - 2 * δ)..(T₀ + T + 2 * δ), Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ))) :=
        intervalIntegral.integral_mul_const _ _
      simp_rw [hpull1, intervalIntegral.integral_mul_const]
      unfold kernelVal
      ring

    let N := Nat.floor U
    let I := Finset.Icc 1 N
    let F : ℝ → ℂ := fun τ => ∑ u ∈ I, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))
    have hU_pos : (0 : ℝ) < U := by linarith
    have hIcc_eq : (∫ τ in Set.Icc T₀ (T₀ + T), ‖F τ‖ ^ 2) = ∫ τ in T₀..(T₀ + T), ‖F τ‖ ^ 2 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
    rw [hIcc_eq]
    have hF_eq : ∀ τ : ℝ, F τ =
        ∑ u ∈ I, c u * Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (τ : ℂ)) := by
      intro τ
      apply Finset.sum_congr rfl
      intro u hu
      rw [cpow_I_mul_eq_exp (Finset.mem_Icc.mp hu).1]
    have hF_cont : Continuous (fun τ : ℝ => ‖F τ‖ ^ 2) := by
      have hFc : Continuous F := by
        have : F = fun τ : ℝ =>
            ∑ u ∈ I, c u * Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (τ : ℂ)) :=
          funext hF_eq
        rw [this]
        fun_prop
      exact (continuous_norm.comp hFc).pow 2
    have havg := triple_avg_ge (T₀ := T₀) hT hU_pos (fun τ => ‖F τ‖ ^ 2) hF_cont (fun _ => sq_nonneg _)
    have hexpand : ∀ t : ℝ, (‖F t‖ ^ 2 : ℝ) =
        (∑ u ∈ I, ∑ v ∈ I, c u * starRingEnd ℂ (c v) *
          Complex.exp (Complex.I * ((Real.log (u : ℝ) - Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))).re := by
      intro t
      have hnorm : (‖F t‖ ^ 2 : ℝ) = (F t * starRingEnd ℂ (F t)).re := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hnorm, hF_eq t, map_sum (starRingEnd ℂ), Finset.sum_mul]
      apply congrArg Complex.re
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [map_mul (starRingEnd ℂ)]
      have hconj_exp : starRingEnd ℂ (Complex.exp (Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))) =
          Complex.exp (-(Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))) := by
        rw [← Complex.exp_conj]
        congr 1
        rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
        ring
      rw [hconj_exp]
      have hmul_exp : Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-(Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))) =
          Complex.exp (Complex.I * ((Real.log (u : ℝ) - Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc c u * Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
            (starRingEnd ℂ (c v) * Complex.exp (-(Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))))
          = c u * starRingEnd ℂ (c v) *
            (Complex.exp (Complex.I * ((Real.log (u : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
              Complex.exp (-(Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ)))) := by ring
        _ = _ := by rw [hmul_exp]
    have hrhs_eq :
        (1 / (4 * U ^ 2)) *
          (∫ x in (-U)..U, ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ‖F (s + x + y)‖ ^ 2) =
        (∑ u ∈ I, ∑ v ∈ I, c u * starRingEnd ℂ (c v) *
          kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re := by
      let term : ℕ → ℕ → ℝ → ℂ := fun u v t =>
        c u * starRingEnd ℂ (c v) *
          Complex.exp (Complex.I * ((Real.log (u : ℝ) - Real.log (v : ℝ) : ℝ) : ℂ) * (t : ℂ))
      have htermcont : Continuous (fun t : ℝ => ∑ u ∈ I, ∑ v ∈ I, term u v t) := by fun_prop
      have hre_s : ∀ x y : ℝ,
          (∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ‖F (s + x + y)‖ ^ 2) =
          (∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)).re := by
        intro x y
        simp_rw [hexpand]
        have hcs : Continuous (fun s : ℝ => ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) :=
          htermcont.comp ((continuous_id.add continuous_const).add continuous_const)
        exact Complex.reCLM.intervalIntegral_comp_comm (hcs.intervalIntegrable _ _)
      have hre_y : ∀ x : ℝ,
          (∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ‖F (s + x + y)‖ ^ 2) =
          (∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U),
            ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)).re := by
        intro x
        simp_rw [hre_s]
        have hcy : Continuous (fun y : ℝ =>
            ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          exact htermcont.comp (by fun_prop)
        exact Complex.reCLM.intervalIntegral_comp_comm (hcy.intervalIntegrable _ _)
      have hre_x :
          (∫ x in (-U)..U, ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ‖F (s + x + y)‖ ^ 2) =
          (∫ x in (-U)..U, ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U),
            ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)).re := by
        simp_rw [hre_y]
        have hcx : Continuous (fun x : ℝ =>
            ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U),
              ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          exact htermcont.comp (by fun_prop)
        exact Complex.reCLM.intervalIntegral_comp_comm (hcx.intervalIntegrable _ _)
      rw [hre_x]
      have hmul_re : ∀ (r : ℝ) (z : ℂ), r * z.re = ((r : ℂ) * z).re := by
        intro r z; simp
      rw [hmul_re]
      congr 1
      have hsum_s : ∀ x y : ℝ,
          (∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), ∑ u ∈ I, ∑ v ∈ I, term u v (s + x + y)) =
          ∑ u ∈ I, ∑ v ∈ I, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y) := by
        intro x y
        rw [intervalIntegral_finset_sum]
        · apply Finset.sum_congr rfl
          intro u _
          rw [intervalIntegral_finset_sum]
          intro v _
          exact Continuous.intervalIntegrable (by fun_prop) _ _
        · intro u _
          exact Continuous.intervalIntegrable (by fun_prop) _ _
      simp_rw [hsum_s]
      have hsum_y : ∀ x : ℝ,
          (∫ y in (-U)..U, ∑ u ∈ I, ∑ v ∈ I, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y)) =
          ∑ u ∈ I, ∑ v ∈ I, ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y) := by
        intro x
        rw [intervalIntegral_finset_sum]
        · apply Finset.sum_congr rfl
          intro u _
          rw [intervalIntegral_finset_sum]
          intro v _
          have hct : Continuous (fun y : ℝ => ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y)) := by
            apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            fun_prop
          exact hct.intervalIntegrable _ _
        · intro u _
          refine intervalIntegrable_finset_sum I _ (fun v _ => ?_)
          have hct : Continuous (fun y : ℝ => ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y)) := by
            apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            fun_prop
          exact hct.intervalIntegrable _ _
      simp_rw [hsum_y]
      rw [intervalIntegral_finset_sum]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [intervalIntegral_finset_sum]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          dsimp only [term]
          simp_rw [intervalIntegral.integral_const_mul]
          rw [← mul_assoc, mul_comm ((1 / (4 * U ^ 2) : ℝ) : ℂ) (c u * starRingEnd ℂ (c v)),
            mul_assoc, triple_exp_integral]
        · intro v _
          have hct : Continuous (fun x : ℝ =>
              ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y)) := by
            apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            fun_prop
          exact hct.intervalIntegrable _ _
      · intro u _
        refine intervalIntegrable_finset_sum I _ (fun v _ => ?_)
        have hct : Continuous (fun x : ℝ =>
            ∫ y in (-U)..U, ∫ s in (T₀ - 2 * U)..(T₀ + T + 2 * U), term u v (s + x + y)) := by
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          fun_prop
        exact hct.intervalIntegrable _ _
    have hbound :
        (∑ u ∈ I, ∑ v ∈ I, c u * starRingEnd ℂ (c v) *
          kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re ≤
        (T + 12 * U) * ∑ u ∈ I, ‖c u‖ ^ 2 := by
      rw [Complex.re_sum]
      simp_rw [Complex.re_sum]
      have hsplit_uv : ∀ u ∈ I,
          (∑ v ∈ I, (c u * starRingEnd ℂ (c v) *
            kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re) =
          (T + 4 * U) * ‖c u‖ ^ 2 +
          ∑ v ∈ I.erase u, (c u * starRingEnd ℂ (c v) *
            kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re := by
        intro u hu
        rw [← Finset.add_sum_erase I _ hu]
        congr 1
        rw [sub_self, kernelVal_zero hU_pos, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      rw [Finset.sum_congr rfl hsplit_uv, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hoff :
          (∑ u ∈ I, ∑ v ∈ I.erase u, (c u * starRingEnd ℂ (c v) *
            kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re) ≤
          8 * U * ∑ u ∈ I, ‖c u‖ ^ 2 := by
        have hterm : ∀ u ∈ I, ∀ v ∈ I.erase u,
            (c u * starRingEnd ℂ (c v) *
              kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re ≤
            U * (‖c u‖ ^ 2 + ‖c v‖ ^ 2) * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3) := by
          intro u hu v hv
          have hvI : v ∈ I := (Finset.mem_erase.mp hv).2
          have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
          have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
          have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hvI).1
          have huU : (u : ℝ) ≤ U := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hu).2) (Nat.floor_le hU_pos.le)
          have hvU : (v : ℝ) ≤ U := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hvI).2) (Nat.floor_le hU_pos.le)
          have hdist_pos : (0 : ℝ) < ((Nat.dist u v : ℕ) : ℝ) := by
            exact_mod_cast Nat.dist_pos_of_ne huv
          have hlog_ge := log_diff_ge hu1 hv1 huU hvU huv
          have hξ_pos : 0 < |Real.log (u : ℝ) - Real.log (v : ℝ)| :=
            lt_of_lt_of_le (div_pos hdist_pos hU_pos) hlog_ge
          have hξ_ne : Real.log (u : ℝ) - Real.log (v : ℝ) ≠ 0 := abs_pos.mp hξ_pos
          have hk1 := kernelVal_norm_le (T₀ := T₀) (T := T) hU_pos hξ_ne
          have hk2 : 2 / (U ^ 2 * |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3) ≤
              2 * U / ((Nat.dist u v : ℕ) : ℝ) ^ 3 := by
            have hpow : (((Nat.dist u v : ℕ) : ℝ) / U) ^ 3 ≤
                |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3 :=
              pow_le_pow_left₀ (by positivity) hlog_ge 3
            have hden : ((Nat.dist u v : ℕ) : ℝ) ^ 3 / U ≤
                U ^ 2 * |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3 := by
              have := mul_le_mul_of_nonneg_left hpow (sq_nonneg U)
              have heq : U ^ 2 * (((Nat.dist u v : ℕ) : ℝ) / U) ^ 3 =
                  ((Nat.dist u v : ℕ) : ℝ) ^ 3 / U := by
                field_simp [hU_pos.ne']
              rwa [heq] at this
            have h2 : 2 / (U ^ 2 * |Real.log (u : ℝ) - Real.log (v : ℝ)| ^ 3) ≤
                2 / (((Nat.dist u v : ℕ) : ℝ) ^ 3 / U) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
            have heq2 : 2 / (((Nat.dist u v : ℕ) : ℝ) ^ 3 / U) =
                2 * U / ((Nat.dist u v : ℕ) : ℝ) ^ 3 := by
              field_simp [hU_pos.ne', hdist_pos.ne']
            rwa [heq2] at h2
          have hre_le : (c u * starRingEnd ℂ (c v) *
              kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re ≤
              ‖c u‖ * ‖c v‖ * (2 * U / ((Nat.dist u v : ℕ) : ℝ) ^ 3) := by
            calc _ ≤ ‖c u * starRingEnd ℂ (c v) *
                  kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))‖ := Complex.re_le_norm _
              _ = ‖c u‖ * ‖c v‖ * ‖kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))‖ := by
                  rw [norm_mul, norm_mul, RCLike.norm_conj]
              _ ≤ ‖c u‖ * ‖c v‖ * (2 * U / ((Nat.dist u v : ℕ) : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_left (hk1.trans hk2) (by positivity)
          have hamgm : 2 * (‖c u‖ * ‖c v‖) ≤ ‖c u‖ ^ 2 + ‖c v‖ ^ 2 := by
            nlinarith only [sq_nonneg (‖c u‖ - ‖c v‖)]
          have heq3 : ‖c u‖ * ‖c v‖ * (2 * U / ((Nat.dist u v : ℕ) : ℝ) ^ 3) =
              (2 * (‖c u‖ * ‖c v‖)) * (U * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3)) := by ring
          have heq4 : U * (‖c u‖ ^ 2 + ‖c v‖ ^ 2) * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3) =
              (‖c u‖ ^ 2 + ‖c v‖ ^ 2) * (U * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3)) := by ring
          rw [heq4]
          exact hre_le.trans (by rw [heq3]; exact mul_le_mul_of_nonneg_right hamgm (by positivity))
        have hsum1 :
            (∑ u ∈ I, ∑ v ∈ I.erase u, (c u * starRingEnd ℂ (c v) *
              kernelVal T₀ T U (Real.log (u : ℝ) - Real.log (v : ℝ))).re) ≤
            ∑ u ∈ I, ∑ v ∈ I.erase u,
              (U * ‖c u‖ ^ 2 * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3) +
               U * ‖c v‖ ^ 2 * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3)) := by
          apply Finset.sum_le_sum
          intro u hu
          apply Finset.sum_le_sum
          intro v hv
          simpa only [mul_add, add_mul] using hterm u hu v hv
        have hsymm :
            (∑ u ∈ I, ∑ v ∈ I.erase u, U * ‖c v‖ ^ 2 * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3)) =
            ∑ u ∈ I, ∑ v ∈ I.erase u, U * ‖c u‖ ^ 2 * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3) := by
          have hswap : ∀ f : ℕ → ℕ → ℝ,
              (∑ u ∈ I, ∑ v ∈ I.erase u, f u v) = ∑ u ∈ I, ∑ v ∈ I.erase u, f v u := by
            intro f
            have h1 : (∑ u ∈ I, ∑ v ∈ I.erase u, f u v) =
                ∑ u ∈ I, ∑ v ∈ I, if u = v then 0 else f u v := by
              apply Finset.sum_congr rfl
              intro u hu
              rw [← Finset.add_sum_erase I _ hu, ite_eq_left rfl, zero_add]
              apply Finset.sum_congr rfl
              intro v hv
              rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hv).1)]
            have h2 : (∑ u ∈ I, ∑ v ∈ I.erase u, f v u) =
                ∑ u ∈ I, ∑ v ∈ I, if u = v then 0 else f v u := by
              apply Finset.sum_congr rfl
              intro u hu
              rw [← Finset.add_sum_erase I _ hu, ite_eq_left rfl, zero_add]
              apply Finset.sum_congr rfl
              intro v hv
              rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hv).1)]
            rw [h1, h2, Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro u _
            apply Finset.sum_congr rfl
            intro v _
            by_cases h : u = v <;> simp [h, eq_comm]
          rw [hswap (fun u v => U * ‖c v‖ ^ 2 * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3))]
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          rw [Nat.dist_comm]
        have hsum2 :
            (∑ u ∈ I, ∑ v ∈ I.erase u, U * ‖c u‖ ^ 2 * (1 / ((Nat.dist u v : ℕ) : ℝ) ^ 3)) ≤
            4 * U * ∑ u ∈ I, ‖c u‖ ^ 2 := by
          calc _ = ∑ u ∈ I, (U * ‖c u‖ ^ 2) * ∑ v ∈ I.erase u, (1 : ℝ) / ((Nat.dist u v : ℕ) : ℝ) ^ 3 := by
                apply Finset.sum_congr rfl; intro u _; rw [← Finset.mul_sum]
            _ ≤ ∑ u ∈ I, (U * ‖c u‖ ^ 2) * 4 := by
                apply Finset.sum_le_sum
                intro u hu
                exact mul_le_mul_of_nonneg_left (sum_inv_dist_cube_le hu) (by positivity)
            _ = 4 * U * ∑ u ∈ I, ‖c u‖ ^ 2 := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
        simp_rw [Finset.sum_add_distrib] at hsum1
        linarith only [hsum1, hsymm, hsum2]
      linarith only [hoff]
    exact havg.trans (hrhs_eq.trans_le hbound)

  -- Equal prime products have the same multiset of factors.

  prime_product_count (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r) (k n : ℕ) :
      ((Fintype.piFinset (fun _ : Fin k => S)).filter (fun f => (∏ i, f i) = n)).card ≤
        k.factorial := by
    classical
    let F := (Fintype.piFinset (fun _ : Fin k => S)).filter (fun f => (∏ i, f i) = n)
    change F.card ≤ _
    by_cases h : F.Nonempty
    · have hperm (f : Fin k → ℕ) (hf : f ∈ F) :
          (List.ofFn f).Perm n.primeFactorsList := by
        obtain ⟨hfS, hfn⟩ := Finset.mem_filter.mp hf
        apply Nat.primeFactorsList_unique (List.prod_ofFn.trans hfn)
        intro r hr
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
        exact hS _ (Fintype.mem_piFinset.mp hfS i)
      obtain ⟨f, hf⟩ := h
      have hlen : n.primeFactorsList.length = k := by
        simpa only [List.length_ofFn] using (hperm f hf).length_eq.symm
      calc
        F.card = (F.image List.ofFn).card :=
          (Finset.card_image_of_injective _ List.ofFn_injective).symm
        _ ≤ n.primeFactorsList.permutations.toFinset.card := by
          apply Finset.card_le_card
          intro l hl
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hl
          exact List.mem_toFinset.mpr (List.mem_permutations.mpr (hperm g hg))
        _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
        _ = k.factorial := by rw [List.length_permutations, hlen]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

  prime_product_phase {ι : Type} (u : Finset ι) (f : ι → ℕ) (z : ℂ) :
      ((∏ i ∈ u, f i : ℕ) : ℂ) ^ z = ∏ i ∈ u, (f i : ℂ) ^ z := by
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | insert i u hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, Nat.cast_mul,
          Complex.natCast_mul_natCast_cpow, ih]

  moment_expansion (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r) (k : ℕ)
      (P : ℝ) (_hP : 1 ≤ P) (hupper : ∀ r ∈ S, (r : ℝ) ≤ 2 * P) (d : ℕ → ℂ) :
      ∃ A : ℕ → ℂ, (∀ t : ℝ, (∑ r ∈ S, d r * (r : ℂ) ^ (Complex.I * (t : ℂ))) ^ k =
        ∑ n ∈ Finset.Icc 1 (Nat.floor ((2 * P) ^ k)), A n * (n : ℂ) ^ (Complex.I * (t : ℂ))) ∧
        (∑ n ∈ Finset.Icc 1 (Nat.floor ((2 * P) ^ k)), ‖A n‖ ^ 2) ≤
          (k.factorial : ℝ) * (∑ r ∈ S, ‖d r‖ ^ 2) ^ k := by
    classical
    let T := Fintype.piFinset (fun _ : Fin k => S)
    let N := Finset.Icc 1 (Nat.floor ((2 * P) ^ k))
    let q : (Fin k → ℕ) → ℕ := fun f => ∏ i, f i
    let w : (Fin k → ℕ) → ℂ := fun f => ∏ i, d (f i)
    let F := fun n : ℕ => T.filter (fun f => q f = n)
    let A := fun n : ℕ => ∑ f ∈ F n, w f
    have hmap : ∀ f ∈ T, q f ∈ N := by
      intro f hf
      have hs : ∀ i, f i ∈ S := Fintype.mem_piFinset.mp hf
      apply Finset.mem_Icc.mpr
      constructor
      · exact Finset.prod_pos fun i _ => (hS _ (hs i)).pos
      · apply Nat.le_floor
        change ((∏ i, f i : ℕ) : ℝ) ≤ (2 * P) ^ k
        rw [Nat.cast_prod]
        calc
          _ ≤ ∏ i : Fin k, (2 * P) := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hupper _ (hs i))
          _ = _ := by simp
    refine ⟨A, ?_, ?_⟩
    · intro t
      let z := Complex.I * (t : ℂ)
      calc
        _ = ∑ f ∈ T, ∏ i, (d (f i) * (f i : ℂ) ^ z) := Finset.sum_pow' S (fun r => d r * (r : ℂ) ^ z) k
        _ = ∑ f ∈ T, w f * (q f : ℂ) ^ z := by
          apply Finset.sum_congr rfl
          intro f _
          rw [Finset.prod_mul_distrib, prime_product_phase]
        _ = ∑ n ∈ N, ∑ f ∈ F n, w f * (q f : ℂ) ^ z := (Finset.sum_fiberwise_of_maps_to hmap (fun f => w f * (q f : ℂ) ^ z)).symm
        _ = ∑ n ∈ N, A n * (n : ℂ) ^ z := by
          apply Finset.sum_congr rfl
          intro n _
          dsimp only [A]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro f hf
          rw [(Finset.mem_filter.mp hf).2]
    · have hpoint (n : ℕ) : ‖A n‖ ^ 2 ≤ (k.factorial : ℝ) * ∑ f ∈ F n, ‖w f‖ ^ 2 := by
        calc
          _ ≤ (∑ f ∈ F n, ‖w f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
          _ ≤ ((F n).card : ℝ) * ∑ f ∈ F n, ‖w f‖ ^ 2 := sq_sum_le_card_mul_sum_sq
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            exact Nat.cast_le.mpr (prime_product_count S hS k n)
      calc
        _ ≤ ∑ n ∈ N, (k.factorial : ℝ) * ∑ f ∈ F n, ‖w f‖ ^ 2 := Finset.sum_le_sum (fun n _ => hpoint n)
        _ = (k.factorial : ℝ) * ∑ f ∈ T, ‖w f‖ ^ 2 := by
          rw [← Finset.mul_sum]
          exact congrArg _ (Finset.sum_fiberwise_of_maps_to hmap _)
        _ = _ := by
          rw [Finset.sum_pow']
          congr 1
          apply Finset.sum_congr rfl
          intro f _
          simp only [w, norm_prod, Finset.prod_pow]

  -- Choose the moment order uniformly using the least allowed exponent.

  choose_moment (K η C : ℝ) (hK : 1 ≤ K) (hη : 0 < η)
      (hη1 : η ≤ 1) (hC : 1 ≤ C) :
      ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
        let L := Real.log X
        ∀ B P : ℝ, (4 * K + 5) / η ≤ B → L ^ B ≤ P → P ≤ X →
          ∃ k : ℕ, 1 ≤ P ∧ 0 < L ∧ X ^ 2 ≤ P ^ k ∧
            C * (4 * (k : ℝ)) ^ k ≤ X ^ η * (L ^ (-K)) ^ (2 * k) := open Filter in by
    let D := (4 * K + 5) / η
    let A := 2 * K + 2
    have hD4 : 4 ≤ D := by
      apply (le_div_iff₀ hη).2
      linarith
    have hD : 0 < D := by linarith
    have hA : 0 < A := by dsimp [A]; linarith
    have hgap : 0 < η - 2 * A / D := by
      apply sub_pos.mpr
      apply (div_lt_iff₀ hD).2
      have hid : D * η = 4 * K + 5 := div_mul_cancel₀ _ hη.ne'
      dsimp [A]
      linarith only [hid]
    have heps : 0 < (η - 2 * A / D) / (A + 1) := by positivity
    have hev := Real.isLittleO_log_id_atTop.bound heps
    apply eventually_atTop.1
    filter_upwards [eventually_gt_atTop (0 : ℝ),
        Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4 : ℝ)),
        Real.tendsto_log_atTop.eventually (eventually_ge_atTop C),
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop (1 : ℝ)),
        Real.tendsto_log_atTop.eventually hev] with X hX hL4 hLC hll htail
    let L := Real.log X
    change 4 ≤ L at hL4
    change C ≤ L at hLC
    change 1 ≤ Real.log L at hll
    have hL : 0 < L := by linarith
    have hl : 0 < Real.log L := by linarith
    change ‖Real.log L‖ ≤ (η - 2 * A / D) / (A + 1) * ‖L‖ at htail
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl, abs_of_pos hL] at htail
    have hrem : (A + 1) * Real.log L ≤ (η - 2 * A / D) * L := by
      calc
        _ ≤ (A + 1) * ((η - 2 * A / D) / (A + 1) * L) := by gcongr
        _ = _ := by field_simp
    intro L' B P hB hP _
    change L ^ B ≤ P at hP
    let q := 2 * L / (D * Real.log L)
    have hden : 0 < D * Real.log L := by positivity
    have hq : 0 < q := by dsimp [q]; positivity
    let k := Nat.ceil q
    have hklo : q ≤ (k : ℝ) := Nat.le_ceil _
    have hkhi : (k : ℝ) ≤ q + 1 := (Nat.ceil_lt_add_one hq.le).le
    have hk : 0 < (k : ℝ) := hq.trans_le hklo
    have hqL : q ≤ L / 2 := by
      apply (div_le_iff₀ hden).2
      have hd4 : 4 ≤ D * Real.log L := by
        calc (4 : ℝ) = 4 * 1 := by ring
             _ ≤ _ := by gcongr
      nlinarith only [mul_le_mul_of_nonneg_left hd4 hL.le]
    have hkL : (k : ℝ) ≤ L := by linarith
    have hP1 : 1 ≤ P :=
      (Real.one_le_rpow (by linarith : 1 ≤ L) (hD.le.trans hB)).trans hP
    have hP0 : 0 < P := zero_lt_one.trans_le hP1
    have hdlog : D * Real.log L ≤ Real.log P := by
      calc
        _ ≤ B * Real.log L := by gcongr
        _ = Real.log (L ^ B) := (Real.log_rpow hL B).symm
        _ ≤ _ := Real.log_le_log (Real.rpow_pos_of_pos hL B) hP
    have hlen : X ^ 2 ≤ P ^ k := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_pow]
      change (2 : ℝ) * L ≤ (k : ℝ) * Real.log P
      calc
        _ ≤ (k : ℝ) * (D * Real.log L) := (div_le_iff₀ hden).mp hklo
        _ ≤ _ := by gcongr
    refine ⟨k, hP1, hL, hlen, ?_⟩
    have hC0 : 0 < C := by linarith
    have hlog4k : Real.log (4 * (k : ℝ)) ≤ 2 * Real.log L := by
      have h4 : Real.log 4 ≤ Real.log L := Real.log_le_log (by norm_num) hL4
      have hlogk := Real.log_le_log hk hkL
      rw [Real.log_mul (by norm_num) hk.ne']
      linarith
    have hlogC : Real.log C ≤ Real.log L := Real.log_le_log hC0 hLC
    have hbudget : Real.log C + (k : ℝ) * (A * Real.log L) ≤ η * L := by
      calc
        _ ≤ Real.log L + (q + 1) * (A * Real.log L) := by gcongr
        _ = (A + 1) * Real.log L + (2 * A / D) * L := by
          dsimp [q]
          field_simp
          ring
        _ ≤ η * L := by linarith only [hrem]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (x := X ^ η) (by positivity) (by positivity), Real.log_pow,
        Real.log_rpow hX, Real.log_rpow hL]
    push_cast
    change Real.log C + (k : ℝ) * Real.log (4 * k) ≤
      η * L + (2 * (k : ℝ)) * (-K * Real.log L)
    dsimp [A] at hbudget
    linarith only [hbudget, mul_le_mul_of_nonneg_left hlog4k hk.le]

  markov_on_interval (a b q : ℝ) (hq : 0 ≤ q) (M : ℝ → ℂ) (hM : Continuous M) (k : ℕ) :
      MeasureTheory.volume.real {t : ℝ | a ≤ t ∧ t ≤ b ∧ ‖M t‖ > q} * q^(2*k) ≤
        ∫ t in Set.Icc a b, ‖M t‖^(2*k) := open MeasureTheory in by
    let f : ℝ → ℝ := fun t => ‖M t‖^(2*k)
    have hf : Continuous f := hM.norm.pow _
    have h := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Set.Icc a b))
      (f := f) (ae_of_all _ fun t => pow_nonneg (norm_nonneg (M t)) _) hf.integrableOn_Icc
      (q ^ (2*k))
    rw [measureReal_restrict_apply' measurableSet_Icc] at h
    rw [mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq _)) h
    apply measureReal_mono _ (measure_ne_top_of_subset Set.inter_subset_right measure_Icc_lt_top.ne)
    rintro t ⟨hat, htb, ht⟩
    exact ⟨pow_le_pow_left₀ hq ht.le _, hat, htb⟩

  conjugate_prime_term (r : ℕ) (hr : Nat.Prime r) (c : ℂ) (t : ℝ) :
      starRingEnd ℂ (c * Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log (r : ℝ) : ℂ))) =
        (starRingEnd ℂ c / (r : ℂ)) * (r : ℂ) ^ (Complex.I * (t : ℂ)) := by
    have hrp : 0 < (r : ℝ) := by exact_mod_cast hr.pos
    rw [map_mul, ← Complex.exp_conj, cpow_I_mul_eq_exp (Nat.one_le_of_lt hr.pos)]
    rw [map_mul, map_neg, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal]
    rw [show -(1 + -Complex.I * (t : ℂ)) * (Real.log (r : ℝ) : ℂ) =
        -(Real.log (r : ℝ) : ℂ) + Complex.I * (Real.log (r : ℝ) : ℂ) * (t : ℂ) by ring,
      Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hrp,
      Complex.ofReal_natCast, div_eq_mul_inv]
    ring

  coefficient_mass (S : Finset ℕ) (P : ℝ) (hP : 1 ≤ P)
      (hS : ∀ r ∈ S, Nat.Prime r ∧ P < (r : ℝ) ∧ (r : ℝ) ≤ 2 * P)
      (c : ℕ → ℂ) (hc : ∀ r ∈ S, ‖c r‖ ≤ 1) :
      (∑ r ∈ S, ‖starRingEnd ℂ (c r) / (r : ℂ)‖ ^ 2) ≤ 2 / P := by
    have hp : 0 < P := by linarith
    have hsub : S ⊆ Finset.Icc 1 (Nat.floor (2 * P)) := by
      intro r hr
      obtain ⟨hprime, _, htop⟩ := hS r hr
      exact Finset.mem_Icc.mpr ⟨hprime.pos, Nat.le_floor htop⟩
    have hcard : (S.card : ℝ) ≤ 2 * P := by
      calc (S.card : ℝ) ≤ (Nat.floor (2 * P) : ℕ) := by
             exact_mod_cast (by simpa using Finset.card_le_card hsub :
               S.card ≤ Nat.floor (2 * P))
           _ ≤ 2 * P := Nat.floor_le (by positivity)
    calc (∑ r ∈ S, ‖starRingEnd ℂ (c r) / (r : ℂ)‖ ^ 2) ≤ ∑ _r ∈ S, (1 / P) ^ 2 := by
           apply Finset.sum_le_sum
           intro r hr
           apply pow_le_pow_left₀ (norm_nonneg _) _ 2
           rw [norm_div, Complex.norm_conj, Complex.norm_natCast]
           exact div_le_div₀ (by norm_num) (hc r hr) hp (hS r hr).2.1.le
         _ = (S.card : ℝ) * (1 / P) ^ 2 := by simp
         _ ≤ (2 * P) * (1 / P) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
         _ = 2 / P := by field_simp

  moment_bound (k : ℕ) (P X T : ℝ) (hP : 1 ≤ P) (hT : T ≤ 5 * X ^ 2)
      (hk : X ^ 2 ≤ P ^ k) :
      (T + 12 * (2 * P) ^ k) * ((k.factorial : ℝ) * (2 / P) ^ k) ≤
        17 * (4 * (k : ℝ)) ^ k := by
    have hp : 0 < P := by linarith
    have ht' : T ≤ 5 * (2 * P) ^ k := by
      calc T ≤ 5 * X ^ 2 := hT
           _ ≤ 5 * P ^ k := by gcongr
           _ ≤ 5 * (2 * P) ^ k := by gcongr; linarith
    have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast k.factorial_le_pow
    calc _ ≤ (17 * (2 * P) ^ k) * ((k.factorial : ℝ) * (2 / P) ^ k) := by
           apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
         _ = 17 * (4 : ℝ)^k * k.factorial := by
           have hc : (2 * P) ^ k * (2 / P) ^ k = (4 : ℝ) ^ k := by
             rw [← mul_pow, show 2 * P * (2 / P) = 4 by field_simp; ring]
           rw [← hc]
           ring
         _ ≤ 17 * (4 : ℝ)^k * (k : ℝ)^k := by gcongr
         _ = _ := by rw [mul_pow]; ring
