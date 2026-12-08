import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.FinalCoreA

open MeasureTheory
namespace MGWLS

theorem sum_log_sq_div_prime_le :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ p ∈ primesUpTo N, Real.log (p : ℝ) ^ 2 / (p : ℝ) ≤
        Real.log (N : ℝ) * (Real.log (N : ℝ) + c) := by
  obtain ⟨c, hc, h⟩ := sum_log_div_prime_le
  refine ⟨c, hc, fun N hN => ?_⟩
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc ∑ p ∈ primesUpTo N, Real.log (p : ℝ) ^ 2 / (p : ℝ)
        ≤ ∑ p ∈ primesUpTo N, Real.log (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [primesUpTo, Finset.mem_filter, Finset.mem_range] at hp
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.2.one_lt.le
        have hpN : (p : ℝ) ≤ N := by exact_mod_cast (by omega : p ≤ N)
        have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
        have hle : Real.log (p : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hpN
        rw [sq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hle (div_nonneg hlp (by linarith))
    _ = Real.log (N : ℝ) * ∑ p ∈ primesUpTo N, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ Real.log (N : ℝ) * (Real.log (N : ℝ) + c) := mul_le_mul_of_nonneg_left (h N) hlogN

theorem sum_inv_prime_le :
    ∃ A B : ℝ, 0 < A ∧ ∀ N : ℕ, 3 ≤ N →
      ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ≤ A * Real.log (Real.log (N : ℝ)) + B := by
  obtain ⟨C, hC, h⟩ := G5Mertens.ES.Mertens.mertensSecond
  refine ⟨1, G5Mertens.ES.Mertens.mertensSecondConstant + C / Real.log 2, one_pos,
    fun N hN => ?_⟩
  have hx : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hb := h N hx
  rw [Nat.floor_natCast] at hb
  have hsum : G5Mertens.ES.Mertens.primeReciprocalSum N =
      ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) := rfl
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hx
  have hCdiv : C / Real.log (N : ℝ) ≤ C / Real.log 2 :=
    div_le_div_of_nonneg_left hC.le hl2 hlN
  rw [hsum] at hb
  have := (abs_le.mp hb).2
  linarith

theorem sum_inv_sq_prime_le_one (N : ℕ) :
    ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  have hs := hasSum_zeta_two
  have hpi : Real.pi ^ 2 / 6 < 2 := by
    have := Real.pi_lt_d2
    have := Real.pi_pos
    nlinarith
  have h1 : ∑ n ∈ insert 1 (primesUpTo N), (1 : ℝ) / (n : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
    sum_le_hasSum _ (fun n _ => by positivity) hs
  have h1n : (1 : ℕ) ∉ primesUpTo N := by
    simp only [primesUpTo, Finset.mem_filter, not_and]
    exact fun _ => Nat.not_prime_one
  rw [Finset.sum_insert h1n] at h1
  simp only [Nat.cast_one, one_pow, div_one] at h1
  linarith

/-! ## Group 6 (MeanValue): pure Mathlib -/

theorem G6_prod (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (t : ℝ) :
    (m : ℂ) ^ (-((t : ℂ) * Complex.I)) * (starRingEnd ℂ) ((n : ℂ) ^ (-((t : ℂ) * Complex.I))) =
      Complex.exp ((((Real.log n - Real.log m : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hm),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), ← Complex.exp_conj, ← Complex.exp_add,
    ← Complex.natCast_log, ← Complex.natCast_log]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem G6_log_gap {M m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ M) (hmn : m < n) :
    1 / (M : ℝ) ≤ Real.log n - Real.log m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hm hmn.le)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le (lt_of_lt_of_le hm hmn.le) hn)
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hm0)
  rw [Real.log_div hn0.ne' hm0.ne', inv_div] at h1
  have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hnM : (n : ℝ) ≤ M := by exact_mod_cast hn
  have h2 : 1 / (M : ℝ) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn0 hnM
  have h3 : 1 / (n : ℝ) ≤ 1 - m / n := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hn0]; linarith
  linarith

theorem G6_int_bound {θ : ℝ} (hθ : θ ≠ 0) (a b : ℝ) :
    ‖∫ t in a..b, Complex.exp (((θ : ℂ) * Complex.I) * (t : ℂ))‖ ≤ 2 / |θ| := by
  have hc : ((θ : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by exact_mod_cast hθ) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc, norm_div]
  have hn : ‖(θ : ℂ) * Complex.I‖ = |θ| := by simp
  rw [hn]
  have he : ∀ x : ℝ, ‖Complex.exp (((θ : ℂ) * Complex.I) * (x : ℂ))‖ = 1 := by
    intro x
    rw [show ((θ : ℂ) * Complex.I) * (x : ℂ) = ((θ * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hpos : 0 < |θ| := abs_pos.mpr hθ
  gcongr
  calc _ ≤ ‖Complex.exp (((θ : ℂ) * Complex.I) * (b : ℂ))‖ +
        ‖Complex.exp (((θ : ℂ) * Complex.I) * (a : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by rw [he, he]; norm_num

theorem mean_value_crude (b : ℕ → ℂ) (M : ℕ) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) :
    ∫ t in t₀..t₁, ‖Dpoly b M t‖ ^ 2 ≤
      ((t₁ - t₀) + 2 * (M : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M, ‖b m‖ ^ 2 := by
  set S := Finset.Icc 1 M with hS
  set θ : ℕ → ℕ → ℝ := fun m n => Real.log n - Real.log m with hθdef
  set J : ℕ → ℕ → ℂ := fun m n =>
    ∫ t in t₀..t₁, Complex.exp (((θ m n : ℂ) * Complex.I) * (t : ℂ)) with hJdef
  have hexp : ∀ t : ℝ, ((‖Dpoly b M t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, (b m * (starRingEnd ℂ) (b n)) *
        Complex.exp (((θ m n : ℂ) * Complex.I) * (t : ℂ)) := by
    intro t
    rw [Complex.sq_norm, ← Complex.mul_conj, Dpoly, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [hθdef]
    simp only
    rw [← G6_prod m n hm0 hn0 t, map_mul]; ring
  have hcont : ∀ m n : ℕ, Continuous (fun t : ℝ => (b m * (starRingEnd ℂ) (b n)) *
      Complex.exp (((θ m n : ℂ) * Complex.I) * (t : ℂ))) := by
    intro m n; fun_prop
  have hint : ((∫ t in t₀..t₁, ‖Dpoly b M t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, (b m * (starRingEnd ℂ) (b n)) * J m n := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum (fun m _ =>
      (continuous_finsetSum _ fun n _ => hcont m n).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun n _ => (hcont m n).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact intervalIntegral.integral_const_mul _ _
  have hre : (∫ t in t₀..t₁, ‖Dpoly b M t‖ ^ 2) =
      ∑ m ∈ S, ∑ n ∈ S, ((b m * (starRingEnd ℂ) (b n)) * J m n).re := by
    have := congrArg Complex.re hint
    rw [Complex.ofReal_re] at this
    rw [this, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ => Complex.re_sum _ _
  have hterm : ∀ m ∈ S, ∀ n ∈ S, ((b m * (starRingEnd ℂ) (b n)) * J m n).re ≤
      (if m = n then (t₁ - t₀) * ‖b m‖ ^ 2 else 0) + 2 * (M : ℝ) * (‖b m‖ * ‖b n‖) := by
    intro m hm n hn
    have hM : (0:ℝ) ≤ 2 * (M : ℝ) * (‖b m‖ * ‖b n‖) := by positivity
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte]
      have hJ : J m m = ((t₁ - t₀ : ℝ) : ℂ) := by simp [hJdef, hθdef]
      rw [hJ, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
      nlinarith
    · simp only [hmn, ↓reduceIte, zero_add]
      have hm1 := (Finset.mem_Icc.mp hm)
      have hn1 := (Finset.mem_Icc.mp hn)
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have hθ : 1 / (M : ℝ) ≤ |θ m n| := by
        rcases lt_or_gt_of_ne hmn with h' | h'
        · exact (G6_log_gap hm1.1 hn1.2 h').trans (le_abs_self _)
        · have := G6_log_gap hn1.1 hm1.2 h'
          rw [hθdef, abs_sub_comm]
          exact this.trans (le_abs_self _)
      have hθpos : 0 < |θ m n| := lt_of_lt_of_le (by positivity) hθ
      have hθ0 : θ m n ≠ 0 := abs_pos.mp hθpos
      have hJ : ‖J m n‖ ≤ 2 * (M : ℝ) := by
        refine (G6_int_bound hθ0 t₀ t₁).trans ?_
        rw [div_le_iff₀ hθpos]
        have := mul_le_mul_of_nonneg_left hθ (by positivity : (0:ℝ) ≤ 2 * (M : ℝ))
        rw [show 2 * (M : ℝ) * (1 / (M : ℝ)) = 2 by field_simp] at this
        linarith
      calc _ ≤ ‖(b m * (starRingEnd ℂ) (b n)) * J m n‖ := Complex.re_le_norm _
        _ = ‖b m‖ * ‖b n‖ * ‖J m n‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]
        _ ≤ ‖b m‖ * ‖b n‖ * (2 * (M : ℝ)) := by gcongr
        _ = _ := by ring
  have hcs : (∑ m ∈ S, ‖b m‖) ^ 2 ≤ (M : ℝ) * ∑ m ∈ S, ‖b m‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := fun m => ‖b m‖)
    simpa [hS, Nat.card_Icc] using this
  calc ∫ t in t₀..t₁, ‖Dpoly b M t‖ ^ 2
      = ∑ m ∈ S, ∑ n ∈ S, ((b m * (starRingEnd ℂ) (b n)) * J m n).re := hre
    _ ≤ ∑ m ∈ S, ∑ n ∈ S, ((if m = n then (t₁ - t₀) * ‖b m‖ ^ 2 else 0) +
          2 * (M : ℝ) * (‖b m‖ * ‖b n‖)) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hterm m hm n hn
    _ = (t₁ - t₀) * ∑ m ∈ S, ‖b m‖ ^ 2 + 2 * (M : ℝ) * (∑ m ∈ S, ‖b m‖) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq]
        rw [Finset.mul_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun m hm => ?_
          simp only [hm, ↓reduceIte]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
    _ ≤ (t₁ - t₀) * ∑ m ∈ S, ‖b m‖ ^ 2 + 2 * (M : ℝ) * ((M : ℝ) * ∑ m ∈ S, ‖b m‖ ^ 2) := by
        gcongr
    _ = ((t₁ - t₀) + 2 * (M : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 M, ‖b m‖ ^ 2 := by ring

theorem continuous_primePoly (a : ℕ → ℂ) (j N : ℕ) : Continuous (primePoly a j N) := by
  unfold primePoly
  refine continuous_finsetSum _ fun p hp => ?_
  have hp' : (p ^ j : ℕ) ≠ 0 := pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero
  refine continuous_const.mul ?_
  refine Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hp'))

/-! ## Group 7 (PowerCoefficients): pure Mathlib -/

theorem G7_prod_natCast_cpow {ι : Type*} (s : Finset ι) (n : ι → ℕ) (z : ℂ) :
    ∏ i ∈ s, ((n i : ℕ) : ℂ) ^ z = ((∏ i ∈ s, n i : ℕ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]

theorem G7_exists_perm {k : ℕ} (f f0 : Fin k → ℕ) (h : (List.ofFn f).Perm (List.ofFn f0)) :
    ∃ σ : Equiv.Perm (Fin k), f = f0 ∘ σ := by
  have h1 : (List.ofFn (f ∘ Tuple.sort f)).Perm (List.ofFn (f0 ∘ Tuple.sort f0)) :=
    ((Equiv.Perm.ofFn_comp_perm _ f).trans h).trans (Equiv.Perm.ofFn_comp_perm _ f0).symm
  have h2 : f ∘ Tuple.sort f = f0 ∘ Tuple.sort f0 :=
    List.ofFn_injective (List.Perm.eq_of_sortedLE
      (List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort f))
      (List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort f0)) h1)
  refine ⟨(Tuple.sort f).symm.trans (Tuple.sort f0), ?_⟩
  funext i
  have := congrFun h2 ((Tuple.sort f).symm i)
  simpa using this

theorem G7_perm_of_prod_eq {k j : ℕ} (hj : 1 ≤ j) (f f0 : Fin k → ℕ)
    (hf : ∀ i, (f i).Prime) (hf0 : ∀ i, (f0 i).Prime)
    (h : ∏ i, f i ^ j = ∏ i, f0 i ^ j) : ∃ σ : Equiv.Perm (Fin k), f = f0 ∘ σ := by
  rw [Finset.prod_pow, Finset.prod_pow] at h
  have h' : ∏ i, f i = ∏ i, f0 i := Nat.pow_left_injective (by omega) h
  apply G7_exists_perm
  have e1 := Nat.primeFactorsList_unique (n := ∏ i, f i) (l := List.ofFn f) List.prod_ofFn
    (by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact hf i)
  have e2 := Nat.primeFactorsList_unique (n := ∏ i, f i) (l := List.ofFn f0)
    (by rw [List.prod_ofFn, h'])
    (by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact hf0 i)
  exact e1.trans e2.symm

theorem G7_card_fiber_le {k j : ℕ} (hj : 1 ≤ j) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (m : ℕ) :
    ((Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i ^ j = m)).card ≤
      k.factorial := by
  classical
  rcases ((Fintype.piFinset fun _ : Fin k => S).filter
      (fun f => ∏ i, f i ^ j = m)).eq_empty_or_nonempty with he | ⟨f0, hf0⟩
  · rw [he]; simp
  · have hsub : (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i ^ j = m) ⊆
        (Finset.univ : Finset (Equiv.Perm (Fin k))).image (fun σ : Equiv.Perm (Fin k) => f0 ∘ ⇑σ) := by
      intro f hf
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf hf0
      obtain ⟨σ, hσ⟩ := G7_perm_of_prod_eq hj f f0 (fun i => hS _ (hf.1 i))
        (fun i => hS _ (hf0.1 i)) (hf.2.trans hf0.2.symm)
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, hσ.symm⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
      _ = k.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem primePoly_pow_expand (a : ℕ → ℂ) (j k N : ℕ) (hj : 1 ≤ j) :
    ∃ b : ℕ → ℂ, (∀ t : ℝ, primePoly a j N t ^ k = Dpoly b (N ^ (j * k)) t) ∧
      ∑ m ∈ Finset.Icc 1 (N ^ (j * k)), ‖b m‖ ^ 2 ≤
        (k.factorial : ℝ) * (∑ p ∈ primesUpTo N, ‖a p‖ ^ 2) ^ k := by
  have hS : ∀ p ∈ primesUpTo N, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hSle : ∀ p ∈ primesUpTo N, p ≤ N := fun p hp =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have hmaps : ∀ f ∈ Fintype.piFinset (fun _ : Fin k => primesUpTo N),
      (∏ i, f i ^ j) ∈ Finset.Icc 1 (N ^ (j * k)) := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    rw [Finset.mem_Icc]
    constructor
    · exact Finset.prod_pos (fun i _ => pow_pos (hS _ (hf i)).pos _)
    · calc ∏ i, f i ^ j ≤ ∏ _i : Fin k, N ^ j :=
            Finset.prod_le_prod (fun i _ => Nat.pow_le_pow_left (hSle _ (hf i)) _)
        _ = N ^ (j * k) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  refine ⟨fun m => ∑ f ∈ Fintype.piFinset (fun _ : Fin k => primesUpTo N) with
      ∏ i, f i ^ j = m, ∏ i, a (f i), ?_, ?_⟩
  · intro t
    unfold primePoly Dpoly
    rw [Finset.sum_pow', ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hgm : ∏ i, f i ^ j = m := (Finset.mem_filter.mp hf).2
    rw [Finset.prod_mul_distrib, G7_prod_natCast_cpow (n := fun i => f i ^ j), hgm]
  · calc ∑ m ∈ Finset.Icc 1 (N ^ (j * k)), ‖∑ f ∈ Fintype.piFinset (fun _ : Fin k => primesUpTo N)
            with ∏ i, f i ^ j = m, ∏ i, a (f i)‖ ^ 2
        ≤ ∑ m ∈ Finset.Icc 1 (N ^ (j * k)), (k.factorial : ℝ) *
            ∑ f ∈ Fintype.piFinset (fun _ : Fin k => primesUpTo N) with ∏ i, f i ^ j = m,
              ‖∏ i, a (f i)‖ ^ 2 := by
          gcongr with m hm
          calc ‖∑ f ∈ Fintype.piFinset (fun _ : Fin k => primesUpTo N) with ∏ i, f i ^ j = m,
                  ∏ i, a (f i)‖ ^ 2
              ≤ (∑ f ∈ Fintype.piFinset (fun _ : Fin k => primesUpTo N) with ∏ i, f i ^ j = m,
                  ‖∏ i, a (f i)‖) ^ 2 := by
                gcongr; exact norm_sum_le _ _
            _ ≤ (((Fintype.piFinset fun _ : Fin k => primesUpTo N).filter
                  (fun f => ∏ i, f i ^ j = m)).card : ℝ) *
                ∑ f ∈ Fintype.piFinset (fun _ : Fin k => primesUpTo N) with ∏ i, f i ^ j = m,
                  ‖∏ i, a (f i)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
            _ ≤ _ := by
                gcongr
                exact_mod_cast G7_card_fiber_le hj (primesUpTo N) hS m
      _ = (k.factorial : ℝ) * ∑ f ∈ Fintype.piFinset (fun _ : Fin k => primesUpTo N),
            ‖∏ i, a (f i)‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]
      _ = (k.factorial : ℝ) * (∑ p ∈ primesUpTo N, ‖a p‖ ^ 2) ^ k := by
          rw [Finset.sum_pow']
          congr 1
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [norm_prod, Finset.prod_pow]

/-! ## Group 6 (continued): the moment bound from Groups 6 and 7 -/

theorem primePoly_moment (a : ℕ → ℂ) (j k N : ℕ) (hj : 1 ≤ j) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) :
    ∫ t in t₀..t₁, ‖primePoly a j N t‖ ^ (2 * k) ≤
      ((t₁ - t₀) + 2 * (N : ℝ) ^ (2 * (j * k))) * (k.factorial : ℝ) *
        (∑ p ∈ primesUpTo N, ‖a p‖ ^ 2) ^ k := by
  obtain ⟨b, hb, hbs⟩ := primePoly_pow_expand a j k N hj
  have heq : ∀ t : ℝ, ‖primePoly a j N t‖ ^ (2 * k) = ‖Dpoly b (N ^ (j * k)) t‖ ^ 2 := by
    intro t
    rw [← hb t, norm_pow, ← pow_mul, mul_comm]
  simp_rw [heq]
  refine (mean_value_crude b (N ^ (j * k)) h).trans ?_
  have hc : ((N ^ (j * k) : ℕ) : ℝ) ^ 2 = (N : ℝ) ^ (2 * (j * k)) := by
    push_cast
    rw [← pow_mul, mul_comm]
  rw [hc, mul_assoc]
  have hpos : 0 ≤ (N : ℝ) ^ (2 * (j * k)) := by positivity
  exact mul_le_mul_of_nonneg_left hbs (by linarith)

/-! ### Group 8 helpers -/

/-- Merged taper weight. -/
noncomputable def G8W (u : ℝ) (n : ℕ) : ℝ :=
  if n ≤ ⌊Real.exp u⌋₊ then 1 else (u + u - Real.log n) / u

/-- Remainder index set: non-primes in [1, X] that are not squares of primes up to Y. -/
def G8R (X Y : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 X).filter (fun n => ¬ n.Prime)) \ ((primesUpTo Y).image (fun p => p ^ 2))

/-- A generic term c(n) n^(-σ) n^(-it). -/
noncomputable def G8G (σ t : ℝ) (c : ℕ → ℝ) (n : ℕ) : ℂ :=
  (c n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-((t : ℂ) * Complex.I))

/-- Prime coefficients. -/
noncomputable def G8a1 (σ : ℝ) (X : ℕ) (c : ℕ → ℝ) (p : ℕ) : ℂ :=
  if p ≤ X then (c p : ℂ) * (p : ℂ) ^ (-(σ : ℂ)) else 0

/-- Prime-square coefficients. -/
noncomputable def G8a2 (σ : ℝ) (Y : ℕ) (c : ℕ → ℝ) (p : ℕ) : ℂ :=
  if p ≤ Y then (c (p ^ 2) : ℂ) * ((p ^ 2 : ℕ) : ℂ) ^ (-(σ : ℂ)) else 0

theorem G8_filter_prime (X : ℕ) : (Finset.Icc 1 X).filter Nat.Prime = primesUpTo X := by
  ext n
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩

theorem G8_mem_primesUpTo {p N : ℕ} (hp : p ∈ primesUpTo N) : p.Prime ∧ p ≤ N := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_range] at hp
  exact ⟨hp.2, by omega⟩

theorem G8_split (G : ℕ → ℂ) (X Y : ℕ) (hXY : ∀ p : ℕ, p.Prime → p ≤ Y → p ^ 2 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, G n = ∑ p ∈ primesUpTo X, G p + ∑ p ∈ primesUpTo Y, G (p ^ 2) +
      ∑ n ∈ G8R X Y, G n := by
  have hsub : (primesUpTo Y).image (fun p => p ^ 2) ⊆
      (Finset.Icc 1 X).filter (fun n => ¬ n.Prime) := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hpp, hpY⟩ := G8_mem_primesUpTo hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hpp.ne_zero), hXY p hpp hpY⟩,
      Nat.Prime.not_prime_pow le_rfl⟩
  have himg : ∑ n ∈ (primesUpTo Y).image (fun p => p ^ 2), G n =
      ∑ p ∈ primesUpTo Y, G (p ^ 2) := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact Nat.pow_left_injective (by norm_num) hxy
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) Nat.Prime, G8_filter_prime,
    ← Finset.sum_sdiff hsub, himg, G8R]
  ring

theorem G8_pow_rpow (p k : ℕ) (z : ℝ) : (((p ^ k : ℕ) : ℝ)) ^ z = ((p : ℝ) ^ z) ^ k := by
  push_cast
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_comm,
    Real.rpow_mul_natCast (Nat.cast_nonneg _)]

theorem G8_sq_half (n : ℕ) : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / n := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num
  rw [Real.rpow_neg_one]

theorem G8_x_le (p : ℕ) (hp : 2 ≤ p) : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
  have h2 := G8_sq_half p
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h3 : 1 / (p : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h0 : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  nlinarith

theorem G8_geom (p X : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Finset.Icc 3 X, ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ k ≤ 4 * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 := by
  have hx0 : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx1 := G8_x_le p hp
  rw [← Finset.Ico_add_one_right_eq_Icc]
  refine (geom_sum_Ico_le_of_lt_one hx0 (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h3 : 0 ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 := pow_nonneg hx0 3
  nlinarith

theorem G8_norm_cpow_real (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) :
    ‖(n : ℂ) ^ (-(σ : ℂ))‖ = (n : ℝ) ^ (-σ) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  simp

theorem G8_norm_cpow_I (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  simp

theorem G8_norm_G (σ t : ℝ) (c : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ‖G8G σ t c n‖ = |c n| * (n : ℝ) ^ (-σ) := by
  unfold G8G
  rw [norm_mul, norm_mul, G8_norm_cpow_real n hn, G8_norm_cpow_I n hn, Complex.norm_real,
    Real.norm_eq_abs, mul_one]

theorem G8_rpow_le (n : ℕ) (hn : 1 ≤ n) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

theorem G8_coef_sq (r : ℝ) (n : ℕ) (hn : 1 ≤ n) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ‖(r : ℂ) * (n : ℂ) ^ (-(σ : ℂ))‖ ^ 2 ≤ r ^ 2 / n := by
  rw [norm_mul, G8_norm_cpow_real n hn, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 := G8_rpow_le n hn hσ
  have h0 : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : ((n : ℝ) ^ (-σ)) ^ 2 ≤ ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ h0 h1 2
  rw [G8_sq_half n] at h2
  calc r ^ 2 * ((n : ℝ) ^ (-σ)) ^ 2 ≤ r ^ 2 * (1 / n) := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
    _ = r ^ 2 / n := by ring

theorem G8_sq_le_iff (u : ℝ) (p : ℕ) : p ^ 2 ≤ ⌊Real.exp (2 * u)⌋₊ ↔ p ≤ ⌊Real.exp u⌋₊ := by
  rw [Nat.le_floor_iff (Real.exp_pos _).le, Nat.le_floor_iff (Real.exp_pos _).le]
  have he : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add]; ring
  rw [he]
  push_cast
  exact pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by norm_num)

theorem G8_W_bound {u : ℝ} (hu : 0 < u) {n : ℕ} (hn1 : 1 ≤ n) (hnX : n ≤ ⌊Real.exp (2 * u)⌋₊) :
    |G8W u n| ≤ 1 := by
  unfold G8W
  split_ifs with h
  · norm_num
  · push Not at h
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlt : Real.exp u < n := by
      have h1 := Nat.lt_floor_add_one (Real.exp u)
      have h2 : ⌊Real.exp u⌋₊ + 1 ≤ n := h
      have h3 : ((⌊Real.exp u⌋₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h2
      linarith
    have hle : (n : ℝ) ≤ Real.exp (2 * u) := (Nat.le_floor_iff (Real.exp_pos _).le).mp hnX
    have hl1 : u < Real.log n := (Real.lt_log_iff_exp_lt hn0).mpr hlt
    have hl2 : Real.log n ≤ 2 * u := (Real.log_le_iff_le_exp hn0).mpr hle
    rw [abs_le]
    constructor
    · have : 0 ≤ (u + u - Real.log n) / u := div_nonneg (by linarith) hu.le
      linarith
    · rw [div_le_one hu]; linarith

theorem G8_taper_eq (a : ℕ → ℂ) {u : ℝ} (hu : 0 ≤ u) :
    taper a u = ∑ n ∈ Finset.Icc 1 ⌊Real.exp (2 * u)⌋₊, a n * ((G8W u n : ℝ) : ℂ) := by
  have hYX : ⌊Real.exp u⌋₊ ≤ ⌊Real.exp (u + u)⌋₊ :=
    Nat.floor_le_floor (Real.exp_le_exp.mpr (by linarith))
  have h2 : 2 * u = u + u := by ring
  rw [h2]
  unfold taper
  have hU : Finset.Icc 1 ⌊Real.exp (u + u)⌋₊ =
      Finset.Icc 1 ⌊Real.exp u⌋₊ ∪ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp (u + u)⌋₊ := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hD : Disjoint (Finset.Icc 1 ⌊Real.exp u⌋₊)
      (Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp (u + u)⌋₊) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  rw [hU, Finset.sum_union hD]
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    have : n ≤ ⌊Real.exp u⌋₊ := (Finset.mem_Icc.mp hn).2
    simp [G8W, this]
  · apply Finset.sum_congr rfl
    intro n hn
    have : ¬ n ≤ ⌊Real.exp u⌋₊ := by
      have := (Finset.mem_Ioc.mp hn).1
      omega
    simp [G8W, this]

theorem G8_identity (r : ℕ → ℝ) {u : ℝ} (hu : 0 < u) (σ t : ℝ) :
    taper (fun n => (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) * ((r n : ℝ) : ℂ)) u =
      primePoly (G8a1 σ ⌊Real.exp (2 * u)⌋₊ (fun n => r n * G8W u n)) 1
          ⌊Real.exp (2 * u)⌋₊ t +
        primePoly (G8a2 σ ⌊Real.exp u⌋₊ (fun n => r n * G8W u n)) 2 ⌊Real.exp u⌋₊ t +
        ∑ n ∈ G8R ⌊Real.exp (2 * u)⌋₊ ⌊Real.exp u⌋₊, G8G σ t (fun n => r n * G8W u n) n := by
  rw [G8_taper_eq _ hu.le]
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊Real.exp (2 * u)⌋₊,
      (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) * ((r n : ℝ) : ℂ) * ((G8W u n : ℝ) : ℂ) =
        G8G σ t (fun n => r n * G8W u n) n := by
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (by omega : n ≠ 0)
    unfold G8G
    rw [neg_add, Complex.cpow_add _ _ hn0]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm,
    G8_split _ _ _ (fun p _ hp => (G8_sq_le_iff u p).mpr hp)]
  congr 2
  · unfold primePoly
    apply Finset.sum_congr rfl
    intro p hp
    have hpX := (G8_mem_primesUpTo hp).2
    simp only [G8a1, G8G, hpX, ↓reduceIte, pow_one]
  · unfold primePoly
    apply Finset.sum_congr rfl
    intro p hp
    have hpY := (G8_mem_primesUpTo hp).2
    simp only [G8a2, G8G, hpY, ↓reduceIte]

theorem G8_tail (c B : ℕ → ℝ) (X Y : ℕ) (hXY : ∀ p : ℕ, p.Prime → p ^ 2 ≤ X → p ≤ Y)
    (hc0 : ∀ n, ¬ IsPrimePow n → c n = 0) (hB0 : ∀ p, 0 ≤ B p)
    (hB : ∀ p k : ℕ, p.Prime → 3 ≤ k → p ^ k ≤ X → |c (p ^ k)| ≤ B p) {σ : ℝ}
    (hσ : 1 / 2 ≤ σ) :
    ∑ n ∈ G8R X Y, |c n| * (n : ℝ) ^ (-σ) ≤
      4 * ∑ p ∈ primesUpTo X, B p * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 := by
  have hf0 : ∀ n : ℕ, 0 ≤ |c n| * (n : ℝ) ^ (-σ) :=
    fun n => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hx0 : ∀ p : ℕ, 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
    fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha : ∑ n ∈ G8R X Y, |c n| * (n : ℝ) ^ (-σ) =
      ∑ n ∈ (G8R X Y).filter (fun n => n ∈ ((primesUpTo X ×ˢ Finset.Icc 3 X).filter
        (fun pk : ℕ × ℕ => pk.1 ^ pk.2 ≤ X)).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)),
        |c n| * (n : ℝ) ^ (-σ) := by
    rw [Finset.sum_filter_of_ne]
    intro n hn hfn
    have hcn : c n ≠ 0 := by
      intro h
      apply hfn
      simp [h]
    have hpp : IsPrimePow n := by
      by_contra h
      exact hcn (hc0 n h)
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    simp only [G8R, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_image] at hn
    obtain ⟨⟨⟨_, hX⟩, hnp⟩, hnsq⟩ := hn
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hnp (by simpa using hp)
    have hk2 : k ≠ 2 := by
      rintro rfl
      apply hnsq
      refine ⟨p, ?_, rfl⟩
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hXY p hp hX), hp⟩
    refine Finset.mem_image.mpr ⟨(p, k), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, primesUpTo, Finset.mem_range,
      Finset.mem_Icc]
    have hpk : p ≤ p ^ k := Nat.le_self_pow (by omega) p
    have hkk : k < p ^ k :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le k)
    exact ⟨⟨⟨by omega, hp⟩, by omega, by omega⟩, hX⟩
  rw [ha]
  calc _ ≤ ∑ n ∈ ((primesUpTo X ×ˢ Finset.Icc 3 X).filter
        (fun pk : ℕ × ℕ => pk.1 ^ pk.2 ≤ X)).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2),
          |c n| * (n : ℝ) ^ (-σ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2)
          (fun i _ _ => hf0 i)
    _ ≤ ∑ pk ∈ (primesUpTo X ×ˢ Finset.Icc 3 X).filter
        (fun pk : ℕ × ℕ => pk.1 ^ pk.2 ≤ X),
          |c (pk.1 ^ pk.2)| * (((pk.1 ^ pk.2 : ℕ) : ℝ)) ^ (-σ) :=
        Finset.sum_image_le_of_nonneg (fun u _ => hf0 u)
    _ ≤ ∑ pk ∈ (primesUpTo X ×ˢ Finset.Icc 3 X).filter
        (fun pk : ℕ × ℕ => pk.1 ^ pk.2 ≤ X),
          B pk.1 * ((pk.1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ pk.2 := by
        apply Finset.sum_le_sum
        intro pk hpk
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpk
        obtain ⟨⟨hp, ⟨hk3, _⟩⟩, hpkX⟩ := hpk
        have hpp := (G8_mem_primesUpTo hp).1
        have h1 : 1 ≤ pk.1 ^ pk.2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hpp.ne_zero)
        have h2 := G8_rpow_le _ h1 hσ
        rw [G8_pow_rpow _ _ (-(1 / 2 : ℝ))] at h2
        exact mul_le_mul (hB _ _ hpp hk3 hpkX) h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (hB0 _)
    _ ≤ ∑ pk ∈ primesUpTo X ×ˢ Finset.Icc 3 X,
          B pk.1 * ((pk.1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ pk.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (hB0 _) (pow_nonneg (hx0 _) _))
    _ = ∑ p ∈ primesUpTo X, B p * ∑ k ∈ Finset.Icc 3 X, ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
        rw [Finset.sum_product]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ primesUpTo X, B p * (4 * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3) := by
        apply Finset.sum_le_sum
        intro p hp
        exact mul_le_mul_of_nonneg_left (G8_geom p X (G8_mem_primesUpTo hp).1.two_le) (hB0 p)
    _ = 4 * ∑ p ∈ primesUpTo X, B p * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring

theorem G8_const : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℕ,
    ∑ p ∈ primesUpTo X, Real.log (p : ℝ) * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 ≤ K := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hnn : ∀ n : ℕ, 0 ≤ ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ :=
    fun n => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨4 * ∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹, mul_nonneg (by norm_num) (tsum_nonneg hnn), ?_⟩
  intro X
  have hpt : ∀ p ∈ primesUpTo X, Real.log (p : ℝ) * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 ≤
      4 * ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (G8_mem_primesUpTo hp).1.pos
    have hlog : Real.log p ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) :=
      Real.log_le_rpow_div hp0.le (by norm_num)
    have hx3 : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hp0.le]
      norm_num
    rw [hx3]
    have hmul : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) = ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hp0, ← Real.rpow_neg hp0.le]
      norm_num
    calc Real.log p * (p : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ((p : ℝ) ^ (1 / 4 : ℝ) / (1 / 4)) * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hp0.le _)
      _ = 4 * ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by rw [← hmul]; ring
  calc _ ≤ ∑ p ∈ primesUpTo X, 4 * ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ := Finset.sum_le_sum hpt
    _ = 4 * ∑ p ∈ primesUpTo X, ((p : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by rw [Finset.mul_sum]
    _ ≤ 4 * ∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
        gcongr
        exact hs.sum_le_tsum _ (fun i _ => hnn i)

theorem G8_one_le_two_log (p : ℕ) (hp : p.Prime) : 1 ≤ 2 * Real.log (p : ℝ) := by
  have h2 : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have := Real.log_two_gt_d9
  linarith

theorem G8_norm_tail (r : ℕ → ℝ) {u : ℝ} (σ t : ℝ) (B : ℕ → ℝ)
    (hc0 : ∀ n, ¬ IsPrimePow n → r n * G8W u n = 0) (hB0 : ∀ p, 0 ≤ B p)
    (hB : ∀ p k : ℕ, p.Prime → 3 ≤ k → p ^ k ≤ ⌊Real.exp (2 * u)⌋₊ →
      |r (p ^ k) * G8W u (p ^ k)| ≤ B p) (hσ : 1 / 2 ≤ σ) :
    ‖∑ n ∈ G8R ⌊Real.exp (2 * u)⌋₊ ⌊Real.exp u⌋₊, G8G σ t (fun n => r n * G8W u n) n‖ ≤
      4 * ∑ p ∈ primesUpTo ⌊Real.exp (2 * u)⌋₊, B p * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 := by
  refine (norm_sum_le _ _).trans ?_
  have heq : ∑ n ∈ G8R ⌊Real.exp (2 * u)⌋₊ ⌊Real.exp u⌋₊,
      ‖G8G σ t (fun n => r n * G8W u n) n‖ =
      ∑ n ∈ G8R ⌊Real.exp (2 * u)⌋₊ ⌊Real.exp u⌋₊, |r n * G8W u n| * (n : ℝ) ^ (-σ) := by
    apply Finset.sum_congr rfl
    intro n hn
    have h1 : 1 ≤ n := by
      simp only [G8R, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hn
      exact hn.1.1.1
    exact G8_norm_G σ t _ n h1
  rw [heq]
  exact G8_tail (fun n => r n * G8W u n) B _ _ (fun p _ hp => (G8_sq_le_iff u p).mp hp) hc0 hB0
    hB hσ

theorem G8_sig1_ge {u : ℝ} (hu : 0 < u) : 1 / 2 ≤ sig1 u := by
  unfold sig1
  have : 0 ≤ 2 / u := by positivity
  linarith

/-! ## Group 8 (PolyDecomposition): pure Mathlib (+ Group 5) -/

theorem Dol_im_decomp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 2 ≤ u → ∃ a₁ a₂ : ℕ → ℂ,
      (∀ p : ℕ, p.Prime → ‖a₁ p‖ ^ 2 ≤ 1 / (p : ℝ)) ∧
      (∀ p : ℕ, p.Prime → ‖a₂ p‖ ^ 2 ≤ 1 / (p : ℝ) ^ 2) ∧
      ∀ t : ℝ, |(Dol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)).im| ≤
        ‖primePoly a₁ 1 ⌊Real.exp (2 * u)⌋₊ t‖ + ‖primePoly a₂ 2 ⌊Real.exp u⌋₊ t‖ + C := by
  obtain ⟨K, hK0, hK⟩ := G8_const
  refine ⟨4 * (2 * K), by positivity, ?_⟩
  intro u hu
  have hu0 : 0 < u := by linarith
  have hσ := G8_sig1_ge hu0
  have hr : ∀ n : ℕ, |ArithmeticFunction.vonMangoldt n / Real.log n| ≤ 1 := by
    intro n
    rw [abs_le]
    have h1 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have h2 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have h3 : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    constructor
    · have := div_nonneg h1 h2
      linarith
    · exact div_le_one_of_le₀ h3 h2
  have hc1 : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊Real.exp (2 * u)⌋₊ →
      |ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n| ≤ 1 := by
    intro n h1 h2
    rw [abs_mul]
    have := G8_W_bound hu0 h1 h2
    calc _ ≤ 1 * 1 := mul_le_mul (hr n) this (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  refine ⟨G8a1 (sig1 u) ⌊Real.exp (2 * u)⌋₊
      (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n),
    G8a2 (sig1 u) ⌊Real.exp u⌋₊
      (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n), ?_, ?_, ?_⟩
  · intro p hp
    unfold G8a1
    split_ifs with h
    · refine (G8_coef_sq _ _ hp.one_lt.le hσ).trans ?_
      have hsq : (ArithmeticFunction.vonMangoldt p / Real.log p * G8W u p) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        have := hc1 p hp.one_lt.le h
        nlinarith [abs_nonneg (ArithmeticFunction.vonMangoldt p / Real.log p * G8W u p)]
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      exact div_le_div_of_nonneg_right hsq hp0.le
    · simp
  · intro p hp
    unfold G8a2
    split_ifs with h
    · have h1 : 1 ≤ p ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
      refine (G8_coef_sq _ _ h1 hσ).trans ?_
      have hsq : (ArithmeticFunction.vonMangoldt (p ^ 2) / Real.log ((p ^ 2 : ℕ) : ℝ) *
          G8W u (p ^ 2)) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        have := hc1 (p ^ 2) h1 ((G8_sq_le_iff u p).mpr h)
        nlinarith [abs_nonneg (ArithmeticFunction.vonMangoldt (p ^ 2) /
          Real.log ((p ^ 2 : ℕ) : ℝ) * G8W u (p ^ 2))]
      have hp0 : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      calc _ ≤ 1 / ((p ^ 2 : ℕ) : ℝ) := div_le_div_of_nonneg_right hsq hp0.le
        _ = 1 / (p : ℝ) ^ 2 := by push_cast; ring
    · simp
  · intro t
    have hid : Dol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I) =
        primePoly (G8a1 (sig1 u) ⌊Real.exp (2 * u)⌋₊
            (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n)) 1
            ⌊Real.exp (2 * u)⌋₊ t +
          primePoly (G8a2 (sig1 u) ⌊Real.exp u⌋₊
            (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n)) 2
            ⌊Real.exp u⌋₊ t +
          ∑ n ∈ G8R ⌊Real.exp (2 * u)⌋₊ ⌊Real.exp u⌋₊, G8G (sig1 u) t
            (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n) n :=
      G8_identity (fun n => ArithmeticFunction.vonMangoldt n / Real.log n) hu0 (sig1 u) t
    have htail := G8_norm_tail (fun n => ArithmeticFunction.vonMangoldt n / Real.log n)
      (sig1 u) t (fun p => 2 * Real.log (p : ℝ))
      (fun n hn => by simp [ArithmeticFunction.vonMangoldt_apply, hn])
      (fun p => mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))
      (fun p k hp hk hpk => (hc1 _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
        hpk).trans (G8_one_le_two_log p hp)) hσ
    have hK2 : 4 * ∑ p ∈ primesUpTo ⌊Real.exp (2 * u)⌋₊,
        2 * Real.log (p : ℝ) * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 ≤ 4 * (2 * K) := by
      have := hK ⌊Real.exp (2 * u)⌋₊
      have heq : ∑ p ∈ primesUpTo ⌊Real.exp (2 * u)⌋₊,
          2 * Real.log (p : ℝ) * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 =
          2 * ∑ p ∈ primesUpTo ⌊Real.exp (2 * u)⌋₊,
            Real.log (p : ℝ) * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      rw [heq]
      linarith
    rw [hid]
    refine (Complex.abs_im_le_norm _).trans ?_
    refine (norm_add_le _ _).trans ?_
    have h12 := norm_add_le
      (primePoly (G8a1 (sig1 u) ⌊Real.exp (2 * u)⌋₊
        (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n)) 1
        ⌊Real.exp (2 * u)⌋₊ t)
      (primePoly (G8a2 (sig1 u) ⌊Real.exp u⌋₊
        (fun n => ArithmeticFunction.vonMangoldt n / Real.log n * G8W u n)) 2
        ⌊Real.exp u⌋₊ t)
    linarith

theorem Pol_decomp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 2 ≤ u → ∃ a₁ : ℕ → ℂ,
      (∀ p : ℕ, p.Prime → ‖a₁ p‖ ^ 2 ≤ Real.log (p : ℝ) ^ 2 / (p : ℝ)) ∧
      ∀ t : ℝ, ‖Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ‖primePoly a₁ 1 ⌊Real.exp (2 * u)⌋₊ t‖ + C * u := by
  obtain ⟨K, hK0, hK⟩ := G8_const
  obtain ⟨c0, hc0, hc0b⟩ := sum_log_div_prime_le
  refine ⟨1 + (c0 + 4 * K) / 2, by positivity, ?_⟩
  intro u hu
  have hu0 : 0 < u := by linarith
  have hσ := G8_sig1_ge hu0
  have hc1 : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊Real.exp (2 * u)⌋₊ →
      |ArithmeticFunction.vonMangoldt n * G8W u n| ≤ ArithmeticFunction.vonMangoldt n := by
    intro n h1 h2
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have := G8_W_bound hu0 h1 h2
    calc _ ≤ ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul_of_nonneg_left this ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := by ring
  refine ⟨G8a1 (sig1 u) ⌊Real.exp (2 * u)⌋₊
      (fun n => ArithmeticFunction.vonMangoldt n * G8W u n), ?_, ?_⟩
  · intro p hp
    unfold G8a1
    split_ifs with h
    · refine (G8_coef_sq _ _ hp.one_lt.le hσ).trans ?_
      have hsq : (ArithmeticFunction.vonMangoldt p * G8W u p) ^ 2 ≤ Real.log (p : ℝ) ^ 2 := by
        rw [← sq_abs]
        have := hc1 p hp.one_lt.le h
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at this ⊢
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      exact div_le_div_of_nonneg_right hsq hp0.le
    · simp
      positivity
  · intro t
    have hid : Pol u ((sig1 u : ℂ) + (t : ℂ) * Complex.I) =
        primePoly (G8a1 (sig1 u) ⌊Real.exp (2 * u)⌋₊
            (fun n => ArithmeticFunction.vonMangoldt n * G8W u n)) 1
            ⌊Real.exp (2 * u)⌋₊ t +
          primePoly (G8a2 (sig1 u) ⌊Real.exp u⌋₊
            (fun n => ArithmeticFunction.vonMangoldt n * G8W u n)) 2
            ⌊Real.exp u⌋₊ t +
          ∑ n ∈ G8R ⌊Real.exp (2 * u)⌋₊ ⌊Real.exp u⌋₊, G8G (sig1 u) t
            (fun n => ArithmeticFunction.vonMangoldt n * G8W u n) n :=
      G8_identity (fun n => ArithmeticFunction.vonMangoldt n) hu0 (sig1 u) t
    have htail := G8_norm_tail (fun n => ArithmeticFunction.vonMangoldt n)
      (sig1 u) t (fun p => Real.log (p : ℝ))
      (fun n hn => by simp [ArithmeticFunction.vonMangoldt_apply, hn])
      (fun p => Real.log_natCast_nonneg p)
      (fun p k hp hk hpk => by
        have h := hc1 _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)) hpk
        have hΛ : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log (p : ℝ) := by
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
            ArithmeticFunction.vonMangoldt_apply_prime hp]
        show |ArithmeticFunction.vonMangoldt (p ^ k) * G8W u (p ^ k)| ≤ Real.log (p : ℝ)
        rw [hΛ] at h ⊢
        exact h) hσ
    have hK4 := hK ⌊Real.exp (2 * u)⌋₊
    -- the prime-square part
    have hsq : ‖primePoly (G8a2 (sig1 u) ⌊Real.exp u⌋₊
        (fun n => ArithmeticFunction.vonMangoldt n * G8W u n)) 2 ⌊Real.exp u⌋₊ t‖ ≤
        u + c0 := by
      unfold primePoly
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ p ∈ primesUpTo ⌊Real.exp u⌋₊,
          ‖G8a2 (sig1 u) ⌊Real.exp u⌋₊
            (fun n => ArithmeticFunction.vonMangoldt n * G8W u n) p *
            ((p ^ 2 : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ≤ Real.log (p : ℝ) / (p : ℝ) := by
        intro p hp
        obtain ⟨hpp, hpY⟩ := G8_mem_primesUpTo hp
        have h1 : 1 ≤ p ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hpp.ne_zero)
        rw [norm_mul, G8_norm_cpow_I _ h1, mul_one]
        unfold G8a2
        simp only [hpY, ↓reduceIte]
        rw [norm_mul, G8_norm_cpow_real _ h1, Complex.norm_real, Real.norm_eq_abs]
        have hc := hc1 (p ^ 2) h1 ((G8_sq_le_iff u p).mpr hpY)
        have hΛ : ArithmeticFunction.vonMangoldt (p ^ 2) = Real.log (p : ℝ) := by
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
            ArithmeticFunction.vonMangoldt_apply_prime hpp]
        rw [hΛ] at hc ⊢
        have hr := G8_rpow_le _ h1 hσ
        rw [G8_pow_rpow _ _ (-(1 / 2 : ℝ)), G8_sq_half] at hr
        have hr0 : 0 ≤ ((p ^ 2 : ℕ) : ℝ) ^ (-sig1 u) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        calc _ ≤ Real.log (p : ℝ) * (1 / (p : ℝ)) :=
              mul_le_mul hc hr hr0 (Real.log_natCast_nonneg p)
          _ = _ := by ring
      refine (Finset.sum_le_sum hpt).trans ?_
      refine (hc0b _).trans ?_
      have hY1 : 1 ≤ ⌊Real.exp u⌋₊ := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp hu0.le)
      have hY0 : (0 : ℝ) < (⌊Real.exp u⌋₊ : ℝ) := by exact_mod_cast hY1
      have hlog : Real.log (⌊Real.exp u⌋₊ : ℝ) ≤ u := by
        calc Real.log (⌊Real.exp u⌋₊ : ℝ) ≤ Real.log (Real.exp u) :=
              Real.log_le_log hY0 (Nat.floor_le (Real.exp_pos u).le)
          _ = u := Real.log_exp u
      linarith
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    have h12 := norm_add_le
      (primePoly (G8a1 (sig1 u) ⌊Real.exp (2 * u)⌋₊
        (fun n => ArithmeticFunction.vonMangoldt n * G8W u n)) 1
        ⌊Real.exp (2 * u)⌋₊ t)
      (primePoly (G8a2 (sig1 u) ⌊Real.exp u⌋₊
        (fun n => ArithmeticFunction.vonMangoldt n * G8W u n)) 2
        ⌊Real.exp u⌋₊ t)
    have hCu : u + c0 + 4 * K ≤ (1 + (c0 + 4 * K) / 2) * u := by
      have : 0 ≤ c0 + 4 * K := by positivity
      nlinarith
    linarith

/-! ## Group 9 (PointwiseLarge): pure Mathlib from Groups 1, 4, 5, 8 -/

theorem Serr_pointwise_large (hRH : RHyp) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, Real.exp (8 * (k : ℝ)) ≤ T → ∃ a₁ a₂ b₁ : ℕ → ℂ,
      (∀ p : ℕ, p.Prime → ‖a₁ p‖ ^ 2 ≤ 1 / (p : ℝ)) ∧
      (∀ p : ℕ, p.Prime → ‖a₂ p‖ ^ 2 ≤ 1 / (p : ℝ) ^ 2) ∧
      (∑ p ∈ primesUpTo ⌊Real.exp (2 * uk T k)⌋₊, ‖b₁ p‖ ^ 2 ≤ C) ∧
      ∀ t ∈ Set.Icc T (2 * T), ¬ IsOrd t →
        |Serr t| ≤ ‖primePoly a₁ 1 ⌊Real.exp (2 * uk T k)⌋₊ t‖ +
          ‖primePoly a₂ 2 ⌊Real.exp (uk T k)⌋₊ t‖ +
          ‖primePoly b₁ 1 ⌊Real.exp (2 * uk T k)⌋₊ t‖ + C := by
  obtain ⟨C0, hC0, hS⟩ := Serr_sub_Sapprox
  obtain ⟨K, hK, hSel⟩ := selberg_Sapprox hRH
  obtain ⟨CD, hCD, hDol⟩ := Dol_im_decomp
  obtain ⟨CP, hCP, hPol⟩ := Pol_decomp
  obtain ⟨c, hc, hML⟩ := sum_log_sq_div_prime_le
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hC1nn : 0 ≤ 7 / 8 + C0 / 10 + CD + K * CP + K * (8 * (k : ℝ) + 1) := by positivity
  refine ⟨max (7 / 8 + C0 / 10 + CD + K * CP + K * (8 * (k : ℝ) + 1)) (K ^ 2 * (4 + c)),
    le_max_of_le_left hC1nn, ?_⟩
  intro T hT
  have hexp8 : (10 : ℝ) ≤ Real.exp (8 * (k : ℝ)) := by
    have h4 : (5 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ); linarith
    have h8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
    have : Real.exp 8 ≤ Real.exp (8 * (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have hT10 : 10 ≤ T := le_trans hexp8 hT
  have hTpos : 0 < T := by linarith
  have hlogT : 8 * (k : ℝ) ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hTpos]; exact hT
  have hu : uk T k = Real.log T / (4 * (k : ℝ)) := rfl
  have hlogTu : Real.log T = 4 * (k : ℝ) * uk T k := by
    rw [hu]; field_simp
  have hu2 : 2 ≤ uk T k := by
    rw [hu, le_div_iff₀ (by positivity)]; linarith
  have hupos : 0 < uk T k := by linarith
  have h2u : 2 * uk T k ≤ Real.log T := by
    rw [hlogTu]; nlinarith
  have hexp2u : Real.exp (2 * uk T k) ≤ T := by
    calc Real.exp (2 * uk T k) ≤ Real.exp (Real.log T) := Real.exp_le_exp.mpr h2u
      _ = T := Real.exp_log hTpos
  obtain ⟨a₁, a₂, ha₁, ha₂, hD⟩ := hDol (uk T k) hu2
  obtain ⟨a₁P, ha₁P, hP⟩ := hPol (uk T k) hu2
  have hKu : 0 ≤ K / uk T k := div_nonneg hK.le hupos.le
  refine ⟨a₁, a₂, fun p => ((K / uk T k : ℝ) : ℂ) * a₁P p, ha₁, ha₂, ?_, ?_⟩
  · have hX1 : 1 ≤ ⌊Real.exp (2 * uk T k)⌋₊ := by
      apply Nat.le_floor
      simp only [Nat.cast_one]
      exact Real.one_le_exp (by linarith)
    have hlogX : Real.log (⌊Real.exp (2 * uk T k)⌋₊ : ℝ) ≤ 2 * uk T k := by
      have : (⌊Real.exp (2 * uk T k)⌋₊ : ℝ) ≤ Real.exp (2 * uk T k) :=
        Nat.floor_le (Real.exp_pos _).le
      calc Real.log (⌊Real.exp (2 * uk T k)⌋₊ : ℝ)
          ≤ Real.log (Real.exp (2 * uk T k)) :=
            Real.log_le_log (by exact_mod_cast hX1) this
        _ = 2 * uk T k := Real.log_exp _
    have hlogX0 : 0 ≤ Real.log (⌊Real.exp (2 * uk T k)⌋₊ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hX1)
    have hsum : ∑ p ∈ primesUpTo ⌊Real.exp (2 * uk T k)⌋₊,
        ‖((K / uk T k : ℝ) : ℂ) * a₁P p‖ ^ 2 =
        (K / uk T k) ^ 2 * ∑ p ∈ primesUpTo ⌊Real.exp (2 * uk T k)⌋₊, ‖a₁P p‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hKu, mul_pow]
    have hsa : ∑ p ∈ primesUpTo ⌊Real.exp (2 * uk T k)⌋₊, ‖a₁P p‖ ^ 2 ≤
        ∑ p ∈ primesUpTo ⌊Real.exp (2 * uk T k)⌋₊, Real.log (p : ℝ) ^ 2 / (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      exact ha₁P p (Finset.mem_filter.mp hp).2
    have hML' := hML _ hX1
    have hsq : Real.log (⌊Real.exp (2 * uk T k)⌋₊ : ℝ) *
        (Real.log (⌊Real.exp (2 * uk T k)⌋₊ : ℝ) + c) ≤ uk T k ^ 2 * (4 + c) := by
      have h1 : Real.log (⌊Real.exp (2 * uk T k)⌋₊ : ℝ) *
          (Real.log (⌊Real.exp (2 * uk T k)⌋₊ : ℝ) + c) ≤ (2 * uk T k) * (2 * uk T k + c) :=
        mul_le_mul hlogX (by linarith) (by positivity) (by linarith)
      have h2 : 0 ≤ uk T k * c * (uk T k - 2) :=
        mul_nonneg (mul_nonneg hupos.le hc) (by linarith)
      nlinarith
    rw [hsum]
    calc (K / uk T k) ^ 2 * ∑ p ∈ primesUpTo ⌊Real.exp (2 * uk T k)⌋₊, ‖a₁P p‖ ^ 2
        ≤ (K / uk T k) ^ 2 * (uk T k ^ 2 * (4 + c)) :=
          mul_le_mul_of_nonneg_left (hsa.trans (hML'.trans hsq)) (by positivity)
      _ = K ^ 2 * (4 + c) := by field_simp
      _ ≤ _ := le_max_right _ _
  · intro t ht hno
    obtain ⟨htT, ht2T⟩ := ht
    have ht10 : 10 ≤ t := by linarith
    have htpos : 0 < t := by linarith
    have hSt := hS t (by linarith) hno
    have hSelt := hSel (uk T k) t hu2 ht10 (hexp2u.trans htT) hno
    have hDt := hD t
    have hPt := hP t
    have hb : ‖primePoly (fun p => ((K / uk T k : ℝ) : ℂ) * a₁P p) 1
        ⌊Real.exp (2 * uk T k)⌋₊ t‖ =
        K / uk T k * ‖primePoly a₁P 1 ⌊Real.exp (2 * uk T k)⌋₊ t‖ := by
      have : primePoly (fun p => ((K / uk T k : ℝ) : ℂ) * a₁P p) 1 ⌊Real.exp (2 * uk T k)⌋₊ t =
          ((K / uk T k : ℝ) : ℂ) * primePoly a₁P 1 ⌊Real.exp (2 * uk T k)⌋₊ t := by
        unfold primePoly
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hKu]
    have hlogt : Real.log t / uk T k ≤ 8 * (k : ℝ) := by
      have h1 : Real.log t ≤ Real.log (2 * T) := Real.log_le_log htpos ht2T
      have h2 : Real.log (2 * T) = Real.log 2 + Real.log T :=
        Real.log_mul (by norm_num) hTpos.ne'
      have h3 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
      rw [div_le_iff₀ hupos]
      nlinarith
    have hC0t : C0 / t ≤ C0 / 10 := div_le_div_of_nonneg_left hC0.le (by norm_num) ht10
    have hpol : ‖Pol (uk T k) ((sig1 (uk T k) : ℂ) + (t : ℂ) * Complex.I)‖ / uk T k ≤
        ‖primePoly a₁P 1 ⌊Real.exp (2 * uk T k)⌋₊ t‖ / uk T k + CP := by
      rw [div_add' _ _ _ hupos.ne', div_le_div_iff_of_pos_right hupos]
      linarith
    have hE1 : K * (‖Pol (uk T k) ((sig1 (uk T k) : ℂ) + (t : ℂ) * Complex.I)‖ / uk T k) ≤
        K / uk T k * ‖primePoly a₁P 1 ⌊Real.exp (2 * uk T k)⌋₊ t‖ + K * CP := by
      calc _ ≤ K * (‖primePoly a₁P 1 ⌊Real.exp (2 * uk T k)⌋₊ t‖ / uk T k + CP) :=
            mul_le_mul_of_nonneg_left hpol hK.le
        _ = _ := by ring
    have hE2 : K * (Real.log t / uk T k) ≤ K * (8 * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogt hK.le
    have hE : K * (‖Pol (uk T k) ((sig1 (uk T k) : ℂ) + (t : ℂ) * Complex.I)‖ / uk T k +
        Real.log t / uk T k + 1) ≤
        K / uk T k * ‖primePoly a₁P 1 ⌊Real.exp (2 * uk T k)⌋₊ t‖ + K * CP +
          K * (8 * (k : ℝ)) + K := by
      have : K * (‖Pol (uk T k) ((sig1 (uk T k) : ℂ) + (t : ℂ) * Complex.I)‖ / uk T k +
          Real.log t / uk T k + 1) =
          K * (‖Pol (uk T k) ((sig1 (uk T k) : ℂ) + (t : ℂ) * Complex.I)‖ / uk T k) +
          K * (Real.log t / uk T k) + K := by ring
      linarith
    have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hSap : |Sapprox t| ≤
        |(Dol (uk T k) ((sig1 (uk T k) : ℂ) + (t : ℂ) * Complex.I)).im| +
        K * (‖Pol (uk T k) ((sig1 (uk T k) : ℂ) + (t : ℂ) * Complex.I)‖ / uk T k +
          Real.log t / uk T k + 1) := by
      have h1 : |Real.pi * Sapprox t| ≤
          |(Dol (uk T k) ((sig1 (uk T k) : ℂ) + (t : ℂ) * Complex.I)).im| +
          K * (‖Pol (uk T k) ((sig1 (uk T k) : ℂ) + (t : ℂ) * Complex.I)‖ / uk T k +
            Real.log t / uk T k + 1) := by
        have := abs_sub_abs_le_abs_sub (Real.pi * Sapprox t)
          (Dol (uk T k) ((sig1 (uk T k) : ℂ) + (t : ℂ) * Complex.I)).im
        linarith
      have h2 : |Sapprox t| ≤ |Real.pi * Sapprox t| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        exact le_mul_of_one_le_left (abs_nonneg _) hpi
      linarith
    have hSerr : |Serr t| ≤ C0 / t + 7 / 8 + |Sapprox t| := by
      have := abs_sub_abs_le_abs_sub (Serr t) (7 / 8 + Sapprox t)
      have h2 : |7 / 8 + Sapprox t| ≤ 7 / 8 + |Sapprox t| := by
        have := abs_add_le (7 / 8 : ℝ) (Sapprox t)
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8)] at this
        exact this
      have h3 : Serr t - (7 / 8 + Sapprox t) = Serr t - 7 / 8 - Sapprox t := by ring
      rw [h3] at this
      linarith
    rw [hb]
    have hmax := le_max_left (7 / 8 + C0 / 10 + CD + K * CP + K * (8 * (k : ℝ) + 1))
      (K ^ 2 * (4 + c))
    nlinarith

/-! ## Group 10 (MomentIntegration): pure Mathlib -/

theorem ordinates_finite {T₁ : ℝ} (h : 0 < T₁) (T₂ : ℝ) :
    {t : ℝ | t ∈ Set.Icc T₁ T₂ ∧ IsOrd t}.Finite := by
  apply ((zeros_finite T₂).image Complex.im).subset
  rintro t ⟨⟨h1, h2⟩, ρ, hr0, hr1, hz, rfl⟩
  exact ⟨ρ, ⟨hr0, hr1, by linarith, h2, hz⟩, rfl⟩

theorem G10_pow_le_four (n : ℕ) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) : (a + b + c + d) ^ n ≤ 4 ^ n * (a ^ n + b ^ n + c ^ n + d ^ n) := by
  have key : max (max a b) (max c d) = a ∨ max (max a b) (max c d) = b ∨
      max (max a b) (max c d) = c ∨ max (max a b) (max c d) = d := by
    rcases max_choice (max a b) (max c d) with h | h <;> rw [h]
    · rcases max_choice a b with h' | h' <;> simp [h']
    · rcases max_choice c d with h' | h' <;> simp [h']
  have h1 : a ≤ max (max a b) (max c d) := le_trans (le_max_left a b) (le_max_left _ _)
  have h2 : b ≤ max (max a b) (max c d) := le_trans (le_max_right a b) (le_max_left _ _)
  have h3 : c ≤ max (max a b) (max c d) := le_trans (le_max_left c d) (le_max_right _ _)
  have h4 : d ≤ max (max a b) (max c d) := le_trans (le_max_right c d) (le_max_right _ _)
  have hm0 : 0 ≤ max (max a b) (max c d) := ha.trans h1
  have hmn : max (max a b) (max c d) ^ n ≤ a ^ n + b ^ n + c ^ n + d ^ n := by
    have := pow_nonneg ha n
    have := pow_nonneg hb n
    have := pow_nonneg hc n
    have := pow_nonneg hd n
    rcases key with h | h | h | h <;> rw [h] <;> linarith
  calc (a + b + c + d) ^ n ≤ (4 * max (max a b) (max c d)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith) n
    _ = 4 ^ n * max (max a b) (max c d) ^ n := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmn (by positivity)

theorem integral_pow_le_of_pointwise (k : ℕ) {T : ℝ} (hT : 0 < T) (f g₁ g₂ g₃ : ℝ → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hg₃ : Continuous g₃)
    (hg₁0 : ∀ t, 0 ≤ g₁ t) (hg₂0 : ∀ t, 0 ≤ g₂ t) (hg₃0 : ∀ t, 0 ≤ g₃ t)
    {E : Set ℝ} (hE : E.Finite)
    (hf : ∀ t ∈ Set.Icc T (2 * T), t ∉ E → |f t| ≤ g₁ t + g₂ t + g₃ t + C) :
    ∫ t in T..2 * T, f t ^ (2 * k) ≤
      4 ^ (2 * k) * ((∫ t in T..2 * T, g₁ t ^ (2 * k)) + (∫ t in T..2 * T, g₂ t ^ (2 * k)) +
        (∫ t in T..2 * T, g₃ t ^ (2 * k)) + T * C ^ (2 * k)) := by
  have hT2 : T ≤ 2 * T := by linarith
  have hfn : ∀ t, f t ^ (2 * k) = |f t| ^ (2 * k) := by
    intro t
    rw [pow_mul, pow_mul, sq_abs]
  have hfn0 : ∀ t, 0 ≤ f t ^ (2 * k) := fun t => by rw [hfn]; positivity
  have hGc : Continuous (fun t => 4 ^ (2 * k) * (g₁ t ^ (2 * k) + g₂ t ^ (2 * k) +
      g₃ t ^ (2 * k) + C ^ (2 * k))) := by fun_prop
  have hGi : IntegrableOn (fun t => 4 ^ (2 * k) * (g₁ t ^ (2 * k) + g₂ t ^ (2 * k) +
      g₃ t ^ (2 * k) + C ^ (2 * k))) (Set.Ioc T (2 * T)) :=
    (hGc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hle : ∫ t in T..2 * T, f t ^ (2 * k) ≤ ∫ t in T..2 * T, 4 ^ (2 * k) *
      (g₁ t ^ (2 * k) + g₂ t ^ (2 * k) + g₃ t ^ (2 * k) + C ^ (2 * k)) := by
    rw [intervalIntegral.integral_of_le hT2, intervalIntegral.integral_of_le hT2]
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => hfn0 t)
      hGi ?_
    have hE0 : volume E = 0 := hE.measure_zero volume
    have hae : ∀ᵐ t ∂volume, t ∉ E := by
      rw [ae_iff]
      simpa using hE0
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae] with t htE htI
    have h := hf t (Set.Ioc_subset_Icc_self htI) htE
    rw [hfn]
    calc |f t| ^ (2 * k) ≤ (g₁ t + g₂ t + g₃ t + C) ^ (2 * k) :=
          pow_le_pow_left₀ (abs_nonneg _) h _
      _ ≤ _ := G10_pow_le_four _ (hg₁0 t) (hg₂0 t) (hg₃0 t) hC
  refine hle.trans (le_of_eq ?_)
  have hi : ∀ g : ℝ → ℝ, Continuous g →
      IntervalIntegrable (fun t => g t ^ (2 * k)) volume T (2 * T) :=
    fun g hg => (hg.pow _).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const]
  · rw [smul_eq_mul]
    ring
  all_goals first
    | exact hi _ hg₁
    | exact hi _ hg₂
    | exact hi _ hg₃
    | exact intervalIntegrable_const
    | exact (hi _ hg₁).add (hi _ hg₂)
    | exact ((hi _ hg₁).add (hi _ hg₂)).add (hi _ hg₃)

theorem moment_large (hRH : RHyp) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, Real.exp (8 * (k : ℝ)) ≤ T →
      (1 / T) * ∫ t in T..2 * T, Serr t ^ (2 * k) ≤ C * Real.log (Real.log T) ^ k := by
  obtain ⟨C0, hC0, hpw⟩ := Serr_pointwise_large hRH k hk
  obtain ⟨A, B, hA, hAB⟩ := sum_inv_prime_le
  set F : ℝ := (k.factorial : ℝ) with hF
  have hF0 : 0 ≤ F := by positivity
  set K : ℝ := 3 * F * (A + |B|) ^ k + 3 * F + 3 * F * C0 ^ k + C0 ^ (2 * k) with hK
  have hAB0 : 0 ≤ A + |B| := by have := abs_nonneg B; linarith
  have hK0 : 0 ≤ K := by positivity
  refine ⟨4 ^ (2 * k) * K + 1, by positivity, ?_⟩
  intro T hT
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hlogT : 8 * (k : ℝ) ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hTpos]; exact hT
  obtain ⟨a₁, a₂, b₁, ha₁, ha₂, hb₁, hpt⟩ := hpw T hT
  set u := uk T k with hu
  have hu4 : 4 * (k : ℝ) * u = Real.log T := by
    rw [hu, uk]; field_simp
  have hu2 : 2 ≤ u := by
    rw [hu, uk, le_div_iff₀ (by positivity)]; linarith
  set X := ⌊Real.exp (2 * u)⌋₊ with hX
  set Y := ⌊Real.exp u⌋₊ with hY
  set L := Real.log (Real.log T) with hL
  have hlog8 : 8 ≤ Real.log T := by linarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLk : 1 ≤ L ^ k := one_le_pow₀ hL1
  -- lengths of the polynomials
  have hXle : (X : ℝ) ≤ Real.exp (2 * u) := Nat.floor_le (Real.exp_pos _).le
  have hYle : (Y : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos _).le
  have hXT : (X : ℝ) ^ (2 * (1 * k)) ≤ T := by
    calc (X : ℝ) ^ (2 * (1 * k)) ≤ Real.exp (2 * u) ^ (2 * (1 * k)) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hXle _
      _ = Real.exp (Real.log T) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; linarith
      _ = T := Real.exp_log hTpos
  have hYT : (Y : ℝ) ^ (2 * (2 * k)) ≤ T := by
    calc (Y : ℝ) ^ (2 * (2 * k)) ≤ Real.exp u ^ (2 * (2 * k)) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hYle _
      _ = Real.exp (Real.log T) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; linarith
      _ = T := Real.exp_log hTpos
  -- the three moments
  have hTT : T ≤ 2 * T := by linarith
  have hm1 := primePoly_moment a₁ 1 k X le_rfl hTT
  have hm2 := primePoly_moment a₂ 2 k Y (by norm_num) hTT
  have hm3 := primePoly_moment b₁ 1 k X le_rfl hTT
  -- coefficient sums
  have hX3 : 3 ≤ X := by
    apply Nat.le_floor
    have h1 := Real.add_one_le_exp (2 * u)
    push_cast
    linarith
  have hXT' : (X : ℝ) ≤ T := by
    refine hXle.trans ?_
    rw [← Real.exp_log hTpos]
    apply Real.exp_le_exp.mpr
    have h2u : 2 * u ≤ 4 * (k : ℝ) * u :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hX1 : (1 : ℝ) < X := by
    have : (3 : ℝ) ≤ X := by exact_mod_cast hX3
    linarith
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hX1
  have hllX : Real.log (Real.log (X : ℝ)) ≤ L :=
    Real.log_le_log hlogX (Real.log_le_log (by linarith) hXT')
  have hS1 : ∑ p ∈ primesUpTo X, ‖a₁ p‖ ^ 2 ≤ (A + |B|) * L := by
    calc ∑ p ∈ primesUpTo X, ‖a₁ p‖ ^ 2 ≤ ∑ p ∈ primesUpTo X, (1 : ℝ) / (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact ha₁ p (Finset.mem_filter.mp hp).2
      _ ≤ A * Real.log (Real.log (X : ℝ)) + B := hAB X hX3
      _ ≤ A * L + |B| * L := by
          have h1 : A * Real.log (Real.log (X : ℝ)) ≤ A * L :=
            mul_le_mul_of_nonneg_left hllX hA.le
          have h2 : B ≤ |B| := le_abs_self B
          have h3 : |B| ≤ |B| * L := le_mul_of_one_le_right (abs_nonneg B) hL1
          linarith
      _ = (A + |B|) * L := by ring
  have hS2 : ∑ p ∈ primesUpTo Y, ‖a₂ p‖ ^ 2 ≤ 1 := by
    calc ∑ p ∈ primesUpTo Y, ‖a₂ p‖ ^ 2 ≤ ∑ p ∈ primesUpTo Y, (1 : ℝ) / (p : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          exact ha₂ p (Finset.mem_filter.mp hp).2
      _ ≤ 1 := sum_inv_sq_prime_le_one Y
  have hS1k : (∑ p ∈ primesUpTo X, ‖a₁ p‖ ^ 2) ^ k ≤ (A + |B|) ^ k * L ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => by positivity) hS1 k
  have hS2k : (∑ p ∈ primesUpTo Y, ‖a₂ p‖ ^ 2) ^ k ≤ 1 :=
    pow_le_one₀ (Finset.sum_nonneg fun p _ => by positivity) hS2
  have hS3k : (∑ p ∈ primesUpTo X, ‖b₁ p‖ ^ 2) ^ k ≤ C0 ^ k :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => by positivity) hb₁ k
  have hlen1 : (2 * T - T) + 2 * (X : ℝ) ^ (2 * (1 * k)) ≤ 3 * T := by linarith
  have hlen2 : (2 * T - T) + 2 * (Y : ℝ) ^ (2 * (2 * k)) ≤ 3 * T := by linarith
  have hlen1' : 0 ≤ (2 * T - T) + 2 * (X : ℝ) ^ (2 * (1 * k)) := by positivity
  have hlen2' : 0 ≤ (2 * T - T) + 2 * (Y : ℝ) ^ (2 * (2 * k)) := by positivity
  have e1 : ∫ t in T..2 * T, ‖primePoly a₁ 1 X t‖ ^ (2 * k) ≤
      3 * T * F * ((A + |B|) ^ k * L ^ k) := by
    refine hm1.trans ?_
    have h0 : 0 ≤ (∑ p ∈ primesUpTo X, ‖a₁ p‖ ^ 2) ^ k :=
      pow_nonneg (Finset.sum_nonneg fun p _ => by positivity) k
    calc ((2 * T - T) + 2 * (X : ℝ) ^ (2 * (1 * k))) * F *
          (∑ p ∈ primesUpTo X, ‖a₁ p‖ ^ 2) ^ k ≤
          (3 * T) * F * (∑ p ∈ primesUpTo X, ‖a₁ p‖ ^ 2) ^ k := by
          apply mul_le_mul_of_nonneg_right _ h0
          exact mul_le_mul_of_nonneg_right hlen1 hF0
      _ ≤ 3 * T * F * ((A + |B|) ^ k * L ^ k) :=
          mul_le_mul_of_nonneg_left hS1k (by positivity)
  have e2 : ∫ t in T..2 * T, ‖primePoly a₂ 2 Y t‖ ^ (2 * k) ≤ 3 * T * F * 1 := by
    refine hm2.trans ?_
    have h0 : 0 ≤ (∑ p ∈ primesUpTo Y, ‖a₂ p‖ ^ 2) ^ k :=
      pow_nonneg (Finset.sum_nonneg fun p _ => by positivity) k
    calc ((2 * T - T) + 2 * (Y : ℝ) ^ (2 * (2 * k))) * F *
          (∑ p ∈ primesUpTo Y, ‖a₂ p‖ ^ 2) ^ k ≤
          (3 * T) * F * (∑ p ∈ primesUpTo Y, ‖a₂ p‖ ^ 2) ^ k := by
          apply mul_le_mul_of_nonneg_right _ h0
          exact mul_le_mul_of_nonneg_right hlen2 hF0
      _ ≤ 3 * T * F * 1 :=
          mul_le_mul_of_nonneg_left hS2k (by positivity)
  have e3 : ∫ t in T..2 * T, ‖primePoly b₁ 1 X t‖ ^ (2 * k) ≤ 3 * T * F * C0 ^ k := by
    refine hm3.trans ?_
    have h0 : 0 ≤ (∑ p ∈ primesUpTo X, ‖b₁ p‖ ^ 2) ^ k :=
      pow_nonneg (Finset.sum_nonneg fun p _ => by positivity) k
    calc ((2 * T - T) + 2 * (X : ℝ) ^ (2 * (1 * k))) * F *
          (∑ p ∈ primesUpTo X, ‖b₁ p‖ ^ 2) ^ k ≤
          (3 * T) * F * (∑ p ∈ primesUpTo X, ‖b₁ p‖ ^ 2) ^ k := by
          apply mul_le_mul_of_nonneg_right _ h0
          exact mul_le_mul_of_nonneg_right hlen1 hF0
      _ ≤ 3 * T * F * C0 ^ k :=
          mul_le_mul_of_nonneg_left hS3k (by positivity)
  -- the pointwise-to-integral step
  have hE := ordinates_finite hTpos (2 * T)
  have hint := integral_pow_le_of_pointwise k hTpos Serr
    (fun t => ‖primePoly a₁ 1 X t‖) (fun t => ‖primePoly a₂ 2 Y t‖)
    (fun t => ‖primePoly b₁ 1 X t‖) hC0
    (continuous_primePoly a₁ 1 X).norm (continuous_primePoly a₂ 2 Y).norm
    (continuous_primePoly b₁ 1 X).norm
    (fun t => norm_nonneg _) (fun t => norm_nonneg _) (fun t => norm_nonneg _) hE
    (fun t ht hnot => hpt t ht (fun h => hnot ⟨ht, h⟩))
  have hsum : (∫ t in T..2 * T, ‖primePoly a₁ 1 X t‖ ^ (2 * k)) +
      (∫ t in T..2 * T, ‖primePoly a₂ 2 Y t‖ ^ (2 * k)) +
      (∫ t in T..2 * T, ‖primePoly b₁ 1 X t‖ ^ (2 * k)) + T * C0 ^ (2 * k) ≤
      T * (K * L ^ k) := by
    have h1 : 3 * T * F * 1 ≤ 3 * T * F * L ^ k :=
      mul_le_mul_of_nonneg_left hLk (by positivity)
    have h2 : 3 * T * F * C0 ^ k ≤ 3 * T * F * C0 ^ k * L ^ k :=
      le_mul_of_one_le_right (by positivity) hLk
    have h3 : T * C0 ^ (2 * k) ≤ T * C0 ^ (2 * k) * L ^ k :=
      le_mul_of_one_le_right (by positivity) hLk
    have hexp : T * (K * L ^ k) = 3 * T * F * ((A + |B|) ^ k * L ^ k) +
        3 * T * F * L ^ k + 3 * T * F * C0 ^ k * L ^ k + T * C0 ^ (2 * k) * L ^ k := by
      rw [hK]; ring
    rw [hexp]
    linarith
  have hfin : ∫ t in T..2 * T, Serr t ^ (2 * k) ≤ 4 ^ (2 * k) * (T * (K * L ^ k)) :=
    hint.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  calc (1 / T) * ∫ t in T..2 * T, Serr t ^ (2 * k)
      ≤ (1 / T) * (4 ^ (2 * k) * (T * (K * L ^ k))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 4 ^ (2 * k) * K * L ^ k := by field_simp
    _ ≤ (4 ^ (2 * k) * K + 1) * L ^ k := by
        have : 0 ≤ L ^ k := by positivity
        rw [add_mul, one_mul]
        linarith

theorem moment_small (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → T ≤ Real.exp (8 * (k : ℝ)) →
      (1 / T) * ∫ t in T..2 * T, Serr t ^ (2 * k) ≤ C * Real.log (Real.log T) ^ k := by
  obtain ⟨C, hC, hCl⟩ := abs_Serr_le_log
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : 0 < C * (Real.log 2 + 8 * (k : ℝ)) := by positivity
  have hl10 : 1 < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hc0 : 0 < Real.log (Real.log 10) := Real.log_pos hl10
  refine ⟨(C * (Real.log 2 + 8 * (k : ℝ))) ^ (2 * k) / Real.log (Real.log 10) ^ k,
    by positivity, ?_⟩
  intro T hT hTe
  have hT0 : 0 < T := by linarith
  have hT2 : T ≤ 2 * T := by linarith
  set B : ℝ := C * (Real.log 2 + 8 * (k : ℝ)) with hB
  have hpt : ∀ t ∈ Set.Icc T (2 * T), Serr t ^ (2 * k) ≤ B ^ (2 * k) := by
    intro t ht
    have ht2 : 2 ≤ t := by linarith [ht.1]
    have h1 := hCl t ht2
    have hlogt : Real.log t ≤ Real.log 2 + 8 * (k : ℝ) := by
      calc Real.log t ≤ Real.log (2 * Real.exp (8 * (k : ℝ))) :=
            Real.log_le_log (by linarith) (by linarith [ht.2])
        _ = Real.log 2 + 8 * (k : ℝ) := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h2 : |Serr t| ≤ B := h1.trans (mul_le_mul_of_nonneg_left hlogt hC.le)
    rw [pow_mul, pow_mul, ← sq_abs]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) h2 2) k
  have hint : ∫ t in T..2 * T, Serr t ^ (2 * k) ≤ T * B ^ (2 * k) := by
    calc ∫ t in T..2 * T, Serr t ^ (2 * k) ≤ ∫ t in T..2 * T, B ^ (2 * k) := by
          rw [intervalIntegral.integral_of_le hT2, intervalIntegral.integral_of_le hT2]
          refine MeasureTheory.integral_mono_of_nonneg ?_ ?_ ?_
          · exact Filter.Eventually.of_forall fun t => by
              simp only [Pi.zero_apply]
              rw [pow_mul]
              positivity
          · exact (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
          · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
            exact Filter.Eventually.of_forall fun t ht => hpt t (Set.Ioc_subset_Icc_self ht)
      _ = T * B ^ (2 * k) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hll : Real.log (Real.log 10) ≤ Real.log (Real.log T) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hT)
  have hpow : Real.log (Real.log 10) ^ k ≤ Real.log (Real.log T) ^ k :=
    pow_le_pow_left₀ hc0.le hll k
  have hck : 0 < Real.log (Real.log 10) ^ k := by positivity
  calc (1 / T) * ∫ t in T..2 * T, Serr t ^ (2 * k) ≤ (1 / T) * (T * B ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = B ^ (2 * k) / Real.log (Real.log 10) ^ k * Real.log (Real.log 10) ^ k := by
        field_simp
    _ ≤ B ^ (2 * k) / Real.log (Real.log 10) ^ k * Real.log (Real.log T) ^ k :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

theorem C2 (hRH : RHyp) : ∀ k : ℕ, 1 ≤ k → ∃ C_k : ℝ, 0 < C_k ∧ ∀ T : ℝ, 10 ≤ T →
    (1 / T) * intervalIntegral (fun t : ℝ => Serr t ^ (2 * k)) T (2 * T) MeasureTheory.volume ≤
      C_k * (Real.log (Real.log T)) ^ k := by
  intro k hk
  obtain ⟨C₁, hC₁, h₁⟩ := moment_large hRH k hk
  obtain ⟨C₂, hC₂, h₂⟩ := moment_small k hk
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro T hT
  have hll : 0 ≤ Real.log (Real.log T) ^ k := by
    apply pow_nonneg
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  rcases le_or_gt (Real.exp (8 * (k : ℝ))) T with h | h
  · exact (h₁ T h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hll)
  · exact (h₂ T hT h.le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hll)

/-! ## Group 11 (LittlewoodAndC3) -/

theorem C1 (hRH : RHyp) : ∃ C_L : ℝ, 0 < C_L ∧ ∀ T : ℝ, 10 ≤ T →
    |Serr T| ≤ C_L * Real.log T / Real.log (Real.log T) := by
  obtain ⟨A, T₁, hA⟩ := Serr_littlewood hRH
  obtain ⟨C, hC, hCl⟩ := abs_Serr_le_log
  set T₂ := max T₁ 10
  have hT₂ : 10 ≤ T₂ := le_max_right _ _
  have hlogT₂ : 0 ≤ Real.log T₂ := Real.log_nonneg (by linarith)
  refine ⟨|A| + C * Real.log T₂ + 1, by positivity, ?_⟩
  intro T hT
  have he : Real.exp 1 < T := lt_of_lt_of_le (by have := Real.exp_one_lt_d9; linarith) hT
  have hlog1 : 1 < Real.log T := by rw [Real.lt_log_iff_exp_lt (by linarith)]; exact he
  have hll : 0 < Real.log (Real.log T) := Real.log_pos hlog1
  have hll2 : Real.log (Real.log T) ≤ Real.log T := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < Real.log T); linarith
  have hL : 1 ≤ Real.log T / Real.log (Real.log T) := by rw [le_div_iff₀ hll]; linarith
  rw [mul_div_assoc]
  set L := Real.log T / Real.log (Real.log T)
  rcases le_or_gt T₂ T with h | h
  · have h1 := hA T (le_trans (le_max_left _ _) h)
    have : A * L ≤ |A| * L := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
    nlinarith [mul_nonneg (mul_nonneg hC.le hlogT₂) (by linarith : (0:ℝ) ≤ L)]
  · have h1 := hCl T (by linarith)
    have h2 : Real.log T ≤ Real.log T₂ := Real.log_le_log (by linarith) h.le
    have : C * Real.log T₂ ≤ C * Real.log T₂ * L := le_mul_of_one_le_right (by positivity) hL
    nlinarith [abs_nonneg A, mul_le_mul_of_nonneg_left h2 hC.le]

/-- Conjunct 3 is vacuous: with C_GW = 20 and h ≥ 2 the hypotheses are contradictory. -/
theorem C3 (m : ℝ → ℝ → ℝ) : ∃ C_GW : ℝ, 20 ≤ C_GW ∧ ∀ (T h M : ℝ), 100 ≤ T → 2 ≤ h →
    h ≤ Real.log T / 10 → C_GW * (Real.log T / h + 1) ≤ M → h * M ≤ (1 : ℝ) / 4 * Real.log T →
    MeasureTheory.volume {t : ℝ | t ∈ Set.Icc T (2 * T) ∧ M ≤ m h t} ≤
      ENNReal.ofReal (T * Real.exp (-M * (Real.log M + Real.log (Real.log M) - C_GW))) := by
  refine ⟨20, le_rfl, ?_⟩
  intro T h M hT hh _ h1 h2
  exfalso
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hm : h * (20 * (Real.log T / h + 1)) ≤ h * M :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have he : h * (20 * (Real.log T / h + 1)) = 20 * Real.log T + 20 * h := by
    field_simp
  linarith

end MGWLS

