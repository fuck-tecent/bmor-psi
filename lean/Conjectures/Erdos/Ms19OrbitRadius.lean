import Mathlib
import Conjectures.Erdos.Ms19QuadraticHalfHeightHornerLatticeAndDynatomic

theorem Conjectures.Erdos.Ms19OrbitRadius : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ c z : K,
    (Set.range (fun i : ℕ => (fun w : K => w^2 + c)^[i] z)).Finite →
    let h := fun x : K => Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)
    (∀ v : NumberField.FinitePlace K,
      v z ^ 2 ≤ max 1 (v c) ∧ v (z^2 + c) ^ 2 ≤ max 1 (v c)) ∧
    ∀ j : ℕ, h (z + (j : K) * (z^2+c)) ≤ h c / 2 + Real.log (2 * (1 + (j : ℝ)))) := by
  classical
  intro K _ _ c z horb
  let f : K → K := fun w => w ^ 2 + c
  let S := Set.range (fun i : ℕ => f^[i] z)
  have hz : z ∈ S := ⟨0, rfl⟩
  have hstep : ∀ x ∈ S, x ^ 2 + c ∈ S := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, Function.iterate_succ_apply' f n z⟩
  have hcoll : ¬ Function.Injective (fun i : ℕ => f^[i] z) := by
    intro hi
    exact (Set.infinite_range_of_injective hi) horb
  have hcomplex (σ : K →+* ℂ) (j : ℕ) :
      ‖σ (z + (j : K) * (z^2+c))‖ ≤
        2 * (1 + (j : ℝ)) * max 1 (‖σ c‖ ^ (1 / 2 : ℝ)) := by
    let g : ℂ → ℂ := fun w => w ^ 2 + σ c
    have hmap (n : ℕ) : σ (f^[n] z) = g^[n] (σ z) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply' g]
        simp only [f, g, map_add, map_pow] at ih ⊢
        rw [ih]
    have hc : ¬ Function.Injective (fun n : ℕ => g^[n] (σ z)) := by
      intro hg
      apply hcoll
      intro i k hik
      apply hg
      exact (hmap i).symm.trans ((congrArg σ hik).trans (hmap k))
    obtain ⟨h₁, h₂⟩ :=
      Conjectures.Erdos.Ms19QuadraticHalfHeightHornerLatticeAndDynatomic.1 (σ c) (σ z) hc
    rw [map_add, map_mul, map_natCast, map_add, map_pow]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast]
    refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg j))).trans ?_
    exact le_of_eq (by ring)
  have hfin (v : NumberField.FinitePlace K) :
      v z ^ 2 ≤ max 1 (v c) ∧ v (z^2 + c) ^ 2 ≤ max 1 (v c) := by
    have hs : S.Finite := horb
    obtain ⟨x, hx, hmax⟩ := Set.exists_max_image S (fun y => v y) hs ⟨z, hz⟩
    have hsq : v x ^ 2 ≤ max (v x) (v c) := by
      rw [← map_pow]
      calc
        v (x ^ 2) = v ((x ^ 2 + c) + -c) := by rw [add_neg_cancel_right]
        _ ≤ max (v (x ^ 2 + c)) (v (-c)) := NumberField.FinitePlace.add_le v _ _
        _ ≤ max (v x) (v c) := by
          rw [map_neg_eq_map]
          exact max_le_max (hmax _ (hstep x hx)) le_rfl
    have hb : v x ^ 2 ≤ max 1 (v c) := by
      rcases le_max_iff.mp hsq with h | h
      · exact le_max_of_le_left (by nlinarith only [h, sq_nonneg (v x - 1)])
      · exact le_max_of_le_right h
    have hall (y : K) (hy : y ∈ S) : v y ^ 2 ≤ max 1 (v c) :=
      (pow_le_pow_left₀ (apply_nonneg v y) (hmax y hy) 2).trans hb
    exact ⟨hall z hz, hall _ (hstep z hz)⟩
  refine ⟨hfin, ?_⟩
  intro j
  let t := z + (j : K) * (z^2+c)
  let A : ℝ := 2 * (1 + (j : ℝ))
  have hA : 1 ≤ A := by
    unfold A
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hlog (a b D : ℝ) (hD : 1 ≤ D)
      (hab : a ≤ D * Real.sqrt (max 1 b)) :
      Real.log (max 1 a) ≤ Real.log (max 1 b) / 2 + Real.log D := by
    have hb : 0 < max 1 b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hd : 0 < D := lt_of_lt_of_le zero_lt_one hD
    have h1 : 1 ≤ Real.sqrt (max 1 b) := by simp
    have h2 : 1 ≤ D * Real.sqrt (max 1 b) := one_le_mul_of_one_le_of_one_le hD h1
    refine (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le h2 hab)).trans ?_
    rw [Real.log_mul hd.ne' (Real.sqrt_pos.2 hb).ne', Real.log_sqrt hb.le, add_comm]
  have hfiniteLog (v : NumberField.FinitePlace K) :
      Real.posLog (v t) ≤ Real.posLog (v c) / 2 := by
    have hv : IsNonarchimedean (v ·) := NumberField.FinitePlace.add_le v
    have hj : v ((j : K) * (z^2+c)) ≤ v (z^2+c) :=
      hv.nmul_le (n := j) (map_zero_le v (z^2+c))
    obtain ⟨h₁, h₂⟩ := hfin v
    have ht : v t ≤ 1 * Real.sqrt (max 1 (v c)) := by
      rw [one_mul]
      exact (hv z ((j : K) * (z^2+c))).trans
        (max_le (Real.le_sqrt_of_sq_le h₁) (hj.trans (Real.le_sqrt_of_sq_le h₂)))
    rw [Real.posLog_eq_log_max_one (apply_nonneg v t),
      Real.posLog_eq_log_max_one (apply_nonneg v c)]
    simpa only [Real.log_one, add_zero] using hlog (v t) (v c) 1 le_rfl ht
  have harchLog (v : NumberField.InfinitePlace K) :
      Real.posLog (v t) ≤ Real.posLog (v c) / 2 + Real.log A := by
    rw [Real.posLog_eq_log_max_one (apply_nonneg v t),
      Real.posLog_eq_log_max_one (apply_nonneg v c)]
    apply hlog _ _ _ hA
    have h := hcomplex v.embedding j
    rw [← Real.sqrt_eq_rpow] at h
    have hrad : max 1 (Real.sqrt (v c)) ≤ Real.sqrt (max 1 (v c)) := by
      refine max_le ?_ (Real.sqrt_le_sqrt (le_max_right _ _))
      simp
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hrad hApos.le)
    simpa only [NumberField.InfinitePlace.norm_embedding_eq] using h
  have hsumArch :
      (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.posLog (v t)) ≤
      (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.posLog (v c)) / 2 +
        (Module.finrank ℚ K : ℝ) * Real.log A := by
    calc
      _ ≤ ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) *
            (Real.posLog (v c) / 2 + Real.log A) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (harchLog v) (by positivity)
      _ = _ := by
        simp only [mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div,
          ← Finset.sum_mul, ← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq]
  have hsumFin :
      (∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v t)) ≤
        (∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v c)) / 2 := by
    have hsupport (x : K) :
        (Function.support (fun v : NumberField.FinitePlace K =>
          Real.posLog (v x))).Finite := by
      by_cases hx : x = 0
      · simp [hx]
      have hm : {v : NumberField.FinitePlace K | v x ≠ 1}.Finite :=
        NumberField.FinitePlace.hasFiniteMulSupport hx
      refine hm.subset ?_
      intro v hv
      change v x ≠ 1
      intro heq
      change Real.posLog (v x) ≠ 0 at hv
      exact hv (by rw [heq, Real.posLog_one])
    let s := (hsupport t).toFinset ∪ (hsupport c).toFinset
    have hst : Function.support (fun v : NumberField.FinitePlace K =>
        Real.posLog (v t)) ⊆ ↑s := by
      intro v hv
      exact Finset.mem_union.mpr (.inl ((hsupport t).mem_toFinset.mpr hv))
    have hsc : Function.support (fun v : NumberField.FinitePlace K =>
        Real.posLog (v c)) ⊆ ↑s := by
      intro v hv
      exact Finset.mem_union.mpr (.inr ((hsupport c).mem_toFinset.mpr hv))
    rw [finsum_eq_sum_of_support_subset _ hst, finsum_eq_sum_of_support_subset _ hsc,
      Finset.sum_div]
    exact Finset.sum_le_sum fun v _ => hfiniteLog v
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  change Height.logHeight₁ t / (Module.finrank ℚ K : ℝ) ≤
    Height.logHeight₁ c / (Module.finrank ℚ K : ℝ) / 2 + Real.log A
  have htotal : Height.logHeight₁ t ≤ Height.logHeight₁ c / 2 +
      (Module.finrank ℚ K : ℝ) * Real.log A := by
    rw [NumberField.logHeight₁_eq, NumberField.logHeight₁_eq, add_div]
    exact (add_le_add hsumArch hsumFin).trans_eq (add_right_comm _ _ _)
  refine (div_le_div_of_nonneg_right htotal hd.le).trans (le_of_eq ?_)
  rw [add_div, div_right_comm, mul_div_cancel_left₀ _ hd.ne']
