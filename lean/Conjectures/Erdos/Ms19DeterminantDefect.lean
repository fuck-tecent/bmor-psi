import Mathlib

theorem Conjectures.Erdos.Ms19DeterminantDefect : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (I : Type) [Fintype I] (z : I → K) (n : ℕ), 1 ≤ n →
    ∀ M : Matrix (Fin n) (Fin n) K, M.det ≠ 0 →
    (∀ i j, M i j = 0 ∨ ∃ k, M i j = z k) →
    ∃ S : Finset (NumberField.FinitePlace K),
      (∀ w, w ∈ S ↔ ∃ k, w M.det < (w (z k)) ^ n) ∧
      (∑ w ∈ S, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) ≤
        n * Height.logHeight z + (Module.finrank ℚ K : ℝ) * Real.log (n.factorial : ℝ)) := by
  classical
  intro K _ _ I _ z n hn M hd he
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hz : z ≠ 0 := by
    intro hz
    apply hd
    have hM : M = 0 := by
      ext i j
      rcases he i j with h | ⟨k, h⟩
      · exact h
      · simpa [hz] using h
    rw [hM, Matrix.det_zero]
  obtain ⟨k₀, hk₀⟩ : ∃ k, z k ≠ 0 := Function.ne_iff.mp hz
  have : Nonempty I := ⟨k₀⟩
  let B (v : AbsoluteValue K ℝ) : ℝ := ⨆ k, v (z k)
  have hb (v : AbsoluteValue K ℝ) (k : I) : v (z k) ≤ B v :=
    Finite.le_ciSup_of_le k le_rfl
  have hp (v : AbsoluteValue K ℝ) : 0 < B v :=
    lt_of_lt_of_le (v.pos_iff.mpr hk₀) (hb v k₀)
  have hentry (v : AbsoluteValue K ℝ) (i j : Fin n) : v (M i j) ≤ B v := by
    rcases he i j with h | ⟨k, h⟩
    · rw [h, map_zero]
      exact (hp v).le
    · rw [h]
      exact hb v k
  have harch (v : NumberField.InfinitePlace K) :
      v M.det ≤ (n.factorial : ℝ) * B v.val ^ n := by
    simpa only [Fintype.card_fin, nsmul_eq_mul, NumberField.InfinitePlace.coe_apply] using
      (Matrix.det_le (A := M) (abv := v.val) (hentry v.val))
  have hfin (w : NumberField.FinitePlace K) : w M.det ≤ B w.val ^ n := by
    have hu : IsNonarchimedean w.val := w.add_le
    change w.val M.det ≤ _
    rw [Matrix.det_apply]
    refine (hu.apply_sum_le_sup (g := fun σ : Equiv.Perm (Fin n) =>
      Equiv.Perm.sign σ • ∏ i, M (σ i) i) Finset.univ_nonempty).trans ?_
    apply Finset.sup'_le
    intro σ _
    rw [w.val.map_units_int_smul, w.val.map_prod]
    calc
      _ ≤ ∏ _i : Fin n, B w.val :=
        Finset.prod_le_prod₀ (fun i _ => w.val.nonneg _) (fun i _ => hentry w.val (σ i) i)
      _ = _ := by simp
  have hdiscrete (w : NumberField.FinitePlace K) (x : K) (hx : 1 < w x) :
      (w.maximalIdeal.asIdeal.absNorm : ℝ) ≤ w x := by
    have hx0 : x ≠ 0 := NumberField.FinitePlace.pos_iff.mp (zero_lt_one.trans hx)
    have hq : 1 < (w.maximalIdeal.asIdeal.absNorm : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    have hpow : ∃ m : ℤ, w x = (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ m := by
      rw [← NumberField.FinitePlace.norm_embedding_eq w x,
        NumberField.FinitePlace.norm_embedding',
        WithZeroMulInt.toNNReal_neg_apply _ ((w.maximalIdeal.valuation K).ne_zero_iff.mpr hx0)]
      simp only [NNReal.coe_zpow, NNReal.coe_natCast]
      exact ⟨_, rfl⟩
    obtain ⟨m, hm⟩ := hpow
    rw [hm] at hx ⊢
    have hm0 : 0 < m := (one_lt_zpow_iff_right₀ hq).mp hx
    have hm1 : 1 ≤ m := by omega
    simpa only [zpow_one] using zpow_le_zpow_right₀ hq.le hm1
  let D (w : NumberField.FinitePlace K) := ∃ k, w M.det < w (z k) ^ n
  have hfd : {w : NumberField.FinitePlace K | w M.det ≠ 1}.Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport hd
  have hfz : (⋃ k : {k : I // z k ≠ 0},
      {w : NumberField.FinitePlace K | w (z k.val) ≠ 1}).Finite :=
    Set.finite_iUnion fun k => NumberField.FinitePlace.hasFiniteMulSupport k.property
  let T := (hfd.union hfz).toFinset
  have hout (w : NumberField.FinitePlace K) (hw : w ∉ T) :
      w M.det = 1 ∧ B w.val = 1 := by
    have ht := mt ((hfd.union hfz).mem_toFinset (a := w)).mpr hw
    have h1 : w M.det = 1 := by
      by_contra h
      exact ht (Or.inl h)
    have h2 (k : I) (hk : z k ≠ 0) : w (z k) = 1 := by
      by_contra h
      exact ht (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, h⟩))
    refine ⟨h1, le_antisymm (ciSup_le fun k => ?_) ?_⟩
    · change w (z k) ≤ 1
      by_cases hk : z k = 0
      · simp [hk]
      · exact (h2 k hk).le
    · exact (h2 k₀ hk₀).symm.le.trans (hb w.val k₀)
  have hds : Function.mulSupport (fun w : NumberField.FinitePlace K => w M.det) ⊆
      (T : Set (NumberField.FinitePlace K)) := by
    intro w hw
    by_contra h
    exact hw (hout w h).1
  have hbs : Function.mulSupport (fun w : NumberField.FinitePlace K => B w.val) ⊆
      (T : Set (NumberField.FinitePlace K)) := by
    intro w hw
    by_contra h
    exact hw (hout w h).2
  refine ⟨T.filter D, ?_, ?_⟩
  · intro w
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    by_contra hw
    obtain ⟨k, hk⟩ := h
    have hle : w (z k) ^ n ≤ B w.val ^ n :=
      pow_le_pow_left₀ (w.val.nonneg _) (hb w.val k) n
    have hc := hk.trans_le hle
    rw [(hout w hw).1, (hout w hw).2, one_pow] at hc
    exact lt_irrefl _ hc
  have hlocal (w : NumberField.FinitePlace K) :
      (if D w then Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) else 0) +
        Real.log (w M.det) ≤ (n : ℝ) * Real.log (B w.val) := by
    have hdw : 0 < w M.det := NumberField.FinitePlace.pos_iff.mpr hd
    rw [← Real.log_pow]
    by_cases h : D w
    · rw [ite_eq_left h]
      obtain ⟨k, hk⟩ := h
      have hr : 1 < w (z k ^ n / M.det) := by
        rw [map_div₀, map_pow]
        exact (one_lt_div hdw).mpr hk
      have hq := hdiscrete w _ hr
      rw [map_div₀, map_pow, le_div_iff₀ hdw] at hq
      have hpos : 0 < (w.maximalIdeal.asIdeal.absNorm : ℝ) := by
        exact_mod_cast (zero_lt_one.trans
          (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
      rw [← Real.log_mul hpos.ne' hdw.ne']
      exact Real.log_le_log (mul_pos hpos hdw)
        (hq.trans (pow_le_pow_left₀ (w.val.nonneg _) (hb w.val k) n))
    · rw [ite_eq_right h, zero_add]
      exact Real.log_le_log hdw (hfin w)
  have hsum := Finset.sum_le_sum (s := T) (fun w _ => hlocal w)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum] at hsum
  have hlogs (a : NumberField.InfinitePlace K → ℝ)
      (b : NumberField.FinitePlace K → ℝ) (ha : ∀ v, 0 < a v) (hb' : ∀ w, 0 < b w) :
      Real.log ((∏ v : NumberField.InfinitePlace K, a v ^ v.mult) * ∏ w ∈ T, b w) =
        (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (a v)) +
          ∑ w ∈ T, Real.log (b w) := by
    have ha' (v : NumberField.InfinitePlace K) : 0 < a v ^ v.mult := pow_pos (ha v) _
    rw [Real.log_mul (Finset.prod_pos (s := Finset.univ) (fun v _ => ha' v)).ne'
      (Finset.prod_pos (s := T) (fun w _ => hb' w)).ne',
      Real.log_prod (s := Finset.univ) (fun v _ => (ha' v).ne'),
      Real.log_prod (s := T) (fun w _ => (hb' w).ne')]
    simp only [Real.log_pow]
  have hpf := NumberField.prod_abs_eq_one hd
  rw [finprod_eq_prod_of_mulSupport_subset _ hds] at hpf
  have hzero := hlogs (fun v => v M.det) (fun w => w M.det)
    (fun v => NumberField.InfinitePlace.pos_iff.mpr hd)
    (fun w => NumberField.FinitePlace.pos_iff.mpr hd)
  rw [hpf, Real.log_one] at hzero
  have hheight : Height.logHeight z =
      (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (B v.val)) +
        ∑ w ∈ T, Real.log (B w.val) := by
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hz]
    change Real.log ((∏ v : NumberField.InfinitePlace K, B v.val ^ v.mult) *
      ∏ᶠ w : NumberField.FinitePlace K, B w.val) = _
    rw [finprod_eq_prod_of_mulSupport_subset _ hbs]
    exact hlogs (fun v => B v.val) (fun w => B w.val) (fun v => hp v.val) (fun w => hp w.val)
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hinf (v : NumberField.InfinitePlace K) :
      (v.mult : ℝ) * Real.log (v M.det) ≤
        (n : ℝ) * ((v.mult : ℝ) * Real.log (B v.val)) +
        (v.mult : ℝ) * Real.log (n.factorial : ℝ) := by
    have hdv : 0 < v M.det := NumberField.InfinitePlace.pos_iff.mpr hd
    have ht := Real.log_le_log hdv (harch v)
    rw [Real.log_mul hfac.ne' (pow_pos (hp v.val) n).ne', Real.log_pow] at ht
    exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg v.mult)).trans_eq (by ring)
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hinf v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
    NumberField.InfinitePlace.sum_mult_eq] at hall
  rw [hheight, mul_add]
  linarith only [hsum, hall, hzero]
