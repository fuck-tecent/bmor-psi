import Mathlib

theorem Conjectures.Erdos.Ms19LocalPairCost : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    let v := fun x : Option K => Option.elim x (![1,0] : Fin 2 → K) (fun z => ![z,1])
    let D := fun x y : Option K => v x 0 * v y 1 - v x 1 * v y 0
    let N := fun (w : NumberField.FinitePlace K) (x : Option K) => max (w (v x 0)) (w (v x 1))
    ∀ x y : Option K, x ≠ y →
    let cost := fun w : NumberField.FinitePlace K =>
      Real.log (N w x * N w y / w (D x y))
    (Function.support cost).Finite ∧
    ∀ w : NumberField.FinitePlace K, 0 ≤ cost w ∧
      (w (D x y) < N w x * N w y →
        Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) ≤ cost w)) := by
  classical
  intro K _ _ v D N x y hxy cost
  have hd : D x y ≠ 0 := by
    cases x <;> cases y <;> simp [D, v, Option.elim, sub_eq_zero] at hxy ⊢
    exact hxy
  have hf (a : Option K) : {w : NumberField.FinitePlace K | N w a ≠ 1}.Finite := by
    cases a with
    | none => simp [N, v, Option.elim]
    | some z =>
      by_cases hz : z = 0
      · simp [N, v, Option.elim, hz]
      have hs : {w : NumberField.FinitePlace K | w z ≠ 1}.Finite :=
        NumberField.FinitePlace.hasFiniteMulSupport hz
      refine hs.subset ?_
      intro w hw
      change w z ≠ 1
      intro he
      change N w (some z) ≠ 1 at hw
      apply hw
      simp [N, v, Option.elim, he]
  constructor
  · have hs : {w : NumberField.FinitePlace K | w (D x y) ≠ 1}.Finite :=
      NumberField.FinitePlace.hasFiniteMulSupport hd
    refine ((hf x).union ((hf y).union hs)).subset ?_
    intro w hw
    change cost w ≠ 0 at hw
    change N w x ≠ 1 ∨ N w y ≠ 1 ∨ w (D x y) ≠ 1
    by_contra! he
    exact hw (by simp [cost, he.1, he.2.1, he.2.2])
  intro w
  have hp : 0 < w (D x y) := NumberField.FinitePlace.pos_iff.mpr hd
  have hb : w (D x y) ≤ N w x * N w y := by
    unfold D
    rw [sub_eq_add_neg]
    refine (w.add_le _ _).trans ?_
    rw [map_neg_eq_map, map_mul, map_mul]
    exact max_le
      (mul_le_mul (le_max_left _ _) (le_max_right _ _) (apply_nonneg w _)
        ((apply_nonneg w _).trans (le_max_left _ _)))
      (mul_le_mul (le_max_right _ _) (le_max_left _ _) (apply_nonneg w _)
        ((apply_nonneg w _).trans (le_max_left _ _)))
  refine ⟨Real.log_nonneg ((one_le_div hp).mpr hb), ?_⟩
  intro h
  have hm (a : Option K) : ∃ z : K, N w a = w z := by
    rcases le_total (w (v a 0)) (w (v a 1)) with ha | ha
    · exact ⟨_, max_eq_right ha⟩
    · exact ⟨_, max_eq_left ha⟩
  obtain ⟨a, ha⟩ := hm x
  obtain ⟨b, hb'⟩ := hm y
  let z := a * b / D x y
  have he : w z = N w x * N w y / w (D x y) := by
    rw [ha, hb']
    simp only [z, map_div₀, map_mul]
  have hz : 1 < w z := by
    rw [he]
    exact (one_lt_div hp).mpr h
  have hn : z ≠ 0 := NumberField.FinitePlace.pos_iff.mp (zero_lt_one.trans hz)
  have hq : 1 < (w.maximalIdeal.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  unfold cost
  rw [← he]
  apply Real.log_le_log (zero_lt_one.trans hq)
  have hex : ∃ n : ℤ, w z = (w.maximalIdeal.asIdeal.absNorm : ℝ) ^ n := by
    have hv := (map_ne_zero (w.maximalIdeal.valuation K)).mpr hn
    rw [← NumberField.FinitePlace.norm_embedding_eq w z,
      NumberField.FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ hv,
      NNReal.coe_zpow, NNReal.coe_natCast]
    exact ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ := hex
  rw [hn'] at hz ⊢
  have hnpos : 1 ≤ n := by
    by_contra! hl
    have hh := zpow_le_zpow_right₀ hq.le (show n ≤ 0 by omega)
    rw [zpow_zero] at hh
    exact hz.not_ge hh
  simpa only [zpow_one] using zpow_le_zpow_right₀ hq.le hnpos
