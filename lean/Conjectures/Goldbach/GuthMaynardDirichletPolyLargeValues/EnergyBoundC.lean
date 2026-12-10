import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.EnergyBoundB

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators


set_option maxHeartbeats 800000 in
/-- Discrete fourth moment of `gmR` on `Icc (M + 1) (2 * M + 1)` via dyadic bucketing,
    Gaussian shift, and `lindelof_heath_brown`. -/
lemma en_discrete_fourth_moment {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M R : ℕ) (T : ℝ) (t : Fin R → ℝ),
        1 ≤ M → 1 ≤ R → 2 ≤ T → InIcc T t → IsSep 1 t →
        Finset.sum (Finset.Icc (M + 1) (2 * M + 1)) (fun m₁ =>
          Finset.sum (Finset.Icc (M + 1) (2 * M + 1)) (fun m₂ =>
            ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 4)) ≤
          C * ((M : ℝ) * T) ^ ε * ((Nat.log 2 R : ℝ) + 1) ^ 2 *
            ((R : ℝ) ^ 4 * (M : ℝ) + (M : ℝ) ^ 2 * gmEnergy t) := by
  obtain ⟨C₀, hC₀_pos, hlhb⟩ := en_lhb_Icc_plus_one hε
  let C : ℝ := 4 * Real.sqrt 2 * Real.exp (33 / 4) * (3 : ℝ) ^ ε * C₀
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  intro M R T t hM hR hT hI hS
  let J := Finset.Icc (M + 1) (2 * M + 1)
  have hJ_sub : ∀ n ∈ J, M + 1 ≤ n ∧ n ≤ 3 * M := by
    intro n hn
    have hmem := Finset.mem_Icc.mp hn
    omega
  -- Difference-floor buckets `P u = {(i, j) | ⌊t i - t j⌋ = u}`
  let Pairs := (Finset.univ : Finset (Fin R × Fin R))
  let U : Finset ℤ := Pairs.image (fun p => Int.floor (t p.1 - t p.2))
  let P : ℤ → Finset (Fin R × Fin R) := fun u => Pairs.filter (fun p => Int.floor (t p.1 - t p.2) = u)
  let c : ℤ → ℕ := fun u => (P u).card
  -- For every `u ∈ U`, `1 ≤ c u ≤ R`
  have hc_pos : ∀ u ∈ U, 1 ≤ c u := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, _, rfl⟩
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hc_le_R : ∀ u : ℤ, c u ≤ R := by
    intro u
    have hinj : Set.InjOn Prod.fst (↑(P u) : Set (Fin R × Fin R)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have h1a : (u : ℝ) ≤ t p₁.1 - t p₁.2 := by rw [← h1]; exact Int.floor_le _
      have h1b : t p₁.1 - t p₁.2 < (u : ℝ) + 1 := by rw [← h1]; exact Int.lt_floor_add_one _
      have h2a : (u : ℝ) ≤ t p₂.1 - t p₂.2 := by rw [← h2]; exact Int.floor_le _
      have h2b : t p₂.1 - t p₂.2 < (u : ℝ) + 1 := by rw [← h2]; exact Int.lt_floor_add_one _
      have h2_eq : p₁.2 = p₂.2 := by
        by_contra hne
        have hsep := hS p₁.2 p₂.2 hne
        rw [heq] at h1a h1b
        have habs : |t p₁.2 - t p₂.2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
      exact Prod.ext heq h2_eq
    have hle := Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) hinj
    simpa [c, Finset.card_univ, Fintype.card_fin] using hle
  -- `∑ u ∈ U, c u = R²` and `∑ u ∈ U, (c u)² ≤ gmEnergy t`
  have hsum_c : Finset.sum U (fun u => c u) = R ^ 2 := by
    have h1 : Finset.sum U (fun u => Finset.sum (P u) (fun _ => (1 : ℕ))) =
        Finset.sum Pairs (fun _ => (1 : ℕ)) :=
      Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩) _
    dsimp only [Pairs] at h1
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at h1
    simpa [c, sq] using h1
  have hsum_c2 : Finset.sum U (fun u => (c u : ℝ) ^ 2) ≤ gmEnergy t := by
    let Eset := (Finset.univ : Finset (Fin R × Fin R × Fin R × Fin R)).filter
      (fun q => |t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2| ≤ 1)
    let Sdiag := U.biUnion (fun u =>
      ((P u) ×ˢ (P u)).image (fun pq => (pq.1.1, pq.2.2, pq.1.2, pq.2.1)))
    have hsub : Sdiag ⊆ Eset := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨u, _, hq2⟩
      rcases Finset.mem_image.mp hq2 with ⟨⟨p₁, p₂⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have h1a : (u : ℝ) ≤ t p₁.1 - t p₁.2 := by rw [← h1]; exact Int.floor_le _
      have h1b : t p₁.1 - t p₁.2 < (u : ℝ) + 1 := by rw [← h1]; exact Int.lt_floor_add_one _
      have h2a : (u : ℝ) ≤ t p₂.1 - t p₂.2 := by rw [← h2]; exact Int.floor_le _
      have h2b : t p₂.1 - t p₂.2 < (u : ℝ) + 1 := by rw [← h2]; exact Int.lt_floor_add_one _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑U : Set ℤ) (fun u =>
        ((P u) ×ˢ (P u)).image (fun pq => (pq.1.1, pq.2.2, pq.1.2, pq.2.1))) := by
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      rcases Finset.mem_image.mp hq₁ with ⟨⟨p₁, p₂⟩, hp₁, hEq₁⟩
      rcases Finset.mem_image.mp hq₂ with ⟨⟨p₁', p₂'⟩, hp₂, hEq₂⟩
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
      have hEq : (p₁.1, p₂.2, p₁.2, p₂.1) = (p₁'.1, p₂'.2, p₁'.2, p₂'.1) := hEq₁.trans hEq₂.symm
      simp only [Prod.mk.injEq] at hEq
      have hp_eq : p₁ = p₁' := Prod.ext hEq.1 hEq.2.2.1
      rw [hp_eq] at h1
      exact hne (h1.symm.trans h2)
    have hcard_eq : Sdiag.card = Finset.sum U (fun u => c u * c u) := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have hinj : Function.Injective
          (fun pq : (Fin R × Fin R) × (Fin R × Fin R) => (pq.1.1, pq.2.2, pq.1.2, pq.2.1)) := by
        intro x y h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 h.2.2.1) (Prod.ext h.2.2.2 h.2.1)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product]
    have hle_nat : Finset.sum U (fun u => c u * c u) ≤ Eset.card := by
      rw [← hcard_eq]; exact Finset.card_le_card hsub
    have hcast : Finset.sum U (fun u => (c u : ℝ) * (c u : ℝ)) ≤ (Eset.card : ℝ) := by
      exact_mod_cast hle_nat
    simpa [sq, gmEnergy] using hcast
  -- Dyadic partition of `U` by `k = Nat.log 2 (c u) ∈ range (K + 1)`
  let K : ℕ := Nat.log 2 R
  let Uk : ℕ → Finset ℤ := fun k => U.filter (fun u => Nat.log 2 (c u) = k)
  have hmaps_U : ∀ u ∈ U, Nat.log 2 (c u) ∈ Finset.range (K + 1) := by
    intro u _
    rw [Finset.mem_range]
    have hle : Nat.log 2 (c u) ≤ Nat.log 2 R := Nat.log_mono_right (hc_le_R u)
    omega
  have hUk_bounds : ∀ k ∈ Finset.range (K + 1), ∀ u ∈ Uk k, 2 ^ k ≤ c u ∧ c u < 2 ^ (k + 1) := by
    intro k _ u hu
    have huU := (Finset.mem_filter.mp hu).1
    have hlog := (Finset.mem_filter.mp hu).2
    have hpos := hc_pos u huU
    rw [← hlog]
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) (c u)⟩
  -- Pointwise dyadic Cauchy-Schwarz for `‖gmR t (m₁ / m₂)‖ ^ 4`
  have hdyadic_pt : ∀ m₁ ∈ J, ∀ m₂ ∈ J,
      ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 4 ≤
        ((K : ℝ) + 1) * Finset.sum (Finset.range (K + 1)) (fun k =>
          ‖Finset.sum (Uk k) (fun u => Finset.sum (P u) (fun p =>
            Complex.exp (((t p.1 - t p.2 : ℝ) : ℂ) * Complex.I *
              (Real.log ((m₁ : ℝ) / (m₂ : ℝ)) : ℂ))))‖ ^ 2) := by
    intro m₁ hm₁ m₂ hm₂
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by
      have := (Finset.mem_Icc.mp hm₁).1; exact_mod_cast (by omega : 0 < m₁)
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by
      have := (Finset.mem_Icc.mp hm₂).1; exact_mod_cast (by omega : 0 < m₂)
    have habs : |(m₁ : ℝ) / (m₂ : ℝ)| = (m₁ : ℝ) / (m₂ : ℝ) :=
      abs_of_pos (div_pos hm₁_pos hm₂_pos)
    have hdecomp :
        ((‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        Finset.sum (Finset.range (K + 1)) (fun k =>
          Finset.sum (Uk k) (fun u => Finset.sum (P u) (fun p =>
            Complex.exp (((t p.1 - t p.2 : ℝ) : ℂ) * Complex.I *
              (Real.log ((m₁ : ℝ) / (m₂ : ℝ)) : ℂ))))) := by
      have hsq : ((‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2 : ℝ) : ℂ) =
          Finset.sum Pairs (fun p =>
            Complex.exp (((t p.1 - t p.2 : ℝ) : ℂ) * Complex.I *
              (Real.log ((m₁ : ℝ) / (m₂ : ℝ)) : ℂ))) := by
        have h1 : ((‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2 : ℝ) : ℂ) =
            gmR t ((m₁ : ℝ) / (m₂ : ℝ)) * (starRingEnd ℂ) (gmR t ((m₁ : ℝ) / (m₂ : ℝ))) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1]
        dsimp [gmR, Pairs]
        rw [habs, map_sum, Finset.sum_mul, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [en_conj_cexp_real_mul_I, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hsq]
      have h1 : Finset.sum Pairs (fun p =>
            Complex.exp (((t p.1 - t p.2 : ℝ) : ℂ) * Complex.I *
              (Real.log ((m₁ : ℝ) / (m₂ : ℝ)) : ℂ))) =
          Finset.sum U (fun u => Finset.sum (P u) (fun p =>
            Complex.exp (((t p.1 - t p.2 : ℝ) : ℂ) * Complex.I *
              (Real.log ((m₁ : ℝ) / (m₂ : ℝ)) : ℂ)))) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩) _
      rw [h1]
      symm
      exact Finset.sum_fiberwise_of_maps_to hmaps_U _
    let fk : ℕ → ℂ := fun k =>
      Finset.sum (Uk k) (fun u => Finset.sum (P u) (fun p =>
        Complex.exp (((t p.1 - t p.2 : ℝ) : ℂ) * Complex.I *
          (Real.log ((m₁ : ℝ) / (m₂ : ℝ)) : ℂ))))
    have hnorm2 : ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2 ≤
        Finset.sum (Finset.range (K + 1)) (fun k => ‖fk k‖) := by
      have h1 : ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2 =
          ‖((‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [h1, hdecomp]
      exact norm_sum_le _ _
    have hcs : (Finset.sum (Finset.range (K + 1)) (fun k => ‖fk k‖)) ^ 2 ≤
        ((K : ℝ) + 1) * Finset.sum (Finset.range (K + 1)) (fun k => ‖fk k‖ ^ 2) := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.range (K + 1)) (f := fun k => ‖fk k‖)
      rw [Finset.card_range] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hpow4 : ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 4 = (‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2) ^ 2 := by
      ring
    rw [hpow4]
    calc (‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2) ^ 2
        ≤ (Finset.sum (Finset.range (K + 1)) (fun k => ‖fk k‖)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hnorm2 2
      _ ≤ ((K : ℝ) + 1) * Finset.sum (Finset.range (K + 1)) (fun k => ‖fk k‖ ^ 2) := hcs
  -- Bound each dyadic level `k ∈ Finset.range (K + 1)`
  let ctilde : ℕ → ℂ := fun n =>
    ((Real.exp ((Real.log ((n : ℝ) / (M : ℝ))) ^ 2) : ℝ) : ℂ)
  let F : ℝ → ℂ := fun τ =>
    Finset.sum J (fun n => (1 : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
  let Ftilde : ℝ → ℂ := fun τ =>
    Finset.sum J (fun n => ctilde n * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hctilde_le : ∀ n ∈ J, ‖ctilde n‖ ≤ Real.exp 4 := by
    intro n hn
    have hmem := hJ_sub n hn
    have hrat_ge : (1 : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
      rw [one_le_div hM_pos]; exact_mod_cast (by omega : M ≤ n)
    have hrat_le : (n : ℝ) / (M : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hM_pos]; exact_mod_cast (by omega : n ≤ 3 * M)
    have hlog_ge : 0 ≤ Real.log ((n : ℝ) / (M : ℝ)) := Real.log_nonneg hrat_ge
    have hlog_le : Real.log ((n : ℝ) / (M : ℝ)) ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < (n : ℝ) / (M : ℝ))
      linarith
    have hsq_le : (Real.log ((n : ℝ) / (M : ℝ))) ^ 2 ≤ 4 := by nlinarith
    dsimp [ctilde]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hsq_le
  have hFtilde_cont : Continuous Ftilde := by
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const))
  let BF : ℝ := Finset.sum J (fun n => ‖ctilde n‖)
  have hBF_nonneg : 0 ≤ BF := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hFtilde_bound : ∀ u : ℝ, ‖Ftilde u‖ ≤ BF := by
    intro u
    calc ‖Ftilde u‖
        ≤ Finset.sum J (fun n =>
            ‖ctilde n * Complex.exp ((u : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖) :=
          norm_sum_le J _
      _ = BF := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [norm_mul, en_norm_cexp_real_mul_I, mul_one]
  have hint_Ftilde : ∀ τ₀ : ℝ,
      Integrable (fun s : ℝ => Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (τ₀ - s)‖ ^ 2) := by
    intro τ₀
    have h1 := en_integrable_gaussian_mul_real (a := 1 / 8) (by norm_num)
      (f := fun s => ‖Ftilde (τ₀ - s)‖ ^ 2)
      ((continuous_norm.comp (hFtilde_cont.comp (continuous_const.sub continuous_id))).pow 2)
      (sq_nonneg BF)
      (fun s => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (Ftilde (τ₀ - s)), hFtilde_bound (τ₀ - s)])
    refine h1.congr (Filter.Eventually.of_forall (fun s => ?_))
    dsimp only
    have hring : -(1 / 8 : ℝ) * s ^ 2 = -(s ^ 2 / 8) := by ring
    rw [hring]
  have hlevel : ∀ k ∈ Finset.range (K + 1),
      Finset.sum J (fun m₁ => Finset.sum J (fun m₂ =>
        ‖Finset.sum (Uk k) (fun u => Finset.sum (P u) (fun p =>
          Complex.exp (((t p.1 - t p.2 : ℝ) : ℂ) * Complex.I *
            (Real.log ((m₁ : ℝ) / (m₂ : ℝ)) : ℂ))))‖ ^ 2)) ≤
      C * ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 4 * (M : ℝ) + (M : ℝ) ^ 2 * gmEnergy t) := by
    intro k hk
    -- Expand `∑_{m₁, m₂ ∈ J} |∑_{u ∈ Uk k} ∑_{p ∈ P u} (m₁/m₂)^{i(t_{p.1}-t_{p.2})}|²`
    have hexpand :
        Finset.sum J (fun m₁ => Finset.sum J (fun m₂ =>
          ‖Finset.sum (Uk k) (fun u => Finset.sum (P u) (fun p =>
            Complex.exp (((t p.1 - t p.2 : ℝ) : ℂ) * Complex.I *
              (Real.log ((m₁ : ℝ) / (m₂ : ℝ)) : ℂ))))‖ ^ 2)) =
        Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
          Finset.sum (P u₁) (fun p₁ => Finset.sum (P u₂) (fun p₂ =>
            ‖F ((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2))‖ ^ 2)))) := by
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_sum]
      have hterm : ∀ m₁ ∈ J, ∀ m₂ ∈ J,
          ((‖Finset.sum (Uk k) (fun u => Finset.sum (P u) (fun p =>
              Complex.exp (((t p.1 - t p.2 : ℝ) : ℂ) * Complex.I *
                (Real.log ((m₁ : ℝ) / (m₂ : ℝ)) : ℂ))))‖ ^ 2 : ℝ) : ℂ) =
          Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
            Finset.sum (P u₁) (fun p₁ => Finset.sum (P u₂) (fun p₂ =>
              Complex.exp ((((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2) : ℝ) : ℂ) * Complex.I *
                (Real.log (m₁ : ℝ) : ℂ)) *
              Complex.exp (-((((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2) : ℝ) : ℂ)) * Complex.I *
                (Real.log (m₂ : ℝ) : ℂ)))))) := by
        intro m₁ hm₁ m₂ hm₂
        have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by
          have := (Finset.mem_Icc.mp hm₁).1; exact_mod_cast (by omega : 0 < m₁)
        have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by
          have := (Finset.mem_Icc.mp hm₂).1; exact_mod_cast (by omega : 0 < m₂)
        set Z : ℂ := Finset.sum (Uk k) (fun u => Finset.sum (P u) (fun p =>
          Complex.exp (((t p.1 - t p.2 : ℝ) : ℂ) * Complex.I *
            (Real.log ((m₁ : ℝ) / (m₂ : ℝ)) : ℂ))))
        have hsq : ((‖Z‖ ^ 2 : ℝ) : ℂ) = Z * (starRingEnd ℂ) Z := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hsq]
        dsimp [Z]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u₂ _ => ?_)
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun p₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p₂ _ => ?_)
        rw [en_conj_cexp_real_mul_I, ← Complex.exp_add, ← Complex.exp_add,
          Real.log_div hm₁_pos.ne' hm₂_pos.ne']
        congr 1
        push_cast
        ring
      have hrhs_F : ∀ τ : ℝ,
          ((‖F τ‖ ^ 2 : ℝ) : ℂ) =
          Finset.sum J (fun m₁ => Finset.sum J (fun m₂ =>
            Complex.exp ((τ : ℂ) * Complex.I * (Real.log (m₁ : ℝ) : ℂ)) *
            Complex.exp (-(τ : ℂ) * Complex.I * (Real.log (m₂ : ℝ) : ℂ)))) := by
        intro τ
        have hsq : ((‖F τ‖ ^ 2 : ℝ) : ℂ) = F τ * (starRingEnd ℂ) (F τ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hsq]
        dsimp [F]
        simp_rw [one_mul]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m₂ _ => ?_)
        rw [en_conj_cexp_real_mul_I]
      calc Finset.sum J (fun m₁ => Finset.sum J (fun m₂ =>
              ((‖Finset.sum (Uk k) (fun u => Finset.sum (P u) (fun p =>
                Complex.exp (((t p.1 - t p.2 : ℝ) : ℂ) * Complex.I *
                  (Real.log ((m₁ : ℝ) / (m₂ : ℝ)) : ℂ))))‖ ^ 2 : ℝ) : ℂ)))
          = Finset.sum J (fun m₁ => Finset.sum J (fun m₂ =>
              Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
                Finset.sum (P u₁) (fun p₁ => Finset.sum (P u₂) (fun p₂ =>
                  Complex.exp ((((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2) : ℝ) : ℂ) * Complex.I *
                    (Real.log (m₁ : ℝ) : ℂ)) *
                  Complex.exp (-((((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2) : ℝ) : ℂ)) * Complex.I *
                    (Real.log (m₂ : ℝ) : ℂ)))))))) :=
            Finset.sum_congr rfl (fun m₁ hm₁ => Finset.sum_congr rfl (fun m₂ hm₂ =>
              hterm m₁ hm₁ m₂ hm₂))
        _ = Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
              Finset.sum (P u₁) (fun p₁ => Finset.sum (P u₂) (fun p₂ =>
                Finset.sum J (fun m₁ => Finset.sum J (fun m₂ =>
                  Complex.exp ((((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2) : ℝ) : ℂ) * Complex.I *
                    (Real.log (m₁ : ℝ) : ℂ)) *
                  Complex.exp (-((((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2) : ℝ) : ℂ)) * Complex.I *
                    (Real.log (m₂ : ℝ) : ℂ)))))))) := by
            conv_lhs =>
              arg 2; ext m₁
              rw [Finset.sum_comm]
              arg 2; ext u₁
              rw [Finset.sum_comm]
              arg 2; ext u₂
              rw [Finset.sum_comm]
              arg 2; ext p₁
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun u₁ _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun u₂ _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun p₁ _ => ?_)
            rw [Finset.sum_comm]
        _ = Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
              Finset.sum (P u₁) (fun p₁ => Finset.sum (P u₂) (fun p₂ =>
                ((‖F ((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2))‖ ^ 2 : ℝ) : ℂ))))) :=
            Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ =>
              Finset.sum_congr rfl (fun p₁ _ => Finset.sum_congr rfl (fun p₂ _ =>
                (hrhs_F _).symm))))
    rw [hexpand]
    -- Apply `en_dirPoly_sq_shift_le` to replace `(t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2)` by `u₁ - u₂`
    have hshift :
        Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
          Finset.sum (P u₁) (fun p₁ => Finset.sum (P u₂) (fun p₂ =>
            ‖F ((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2))‖ ^ 2)))) ≤
        (4 * (2 : ℝ) ^ (2 * k)) * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
          ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) *
            Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
              ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2)) := by
      have hinner_shift : ∀ u₁ ∈ Uk k, ∀ u₂ ∈ Uk k,
          Finset.sum (P u₁) (fun p₁ => Finset.sum (P u₂) (fun p₂ =>
            ‖F ((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2))‖ ^ 2)) ≤
          (4 * (2 : ℝ) ^ (2 * k)) * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
            ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2 := by
        intro u₁ hu₁ u₂ hu₂
        have h1 : Finset.sum (P u₁) (fun p₁ => Finset.sum (P u₂) (fun p₂ =>
              ‖F ((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2))‖ ^ 2)) ≤
            Finset.sum (P u₁) (fun _ => Finset.sum (P u₂) (fun _ =>
              (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
                ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2)) := by
          refine Finset.sum_le_sum (fun p₁ hp₁ => Finset.sum_le_sum (fun p₂ hp₂ => ?_))
          have hfl1 := (Finset.mem_filter.mp hp₁).2
          have hfl2 := (Finset.mem_filter.mp hp₂).2
          have h1a : (u₁ : ℝ) ≤ t p₁.1 - t p₁.2 := by rw [← hfl1]; exact Int.floor_le _
          have h1b : t p₁.1 - t p₁.2 < (u₁ : ℝ) + 1 := by rw [← hfl1]; exact Int.lt_floor_add_one _
          have h2a : (u₂ : ℝ) ≤ t p₂.1 - t p₂.2 := by rw [← hfl2]; exact Int.floor_le _
          have h2b : t p₂.1 - t p₂.2 < (u₂ : ℝ) + 1 := by rw [← hfl2]; exact Int.lt_floor_add_one _
          have hdist : |((u₁ : ℝ) - (u₂ : ℝ)) - ((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2))| ≤ 1 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hsh := en_dirPoly_sq_shift_le hM J hJ_sub (fun _ => 1)
            ((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2)) ((u₁ : ℝ) - (u₂ : ℝ)) hdist
          simpa [F, Ftilde, ctilde, one_mul] using hsh
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
        have hcu1 : (c u₁ : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
          have := (hUk_bounds k hk u₁ hu₁).2
          have hcast : (c u₁ : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt this
          simpa [pow_succ, mul_comm] using hcast
        have hcu2 : (c u₂ : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
          have := (hUk_bounds k hk u₂ hu₂).2
          have hcast : (c u₂ : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt this
          simpa [pow_succ, mul_comm] using hcast
        have hprod : (c u₁ : ℝ) * (c u₂ : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * k) := by
          have h2k : (2 * (2 : ℝ) ^ k) * (2 * (2 : ℝ) ^ k) = 4 * (2 : ℝ) ^ (2 * k) := by
            rw [mul_comm 2 k, pow_mul]; ring
          calc (c u₁ : ℝ) * (c u₂ : ℝ)
              ≤ (2 * (2 : ℝ) ^ k) * (2 * (2 : ℝ) ^ k) :=
                mul_le_mul hcu1 hcu2 (Nat.cast_nonneg _) (by positivity)
            _ = 4 * (2 : ℝ) ^ (2 * k) := h2k
        have hint_nonneg : 0 ≤ (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
            ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2 :=
          mul_nonneg (by positivity) (integral_nonneg (fun _ =>
            mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
        calc Finset.sum (P u₁) (fun p₁ => Finset.sum (P u₂) (fun p₂ =>
                ‖F ((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2))‖ ^ 2))
            ≤ (c u₁ : ℝ) * ((c u₂ : ℝ) * ((Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
                ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2)) := h1
          _ = ((c u₁ : ℝ) * (c u₂ : ℝ)) * ((Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
                ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2) := by
              ring
          _ ≤ (4 * (2 : ℝ) ^ (2 * k)) * ((Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
                ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hprod hint_nonneg
          _ = (4 * (2 : ℝ) ^ (2 * k)) * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
                ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2 := by
              ring
      have hswap_u :
          Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
            ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2)) =
          ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) *
            Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
              ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2)) := by
        have h1 : ∀ u₁ : ℤ,
            Finset.sum (Uk k) (fun u₂ =>
              ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2) =
            ∫ s : ℝ, Finset.sum (Uk k) (fun u₂ =>
              Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2) := fun u₁ =>
          (integral_finsetSum _ (fun u₂ _ => hint_Ftilde _)).symm
        simp_rw [h1]
        rw [← integral_finsetSum _ (fun u₁ _ => integrable_finsetSum _ (fun u₂ _ => hint_Ftilde _))]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
        simp_rw [← Finset.mul_sum]
      calc Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
              Finset.sum (P u₁) (fun p₁ => Finset.sum (P u₂) (fun p₂ =>
                ‖F ((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2))‖ ^ 2))))
          ≤ Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
              (4 * (2 : ℝ) ^ (2 * k)) * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
                ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2)) :=
            Finset.sum_le_sum (fun u₁ hu₁ => Finset.sum_le_sum (fun u₂ hu₂ =>
              hinner_shift u₁ hu₁ u₂ hu₂))
        _ = (4 * (2 : ℝ) ^ (2 * k)) * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
              Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
                ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2)) := by
            simp_rw [← Finset.mul_sum]
        _ = _ := by rw [hswap_u]
    -- Apply `en_lhb_Icc_plus_one` pointwise in `s`
    let ek := (Uk k).equivFin
    let tk : Fin (Uk k).card → ℝ := fun idx => ((ek.symm idx).1 : ℝ) + (T + 1)
    have htk_I : InIcc (3 * T) tk := by
      intro idx
      have huU : (ek.symm idx).1 ∈ U := (Finset.mem_filter.mp (ek.symm idx).2).1
      rcases Finset.mem_image.mp huU with ⟨p, _, hp_eq⟩
      have h1 := hI p.1
      have h2 := hI p.2
      have hfl1 : ((ek.symm idx).1 : ℝ) ≤ t p.1 - t p.2 := by
        rw [← hp_eq]; exact Int.floor_le _
      have hfl2 : t p.1 - t p.2 < ((ek.symm idx).1 : ℝ) + 1 := by
        rw [← hp_eq]; exact Int.lt_floor_add_one _
      exact ⟨by dsimp [tk]; linarith [h1.1, h1.2, h2.1, h2.2],
        by dsimp [tk]; linarith [h1.1, h1.2, h2.1, h2.2]⟩
    have htk_S : IsSep 1 tk := by
      intro a b hab
      have hne : (ek.symm a).1 ≠ (ek.symm b).1 := fun h =>
        hab (ek.symm.injective (Subtype.ext h))
      have heq : tk a - tk b = ((ek.symm a).1 : ℝ) - ((ek.symm b).1 : ℝ) := by dsimp [tk]; ring
      rw [heq]
      have h1 : (1 : ℤ) ≤ |(ek.symm a).1 - (ek.symm b).1| :=
        Int.one_le_abs (sub_ne_zero.mpr hne)
      have h2 : (1 : ℝ) ≤ ((|(ek.symm a).1 - (ek.symm b).1| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs] using h2
    have hpt_s : ∀ s : ℝ,
        Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
          ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2)) ≤
        Real.exp 8 * (C₀ * ((M : ℝ) * (3 * T)) ^ ε *
          (((Uk k).card : ℝ) ^ 2 * (M : ℝ) + ((Uk k).card : ℝ) * (M : ℝ) ^ 2)) := by
      intro s
      let a_s : ℕ → ℂ := fun n =>
        ((Real.exp (-4) : ℝ) : ℂ) * ctilde n *
          Complex.exp (-(s : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))
      have ha_s : ∀ n ∈ J, ‖a_s n‖ ≤ 1 := by
        intro n hn
        dsimp [a_s]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hexp1 : ‖Complex.exp (-(s : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖ = 1 := by
          simpa using en_norm_cexp_real_mul_I (-s) (Real.log (n : ℝ))
        rw [hexp1, mul_one]
        calc Real.exp (-4) * ‖ctilde n‖
            ≤ Real.exp (-4) * Real.exp 4 := mul_le_mul_of_nonneg_left (hctilde_le n hn) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; norm_num
      have hFtilde_eq : ∀ (a b : Fin (Uk k).card),
          ‖Ftilde ((((ek.symm a).1 : ℝ) - ((ek.symm b).1 : ℝ)) - s)‖ ^ 2 =
          Real.exp 8 *
            ‖Finset.sum J (fun n => a_s n *
              Complex.exp (((tk a - tk b : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))‖ ^ 2 := by
        intro a b
        have hsum_eq :
            Ftilde ((((ek.symm a).1 : ℝ) - ((ek.symm b).1 : ℝ)) - s) =
            ((Real.exp 4 : ℝ) : ℂ) * Finset.sum J (fun n => a_s n *
              Complex.exp (((tk a - tk b : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) := by
          dsimp [Ftilde, a_s]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          have htk_diff : tk a - tk b = ((ek.symm a).1 : ℝ) - ((ek.symm b).1 : ℝ) := by
            dsimp [tk]; ring
          rw [htk_diff]
          have hcancel : ((Real.exp 4 : ℝ) : ℂ) * ((Real.exp (-4) : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]; norm_num
          have hexp :
              Complex.exp (-(s : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) *
                Complex.exp (((((ek.symm a).1 : ℝ) - ((ek.symm b).1 : ℝ) : ℝ) : ℂ) * Complex.I *
                  (Real.log (n : ℝ) : ℂ)) =
              Complex.exp ((((((ek.symm a).1 : ℝ) - ((ek.symm b).1 : ℝ)) - s : ℝ) : ℂ) *
                Complex.I * (Real.log (n : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc ctilde n * Complex.exp ((((((ek.symm a).1 : ℝ) - ((ek.symm b).1 : ℝ)) - s : ℝ) : ℂ) *
                Complex.I * (Real.log (n : ℝ) : ℂ))
              = 1 * ctilde n *
                  (Complex.exp (-(s : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) *
                    Complex.exp (((((ek.symm a).1 : ℝ) - ((ek.symm b).1 : ℝ) : ℝ) : ℂ) *
                      Complex.I * (Real.log (n : ℝ) : ℂ))) := by rw [one_mul, hexp]
            _ = (((Real.exp 4 : ℝ) : ℂ) * ((Real.exp (-4) : ℝ) : ℂ)) * ctilde n *
                  (Complex.exp (-(s : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) *
                    Complex.exp (((((ek.symm a).1 : ℝ) - ((ek.symm b).1 : ℝ) : ℝ) : ℂ) *
                      Complex.I * (Real.log (n : ℝ) : ℂ))) := by rw [hcancel]
            _ = _ := by ring
        rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos 4),
          mul_pow]
        have hsq8 : Real.exp 4 ^ 2 = Real.exp 8 := by rw [sq, ← Real.exp_add]; norm_num
        rw [hsq8]
      have hreidx :
          Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
            ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2)) =
          Finset.sum (Finset.univ : Finset (Fin (Uk k).card)) (fun a =>
            Finset.sum (Finset.univ : Finset (Fin (Uk k).card)) (fun b =>
              ‖Ftilde ((((ek.symm a).1 : ℝ) - ((ek.symm b).1 : ℝ)) - s)‖ ^ 2)) := by
        rw [← Finset.sum_attach (Uk k)]
        conv_lhs => arg 2; ext x; rw [← Finset.sum_attach (Uk k)]
        change Finset.sum (Finset.univ : Finset ↥(Uk k)) (fun x =>
            Finset.sum (Finset.univ : Finset ↥(Uk k)) (fun y =>
              ‖Ftilde (((x.1 : ℝ) - (y.1 : ℝ)) - s)‖ ^ 2)) = _
        rw [← Equiv.sum_comp ek.symm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        exact (Equiv.sum_comp ek.symm _).symm
      rw [hreidx]
      simp_rw [hFtilde_eq, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hlhb M (Uk k).card (3 * T) a_s tk hM (by linarith) ha_s htk_I htk_S)
        (Real.exp_pos 8).le
    -- Integrate over `s` and combine with `2^k |Uk k| ≤ R²`, `4^k |Uk k| ≤ gmEnergy t`
    have hint_sum : Integrable (fun s : ℝ => Real.exp (-(s ^ 2 / 8)) *
        Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
          ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2))) := by
      have heq : (fun s : ℝ => Real.exp (-(s ^ 2 / 8)) *
          Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
            ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2))) =
          (fun s : ℝ => Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
            Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2))) := by
        funext s; simp_rw [Finset.mul_sum]
      rw [heq]
      exact integrable_finsetSum _ (fun u₁ _ => integrable_finsetSum _ (fun u₂ _ => hint_Ftilde _))
    set B_k : ℝ := Real.exp 8 * (C₀ * ((M : ℝ) * (3 * T)) ^ ε *
        (((Uk k).card : ℝ) ^ 2 * (M : ℝ) + ((Uk k).card : ℝ) * (M : ℝ) ^ 2))
    have hint_Bk : Integrable (fun s : ℝ => Real.exp (-(s ^ 2 / 8)) * B_k) := by
      have h1 := (integrable_exp_neg_mul_sq (b := 1 / 8) (by norm_num)).mul_const B_k
      refine h1.congr (Filter.Eventually.of_forall (fun s => ?_))
      dsimp only
      have hring : -(1 / 8 : ℝ) * s ^ 2 = -(s ^ 2 / 8) := by ring
      rw [hring]
    have hint_val : ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) = Real.sqrt (8 * Real.pi) := by
      have h1 := integral_gaussian (1 / 8 : ℝ)
      have hring : (fun s : ℝ => Real.exp (-(s ^ 2 / 8))) =
          (fun s : ℝ => Real.exp (-(1 / 8 : ℝ) * s ^ 2)) := by
        funext s; congr 1; ring
      rw [hring, h1]; congr 1; ring
    have hUk1 : (2 : ℝ) ^ k * ((Uk k).card : ℝ) ≤ (R : ℝ) ^ 2 := by
      have hnat : 2 ^ k * (Uk k).card ≤ R ^ 2 := by
        calc 2 ^ k * (Uk k).card
            = Finset.sum (Uk k) (fun _ => 2 ^ k) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ Finset.sum (Uk k) (fun u => c u) := Finset.sum_le_sum (fun u hu => (hUk_bounds k hk u hu).1)
          _ ≤ Finset.sum U (fun u => c u) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
          _ = R ^ 2 := hsum_c
      exact_mod_cast hnat
    have hUk2 : (2 : ℝ) ^ (2 * k) * ((Uk k).card : ℝ) ≤ gmEnergy t := by
      have h1 : Finset.sum (Uk k) (fun _ => (2 : ℝ) ^ (2 * k)) ≤
          Finset.sum (Uk k) (fun u => (c u : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro u hu
        have hle : (2 : ℝ) ^ k ≤ (c u : ℝ) := by exact_mod_cast (hUk_bounds k hk u hu).1
        have h2k : (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
        rw [h2k]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      have h2 : Finset.sum (Uk k) (fun u => (c u : ℝ) ^ 2) ≤
          Finset.sum U (fun u => (c u : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h1
      exact h1.trans (h2.trans hsum_c2)
    have hUk_comb : (2 : ℝ) ^ (2 * k) * (((Uk k).card : ℝ) ^ 2 * (M : ℝ) + ((Uk k).card : ℝ) * (M : ℝ) ^ 2) ≤
        (R : ℝ) ^ 4 * (M : ℝ) + (M : ℝ) ^ 2 * gmEnergy t := by
      have hsq : (2 : ℝ) ^ (2 * k) * ((Uk k).card : ℝ) ^ 2 ≤ (R : ℝ) ^ 4 := by
        have h1 : (2 : ℝ) ^ (2 * k) * ((Uk k).card : ℝ) ^ 2 = ((2 : ℝ) ^ k * ((Uk k).card : ℝ)) ^ 2 := by
          rw [mul_comm 2 k, pow_mul]; ring
        rw [h1]
        have h2 : ((2 : ℝ) ^ k * ((Uk k).card : ℝ)) ^ 2 ≤ ((R : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hUk1 2
        linarith [show ((R : ℝ) ^ 2) ^ 2 = (R : ℝ) ^ 4 by ring]
      have ht1 : (2 : ℝ) ^ (2 * k) * ((Uk k).card : ℝ) ^ 2 * (M : ℝ) ≤ (R : ℝ) ^ 4 * (M : ℝ) :=
        mul_le_mul_of_nonneg_right hsq hM_pos.le
      have ht2 : (2 : ℝ) ^ (2 * k) * ((Uk k).card : ℝ) * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * gmEnergy t := by
        have := mul_le_mul_of_nonneg_right hUk2 (sq_nonneg (M : ℝ))
        linarith
      linarith
    have h3MT : ((M : ℝ) * (3 * T)) ^ ε = (3 : ℝ) ^ ε * ((M : ℝ) * T) ^ ε := by
      have h1 : (M : ℝ) * (3 * T) = 3 * ((M : ℝ) * T) := by ring
      rw [h1, Real.mul_rpow (by norm_num) (by positivity)]
    have hconst_eq :
        4 * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) * Real.sqrt (8 * Real.pi) *
          Real.exp 8 * (3 : ℝ) ^ ε * C₀ = C := by
      have hsq8 : Real.sqrt (8 * Real.pi) = Real.sqrt 2 * Real.sqrt (4 * Real.pi) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
      have hexp : Real.exp (1 / 4) * Real.exp 8 = Real.exp (33 / 4) := by
        rw [← Real.exp_add]; norm_num
      have hpos : Real.sqrt (4 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp [C]
      rw [hsq8]
      calc 4 * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
            (Real.sqrt 2 * Real.sqrt (4 * Real.pi)) * Real.exp 8 * (3 : ℝ) ^ ε * C₀
          = 4 * Real.sqrt 2 * (Real.exp (1 / 4) * Real.exp 8) * (3 : ℝ) ^ ε * C₀ *
              (Real.sqrt (4 * Real.pi) / Real.sqrt (4 * Real.pi)) := by ring
        _ = 4 * Real.sqrt 2 * Real.exp (33 / 4) * (3 : ℝ) ^ ε * C₀ := by
            rw [hexp, div_self hpos, mul_one]
    calc Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
            Finset.sum (P u₁) (fun p₁ => Finset.sum (P u₂) (fun p₂ =>
              ‖F ((t p₁.1 - t p₁.2) - (t p₂.1 - t p₂.2))‖ ^ 2))))
        ≤ (4 * (2 : ℝ) ^ (2 * k)) * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
            ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) *
              Finset.sum (Uk k) (fun u₁ => Finset.sum (Uk k) (fun u₂ =>
                ‖Ftilde (((u₁ : ℝ) - (u₂ : ℝ)) - s)‖ ^ 2)) := hshift
      _ ≤ (4 * (2 : ℝ) ^ (2 * k)) * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
            ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * B_k := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact integral_mono hint_sum hint_Bk
            (fun s => mul_le_mul_of_nonneg_left (hpt_s s) (Real.exp_pos _).le)
      _ = (4 * (2 : ℝ) ^ (2 * k)) * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
            (Real.sqrt (8 * Real.pi) * B_k) := by rw [integral_mul_const, hint_val]
      _ = C * ((M : ℝ) * T) ^ ε *
            ((2 : ℝ) ^ (2 * k) * (((Uk k).card : ℝ) ^ 2 * (M : ℝ) + ((Uk k).card : ℝ) * (M : ℝ) ^ 2)) := by
          rw [← hconst_eq]
          dsimp [B_k]
          rw [h3MT]
          ring
      _ ≤ C * ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 4 * (M : ℝ) + (M : ℝ) ^ 2 * gmEnergy t) :=
          mul_le_mul_of_nonneg_left hUk_comb (by positivity)
  -- Sum over `m₁, m₂ ∈ J` and then over `k ∈ range (K + 1)`
  calc Finset.sum J (fun m₁ => Finset.sum J (fun m₂ => ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 4))
      ≤ Finset.sum J (fun m₁ => Finset.sum J (fun m₂ =>
          ((K : ℝ) + 1) * Finset.sum (Finset.range (K + 1)) (fun k =>
            ‖Finset.sum (Uk k) (fun u => Finset.sum (P u) (fun p =>
              Complex.exp (((t p.1 - t p.2 : ℝ) : ℂ) * Complex.I *
                (Real.log ((m₁ : ℝ) / (m₂ : ℝ)) : ℂ))))‖ ^ 2))) :=
        Finset.sum_le_sum (fun m₁ hm₁ => Finset.sum_le_sum (fun m₂ hm₂ => hdyadic_pt m₁ hm₁ m₂ hm₂))
    _ = ((K : ℝ) + 1) * Finset.sum (Finset.range (K + 1)) (fun k =>
          Finset.sum J (fun m₁ => Finset.sum J (fun m₂ =>
            ‖Finset.sum (Uk k) (fun u => Finset.sum (P u) (fun p =>
              Complex.exp (((t p.1 - t p.2 : ℝ) : ℂ) * Complex.I *
                (Real.log ((m₁ : ℝ) / (m₂ : ℝ)) : ℂ))))‖ ^ 2))) := by
        simp_rw [← Finset.mul_sum]
        apply congrArg (((K : ℝ) + 1) * ·)
        exact (Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)).trans Finset.sum_comm
    _ ≤ ((K : ℝ) + 1) * Finset.sum (Finset.range (K + 1)) (fun _ =>
          C * ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 4 * (M : ℝ) + (M : ℝ) ^ 2 * gmEnergy t)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlevel) (by positivity)
    _ = C * ((M : ℝ) * T) ^ ε * ((K : ℝ) + 1) ^ 2 *
          ((R : ℝ) ^ 4 * (M : ℝ) + (M : ℝ) ^ 2 * gmEnergy t) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

set_option maxHeartbeats 800000 in
/-- Piece 2: medium-gcd (`D < gcd ≤ N`) contribution to `∑ |R(n₁ / n₂)|³`. -/
lemma en_medium_gcd_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N R D : ℕ) (T : ℝ) (t : Fin R → ℝ),
        2 ≤ N → 1 ≤ R → 2 ≤ T →
        T ^ ((3 : ℝ) / 4) ≤ (N : ℝ) → (N : ℝ) ≤ T →
        1 ≤ D → D ≤ N → (N : ℝ) ^ 2 / (2 * T) ≤ (D : ℝ) →
        InIcc T t → IsSep 1 t →
        Finset.sum (((Finset.Icc (N + 1) (2 * N) ×ˢ Finset.Icc (N + 1) (2 * N)).filter
            (fun p => D < Nat.gcd p.1 p.2 ∧ Nat.gcd p.1 p.2 ≤ N)))
          (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3) ≤
          C * T ^ (4 * ε) *
            ((R : ℝ) ^ 3 * (N : ℝ) +
              (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) +
              Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) := by
  obtain ⟨C₂, hC₂_pos, hsec⟩ := en_discrete_second_moment hε
  obtain ⟨C₄, hC₄_pos, hfour⟩ := en_discrete_fourth_moment hε
  obtain ⟨C_log2, hC_log2_pos, hlog2⟩ := en_log2_sq_le_rpow hε
  let C_h : ℝ := 1 + 1 / ε
  have hC_h_pos : 0 < C_h := by positivity
  let K₂ : ℝ := C₂ * (C_h + 2)
  let K₄ : ℝ := C₄ * C_log2 * (C_h + 2)
  have hK₂_pos : 0 < K₂ := by positivity
  have hK₄_pos : 0 < K₄ := by positivity
  let C_med : ℝ := Real.sqrt (K₂ * K₄) * (2 + Real.sqrt 3)
  have hC_med_pos : 0 < C_med := by positivity
  refine ⟨C_med, hC_med_pos, ?_⟩
  intro N R D T t hN hR hT hTN hNT hD1 hDN hD_lb hI hS
  let S := Finset.Icc (N + 1) (2 * N)
  let A2 := (S ×ˢ S).filter (fun p => D < Nat.gcd p.1 p.2 ∧ Nat.gcd p.1 p.2 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hT_pos : 0 < T := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hE_pos : 0 < gmEnergy t := lt_of_lt_of_le (sq_pos_of_pos hR_pos) (en_energy_ge_sq t)
  have hR_le_2T : (R : ℝ) ≤ 2 * T := by
    have h1 := card_le_of_isSep_inIcc (by linarith : 0 ≤ T) zero_lt_one hI hS
    linarith
  -- Step 1: reduce `A2` to `∑_{d = D+1}^N ∑_{m₁, m₂ ∈ J_d} ‖gmR t (m₁ / m₂)‖³`
  let J : ℕ → Finset ℕ := fun d => Finset.Icc (N / d + 1) (2 * (N / d) + 1)
  have hred :
      Finset.sum A2 (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3) ≤
      Finset.sum (Finset.Icc (D + 1) N) (fun d =>
        Finset.sum (J d) (fun m₁ => Finset.sum (J d) (fun m₂ =>
          ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 3))) := by
    have hmaps : ∀ p ∈ A2, Nat.gcd p.1 p.2 ∈ Finset.Icc (D + 1) N := by
      intro p hp
      have hcond := (Finset.mem_filter.mp hp).2
      exact Finset.mem_Icc.mpr ⟨by omega, hcond.2⟩
    have hpart : Finset.sum A2 (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3) =
        Finset.sum (Finset.Icc (D + 1) N) (fun d =>
          Finset.sum (A2.filter (fun p => Nat.gcd p.1 p.2 = d))
            (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3)) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to hmaps _
    rw [hpart]
    apply Finset.sum_le_sum
    intro d hd
    have hd_ge : D + 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : 0 < d := by omega
    have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    let Gd := A2.filter (fun p => Nat.gcd p.1 p.2 = d)
    let φ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 / d, p.2 / d)
    have hφ_maps : ∀ p ∈ Gd, φ p ∈ J d ×ˢ J d := by
      intro p hp
      have hgcd : Nat.gcd p.1 p.2 = d := (Finset.mem_filter.mp hp).2
      have hprod := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hp1 := Finset.mem_Icc.mp hprod.1
      have hp2 := Finset.mem_Icc.mp hprod.2
      have hd1 : d * (p.1 / d) = p.1 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left p.1 p.2)
      have hd2 : d * (p.2 / d) = p.2 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right p.1 p.2)
      have hdiv_le : d * (N / d) ≤ N := Nat.mul_div_le N d
      have hdiv_lt : N < d * (N / d + 1) := by
        have := Nat.div_add_mod N d
        have hmod := Nat.mod_lt N hd_pos
        nlinarith
      have hm1_lo : N / d + 1 ≤ p.1 / d := by nlinarith
      have hm2_lo : N / d + 1 ≤ p.2 / d := by nlinarith
      have hm1_hi : p.1 / d ≤ 2 * (N / d) + 1 := by nlinarith
      have hm2_hi : p.2 / d ≤ 2 * (N / d) + 1 := by nlinarith
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm1_lo, hm1_hi⟩,
        Finset.mem_Icc.mpr ⟨hm2_lo, hm2_hi⟩⟩
    have hφ_inj : Set.InjOn φ (↑Gd : Set (ℕ × ℕ)) := by
      intro p hp q hq hEq
      have hp_gcd : Nat.gcd p.1 p.2 = d := (Finset.mem_filter.mp hp).2
      have hq_gcd : Nat.gcd q.1 q.2 = d := (Finset.mem_filter.mp hq).2
      simp only [φ, Prod.mk.injEq] at hEq
      have h1 : p.1 = q.1 := by
        have hp1_eq : d * (p.1 / d) = p.1 := Nat.mul_div_cancel' (hp_gcd ▸ Nat.gcd_dvd_left p.1 p.2)
        have hq1_eq : d * (q.1 / d) = q.1 := Nat.mul_div_cancel' (hq_gcd ▸ Nat.gcd_dvd_left q.1 q.2)
        rw [← hp1_eq, ← hq1_eq, hEq.1]
      have h2 : p.2 = q.2 := by
        have hp2_eq : d * (p.2 / d) = p.2 := Nat.mul_div_cancel' (hp_gcd ▸ Nat.gcd_dvd_right p.1 p.2)
        have hq2_eq : d * (q.2 / d) = q.2 := Nat.mul_div_cancel' (hq_gcd ▸ Nat.gcd_dvd_right q.1 q.2)
        rw [← hp2_eq, ← hq2_eq, hEq.2]
      exact Prod.ext h1 h2
    have hφ_val : ∀ p ∈ Gd,
        ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3 = ‖gmR t (((φ p).1 : ℝ) / ((φ p).2 : ℝ))‖ ^ 3 := by
      intro p hp
      have hgcd : Nat.gcd p.1 p.2 = d := (Finset.mem_filter.mp hp).2
      have hd1 : (p.1 : ℝ) = (d : ℝ) * ((p.1 / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left p.1 p.2)).symm
      have hd2 : (p.2 : ℝ) = (d : ℝ) * ((p.2 / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right p.1 p.2)).symm
      dsimp [φ]
      rw [hd1, hd2, mul_div_mul_left _ _ hd_rpos.ne']
    calc Finset.sum Gd (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3)
        = Finset.sum Gd (fun p => ‖gmR t (((φ p).1 : ℝ) / ((φ p).2 : ℝ))‖ ^ 3) :=
          Finset.sum_congr rfl hφ_val
      _ = Finset.sum (Gd.image φ) (fun q => ‖gmR t ((q.1 : ℝ) / (q.2 : ℝ))‖ ^ 3) := by
          symm
          exact Finset.sum_image hφ_inj
      _ ≤ Finset.sum (J d ×ˢ J d) (fun q => ‖gmR t ((q.1 : ℝ) / (q.2 : ℝ))‖ ^ 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun q hq => by
              rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
              exact hφ_maps p hp)
            (fun _ _ _ => pow_nonneg (norm_nonneg _) 3)
      _ = Finset.sum (J d) (fun m₁ => Finset.sum (J d) (fun m₂ =>
            ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 3)) := Finset.sum_product _ _ _
  -- Step 2: harmonic and inverse-square sums over `d ∈ Icc (D + 1) N`
  have hharm : Finset.sum (Finset.Icc (D + 1) N) (fun d => (1 : ℝ) / (d : ℝ)) ≤ C_h * T ^ ε := by
    have hsub : Finset.Icc (D + 1) N ⊆ Finset.Icc 1 N := by
      intro d hd; rw [Finset.mem_Icc] at hd ⊢; omega
    have h1 : Finset.sum (Finset.Icc (D + 1) N) (fun d => (1 : ℝ) / (d : ℝ)) ≤
        Finset.sum (Finset.Icc 1 N) (fun d => (1 : ℝ) / (d : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : Finset.sum (Finset.Icc 1 N) (fun d => (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
      have h := GoldbachCircleToolkit.LargeValuesRankinSieve.harmonic_Icc_le_one_add_log (by omega : 1 ≤ N)
      simpa only [one_div] using h
    have h3 : 1 + Real.log (N : ℝ) ≤ 1 + Real.log T := by
      linarith [Real.log_le_log hN_pos hNT]
    have h4 : 1 + Real.log T ≤ C_h * T ^ ε := en_one_add_log_le_rpow hε (by linarith : (1 : ℝ) ≤ T)
    exact h1.trans (h2.trans (h3.trans h4))
  have hinv2 : Finset.sum (Finset.Icc (D + 1) N) (fun d => (1 : ℝ) / (d : ℝ) ^ 2) ≤
      2 * T / (N : ℝ) ^ 2 := by
    have h1 := en_sum_inv_sq_Icc_le D N hD1
    have h2 : 1 / (D : ℝ) ≤ 2 * T / (N : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hD_pos (sq_pos_of_pos hN_pos)]
      have := (div_le_iff₀ (by positivity : 0 < 2 * T)).mp hD_lb
      linarith
    exact h1.trans h2
  have hTeps_ge : (1 : ℝ) ≤ T ^ ε := Real.one_le_rpow (by linarith) hε.le
  -- Step 3: bound total discrete 2nd moment over `d ∈ Icc (D + 1) N`
  have hsum2 :
      Finset.sum (Finset.Icc (D + 1) N) (fun d =>
        Finset.sum (J d) (fun m₁ => Finset.sum (J d) (fun m₂ =>
          ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2))) ≤
      K₂ * T ^ (3 * ε) * ((R : ℝ) ^ 2 * (N : ℝ) + (R : ℝ) * T) := by
    have hterm : ∀ d ∈ Finset.Icc (D + 1) N,
        Finset.sum (J d) (fun m₁ => Finset.sum (J d) (fun m₂ =>
          ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2)) ≤
        C₂ * T ^ (2 * ε) * ((R : ℝ) ^ 2 * (N : ℝ) * (1 / (d : ℝ)) +
          (R : ℝ) * (N : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2)) := by
      intro d hd
      have hd_le : d ≤ N := (Finset.mem_Icc.mp hd).2
      have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
      have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hMd_ge : 1 ≤ N / d := Nat.div_pos hd_le hd_pos
      have hMd_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_rpos]
        exact_mod_cast Nat.div_mul_le_self N d
      have hMd_le_T : ((N / d : ℕ) : ℝ) ≤ T := by
        have h1 : (N : ℝ) / (d : ℝ) ≤ (N : ℝ) := div_le_self hN_pos.le (by exact_mod_cast hd_pos)
        linarith
      have hMT_le : (((N / d : ℕ) : ℝ) * T) ^ ε ≤ T ^ (2 * ε) := by
        have h1 : ((N / d : ℕ) : ℝ) * T ≤ T ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hMd_le_T hT_pos.le
        have h2 := Real.rpow_le_rpow (by positivity) h1 hε.le
        have h3 : (T ^ 2) ^ ε = T ^ (2 * ε) := by
          rw [sq, Real.mul_rpow hT_pos.le hT_pos.le, ← Real.rpow_add hT_pos]
          congr 1; ring
        rwa [h3] at h2
      have hsec_d := hsec (N / d) R T t hMd_ge hT hI hS
      have hpoly :
          (R : ℝ) ^ 2 * ((N / d : ℕ) : ℝ) + (R : ℝ) * ((N / d : ℕ) : ℝ) ^ 2 ≤
          (R : ℝ) ^ 2 * (N : ℝ) * (1 / (d : ℝ)) + (R : ℝ) * (N : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by
        have hsq : ((N / d : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) / (d : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hMd_le 2
        have h1 : (R : ℝ) ^ 2 * ((N / d : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 * ((N : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hMd_le (sq_nonneg _)
        have h2 : (R : ℝ) * ((N / d : ℕ) : ℝ) ^ 2 ≤ (R : ℝ) * ((N : ℝ) / (d : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hR_pos.le
        have hr1 : (R : ℝ) ^ 2 * ((N : ℝ) / (d : ℝ)) = (R : ℝ) ^ 2 * (N : ℝ) * (1 / (d : ℝ)) := by ring
        have hr2 : (R : ℝ) * ((N : ℝ) / (d : ℝ)) ^ 2 = (R : ℝ) * (N : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by
          ring
        linarith
      calc Finset.sum (J d) (fun m₁ => Finset.sum (J d) (fun m₂ =>
              ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2))
          ≤ C₂ * (((N / d : ℕ) : ℝ) * T) ^ ε *
              ((R : ℝ) ^ 2 * ((N / d : ℕ) : ℝ) + (R : ℝ) * ((N / d : ℕ) : ℝ) ^ 2) := hsec_d
        _ ≤ C₂ * T ^ (2 * ε) *
              ((R : ℝ) ^ 2 * (N : ℝ) * (1 / (d : ℝ)) + (R : ℝ) * (N : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hMT_le hC₂_pos.le) hpoly
              (by positivity) (by positivity)
    calc Finset.sum (Finset.Icc (D + 1) N) (fun d =>
            Finset.sum (J d) (fun m₁ => Finset.sum (J d) (fun m₂ =>
              ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2)))
        ≤ Finset.sum (Finset.Icc (D + 1) N) (fun d =>
            C₂ * T ^ (2 * ε) * ((R : ℝ) ^ 2 * (N : ℝ) * (1 / (d : ℝ)) +
              (R : ℝ) * (N : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2))) := Finset.sum_le_sum hterm
      _ = C₂ * T ^ (2 * ε) *
            ((R : ℝ) ^ 2 * (N : ℝ) * Finset.sum (Finset.Icc (D + 1) N) (fun d => 1 / (d : ℝ)) +
              (R : ℝ) * (N : ℝ) ^ 2 * Finset.sum (Finset.Icc (D + 1) N) (fun d => 1 / (d : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ C₂ * T ^ (2 * ε) *
            ((R : ℝ) ^ 2 * (N : ℝ) * (C_h * T ^ ε) +
              (R : ℝ) * (N : ℝ) ^ 2 * (2 * T / (N : ℝ) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hharm (by positivity : 0 ≤ (R : ℝ) ^ 2 * (N : ℝ))
          have h2 := mul_le_mul_of_nonneg_left hinv2 (by positivity : 0 ≤ (R : ℝ) * (N : ℝ) ^ 2)
          linarith
      _ ≤ C₂ * T ^ (2 * ε) *
            ((C_h + 2) * T ^ ε * ((R : ℝ) ^ 2 * (N : ℝ) + (R : ℝ) * T)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hcancel : (R : ℝ) * (N : ℝ) ^ 2 * (2 * T / (N : ℝ) ^ 2) = 2 * ((R : ℝ) * T) := by
            field_simp [hN_pos.ne']
          rw [hcancel]
          have h2le : 2 * ((R : ℝ) * T) ≤ 2 * T ^ ε * ((R : ℝ) * T) := by
            nlinarith [mul_pos hR_pos hT_pos]
          nlinarith [mul_pos (sq_pos_of_pos hR_pos) hN_pos, mul_pos hR_pos hT_pos,
            Real.rpow_pos_of_pos hT_pos ε]
      _ = K₂ * T ^ (3 * ε) * ((R : ℝ) ^ 2 * (N : ℝ) + (R : ℝ) * T) := by
          have hT3 : T ^ (2 * ε) * T ^ ε = T ^ (3 * ε) := by
            rw [← Real.rpow_add hT_pos]; congr 1; ring
          dsimp [K₂]
          calc C₂ * T ^ (2 * ε) * ((C_h + 2) * T ^ ε * ((R : ℝ) ^ 2 * (N : ℝ) + (R : ℝ) * T))
              = C₂ * (C_h + 2) * (T ^ (2 * ε) * T ^ ε) * ((R : ℝ) ^ 2 * (N : ℝ) + (R : ℝ) * T) := by
                ring
            _ = _ := by rw [hT3]
  -- Step 4: bound total discrete 4th moment over `d ∈ Icc (D + 1) N`
  have hsum4 :
      Finset.sum (Finset.Icc (D + 1) N) (fun d =>
        Finset.sum (J d) (fun m₁ => Finset.sum (J d) (fun m₂ =>
          ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 4))) ≤
      K₄ * T ^ (4 * ε) * ((R : ℝ) ^ 4 * (N : ℝ) + gmEnergy t * T) := by
    have hlog2_R := hlog2 R T hR hT hR_le_2T
    have hterm : ∀ d ∈ Finset.Icc (D + 1) N,
        Finset.sum (J d) (fun m₁ => Finset.sum (J d) (fun m₂ =>
          ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 4)) ≤
        C₄ * C_log2 * T ^ (3 * ε) * ((R : ℝ) ^ 4 * (N : ℝ) * (1 / (d : ℝ)) +
          gmEnergy t * (N : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2)) := by
      intro d hd
      have hd_le : d ≤ N := (Finset.mem_Icc.mp hd).2
      have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
      have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hMd_ge : 1 ≤ N / d := Nat.div_pos hd_le hd_pos
      have hMd_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_rpos]
        exact_mod_cast Nat.div_mul_le_self N d
      have hMd_le_T : ((N / d : ℕ) : ℝ) ≤ T := by
        have h1 : (N : ℝ) / (d : ℝ) ≤ (N : ℝ) := div_le_self hN_pos.le (by exact_mod_cast hd_pos)
        linarith
      have hMT_le : (((N / d : ℕ) : ℝ) * T) ^ ε ≤ T ^ (2 * ε) := by
        have h1 : ((N / d : ℕ) : ℝ) * T ≤ T ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hMd_le_T hT_pos.le
        have h2 := Real.rpow_le_rpow (by positivity) h1 hε.le
        have h3 : (T ^ 2) ^ ε = T ^ (2 * ε) := by
          rw [sq, Real.mul_rpow hT_pos.le hT_pos.le, ← Real.rpow_add hT_pos]
          congr 1; ring
        rwa [h3] at h2
      have hfour_d := hfour (N / d) R T t hMd_ge hR hT hI hS
      have hpoly :
          (R : ℝ) ^ 4 * ((N / d : ℕ) : ℝ) + ((N / d : ℕ) : ℝ) ^ 2 * gmEnergy t ≤
          (R : ℝ) ^ 4 * (N : ℝ) * (1 / (d : ℝ)) + gmEnergy t * (N : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by
        have hsq : ((N / d : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) / (d : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hMd_le 2
        have h1 : (R : ℝ) ^ 4 * ((N / d : ℕ) : ℝ) ≤ (R : ℝ) ^ 4 * ((N : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hMd_le (by positivity)
        have h2 : ((N / d : ℕ) : ℝ) ^ 2 * gmEnergy t ≤ ((N : ℝ) / (d : ℝ)) ^ 2 * gmEnergy t :=
          mul_le_mul_of_nonneg_right hsq hE_pos.le
        have hr1 : (R : ℝ) ^ 4 * ((N : ℝ) / (d : ℝ)) = (R : ℝ) ^ 4 * (N : ℝ) * (1 / (d : ℝ)) := by ring
        have hr2 : ((N : ℝ) / (d : ℝ)) ^ 2 * gmEnergy t =
            gmEnergy t * (N : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by ring
        linarith
      have hT3 : T ^ (2 * ε) * T ^ ε = T ^ (3 * ε) := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
      have hfac : C₄ * (((N / d : ℕ) : ℝ) * T) ^ ε * ((Nat.log 2 R : ℝ) + 1) ^ 2 ≤
          C₄ * C_log2 * T ^ (3 * ε) := by
        calc C₄ * (((N / d : ℕ) : ℝ) * T) ^ ε * ((Nat.log 2 R : ℝ) + 1) ^ 2
            ≤ C₄ * T ^ (2 * ε) * (C_log2 * T ^ ε) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hMT_le hC₄_pos.le) hlog2_R
                (sq_nonneg _) (by positivity)
          _ = C₄ * C_log2 * (T ^ (2 * ε) * T ^ ε) := by ring
          _ = C₄ * C_log2 * T ^ (3 * ε) := by rw [hT3]
      calc Finset.sum (J d) (fun m₁ => Finset.sum (J d) (fun m₂ =>
              ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 4))
          ≤ C₄ * (((N / d : ℕ) : ℝ) * T) ^ ε * ((Nat.log 2 R : ℝ) + 1) ^ 2 *
              ((R : ℝ) ^ 4 * ((N / d : ℕ) : ℝ) + ((N / d : ℕ) : ℝ) ^ 2 * gmEnergy t) := hfour_d
        _ ≤ C₄ * C_log2 * T ^ (3 * ε) *
              ((R : ℝ) ^ 4 * (N : ℝ) * (1 / (d : ℝ)) + gmEnergy t * (N : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2)) :=
            mul_le_mul hfac hpoly (by positivity) (by positivity)
    calc Finset.sum (Finset.Icc (D + 1) N) (fun d =>
            Finset.sum (J d) (fun m₁ => Finset.sum (J d) (fun m₂ =>
              ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 4)))
        ≤ Finset.sum (Finset.Icc (D + 1) N) (fun d =>
            C₄ * C_log2 * T ^ (3 * ε) * ((R : ℝ) ^ 4 * (N : ℝ) * (1 / (d : ℝ)) +
              gmEnergy t * (N : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2))) := Finset.sum_le_sum hterm
      _ = C₄ * C_log2 * T ^ (3 * ε) *
            ((R : ℝ) ^ 4 * (N : ℝ) * Finset.sum (Finset.Icc (D + 1) N) (fun d => 1 / (d : ℝ)) +
              gmEnergy t * (N : ℝ) ^ 2 * Finset.sum (Finset.Icc (D + 1) N) (fun d => 1 / (d : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ C₄ * C_log2 * T ^ (3 * ε) *
            ((R : ℝ) ^ 4 * (N : ℝ) * (C_h * T ^ ε) +
              gmEnergy t * (N : ℝ) ^ 2 * (2 * T / (N : ℝ) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hharm (by positivity : 0 ≤ (R : ℝ) ^ 4 * (N : ℝ))
          have h2 := mul_le_mul_of_nonneg_left hinv2 (by positivity : 0 ≤ gmEnergy t * (N : ℝ) ^ 2)
          linarith
      _ ≤ C₄ * C_log2 * T ^ (3 * ε) *
            ((C_h + 2) * T ^ ε * ((R : ℝ) ^ 4 * (N : ℝ) + gmEnergy t * T)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hcancel : gmEnergy t * (N : ℝ) ^ 2 * (2 * T / (N : ℝ) ^ 2) = 2 * (gmEnergy t * T) := by
            field_simp [hN_pos.ne']
          rw [hcancel]
          have h2le : 2 * (gmEnergy t * T) ≤ 2 * T ^ ε * (gmEnergy t * T) := by
            nlinarith [mul_pos hE_pos hT_pos]
          nlinarith [mul_pos (pow_pos hR_pos 4) hN_pos, mul_pos hE_pos hT_pos,
            Real.rpow_pos_of_pos hT_pos ε]
      _ = K₄ * T ^ (4 * ε) * ((R : ℝ) ^ 4 * (N : ℝ) + gmEnergy t * T) := by
          have hT4 : T ^ (3 * ε) * T ^ ε = T ^ (4 * ε) := by
            rw [← Real.rpow_add hT_pos]; congr 1; ring
          dsimp [K₄]
          calc C₄ * C_log2 * T ^ (3 * ε) * ((C_h + 2) * T ^ ε * ((R : ℝ) ^ 4 * (N : ℝ) + gmEnergy t * T))
              = C₄ * C_log2 * (C_h + 2) * (T ^ (3 * ε) * T ^ ε) * ((R : ℝ) ^ 4 * (N : ℝ) + gmEnergy t * T) := by
                ring
            _ = _ := by rw [hT4]
  -- Step 5: joint Cauchy-Schwarz `∑ X³ ≤ A * B` with `A = √(rhs2)` and `B = √(rhs4)`
  set U2 : ℝ := K₂ * T ^ (3 * ε) * ((R : ℝ) ^ 2 * (N : ℝ) + (R : ℝ) * T)
  set U4 : ℝ := K₄ * T ^ (4 * ε) * ((R : ℝ) ^ 4 * (N : ℝ) + gmEnergy t * T)
  have hU2_pos : 0 < U2 := by positivity
  have hU4_pos : 0 < U4 := by positivity
  set A : ℝ := Real.sqrt U2
  set B : ℝ := Real.sqrt U4
  have hA_pos : 0 < A := Real.sqrt_pos.mpr hU2_pos
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hU4_pos
  have hcs_sum :
      Finset.sum (Finset.Icc (D + 1) N) (fun d =>
        Finset.sum (J d) (fun m₁ => Finset.sum (J d) (fun m₂ =>
          ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 3))) ≤ A * B := by
    have hpt : ∀ d ∈ Finset.Icc (D + 1) N, ∀ m₁ ∈ J d, ∀ m₂ ∈ J d,
        2 * A * B * ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 3 ≤
          B ^ 2 * ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2 +
          A ^ 2 * ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 4 := by
      intro d _ m₁ _ m₂ _
      set x : ℝ := ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖
      nlinarith [sq_nonneg (B * x - A * x ^ 2)]
    have hsum_le := Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun m₁ hm₁ =>
      Finset.sum_le_sum (fun m₂ hm₂ => hpt d hd m₁ hm₁ m₂ hm₂)))
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have hA_sq : A ^ 2 = U2 := Real.sq_sqrt hU2_pos.le
    have hB_sq : B ^ 2 = U4 := Real.sq_sqrt hU4_pos.le
    have h1 : B ^ 2 * Finset.sum (Finset.Icc (D + 1) N) (fun d =>
        Finset.sum (J d) (fun m₁ => Finset.sum (J d) (fun m₂ =>
          ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2))) ≤ B ^ 2 * A ^ 2 := by
      rw [hA_sq]; exact mul_le_mul_of_nonneg_left hsum2 (sq_nonneg B)
    have h2 : A ^ 2 * Finset.sum (Finset.Icc (D + 1) N) (fun d =>
        Finset.sum (J d) (fun m₁ => Finset.sum (J d) (fun m₂ =>
          ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 4))) ≤ A ^ 2 * B ^ 2 := by
      rw [hB_sq]; exact mul_le_mul_of_nonneg_left hsum4 (sq_nonneg A)
    nlinarith [mul_pos hA_pos hB_pos]
  -- Step 6: algebra on `A * B = √(U2 * U4)`
  have hT3_le_N4 : T ^ 3 ≤ (N : ℝ) ^ 4 := by
    have h1 : (T ^ ((3 : ℝ) / 4)) ^ 4 ≤ (N : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hT_pos.le _) hTN 4
    have h2 : (T ^ ((3 : ℝ) / 4)) ^ 4 = T ^ 3 := by
      have hr : (T ^ ((3 : ℝ) / 4)) ^ (4 : ℝ) = T ^ (3 : ℝ) := by
        rw [← Real.rpow_mul hT_pos.le]; norm_num
      simpa [Real.rpow_natCast] using hr
    rwa [h2] at h1
  have hT_le_N2 : T ≤ (N : ℝ) ^ 2 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN4_le_N6 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 6 := by
      have hmul := mul_le_mul_of_nonneg_left hN2 (pow_nonneg hN_pos.le 4)
      linarith [show (N : ℝ) ^ 4 * 1 = (N : ℝ) ^ 4 by ring,
        show (N : ℝ) ^ 4 * (N : ℝ) ^ 2 = (N : ℝ) ^ 6 by ring]
    have h1 : T ^ 3 ≤ ((N : ℝ) ^ 2) ^ 3 := by
      linarith [show ((N : ℝ) ^ 2) ^ 3 = (N : ℝ) ^ 6 by ring]
    by_contra hlt
    push Not at hlt
    have hlt3 : ((N : ℝ) ^ 2) ^ 3 < T ^ 3 := pow_lt_pow_left₀ hlt (sq_nonneg _) (by norm_num)
    linarith
  have hsqrt_T_pow : Real.sqrt (T ^ (3 * ε) * T ^ (4 * ε)) ≤ T ^ (4 * ε) := by
    have hmul : T ^ (3 * ε) * T ^ (4 * ε) = T ^ (7 * ε) := by
      rw [← Real.rpow_add hT_pos]; congr 1; ring
    rw [hmul, Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  -- Bound the four cross terms inside `√((R² N + R T) * (R⁴ N + E T))`
  set X : ℝ := (R : ℝ) ^ 3 * (N : ℝ) +
    (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) +
    Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t)
  -- Term 1: `√(R² N * R⁴ N) = R³ N`
  have ht1 : Real.sqrt ((R : ℝ) ^ 2 * (N : ℝ) * ((R : ℝ) ^ 4 * (N : ℝ))) = (R : ℝ) ^ 3 * (N : ℝ) := by
    have hsq : (R : ℝ) ^ 2 * (N : ℝ) * ((R : ℝ) ^ 4 * (N : ℝ)) = ((R : ℝ) ^ 3 * (N : ℝ)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  -- Term 2: `√(R T * E T) = √R * T * √E ≤ √R * N² * √E`
  have ht2 : Real.sqrt ((R : ℝ) * T * (gmEnergy t * T)) ≤
      Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t) := by
    have hsq : (R : ℝ) * T * (gmEnergy t * T) =
        (Real.sqrt (R : ℝ) * T * Real.sqrt (gmEnergy t)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hR_pos.le, Real.sq_sqrt hE_pos.le]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hT_le_N2 (Real.sqrt_nonneg (R : ℝ))
    exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  -- Term 3: `√(R² N * E T) ≤ √R * N² * √E + √3 * R³ * N`
  have ht3 : Real.sqrt ((R : ℝ) ^ 2 * (N : ℝ) * (gmEnergy t * T)) ≤
      Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t) + Real.sqrt 3 * (R : ℝ) ^ 3 * (N : ℝ) := by
    by_cases hcase : (R : ℝ) * T ≤ (N : ℝ) ^ 3
    · have hsq : (R : ℝ) ^ 2 * (N : ℝ) * (gmEnergy t * T) ≤
          (Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hR_pos.le, Real.sq_sqrt hE_pos.le]
        have h1 : (R : ℝ) ^ 2 * (N : ℝ) * (gmEnergy t * T) =
            (R : ℝ) * (N : ℝ) * gmEnergy t * ((R : ℝ) * T) := by ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left hcase (by positivity : 0 ≤ (R : ℝ) * (N : ℝ) * gmEnergy t)
        linarith [show (R : ℝ) * (N : ℝ) * gmEnergy t * (N : ℝ) ^ 3 =
          (R : ℝ) * ((N : ℝ) ^ 2) ^ 2 * gmEnergy t by ring]
      have hle := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      linarith [show 0 ≤ Real.sqrt 3 * (R : ℝ) ^ 3 * (N : ℝ) by positivity]
    · push Not at hcase
      have hT_le_RN : T ≤ (R : ℝ) * (N : ℝ) := by
        have hT2_le_T3 : T ^ 2 ≤ T ^ 3 := by nlinarith
        have hN4_lt : (N : ℝ) ^ 4 < (R : ℝ) * (N : ℝ) * T := by
          have := mul_lt_mul_of_pos_right hcase hN_pos
          linarith [show (N : ℝ) ^ 3 * (N : ℝ) = (N : ℝ) ^ 4 by ring,
            show (R : ℝ) * T * (N : ℝ) = (R : ℝ) * (N : ℝ) * T by ring]
        nlinarith
      have hE_le : gmEnergy t ≤ 3 * (R : ℝ) ^ 3 := en_energy_le_cube hS
      have hsq : (R : ℝ) ^ 2 * (N : ℝ) * (gmEnergy t * T) ≤
          (Real.sqrt 3 * (R : ℝ) ^ 3 * (N : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have h1 : gmEnergy t * T ≤ (3 * (R : ℝ) ^ 3) * ((R : ℝ) * (N : ℝ)) :=
          mul_le_mul hE_le hT_le_RN hT_pos.le (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (R : ℝ) ^ 2 * (N : ℝ))
        linarith [show (R : ℝ) ^ 2 * (N : ℝ) * (3 * (R : ℝ) ^ 3 * ((R : ℝ) * (N : ℝ))) =
          3 * ((R : ℝ) ^ 3) ^ 2 * (N : ℝ) ^ 2 by ring]
      have hle := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      linarith [show 0 ≤ Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t) by positivity]
  -- Term 4: `√(R T * R⁴ N) ≤ R^(21/8) * T^(1/4) * N`
  have ht4 : Real.sqrt ((R : ℝ) * T * ((R : ℝ) ^ 4 * (N : ℝ))) ≤
      (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hR_pow : (R : ℝ) ^ 5 ≤ ((R : ℝ) ^ ((21 : ℝ) / 8)) ^ 2 := by
      have h1 : ((R : ℝ) ^ ((21 : ℝ) / 8)) ^ 2 = (R : ℝ) ^ ((21 : ℝ) / 4) := by
        rw [sq, ← Real.rpow_add hR_pos]; congr 1; ring
      rw [h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    have hT_pow : T ≤ (T ^ ((1 : ℝ) / 4)) ^ 2 * (N : ℝ) := by
      have h1 : (T ^ ((1 : ℝ) / 4)) ^ 2 = T ^ ((1 : ℝ) / 2) := by
        rw [sq, ← Real.rpow_add hT_pos]; congr 1; ring
      have h2 : T ^ ((1 : ℝ) / 2) ≤ (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 : ℝ) / 2 ≤ 3 / 4)).trans hTN
      have h3 : T ^ ((1 : ℝ) / 2) * T ^ ((1 : ℝ) / 2) = T := by
        rw [← Real.rpow_add hT_pos]; norm_num
      rw [h1]
      calc T = T ^ ((1 : ℝ) / 2) * T ^ ((1 : ℝ) / 2) := h3.symm
        _ ≤ T ^ ((1 : ℝ) / 2) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hT_pos.le _)
    have hsq : (R : ℝ) * T * ((R : ℝ) ^ 4 * (N : ℝ)) ≤
        ((R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ)) ^ 2 := by
      have h1 : (R : ℝ) * T * ((R : ℝ) ^ 4 * (N : ℝ)) = (R : ℝ) ^ 5 * (T * (N : ℝ)) := by ring
      have h2 : ((R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ)) ^ 2 =
          ((R : ℝ) ^ ((21 : ℝ) / 8)) ^ 2 * (((T ^ ((1 : ℝ) / 4)) ^ 2 * (N : ℝ)) * (N : ℝ)) := by ring
      rw [h1, h2]
      exact mul_le_mul hR_pow (mul_le_mul_of_nonneg_right hT_pow hN_pos.le)
        (by positivity) (by positivity)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  -- Combine the 4 cross terms using `√(a + b + c + d) ≤ √a + √b + √c + √d`
  have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    intro a b ha hb
    have h1 : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hprod_sqrt :
      Real.sqrt (((R : ℝ) ^ 2 * (N : ℝ) + (R : ℝ) * T) * ((R : ℝ) ^ 4 * (N : ℝ) + gmEnergy t * T)) ≤
      (2 + Real.sqrt 3) * X := by
    have hexp :
        ((R : ℝ) ^ 2 * (N : ℝ) + (R : ℝ) * T) * ((R : ℝ) ^ 4 * (N : ℝ) + gmEnergy t * T) =
        ((R : ℝ) ^ 2 * (N : ℝ) * ((R : ℝ) ^ 4 * (N : ℝ)) +
          (R : ℝ) * T * (gmEnergy t * T)) +
        ((R : ℝ) ^ 2 * (N : ℝ) * (gmEnergy t * T) +
          (R : ℝ) * T * ((R : ℝ) ^ 4 * (N : ℝ))) := by ring
    rw [hexp]
    have h1 := hsqrt_add
      ((R : ℝ) ^ 2 * (N : ℝ) * ((R : ℝ) ^ 4 * (N : ℝ)) + (R : ℝ) * T * (gmEnergy t * T))
      ((R : ℝ) ^ 2 * (N : ℝ) * (gmEnergy t * T) + (R : ℝ) * T * ((R : ℝ) ^ 4 * (N : ℝ)))
      (by positivity) (by positivity)
    have h2 := hsqrt_add ((R : ℝ) ^ 2 * (N : ℝ) * ((R : ℝ) ^ 4 * (N : ℝ)))
      ((R : ℝ) * T * (gmEnergy t * T)) (by positivity) (by positivity)
    have h3 := hsqrt_add ((R : ℝ) ^ 2 * (N : ℝ) * (gmEnergy t * T))
      ((R : ℝ) * T * ((R : ℝ) ^ 4 * (N : ℝ))) (by positivity) (by positivity)
    have hsum4_terms :
        Real.sqrt (((R : ℝ) ^ 2 * (N : ℝ) * ((R : ℝ) ^ 4 * (N : ℝ)) +
            (R : ℝ) * T * (gmEnergy t * T)) +
          ((R : ℝ) ^ 2 * (N : ℝ) * (gmEnergy t * T) +
            (R : ℝ) * T * ((R : ℝ) ^ 4 * (N : ℝ)))) ≤
        (1 + Real.sqrt 3) * ((R : ℝ) ^ 3 * (N : ℝ)) +
          (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) +
          2 * (Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) := by
      linarith only [h1, h2, h3, ht1, ht2, ht3, ht4]
    have hx1 : (1 + Real.sqrt 3) * ((R : ℝ) ^ 3 * (N : ℝ)) ≤
        (2 + Real.sqrt 3) * ((R : ℝ) ^ 3 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hx2 : 1 * ((R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ)) ≤
        (2 + Real.sqrt 3) * ((R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg 3]) (by positivity)
    have hx3 : 2 * (Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) ≤
        (2 + Real.sqrt 3) * (Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg 3]) (by positivity)
    have hsum_x :
        (1 + Real.sqrt 3) * ((R : ℝ) ^ 3 * (N : ℝ)) +
          (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) +
          2 * (Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) ≤
        (2 + Real.sqrt 3) * X := by
      have hXeq : (2 + Real.sqrt 3) * X =
          (2 + Real.sqrt 3) * ((R : ℝ) ^ 3 * (N : ℝ)) +
          (2 + Real.sqrt 3) * ((R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ)) +
          (2 + Real.sqrt 3) * (Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) := by
        dsimp [X]; ring
      linarith only [hx1, hx2, hx3, hXeq]
    exact hsum4_terms.trans hsum_x
  have hAB_le : A * B ≤ C_med * T ^ (4 * ε) * X := by
    dsimp [A, B, U2, U4]
    rw [← Real.sqrt_mul hU2_pos.le]
    have hrearr :
        K₂ * T ^ (3 * ε) * ((R : ℝ) ^ 2 * (N : ℝ) + (R : ℝ) * T) *
          (K₄ * T ^ (4 * ε) * ((R : ℝ) ^ 4 * (N : ℝ) + gmEnergy t * T)) =
        (K₂ * K₄) * (T ^ (3 * ε) * T ^ (4 * ε)) *
          (((R : ℝ) ^ 2 * (N : ℝ) + (R : ℝ) * T) * ((R : ℝ) ^ 4 * (N : ℝ) + gmEnergy t * T)) := by
      ring
    rw [hrearr, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    calc Real.sqrt (K₂ * K₄) * Real.sqrt (T ^ (3 * ε) * T ^ (4 * ε)) *
            Real.sqrt (((R : ℝ) ^ 2 * (N : ℝ) + (R : ℝ) * T) *
              ((R : ℝ) ^ 4 * (N : ℝ) + gmEnergy t * T))
        ≤ Real.sqrt (K₂ * K₄) * T ^ (4 * ε) * ((2 + Real.sqrt 3) * X) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_T_pow (Real.sqrt_nonneg _))
            hprod_sqrt (Real.sqrt_nonneg _) (by positivity)
      _ = C_med * T ^ (4 * ε) * X := by dsimp [C_med]; ring
  exact hred.trans (hcs_sum.trans hAB_le)

/-!
Section 6: Final assembly of `energy_bound`
-/

theorem energy_bound :
    ∀ η : ℝ, 0 < η → η ≤ (1 : ℝ) / 100 → ∃ C : ℝ, 0 < C ∧
      ∀ (N R : ℕ) (T σ : ℝ) (b : ℕ → ℂ) (t : Fin R → ℝ),
        2 ≤ N → 2 ≤ T → T ^ ((3 : ℝ) / 4) ≤ (N : ℝ) → (N : ℝ) ≤ T →
        (7 : ℝ) / 10 ≤ σ → σ ≤ (4 : ℝ) / 5 →
        (∀ n ∈ Finset.Icc (N + 1) (2 * N), ‖b n‖ ≤ 1) →
        InIcc T t → IsSep 1 t →
        (∀ i : Fin R, (N : ℝ) ^ σ ≤ ‖posDirPoly N b (t i)‖) →
        gmEnergy t ≤ C * T ^ (10 * η) *
          ((R : ℝ) * (N : ℝ) ^ (4 - 4 * σ) +
            (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ) +
            (R : ℝ) ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) := by
  intro η hη _hη_le
  obtain ⟨C_med, hC_med_pos, hmed⟩ := en_medium_gcd_bound hη
  let C_e : ℝ := 3 * Real.sqrt 2 * Real.exp (33 / 4)
  let C_sm : ℝ := 34 * Real.exp (7 / 2) * Real.sqrt 24 /
      ((1 - Real.exp (-(1 / 8))) * (1 - Real.exp (-1)))
  have hden1 : 0 < 1 - Real.exp (-(1 / 8)) := by
    have : Real.exp (-(1 / 8)) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hden2 : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hC_e_pos : 0 < C_e := by positivity
  have hC_sm_pos : 0 < C_sm := by positivity
  let K : ℝ := C_e * (C_sm + C_med + 1)
  have hK_pos : 0 < K := by positivity
  let C_final : ℝ := max (K ^ 2) (2 * K)
  have hC_final_pos : 0 < C_final := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_final, hC_final_pos, ?_⟩
  intro N R T σ b t hN hT hTN hNT _hσ1 _hσ2 hb hI hS hlarge
  -- Handle `R = 0` separately
  by_cases hR0 : R = 0
  · subst hR0
    have hE0 : gmEnergy t = 0 := by
      dsimp [gmEnergy]
      have hemp : (Finset.univ : Finset (Fin 0 × Fin 0 × Fin 0 × Fin 0)) = ∅ := rfl
      simp [hemp]
    rw [hE0]
    positivity
  have hR : 1 ≤ R := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hT_pos : 0 < T := by linarith
  -- Choose threshold `D = ⌊N² / T⌋`
  let D : ℕ := Nat.floor ((N : ℝ) ^ 2 / T)
  have hN2_div_T_ge1 : 1 ≤ (N : ℝ) ^ 2 / T := by
    rw [one_le_div hT_pos]
    have h1 : (T ^ ((3 : ℝ) / 4)) ^ 2 ≤ (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hT_pos.le _) hTN 2
    have h2 : (T ^ ((3 : ℝ) / 4)) ^ 2 = T ^ ((3 : ℝ) / 2) := by
      rw [sq, ← Real.rpow_add hT_pos]; congr 1; ring
    have h3 : T ≤ T ^ ((3 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T)
        (by norm_num : (1 : ℝ) ≤ 3 / 2)
    linarith
  have hD1 : 1 ≤ D := Nat.le_floor hN2_div_T_ge1
  have hD_le_real : (D : ℝ) ≤ (N : ℝ) ^ 2 / T := Nat.floor_le (by positivity)
  have hDN : D ≤ N := by
    have h1 : (D : ℝ) ≤ (N : ℝ) := by
      have hdiv : (N : ℝ) ^ 2 / T ≤ (N : ℝ) := by
        rw [div_le_iff₀ hT_pos]
        have := mul_le_mul_of_nonneg_left hNT hN_pos.le
        linarith [sq (N : ℝ)]
      linarith
    exact_mod_cast h1
  have hD_lb : (N : ℝ) ^ 2 / (2 * T) ≤ (D : ℝ) := by
    have hlt : (N : ℝ) ^ 2 / T < (D : ℝ) + 1 := Nat.lt_floor_add_one _
    have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have h1 : (N : ℝ) ^ 2 / T ≤ 2 * (D : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity : 0 < 2 * T)]
    have h2 := (div_le_iff₀ hT_pos).mp h1
    linarith
  -- Partition `S ×ˢ S` into small, medium, and large gcd pieces
  let S := Finset.Icc (N + 1) (2 * N)
  let A1 := (S ×ˢ S).filter (fun p => Nat.gcd p.1 p.2 ≤ D)
  let A2 := (S ×ˢ S).filter (fun p => D < Nat.gcd p.1 p.2 ∧ Nat.gcd p.1 p.2 ≤ N)
  let A3 := (S ×ˢ S).filter (fun p => N < Nat.gcd p.1 p.2)
  have hpart_S :
      Finset.sum S (fun n₁ => Finset.sum S (fun n₂ => ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ ^ 3)) =
      Finset.sum A1 (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3) +
      Finset.sum A2 (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3) +
      Finset.sum A3 (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3) := by
    rw [← Finset.sum_product']
    have hdisj12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2.1
      omega
    have hdisj123 : Disjoint (A1 ∪ A2) A3 := by
      rw [Finset.disjoint_left]
      intro p hp12 hp3
      have h3 := (Finset.mem_filter.mp hp3).2
      rcases Finset.mem_union.mp hp12 with hp1 | hp2
      · have h1 := (Finset.mem_filter.mp hp1).2; omega
      · have h2 := (Finset.mem_filter.mp hp2).2.2; omega
    have hunion : S ×ˢ S = (A1 ∪ A2) ∪ A3 := by
      ext p
      simp only [Finset.mem_union, A1, A2, A3, Finset.mem_filter]
      constructor
      · intro hp
        by_cases h1 : Nat.gcd p.1 p.2 ≤ D
        · exact Or.inl (Or.inl ⟨hp, h1⟩)
        · by_cases h2 : Nat.gcd p.1 p.2 ≤ N
          · exact Or.inl (Or.inr ⟨hp, by omega, h2⟩)
          · exact Or.inr ⟨hp, by omega⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    rw [hunion, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
  -- Piece 3 bound: `gcd > N` forces `p.1 = p.2`
  have hpiece3 : Finset.sum A3 (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3) ≤
      (N : ℝ) * (R : ℝ) ^ 3 := by
    let Diag := S.image (fun n => (n, n))
    have hsub3 : A3 ⊆ Diag := by
      intro p hp
      have hprod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hp1 := Finset.mem_Icc.mp hprod.1
      have hp2 := Finset.mem_Icc.mp hprod.2
      have hgcd := (Finset.mem_filter.mp hp).2
      set g := Nat.gcd p.1 p.2
      have hg1 : g ∣ p.1 := Nat.gcd_dvd_left p.1 p.2
      have hg2 : g ∣ p.2 := Nat.gcd_dvd_right p.1 p.2
      rcases hg1 with ⟨k₁, hk₁⟩
      rcases hg2 with ⟨k₂, hk₂⟩
      have hk1_eq : k₁ = 1 := by
        have : k₁ ≠ 0 := by intro h0; rw [h0, mul_zero] at hk₁; omega
        have : k₁ < 2 := by nlinarith
        omega
      have hk2_eq : k₂ = 1 := by
        have : k₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hk₂; omega
        have : k₂ < 2 := by nlinarith
        omega
      have heq : p.1 = p.2 := by rw [hk₁, hk₂, hk1_eq, hk2_eq]
      exact Finset.mem_image.mpr ⟨p.1, hprod.1, Prod.ext rfl heq⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3)
      hsub3 (fun _ _ _ => pow_nonneg (norm_nonneg _) 3)
    have hinj : Function.Injective (fun n : ℕ => (n, n)) := fun a b h => (Prod.mk.inj h).1
    rw [Finset.sum_image (fun a _ b _ h => hinj h)] at hle
    have hdiag_val : Finset.sum S (fun n => ‖gmR t ((n : ℝ) / (n : ℝ))‖ ^ 3) =
        (N : ℝ) * (R : ℝ) ^ 3 := by
      have hterm : ∀ n ∈ S, ‖gmR t ((n : ℝ) / (n : ℝ))‖ ^ 3 = (R : ℝ) ^ 3 := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
        rw [div_self hn_pos.ne']
        have hgmR1 : gmR t 1 = (R : ℂ) := by
          dsimp [gmR]
          simp [abs_one, Real.log_one]
        rw [hgmR1, Complex.norm_natCast]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hScard : S.card = N := by dsimp [S]; rw [Nat.card_Icc]; omega
      rw [hScard]
    exact hle.trans_eq hdiag_val
  -- Combine Pieces 1, 2, 3
  have hpiece1 := en_small_gcd_bound hN hR hT hD_le_real hI hS
  have hpiece2 := hmed N R D T t hN hR hT hTN hNT hD1 hDN hD_lb hI hS
  have hstep1 := en_energy_le_discrete_third hN hb hS hlarge
  have hT4_ge1 : (1 : ℝ) ≤ T ^ (4 * η) := Real.one_le_rpow (by linarith) (by linarith)
  set X : ℝ := (R : ℝ) ^ 3 * (N : ℝ) +
    (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) +
    Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t)
  have hX_nonneg : 0 ≤ X := by positivity
  have hsum_total :
      Finset.sum S (fun n₁ => Finset.sum S (fun n₂ => ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ ^ 3)) ≤
      (C_sm + C_med + 1) * T ^ (4 * η) * X := by
    rw [hpart_S]
    have h1 : Finset.sum A1 (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3) ≤
        C_sm * T ^ (4 * η) * X := by
      have hX1 : (N : ℝ) ^ 2 * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t) ≤ X := by
        dsimp [X]
        have : 0 ≤ (R : ℝ) ^ 3 * (N : ℝ) + (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) := by
          positivity
        linarith
      calc Finset.sum A1 (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3)
          ≤ C_sm * (N : ℝ) ^ 2 * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t) := hpiece1
        _ = C_sm * ((N : ℝ) ^ 2 * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := by ring
        _ ≤ C_sm * (T ^ (4 * η) * X) := by
            apply mul_le_mul_of_nonneg_left _ hC_sm_pos.le
            calc (N : ℝ) ^ 2 * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)
                = 1 * ((N : ℝ) ^ 2 * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) := (one_mul _).symm
              _ ≤ T ^ (4 * η) * X := mul_le_mul hT4_ge1 hX1 (by positivity) (by positivity)
        _ = C_sm * T ^ (4 * η) * X := by ring
    have h3 : Finset.sum A3 (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3) ≤
        1 * T ^ (4 * η) * X := by
      have hX3 : (N : ℝ) * (R : ℝ) ^ 3 ≤ X := by
        dsimp [X]
        have : 0 ≤ (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) +
            Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t) := by positivity
        linarith
      calc Finset.sum A3 (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3)
          ≤ (N : ℝ) * (R : ℝ) ^ 3 := hpiece3
        _ = 1 * ((N : ℝ) * (R : ℝ) ^ 3) := (one_mul _).symm
        _ ≤ T ^ (4 * η) * X := mul_le_mul hT4_ge1 hX3 (by positivity) (by positivity)
        _ = 1 * T ^ (4 * η) * X := by ring
    linarith
  -- Divide by `N ^ (2 * σ)` and rearrange `E ≤ B + A * √E ⇒ E ≤ 2 * B + A²`
  have hN2σ_pos : 0 < (N : ℝ) ^ (2 * σ) := Real.rpow_pos_of_pos hN_pos _
  have hE_le : gmEnergy t ≤ K * T ^ (4 * η) * (X / (N : ℝ) ^ (2 * σ)) := by
    have h1 : (N : ℝ) ^ (2 * σ) * gmEnergy t ≤ K * T ^ (4 * η) * X := by
      calc (N : ℝ) ^ (2 * σ) * gmEnergy t
          ≤ C_e * Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
              ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ ^ 3)) := hstep1
        _ ≤ C_e * ((C_sm + C_med + 1) * T ^ (4 * η) * X) :=
            mul_le_mul_of_nonneg_left hsum_total hC_e_pos.le
        _ = K * T ^ (4 * η) * X := by dsimp [K]; ring
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hN2σ_pos).mpr (by linarith only [h1])
  have hN1_div : (N : ℝ) / (N : ℝ) ^ (2 * σ) = (N : ℝ) ^ (1 - 2 * σ) := by
    rw [Real.rpow_sub hN_pos, Real.rpow_one]
  have hN2_div : (N : ℝ) ^ 2 / (N : ℝ) ^ (2 * σ) = (N : ℝ) ^ (2 - 2 * σ) := by
    have hsq : (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (N : ℝ) 2).symm
    rw [hsq, ← Real.rpow_sub hN_pos]
  set A_q : ℝ := K * T ^ (4 * η) * Real.sqrt (R : ℝ) * (N : ℝ) ^ (2 - 2 * σ)
  set B_q : ℝ := K * T ^ (4 * η) *
      ((R : ℝ) ^ 3 * (N : ℝ) ^ (1 - 2 * σ) +
        (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ))
  have hE_quad : gmEnergy t ≤ B_q + A_q * Real.sqrt (gmEnergy t) := by
    have hdecomp : K * T ^ (4 * η) * (X / (N : ℝ) ^ (2 * σ)) =
        B_q + A_q * Real.sqrt (gmEnergy t) := by
      dsimp [X, A_q, B_q]
      have hdiv_add :
          ((R : ℝ) ^ 3 * (N : ℝ) +
            (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) +
            Real.sqrt (R : ℝ) * (N : ℝ) ^ 2 * Real.sqrt (gmEnergy t)) / (N : ℝ) ^ (2 * σ) =
          (R : ℝ) ^ 3 * ((N : ℝ) / (N : ℝ) ^ (2 * σ)) +
            (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * ((N : ℝ) / (N : ℝ) ^ (2 * σ)) +
            Real.sqrt (R : ℝ) * ((N : ℝ) ^ 2 / (N : ℝ) ^ (2 * σ)) * Real.sqrt (gmEnergy t) := by
        ring
      rw [hdiv_add, hN1_div, hN2_div]
      ring
    rwa [← hdecomp]
  have hE_rearr : gmEnergy t ≤ 2 * B_q + A_q ^ 2 := by
    have hamgm : A_q * Real.sqrt (gmEnergy t) ≤ A_q ^ 2 / 2 + gmEnergy t / 2 := by
      have hsq : 0 ≤ (A_q - Real.sqrt (gmEnergy t)) ^ 2 := sq_nonneg _
      have hr : Real.sqrt (gmEnergy t) ^ 2 = gmEnergy t := Real.sq_sqrt (gmEnergy_nonneg t)
      have hexp : (A_q - Real.sqrt (gmEnergy t)) ^ 2 =
          A_q ^ 2 - 2 * (A_q * Real.sqrt (gmEnergy t)) + Real.sqrt (gmEnergy t) ^ 2 := by ring
      linarith only [hsq, hr, hexp]
    linarith only [hE_quad, hamgm]
  have hAq_sq : A_q ^ 2 = K ^ 2 * T ^ (8 * η) * ((R : ℝ) * (N : ℝ) ^ (4 - 4 * σ)) := by
    dsimp [A_q]
    have hT8 : (T ^ (4 * η)) ^ 2 = T ^ (8 * η) := by
      rw [sq, ← Real.rpow_add hT_pos]; congr 1; ring
    have hN4 : ((N : ℝ) ^ (2 - 2 * σ)) ^ 2 = (N : ℝ) ^ (4 - 4 * σ) := by
      rw [sq, ← Real.rpow_add hN_pos]; congr 1; ring
    have hR_sq : Real.sqrt (R : ℝ) ^ 2 = (R : ℝ) := Real.sq_sqrt (Nat.cast_nonneg R)
    calc (K * T ^ (4 * η) * Real.sqrt (R : ℝ) * (N : ℝ) ^ (2 - 2 * σ)) ^ 2
        = K ^ 2 * (T ^ (4 * η)) ^ 2 * (Real.sqrt (R : ℝ) ^ 2 * ((N : ℝ) ^ (2 - 2 * σ)) ^ 2) := by
          ring
      _ = K ^ 2 * T ^ (8 * η) * ((R : ℝ) * (N : ℝ) ^ (4 - 4 * σ)) := by rw [hT8, hR_sq, hN4]
  have hT4_le10 : T ^ (4 * η) ≤ T ^ (10 * η) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hT8_le10 : T ^ (8 * η) ≤ T ^ (10 * η) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h1 : A_q ^ 2 ≤ C_final * T ^ (10 * η) * ((R : ℝ) * (N : ℝ) ^ (4 - 4 * σ)) := by
    rw [hAq_sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) hT8_le10 (by positivity) hC_final_pos.le)
      (by positivity)
  have h2 : 2 * B_q ≤ C_final * T ^ (10 * η) *
      ((R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ) +
        (R : ℝ) ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) := by
    dsimp [B_q]
    have hcomm :
        2 * (K * T ^ (4 * η) *
          ((R : ℝ) ^ 3 * (N : ℝ) ^ (1 - 2 * σ) +
            (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ))) =
        (2 * K * T ^ (4 * η)) *
          ((R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ) +
            (R : ℝ) ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) := by ring
    rw [hcomm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) hT4_le10 (by positivity) hC_final_pos.le)
      (by positivity)
  have hdist :
      C_final * T ^ (10 * η) * ((R : ℝ) * (N : ℝ) ^ (4 - 4 * σ)) +
      C_final * T ^ (10 * η) *
        ((R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ) +
          (R : ℝ) ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) =
      C_final * T ^ (10 * η) *
        ((R : ℝ) * (N : ℝ) ^ (4 - 4 * σ) +
          (R : ℝ) ^ ((21 : ℝ) / 8) * T ^ ((1 : ℝ) / 4) * (N : ℝ) ^ (1 - 2 * σ) +
          (R : ℝ) ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) := by ring
  linarith only [hE_rearr, h1, h2, hdist]


end
end GMProof
