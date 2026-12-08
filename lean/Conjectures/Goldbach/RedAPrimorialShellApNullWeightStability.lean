import Mathlib

private lemma majorArc_measurable_and_volume (N Q : ℕ) (hN : 1 ≤ N) :
    let Sset : Set ℝ := {t : ℝ | ∃ q a : ℕ,
      1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a : ℝ) / q| ≤ 1 * (Q : ℝ) / ((q : ℝ) * N)}
    MeasurableSet Sset ∧
    MeasureTheory.volume Sset ≤ ENNReal.ofReal (4 * (Q : ℝ) ^ 2 / (N : ℝ)) := by
  intro Sset
  let r : ℕ → ℝ := fun q => (Q : ℝ) / ((q : ℝ) * (N : ℝ))
  let I : ℕ → ℕ → Set ℝ := fun q a => Set.Icc ((a : ℝ) / q - r q) ((a : ℝ) / q + r q)
  have hSset_eq :
      Sset = ⋃ q ∈ Finset.Icc 1 Q,
        ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), I q a := by
    ext t
    simp only [Sset, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_range, I, Set.mem_Icc, r, one_mul]
    constructor
    · rintro ⟨q, a, hq1, hqQ, haq, hcop, habs⟩
      refine ⟨q, ⟨hq1, hqQ⟩, a, ⟨Nat.lt_succ_of_le haq, hcop⟩, ?_⟩
      rw [abs_sub_le_iff] at habs
      constructor <;> linarith
    · rintro ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, hlo, hhi⟩
      refine ⟨q, a, hq1, hqQ, Nat.lt_succ_iff.mp haq, hcop, ?_⟩
      rw [abs_sub_le_iff]
      constructor <;> linarith
  have hmeas : MeasurableSet Sset := by
    rw [hSset_eq]
    exact Finset.measurableSet_biUnion _ fun q _ =>
      Finset.measurableSet_biUnion _ fun a _ => measurableSet_Icc
  refine ⟨hmeas, ?_⟩
  rw [hSset_eq]
  have hvol_le :
      MeasureTheory.volume
        (⋃ q ∈ Finset.Icc 1 Q,
          ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), I q a) ≤
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          ENNReal.ofReal (2 * r q) := by
    calc MeasureTheory.volume
          (⋃ q ∈ Finset.Icc 1 Q,
            ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), I q a)
        ≤ ∑ q ∈ Finset.Icc 1 Q,
            MeasureTheory.volume
              (⋃ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), I q a) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Q,
            ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
              MeasureTheory.volume (I q a) :=
          Finset.sum_le_sum fun q _ => MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ q ∈ Finset.Icc 1 Q,
            ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
              ENNReal.ofReal (2 * r q) := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
          simp only [I, Real.volume_Icc]
          congr 1
          ring
  have hr_nn : ∀ q : ℕ, 0 ≤ 2 * r q := fun q => by
    dsimp only [r]
    positivity
  have hsum_ofReal :
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          ENNReal.ofReal (2 * r q)) =
      ENNReal.ofReal
        (∑ q ∈ Finset.Icc 1 Q,
          ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
            2 * r q) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro a _
      exact hr_nn q
    · intro q _
      exact Finset.sum_nonneg fun a _ => hr_nn q
  have hreal_le :
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), 2 * r q) ≤
      4 * (Q : ℝ) ^ 2 / (N : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hinner : ∀ q ∈ Finset.Icc 1 Q,
        (∑ _a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), 2 * r q) ≤
        4 * (Q : ℝ) / (N : ℝ) := by
      intro q hq
      rw [Finset.mem_Icc] at hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hcard_nat : ((Finset.range (q + 1)).filter (fun a => a.Coprime q)).card ≤ 2 * q := by
        calc ((Finset.range (q + 1)).filter (fun a => a.Coprime q)).card
            ≤ (Finset.range (q + 1)).card := Finset.card_filter_le _ _
          _ = q + 1 := Finset.card_range _
          _ ≤ 2 * q := by omega
      have hcard_r :
          (((Finset.range (q + 1)).filter (fun a => a.Coprime q)).card : ℝ) ≤ 2 * (q : ℝ) := by
        exact_mod_cast hcard_nat
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (((Finset.range (q + 1)).filter (fun a => a.Coprime q)).card : ℝ) * (2 * r q)
          ≤ (2 * (q : ℝ)) * (2 * r q) := mul_le_mul_of_nonneg_right hcard_r (hr_nn q)
        _ = 4 * (Q : ℝ) / (N : ℝ) := by
            dsimp only [r]
            field_simp [hq_pos.ne', hN_pos.ne']
            ring
    calc (∑ q ∈ Finset.Icc 1 Q,
            ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), 2 * r q)
        ≤ ∑ _q ∈ Finset.Icc 1 Q, (4 * (Q : ℝ) / (N : ℝ)) := Finset.sum_le_sum hinner
      _ = ((Finset.Icc 1 Q).card : ℝ) * (4 * (Q : ℝ) / (N : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Q : ℝ) * (4 * (Q : ℝ) / (N : ℝ)) := by
          have hc : (Finset.Icc 1 Q).card = Q := by rw [Nat.card_Icc]; omega
          rw [hc]
      _ = 4 * (Q : ℝ) ^ 2 / (N : ℝ) := by ring
  calc MeasureTheory.volume
        (⋃ q ∈ Finset.Icc 1 Q,
          ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), I q a)
      ≤ ENNReal.ofReal
          (∑ q ∈ Finset.Icc 1 Q,
            ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), 2 * r q) := by
        rw [← hsum_ofReal]
        exact hvol_le
    _ ≤ ENNReal.ofReal (4 * (Q : ℝ) ^ 2 / (N : ℝ)) := ENNReal.ofReal_le_ofReal hreal_le

private lemma log_pow_five_le_rpow {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 5 ≤ (100 : ℝ) ^ 5 * x ^ (2 / 35 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hpow_pos : 0 < x ^ (2 / 175 : ℝ) := Real.rpow_pos_of_pos hx_pos _
  have h1 : Real.log (x ^ (2 / 175 : ℝ)) ≤ x ^ (2 / 175 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hx_pos] at h1
  have h2 : Real.log x ≤ 100 * x ^ (2 / 175 : ℝ) := by linarith
  calc (Real.log x) ^ 5
      ≤ (100 * x ^ (2 / 175 : ℝ)) ^ 5 := pow_le_pow_left₀ hlog_nn h2 5
    _ = (100 : ℝ) ^ 5 * (x ^ (2 / 175 : ℝ)) ^ 5 := by ring
    _ = (100 : ℝ) ^ 5 * x ^ (2 / 35 : ℝ) := by
        rw [← Real.rpow_natCast (x ^ (2 / 175 : ℝ)) 5, ← Real.rpow_mul hx_pos.le]
        norm_num

theorem Conjectures.Goldbach.RedAPrimorialShellApNullWeightStability :
(by
  classical
  exact
    let w := fun k : ℕ => if k.Prime then Real.log k else 0
    let e := fun x : ℝ => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
    let S := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.range (n+1), (w k : ℂ) * e (k*t)
    let A := fun (n Q : ℕ) (r : ℕ → ℕ → ℝ) => {t : ℝ | ∃ q a : ℕ,
      1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a:ℝ)/q| ≤ r q a * Q / ((q:ℝ)*n)}

    let F := fun (N : ℕ) (Z : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (N+1), (Z k : ℂ) * e (k*t)
    ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let Q₀ := (Nat.log 2 (N+2))^2
      let Q₁ := ⌊(N : ℝ)^(1/14 : ℝ)⌋₊
      let shell := A N Q₁ (fun _ _ => 1) \ A N Q₀ (fun _ _ => 1)
      ∀ Z : ℕ → ℝ, (∀ k, 0 ≤ Z k ∧ Z k ≤ 3*w k) →
        (∀ t : ℝ, ‖S N t - F N Z t‖ ≤ C*(N : ℝ)^(11/20 : ℝ)*(Real.log N)^4) →
        ‖intervalIntegral (shell.indicator (fun t => (S N t ^ 2 - F N Z t ^ 2) * e (-(N : ℝ)*t)))
          (0 : ℝ) 1 MeasureTheory.volume‖ ≤ K*(N : ℝ)^(3/4 : ℝ)) := by
  intro w e S A F C hC
  refine ⟨32 * (100 : ℝ) ^ 5 * C, by positivity, 2, ?_⟩
  intro N hN Q₀ Q₁ shell Z hZ hdiff
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := by
    intro k
    dsimp only [w]
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  have hw_le : ∀ k ∈ Finset.range (N + 1), w k ≤ Real.log (N : ℝ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    dsimp only [w]
    split_ifs with hp
    · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast Nat.lt_succ_iff.mp hk)
    · exact hlogN_nn
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x => by
    dsimp only [e]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)
  have hS_le : ∀ t : ℝ, ‖S N t‖ ≤ ((N + 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
    intro t
    dsimp only [S]
    calc ‖∑ k ∈ Finset.range (N + 1), (w k : ℂ) * e ((k : ℝ) * t)‖
        ≤ ∑ k ∈ Finset.range (N + 1), ‖(w k : ℂ) * e ((k : ℝ) * t)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (N + 1), w k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn k), he_norm, mul_one]
      _ ≤ ∑ _k ∈ Finset.range (N + 1), Real.log (N : ℝ) := Finset.sum_le_sum hw_le
      _ = ((N + 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hF_le : ∀ t : ℝ, ‖F N Z t‖ ≤ 3 * ((N + 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
    intro t
    dsimp only [F]
    calc ‖∑ k ∈ Finset.range (N + 1), (Z k : ℂ) * e ((k : ℝ) * t)‖
        ≤ ∑ k ∈ Finset.range (N + 1), ‖(Z k : ℂ) * e ((k : ℝ) * t)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (N + 1), Z k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hZ k).1, he_norm, mul_one]
      _ ≤ ∑ k ∈ Finset.range (N + 1), (3 * Real.log (N : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h1 := (hZ k).2
          have h2 := hw_le k hk
          linarith
      _ = 3 * ((N + 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show N + 1 ≤ 2 * N by omega)
  have hSF_sum : ∀ t : ℝ, ‖S N t + F N Z t‖ ≤ 8 * (N : ℝ) * Real.log (N : ℝ) := by
    intro t
    calc ‖S N t + F N Z t‖
        ≤ ‖S N t‖ + ‖F N Z t‖ := norm_add_le _ _
      _ ≤ ((N + 1 : ℕ) : ℝ) * Real.log (N : ℝ) + 3 * ((N + 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
          exact add_le_add (hS_le t) (hF_le t)
      _ = 4 * ((N + 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by ring
      _ ≤ 4 * (2 * (N : ℝ)) * Real.log (N : ℝ) := by
          have := mul_le_mul_of_nonneg_right hN1_le hlogN_nn
          linarith
      _ = 8 * (N : ℝ) * Real.log (N : ℝ) := by ring
  let M : ℝ := 8 * C * (N : ℝ) * (N : ℝ) ^ (11 / 20 : ℝ) * (Real.log (N : ℝ)) ^ 5
  have hg_le : ∀ t : ℝ, ‖(S N t ^ 2 - F N Z t ^ 2) * e (-(N : ℝ) * t)‖ ≤ M := by
    intro t
    have hfac : S N t ^ 2 - F N Z t ^ 2 = (S N t - F N Z t) * (S N t + F N Z t) := by ring
    rw [hfac, norm_mul, norm_mul, he_norm, mul_one]
    calc ‖S N t - F N Z t‖ * ‖S N t + F N Z t‖
        ≤ (C * (N : ℝ) ^ (11 / 20 : ℝ) * (Real.log (N : ℝ)) ^ 4) *
            (8 * (N : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul (hdiff t) (hSF_sum t) (norm_nonneg _) (by positivity)
      _ = M := by
          dsimp only [M]
          ring
  have hA1 := majorArc_measurable_and_volume N Q₁ hN1
  have hA0 := majorArc_measurable_and_volume N Q₀ hN1
  have hshell_meas : MeasurableSet shell := hA1.1.diff hA0.1
  have hQ1_le : (Q₁ : ℝ) ≤ (N : ℝ) ^ (1 / 14 : ℝ) := by
    dsimp only [Q₁]
    exact Nat.floor_le (by positivity)
  have hQ1_sq : (Q₁ : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 7 : ℝ) := by
    calc (Q₁ : ℝ) ^ 2
        ≤ ((N : ℝ) ^ (1 / 14 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ1_le 2
      _ = (N : ℝ) ^ (1 / 7 : ℝ) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 14 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
          norm_num
  have hvol_shell :
      MeasureTheory.volume (Set.Ioc (0 : ℝ) 1 ∩ shell) ≤
      ENNReal.ofReal (4 * (N : ℝ) ^ (1 / 7 : ℝ) / (N : ℝ)) := by
    calc MeasureTheory.volume (Set.Ioc (0 : ℝ) 1 ∩ shell)
        ≤ MeasureTheory.volume (A N Q₁ (fun _ _ => 1)) :=
          MeasureTheory.measure_mono (Set.inter_subset_right.trans Set.sdiff_subset)
      _ ≤ ENNReal.ofReal (4 * (Q₁ : ℝ) ^ 2 / (N : ℝ)) := hA1.2
      _ ≤ ENNReal.ofReal (4 * (N : ℝ) ^ (1 / 7 : ℝ) / (N : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
  have hvol_lt_top : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1 ∩ shell) < ⊤ :=
    lt_of_le_of_lt hvol_shell ENNReal.ofReal_lt_top
  have hvol_real :
      MeasureTheory.volume.real (Set.Ioc (0 : ℝ) 1 ∩ shell) ≤
      4 * (N : ℝ) ^ (1 / 7 : ℝ) / (N : ℝ) := by
    rw [MeasureTheory.measureReal_def]
    calc (MeasureTheory.volume (Set.Ioc (0 : ℝ) 1 ∩ shell)).toReal
        ≤ (ENNReal.ofReal (4 * (N : ℝ) ^ (1 / 7 : ℝ) / (N : ℝ))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_shell
      _ = 4 * (N : ℝ) ^ (1 / 7 : ℝ) / (N : ℝ) := ENNReal.toReal_ofReal (by positivity)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.setIntegral_indicator hshell_meas]
  have hint_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae hvol_lt_top
    (Filter.Eventually.of_forall hg_le)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  calc ‖∫ t in Set.Ioc (0 : ℝ) 1 ∩ shell, (S N t ^ 2 - F N Z t ^ 2) * e (-(N : ℝ) * t)‖
      ≤ M * MeasureTheory.volume.real (Set.Ioc (0 : ℝ) 1 ∩ shell) := hint_le
    _ ≤ M * (4 * (N : ℝ) ^ (1 / 7 : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hvol_real hM_nn
    _ = 32 * C * ((N : ℝ) ^ (11 / 20 : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * (Real.log (N : ℝ)) ^ 5 := by
        dsimp only [M]
        field_simp [hN_pos.ne']
        ring
    _ ≤ 32 * C * ((N : ℝ) ^ (11 / 20 : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) *
          ((100 : ℝ) ^ 5 * (N : ℝ) ^ (2 / 35 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (log_pow_five_le_rpow hN_ge1) (by positivity)
    _ = 32 * (100 : ℝ) ^ 5 * C *
          (((N : ℝ) ^ (11 / 20 : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * (N : ℝ) ^ (2 / 35 : ℝ)) := by
        ring
    _ = 32 * (100 : ℝ) ^ 5 * C * (N : ℝ) ^ (3 / 4 : ℝ) := by
        congr 1
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        norm_num
