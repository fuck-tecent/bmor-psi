import Mathlib
import Conjectures.Erdos.Ms19SmallPoints

private theorem preperiodic_lang_of_small_points : (by
  classical
  exact
  ∃ c B : ℕ × ℕ → ℕ, Computable c ∧ Computable B ∧
  ∀ d D : ℕ, 2 ≤ d → 1 ≤ D → 1 ≤ c (d,D) ∧ 1 ≤ B (d,D) ∧
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
  let C := Fin 2 × Fin (d+1) → K
  let lift : Option K → Fin 2 → K := fun x => Option.elim x ![1,0] (fun z => ![z,1])
  let proj := fun v : Fin 2 → K => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)
  let eval := fun (A : C) (v : Fin 2 → K) (i : Fin 2) =>
    ∑ j : Fin (d+1), A (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
  let good := fun A : C => ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (A (i,j)) *
      x ^ j.val * y ^ (d-j.val)) ≠ 0
  let act := fun (A : C) (x : Option K) => proj (eval A (lift x))
  let h := fun x : Option K => Height.logHeight (lift x) / (Module.finrank ℚ K : ℝ)
  let ht := fun A : C => Height.logHeight A / (Module.finrank ℚ K : ℝ)
  ∀ F : C, good F →
  let f := act F
  let H := 1 + sInf {r : ℝ | ∃ G : C, good G ∧ ht G = r ∧
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
    ∀ x : Option K, act G (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x)))}
  let a := H / (c (d,D) : ℝ)
  ∃ u : Option K → ℝ, (∀ x, Filter.Tendsto
    (fun n : ℕ => h (f^[n] x) / (d : ℝ)^n) Filter.atTop (nhds (u x))) ∧
  {x : Option K | (Set.range (fun n : ℕ => f^[n] x)).Finite}.encard ≤ (B (d,D) : ENat) ∧
  ∀ x : Option K, ¬ (Set.range (fun n : ℕ => f^[n] x)).Finite →
    a / (d : ℝ)^(B (d,D)) < u x) := by
  classical
  obtain ⟨c, B, hc, hB, hSP⟩ := Conjectures.Erdos.Ms19SmallPoints
  refine ⟨c, B, hc, hB, ?_⟩
  intro d D hd hD
  obtain ⟨hc1, hB1, hK⟩ := hSP d D hd hD
  refine ⟨hc1, hB1, ?_⟩
  intro K _ _ hKD C lift proj eval good act h ht F hF f H a
  obtain ⟨u, hu, hcard⟩ := hK K hKD F hF
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hu_nn : ∀ x : Option K, 0 ≤ u x := fun x =>
    ge_of_tendsto (hu x) (Filter.Eventually.of_forall fun n =>
      div_nonneg (div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg hd_pos.le n))
  have hu_step : ∀ x : Option K, u (f x) = (d : ℝ) * u x := by
    intro x
    have h1 : Filter.Tendsto (fun n : ℕ => h (f^[n] (f x)) / (d : ℝ) ^ n)
        Filter.atTop (nhds (u (f x))) := hu (f x)
    have h2 : Filter.Tendsto (fun n : ℕ => (d : ℝ) * (h (f^[n + 1] x) / (d : ℝ) ^ (n + 1)))
        Filter.atTop (nhds ((d : ℝ) * u x)) :=
      ((hu x).comp (Filter.tendsto_add_atTop_nat 1)).const_mul (d : ℝ)
    have heq : (fun n : ℕ => (d : ℝ) * (h (f^[n + 1] x) / (d : ℝ) ^ (n + 1))) =
        (fun n : ℕ => h (f^[n] (f x)) / (d : ℝ) ^ n) := by
      funext n
      rw [Function.iterate_succ_apply f n x, pow_succ', ← mul_div_assoc, mul_div_mul_left _ _ hd_pos.ne']
    rw [heq] at h2
    exact tendsto_nhds_unique h1 h2
  have hu_iter : ∀ (x : Option K) (k : ℕ), u (f^[k] x) = (d : ℝ) ^ k * u x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hu_step, ih, pow_succ', mul_assoc]
  have ha_pos : 0 < a := by
    have hsInf_nn : 0 ≤ sInf {r : ℝ | ∃ G : C, good G ∧ ht G = r ∧
        ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
        ∀ x : Option K, act G (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x)))} := by
      refine Real.sInf_nonneg ?_
      rintro r ⟨G, _, rfl, _⟩
      exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
    have hH_pos : 0 < H := by unfold H; linarith
    have hc_pos : (0 : ℝ) < (c (d, D) : ℝ) := by exact_mod_cast (by omega : 0 < c (d, D))
    exact div_pos hH_pos hc_pos
  refine ⟨u, hu, ?_, ?_⟩
  · refine (Set.encard_le_encard ?_).trans hcard
    intro x hx
    change u x ≤ a
    have hnotinj : ¬ Function.Injective (fun n : ℕ => f^[n] x) := fun hinj =>
      Set.infinite_range_of_injective hinj hx
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨m, n, heq, hne⟩ := hnotinj
    have hu0 : u x = 0 := by
      have hpow : (d : ℝ) ^ m * u x = (d : ℝ) ^ n * u x := by
        rw [← hu_iter x m, ← hu_iter x n, heq]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hlt' : (d : ℝ) ^ m < (d : ℝ) ^ n := pow_lt_pow_right₀ hd_gt1 hlt
        nlinarith
      · have hlt' : (d : ℝ) ^ n < (d : ℝ) ^ m := pow_lt_pow_right₀ hd_gt1 hlt
        nlinarith
    linarith
  · intro x hinf
    have hinj : Function.Injective (fun n : ℕ => f^[n] x) := by
      intro m n heq
      by_contra hne
      have hbound : ∃ N : ℕ, ∀ k : ℕ, ∃ j < N, f^[k] x = f^[j] x := by
        have hstep : ∀ a0 b0 : ℕ, a0 < b0 → f^[a0] x = f^[b0] x →
            ∀ k : ℕ, ∃ j < b0, f^[k] x = f^[j] x := by
          intro a0 b0 hlt hEq k
          induction k using Nat.strong_induction_on with
          | ind k ih =>
            by_cases hk : k < b0
            · exact ⟨k, hk, rfl⟩
            · have hk' : (k - b0) + a0 < k := by omega
              obtain ⟨j, hj, hjk⟩ := ih ((k - b0) + a0) hk'
              refine ⟨j, hj, ?_⟩
              have hsplit : k = (k - b0) + b0 := by omega
              rw [hsplit, Function.iterate_add_apply, ← hEq, ← Function.iterate_add_apply]
              exact hjk
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact ⟨n, hstep m n hlt heq⟩
        · exact ⟨m, hstep n m hlt heq.symm⟩
      obtain ⟨N, hN⟩ := hbound
      have hsub : Set.range (fun k : ℕ => f^[k] x) ⊆
          (((Finset.range N).image (fun j => f^[j] x) : Finset (Option K)) : Set (Option K)) := by
        rintro _ ⟨k, rfl⟩
        obtain ⟨j, hj, hjk⟩ := hN k
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨j, Finset.mem_range.mpr hj, hjk.symm⟩
      exact hinf (((Finset.range N).image (fun j => f^[j] x)).finite_toSet.subset hsub)
    by_contra hle
    push Not at hle
    let S : Finset (Option K) := (Finset.range (B (d, D) + 1)).image (fun k => f^[k] x)
    have hS_card : S.card = B (d, D) + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hS_sub : (S : Set (Option K)) ⊆ {y : Option K | u y ≤ a} := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨k, hk, rfl⟩ := hy
      have hkB : k ≤ B (d, D) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      change u (f^[k] x) ≤ a
      rw [hu_iter x k]
      have hpow_le : (d : ℝ) ^ k ≤ (d : ℝ) ^ (B (d, D)) := pow_le_pow_right₀ hd_gt1.le hkB
      have h1 : (d : ℝ) ^ k * u x ≤ (d : ℝ) ^ (B (d, D)) * (a / (d : ℝ) ^ (B (d, D))) :=
        mul_le_mul hpow_le hle (hu_nn x) (pow_nonneg hd_pos.le _)
      rwa [mul_div_cancel₀ _ (pow_pos hd_pos _).ne'] at h1
    have hcard_le : (S.card : ENat) ≤ (B (d, D) : ENat) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_le_encard hS_sub).trans hcard
    have hnat : S.card ≤ B (d, D) := Nat.cast_le.mp hcard_le
    omega

theorem Conjectures.Erdos.Ms19PreperiodicLang : (by
  classical
  exact
  ∃ c B : ℕ × ℕ → ℕ, Computable c ∧ Computable B ∧
  ∀ d D : ℕ, 2 ≤ d → 1 ≤ D → 1 ≤ c (d,D) ∧ 1 ≤ B (d,D) ∧
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
  let C := Fin 2 × Fin (d+1) → K
  let lift : Option K → Fin 2 → K := fun x => Option.elim x ![1,0] (fun z => ![z,1])
  let proj := fun v : Fin 2 → K => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)
  let eval := fun (A : C) (v : Fin 2 → K) (i : Fin 2) =>
    ∑ j : Fin (d+1), A (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
  let good := fun A : C => ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (A (i,j)) *
      x ^ j.val * y ^ (d-j.val)) ≠ 0
  let act := fun (A : C) (x : Option K) => proj (eval A (lift x))
  let h := fun x : Option K => Height.logHeight (lift x) / (Module.finrank ℚ K : ℝ)
  let ht := fun A : C => Height.logHeight A / (Module.finrank ℚ K : ℝ)
  ∀ F : C, good F →
  let f := act F
  let H := 1 + sInf {r : ℝ | ∃ G : C, good G ∧ ht G = r ∧
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
    ∀ x : Option K, act G (proj (M.mulVec (lift x))) = proj (M.mulVec (lift (f x)))}
  let a := H / (c (d,D) : ℝ)
  ∃ u : Option K → ℝ, (∀ x, Filter.Tendsto
    (fun n : ℕ => h (f^[n] x) / (d : ℝ)^n) Filter.atTop (nhds (u x))) ∧
  {x : Option K | (Set.range (fun n : ℕ => f^[n] x)).Finite}.encard ≤ (B (d,D) : ENat) ∧
  ∀ x : Option K, ¬ (Set.range (fun n : ℕ => f^[n] x)).Finite →
    a / (d : ℝ)^(B (d,D)) < u x) :=
  preperiodic_lang_of_small_points
