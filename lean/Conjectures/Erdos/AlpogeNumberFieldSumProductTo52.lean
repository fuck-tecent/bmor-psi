import Mathlib

private lemma iter_two_pow_pos (k m : ℕ) (hm : 0 < m) :
    0 < (fun y : ℕ => 2 ^ y)^[k] m := by
  cases k with
  | zero => exact hm
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact pow_pos (by norm_num) _

theorem Conjectures.Erdos.AlpogeNumberFieldSumProductTo52 : ((
  (∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      (letI : DecidableEq F := (Classical.decEq F);
       letI : Add (Finset F) := (Finset.add);
       letI : Mul (Finset F) := (Finset.mul);
       ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
         Finset.card A ≤ N → Finset.card B ≤ N → Finset.card C ≤ N →
         (fun y : ℕ => 2 ^ y)^[9] (10 ^ 9 * (n + 1) ^ 2 + d) ≤ N →
         (Finset.card A * Finset.card B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < Finset.card (A + B) ∨
           (Finset.card A * Finset.card C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < Finset.card (A * C))) ∧
    (∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      (letI : DecidableEq F := (Classical.decEq F);
       ∀ A : Finset F, A.Nonempty →
         (Finset.card A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
           (fun y : ℕ => 2 ^ y)^[9] (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) *
             max (Finset.card ((Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i) : ℝ)
                 (Finset.card ((Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i) : ℝ)))
) → (
  letI : Add (Finset ℤ) := Finset.add;
  letI : Mul (Finset ℤ) := Finset.mul;
  ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε)
)) := by
  rintro ⟨_h1, h2⟩
  intro ε hε0 hε1
  letI : Add (Finset ℤ) := Finset.add
  letI : Mul (Finset ℤ) := Finset.mul
  set n : ℕ := Nat.ceil (1 / ε)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_lt : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hceil : 1 / ε ≤ (n : ℝ) := Nat.le_ceil (1 / ε)
    have h1 : 1 ≤ (n : ℝ) * ε := (div_le_iff₀ hε0).mp hceil
    linarith
  set T : ℕ := (fun y : ℕ => 2 ^ y)^[9] (10 ^ 9 * 2 ^ 4 * (n + 1) ^ 2 + 1 + 1)
  have hT_pos_nat : 0 < T := iter_two_pow_pos 9 _ (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos_nat
  let C : ℝ := 1 / (T : ℝ)
  have hC_pos : 0 < C := one_div_pos.mpr hT_pos
  refine ⟨C, hC_pos, ?_⟩
  intro A
  by_cases hAne : A.Nonempty
  · letI : DecidableEq ℚ := Classical.decEq ℚ
    have hfin : Module.finrank ℚ ℚ ≤ 1 := by rw [Module.finrank_self]
    let emb : ℤ ↪ ℚ := ⟨Int.cast, Int.cast_injective⟩
    let A' : Finset ℚ := A.map emb
    have hcardA' : A'.card = A.card := Finset.card_map emb
    have hA'_ne : A'.Nonempty := hAne.map
    have h2_bound := h2 2 1 n le_rfl ℚ hfin A' hA'_ne
    rw [hcardA'] at h2_bound
    push_cast at h2_bound
    have hsub_sum :
        ((Fintype.piFinset fun _ : Fin 2 => A').image fun x => ∑ i, x i) ⊆ (A + A).map emb := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨f, hf, rfl⟩
      have hf' : ∀ i : Fin 2, f i ∈ A' := Fintype.mem_piFinset.mp hf
      rcases Finset.mem_map.mp (hf' 0) with ⟨a, ha, ha_eq⟩
      rcases Finset.mem_map.mp (hf' 1) with ⟨b, hb, hb_eq⟩
      refine Finset.mem_map.mpr ⟨a + b, Finset.add_mem_add ha hb, ?_⟩
      simp only [emb, Function.Embedding.coeFn_mk] at ha_eq hb_eq ⊢
      rw [Fin.sum_univ_two, ← ha_eq, ← hb_eq, Int.cast_add]
    have hsub_prod :
        ((Fintype.piFinset fun _ : Fin 2 => A').image fun x => ∏ i, x i) ⊆ (A * A).map emb := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨f, hf, rfl⟩
      have hf' : ∀ i : Fin 2, f i ∈ A' := Fintype.mem_piFinset.mp hf
      rcases Finset.mem_map.mp (hf' 0) with ⟨a, ha, ha_eq⟩
      rcases Finset.mem_map.mp (hf' 1) with ⟨b, hb, hb_eq⟩
      refine Finset.mem_map.mpr ⟨a * b, Finset.mul_mem_mul ha hb, ?_⟩
      simp only [emb, Function.Embedding.coeFn_mk] at ha_eq hb_eq ⊢
      rw [Fin.prod_univ_two, ← ha_eq, ← hb_eq, Int.cast_mul]
    have hcard_sum :
        ((Fintype.piFinset fun _ : Fin 2 => A').image fun x => ∑ i, x i).card ≤ (A + A).card := by
      calc ((Fintype.piFinset fun _ : Fin 2 => A').image fun x => ∑ i, x i).card
          ≤ ((A + A).map emb).card := Finset.card_le_card hsub_sum
        _ = (A + A).card := Finset.card_map emb
    have hcard_prod :
        ((Fintype.piFinset fun _ : Fin 2 => A').image fun x => ∏ i, x i).card ≤ (A * A).card := by
      calc ((Fintype.piFinset fun _ : Fin 2 => A').image fun x => ∏ i, x i).card
          ≤ ((A * A).map emb).card := Finset.card_le_card hsub_prod
        _ = (A * A).card := Finset.card_map emb
    have hA_ge1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hAne.card_pos
    have hpow_le : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hA_ge1 (by linarith)
    have hmax_le :
        max (Finset.card ((Fintype.piFinset fun _ : Fin 2 => A').image fun x => ∑ i, x i) : ℝ)
            (Finset.card ((Fintype.piFinset fun _ : Fin 2 => A').image fun x => ∏ i, x i) : ℝ) ≤
        (max (A + A).card (A * A).card : ℝ) := by
      exact max_le_max (by exact_mod_cast hcard_sum) (by exact_mod_cast hcard_prod)
    have hstep : (A.card : ℝ) ^ (2 - ε) ≤ (T : ℝ) * (max (A + A).card (A * A).card : ℝ) := by
      calc (A.card : ℝ) ^ (2 - ε)
          ≤ (A.card : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) := hpow_le
        _ ≤ (T : ℝ) *
              max (Finset.card ((Fintype.piFinset fun _ : Fin 2 => A').image fun x => ∑ i, x i) : ℝ)
                  (Finset.card ((Fintype.piFinset fun _ : Fin 2 => A').image fun x => ∏ i, x i) : ℝ) := h2_bound
        _ ≤ (T : ℝ) * (max (A + A).card (A * A).card : ℝ) :=
          mul_le_mul_of_nonneg_left hmax_le hT_pos.le
    show C * (A.card : ℝ) ^ (2 - ε) ≤ (max (A + A).card (A * A).card : ℝ)
    dsimp only [C]
    rw [one_div, inv_mul_le_iff₀ hT_pos]
    exact hstep
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
    subst hA0
    show C * ((∅ : Finset ℤ).card : ℝ) ^ (2 - ε) ≤ _
    rw [Finset.card_empty, Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
    exact Nat.cast_nonneg _
