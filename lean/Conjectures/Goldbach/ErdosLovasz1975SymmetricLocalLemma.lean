import Mathlib

namespace ErdosLovasz1975

open scoped BigOperators

private def avoid {M n : ℕ} (A : Fin n → Finset (Fin M)) (S : Finset (Fin n)) : Finset (Fin M) :=
  Finset.univ.filter (fun ω => ∀ j ∈ S, ω ∉ A j)

private lemma avoid_empty {M n : ℕ} (A : Fin n → Finset (Fin M)) :
    avoid A ∅ = Finset.univ := by
  ext ω; simp [avoid]

private lemma avoid_insert_card {M n : ℕ} (A : Fin n → Finset (Fin M))
    (S : Finset (Fin n)) (i : Fin n) :
    ((avoid A (insert i S)).card : ℝ) =
      ((avoid A S).card : ℝ) - ((A i ∩ avoid A S).card : ℝ) := by
  have hEq : avoid A (insert i S) = avoid A S \ (A i ∩ avoid A S) := by
    ext ω
    simp only [avoid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_sdiff, Finset.mem_inter, not_and]
    constructor
    · intro h
      refine ⟨fun j hj => h j (Or.inr hj), fun hi _ => h i (Or.inl rfl) hi⟩
    · rintro ⟨hS, hi⟩ j (rfl | hj)
      · exact fun hmem => hi hmem hS
      · exact hS j hj
  have hsub : A i ∩ avoid A S ⊆ avoid A S := Finset.inter_subset_right
  have hnat : (avoid A (insert i S)).card + (A i ∩ avoid A S).card = (avoid A S).card := by
    rw [hEq, Finset.card_sdiff_add_card_eq_card hsub]
  have hreal : ((avoid A (insert i S)).card : ℝ) + ((A i ∩ avoid A S).card : ℝ) =
      ((avoid A S).card : ℝ) := by
    exact_mod_cast hnat
  linarith

private lemma avoid_mono {M n : ℕ} (A : Fin n → Finset (Fin M))
    {S T : Finset (Fin n)} (hST : S ⊆ T) :
    avoid A T ⊆ avoid A S := by
  intro ω hω
  simp only [avoid, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact fun j hj => hω j (hST hj)

private lemma lll_main (M n d : ℕ) (A : Fin n → Finset (Fin M)) (N : Fin n → Finset (Fin n)) (p : ℝ)
    (hM : 1 ≤ M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hepd : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1)
    (hA : ∀ i : Fin n, ((A i).card : ℝ) ≤ p * (M : ℝ))
    (hN : ∀ i : Fin n, (N i).card ≤ d)
    (hind : ∀ (i : Fin n) (S : Finset (Fin n)), (∀ j ∈ S, j ≠ i ∧ j ∉ N i) →
      ((A i ∩ avoid A S).card : ℝ) * (M : ℝ) = ((A i).card : ℝ) * ((avoid A S).card : ℝ)) :
    ∃ ω : Fin M, ∀ i : Fin n, ω ∉ A i := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hexp1_gt1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hp_lt1 : p < 1 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have h1 : Real.exp 1 * p ≤ 1 := by
      have : Real.exp 1 * p * 1 ≤ Real.exp 1 * p * ((d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hd1 (mul_nonneg (Real.exp_pos 1).le hp0)
      linarith
    nlinarith
  by_cases hd0 : d = 0
  · -- Case d = 0: all events are mutually independent
    have hN_empty : ∀ i : Fin n, N i = ∅ := by
      intro i
      have hcard : (N i).card = 0 := by have := hN i; omega
      exact Finset.card_eq_zero.mp hcard
    have hall_pos : ∀ S : Finset (Fin n), (0 : ℝ) < ((avoid A S).card : ℝ) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        rw [avoid_empty, Finset.card_univ, Fintype.card_fin]
        exact hM_pos
      | @insert i S hi ih =>
        have hdisj : ∀ j ∈ S, j ≠ i ∧ j ∉ N i := by
          intro j hj
          exact ⟨fun hji => hi (hji ▸ hj), by rw [hN_empty i]; simp⟩
        have hmul := hind i S hdisj
        have hle : ((A i ∩ avoid A S).card : ℝ) ≤ p * ((avoid A S).card : ℝ) := by
          have h1 : ((A i ∩ avoid A S).card : ℝ) * (M : ℝ) ≤
              (p * (M : ℝ)) * ((avoid A S).card : ℝ) := by
            rw [hmul]
            exact mul_le_mul_of_nonneg_right (hA i) (Nat.cast_nonneg _)
          nlinarith
        rw [avoid_insert_card]
        nlinarith
    have hpos := hall_pos Finset.univ
    have hne : (avoid A Finset.univ).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero] at hpos
      exact lt_irrefl 0 hpos
    rcases hne with ⟨ω, hω⟩
    simp only [avoid, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    exact ⟨ω, fun i => hω i trivial⟩
  · -- Case d ≥ 1: symmetric LLL with x = 1 / (d + 1)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    let x : ℝ := 1 / ((d : ℝ) + 1)
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have hx_lt1 : x < 1 := by
      dsimp only [x]; rw [div_lt_one hd1_pos]; linarith
    have h1x_pos : 0 < 1 - x := by linarith
    have h1x_le1 : 1 - x ≤ 1 := by linarith
    have hp_le_x : p ≤ x * (1 - x) ^ d := by
      have h1x_eq : 1 - x = (d : ℝ) / ((d : ℝ) + 1) := by
        dsimp only [x]; field_simp [hd1_pos.ne']; ring
      have hpow_inv : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := by
        have hstep : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (d : ℝ))]
        have hpow := pow_le_pow_left₀ (by positivity) hstep d
        rw [← Real.exp_nat_mul] at hpow
        have hmul1 : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp [hd_pos.ne']
        rwa [hmul1] at hpow
      have hprod1 : (1 - x) * (1 + 1 / (d : ℝ)) = 1 := by
        rw [h1x_eq]; field_simp [hd_pos.ne', hd1_pos.ne']
      have hprod_pow : (1 - x) ^ d * (1 + 1 / (d : ℝ)) ^ d = 1 := by
        rw [← mul_pow, hprod1, one_pow]
      have h1x_pow_ge : 1 ≤ (1 - x) ^ d * Real.exp 1 := by
        calc (1 : ℝ) = (1 - x) ^ d * (1 + 1 / (d : ℝ)) ^ d := hprod_pow.symm
          _ ≤ (1 - x) ^ d * Real.exp 1 :=
              mul_le_mul_of_nonneg_left hpow_inv (pow_nonneg h1x_pos.le d)
      have h1 : p * ((d : ℝ) + 1) * Real.exp 1 ≤ 1 := by linarith
      have h2 : p * ((d : ℝ) + 1) * Real.exp 1 ≤ (1 - x) ^ d * Real.exp 1 :=
        le_trans h1 h1x_pow_ge
      have h3 : p * ((d : ℝ) + 1) ≤ (1 - x) ^ d :=
        le_of_mul_le_mul_right h2 (Real.exp_pos 1)
      dsimp only [x]
      rw [one_div_mul_eq_div, le_div_iff₀ hd1_pos]
      exact h3
    -- Strong induction on S.card
    have hind_all : ∀ s : ℕ, ∀ S : Finset (Fin n), S.card = s →
        (0 : ℝ) < ((avoid A S).card : ℝ) ∧
        ∀ i : Fin n, i ∉ S → ((A i ∩ avoid A S).card : ℝ) ≤ x * ((avoid A S).card : ℝ) := by
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        intro S hScard
        have hS_pos : (0 : ℝ) < ((avoid A S).card : ℝ) := by
          rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
          · rw [avoid_empty, Finset.card_univ, Fintype.card_fin]
            exact hM_pos
          · let S' := S.erase j
            have hS'_card : S'.card < s := by
              rw [← hScard]; exact Finset.card_erase_lt_of_mem hj
            have hIH := ih S'.card hS'_card S' rfl
            have hj_not : j ∉ S' := Finset.notMem_erase j S
            have hS_eq : insert j S' = S := Finset.insert_erase hj
            have hcard_eq := avoid_insert_card A S' j
            rw [hS_eq] at hcard_eq
            have hle := hIH.2 j hj_not
            have hpos' := hIH.1
            rw [hcard_eq]
            nlinarith
        refine ⟨hS_pos, fun i hi => ?_⟩
        let S1 : Finset (Fin n) := S ∩ N i
        let S2 : Finset (Fin n) := S \ N i
        have hS2_sub : S2 ⊆ S := Finset.sdiff_subset
        have hS1_card : S1.card ≤ d :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) (hN i)
        have hS_union : S2 ∪ S1 = S := by
          ext j
          simp only [S1, S2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          tauto
        -- Upper bound via independence of A i from S2
        have hS2_ind : ∀ j ∈ S2, j ≠ i ∧ j ∉ N i := by
          intro j hj
          simp only [S2, Finset.mem_sdiff] at hj
          exact ⟨fun hji => hi (hji ▸ hj.1), hj.2⟩
        have hupper : ((A i ∩ avoid A S).card : ℝ) ≤ p * ((avoid A S2).card : ℝ) := by
          have hsub : A i ∩ avoid A S ⊆ A i ∩ avoid A S2 :=
            Finset.inter_subset_inter_left (avoid_mono A hS2_sub)
          have hmono : ((A i ∩ avoid A S).card : ℝ) ≤ ((A i ∩ avoid A S2).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          have hmul := hind i S2 hS2_ind
          have hle2 : ((A i ∩ avoid A S2).card : ℝ) ≤ p * ((avoid A S2).card : ℝ) := by
            have h1 : ((A i ∩ avoid A S2).card : ℝ) * (M : ℝ) ≤
                (p * (M : ℝ)) * ((avoid A S2).card : ℝ) := by
              rw [hmul]
              exact mul_le_mul_of_nonneg_right (hA i) (Nat.cast_nonneg _)
            nlinarith
          exact le_trans hmono hle2
        -- Lower bound: (1 - x)^S1.card * (avoid S2).card ≤ (avoid (S2 ∪ S1)).card
        have hstep_union : ∀ T : Finset (Fin n), T ⊆ S1 →
            (1 - x) ^ T.card * ((avoid A S2).card : ℝ) ≤ ((avoid A (S2 ∪ T)).card : ℝ) := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            intro _; simp
          | @insert j T hj ihT =>
            intro hTsub
            have hTsub' : T ⊆ S1 := (Finset.subset_insert j T).trans hTsub
            have hIH_T := ihT hTsub'
            have hj_mem_S1 : j ∈ S1 := hTsub (Finset.mem_insert_self j T)
            have hj_mem_Ni : j ∈ N i := (Finset.mem_inter.mp hj_mem_S1).2
            have hj_not_S2 : j ∉ S2 := fun h => (Finset.mem_sdiff.mp h).2 hj_mem_Ni
            have hj_not_U : j ∉ S2 ∪ T := by
              simp only [Finset.mem_union, not_or]; exact ⟨hj_not_S2, hj⟩
            have hU_sub : S2 ∪ T ⊆ S := by
              rw [← hS_union]
              exact Finset.union_subset_union_right hTsub'
            have hj_mem_S : j ∈ S := (Finset.mem_inter.mp hj_mem_S1).1
            have hU_lt : (S2 ∪ T).card < s := by
              rw [← hScard]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU_sub, fun heq => hj_not_U (heq ▸ hj_mem_S)⟩)
            have hIH_U := ih (S2 ∪ T).card hU_lt (S2 ∪ T) rfl
            have hcard_ins := avoid_insert_card A (S2 ∪ T) j
            have hU_eq : S2 ∪ insert j T = insert j (S2 ∪ T) := by
              ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
            rw [hU_eq, hcard_ins, Finset.card_insert_of_notMem hj, pow_succ']
            have hle_j := hIH_U.2 j hj_not_U
            have hge_step : (1 - x) * ((avoid A (S2 ∪ T)).card : ℝ) ≤
                ((avoid A (S2 ∪ T)).card : ℝ) - ((A j ∩ avoid A (S2 ∪ T)).card : ℝ) := by
              linarith
            calc (1 - x) * (1 - x) ^ T.card * ((avoid A S2).card : ℝ)
                = (1 - x) * ((1 - x) ^ T.card * ((avoid A S2).card : ℝ)) := by ring
              _ ≤ (1 - x) * ((avoid A (S2 ∪ T)).card : ℝ) :=
                  mul_le_mul_of_nonneg_left hIH_T h1x_pos.le
              _ ≤ ((avoid A (S2 ∪ T)).card : ℝ) - ((A j ∩ avoid A (S2 ∪ T)).card : ℝ) := hge_step
        have hlower : (1 - x) ^ d * ((avoid A S2).card : ℝ) ≤ ((avoid A S).card : ℝ) := by
          have h1 := hstep_union S1 (Finset.Subset.refl S1)
          rw [hS_union] at h1
          have hpow_le : (1 - x) ^ d ≤ (1 - x) ^ S1.card :=
            pow_le_pow_of_le_one h1x_pos.le h1x_le1 hS1_card
          exact le_trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)) h1
        calc ((A i ∩ avoid A S).card : ℝ)
            ≤ p * ((avoid A S2).card : ℝ) := hupper
          _ ≤ (x * (1 - x) ^ d) * ((avoid A S2).card : ℝ) :=
              mul_le_mul_of_nonneg_right hp_le_x (Nat.cast_nonneg _)
          _ = x * ((1 - x) ^ d * ((avoid A S2).card : ℝ)) := by ring
          _ ≤ x * ((avoid A S).card : ℝ) := mul_le_mul_of_nonneg_left hlower hx_pos.le
    have hpos := (hind_all Finset.univ.card Finset.univ rfl).1
    have hne : (avoid A Finset.univ).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero] at hpos
      exact lt_irrefl 0 hpos
    rcases hne with ⟨ω, hω⟩
    simp only [avoid, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    exact ⟨ω, fun i => hω i trivial⟩

end ErdosLovasz1975

theorem Conjectures.Goldbach.ErdosLovasz1975SymmetricLocalLemma : (letI := Classical.propDecidable;
∀ (M n d : ℕ) (A : Fin n → Finset (Fin M)) (N : Fin n → Finset (Fin n)) (p : ℝ),
  1 ≤ M → 0 ≤ p → p ≤ 1 →
  Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1 →
  (∀ i : Fin n, ((A i).card : ℝ) ≤ p * (M : ℝ)) →
  (∀ i : Fin n, (N i).card ≤ d) →
  (∀ (i : Fin n) (S : Finset (Fin n)), (∀ j ∈ S, j ≠ i ∧ j ∉ N i) →
    let avoidS : Finset (Fin M) := Finset.univ.filter (fun ω => ∀ j ∈ S, ω ∉ A j);
    ((A i ∩ avoidS).card : ℝ) * (M : ℝ) = ((A i).card : ℝ) * (avoidS.card : ℝ)) →
  ∃ ω : Fin M, ∀ i : Fin n, ω ∉ A i) := by
  intro M n d A N p hM hp0 hp1 hepd hA hN hind
  refine ErdosLovasz1975.lll_main M n d A N p hM hp0 hp1 hepd hA hN (fun i S h => ?_)
  have h1 := hind i S h
  dsimp only at h1
  have hEq : ErdosLovasz1975.avoid A S =
      @Finset.filter (Fin M) (fun ω => ∀ j ∈ S, ω ∉ A j) (fun _ => Classical.propDecidable _) Finset.univ := by
    ext ω; simp [ErdosLovasz1975.avoid]
  have hInter : ∀ (B C : Finset (Fin M)),
      @min (Finset (Fin M)) (@Finset.instMin (Fin M) (instDecidableEqFin M)) B C =
      @min (Finset (Fin M)) (@Finset.instMin (Fin M) fun a b => Classical.propDecidable (a = b)) B C := by
    intro B C
    have hdec : (instDecidableEqFin M) = (fun a b => Classical.propDecidable (a = b)) :=
      Subsingleton.elim _ _
    rw [hdec]
  rw [hEq, hInter]
  exact h1
