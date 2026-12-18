import Mathlib

namespace Conjectures.LogRank.SrrDecomposeAux

private lemma two_mul_add_two_le_two_pow (n : ℕ) (hn : 4 ≤ n) : 2 * n + 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · have h1 := ih hk
      rw [pow_succ']
      omega
    · have hkeq : k = 3 := by omega
      subst hkeq
      decide

private lemma card_bound_of_two_pow_le {s r : ℕ} (hr : 1 ≤ r) (hpow : 2 ^ s ≤ (s + 1) ^ r) :
    s ≤ 8 * r * (1 + Nat.log 2 r) := by
  by_contra hgt
  set L : ℕ := 1 + Nat.log 2 r
  have hL_pos : 1 ≤ L := by omega
  have hr_lt : r < 2 ^ L := by
    simpa only [L, Nat.add_comm 1] using Nat.lt_pow_succ_log_self (b := 2) (by decide) r
  have hs_ge : 8 * r * L ≤ s := by omega
  set a : ℕ := s / r
  have ha_ge : 8 * L ≤ a := by
    have : 8 * L * r ≤ s := by linarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have har_le : a * r ≤ s := Nat.div_mul_le_self s r
  have hs_lt : s < (a + 1) * r := by
    have hmod := Nat.mod_lt s (show 0 < r by omega)
    have hdiv : r * a + s % r = s := Nat.div_add_mod s r
    nlinarith
  have hn_ge : 4 ≤ a - L := by omega
  have ha_le_pow : a + 1 ≤ 2 ^ (a - L) := by
    have h1 := two_mul_add_two_le_two_pow (a - L) hn_ge
    omega
  have hs1_lt : s + 1 < 2 ^ a := by
    have h1 : s + 1 ≤ (a + 1) * r := by omega
    have h2 : (a + 1) * r < (a + 1) * 2 ^ L := Nat.mul_lt_mul_of_pos_left hr_lt (by omega)
    have h3 : (a + 1) * 2 ^ L ≤ 2 ^ (a - L) * 2 ^ L := Nat.mul_le_mul_right _ ha_le_pow
    have h4 : 2 ^ (a - L) * 2 ^ L = 2 ^ a := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    omega
  have hpow_lt : (s + 1) ^ r < 2 ^ s := by
    have h1 : (s + 1) ^ r < (2 ^ a) ^ r := Nat.pow_lt_pow_left hs1_lt (by omega)
    have h2 : (2 ^ a) ^ r = 2 ^ (a * r) := by rw [← pow_mul]
    have h3 : 2 ^ (a * r) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) har_le
    omega
  omega

-- Existence of a subset of rows R of size ≤ M.rank that determines any vector in the column space of M
private lemma exists_row_set_inj {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ R : Finset (Fin m), R.card ≤ M.rank ∧
      ∀ u v : Fin n → ℝ,
        (∀ i ∈ R, (M.mulVec u) i = (M.mulVec v) i) →
        M.mulVec u = M.mulVec v := by
  classical
  -- Consider the row space W = span {M i | i : Fin m} ≤ (Fin n → ℝ)
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range (fun i : Fin m => M i))
  have hW_finrank : Module.finrank ℝ W = M.rank := by
    have h1 : M.transpose.rank = M.rank := Matrix.rank_transpose M
    rw [← h1]
    have hrange : LinearMap.range M.transpose.mulVecLin = W := by
      rw [Matrix.range_mulVecLin]
      rfl
    rw [Matrix.rank, hrange]
  -- Extract a basis of W from the spanning set Set.range (fun i => M i)
  have hspan : W ≤ Submodule.span ℝ (Set.range (fun i : Fin m => M i)) := le_rfl
  obtain ⟨s, hs_sub, hspan_s, hlin⟩ := exists_linearIndependent ℝ (Set.range (fun i : Fin m => M i))
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  -- For each vector w ∈ s, pick an index i : Fin m with M i = w
  have hpick : ∀ w : s, ∃ i : Fin m, M i = w.1 := fun w => hs_sub w.2
  choose idx hidx using hpick
  let R : Finset (Fin m) := hs_fin.toFinset.attach.image (fun w => idx ⟨w.1, hs_fin.mem_toFinset.mp w.2⟩)
  have hR_card : R.card ≤ M.rank := by
    have hcard_le : R.card ≤ hs_fin.toFinset.card := by
      calc R.card ≤ hs_fin.toFinset.attach.card := Finset.card_image_le
        _ = hs_fin.toFinset.card := Finset.card_attach
    have hlin_W : LinearIndependent ℝ (fun w : s => (⟨w.1, Submodule.subset_span (hs_sub w.2)⟩ : W)) := by
      rw [linearIndependent_iff'] at hlin ⊢
      intro t g hg i hi
      apply hlin t g _ i hi
      have := congrArg Subtype.val hg
      simpa [Submodule.coe_sum] using this
    let : Fintype s := hs_fin.fintype
    have hcard_s : Fintype.card s ≤ Module.finrank ℝ W :=
      LinearIndependent.fintype_card_le_finrank hlin_W
    have htofin : hs_fin.toFinset.card = Fintype.card s := by
      rw [Set.Finite.card_toFinset]
    omega
  refine ⟨R, hR_card, ?_⟩
  intro u v huv
  -- Show (M.mulVec (u - v)) i = 0 for all i
  have hsub_zero : ∀ w ∈ W, dotProduct w (u - v) = 0 := by
    intro w hw
    have hw_s : w ∈ Submodule.span ℝ s := hspan_s ▸ hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_s
    · intro x hx
      let i := idx ⟨x, hx⟩
      have hiR : i ∈ R := by
        simp only [R, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨x, hs_fin.mem_toFinset.mpr hx, rfl⟩
      have hMi : M i = x := hidx ⟨x, hx⟩
      have heq := huv i hiR
      simp only [Matrix.mulVec] at heq
      rw [← hMi, dotProduct_sub, heq, sub_self]
    · simp
    · intro x y _ _ hx hy
      rw [add_dotProduct, hx, hy, add_zero]
    · intro a x _ hx
      rw [smul_dotProduct, hx, smul_zero]
  ext i
  have hMi_mem : M i ∈ W := Submodule.subset_span ⟨i, rfl⟩
  have h0 := hsub_zero (M i) hMi_mem
  rw [dotProduct_sub] at h0
  exact sub_eq_zero.mp h0

private def colSum {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (T : Finset (Fin n)) : Fin m → ℝ :=
  fun i => ∑ j ∈ T, M i j

private def isColIndep {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) : Prop :=
  ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset, colSum M T₁ = colSum M T₂ → T₁ = T₂

private lemma colIndep_card_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (S : Finset (Fin n)) (hS : isColIndep M S) :
    S.card ≤ 8 * M.rank * (1 + Nat.log 2 M.rank) := by
  classical
  by_cases hr0 : M.rank = 0
  · -- If M.rank = 0 then M = 0, so S must be empty
    have hM0 : ∀ i j, M i j = 0 := by
      obtain ⟨R, hRcard, hRinj⟩ := exists_row_set_inj M
      have hRempty : R = ∅ := Finset.card_eq_zero.mp (by omega)
      intro i j
      have h0 := hRinj (Pi.single j 1) 0 (by intro r hr; simp [hRempty] at hr)
      have hi := congrFun h0 i
      simpa [Matrix.mulVec_single] using hi
    have hSempty : S = ∅ := by
      by_contra hne
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have heq : colSum M {j} = colSum M ∅ := by
        ext i; simp [colSum, hM0]
      have h1 := hS {j} (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hj))
        ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _)) heq
      exact Finset.singleton_ne_empty j h1
    simp [hSempty]
  · have hr1 : 1 ≤ M.rank := by omega
    obtain ⟨R, hRcard, hRinj⟩ := exists_row_set_inj M
    -- Map each T ∈ S.powerset to its restricted integer column sum on R (values in Fin (S.card + 1))
    have hval_nat : ∀ T ∈ S.powerset, ∀ i : Fin m,
        ∃ k : Fin (S.card + 1), (k.1 : ℝ) = colSum M T i := by
      intro T hT i
      have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
      let cnt : ℕ := (T.filter (fun j => M i j = 1)).card
      have hcnt_le : cnt ≤ S.card :=
        le_trans (Finset.card_filter_le _ _) (Finset.card_le_card hTsub)
      refine ⟨⟨cnt, by omega⟩, ?_⟩
      dsimp only [colSum, cnt]
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      rcases hM i j with h0 | h1
      · simp [h0]
      · simp [h1]
    let f : S.powerset → (R → Fin (S.card + 1)) := fun T i =>
      Classical.choose (hval_nat T.1 T.2 i.1)
    have hf_inj : Function.Injective f := by
      intro T₁ T₂ hfeq
      apply Subtype.ext
      apply hS T₁.1 T₁.2 T₂.1 T₂.2
      let u₁ : Fin n → ℝ := fun j => if j ∈ T₁.1 then 1 else 0
      let u₂ : Fin n → ℝ := fun j => if j ∈ T₂.1 then 1 else 0
      have hmul1 : M.mulVec u₁ = colSum M T₁.1 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, colSum, u₁, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_mem, Finset.univ_inter]
      have hmul2 : M.mulVec u₂ = colSum M T₂.1 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, colSum, u₂, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_mem, Finset.univ_inter]
      rw [← hmul1, ← hmul2]
      apply hRinj u₁ u₂
      intro i hi
      rw [hmul1, hmul2]
      have hspec1 := Classical.choose_spec (hval_nat T₁.1 T₁.2 i)
      have hspec2 := Classical.choose_spec (hval_nat T₂.1 T₂.2 i)
      have heq_i := congrFun hfeq ⟨i, hi⟩
      rw [← hspec1, ← hspec2]
      exact congrArg (fun k : Fin (S.card + 1) => (k.1 : ℝ)) heq_i
    have hcard_le : Fintype.card S.powerset ≤ Fintype.card (R → Fin (S.card + 1)) :=
      Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_coe, Finset.card_powerset, Fintype.card_pi, Finset.prod_const,
      Fintype.card_fin, Finset.card_univ] at hcard_le
    have hpow : 2 ^ S.card ≤ (S.card + 1) ^ M.rank :=
      le_trans hcard_le (Nat.pow_le_pow_right (by omega) hRcard)
    exact card_bound_of_two_pow_le hr1 hpow

end Conjectures.LogRank.SrrDecomposeAux

open Conjectures.LogRank.SrrDecomposeAux in
theorem Conjectures.LogRank.SrrDecompose : (by
  classical
  exact
    ∃ C : ℕ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    ∃ t : ℕ, t ≤ C*M.rank*(1+Nat.log 2 M.rank) ∧ (∃ (A : Fin t → Finset (Fin m)) (B : Fin t → Finset (Fin n)) (neg : Fin t → Bool),
    ∀ i j, M i j = ∑ k : Fin t, if i ∈ A k ∧ j ∈ B k then (if neg k then (-1 : ℝ) else 1) else 0)) := by
  classical
  refine ⟨16, by omega, ?_⟩
  intro m n M _ _ hM
  -- Pick a maximal independent set of columns S
  let indepSets : Finset (Finset (Fin n)) := Finset.univ.filter (isColIndep M)
  have hempty_mem : (∅ : Finset (Fin n)) ∈ indepSets := by
    simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, isColIndep,
      Finset.powerset_empty, Finset.mem_singleton]
    rintro T₁ rfl T₂ rfl _
    rfl
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image indepSets Finset.card ⟨∅, hempty_mem⟩
  have hS_indep : isColIndep M S := (Finset.mem_filter.mp hS_mem).2
  have hS_bound : S.card ≤ 8 * M.rank * (1 + Nat.log 2 M.rank) :=
    colIndep_card_le M hM S hS_indep
  -- Every column j is a ±1 combination of columns in S
  have hcol_repr : ∀ j : Fin n, ∃ (P N : Finset (Fin n)), P ⊆ S ∧ N ⊆ S ∧
      ∀ i : Fin m, M i j = colSum M P i - colSum M N i := by
    intro j
    by_cases hj : j ∈ S
    · refine ⟨{j}, ∅, Finset.singleton_subset_iff.mpr hj, Finset.empty_subset _, ?_⟩
      intro i
      simp [colSum]
    · -- S ∪ {j} is not independent by maximality of S
      have hnot : ¬ isColIndep M (insert j S) := by
        intro hind
        have hmem : insert j S ∈ indepSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩
        have hle := hS_max (insert j S) hmem
        rw [Finset.card_insert_of_notMem hj] at hle
        omega
      unfold isColIndep at hnot
      push Not at hnot
      obtain ⟨T₁, hT₁, T₂, hT₂, hsum_eq, hne⟩ := hnot
      rw [Finset.mem_powerset] at hT₁ hT₂
      let D₁ := T₁ \ T₂
      let D₂ := T₂ \ T₁
      have hD_sum : colSum M D₁ = colSum M D₂ := by
        ext i
        dsimp only [colSum, D₁, D₂]
        have h1 : ∑ c ∈ T₁, M i c = ∑ c ∈ T₁ \ T₂, M i c + ∑ c ∈ T₁ ∩ T₂, M i c := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T₁ T₂), Finset.sdiff_union_inter]
        have h2 : ∑ c ∈ T₂, M i c = ∑ c ∈ T₂ \ T₁, M i c + ∑ c ∈ T₂ ∩ T₁, M i c := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T₂ T₁), Finset.sdiff_union_inter]
        have hi := congrFun hsum_eq i
        dsimp only [colSum] at hi
        rw [Finset.inter_comm T₂ T₁] at h2
        linarith
      have hD_ne : D₁ ≠ D₂ := by
        intro heq
        apply hne
        ext c
        have h1 := congrArg (fun s : Finset (Fin n) => c ∈ s) heq
        simp only [D₁, D₂, Finset.mem_sdiff] at h1
        tauto
      have hD_disj : Disjoint D₁ D₂ :=
        Finset.disjoint_left.mpr (fun c h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
      have hj_in : j ∈ D₁ ∨ j ∈ D₂ := by
        by_contra hneither
        push Not at hneither
        have hsub1 : D₁ ⊆ S := by
          intro c hc
          have hc' := hT₁ (Finset.sdiff_subset hc)
          rcases Finset.mem_insert.mp hc' with rfl | hcS
          · exact absurd hc hneither.1
          · exact hcS
        have hsub2 : D₂ ⊆ S := by
          intro c hc
          have hc' := hT₂ (Finset.sdiff_subset hc)
          rcases Finset.mem_insert.mp hc' with rfl | hcS
          · exact absurd hc hneither.2
          · exact hcS
        exact hD_ne (hS_indep D₁ (Finset.mem_powerset.mpr hsub1) D₂ (Finset.mem_powerset.mpr hsub2) hD_sum)
      rcases hj_in with hj1 | hj2
      · have hjnot2 : j ∉ D₂ := Finset.disjoint_left.mp hD_disj hj1
        refine ⟨D₂, D₁.erase j, ?_, ?_, ?_⟩
        · intro c hc
          rcases Finset.mem_insert.mp (hT₂ (Finset.sdiff_subset hc)) with rfl | hcS
          · exact absurd hc hjnot2
          · exact hcS
        · intro c hc
          have hne_cj : c ≠ j := (Finset.mem_erase.mp hc).1
          rcases Finset.mem_insert.mp (hT₁ (Finset.sdiff_subset (Finset.mem_erase.mp hc).2)) with rfl | hcS
          · exact absurd rfl hne_cj
          · exact hcS
        · intro i
          have hi := congrFun hD_sum i
          dsimp only [colSum] at hi ⊢
          rw [← Finset.add_sum_erase _ _ hj1] at hi
          linarith
      · have hjnot1 : j ∉ D₁ := Finset.disjoint_right.mp hD_disj hj2
        refine ⟨D₁, D₂.erase j, ?_, ?_, ?_⟩
        · intro c hc
          rcases Finset.mem_insert.mp (hT₁ (Finset.sdiff_subset hc)) with rfl | hcS
          · exact absurd hc hjnot1
          · exact hcS
        · intro c hc
          have hne_cj : c ≠ j := (Finset.mem_erase.mp hc).1
          rcases Finset.mem_insert.mp (hT₂ (Finset.sdiff_subset (Finset.mem_erase.mp hc).2)) with rfl | hcS
          · exact absurd rfl hne_cj
          · exact hcS
        · intro i
          have hi := congrFun hD_sum i
          dsimp only [colSum] at hi ⊢
          rw [← Finset.add_sum_erase _ _ hj2] at hi
          linarith
  choose P N hP_sub hN_sub hPN_eq using hcol_repr
  -- Index S by Fin S.card
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let t : ℕ := 2 * S.card
  refine ⟨t, by dsimp only [t]; linarith, ?_⟩
  let A : Fin t → Finset (Fin m) := fun k =>
    let c : Fin n := (eS ⟨k.1 % S.card, Nat.mod_lt _ (by have := k.2; dsimp only [t] at this; omega)⟩).1
    Finset.univ.filter (fun i => M i c = 1)
  let B : Fin t → Finset (Fin n) := fun k =>
    let c : Fin n := (eS ⟨k.1 % S.card, Nat.mod_lt _ (by have := k.2; dsimp only [t] at this; omega)⟩).1
    if k.1 < S.card then Finset.univ.filter (fun j => c ∈ P j)
    else Finset.univ.filter (fun j => c ∈ N j)
  let neg : Fin t → Bool := fun k => decide (S.card ≤ k.1)
  refine ⟨A, B, neg, ?_⟩
  intro i j
  rw [hPN_eq j i]
  -- Split ∑ k : Fin (2 * S.card) into first S.card (+1 terms) and second S.card (-1 terms)
  have hsplit :
      (∑ k : Fin t, if i ∈ A k ∧ j ∈ B k then (if neg k then (-1 : ℝ) else 1) else 0) =
      (∑ idx : Fin S.card,
        if i ∈ A ⟨idx.1, by dsimp only [t]; omega⟩ ∧ j ∈ B ⟨idx.1, by dsimp only [t]; omega⟩
        then (1 : ℝ) else 0) +
      (∑ idx : Fin S.card,
        if i ∈ A ⟨S.card + idx.1, by dsimp only [t]; omega⟩ ∧ j ∈ B ⟨S.card + idx.1, by dsimp only [t]; omega⟩
        then (-1 : ℝ) else 0) := by
    have hbij :
        (∑ k : Fin t, if i ∈ A k ∧ j ∈ B k then (if neg k then (-1 : ℝ) else 1) else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin t => k.1 < S.card),
          (if i ∈ A k ∧ j ∈ B k then (if neg k then (-1 : ℝ) else 1) else 0) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin t => ¬ k.1 < S.card),
          (if i ∈ A k ∧ j ∈ B k then (if neg k then (-1 : ℝ) else 1) else 0) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin t => k.1 < S.card) _).symm
    rw [hbij]
    congr 1
    · refine Finset.sum_bij (fun (k : Fin t) hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro idx _; exact ⟨⟨idx.1, by dsimp only [t]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.2⟩, rfl⟩
      · intro k hk
        have hlt : k.1 < S.card := (Finset.mem_filter.mp hk).2
        have hneg : neg k = false := by simp [neg]; omega
        simp [hneg]
    · refine Finset.sum_bij (fun (k : Fin t) hk => ⟨k.1 - S.card, by
        have hge : S.card ≤ k.1 := not_lt.mp (Finset.mem_filter.mp hk).2
        have hk2 := k.2; dsimp only [t] at hk2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ h
        have hge1 : S.card ≤ k₁.1 := not_lt.mp (Finset.mem_filter.mp hk₁).2
        have hge2 : S.card ≤ k₂.1 := not_lt.mp (Finset.mem_filter.mp hk₂).2
        have hval := congrArg Fin.val h
        dsimp only at hval
        exact Fin.ext (by omega)
      · intro idx _
        refine ⟨⟨S.card + idx.1, by dsimp only [t]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
        apply Fin.ext; simp
      · intro k hk
        have hge : S.card ≤ k.1 := not_lt.mp (Finset.mem_filter.mp hk).2
        have hneg : neg k = true := by simp [neg, hge]
        have hkeq : (⟨S.card + (k.1 - S.card), by have := k.2; dsimp only [t] at this; omega⟩ : Fin t) = k :=
          Fin.ext (Nat.add_sub_of_le hge)
        rw [hkeq, hneg]
        simp
  rw [hsplit]
  have hpos_sum :
      (∑ idx : Fin S.card,
        if i ∈ A ⟨idx.1, by dsimp only [t]; omega⟩ ∧ j ∈ B ⟨idx.1, by dsimp only [t]; omega⟩
        then (1 : ℝ) else 0) = colSum M (P j) i := by
    have h1 :
        (∑ idx : Fin S.card,
          if i ∈ A ⟨idx.1, by dsimp only [t]; omega⟩ ∧ j ∈ B ⟨idx.1, by dsimp only [t]; omega⟩
          then (1 : ℝ) else 0) =
        ∑ c ∈ S, if c ∈ P j then M i c else 0 := by
      refine Finset.sum_bij (fun (idx : Fin S.card) _ => (eS idx).1) ?_ ?_ ?_ ?_
      · intro idx _; exact (eS idx).2
      · intro idx₁ _ idx₂ _ h; exact eS.injective (Subtype.ext h)
      · intro c hc; exact ⟨eS.symm ⟨c, hc⟩, Finset.mem_univ _, by simp⟩
      · intro idx _
        have hmod : idx.1 % S.card = idx.1 := Nat.mod_eq_of_lt idx.2
        have hidx_eq : (⟨idx.1 % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt idx.2)⟩ : Fin S.card) = idx :=
          Fin.ext hmod
        simp only [A, B, idx.2, ↓reduceIte, hidx_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hM i (eS idx).1 with h0 | h1
        · by_cases hcP : (eS idx).1 ∈ P j <;> simp [h0, hcP]
        · by_cases hcP : (eS idx).1 ∈ P j <;> simp [h1, hcP]
    rw [h1, ← Finset.sum_filter]
    have hfilt : S.filter (fun c => c ∈ P j) = P j := by
      ext c
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hc => hP_sub j hc
    rw [hfilt]
    rfl
  have hneg_sum :
      (∑ idx : Fin S.card,
        if i ∈ A ⟨S.card + idx.1, by dsimp only [t]; omega⟩ ∧ j ∈ B ⟨S.card + idx.1, by dsimp only [t]; omega⟩
        then (-1 : ℝ) else 0) = -colSum M (N j) i := by
    have h1 :
        (∑ idx : Fin S.card,
          if i ∈ A ⟨S.card + idx.1, by dsimp only [t]; omega⟩ ∧ j ∈ B ⟨S.card + idx.1, by dsimp only [t]; omega⟩
          then (-1 : ℝ) else 0) =
        ∑ c ∈ S, if c ∈ N j then -M i c else 0 := by
      refine Finset.sum_bij (fun (idx : Fin S.card) _ => (eS idx).1) ?_ ?_ ?_ ?_
      · intro idx _; exact (eS idx).2
      · intro idx₁ _ idx₂ _ h; exact eS.injective (Subtype.ext h)
      · intro c hc; exact ⟨eS.symm ⟨c, hc⟩, Finset.mem_univ _, by simp⟩
      · intro idx _
        have hmod : (S.card + idx.1) % S.card = idx.1 := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt idx.2]
        have hidx_eq : (⟨(S.card + idx.1) % S.card, Nat.mod_lt _ (Nat.zero_lt_of_lt idx.2)⟩ : Fin S.card) = idx :=
          Fin.ext hmod
        have hnotlt : ¬ S.card + idx.1 < S.card := by omega
        simp only [A, B, hnotlt, ↓reduceIte, hidx_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hM i (eS idx).1 with h0 | h1
        · by_cases hcN : (eS idx).1 ∈ N j <;> simp [h0, hcN]
        · by_cases hcN : (eS idx).1 ∈ N j <;> simp [h1, hcN]
    rw [h1, ← Finset.sum_filter, Finset.sum_neg_distrib]
    have hfilt : S.filter (fun c => c ∈ N j) = N j := by
      ext c
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hc => hN_sub j hc
    rw [hfilt]
    rfl
  rw [hpos_sum, hneg_sum, sub_eq_add_neg]
