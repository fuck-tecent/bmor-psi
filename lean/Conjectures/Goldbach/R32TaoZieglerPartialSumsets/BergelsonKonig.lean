import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MultiScaleBlocks
import Mathlib.Order.Filter.Ultrafilter.Basic

open Finset BigOperators

namespace TZPS

/-!
Ultrafilter limit on bounded sequences, finitely-additive Bergelson intersectivity
lemma, infinite admissible sequence `(i + 2)!`, Konig tree extraction of strictly
increasing `a : ℕ → ℕ`, greedy strictly increasing `b : ℕ → ℕ`, and `main_theorem`.
-/

/-! ### Ultrafilter limit of bounded non-negative real sequences -/

private noncomputable def ulim (U : Ultrafilter ℕ) (f : ℕ → ℝ) : ℝ :=
  sSup {t : ℝ | {n : ℕ | t ≤ f n} ∈ U}

private lemma ulim_bddAbove (U : Ultrafilter ℕ) (f : ℕ → ℝ) {M : ℝ} (hf_le : ∀ n, f n ≤ M) :
    BddAbove {t : ℝ | {n : ℕ | t ≤ f n} ∈ U} := by
  refine ⟨M, fun t ht => ?_⟩
  by_contra hgt
  push Not at hgt
  have hemp : {n : ℕ | t ≤ f n} = ∅ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    linarith [hf_le n]
  rw [Set.mem_ofPred_eq, hemp] at ht
  exact Ultrafilter.empty_notMem ht

private lemma ulim_nonempty (U : Ultrafilter ℕ) (f : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n) :
    {t : ℝ | {n : ℕ | t ≤ f n} ∈ U}.Nonempty := by
  refine ⟨0, ?_⟩
  have huniv : {n : ℕ | (0 : ℝ) ≤ f n} = Set.univ := by ext n; simp [hf_nn n]
  rw [Set.mem_ofPred_eq, huniv]
  exact Filter.univ_mem

private lemma ulim_nonneg (U : Ultrafilter ℕ) (f : ℕ → ℝ) {M : ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ M) : 0 ≤ ulim U f := by
  refine le_csSup (ulim_bddAbove U f hf_le) ?_
  have huniv : {n : ℕ | (0 : ℝ) ≤ f n} = Set.univ := by ext n; simp [hf_nn n]
  rw [Set.mem_ofPred_eq, huniv]; exact Filter.univ_mem

private lemma ulim_le_const (U : Ultrafilter ℕ) (f : ℕ → ℝ) {M : ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ M) : ulim U f ≤ M :=
  csSup_le (ulim_nonempty U f hf_nn) fun t ht => by
    by_contra hgt; push Not at hgt
    have hemp : {n : ℕ | t ≤ f n} = ∅ := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      linarith [hf_le n]
    rw [Set.mem_ofPred_eq, hemp] at ht
    exact Ultrafilter.empty_notMem ht

private lemma ulim_mem_ge (U : Ultrafilter ℕ) (f : ℕ → ℝ)
    (hf_nn : ∀ n, 0 ≤ f n) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | ulim U f - ε ≤ f n} ∈ U := by
  have hlt : ulim U f - ε < ulim U f := by linarith
  obtain ⟨t, ht, hgt⟩ := exists_lt_of_lt_csSup (ulim_nonempty U f hf_nn) hlt
  exact Filter.mem_of_superset ht fun n hn => le_trans hgt.le hn

private lemma ulim_mem_lt (U : Ultrafilter ℕ) (f : ℕ → ℝ) {M : ℝ}
    (hf_le : ∀ n, f n ≤ M) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | f n < ulim U f + ε} ∈ U := by
  have hnot : {n : ℕ | ulim U f + ε ≤ f n} ∉ U := by
    intro hmem
    have hle : ulim U f + ε ≤ ulim U f := le_csSup (ulim_bddAbove U f hf_le) hmem
    linarith
  have hcompl : ({n : ℕ | ulim U f + ε ≤ f n})ᶜ ∈ U :=
    (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
  refine Filter.mem_of_superset hcompl fun n hn => ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn
  exact hn

private lemma ulim_mono (U : Ultrafilter ℕ) (f g : ℕ → ℝ) {M : ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hg_le : ∀ n, g n ≤ M) (hfg : ∀ n, f n ≤ g n) :
    ulim U f ≤ ulim U g :=
  csSup_le_csSup (ulim_bddAbove U g hg_le) (ulim_nonempty U f hf_nn) fun _ ht =>
    Filter.mem_of_superset ht fun n hn => le_trans hn (hfg n)

private lemma ulim_ge_of_mem (U : Ultrafilter ℕ) (f : ℕ → ℝ) {M c : ℝ}
    (hf_le : ∀ n, f n ≤ M) (hmem : {n : ℕ | c ≤ f n} ∈ U) : c ≤ ulim U f :=
  le_csSup (ulim_bddAbove U f hf_le) hmem

private lemma ulim_add (U : Ultrafilter ℕ) (f g : ℕ → ℝ) {M : ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hf_le : ∀ n, f n ≤ M)
    (hg_nn : ∀ n, 0 ≤ g n) (hg_le : ∀ n, g n ≤ M) :
    ulim U (fun n => f n + g n) = ulim U f + ulim U g := by
  have hfg_nn : ∀ n, 0 ≤ f n + g n := fun n => add_nonneg (hf_nn n) (hg_nn n)
  have hfg_le : ∀ n, f n + g n ≤ M + M := fun n => add_le_add (hf_le n) (hg_le n)
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    set ε : ℝ := (ulim U (fun n => f n + g n) - (ulim U f + ulim U g)) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have h1 := ulim_mem_lt U f hf_le hε
    have h2 := ulim_mem_lt U g hg_le hε
    have h3 := ulim_mem_ge U (fun n => f n + g n) hfg_nn hε
    have hint : ({n : ℕ | f n < ulim U f + ε} ∩ ({n : ℕ | g n < ulim U g + ε} ∩
        {n : ℕ | ulim U (fun n => f n + g n) - ε ≤ f n + g n})) ∈ U :=
      Filter.inter_mem h1 (Filter.inter_mem h2 h3)
    have hne : ({n : ℕ | f n < ulim U f + ε} ∩ ({n : ℕ | g n < ulim U g + ε} ∩
        {n : ℕ | ulim U (fun n => f n + g n) - ε ≤ f n + g n})).Nonempty :=
      Ultrafilter.nonempty_of_mem hint
    obtain ⟨n, hn1, hn2, hn3⟩ := hne
    simp only [Set.mem_ofPred_eq] at hn1 hn2 hn3
    dsimp only [ε] at hn1 hn2 hn3
    linarith
  · by_contra hgt; push Not at hgt
    set ε : ℝ := (ulim U f + ulim U g - ulim U (fun n => f n + g n)) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have h1 := ulim_mem_ge U f hf_nn hε
    have h2 := ulim_mem_ge U g hg_nn hε
    have h3 := ulim_mem_lt U (fun n => f n + g n) hfg_le hε
    have hint : ({n : ℕ | ulim U f - ε ≤ f n} ∩ ({n : ℕ | ulim U g - ε ≤ g n} ∩
        {n : ℕ | f n + g n < ulim U (fun n => f n + g n) + ε})) ∈ U :=
      Filter.inter_mem h1 (Filter.inter_mem h2 h3)
    obtain ⟨n, hn1, hn2, hn3⟩ := Ultrafilter.nonempty_of_mem hint
    simp only [Set.mem_ofPred_eq] at hn1 hn2 hn3
    dsimp only [ε] at hn1 hn2 hn3
    linarith

private lemma ulim_zero (U : Ultrafilter ℕ) : ulim U (fun _ => 0) = 0 :=
  le_antisymm (ulim_le_const U _ (fun _ => le_rfl) (fun _ => le_rfl))
    (ulim_nonneg U _ (fun _ => le_rfl) (fun _ => le_rfl))

private lemma ulim_pos_mem (U : Ultrafilter ℕ) (f : ℕ → ℝ)
    (hf_nn : ∀ n, 0 ≤ f n) (hpos : 0 < ulim U f) :
    {n : ℕ | 0 < f n} ∈ U := by
  have hmem := ulim_mem_ge U f hf_nn (show 0 < ulim U f / 2 by linarith)
  refine Filter.mem_of_superset hmem fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢
  linarith

/-! ### Finitely-additive Bergelson intersectivity lemma -/

private lemma bergelson_finitely_additive
    (ν : Set ℕ → ℝ)
    (hν_empty : ν ∅ = 0)
    (hν_nn : ∀ A, 0 ≤ ν A) (_hν_le1 : ∀ A, ν A ≤ 1)
    (hν_mono : ∀ A B, A ⊆ B → ν A ≤ ν B)
    (hν_add : ∀ A B, ν (A ∪ B) + ν (A ∩ B) = ν A + ν B)
    (E : ℕ → Set ℕ) {δ0 : ℝ} (hδ0 : 0 < δ0) (hE : ∀ r, δ0 ≤ ν (E r)) :
    ∃ r_seq : ℕ → ℕ, StrictMono r_seq ∧ ∀ M : ℕ, 0 < ν (⋂ m : Fin M, E (r_seq m.val)) := by
  -- Finite subadditivity of `ν`
  have hν_biUnion : ∀ (S : Finset ℕ) (f : ℕ → Set ℕ), ν (⋃ r ∈ S, f r) ≤ ∑ r ∈ S, ν (f r) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp [hν_empty]
    | insert a S ha ih =>
      rw [Finset.sum_insert ha]
      have hun : (⋃ r ∈ insert a S, f r) = f a ∪ ⋃ r ∈ S, f r := by
        ext x; simp [Finset.mem_insert]
      rw [hun]
      have h1 := hν_add (f a) (⋃ r ∈ S, f r)
      have h2 := hν_nn (f a ∩ ⋃ r ∈ S, f r)
      linarith
  -- Tail finite-union supremum `Φ F N` and its infimum `L F`
  let Φ : Set ℕ → ℕ → ℝ := fun F N =>
    sSup {x : ℝ | ∃ S : Finset ℕ, (∀ r ∈ S, N ≤ r) ∧ x = ν (F ∩ ⋃ r ∈ S, E r)}
  let L : Set ℕ → ℝ := fun F => sInf {x : ℝ | ∃ N : ℕ, x = Φ F N}
  have hΦ_ne : ∀ F N, {x : ℝ | ∃ S : Finset ℕ, (∀ r ∈ S, N ≤ r) ∧ x = ν (F ∩ ⋃ r ∈ S, E r)}.Nonempty :=
    fun F N => ⟨0, ∅, fun _ h => absurd h (Finset.notMem_empty _), by simp [hν_empty]⟩
  have hΦ_bdd : ∀ F N, BddAbove {x : ℝ | ∃ S : Finset ℕ, (∀ r ∈ S, N ≤ r) ∧ x = ν (F ∩ ⋃ r ∈ S, E r)} :=
    fun F N => ⟨ν F, by rintro x ⟨S, _, rfl⟩; exact hν_mono _ _ Set.inter_subset_left⟩
  have hΦ_nn : ∀ F N, 0 ≤ Φ F N := fun F N =>
    le_csSup (hΦ_bdd F N) ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), by simp [hν_empty]⟩
  have hΦ_le : ∀ F N, Φ F N ≤ ν F := fun F N =>
    csSup_le (hΦ_ne F N) (by rintro x ⟨S, _, rfl⟩; exact hν_mono _ _ Set.inter_subset_left)
  have hΦ_anti : ∀ F M N, M ≤ N → Φ F N ≤ Φ F M := fun F M N hMN =>
    csSup_le_csSup (hΦ_bdd F M) (hΦ_ne F N) (by rintro x ⟨S, hS, rfl⟩; exact ⟨S, fun r hr => hMN.trans (hS r hr), rfl⟩)
  have hL_ne : ∀ F, {x : ℝ | ∃ N : ℕ, x = Φ F N}.Nonempty := fun F => ⟨Φ F 0, 0, rfl⟩
  have hL_bdd : ∀ F, BddBelow {x : ℝ | ∃ N : ℕ, x = Φ F N} :=
    fun F => ⟨0, by rintro x ⟨N, rfl⟩; exact hΦ_nn F N⟩
  have hL_nn : ∀ F, 0 ≤ L F := fun F => le_csInf (hL_ne F) (by rintro x ⟨N, rfl⟩; exact hΦ_nn F N)
  have hL_le_Φ : ∀ F N, L F ≤ Φ F N := fun F N => csInf_le (hL_bdd F) ⟨N, rfl⟩
  have hL_le_ν : ∀ F, L F ≤ ν F := fun F => (hL_le_Φ F 0).trans (hΦ_le F 0)
  have hL_univ : 0 < L Set.univ := by
    refine lt_of_lt_of_le hδ0 (le_csInf (hL_ne Set.univ) ?_)
    rintro x ⟨N, rfl⟩
    refine (hE N).trans (le_csSup (hΦ_bdd Set.univ N) ⟨{N}, fun r hr => by rw [mem_singleton.mp hr], ?_⟩)
    simp
  -- Key inductive step: `0 < L F → ∀ N0, ∃ r ≥ N0, 0 < L (F ∩ E r)`
  have hstep : ∀ (F : Set ℕ), 0 < L F → ∀ N0 : ℕ, ∃ r : ℕ, N0 ≤ r ∧ 0 < L (F ∩ E r) := by
    intro F hLF N0
    by_contra hall
    push Not at hall
    set ε : ℝ := L F / 4
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨x1, ⟨N1', rfl⟩, hx1⟩ := exists_lt_of_csInf_lt (hL_ne F) (show L F < L F + ε by linarith)
    set N1 := max N0 N1'
    have hΦ1 : Φ F N1 < L F + ε := lt_of_le_of_lt (hΦ_anti F N1' N1 (le_max_right _ _)) hx1
    obtain ⟨xS, ⟨S, hS_ge, rfl⟩, hxS⟩ := exists_lt_of_lt_csSup (hΦ_ne F N1)
      (lt_of_lt_of_le (show L F - ε < L F by linarith) (hL_le_Φ F N1))
    have hS_ne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp] at hxS
      have h0 : ν (F ∩ ⋃ r ∈ (∅ : Finset ℕ), E r) = 0 := by simp [hν_empty]
      dsimp only [ε] at hxS; linarith
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
    have hex_Nr : ∀ r : ℕ, ∃ Nr : ℕ, r ∈ S → Φ (F ∩ E r) Nr < ε / (S.card : ℝ) := by
      intro r
      by_cases hr : r ∈ S
      · have hLr0 : L (F ∩ E r) ≤ 0 := hall r ((le_max_left _ _).trans (hS_ge r hr))
        obtain ⟨xr, ⟨Nr, rfl⟩, hxr⟩ := exists_lt_of_csInf_lt (hL_ne (F ∩ E r))
          (lt_of_le_of_lt hLr0 (div_pos hε hScard_pos))
        exact ⟨Nr, fun _ => hxr⟩
      · exact ⟨0, fun h => absurd h hr⟩
    choose Nf hNf using hex_Nr
    set M := max N1 (S.sup Nf)
    obtain ⟨xT, ⟨T, hT_ge, rfl⟩, hxT⟩ := exists_lt_of_lt_csSup (hΦ_ne F M)
      (lt_of_lt_of_le (show L F - ε < L F by linarith) (hL_le_Φ F M))
    set A := F ∩ ⋃ r ∈ S, E r
    set B := F ∩ ⋃ t ∈ T, E t
    have hAB_un : A ∪ B = F ∩ ⋃ u ∈ S ∪ T, E u := by
      ext x; simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_union]
      constructor
      · rintro (⟨hxF, i, hi, hxE⟩ | ⟨hxF, i, hi, hxE⟩)
        · exact ⟨hxF, i, Or.inl hi, hxE⟩
        · exact ⟨hxF, i, Or.inr hi, hxE⟩
      · rintro ⟨hxF, i, hi | hi, hxE⟩
        · exact Or.inl ⟨hxF, i, hi, hxE⟩
        · exact Or.inr ⟨hxF, i, hi, hxE⟩
    have hν_un : ν (A ∪ B) < L F + ε := by
      rw [hAB_un]
      have hle : ν (F ∩ ⋃ u ∈ S ∪ T, E u) ≤ Φ F N1 :=
        le_csSup (hΦ_bdd F N1) ⟨S ∪ T, fun u hu => by
          rcases mem_union.mp hu with huS | huT
          · exact hS_ge u huS
          · exact (le_max_left _ _).trans (hT_ge u huT), rfl⟩
      linarith
    have hν_int_gt : ε < ν (A ∩ B) := by
      have hadd := hν_add A B
      dsimp only [ε] at hxS hxT hν_un ⊢
      linarith
    have hAB_int : A ∩ B = ⋃ r ∈ S, ((F ∩ E r) ∩ ⋃ t ∈ T, E t) := by
      ext x; simp only [A, B, Set.mem_inter_iff, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨hxF, r, hr, hxEr⟩, ⟨_, t, ht, hxEt⟩⟩
        exact ⟨r, hr, ⟨hxF, hxEr⟩, t, ht, hxEt⟩
      · rintro ⟨r, hr, ⟨hxF, hxEr⟩, t, ht, hxEt⟩
        exact ⟨⟨hxF, r, hr, hxEr⟩, ⟨hxF, t, ht, hxEt⟩⟩
    have hν_int_lt : ν (A ∩ B) < ε := by
      rw [hAB_int]
      have h1 := hν_biUnion S (fun r => (F ∩ E r) ∩ ⋃ t ∈ T, E t)
      have h2 : (∑ r ∈ S, ν ((F ∩ E r) ∩ ⋃ t ∈ T, E t)) < ∑ _r ∈ S, (ε / (S.card : ℝ)) := by
        refine Finset.sum_lt_sum_of_nonempty hS_ne fun r hr => ?_
        have hle : ν ((F ∩ E r) ∩ ⋃ t ∈ T, E t) ≤ Φ (F ∩ E r) (Nf r) :=
          le_csSup (hΦ_bdd (F ∩ E r) (Nf r)) ⟨T, fun t ht =>
            le_trans (le_trans (Finset.le_sup (f := Nf) hr) (le_max_right _ _)) (hT_ge t ht), rfl⟩
        exact lt_of_le_of_lt hle (hNf r hr)
      have h3 : (∑ _r ∈ S, (ε / (S.card : ℝ))) = ε := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hScard_pos.ne']
      linarith
    linarith
  -- Recursively construct `state : ℕ → {p : ℕ × Set ℕ // 0 < L p.2}`
  let state : ℕ → {p : ℕ × Set ℕ // 0 < L p.2} := Nat.rec
    ⟨(0, Set.univ), hL_univ⟩
    (fun _ s =>
      let h := hstep s.1.2 s.2 (s.1.1 + 1)
      ⟨(Classical.choose h, s.1.2 ∩ E (Classical.choose h)), (Classical.choose_spec h).2⟩)
  let r_seq : ℕ → ℕ := fun m => (state (m + 1)).1.1
  have hr_step : ∀ m : ℕ, r_seq m + 1 ≤ r_seq (m + 1) := fun m =>
    (Classical.choose_spec (hstep (state (m + 1)).1.2 (state (m + 1)).2 ((state (m + 1)).1.1 + 1))).1
  have hr_strict : StrictMono r_seq := strictMono_nat_of_lt_succ fun m => by have := hr_step m; omega
  have hstate_eq : ∀ M : ℕ, (state M).1.2 = ⋂ m : Fin M, E (r_seq m.val) := by
    intro M
    induction M with
    | zero => ext x; simp [state]
    | succ M ih =>
      have hrec : (state (M + 1)).1.2 = (state M).1.2 ∩ E (r_seq M) := rfl
      rw [hrec, ih]
      ext x; simp only [Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2⟩ ⟨m, hm⟩
        by_cases hlt : m < M
        · exact h1 ⟨m, hlt⟩
        · have heq : m = M := by omega
          subst heq; exact h2
      · intro h
        exact ⟨fun ⟨m, hm⟩ => h ⟨m, by omega⟩, h ⟨M, by omega⟩⟩
  refine ⟨r_seq, hr_strict, fun M => ?_⟩
  rw [← hstate_eq M]
  exact lt_of_lt_of_le (state M).2 (hL_le_ν (state M).1.2)

/-! ### Infinite admissible sequence `(i + 2)!` and block partition -/

private def infAdmissible (i : ℕ) : ℕ := (i + 2).factorial

private lemma infAdmissible_strictMono : StrictMono infAdmissible := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  unfold infAdmissible
  have h1 : (i + 1 + 2).factorial = (i + 3) * (i + 2).factorial := by
    rw [show i + 1 + 2 = (i + 2) + 1 by omega, Nat.factorial_succ]
  rw [h1]
  have hpos : 0 < (i + 2).factorial := Nat.factorial_pos _
  nlinarith only [hpos]

private lemma infAdmissible_admissible {K : ℕ} (f : Fin K → ℕ) :
    Admissible (fun i => infAdmissible (f i)) := by
  intro p hp
  set Imgs := (Finset.univ : Finset (Fin K)).image (fun i => infAdmissible (f i) % p)
  have hImgs_sub_range : Imgs ⊆ Finset.range p := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hImgs_sub : Imgs ⊆ insert 0 ((Finset.range (p - 2)).image (fun j => (j + 2).factorial % p)) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    rw [mem_insert, mem_image]
    by_cases hlt : f i < p - 2
    · right; exact ⟨f i, mem_range.mpr hlt, rfl⟩
    · left
      have hp_le : p ≤ f i + 2 := by have := hp.two_le; omega
      exact (Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial hp.pos hp_le))
  have hcard_lt : Imgs.card < (Finset.range p).card := by
    have h1 : Imgs.card ≤ (insert 0 ((Finset.range (p - 2)).image (fun j => (j + 2).factorial % p))).card :=
      Finset.card_le_card hImgs_sub
    have h2 : (insert 0 ((Finset.range (p - 2)).image (fun j => (j + 2).factorial % p))).card ≤
        ((Finset.range (p - 2)).image (fun j => (j + 2).factorial % p)).card + 1 := Finset.card_insert_le _ _
    have h3 : ((Finset.range (p - 2)).image (fun j => (j + 2).factorial % p)).card ≤ (Finset.range (p - 2)).card :=
      Finset.card_image_le
    rw [Finset.card_range] at h3 ⊢
    have hp2 := hp.two_le
    omega
  have hex : ∃ x ∈ Finset.range p, x ∉ Imgs := by
    by_contra hall; push Not at hall
    have hle : (Finset.range p).card ≤ Imgs.card := Finset.card_le_card hall
    omega
  obtain ⟨x, hx_rng, hx_not⟩ := hex
  have hx_lt : x < p := mem_range.mp hx_rng
  refine ⟨p - x, fun i hdvd => ?_⟩
  apply hx_not
  refine mem_image.mpr ⟨i, mem_univ i, ?_⟩
  have hmod0 : (p - x + infAdmissible (f i)) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hlt_y : infAdmissible (f i) % p < p := Nat.mod_lt _ hp.pos
  have hsum_mod : ((p - x) % p + infAdmissible (f i) % p) % p = 0 := by
    rw [← Nat.add_mod]; exact hmod0
  by_cases hx0 : x = 0
  · subst hx0; simp at hsum_mod; exact hsum_mod
  · have hpx_lt : p - x < p := by omega
    rw [Nat.mod_eq_of_lt hpx_lt] at hsum_mod
    have hdvd2 : p ∣ (p - x) + infAdmissible (f i) % p := Nat.dvd_of_mod_eq_zero hsum_mod
    obtain ⟨q, hq⟩ := hdvd2
    have hq1 : q = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hq0 : q = 0 := by omega
        subst hq0; omega
      · have hq2 : 2 ≤ q := by omega
        nlinarith
    subst hq1; omega

private noncomputable def blockOff (r : ℕ) : ℕ := ∑ s ∈ Finset.range r, blockK s

private noncomputable def blockElem (r : ℕ) (j : Fin (blockK r)) : ℕ :=
  infAdmissible (blockOff r + j.val)

private lemma blockOff_add_lt {r1 r2 : ℕ} (hlt : r1 < r2) (j1 : Fin (blockK r1)) :
    blockOff r1 + j1.val < blockOff r2 := by
  have h1 : blockOff r1 + blockK r1 = blockOff (r1 + 1) := by
    unfold blockOff; rw [Finset.sum_range_succ]
  have h2 : blockOff (r1 + 1) ≤ blockOff r2 := by
    unfold blockOff
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  omega

private lemma blockElem_inj_sigma (R_blk : ℕ) :
    Function.Injective (fun x : (Σ r : Fin R_blk, Fin (blockK r.val)) => blockElem x.1.val x.2) := by
  rintro ⟨r1, j1⟩ ⟨r2, j2⟩ heq
  have hidx : blockOff r1.val + j1.val = blockOff r2.val + j2.val :=
    infAdmissible_strictMono.injective heq
  have hr : r1 = r2 := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := blockOff_add_lt hlt j1; omega
    · have := blockOff_add_lt hgt j2; omega
  subst hr
  have hj : j1 = j2 := Fin.ext (by omega)
  subst hj; rfl

private noncomputable def extendTuple (r_seq : ℕ → ℕ) {M : ℕ}
    (t : (m : Fin M) → Fin (blockK (r_seq m.val)))
    (j : Fin (blockK (r_seq M))) :
    (m : Fin (M + 1)) → Fin (blockK (r_seq m.val)) :=
  fun m => if hlt : m.val < M then t ⟨m.val, hlt⟩
    else Fin.cast (congrArg (fun k => blockK (r_seq k)) (show M = m.val by omega)) j

private lemma konig_extract (r_seq : ℕ → ℕ) (hr_strict : StrictMono r_seq)
    (hhit_inf : ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∀ m : Fin M, ∃ j : Fin (blockK (r_seq m.val)), (n + blockElem (r_seq m.val) j).Prime) :
    ∃ (a b : ℕ → ℕ), Function.Injective a ∧ Function.Injective b ∧
      ∀ i j : ℕ, i < j → (a i + b j).Prime := by
  classical
  let GoodTuple : (M : ℕ) → ((m : Fin M) → Fin (blockK (r_seq m.val))) → Prop := fun M t =>
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ m : Fin M, (n + blockElem (r_seq m.val) (t m)).Prime
  have hex_good : ∀ M : ℕ, ∃ t : (m : Fin M) → Fin (blockK (r_seq m.val)), GoodTuple M t := by
    intro M
    by_contra hnone
    push Not at hnone
    have hbd : ∀ t : (m : Fin M) → Fin (blockK (r_seq m.val)), ∃ Nt : ℕ,
        ∀ n : ℕ, Nt ≤ n → ∃ m : Fin M, ¬ (n + blockElem (r_seq m.val) (t m)).Prime := by
      intro t
      have ht := hnone t
      dsimp only [GoodTuple] at ht
      push Not at ht
      exact ht
    choose Nf hNf using hbd
    set Nmax := Finset.univ.sup Nf
    obtain ⟨n, hnN, hnp⟩ := hhit_inf M Nmax
    choose t ht using hnp
    obtain ⟨m, hnot⟩ := hNf t n (le_trans (Finset.le_sup (f := Nf) (mem_univ t)) hnN)
    exact hnot (ht m)
  let Extensible : (M : ℕ) → ((m : Fin M) → Fin (blockK (r_seq m.val))) → Prop := fun M t =>
    ∀ M' : ℕ, ∀ hM : M ≤ M', ∃ t' : (m : Fin M') → Fin (blockK (r_seq m.val)),
      GoodTuple M' t' ∧ ∀ m : Fin M, t' ⟨m.val, lt_of_lt_of_le m.isLt hM⟩ = t m
  have hext0 : Extensible 0 (fun m => Fin.elim0 m) := fun M' _ => by
    obtain ⟨t', ht'⟩ := hex_good M'
    exact ⟨t', ht', fun m => Fin.elim0 m⟩
  have hext_step : ∀ (M : ℕ) (t : (m : Fin M) → Fin (blockK (r_seq m.val))),
      Extensible M t →
      ∃ j : Fin (blockK (r_seq M)), Extensible (M + 1) (extendTuple r_seq t j) := by
    intro M t ht
    by_contra hnone
    push Not at hnone
    have hfail : ∀ j : Fin (blockK (r_seq M)), ∃ Mj : ℕ, ∃ hMj : M + 1 ≤ Mj,
        ∀ t' : (m : Fin Mj) → Fin (blockK (r_seq m.val)),
          GoodTuple Mj t' → ∃ m : Fin (M + 1),
            t' ⟨m.val, lt_of_lt_of_le m.isLt hMj⟩ ≠ extendTuple r_seq t j m := by
      intro j
      have hj := hnone j
      dsimp only [Extensible] at hj
      push Not at hj
      exact hj
    choose Mf hMf_ge hMf_fail using hfail
    set Mbig := max (M + 1) (Finset.univ.sup Mf)
    obtain ⟨tbig, htbig_good, htbig_ext⟩ := ht Mbig (by omega)
    let j0 : Fin (blockK (r_seq M)) := tbig ⟨M, by omega⟩
    have hMj_le : Mf j0 ≤ Mbig := le_trans (Finset.le_sup (f := Mf) (mem_univ j0)) (le_max_right _ _)
    let trestr : (m : Fin (Mf j0)) → Fin (blockK (r_seq m.val)) :=
      fun m => tbig ⟨m.val, lt_of_lt_of_le m.isLt hMj_le⟩
    have htrestr_good : GoodTuple (Mf j0) trestr := fun N => by
      obtain ⟨n, hnN, hnp⟩ := htbig_good N
      exact ⟨n, hnN, fun m => hnp ⟨m.val, lt_of_lt_of_le m.isLt hMj_le⟩⟩
    obtain ⟨m, hm_ne⟩ := hMf_fail j0 trestr htrestr_good
    apply hm_ne
    rcases m with ⟨mv, hmv⟩
    dsimp only [trestr, extendTuple]
    split_ifs with hlt
    · exact htbig_ext ⟨mv, hlt⟩
    · have heq : mv = M := by omega
      subst heq; rfl
  let branch : (M : ℕ) → {t : (m : Fin M) → Fin (blockK (r_seq m.val)) // Extensible M t} :=
    Nat.rec ⟨fun m => Fin.elim0 m, hext0⟩
      (fun M b =>
        let h := hext_step M b.1 b.2
        ⟨extendTuple r_seq b.1 (Classical.choose h), Classical.choose_spec h⟩)
  have hbranch_compat : ∀ (M1 M2 : ℕ) (h12 : M1 ≤ M2) (m : Fin M1),
      (branch M2).1 ⟨m.val, lt_of_lt_of_le m.isLt h12⟩ = (branch M1).1 m := by
    intro M1 M2 h12
    induction h12 with
    | refl => intro m; rfl
    | @step k hk ih =>
      intro m
      have hlt : m.val < k := lt_of_lt_of_le m.isLt hk
      have hrec : (branch (k + 1)).1 ⟨m.val, Nat.lt_succ_of_lt hlt⟩ = (branch k).1 ⟨m.val, hlt⟩ := by
        change extendTuple r_seq (branch k).1 _ ⟨m.val, Nat.lt_succ_of_lt hlt⟩ = _
        simp [extendTuple, hlt]
      rw [hrec]; exact ih m
  let j_seq : (m : ℕ) → Fin (blockK (r_seq m)) := fun m => (branch (m + 1)).1 ⟨m, Nat.lt_succ_self m⟩
  let a : ℕ → ℕ := fun m => blockElem (r_seq m) (j_seq m)
  have ha_strict : StrictMono a := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    dsimp only [a, blockElem]
    exact infAdmissible_strictMono (lt_of_lt_of_le (blockOff_add_lt (hr_strict (Nat.lt_succ_self m)) (j_seq m))
      (Nat.le_add_right _ _))
  have ha_prime : ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ i < M, (a i + n).Prime := by
    intro M N
    obtain ⟨t', ht'_good, ht'_ext⟩ := (branch M).2 M le_rfl
    obtain ⟨n, hnN, hnp⟩ := ht'_good N
    refine ⟨n, hnN, fun i hi => ?_⟩
    have hti : t' ⟨i, hi⟩ = j_seq i := by
      rw [ht'_ext ⟨i, hi⟩]
      dsimp only [j_seq]
      exact (hbranch_compat (i + 1) M (by omega) ⟨i, Nat.lt_succ_self i⟩)
    have hp := hnp ⟨i, hi⟩
    rw [hti, Nat.add_comm] at hp
    exact hp
  let b : ℕ → ℕ := Nat.rec 0 (fun j bj => Classical.choose (ha_prime (j + 1) (bj + 1)))
  have hb_step : ∀ j : ℕ, b j + 1 ≤ b (j + 1) ∧ ∀ i < j + 1, (a i + b (j + 1)).Prime := fun j =>
    Classical.choose_spec (ha_prime (j + 1) (b j + 1))
  have hb_strict : StrictMono b := strictMono_nat_of_lt_succ fun j => by have := (hb_step j).1; omega
  refine ⟨a, b, ha_strict.injective, hb_strict.injective, fun i j hij => ?_⟩
  have hj1 : j = (j - 1) + 1 := by omega
  rw [hj1]
  exact (hb_step (j - 1)).2 i (by omega)

/-! ### Main theorem: GRH implies infinite sumset in primes -/

theorem main_theorem (hgrh : GrhProgHyp) :
    ∃ (a b : ℕ → ℕ), Function.Injective a ∧ Function.Injective b ∧
      ∀ i j : ℕ, i < j → (a i + b j).Prime := by
  classical
  obtain ⟨δ0, hδ0, hmeas⟩ := exists_uniform_block_measure hgrh
  have hR_data : ∀ R : ℕ, ∃ X : ℕ, R ≤ X ∧ ∃ w : ℕ → ℝ,
      (∀ n, 0 ≤ w n) ∧ (∑ n ∈ Finset.Icc X (2 * X), w n) = 1 ∧
      ∀ r : Fin (R + 1), δ0 ≤ ∑ n ∈ (Finset.Icc X (2 * X)).filter
        (fun n => ∃ j : Fin (blockK r.val), (n + blockElem r.val j).Prime), w n := by
    intro R
    let hR : (Σ r : Fin (R + 1), Fin (blockK r.val)) → ℕ := fun x => blockElem x.1.val x.2
    have hinjR : Function.Injective hR := blockElem_inj_sigma (R + 1)
    have hadmR : Admissible (hR ∘ (Fintype.equivFin _).symm) := by
      let f : Fin (Fintype.card (Σ r : Fin (R + 1), Fin (blockK r.val))) → ℕ :=
        fun i => let x := (Fintype.equivFin _).symm i; blockOff x.1.val + x.2.val
      exact infAdmissible_admissible f
    exact hmeas (R + 1) (by omega) hR hinjR hadmR R
  choose XR hXR_ge wR hwR_nn hwR_sum hwR_hit using hR_data
  set U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let μR : ℕ → Set ℕ → ℝ := fun R A => ∑ n ∈ (Finset.Icc (XR R) (2 * XR R)).filter (fun n => n ∈ A), wR R n
  have hμR_nn : ∀ R A, 0 ≤ μR R A := fun R A => Finset.sum_nonneg fun n _ => hwR_nn R n
  have hμR_le1 : ∀ R A, μR R A ≤ 1 := fun R A => by
    rw [← hwR_sum R]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => hwR_nn R n
  let ν : Set ℕ → ℝ := fun A => ulim U (fun R => μR R A)
  have hν_empty : ν ∅ = 0 := by
    dsimp only [ν]
    have h0 : (fun R => μR R ∅) = fun _ => 0 := by funext R; simp [μR]
    rw [h0]; exact ulim_zero U
  have hν_nn : ∀ A, 0 ≤ ν A := fun A => ulim_nonneg U _ (fun R => hμR_nn R A) (fun R => hμR_le1 R A)
  have hν_le1 : ∀ A, ν A ≤ 1 := fun A => ulim_le_const U _ (fun R => hμR_nn R A) (fun R => hμR_le1 R A)
  have hν_mono : ∀ A B, A ⊆ B → ν A ≤ ν B := fun A B hAB =>
    ulim_mono U _ _ (fun R => hμR_nn R A) (fun R => hμR_le1 R B) fun R =>
      Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1, hAB (mem_filter.mp hn).2⟩)
        fun n _ _ => hwR_nn R n
  have hν_add : ∀ A B, ν (A ∪ B) + ν (A ∩ B) = ν A + ν B := fun A B => by
    dsimp only [ν]
    rw [← ulim_add U (fun R => μR R (A ∪ B)) (fun R => μR R (A ∩ B))
          (fun R => hμR_nn R _) (fun R => hμR_le1 R _) (fun R => hμR_nn R _) (fun R => hμR_le1 R _),
        ← ulim_add U (fun R => μR R A) (fun R => μR R B)
          (fun R => hμR_nn R _) (fun R => hμR_le1 R _) (fun R => hμR_nn R _) (fun R => hμR_le1 R _)]
    congr 1; funext R
    dsimp only [μR]
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hA : n ∈ A <;> by_cases hB : n ∈ B <;> simp [hA, hB]
  let E : ℕ → Set ℕ := fun r => {n : ℕ | ∃ j : Fin (blockK r), (n + blockElem r j).Prime}
  have hE : ∀ r : ℕ, δ0 ≤ ν (E r) := fun r => by
    refine ulim_ge_of_mem U (fun R => μR R (E r)) (fun R => hμR_le1 R (E r)) ?_
    have hatTop : {R : ℕ | r ≤ R} ∈ (Filter.atTop : Filter ℕ) := Filter.mem_atTop r
    have hU_mem : {R : ℕ | r ≤ R} ∈ U := Nat.hyperfilter_le_atTop hatTop
    refine Filter.mem_of_superset hU_mem fun R hR => ?_
    simp only [Set.mem_ofPred_eq] at hR ⊢
    dsimp only [μR]
    have hhit := hwR_hit R ⟨r, by omega⟩
    refine hhit.trans_eq ?_
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [E]
  obtain ⟨r_seq, hr_strict, hr_pos⟩ := bergelson_finitely_additive ν hν_empty hν_nn hν_le1 hν_mono hν_add E hδ0 hE
  have hhit_inf : ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∀ m : Fin M, ∃ j : Fin (blockK (r_seq m.val)), (n + blockElem (r_seq m.val) j).Prime := by
    intro M N
    have hpos := hr_pos M
    have hmem1 : {R : ℕ | 0 < μR R (⋂ m : Fin M, E (r_seq m.val))} ∈ U :=
      ulim_pos_mem U _ (fun R => hμR_nn R _) hpos
    have hmem2 : {R : ℕ | N ≤ R} ∈ U := Nat.hyperfilter_le_atTop (Filter.mem_atTop N)
    obtain ⟨R, hR1, hR2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hmem1 hmem2)
    simp only [Set.mem_ofPred_eq, μR] at hR1 hR2
    have hne : ((Finset.Icc (XR R) (2 * XR R)).filter (fun n => n ∈ ⋂ m : Fin M, E (r_seq m.val))).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hR1
      linarith
    obtain ⟨n, hn⟩ := hne
    obtain ⟨hnI, hnE⟩ := mem_filter.mp hn
    have hNn : N ≤ n := le_trans (hR2.trans (hXR_ge R)) (mem_Icc.mp hnI).1
    exact ⟨n, hNn, fun m => Set.mem_iInter.mp hnE m⟩
  exact konig_extract r_seq hr_strict hhit_inf

end TZPS
