import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Degree

/-!
Labelled version of the degree method.

Members are pairs `(T, L)` with `L ⊆ T`; we bound the number of distinct labels `L` of present
members.  Only members whose label is not inside `W` contribute to the conditional expectation
at `W`; members with label inside `W` contribute at most `2 ^ |W|` labels deterministically.
-/

namespace PliegoProb

open Finset

/-- Labels of present members containing `W`. -/
def lset (M : Finset (Finset ℕ × Finset ℕ)) (W S : Finset ℕ) : Finset (Finset ℕ) :=
  (M.filter (fun q => W ⊆ q.1 ∧ q.1 ⊆ S)).image Prod.snd

/-- Restricted extensions of `W`: `T \ W` for members `T ⊇ W` whose label is not inside `W`. -/
def lext (M : Finset (Finset ℕ × Finset ℕ)) (W : Finset ℕ) : Finset (Finset ℕ) :=
  (M.filter (fun q => W ⊆ q.1 ∧ ¬ q.2 ⊆ W)).image (fun q => q.1 \ W)

/-- The labelled bad event at `W`. -/
def lbadAt (M : Finset (Finset ℕ × Finset ℕ)) (K : ℕ) (W S : Finset ℕ) : Prop :=
  W ⊆ S ∧ ∃ H ∈ (lext M W).powersetCard (K + 1),
    (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S

/-- The labelled degree bound recursion. -/
def lBound (K s : ℕ) : ℕ → ℕ
  | 0 => 2 ^ s
  | i + 1 => 2 ^ s + K * s * lBound K s i

/-- Restricted conditional expectation. -/
noncomputable def lpexp (p : ℕ → ℝ) (M : Finset (Finset ℕ × Finset ℕ)) (W : Finset ℕ) : ℝ :=
  ∑ q ∈ M.filter (fun q => W ⊆ q.1 ∧ ¬ q.2 ⊆ W), ∏ x ∈ q.1 \ W, p x

section Det

variable (M : Finset (Finset ℕ × Finset ℕ)) (s : ℕ)

/-- Labels inside `W` are few. -/
lemma card_inner_labels_le (hs : ∀ q ∈ M, q.1.card ≤ s) (W S : Finset ℕ) :
    ((M.filter (fun q => W ⊆ q.1 ∧ q.1 ⊆ S ∧ q.2 ⊆ W)).image Prod.snd).card ≤ 2 ^ s := by
  classical
  by_cases hW : W.card ≤ s
  · calc _ ≤ W.powerset.card := by
          apply Finset.card_le_card
          intro L hL
          rw [Finset.mem_image] at hL
          obtain ⟨q, hq, rfl⟩ := hL
          rw [Finset.mem_powerset]
          exact (Finset.mem_filter.mp hq).2.2.2
      _ = 2 ^ W.card := Finset.card_powerset W
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hW
  · have : M.filter (fun q => W ⊆ q.1 ∧ q.1 ⊆ S ∧ q.2 ⊆ W) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq h
      exact hW ((Finset.card_le_card h.1).trans (hs q hq))
    rw [this]; simp

/-- Deterministic labelled degree bound. -/
theorem lset_card_le_of_good (hs : ∀ q ∈ M, q.1.card ≤ s) (hL : ∀ q ∈ M, q.2 ⊆ q.1) (K : ℕ)
    (S : Finset ℕ) (hgood : ∀ W : Finset ℕ, W.Nonempty → ¬ lbadAt M K W S) :
    ∀ i : ℕ, ∀ W : Finset ℕ, W.Nonempty → s ≤ W.card + i → (lset M W S).card ≤ lBound K s i := by
  classical
  intro i
  induction i with
  | zero =>
    intro W _ hW
    have hsub : lset M W S ⊆
        (M.filter (fun q => W ⊆ q.1 ∧ q.1 ⊆ S ∧ q.2 ⊆ W)).image Prod.snd := by
      intro L hL'
      rw [lset, Finset.mem_image] at hL'
      obtain ⟨q, hq, rfl⟩ := hL'
      rw [Finset.mem_filter] at hq
      have heq : W = q.1 := Finset.eq_of_subset_of_card_le hq.2.1 ((hs q hq.1).trans (by omega))
      refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq.1, hq.2.1, hq.2.2, ?_⟩, rfl⟩
      rw [heq]; exact hL q hq.1
    exact (Finset.card_le_card hsub).trans (card_inner_labels_le M s hs W S)
  | succ i ih =>
    intro W hWne hW
    by_cases hWS : W ⊆ S
    swap
    · have : lset M W S = ∅ := by
        rw [lset, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
        intro q _ h
        exact hWS (h.1.trans h.2)
      rw [this]; exact Nat.zero_le _
    let G := (lext M W).filter (fun T => T ⊆ S)
    have hGs : ∀ T ∈ G, T.card ≤ s := by
      intro T hT
      rw [Finset.mem_filter, lext, Finset.mem_image] at hT
      obtain ⟨⟨q, hq, rfl⟩, _⟩ := hT
      rw [Finset.mem_filter] at hq
      exact (Finset.card_le_card Finset.sdiff_subset).trans (hs q hq.1)
    rcases disj_or_transversal s K G hGs with ⟨H, hHG, hHc, hHd, _⟩ | ⟨Z, hZc, hZ⟩
    · exfalso
      apply hgood W hWne
      refine ⟨hWS, H, ?_, hHd, ?_⟩
      · rw [Finset.mem_powersetCard]
        exact ⟨fun T hT => (Finset.mem_filter.mp (hHG hT)).1, hHc⟩
      · intro T hT; exact (Finset.mem_filter.mp (hHG hT)).2
    · have hsplit : lset M W S ⊆
          ((M.filter (fun q => W ⊆ q.1 ∧ q.1 ⊆ S ∧ q.2 ⊆ W)).image Prod.snd) ∪
            (Z \ W).biUnion (fun z => lset M (insert z W) S) := by
        intro L hL'
        rw [lset, Finset.mem_image] at hL'
        obtain ⟨q, hq, rfl⟩ := hL'
        rw [Finset.mem_filter] at hq
        by_cases hqW : q.2 ⊆ W
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq.1, hq.2.1, hq.2.2, hqW⟩, rfl⟩)
        · apply Finset.mem_union_right
          have hmem : q.1 \ W ∈ G := by
            rw [Finset.mem_filter, lext, Finset.mem_image]
            exact ⟨⟨q, Finset.mem_filter.mpr ⟨hq.1, hq.2.1, hqW⟩, rfl⟩,
              Finset.sdiff_subset.trans hq.2.2⟩
          have hne : (q.1 \ W).Nonempty := by
            rw [Finset.not_subset] at hqW
            obtain ⟨x, hx, hxW⟩ := hqW
            exact ⟨x, Finset.mem_sdiff.mpr ⟨hL q hq.1 hx, hxW⟩⟩
          obtain ⟨z, hz⟩ := hZ _ hmem hne
          rw [Finset.mem_inter, Finset.mem_sdiff] at hz
          rw [Finset.mem_biUnion]
          refine ⟨z, Finset.mem_sdiff.mpr ⟨hz.2, hz.1.2⟩, ?_⟩
          rw [lset, Finset.mem_image]
          exact ⟨q, Finset.mem_filter.mpr ⟨hq.1, Finset.insert_subset hz.1.1 hq.2.1, hq.2.2⟩, rfl⟩
      have h2 : ((Z \ W).biUnion (fun z => lset M (insert z W) S)).card ≤
          K * s * lBound K s i := by
        calc _ ≤ ∑ z ∈ Z \ W, (lset M (insert z W) S).card := Finset.card_biUnion_le
          _ ≤ ∑ z ∈ Z \ W, lBound K s i := by
              apply Finset.sum_le_sum
              intro z hz
              rw [Finset.mem_sdiff] at hz
              exact ih (insert z W) (Finset.insert_nonempty z W)
                (by rw [Finset.card_insert_of_notMem hz.2]; omega)
          _ = (Z \ W).card * lBound K s i := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ K * s * lBound K s i :=
              Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.sdiff_subset).trans hZc)
      calc _ ≤ _ := Finset.card_le_card hsplit
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ 2 ^ s + K * s * lBound K s i := add_le_add (card_inner_labels_le M s hs W S) h2
        _ = lBound K s (i + 1) := rfl

/-- Deterministic count of labels of present members. -/
theorem card_labels_le (hs : ∀ q ∈ M, q.1.card ≤ s) (hL : ∀ q ∈ M, q.2 ⊆ q.1)
    (hM0 : ∀ q ∈ M, q.1.Nonempty) (K k : ℕ) (S : Finset ℕ)
    (hgood : ∀ W : Finset ℕ, W.Nonempty → ¬ lbadAt M K W S)
    (hdisj : ¬ ∃ H ∈ (M.image Prod.fst).powersetCard (k + 1),
        (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S) :
    ((M.filter (fun q => q.1 ⊆ S)).image Prod.snd).card ≤ k * s * lBound K s s := by
  classical
  let G := (M.image Prod.fst).filter (fun T => T ⊆ S)
  have hGs : ∀ T ∈ G, T.card ≤ s := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_image] at hT
    obtain ⟨⟨q, hq, rfl⟩, _⟩ := hT
    exact hs q hq
  rcases disj_or_transversal s k G hGs with ⟨H, hHG, hHc, hHd, _⟩ | ⟨Z, hZc, hZ⟩
  · exfalso
    apply hdisj
    refine ⟨H, ?_, hHd, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨fun T hT => (Finset.mem_filter.mp (hHG hT)).1, hHc⟩
    · intro T hT; exact (Finset.mem_filter.mp (hHG hT)).2
  · have hsplit : (M.filter (fun q => q.1 ⊆ S)).image Prod.snd ⊆
        Z.biUnion (fun z => lset M {z} S) := by
      intro L hL'
      rw [Finset.mem_image] at hL'
      obtain ⟨q, hq, rfl⟩ := hL'
      rw [Finset.mem_filter] at hq
      have hmem : q.1 ∈ G :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q, hq.1, rfl⟩, hq.2⟩
      obtain ⟨z, hz⟩ := hZ _ hmem (hM0 q hq.1)
      rw [Finset.mem_inter] at hz
      rw [Finset.mem_biUnion]
      refine ⟨z, hz.2, ?_⟩
      rw [lset, Finset.mem_image]
      exact ⟨q, Finset.mem_filter.mpr ⟨hq.1, Finset.singleton_subset_iff.mpr hz.1, hq.2⟩, rfl⟩
    calc _ ≤ _ := Finset.card_le_card hsplit
      _ ≤ ∑ z ∈ Z, (lset M {z} S).card := Finset.card_biUnion_le
      _ ≤ ∑ z ∈ Z, lBound K s s := by
          apply Finset.sum_le_sum
          intro z _
          exact lset_card_le_of_good M s hs hL K S hgood s {z} (Finset.singleton_nonempty z)
            (by rw [Finset.card_singleton]; omega)
      _ = Z.card * lBound K s s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * s * lBound K s s := Nat.mul_le_mul_right _ hZc

end Det

section LProb

variable {U : Finset ℕ} {p : ℕ → ℝ}

lemma sum_lext_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (M : Finset (Finset ℕ × Finset ℕ))
    (W : Finset ℕ) : ∑ T ∈ lext M W, ∏ x ∈ T, p x ≤ lpexp p M W := by
  classical
  unfold lext lpexp
  exact Finset.sum_image_le_of_nonneg (fun T _ => Finset.prod_nonneg (fun x _ => (hp x).1))

theorem prob_lbadAt_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (M : Finset (Finset ℕ × Finset ℕ))
    (hM : ∀ q ∈ M, q.1 ⊆ U) (K : ℕ) (W : Finset ℕ) (hWU : W ⊆ U) (ρ : ℝ)
    (hρ : lpexp p M W ≤ ρ) :
    prob U p (lbadAt M K W) ≤ (∏ x ∈ W, p x) * (ρ ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
  classical
  have hG : ∀ T ∈ lext M W, T ⊆ U := by
    intro T hT
    rw [lext, Finset.mem_image] at hT
    obtain ⟨q, hq, rfl⟩ := hT
    exact Finset.sdiff_subset.trans (hM q (Finset.mem_filter.mp hq).1)
  have hGW : ∀ T ∈ lext M W, Disjoint T W := by
    intro T hT
    rw [lext, Finset.mem_image] at hT
    obtain ⟨q, _, rfl⟩ := hT
    exact Finset.sdiff_disjoint
  have h := prob_fixed_disjoint_family_le hp W hWU (lext M W) hG hGW (K + 1)
  have hpW : 0 ≤ ∏ x ∈ W, p x := Finset.prod_nonneg (fun x _ => (hp x).1)
  have hs0 : 0 ≤ ∑ T ∈ lext M W, ∏ x ∈ T, p x :=
    Finset.sum_nonneg (fun T _ => Finset.prod_nonneg (fun x _ => (hp x).1))
  have hfac : (0 : ℝ) < (K + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine (le_of_eq_of_le ?_ h).trans ?_
  · rfl
  · apply mul_le_mul_of_nonneg_left _ hpW
    apply div_le_div_of_nonneg_right _ hfac.le
    exact pow_le_pow_left₀ hs0 ((sum_lext_le hp M W).trans hρ) _

/-- **Upper tail of label counts.** -/
theorem prob_labels_large_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (M : Finset (Finset ℕ × Finset ℕ))
    (V : Finset ℕ) (hVU : V ⊆ U) (hM : ∀ q ∈ M, q.1 ⊆ V) (hM0 : ∀ q ∈ M, q.1.Nonempty) (hL : ∀ q ∈ M, q.2 ⊆ q.1)
    (s : ℕ) (hs : ∀ q ∈ M, q.1.card ≤ s) (K k : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ W ⊆ V, W.Nonempty → W.card ≤ s → lpexp p M W ≤ ρ) :
    prob U p (fun S => k * s * lBound K s s < ((M.filter (fun q => q.1 ⊆ S)).image Prod.snd).card) ≤
      (∑ T ∈ M.image Prod.fst, ∏ x ∈ T, p x) ^ (k + 1) / ((k + 1).factorial : ℝ) +
        (∑ j ∈ Finset.range s, (∑ x ∈ V, p x) ^ (j + 1)) *
          (ρ ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
  classical
  let 𝒲 := V.powerset.filter (fun W => W.Nonempty ∧ W.card ≤ s)
  have hMU : ∀ q ∈ M, q.1 ⊆ U := fun q hq => (hM q hq).trans hVU
  have hF : ∀ T ∈ M.image Prod.fst, T ⊆ U := by
    intro T hT
    rw [Finset.mem_image] at hT
    obtain ⟨q, hq, rfl⟩ := hT
    exact hMU q hq
  have hcover : ∀ S, S ⊆ U →
      k * s * lBound K s s < ((M.filter (fun q => q.1 ⊆ S)).image Prod.snd).card →
      (∃ H ∈ (M.image Prod.fst).powersetCard (k + 1),
        (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S) ∨
      ∃ W ∈ 𝒲, lbadAt M K W S := by
    intro S _ hlt
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hgood : ∀ W : Finset ℕ, W.Nonempty → ¬ lbadAt M K W S := by
      intro W hWne hbad
      have hWS : W ⊆ S := hbad.1
      obtain ⟨H, hH, _, _⟩ := hbad.2
      rw [Finset.mem_powersetCard] at hH
      have hHne : H.Nonempty := by
        rw [← Finset.card_pos, hH.2]; exact Nat.succ_pos K
      obtain ⟨T, hT⟩ := hHne
      have hT' := hH.1 hT
      rw [lext, Finset.mem_image] at hT'
      obtain ⟨q, hq, _⟩ := hT'
      rw [Finset.mem_filter] at hq
      have hcard : W.card ≤ s := (Finset.card_le_card hq.2.1).trans (hs q hq.1)
      apply h2 W _ hbad
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hq.2.1.trans (hM q hq.1), hWne, hcard⟩
    have := card_labels_le M s hs hL hM0 K k S hgood
      (by
        rintro ⟨H, hH, hd, hsub⟩
        obtain ⟨T, hT, hTS⟩ := h1 H hH hd
        exact hTS (hsub T hT))
    omega
  calc _ ≤ prob U p (fun S => (∃ H ∈ (M.image Prod.fst).powersetCard (k + 1),
          (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S) ∨
          ∃ W ∈ 𝒲, lbadAt M K W S) := prob_mono hp _ _ hcover
    _ ≤ prob U p (fun S => ∃ H ∈ (M.image Prod.fst).powersetCard (k + 1),
          (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S) +
        prob U p (fun S => ∃ W ∈ 𝒲, lbadAt M K W S) := by
          have := prob_exists_le (U := U) hp (Finset.univ : Finset Bool)
            (fun b S => if b then (∃ H ∈ (M.image Prod.fst).powersetCard (k + 1),
              (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S)
              else ∃ W ∈ 𝒲, lbadAt M K W S)
          simp only [Finset.mem_univ, true_and, Fintype.sum_bool, ite_true] at this
          refine le_trans (prob_mono hp _ _ ?_) (this.trans (le_of_eq ?_))
          · intro S _ h
            rcases h with h | h
            · exact ⟨true, by simpa using h⟩
            · exact ⟨false, by simpa using h⟩
          · simp
    _ ≤ _ := by
        apply add_le_add (prob_disjoint_family_le hp (M.image Prod.fst) hF (k + 1))
        calc _ ≤ ∑ W ∈ 𝒲, prob U p (lbadAt M K W) := prob_exists_le hp 𝒲 _
          _ ≤ ∑ W ∈ 𝒲, (∏ x ∈ W, p x) * (ρ ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
              apply Finset.sum_le_sum
              intro W hW
              rw [Finset.mem_filter, Finset.mem_powerset] at hW
              exact prob_lbadAt_le hp M hMU K W (hW.1.trans hVU) ρ (hρ W hW.1 hW.2.1 hW.2.2)
          _ = (∑ W ∈ 𝒲, ∏ x ∈ W, p x) * (ρ ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
              rw [Finset.sum_mul]
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_right (sum_small_subsets_le (U := V) hp s)
              positivity

end LProb

end PliegoProb
