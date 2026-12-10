import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Janson

/-!
Upper tail of subset counts via disjoint families and bounded degrees (P5, abstract part).

If every nonempty `W` has small conditional expectation `Σ_{T ⊋ W} p(T \ W) ≤ ρ`, then with high
probability every present `W` lies in a bounded number of present members, and the count of
present members is at most `k * s * D` unless `k + 1` pairwise disjoint members are present.
-/

namespace PliegoProb

open Finset

/-! ### A combinatorial dichotomy -/

/-- Either `K + 1` pairwise disjoint nonempty members exist, or a set of size at most `K * s`
meets every nonempty member. -/
theorem disj_or_transversal (s : ℕ) (K : ℕ) (G : Finset (Finset ℕ))
    (hs : ∀ T ∈ G, T.card ≤ s) :
    (∃ H ⊆ G, H.card = K + 1 ∧ (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T.Nonempty) ∨
      ∃ Z : Finset ℕ, Z.card ≤ K * s ∧ ∀ T ∈ G, T.Nonempty → (T ∩ Z).Nonempty := by
  classical
  induction K generalizing G with
  | zero =>
    by_cases h : ∃ T ∈ G, T.Nonempty
    · obtain ⟨T, hT, hne⟩ := h
      left
      refine ⟨{T}, by simpa using hT, by simp, by simp, ?_⟩
      intro T' hT'
      rw [Finset.mem_singleton] at hT'
      rw [hT']; exact hne
    · right
      refine ⟨∅, by simp, ?_⟩
      intro T hT hne
      exact absurd ⟨T, hT, hne⟩ h
  | succ K ih =>
    by_cases h : ∃ T ∈ G, T.Nonempty
    · obtain ⟨T0, hT0, hne0⟩ := h
      let G' := G.filter (fun T => Disjoint T0 T)
      have hs' : ∀ T ∈ G', T.card ≤ s := fun T hT => hs T (Finset.mem_filter.mp hT).1
      rcases ih G' hs' with ⟨H, hHG, hHc, hHd, hHne⟩ | ⟨Z, hZc, hZ⟩
      · left
        have hT0H : T0 ∉ H := by
          intro hm
          have := (Finset.mem_filter.mp (hHG hm)).2
          rw [Finset.disjoint_self_iff_empty] at this
          rw [this] at hne0
          exact Finset.not_nonempty_empty hne0
        refine ⟨insert T0 H, ?_, ?_, ?_, ?_⟩
        · intro T hT
          rw [Finset.mem_insert] at hT
          rcases hT with rfl | hT
          · exact hT0
          · exact (Finset.mem_filter.mp (hHG hT)).1
        · rw [Finset.card_insert_of_notMem hT0H, hHc]
        · rw [Finset.coe_insert]
          refine hHd.insert ?_
          intro T hT _
          exact (Finset.mem_filter.mp (hHG hT)).2
        · intro T hT
          rw [Finset.mem_insert] at hT
          rcases hT with rfl | hT
          · exact hne0
          · exact hHne T hT
      · right
        refine ⟨Z ∪ T0, ?_, ?_⟩
        · calc (Z ∪ T0).card ≤ Z.card + T0.card := Finset.card_union_le _ _
            _ ≤ K * s + s := add_le_add hZc (hs T0 hT0)
            _ = (K + 1) * s := by ring
        · intro T hT hne
          by_cases hd : Disjoint T0 T
          · obtain ⟨x, hx⟩ := hZ T (Finset.mem_filter.mpr ⟨hT, hd⟩) hne
            rw [Finset.mem_inter] at hx
            exact ⟨x, Finset.mem_inter.mpr ⟨hx.1, Finset.mem_union_left _ hx.2⟩⟩
          · rw [Finset.not_disjoint_iff] at hd
            obtain ⟨x, hx0, hxT⟩ := hd
            exact ⟨x, Finset.mem_inter.mpr ⟨hxT, Finset.mem_union_right _ hx0⟩⟩
    · right
      refine ⟨∅, by simp, ?_⟩
      intro T hT hne
      exact absurd ⟨T, hT, hne⟩ h

/-! ### Degrees -/

/-- Number of members of `F` containing `W` and contained in `S`. -/
def deg (F : Finset (Finset ℕ)) (W S : Finset ℕ) : ℕ :=
  (F.filter (fun T => W ⊆ T ∧ T ⊆ S)).card

/-- The extension family of `W`: the sets `T \ W` for members `T ⊋ W`. -/
def ext (F : Finset (Finset ℕ)) (W : Finset ℕ) : Finset (Finset ℕ) :=
  (F.filter (fun T => W ⊂ T)).image (fun T => T \ W)

/-- The bad event at `W`: `W` is present together with `K + 1` pairwise disjoint present
extensions. -/
def badAt (F : Finset (Finset ℕ)) (K : ℕ) (W S : Finset ℕ) : Prop :=
  W ⊆ S ∧ ∃ H ∈ (ext F W).powersetCard (K + 1),
    (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S

/-- The degree bound recursion. -/
def degBound (K s : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => 1 + K * s * degBound K s i

lemma deg_le_one_of_card (F : Finset (Finset ℕ)) (s : ℕ) (hs : ∀ T ∈ F, T.card ≤ s)
    (W S : Finset ℕ) (hW : s ≤ W.card) : deg F W S ≤ 1 := by
  classical
  unfold deg
  apply Finset.card_le_one.mpr
  intro T hT T' hT'
  rw [Finset.mem_filter] at hT hT'
  have e1 : W = T := Finset.eq_of_subset_of_card_le hT.2.1 ((hs T hT.1).trans hW)
  have e2 : W = T' := Finset.eq_of_subset_of_card_le hT'.2.1 ((hs T' hT'.1).trans hW)
  rw [← e1, ← e2]

/-- Deterministic degree bound: if no nonempty `W` is bad, every nonempty `W` has
degree at most `degBound K s (s - |W|)`. -/
theorem deg_le_of_good (F : Finset (Finset ℕ)) (s K : ℕ) (hs : ∀ T ∈ F, T.card ≤ s)
    (S : Finset ℕ) (hgood : ∀ W : Finset ℕ, W.Nonempty → ¬ badAt F K W S) :
    ∀ i : ℕ, ∀ W : Finset ℕ, W.Nonempty → s ≤ W.card + i → deg F W S ≤ degBound K s i := by
  classical
  intro i
  induction i with
  | zero =>
    intro W _ hW
    exact deg_le_one_of_card F s hs W S (by simpa using hW)
  | succ i ih =>
    intro W hWne hW
    by_cases hWS : W ⊆ S
    swap
    · have : deg F W S = 0 := by
        unfold deg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro T _ h
        exact hWS (h.1.trans h.2)
      rw [this]; exact Nat.zero_le _
    -- the family of present extensions
    let G := (ext F W).filter (fun T => T ⊆ S)
    have hGs : ∀ T ∈ G, T.card ≤ s := by
      intro T hT
      rw [Finset.mem_filter, ext, Finset.mem_image] at hT
      obtain ⟨⟨T', hT', rfl⟩, _⟩ := hT
      rw [Finset.mem_filter] at hT'
      exact (Finset.card_le_card Finset.sdiff_subset).trans (hs T' hT'.1)
    rcases disj_or_transversal s K G hGs with ⟨H, hHG, hHc, hHd, _⟩ | ⟨Z, hZc, hZ⟩
    · exfalso
      apply hgood W hWne
      refine ⟨hWS, H, ?_, hHd, ?_⟩
      · rw [Finset.mem_powersetCard]
        exact ⟨fun T hT => (Finset.mem_filter.mp (hHG hT)).1, hHc⟩
      · intro T hT; exact (Finset.mem_filter.mp (hHG hT)).2
    · -- split the degree
      have hsplit : F.filter (fun T => W ⊆ T ∧ T ⊆ S) ⊆
          (F.filter (fun T => T = W)) ∪
            (Z \ W).biUnion (fun z => F.filter (fun T => insert z W ⊆ T ∧ T ⊆ S)) := by
        intro T hT
        rw [Finset.mem_filter] at hT
        by_cases hTW : T = W
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT.1, hTW⟩)
        · apply Finset.mem_union_right
          have hss : W ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hT.2.1, fun h => hTW h.symm⟩
          have hmem : T \ W ∈ G := by
            rw [Finset.mem_filter, ext, Finset.mem_image]
            exact ⟨⟨T, Finset.mem_filter.mpr ⟨hT.1, hss⟩, rfl⟩, Finset.sdiff_subset.trans hT.2.2⟩
          have hne : (T \ W).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hss.2 h)
          obtain ⟨z, hz⟩ := hZ _ hmem hne
          rw [Finset.mem_inter, Finset.mem_sdiff] at hz
          rw [Finset.mem_biUnion]
          refine ⟨z, Finset.mem_sdiff.mpr ⟨hz.2, hz.1.2⟩, Finset.mem_filter.mpr ⟨hT.1, ?_, hT.2.2⟩⟩
          exact Finset.insert_subset hz.1.1 hT.2.1
      have h1 : (F.filter (fun T => T = W)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
      have h2 : ((Z \ W).biUnion (fun z => F.filter (fun T => insert z W ⊆ T ∧ T ⊆ S))).card ≤
          K * s * degBound K s i := by
        calc _ ≤ ∑ z ∈ Z \ W, (F.filter (fun T => insert z W ⊆ T ∧ T ⊆ S)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ z ∈ Z \ W, degBound K s i := by
              apply Finset.sum_le_sum
              intro z hz
              rw [Finset.mem_sdiff] at hz
              have := ih (insert z W) (Finset.insert_nonempty z W)
                (by rw [Finset.card_insert_of_notMem hz.2]; omega)
              exact this
          _ = (Z \ W).card * degBound K s i := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ K * s * degBound K s i :=
              Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.sdiff_subset).trans hZc)
      unfold deg
      calc _ ≤ _ := Finset.card_le_card hsplit
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ 1 + K * s * degBound K s i := add_le_add h1 h2
        _ = degBound K s (i + 1) := rfl

/-- Deterministic count bound: if no nonempty `W` is bad and no `k + 1` pairwise disjoint
members are present, then at most `k * s * degBound K s (s - 1)` members are present. -/
theorem card_present_le (F : Finset (Finset ℕ)) (s K k : ℕ) (hs : ∀ T ∈ F, T.card ≤ s)
    (hF0 : ∀ T ∈ F, T.Nonempty) (S : Finset ℕ)
    (hgood : ∀ W : Finset ℕ, W.Nonempty → ¬ badAt F K W S)
    (hdisj : ¬ ∃ H ∈ F.powersetCard (k + 1),
        (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S) :
    (F.filter (fun T => T ⊆ S)).card ≤ k * s * degBound K s (s - 1) := by
  classical
  let G := F.filter (fun T => T ⊆ S)
  have hGs : ∀ T ∈ G, T.card ≤ s := fun T hT => hs T (Finset.mem_filter.mp hT).1
  rcases disj_or_transversal s k G hGs with ⟨H, hHG, hHc, hHd, _⟩ | ⟨Z, hZc, hZ⟩
  · exfalso
    apply hdisj
    refine ⟨H, ?_, hHd, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨fun T hT => (Finset.mem_filter.mp (hHG hT)).1, hHc⟩
    · intro T hT; exact (Finset.mem_filter.mp (hHG hT)).2
  · have hsplit : G ⊆ Z.biUnion (fun z => F.filter (fun T => {z} ⊆ T ∧ T ⊆ S)) := by
      intro T hT
      obtain ⟨z, hz⟩ := hZ T hT (hF0 T (Finset.mem_filter.mp hT).1)
      rw [Finset.mem_inter] at hz
      rw [Finset.mem_biUnion]
      refine ⟨z, hz.2, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1, ?_,
        (Finset.mem_filter.mp hT).2⟩⟩
      exact Finset.singleton_subset_iff.mpr hz.1
    calc G.card ≤ _ := Finset.card_le_card hsplit
      _ ≤ ∑ z ∈ Z, (F.filter (fun T => {z} ⊆ T ∧ T ⊆ S)).card := Finset.card_biUnion_le
      _ ≤ ∑ z ∈ Z, degBound K s (s - 1) := by
          apply Finset.sum_le_sum
          intro z _
          exact deg_le_of_good F s K hs S hgood (s - 1) {z} (Finset.singleton_nonempty z)
            (by rw [Finset.card_singleton]; omega)
      _ = Z.card * degBound K s (s - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * s * degBound K s (s - 1) := Nat.mul_le_mul_right _ hZc

/-! ### Probability of the bad events -/

section Prob

variable {U : Finset ℕ} {p : ℕ → ℝ}

/-- Disjoint family bound with an extra fixed set `W` disjoint from all members. -/
theorem prob_fixed_disjoint_family_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (W : Finset ℕ)
    (hWU : W ⊆ U) (G : Finset (Finset ℕ)) (hG : ∀ T ∈ G, T ⊆ U) (hGW : ∀ T ∈ G, Disjoint T W)
    (k : ℕ) :
    prob U p (fun S => W ⊆ S ∧ ∃ H ∈ G.powersetCard k,
        (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S) ≤
      (∏ x ∈ W, p x) * ((∑ T ∈ G, ∏ x ∈ T, p x) ^ k / (k.factorial : ℝ)) := by
  classical
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hpW : 0 ≤ ∏ x ∈ W, p x := Finset.prod_nonneg (fun x _ => (hp x).1)
  let D := (G.powersetCard k).filter
    (fun H : Finset (Finset ℕ) => (↑H : Set (Finset ℕ)).PairwiseDisjoint id)
  have step1 : prob U p (fun S => W ⊆ S ∧ ∃ H ∈ G.powersetCard k,
        (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S) ≤
      ∑ H ∈ D, prob U p (fun S => W ∪ H.biUnion id ⊆ S) := by
    calc _ ≤ prob U p (fun S => ∃ H ∈ D, W ∪ H.biUnion id ⊆ S) := by
          apply prob_mono hp
          intro S _ ⟨hWS, H, hH, hpd, hsub⟩
          refine ⟨H, Finset.mem_filter.mpr ⟨hH, hpd⟩, ?_⟩
          apply Finset.union_subset hWS
          intro x hx
          rw [Finset.mem_biUnion] at hx
          obtain ⟨T, hT, hxT⟩ := hx
          exact hsub T hT hxT
      _ ≤ _ := prob_exists_le hp D _
  have step2 : ∀ H ∈ D, prob U p (fun S => W ∪ H.biUnion id ⊆ S) =
      (∏ x ∈ W, p x) * ∏ T ∈ H, ∏ x ∈ T, p x := by
    intro H hH
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hH
    have hsub : W ∪ H.biUnion id ⊆ U := by
      apply Finset.union_subset hWU
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨T, hT, hxT⟩ := hx
      exact hG T (hH.1.1 hT) hxT
    have hdisj : Disjoint W (H.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro T hT
      exact (hGW T (hH.1.1 hT)).symm
    unfold prob
    have hb : ∏ x ∈ H.biUnion id, p x = ∏ T ∈ H, ∏ x ∈ T, p x := Finset.prod_biUnion hH.2
    rw [← hb, ← Finset.prod_union hdisj]
    convert sum_wt_superset (p := p) _ hsub
  have step3 : ∑ H ∈ D, ∏ T ∈ H, ∏ x ∈ T, p x ≤
      ∑ H ∈ G.powersetCard k, ∏ T ∈ H, ∏ x ∈ T, p x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro H _ _
    exact Finset.prod_nonneg (fun T _ => Finset.prod_nonneg (fun x _ => (hp x).1))
  have step4 := factorial_mul_esymm_le (fun T => ∏ x ∈ T, p x)
    (fun T => Finset.prod_nonneg (fun x _ => (hp x).1)) G k
  rw [Finset.sum_congr rfl step2, ← Finset.mul_sum] at step1
  refine step1.trans (mul_le_mul_of_nonneg_left ?_ hpW)
  rw [le_div_iff₀ hfac]
  calc _ * (k.factorial : ℝ) ≤ (∑ H ∈ G.powersetCard k, ∏ T ∈ H, ∏ x ∈ T, p x) * k.factorial :=
        mul_le_mul_of_nonneg_right step3 hfac.le
    _ ≤ _ := by rw [mul_comm]; exact step4

/-- Conditional expectation of extensions of `W`. -/
noncomputable def pexp (p : ℕ → ℝ) (F : Finset (Finset ℕ)) (W : Finset ℕ) : ℝ :=
  ∑ T ∈ F.filter (fun T => W ⊂ T), ∏ x ∈ T \ W, p x

lemma sum_ext_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (F : Finset (Finset ℕ)) (W : Finset ℕ) :
    ∑ T ∈ ext F W, ∏ x ∈ T, p x ≤ pexp p F W := by
  classical
  unfold ext pexp
  exact Finset.sum_image_le_of_nonneg (fun T _ => Finset.prod_nonneg (fun x _ => (hp x).1))

/-- Probability that `W` is bad. -/
theorem prob_badAt_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (F : Finset (Finset ℕ))
    (hF : ∀ T ∈ F, T ⊆ U) (K : ℕ) (W : Finset ℕ) (hWU : W ⊆ U) (ρ : ℝ)
    (hρ : pexp p F W ≤ ρ) :
    prob U p (badAt F K W) ≤ (∏ x ∈ W, p x) * (ρ ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
  classical
  have hG : ∀ T ∈ ext F W, T ⊆ U := by
    intro T hT
    rw [ext, Finset.mem_image] at hT
    obtain ⟨T', hT', rfl⟩ := hT
    exact Finset.sdiff_subset.trans (hF T' (Finset.mem_filter.mp hT').1)
  have hGW : ∀ T ∈ ext F W, Disjoint T W := by
    intro T hT
    rw [ext, Finset.mem_image] at hT
    obtain ⟨T', _, rfl⟩ := hT
    exact Finset.sdiff_disjoint
  have h := prob_fixed_disjoint_family_le hp W hWU (ext F W) hG hGW (K + 1)
  have hpW : 0 ≤ ∏ x ∈ W, p x := Finset.prod_nonneg (fun x _ => (hp x).1)
  have hs0 : 0 ≤ ∑ T ∈ ext F W, ∏ x ∈ T, p x :=
    Finset.sum_nonneg (fun T _ => Finset.prod_nonneg (fun x _ => (hp x).1))
  have hfac : (0 : ℝ) < (K + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine (le_of_eq_of_le ?_ h).trans ?_
  · rfl
  · apply mul_le_mul_of_nonneg_left _ hpW
    apply div_le_div_of_nonneg_right _ hfac.le
    exact pow_le_pow_left₀ hs0 ((sum_ext_le hp F W).trans hρ) _

/-- Sum of `∏ p` over nonempty subsets of `U` of size at most `s`. -/
theorem sum_small_subsets_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (s : ℕ) :
    ∑ W ∈ U.powerset.filter (fun W => W.Nonempty ∧ W.card ≤ s), ∏ x ∈ W, p x ≤
      ∑ j ∈ Finset.range s, (∑ x ∈ U, p x) ^ (j + 1) := by
  classical
  have hsplit : U.powerset.filter (fun W => W.Nonempty ∧ W.card ≤ s) ⊆
      (Finset.range s).biUnion (fun j => U.powersetCard (j + 1)) := by
    intro W hW
    rw [Finset.mem_filter, Finset.mem_powerset] at hW
    rw [Finset.mem_biUnion]
    have hc : 0 < W.card := Finset.card_pos.mpr hW.2.1
    refine ⟨W.card - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_powersetCard]
    exact ⟨hW.1, by omega⟩
  calc _ ≤ ∑ W ∈ (Finset.range s).biUnion (fun j => U.powersetCard (j + 1)), ∏ x ∈ W, p x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit
          (fun W _ _ => Finset.prod_nonneg (fun x _ => (hp x).1))
    _ = ∑ j ∈ Finset.range s, ∑ W ∈ U.powersetCard (j + 1), ∏ x ∈ W, p x := by
        apply Finset.sum_biUnion
        intro i _ j _ hij
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro W hi hj
        rw [Finset.mem_powersetCard] at hi hj
        exact hij (by omega)
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        have h := factorial_mul_esymm_le p (fun x => (hp x).1) U (j + 1)
        have hf : (1 : ℝ) ≤ (j + 1).factorial := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h0 : 0 ≤ ∑ W ∈ U.powersetCard (j + 1), ∏ x ∈ W, p x :=
          Finset.sum_nonneg (fun W _ => Finset.prod_nonneg (fun x _ => (hp x).1))
        nlinarith

/-- **Upper tail of subset counts.** Let every member of `F` be a nonempty subset of `U` of size
at most `s`, and let every nonempty `W ⊆ U` of size at most `s` have conditional expectation at most
`ρ ≥ 0`. Then the probability that more than `k * s * degBound K s (s - 1)` members are present
is at most `μ^(k+1)/(k+1)! + (Σ_{j<s} (Σ_U p)^(j+1)) ρ^(K+1)/(K+1)!`. -/
theorem prob_cnt_large_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (F : Finset (Finset ℕ))
    (hF : ∀ T ∈ F, T ⊆ U) (hF0 : ∀ T ∈ F, T.Nonempty) (s : ℕ) (hs : ∀ T ∈ F, T.card ≤ s)
    (K k : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ W ⊆ U, W.Nonempty → W.card ≤ s → pexp p F W ≤ ρ) :
    prob U p (fun S => k * s * degBound K s (s - 1) < (F.filter (fun T => T ⊆ S)).card) ≤
      (∑ T ∈ F, ∏ x ∈ T, p x) ^ (k + 1) / ((k + 1).factorial : ℝ) +
        (∑ j ∈ Finset.range s, (∑ x ∈ U, p x) ^ (j + 1)) *
          (ρ ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
  classical
  let 𝒲 := U.powerset.filter (fun W => W.Nonempty ∧ W.card ≤ s)
  have hcover : ∀ S, S ⊆ U → k * s * degBound K s (s - 1) < (F.filter (fun T => T ⊆ S)).card →
      (∃ H ∈ F.powersetCard (k + 1),
        (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S) ∨
      ∃ W ∈ 𝒲, badAt F K W S := by
    intro S hSU hlt
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hgood : ∀ W : Finset ℕ, W.Nonempty → ¬ badAt F K W S := by
      intro W hWne hbad
      -- a bad `W` is a subset of `U`; its size is at most `s` since it lies in some member
      have hWS : W ⊆ S := hbad.1
      obtain ⟨H, hH, _, hHS⟩ := hbad.2
      rw [Finset.mem_powersetCard] at hH
      have hHne : H.Nonempty := by
        rw [← Finset.card_pos, hH.2]; exact Nat.succ_pos K
      obtain ⟨T, hT⟩ := hHne
      have hT' := hH.1 hT
      rw [ext, Finset.mem_image] at hT'
      obtain ⟨T', hT', _⟩ := hT'
      rw [Finset.mem_filter] at hT'
      have hcard : W.card ≤ s := (Finset.card_le_card hT'.2.1).trans (hs T' hT'.1)
      apply h2 W _ hbad
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hWS.trans hSU, hWne, hcard⟩
    have := card_present_le F s K k hs hF0 S hgood
      (by
        rintro ⟨H, hH, hd, hsub⟩
        obtain ⟨T, hT, hTS⟩ := h1 H hH hd
        exact hTS (hsub T hT))
    omega
  calc _ ≤ prob U p (fun S => (∃ H ∈ F.powersetCard (k + 1),
          (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S) ∨
          ∃ W ∈ 𝒲, badAt F K W S) := prob_mono hp _ _ hcover
    _ ≤ prob U p (fun S => ∃ H ∈ F.powersetCard (k + 1),
          (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S) +
        prob U p (fun S => ∃ W ∈ 𝒲, badAt F K W S) := by
          have := prob_exists_le (U := U) hp (Finset.univ : Finset Bool)
            (fun b S => if b then (∃ H ∈ F.powersetCard (k + 1),
              (H : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ H, T ⊆ S)
              else ∃ W ∈ 𝒲, badAt F K W S)
          simp only [Finset.mem_univ, true_and, Fintype.sum_bool, ite_true] at this
          refine le_trans (prob_mono hp _ _ ?_) (this.trans (le_of_eq ?_))
          · intro S _ h
            rcases h with h | h
            · exact ⟨true, by simpa using h⟩
            · exact ⟨false, by simpa using h⟩
          · simp
    _ ≤ _ := by
        apply add_le_add (prob_disjoint_family_le hp F hF (k + 1))
        calc _ ≤ ∑ W ∈ 𝒲, prob U p (badAt F K W) := prob_exists_le hp 𝒲 _
          _ ≤ ∑ W ∈ 𝒲, (∏ x ∈ W, p x) * (ρ ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
              apply Finset.sum_le_sum
              intro W hW
              rw [Finset.mem_filter, Finset.mem_powerset] at hW
              exact prob_badAt_le hp F hF K W hW.1 ρ (hρ W hW.1 hW.2.1 hW.2.2)
          _ = (∑ W ∈ 𝒲, ∏ x ∈ W, p x) * (ρ ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
              rw [Finset.sum_mul]
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_right (sum_small_subsets_le hp s)
              positivity

end Prob

end PliegoProb
