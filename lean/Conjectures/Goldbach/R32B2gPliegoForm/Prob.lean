import Mathlib

/-!
Finite product weights and the Erdős–Tetali disjoint family bound.
Part P1/P4 of the decomposition for `Conjectures.Goldbach.R32B2gPliegoForm`.
-/

namespace PliegoProb

open Finset

/-- Bernoulli-type inequality `s^(k+1) + (k+1) a s^k ≤ (s+a)^(k+1)` for `s, a ≥ 0`. -/
lemma pow_succ_add_ge (s a : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a) (k : ℕ) :
    s ^ (k + 1) + ((k : ℝ) + 1) * a * s ^ k ≤ (s + a) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (s + a) ^ (k + 1 + 1) = (s + a) ^ (k + 1) * (s + a) := pow_succ _ _
    rw [h1]
    have hsk : 0 ≤ s ^ k := pow_nonneg hs k
    have h2 : (s ^ (k + 1) + ((k : ℝ) + 1) * a * s ^ k) * (s + a) ≤ (s + a) ^ (k + 1) * (s + a) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h3 : s ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * a * s ^ (k + 1) ≤
        (s ^ (k + 1) + ((k : ℝ) + 1) * a * s ^ k) * (s + a) := by
      have e1 : s ^ (k + 1 + 1) = s ^ k * s * s := by ring
      have e2 : s ^ (k + 1) = s ^ k * s := by ring
      rw [e1, e2]
      push_cast
      have : 0 ≤ ((k : ℝ) + 1) * a * a * s ^ k := by positivity
      nlinarith
    linarith

/-- `k! * e_k(a) ≤ (Σ a)^k` for nonnegative weights. -/
theorem factorial_mul_esymm_le {α : Type*} [DecidableEq α] (a : α → ℝ) (ha : ∀ x, 0 ≤ a x)
    (F : Finset α) (k : ℕ) :
    (k.factorial : ℝ) * ∑ G ∈ F.powersetCard k, ∏ T ∈ G, a T ≤ (∑ T ∈ F, a T) ^ k := by
  induction F using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp
  | insert T F hT ih =>
    have hs : 0 ≤ ∑ T ∈ F, a T := Finset.sum_nonneg (fun x _ => ha x)
    cases k with
    | zero => simp
    | succ j =>
      rw [Finset.powersetCard_succ_insert hT]
      have hdisj : Disjoint (F.powersetCard (j + 1)) ((F.powersetCard j).image (insert T)) := by
        rw [Finset.disjoint_left]
        intro G hG hG'
        rw [Finset.mem_image] at hG'
        obtain ⟨H, _, rfl⟩ := hG'
        rw [Finset.mem_powersetCard] at hG
        exact hT (hG.1 (Finset.mem_insert_self T H))
      rw [Finset.sum_union hdisj]
      have hinj : Set.InjOn (insert T) ((F.powersetCard j : Finset (Finset α)) : Set (Finset α)) := by
        intro G hG H hH hGH
        rw [Finset.mem_coe, Finset.mem_powersetCard] at hG hH
        have hTG : T ∉ G := fun h => hT (hG.1 h)
        have hTH : T ∉ H := fun h => hT (hH.1 h)
        have := congrArg (fun X => X.erase T) hGH
        simpa [Finset.erase_insert hTG, Finset.erase_insert hTH] using this
      rw [Finset.sum_image hinj]
      have hprod : ∀ G ∈ F.powersetCard j, ∏ x ∈ insert T G, a x = a T * ∏ x ∈ G, a x := by
        intro G hG
        rw [Finset.mem_powersetCard] at hG
        exact Finset.prod_insert (fun h => hT (hG.1 h))
      rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum, Finset.sum_insert hT]
      have ih1 := ih (j + 1)
      have ih0 := ih j
      have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have key := pow_succ_add_ge (∑ T ∈ F, a T) (a T) hs (ha T) j
      have hb : ((j + 1).factorial : ℝ) * (a T * ∑ G ∈ F.powersetCard j, ∏ x ∈ G, a x) ≤
          ((j : ℝ) + 1) * a T * (∑ T ∈ F, a T) ^ j := by
        rw [hfac]
        have : ((j : ℝ) + 1) * (j.factorial : ℝ) * (a T * ∑ G ∈ F.powersetCard j, ∏ x ∈ G, a x) =
            ((j : ℝ) + 1) * a T * ((j.factorial : ℝ) * ∑ G ∈ F.powersetCard j, ∏ x ∈ G, a x) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left ih0 (by have := ha T; positivity)
      rw [add_comm (a T) _]
      calc ((j + 1).factorial : ℝ) * (∑ G ∈ F.powersetCard (j + 1), ∏ x ∈ G, a x +
              a T * ∑ G ∈ F.powersetCard j, ∏ x ∈ G, a x)
          = ((j + 1).factorial : ℝ) * ∑ G ∈ F.powersetCard (j + 1), ∏ x ∈ G, a x +
              ((j + 1).factorial : ℝ) * (a T * ∑ G ∈ F.powersetCard j, ∏ x ∈ G, a x) := by ring
        _ ≤ (∑ T ∈ F, a T) ^ (j + 1) + ((j : ℝ) + 1) * a T * (∑ T ∈ F, a T) ^ j := add_le_add ih1 hb
        _ ≤ _ := key

/-! ### Product weights on a finite universe -/

section Weights

variable (U : Finset ℕ) (p : ℕ → ℝ)

/-- Weight of the outcome `S ⊆ U`. -/
noncomputable def wt (S : Finset ℕ) : ℝ := (∏ x ∈ S, p x) * ∏ x ∈ U \ S, (1 - p x)

/-- Probability of an event (a predicate on outcomes). -/
noncomputable def prob (E : Finset ℕ → Prop) : ℝ := by
  classical exact ∑ S ∈ U.powerset.filter E, wt U p S

variable {U p}

lemma wt_nonneg (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (S : Finset ℕ) : 0 ≤ wt U p S := by
  unfold wt
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun x _ => (hp x).1)
  · exact Finset.prod_nonneg (fun x _ => by linarith [(hp x).2])

/-- The probability that a fixed `T ⊆ U` is contained in the random set. -/
theorem sum_wt_superset (T : Finset ℕ) (hT : T ⊆ U) :
    ∑ S ∈ U.powerset.filter (fun S => T ⊆ S), wt U p S = ∏ x ∈ T, p x := by
  classical
  let g : ℕ → ℝ := fun x => if x ∈ T then 0 else 1 - p x
  have hexp := Finset.prod_add p g U
  have hlhs : ∏ i ∈ U, (p i + g i) = ∏ x ∈ T, p x := by
    rw [← Finset.prod_sdiff hT]
    have h1 : ∏ i ∈ U \ T, (p i + g i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [Finset.mem_sdiff] at hi
      simp only [g, if_neg hi.2]; ring
    have h2 : ∏ i ∈ T, (p i + g i) = ∏ x ∈ T, p x := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [g, if_pos hi]; ring
    rw [h1, h2, one_mul]
  rw [hlhs] at hexp
  rw [hexp, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.mem_powerset] at hS
  by_cases hTS : T ⊆ S
  · rw [if_pos hTS]
    unfold wt
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_sdiff] at hi
    have : i ∉ T := fun h => hi.2 (hTS h)
    simp only [g, if_neg this]
  · rw [if_neg hTS]
    obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hTS
    have hi : i ∈ U \ S := Finset.mem_sdiff.mpr ⟨hT hiT, hiS⟩
    have : ∏ x ∈ U \ S, g x = 0 := Finset.prod_eq_zero hi (by simp only [g, if_pos hiT])
    rw [this, mul_zero]

/-- Union bound: the probability that some member of a family of events occurs is at most the
sum of the probabilities. -/
theorem prob_exists_le {ι : Type*} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (I : Finset ι)
    (E : ι → Finset ℕ → Prop) :
    prob U p (fun S => ∃ i ∈ I, E i S) ≤ ∑ i ∈ I, prob U p (E i) := by
  classical
  unfold prob
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : ∃ i ∈ I, E i S
  · rw [if_pos h]
    obtain ⟨i, hi, hE⟩ := h
    calc wt U p S = if E i S then wt U p S else 0 := by rw [if_pos hE]
      _ ≤ ∑ j ∈ I, if E j S then wt U p S else 0 := by
        apply Finset.single_le_sum (f := fun j => if E j S then wt U p S else 0)
          (fun j _ => by split_ifs <;> [exact wt_nonneg hp S; exact le_refl 0]) hi
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact wt_nonneg hp S; exact le_refl 0])

/-- Monotonicity of probability. -/
theorem prob_mono (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (E E' : Finset ℕ → Prop)
    (h : ∀ S, S ⊆ U → E S → E' S) : prob U p E ≤ prob U p E' := by
  classical
  unfold prob
  simp only [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro S hS
  rw [Finset.mem_powerset] at hS
  by_cases hE : E S
  · rw [if_pos hE, if_pos (h S hS hE)]
  · rw [if_neg hE]; split_ifs <;> [exact wt_nonneg hp S; exact le_refl 0]

/-- The Erdős–Tetali disjoint family bound: the probability that the random set contains `k`
pairwise disjoint members of a family `F` of subsets of `U` is at most `μ^k / k!`, where
`μ = Σ_{T ∈ F} ∏_{x ∈ T} p x`. -/
theorem prob_disjoint_family_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (F : Finset (Finset ℕ))
    (hF : ∀ T ∈ F, T ⊆ U) (k : ℕ) :
    prob U p (fun S => ∃ G ∈ F.powersetCard k, (G : Set (Finset ℕ)).PairwiseDisjoint id ∧
        ∀ T ∈ G, T ⊆ S) ≤
      (∑ T ∈ F, ∏ x ∈ T, p x) ^ k / (k.factorial : ℝ) := by
  classical
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  -- restrict to pairwise disjoint subfamilies
  let D := (F.powersetCard k).filter (fun G : Finset (Finset ℕ) => (↑G : Set (Finset ℕ)).PairwiseDisjoint id)
  have step1 : prob U p (fun S => ∃ G ∈ F.powersetCard k,
        (G : Set (Finset ℕ)).PairwiseDisjoint id ∧ ∀ T ∈ G, T ⊆ S) ≤
      ∑ G ∈ D, prob U p (fun S => G.biUnion id ⊆ S) := by
    calc _ ≤ prob U p (fun S => ∃ G ∈ D, G.biUnion id ⊆ S) := by
          apply prob_mono hp
          intro S _ ⟨G, hG, hpd, hsub⟩
          refine ⟨G, Finset.mem_filter.mpr ⟨hG, hpd⟩, ?_⟩
          intro x hx
          rw [Finset.mem_biUnion] at hx
          obtain ⟨T, hT, hxT⟩ := hx
          exact hsub T hT hxT
      _ ≤ _ := prob_exists_le hp D _
  have step2 : ∀ G ∈ D, prob U p (fun S => G.biUnion id ⊆ S) = ∏ T ∈ G, ∏ x ∈ T, p x := by
    intro G hG
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hG
    have hsub : G.biUnion id ⊆ U := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨T, hT, hxT⟩ := hx
      exact hF T (hG.1.1 hT) hxT
    unfold prob
    have hb : ∏ x ∈ G.biUnion id, p x = ∏ T ∈ G, ∏ x ∈ T, p x := Finset.prod_biUnion hG.2
    rw [← hb]
    convert sum_wt_superset (p := p) _ hsub
  have step3 : ∑ G ∈ D, ∏ T ∈ G, ∏ x ∈ T, p x ≤
      ∑ G ∈ F.powersetCard k, ∏ T ∈ G, ∏ x ∈ T, p x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro G _ _
    exact Finset.prod_nonneg (fun T _ => Finset.prod_nonneg (fun x _ => (hp x).1))
  have step4 := factorial_mul_esymm_le (fun T => ∏ x ∈ T, p x)
    (fun T => Finset.prod_nonneg (fun x _ => (hp x).1)) F k
  rw [Finset.sum_congr rfl step2] at step1
  rw [le_div_iff₀ hfac]
  calc _ * (k.factorial : ℝ) ≤ (∑ G ∈ F.powersetCard k, ∏ T ∈ G, ∏ x ∈ T, p x) * k.factorial :=
        mul_le_mul_of_nonneg_right (step1.trans step3) hfac.le
    _ ≤ _ := by rw [mul_comm]; exact step4

end Weights

end PliegoProb
