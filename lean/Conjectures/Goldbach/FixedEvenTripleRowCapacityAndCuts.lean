import Mathlib

open Finset
namespace RowFilling

lemma scale {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * y = x := by
  by_cases h : y = 0
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  have hp := lt_of_le_of_ne (hx.trans hy) (Ne.symm h)
  exact ⟨x/y, div_nonneg hx hp.le, (div_le_one hp).mpr hy, div_mul_cancel₀ _ h⟩

lemma fill {h : ℕ} (G : Finset ℕ) (d : ℕ → Fin h) (c : ℕ → ℝ) (r : Fin h → ℝ)
    (hc : ∀ x ∈ G, 0 ≤ c x) (hr : ∀ j, 0 ≤ r j)
    (hrc : ∀ j, r j ≤ ∑ x ∈ G.filter (fun x => d x = j), c x) :
    ∃ u : ℕ → ℝ, (∀ x ∈ G, 0 ≤ u x ∧ u x ≤ c x) ∧
      ∀ j, (∑ x ∈ G.filter (fun x => d x = j), u x) = r j := by
  choose t ht using fun j => scale (hr j) (hrc j)
  refine ⟨fun x => t (d x) * c x, fun x hx =>
    ⟨mul_nonneg (ht _).1 (hc x hx), mul_le_of_le_one_left (hc x hx) (ht _).2.1⟩, ?_⟩
  intro j
  conv_rhs => rw [← (ht j).2.2, mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  simp only [(mem_filter.mp hi).2]

end RowFilling

theorem Conjectures.Goldbach.FixedEvenTripleRowCapacityAndCuts : (by
  classical
  exact ∀ (F G Z : Finset ℕ) (h : ℕ) (d e : ℕ → Fin h) (c b : ℕ → ℝ) (B : ℝ),
    0 < h → Disjoint F G →
    (∀ x ∈ F ∪ G, 0 ≤ c x) → (∀ z ∈ Z, 0 ≤ b z) →
    let C := fun j : Fin h => ∑ x ∈ G.filter (fun x => d x = j), c x
    let M := fun j : Fin h => ∑ z ∈ Z.filter (fun z => e z = j), b z
    let base := 6 * (∑ x ∈ F, c x)
    let limit := base + 4 * (∑ j, min (C j) (M j))
    let cut := fun S : Finset (Fin h) =>
      base + 4 * ((∑ j ∈ S, M j) + (∑ j ∈ Finset.univ \ S, C j))
    let feasible :=
      ∃ u v : ℕ → ℝ,
        (∀ x ∈ F ∪ G, 0 ≤ u x ∧ u x ≤ c x) ∧
        (∀ z ∈ Z, 0 ≤ v z ∧ v z ≤ b z) ∧
        (∀ j : Fin h, (∑ x ∈ G.filter (fun x => d x = j), u x) =
          (∑ z ∈ Z.filter (fun z => e z = j), v z)) ∧
        6 * (∑ x ∈ F, u x) + 4 * (∑ x ∈ G, u x) = B
    (feasible ↔ (0 ≤ B ∧ B ≤ limit)) ∧
    (feasible ↔ (0 ≤ B ∧ ∀ S : Finset (Fin h), B ≤ cut S)) ∧
    cut (Finset.univ.filter (fun j => M j < C j)) = limit) := by
  classical
  intro F G Z h d e c b B _ hfg hc hb C M base limit cut feasible
  let r := fun j => min (C j) (M j)
  have hr : ∀ j, 0 ≤ r j := by
    intro j
    exact le_min (sum_nonneg fun x hx => hc x (mem_union_right F (mem_filter.mp hx).1))
      (sum_nonneg fun z hz => hb z (mem_filter.mp hz).1)
  have bound : feasible ↔ 0 ≤ B ∧ B ≤ limit := by
    constructor
    · rintro ⟨u, v, hu, hv, huv, hB⟩
      rw [← hB]
      have hf : (∑ x ∈ F, u x) ≤ ∑ x ∈ F, c x :=
        sum_le_sum fun x hx => (hu x (mem_union_left G hx)).2
      have hg : (∑ x ∈ G, u x) ≤ ∑ j, r j := by
        rw [← sum_fiberwise G d u]
        refine sum_le_sum fun j _ => le_min ?_ ?_
        · exact sum_le_sum fun x hx => (hu x (mem_union_right F (mem_filter.mp hx).1)).2
        · rw [huv j]
          exact sum_le_sum fun x hx => (hv x (mem_filter.mp hx).1).2
      exact ⟨add_nonneg
        (mul_nonneg (by norm_num) (sum_nonneg fun x hx => (hu x (mem_union_left G hx)).1))
        (mul_nonneg (by norm_num) (sum_nonneg fun x hx => (hu x (mem_union_right F hx)).1)), add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num))
          (mul_le_mul_of_nonneg_left hg (by norm_num))⟩
    · rintro ⟨h0, hB⟩
      obtain ⟨t, ht, ht', hte⟩ := RowFilling.scale h0 hB
      obtain ⟨u, hu, hur⟩ := RowFilling.fill G d c r
        (fun x hx => hc x (mem_union_right F hx)) hr (fun _ => min_le_left _ _)
      obtain ⟨v, hv, hvr⟩ := RowFilling.fill Z e b r hb hr (fun _ => min_le_right _ _)
      let w := fun x => if x ∈ F then c x else u x
      have wf : ∀ x ∈ F, w x = c x := fun x hx => ite_eq_left hx
      have wg : ∀ x ∈ G, w x = u x :=
        fun x hx => ite_eq_right (fun hf => disjoint_left.mp hfg hf hx)
      have wr : ∀ j, (∑ x ∈ G.filter (fun x => d x = j), w x) = r j := by
        intro j
        exact (sum_congr rfl fun x hx => wg x (mem_filter.mp hx).1).trans (hur j)
      refine ⟨fun x => t * w x, fun z => t * v z, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hw : 0 ≤ w x ∧ w x ≤ c x := by
          rcases mem_union.mp hx with hf | hg
          · rw [wf x hf]
            exact ⟨hc x hx, le_rfl⟩
          · rw [wg x hg]
            exact hu x hg
        exact ⟨mul_nonneg ht hw.1, (mul_le_of_le_one_left hw.1 ht').trans hw.2⟩
      · intro z hz
        exact ⟨mul_nonneg ht (hv z hz).1,
          (mul_le_of_le_one_left (hv z hz).1 ht').trans (hv z hz).2⟩
      · intro j
        rw [← mul_sum, ← mul_sum, wr j, hvr j]
      · have gw : (∑ x ∈ G, w x) = ∑ j, r j := by
          rw [← sum_fiberwise G d w]
          exact sum_congr rfl fun j _ => wr j
        rw [← mul_sum, ← mul_sum, gw, sum_congr (s₁ := F) rfl wf, ← hte]
        change _ = t * (6 * (∑ x ∈ F, c x) + 4 * (∑ j, r j))
        ring
  let A := univ.filter fun j => M j < C j
  have opt : cut A = limit := by
    have ha : (∑ j ∈ A, M j) = ∑ j ∈ A, r j := by
      exact sum_congr rfl fun j hj => (min_eq_right (mem_filter.mp hj).2.le).symm
    have hb' : (∑ j ∈ univ \ A, C j) = ∑ j ∈ univ \ A, r j := by
      refine sum_congr rfl fun j hj => (min_eq_left (le_of_not_gt ?_)).symm
      exact fun h' => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _, h'⟩)
    unfold cut
    rw [ha, hb', add_comm (∑ j ∈ A, r j), sum_sdiff (subset_univ A)]
  refine ⟨bound, ?_, opt⟩
  rw [bound]
  refine and_congr_right fun _ => ⟨fun hB S => hB.trans ?_, fun hs => opt ▸ hs A⟩
  change base + 4 * (∑ j, r j) ≤ _
  rw [← sum_sdiff (subset_univ S) (f := r), add_comm (∑ j ∈ univ \ S, r j)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (sum_le_sum fun j _ => min_le_right _ _) (sum_le_sum fun j _ => min_le_left _ _))
    (by norm_num))
