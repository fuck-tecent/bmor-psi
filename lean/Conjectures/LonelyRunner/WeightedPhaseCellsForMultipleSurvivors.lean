import Mathlib

theorem Conjectures.LonelyRunner.WeightedPhaseCellsForMultipleSurvivors : (by
  classical
  exact
    ∀ (p n k h m : ℕ), 1 ≤ h →
      ∀ (D : Fin (n + 1) → Set (ZMod (p + 1)))
        (U : Fin m → Fin (n + 1) → Set (ZMod (p + 1)))
        (w : Fin m → ZMod (p + 1) → ℕ)
        (M : Fin m → ℕ) (C : Fin m → Fin (n + 1) → ℕ),
        (∀ s : Fin (n + 1) → ZMod (p + 1), s 0 = 0 → ∃ g, ∀ i, s i ∈ U g i) →
        (∀ g x, w g x ≤ M g) →
        (∀ g, (∑ i, C g i) + (h - 1) * M g < ∑ x, w g x) →
        (∀ g i, ∀ d ∈ D i, ∀ a ∈ U g i,
          (∑ x ∈ Finset.univ.filter (fun x : ZMod (p + 1) =>
            (d * x - a).val < k), w g x) ≤ C g i) →
        ∀ (v s : Fin (n + 1) → ZMod (p + 1)),
          v 0 = 1 → (∀ i, v i ∈ D i) →
          h ≤ (Finset.univ.filter (fun x : ZMod (p + 1) =>
            ∀ i, k ≤ (v i * x - s i).val)).card) := by
  classical
  intro p n k h m _hh D U w M C cover cap mass strip v s hv hD
  let t := fun i => s i - v i * s 0
  obtain ⟨g, hg⟩ := cover t (by simp [t, hv])
  let G := fun x : ZMod (p + 1) => ∀ i, k ≤ (v i * x - t i).val
  let B := fun i (x : ZMod (p + 1)) =>
    if (v i * x - t i).val < k then w g x else 0
  have hB (i : Fin (n + 1)) : (∑ x, B i x) ≤ C g i := by
    have hi := strip g i (v i) (hD i) (t i) (hg i)
    rw [Finset.sum_filter] at hi
    exact hi
  have hpoint (x : ZMod (p + 1)) :
      w g x ≤ (∑ i, B i x) + (if G x then M g else 0) := by
    by_cases hx : G x
    · simp only [hx, ↓reduceIte]
      exact (cap g x).trans (Nat.le_add_left _ _)
    · change ¬ ∀ i, k ≤ (v i * x - t i).val at hx
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      have hle : B i x ≤ ∑ j, B j x :=
        Finset.single_le_sum (f := fun j => B j x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [B, hi, ↓reduceIte] at hle
      exact hle.trans (Nat.le_add_right _ _)
  have hG : h ≤ (Finset.univ.filter G).card := by
    by_contra hlt
    have hc : (Finset.univ.filter G).card ≤ h - 1 := by omega
    apply (Nat.not_le_of_gt (mass g))
    calc
      (∑ x, w g x) ≤ ∑ x, ((∑ i, B i x) + (if G x then M g else 0)) :=
        Finset.sum_le_sum fun x _ => hpoint x
      _ = (∑ i, ∑ x, B i x) + (Finset.univ.filter G).card * M g := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_filter, Finset.sum_const,
          smul_eq_mul]
      _ ≤ (∑ i, C g i) + (h - 1) * M g :=
        Nat.add_le_add (Finset.sum_le_sum fun i _ => hB i) (Nat.mul_le_mul_right _ hc)
  refine hG.trans (Finset.card_le_card_of_injOn (fun x => x + s 0) ?_ ?_)
  · intro x hx
    have hxG : G x := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    change k ≤ (v i * (x + s 0) - s i).val
    rw [show v i * (x + s 0) - s i = v i * x - t i by dsimp [t]; ring]
    exact hxG i
  · intro x _ y _ hxy
    exact add_right_cancel hxy
