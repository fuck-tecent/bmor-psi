import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRMain

open scoped Pointwise

theorem Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2 : (letI := Classical.propDecidable;
∃ C : ℝ, C > 0 ∧ ∀ n : ℕ, n ≥ 1 → ∀ A : Finset (Fin n → ZMod 2), A.Nonempty →
  ∀ K : ℝ, K ≥ 1 →
    ((Finset.image (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) => p.1 + p.2)
      (A ×ˢ A)).card : ℝ) ≤ K * (A.card : ℝ) →
    ∃ (H : AddSubgroup (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧
      (T.card : ℝ) ≤ 2 * K ^ C ∧
      ∀ a ∈ A, ∃ t ∈ T, ∃ h ∈ H, a = t + h) := by
  classical
  refine ⟨12, by norm_num, ?_⟩
  intro n hn A hA K hK hsum
  let G := Fin n → ZMod 2
  letI : DecidableEq G := Classical.decEq G
  have hsumsets : ((↑A : Set G) + (↑A : Set G)) =
      ↑(Finset.image (fun p : G × G => p.1 + p.2) (A ×ˢ A)) := by
    ext a
    change a ∈ ((↑A : Set G) + (↑A : Set G)) ↔
      a ∈ Finset.image (fun p : G × G => p.1 + p.2) (A ×ˢ A)
    constructor
    · intro ha
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp ha
      exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
    · intro ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      exact Set.mem_add.mpr
        ⟨p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2, rfl⟩
  have hsum' : (((↑A : Set G) + (↑A : Set G)).ncard : ℝ) ≤ K * ((↑A : Set G).ncard : ℝ) := by
    rw [hsumsets, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact hsum
  obtain ⟨H, c, hc, hH, hcsize, hHsize, hcover⟩ :=
    PFR_conjecture (by exact hA) A.finite_toSet hsum'
  refine ⟨H.toAddSubgroup, hc.toFinset, ?_, ?_, ?_⟩
  · change (H : Set G).ncard ≤ A.card
    simpa only [Set.ncard_coe_finset] using hHsize
  · rw [← Set.ncard_eq_toFinset_card c hc]
    exact hcsize.le
  · intro x hx
    obtain ⟨t, ht, h, hh, rfl⟩ := Set.mem_add.mp (hcover hx)
    exact ⟨t, (hc.mem_toFinset).mpr ht, h, hh, rfl⟩
