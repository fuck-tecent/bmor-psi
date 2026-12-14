import Mathlib

theorem Conjectures.Erdos.SmoothTriplesDyadicFibreFrechet : (by
  classical
  exact ∀ (d : ℕ), 0 < d →
    let G := UnitAddTorus (Fin d)
    ∀ (μ : MeasureTheory.Measure G), μ.IsAddHaarMeasure → MeasureTheory.IsProbabilityMeasure μ →
    ∀ (roots : ℕ → G → Finset G),
    (∀ k z x, x ∈ roots k z ↔ ((2:ℕ)^k) • x = z) →
    (∀ k z, (roots k z).Nonempty) →
    let avg := fun (E : Set G) (k : ℕ) (z : G) =>
      (((roots k z).filter (fun x => x ∈ E)).card : ℝ) / (roots k z).card
    ∀ (L B R : Set G), MeasurableSet L → MeasurableSet B → MeasurableSet R →
    (∀ u ∈ L, ∀ v ∈ B, ∀ w ∈ R, u + w ≠ v + v) →
    ∀ k : ℕ, (∫ U, (∫ V,
      max (avg L k U + avg R k V - 1) 0 * avg B (k+1) (U+V) ∂μ) ∂μ) = 0) := by
  classical
  intro d hd G μ hμ hμp roots hroots hne avg L B R hL hB hR hno k
  have hpoint : ∀ U V : G, max (avg L k U + avg R k V - 1) 0 * avg B (k+1) (U + V) = 0 := by
    intro U V
    by_cases hBn : ((roots (k+1) (U+V)).filter (fun x => x ∈ B)).Nonempty
    · obtain ⟨b, hb⟩ := hBn
      have hbB : b ∈ B := (Finset.mem_filter.mp hb).2
      have hb2 : (2:ℕ)^(k+1) • b = U + V := (hroots (k+1) (U+V) b).mp (Finset.mem_filter.mp hb).1
      let φ : G → G := fun x => b + b - x
      have hbb : (2:ℕ)^k • (b + b) = (2:ℕ)^(k+1) • b := by
        rw [nsmul_add, ← two_nsmul, ← mul_nsmul, pow_succ]
      have hφU : ∀ x ∈ roots k U, φ x ∈ roots k V := by
        intro x hx
        have hx' : (2:ℕ)^k • x = U := (hroots k U x).mp hx
        rw [hroots]
        dsimp only [φ]
        rw [nsmul_sub, hbb, hb2, hx']
        abel
      have hφV : ∀ y ∈ roots k V, φ y ∈ roots k U := by
        intro y hy
        have hy' : (2:ℕ)^k • y = V := (hroots k V y).mp hy
        rw [hroots]
        dsimp only [φ]
        rw [nsmul_sub, hbb, hb2, hy']
        abel
      have hφinv : ∀ x, φ (φ x) = x := fun x => by
        dsimp only [φ]
        exact sub_sub_cancel _ _
      have hφinj : Function.Injective φ := Function.Involutive.injective hφinv
      have himg : (roots k U).image φ = roots k V := by
        ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hφU x hx
        · intro hy
          exact ⟨φ y, hφV y hy, hφinv y⟩
      have hcard : (roots k U).card = (roots k V).card := by
        rw [← himg, Finset.card_image_of_injective _ hφinj]
      let A := (roots k U).filter (fun x => x ∈ L)
      let C := (roots k V).filter (fun x => x ∈ R)
      have hdisj : Disjoint (A.image φ) C := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy1
        have hxL : x ∈ L := (Finset.mem_filter.mp hxA).2
        have hyR : φ x ∈ R := (Finset.mem_filter.mp hy2).2
        exact hno x hxL b hbB (φ x) hyR (by dsimp only [φ]; exact add_sub_cancel _ _)
      have hsub : A.image φ ∪ C ⊆ roots k V := by
        refine Finset.union_subset ?_ (Finset.filter_subset _ _)
        intro y hy
        obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy
        exact hφU x (Finset.mem_filter.mp hxA).1
      have hbound : A.card + C.card ≤ (roots k U).card := by
        calc A.card + C.card
            = (A.image φ).card + C.card := by rw [Finset.card_image_of_injective _ hφinj]
          _ = (A.image φ ∪ C).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (roots k V).card := Finset.card_le_card hsub
          _ = (roots k U).card := hcard.symm
      have hn : (0:ℝ) < ((roots k U).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (hne k U)
      have hle : (((roots k U).filter (fun x => x ∈ L)).card : ℝ) / ((roots k U).card : ℝ)
          + (((roots k V).filter (fun x => x ∈ R)).card : ℝ) / ((roots k V).card : ℝ) ≤ 1 := by
        rw [hcard.symm, ← add_div, div_le_iff₀ hn]
        have hc : (((roots k U).filter (fun x => x ∈ L)).card : ℝ)
            + (((roots k V).filter (fun x => x ∈ R)).card : ℝ) ≤ ((roots k U).card : ℝ) := by
          exact_mod_cast hbound
        linarith
      have hmax : max (avg L k U + avg R k V - 1) 0 = 0 := by
        refine max_eq_right ?_
        dsimp only [avg]
        linarith
      rw [hmax, zero_mul]
    · have h0 : avg B (k+1) (U + V) = 0 := by
        dsimp only [avg]
        rw [Finset.not_nonempty_iff_eq_empty.mp hBn]
        simp
      rw [h0, mul_zero]
  have hinner : ∀ U : G,
      (∫ V, max (avg L k U + avg R k V - 1) 0 * avg B (k+1) (U + V) ∂μ) = 0 := by
    intro U
    have hf : (fun V : G => max (avg L k U + avg R k V - 1) 0 * avg B (k+1) (U + V))
        = fun _ => (0 : ℝ) := funext fun V => hpoint U V
    rw [hf, MeasureTheory.integral_zero]
  have houter : (fun U : G => ∫ V, max (avg L k U + avg R k V - 1) 0 * avg B (k+1) (U + V) ∂μ)
      = fun _ => (0 : ℝ) := funext hinner
  rw [houter, MeasureTheory.integral_zero]
