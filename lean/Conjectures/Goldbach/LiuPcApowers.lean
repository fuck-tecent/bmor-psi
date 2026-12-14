import Mathlib

theorem Conjectures.Goldbach.LiuPcApowers : (by
  classical
  exact
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2≤n →
     (((Finset.Icc 1 n).filter fun m => ¬ m.Prime ∧ V m ≠ 0).card:ℝ) ≤ C*Real.sqrt n*Real.log n) := by
  intro V R
  refine ⟨1 / Real.log 2, by positivity, ?_⟩
  intro n hn
  let A := (Finset.Icc 1 n).filter fun m => ¬ m.Prime ∧ V m ≠ 0
  let B := (Finset.Icc 1 ⌊Real.sqrt n⌋₊).product (Finset.Icc 1 (Nat.log 2 n))
  have hsub : A ⊆ B.image (fun z => z.1 ^ z.2) := by
    intro m hm
    obtain ⟨hmn, hnp, hv⟩ := Finset.mem_filter.mp hm
    have hle := (Finset.mem_Icc.mp hmn).2
    obtain ⟨k, hlog, hk, p, _, he, hp⟩ :=
      (isPrimePow_nat_iff_bounded_log m).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv)
    have hk2 : 2 ≤ k := by
      by_contra! h
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at he
      exact hnp (he.symm ▸ hp)
    have hs : p ^ 2 ≤ n := (Nat.pow_le_pow_right hp.pos hk2).trans (he.symm.le.trans hle)
    have hr : (p : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hs)
    refine Finset.mem_image.mpr ⟨(p,k), Finset.mem_product.mpr ⟨?_, ?_⟩, he.symm⟩
    · exact Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_floor hr⟩
    · exact Finset.mem_Icc.mpr ⟨hk, hlog.trans (Nat.log_mono_right hle)⟩
  have hc : A.card ≤ ⌊Real.sqrt n⌋₊ * Nat.log 2 n := by
    simpa [B] using (Finset.card_le_card hsub).trans Finset.card_image_le
  calc
    (A.card : ℝ) ≤ (⌊Real.sqrt n⌋₊ : ℝ) * (Nat.log 2 n : ℝ) := by exact_mod_cast hc
    _ ≤ Real.sqrt n * Real.logb (2 : ℕ) n :=
      mul_le_mul (Nat.floor_le (Real.sqrt_nonneg _)) (Real.natLog_le_logb n 2)
        (by positivity) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.logb, Nat.cast_ofNat]; ring
