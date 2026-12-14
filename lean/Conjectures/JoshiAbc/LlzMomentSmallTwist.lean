import Mathlib

theorem Conjectures.JoshiAbc.LlzMomentSmallTwist :
  ∀ (X B M : ℝ) (N : ℕ) (A : Finset (ℤ × ℕ)) (w : ℤ × ℕ → ℝ) (L : ℤ → ℝ),
    0 < X → 0 < B → 0 < M →
    (∀ z ∈ A, w z ≥ 0) →
    (∀ z ∈ A, 0 < w z → z.1 ≠ 0 ∧ Squarefree z.1.natAbs ∧
      Nat.Coprime z.1.natAbs (2*N) ∧ (z.1.natAbs : ℝ) < 2*X) →
    (∑ z ∈ A, w z) ≤ B*X →
    M ≤ (∑ z ∈ A, w z * L z.1) →
    ∃ d : ℤ, d ≠ 0 ∧ Squarefree d.natAbs ∧ Nat.Coprime d.natAbs (2*N) ∧
      (d.natAbs : ℝ) < 2*X ∧ M/(B*X) ≤ L d := by
  intro X B M N A w L hX hB hM hw hsup hsum hL
  have hBX : 0 < B*X := mul_pos hB hX
  set S : Finset (ℤ × ℕ) := A.filter (fun z => 0 < w z) with hS
  have hSsub : S ⊆ A := Finset.filter_subset _ _
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ z ∈ A, w z = 0 := by
      intro z hz
      have hz' : z ∉ S := by rw [hne]; exact Finset.notMem_empty z
      have hno : ¬ (0 < w z) := fun hpos => hz' (Finset.mem_filter.mpr ⟨hz, hpos⟩)
      have hge := hw z hz
      linarith
    have hsum0 : (∑ z ∈ A, w z) = 0 := Finset.sum_eq_zero hzero
    have hL0 : (∑ z ∈ A, w z * L z.1) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      rw [hzero z hz, zero_mul]
    linarith
  obtain ⟨d, hdS, hdmax⟩ := Finset.exists_max_image S (fun z => L z.1) hSne
  have hdA : d ∈ A := hSsub hdS
  have hwd : 0 < w d := (Finset.mem_filter.mp hdS).2
  have hsplit : (∑ z ∈ A, w z * L z.1) = ∑ z ∈ S, w z * L z.1 := by
    symm
    refine Finset.sum_subset hSsub ?_
    intro z hzA hzS
    have hz' : ¬ (0 < w z) := fun hpos => hzS (Finset.mem_filter.mpr ⟨hzA, hpos⟩)
    have hge := hw z hzA
    have hz0 : w z = 0 := by linarith
    rw [hz0, zero_mul]
  have hsumS : (∑ z ∈ S, w z) ≤ B*X := by
    calc ∑ z ∈ S, w z ≤ ∑ z ∈ A, w z := Finset.sum_le_sum_of_subset_of_nonneg hSsub (by
            intro z hzA hzS; exact hw z hzA)
      _ ≤ B*X := hsum
  have hLdpos : 0 < L d.1 := by
    by_contra hnonpos
    push_neg at hnonpos
    have hsum_nonpos : (∑ z ∈ S, w z * L z.1) ≤ 0 := by
      apply Finset.sum_nonpos
      intro z hz
      have hLz : L z.1 ≤ L d.1 := hdmax z hz
      have hwz : w z ≥ 0 := hw z (hSsub hz)
      have hLz0 : L z.1 ≤ 0 := le_trans hLz hnonpos
      nlinarith
    have h1 : M ≤ ∑ z ∈ S, w z * L z.1 := by rw [← hsplit]; exact hL
    linarith
  have hlemax : ∑ z ∈ S, w z * L z.1 ≤ ∑ z ∈ S, w z * L d.1 := by
    apply Finset.sum_le_sum
    intro z hz
    exact mul_le_mul_of_nonneg_left (hdmax z hz) (hw z (hSsub hz))
  have hmul : ∑ z ∈ S, w z * L d.1 = L d.1 * ∑ z ∈ S, w z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hbound : M ≤ L d.1 * (B*X) := by
    have h1 : M ≤ ∑ z ∈ S, w z * L z.1 := by rw [← hsplit]; exact hL
    have h2 : ∑ z ∈ S, w z * L z.1 ≤ L d.1 * (B*X) := by
      calc ∑ z ∈ S, w z * L z.1 ≤ ∑ z ∈ S, w z * L d.1 := hlemax
        _ = L d.1 * ∑ z ∈ S, w z := hmul
        _ ≤ L d.1 * (B*X) := mul_le_mul_of_nonneg_left hsumS (le_of_lt hLdpos)
    linarith
  have hc : M/(B*X) ≤ L d.1 := by
    rw [div_le_iff₀ hBX]
    exact hbound
  exact ⟨d.1, (hsup d hdA hwd).1, (hsup d hdA hwd).2.1, (hsup d hdA hwd).2.2.1,
    (hsup d hdA hwd).2.2.2, hc⟩

