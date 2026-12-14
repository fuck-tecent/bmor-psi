import Mathlib

theorem Conjectures.Goldbach.SynthHooleyBdhLargeModulusQToXShiftedVariance : (letI := Classical.propDecidable;
∀ (X M N : ℕ) (C₁ : ℝ) (Q : Finset ℕ) (w : ℕ → ℝ) (E : ℕ → ℕ → ℝ),
  16 ≤ X → 2 ≤ M → M ≤ X → 2 ≤ N → 0 ≤ C₁ →
  (∀ q ∈ Q, M ≤ q ∧ q ≤ 2 * M ∧ Nat.Coprime N q) →
  (∀ q ∈ Q, |w q| ≤ 1) →
  (∑ q ∈ Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2) ≤
    C₁ * (X : ℝ) * (2 * (M : ℝ)) * Real.log (X : ℝ) →
  let rep : ℕ → ℕ := fun q => if N % q = 0 then q else N % q;
  |∑ q ∈ Q, w q * E q (rep q)| ^ 2 ≤
    4 * C₁ * ((M : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ)) := by
  letI := Classical.propDecidable
  intro X M N C₁ Q w E hX hM hMX hN hC hQ hw hsum
  intro rep
  have hrep : ∀ q ∈ Q, rep q ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q) := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := hQ q hq
    have hq2 : 2 ≤ q := le_trans hM h1
    have hqpos : 0 < q := lt_of_lt_of_le two_pos hq2
    have hmod : N % q ≠ 0 := by
      intro h0
      have hd : q ∣ N := Nat.dvd_of_mod_eq_zero h0
      have hg : q ∣ Nat.gcd N q := Nat.dvd_gcd hd dvd_rfl
      rw [h3] at hg
      have hle := Nat.le_of_dvd one_pos hg
      exact (Nat.lt_irrefl 1) (lt_of_lt_of_le (lt_of_lt_of_le one_lt_two hq2) hle)
    have hrq : rep q = N % q := by simp only [rep, hmod, if_false]
    rw [hrq, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.pos_of_ne_zero hmod, (Nat.mod_lt _ hqpos).le⟩, ?_⟩
    show Nat.gcd (N % q) q = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact h3
  have hA : ∑ q ∈ Q, (w q) ^ 2 ≤ (Q.card : ℝ) := by
    calc ∑ q ∈ Q, (w q) ^ 2 ≤ ∑ q ∈ Q, (1 : ℝ) := Finset.sum_le_sum (fun q hq => by
          have h := hw q hq
          have h0 : |w q| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (w q)]
          rwa [sq_abs] at h0)
      _ = Q.card := by simp
  have hB : ∑ q ∈ Q, (E q (rep q)) ^ 2 ≤
      ∑ q ∈ Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2 :=
    Finset.sum_le_sum (fun q hq =>
      Finset.single_le_sum (f := fun a => (E q a) ^ 2) (fun a _ => sq_nonneg (E q a)) (hrep q hq))
  have hcard : (Q.card : ℝ) ≤ 2 * M := by
    have hsub : Q ⊆ Finset.Icc M (2 * M) := fun q hq =>
      Finset.mem_Icc.mpr ⟨(hQ q hq).1, (hQ q hq).2.1⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have he : 2 * M + 1 - M = M + 1 := Nat.sub_eq_of_eq_add (by ring)
    rw [he] at h1
    have h2 : (Q.card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
    push_cast at h2
    linarith
  have hS0 : 0 ≤ ∑ q ∈ Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2 :=
    Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun a _ => sq_nonneg _))
  have hX1 : (1 : ℝ) ≤ X := by
    have : (16 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  have hL : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hK : 0 ≤ C₁ * (X : ℝ) * (2 * (M : ℝ)) * Real.log (X : ℝ) := by positivity
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Q w (fun q => E q (rep q))
  have hW0 : 0 ≤ ∑ q ∈ Q, (w q) ^ 2 := Finset.sum_nonneg (fun q _ => sq_nonneg _)
  rw [sq_abs]
  calc (∑ q ∈ Q, w q * E q (rep q)) ^ 2
      ≤ (∑ q ∈ Q, (w q) ^ 2) * ∑ q ∈ Q, (E q (rep q)) ^ 2 := hCS
    _ ≤ (Q.card : ℝ) * ∑ q ∈ Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2 :=
        mul_le_mul hA hB (Finset.sum_nonneg (fun q _ => sq_nonneg _)) (by positivity)
    _ ≤ (2 * (M : ℝ)) * (C₁ * (X : ℝ) * (2 * (M : ℝ)) * Real.log (X : ℝ)) :=
        mul_le_mul hcard hsum hS0 (by positivity)
    _ = 4 * C₁ * ((M : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ) := by ring
