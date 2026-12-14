import Conjectures.Erdos.P1122

open Finset P1122

theorem Conjectures.Goldbach.TuranKubilius1956AdditiveFunctionVariance : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ (f : ℕ → ℝ) (X : ℕ), 2 ≤ X →
    let F (n : ℕ) : ℝ := Finset.sum ((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ p ∣ n)) f;
    let M : ℝ := Finset.sum ((Finset.Icc 1 X).filter Nat.Prime) (fun p => f p / (p : ℝ));
    let V : ℝ := Finset.sum ((Finset.Icc 1 X).filter Nat.Prime) (fun p => (f p) ^ 2 / (p : ℝ));
    Finset.sum (Finset.Icc 1 X) (fun n => (F n - M) ^ 2) ≤ C * (X : ℝ) * V) := by
  classical
  let _ := Classical.propDecidable
  obtain ⟨C, hC, hmoment⟩ := P1122.Moments.turan_kubilius_second_moment
  refine ⟨C, hC, ?_⟩
  intro f X hX
  have hX1 : 1 ≤ X := (Nat.le_succ 1).trans hX
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X from hX1)
  have hpr : Nat.primesLE X = (Icc 1 X).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  have hF (n : ℕ) (hn : n ∈ Icc 1 X) : truncatedAdditive X f n =
      ∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p ∣ n), f p := by
    unfold truncatedAdditive
    rw [additiveOn_eq_sum_dvd (fun p hp => (Nat.mem_primesLE.mp hp).2) f (mem_Icc.mp hn).1]
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp [hpr, and_assoc]
  have h := hmoment X hX1 f
  rw [one_div_mul_eq_div, div_le_iff₀ hXr] at h
  simp only [primeMean, primeMeanOn, primeVariance, primeVarianceOn, hpr] at h
  dsimp only
  calc
    _ = ∑ n ∈ Icc 1 X, (truncatedAdditive X f n -
        ∑ p ∈ (Icc 1 X).filter Nat.Prime, f p / (p : ℝ)) ^ 2 := by
      apply sum_congr rfl
      intro n hn
      rw [hF n hn]
    _ ≤ _ := h.trans_eq (by ring)
