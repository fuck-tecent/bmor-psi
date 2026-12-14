import Mathlib

namespace Conjectures.Goldbach.SynthB51HasseFrobeniusNormalizedAngleTailBoundAux

theorem markov (N : ℕ) (x : Fin N → ℝ) (eta : ℝ) (heta : 0 < eta)
    (j : DecidablePred (fun i : Fin N => eta ≤ |x i|)) :
    ((@Finset.filter _ (fun i : Fin N => eta ≤ |x i|) j Finset.univ).card : ℝ) * eta ^ (2 : ℕ) ≤
        Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ)) ∧
    ((@Finset.filter _ (fun i : Fin N => eta ≤ |x i|) j Finset.univ).card : ℝ) * eta ^ (4 : ℕ) ≤
        Finset.univ.sum (fun i : Fin N => (x i) ^ (4 : ℕ)) := by
  have gen : ∀ k : ℕ, (∀ y : ℝ, |y| ^ k = y ^ k) →
      ((@Finset.filter _ (fun i : Fin N => eta ≤ |x i|) j Finset.univ).card : ℝ) * eta ^ k ≤
        Finset.univ.sum (fun i : Fin N => (x i) ^ k) := by
    intro k hk
    calc ((@Finset.filter _ (fun i : Fin N => eta ≤ |x i|) j Finset.univ).card : ℝ) * eta ^ k
        = Finset.sum (@Finset.filter _ (fun i : Fin N => eta ≤ |x i|) j Finset.univ) (fun _i => eta ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Finset.sum (@Finset.filter _ (fun i : Fin N => eta ≤ |x i|) j Finset.univ) (fun i => (x i) ^ k) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [← hk (x i)]
          exact pow_le_pow_left₀ heta.le hi.2 k
      _ ≤ Finset.univ.sum (fun i : Fin N => (x i) ^ k) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro i _ _
          rw [← hk (x i)]
          positivity
  refine ⟨gen 2 (fun y => sq_abs y), gen 4 (fun y => ?_)⟩
  have e : (4 : ℕ) = 2 * 2 := rfl
  rw [e, pow_mul, pow_mul, sq_abs]

theorem etacmp (eta : ℝ) (heta : 0 < eta) (h : 1 / Real.sqrt 2 < eta) :
    1 / (8 * eta ^ (4 : ℕ)) < 1 / (4 * eta ^ (2 : ℕ)) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_lt_iff₀ hs] at h
  have h1 : 1 < 2 * eta ^ (2 : ℕ) := by nlinarith [mul_pos heta hs]
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [sq_nonneg eta]

theorem tailb (N : ℕ) (hN : 0 < N) (x : Fin N → ℝ) (eta : ℝ) (heta : 0 < eta)
    (j : DecidablePred (fun i : Fin N => eta ≤ |x i|)) :
    ((Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ))) / (N : ℝ) ≤ 1 / 4 →
      ((@Finset.filter _ (fun i : Fin N => eta ≤ |x i|) j Finset.univ).card : ℝ) / (N : ℝ) ≤
        1 / (4 * eta ^ (2 : ℕ))) ∧
    ((Finset.univ.sum (fun i : Fin N => (x i) ^ (4 : ℕ))) / (N : ℝ) ≤ 1 / 8 →
      ((@Finset.filter _ (fun i : Fin N => eta ≤ |x i|) j Finset.univ).card : ℝ) / (N : ℝ) ≤
        1 / (8 * eta ^ (4 : ℕ))) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨m2, m4⟩ := markov N x eta heta j
  generalize ((@Finset.filter _ (fun i : Fin N => eta ≤ |x i|) j Finset.univ).card : ℝ) = T at m2 m4 ⊢
  constructor
  · intro h
    rw [div_le_iff₀ hN0] at h
    rw [div_le_div_iff₀ hN0 (by positivity)]
    linarith
  · intro h
    rw [div_le_iff₀ hN0] at h
    rw [div_le_div_iff₀ hN0 (by positivity)]
    linarith

end Conjectures.Goldbach.SynthB51HasseFrobeniusNormalizedAngleTailBoundAux

theorem Conjectures.Goldbach.SynthB51HasseFrobeniusNormalizedAngleTailBound : (letI := Classical.propDecidable;
∀ (N : ℕ), 0 < N → ∀ (x : Fin N → ℝ) (eta : ℝ),
  0 < eta → eta ≤ 1 →
  (Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ))) / (N : ℝ) ≤ 1 / 4 →
  (Finset.univ.sum (fun i : Fin N => (x i) ^ (4 : ℕ))) / (N : ℝ) ≤ 1 / 8 →
  let tailFrac : ℝ := ((Finset.univ.filter (fun i : Fin N => eta ≤ |x i|)).card : ℝ) / (N : ℝ)
  tailFrac ≤ 1 / (4 * eta ^ (2 : ℕ)) ∧
  tailFrac ≤ 1 / (8 * eta ^ (4 : ℕ)) ∧
  (1 / Real.sqrt 2 < eta → 1 / (8 * eta ^ (4 : ℕ)) < 1 / (4 * eta ^ (2 : ℕ)))) := by
  intro N hN x eta heta heta1 h2 h4 tailFrac
  exact ⟨(Conjectures.Goldbach.SynthB51HasseFrobeniusNormalizedAngleTailBoundAux.tailb N hN x eta heta _).1 h2, (Conjectures.Goldbach.SynthB51HasseFrobeniusNormalizedAngleTailBoundAux.tailb N hN x eta heta _).2 h4, fun h' => Conjectures.Goldbach.SynthB51HasseFrobeniusNormalizedAngleTailBoundAux.etacmp eta heta h'⟩
