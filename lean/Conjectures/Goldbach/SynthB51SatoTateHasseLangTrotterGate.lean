import Mathlib

namespace Conjectures.Goldbach.SynthB51SatoTateHasseLangTrotterGateAux

theorem cheb (N : ℕ) (hN : 0 < N) (x : Fin N → ℝ)
    (h2 : Finset.univ.sum (fun i : Fin N => 4 * (x i) ^ (2 : ℕ) - 1) = 0)
    (h4 : Finset.univ.sum (fun i : Fin N => 16 * (x i) ^ (4 : ℕ) - 12 * (x i) ^ (2 : ℕ) + 1) = 0) :
    (Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ))) / (N : ℝ) = 1 / 4 ∧
    (Finset.univ.sum (fun i : Fin N => (x i) ^ (4 : ℕ))) / (N : ℝ) = 1 / 8 ∧
    (Finset.univ.sum (fun i : Fin N => (4 * (x i) ^ (2 : ℕ) - 1) ^ (2 : ℕ))) / (N : ℝ) = 1 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have a2 : Finset.univ.sum (fun i : Fin N => 4 * (x i) ^ (2 : ℕ) - 1) =
      4 * Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ)) - (N : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have a4 : Finset.univ.sum (fun i : Fin N => 16 * (x i) ^ (4 : ℕ) - 12 * (x i) ^ (2 : ℕ) + 1) =
      16 * Finset.univ.sum (fun i : Fin N => (x i) ^ (4 : ℕ)) -
        12 * Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ)) + (N : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have a5 : Finset.univ.sum (fun i : Fin N => (4 * (x i) ^ (2 : ℕ) - 1) ^ (2 : ℕ)) =
      16 * Finset.univ.sum (fun i : Fin N => (x i) ^ (4 : ℕ)) -
        8 * Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ)) + (N : ℝ) := by
    have h1 : ∀ i : Fin N, (4 * (x i) ^ (2 : ℕ) - 1) ^ (2 : ℕ) =
        16 * (x i) ^ (4 : ℕ) - 8 * (x i) ^ (2 : ℕ) + 1 := fun i => by ring
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [a2] at h2
  rw [a4] at h4
  rw [a5]
  generalize Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ)) = A at h2 h4 ⊢
  generalize Finset.univ.sum (fun i : Fin N => (x i) ^ (4 : ℕ)) = B at h4 ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_iff hN0.ne']
    linarith
  · rw [div_eq_iff hN0.ne']
    linarith
  · rw [div_eq_iff hN0.ne']
    linarith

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

theorem lt (C_LT C_S delta X : ℝ) (hCL : 0 < C_LT) (hCS : 0 < C_S) (hX : Real.exp 1 < X) :
    0 < C_LT * Real.sqrt X / Real.log X ∧ 0 < C_S * X / (Real.log X) ^ (1 + delta) ∧
    (C_LT * Real.sqrt X / Real.log X < C_S * X / (Real.log X) ^ (1 + delta) ↔
      (C_LT / C_S) * (Real.log X) ^ delta < Real.sqrt X) ∧
    (C_S * X / (Real.log X) ^ (1 + delta)) / (C_LT * Real.sqrt X / Real.log X) =
      (C_S / C_LT) * (Real.sqrt X / (Real.log X) ^ delta) := by
  have hX0 : 0 < X := lt_trans (Real.exp_pos 1) hX
  have hL1 : 1 < Real.log X := (Real.lt_log_iff_exp_lt hX0).mpr hX
  have hL : 0 < Real.log X := by linarith
  have hp : 0 < (Real.log X) ^ delta := Real.rpow_pos_of_pos hL _
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hss : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have e : (Real.log X) ^ (1 + delta) = Real.log X * (Real.log X) ^ delta := by
    rw [Real.rpow_add hL, Real.rpow_one]
  rw [e]
  generalize (Real.log X) ^ delta = p at hp ⊢
  generalize Real.log X = L at hL ⊢
  generalize Real.sqrt X = s at hs hss ⊢
  subst hss
  have n1 := hCL.ne'
  have n2 := hCS.ne'
  have n3 := hL.ne'
  have n4 := hp.ne'
  have n5 := hs.ne'
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hL (mul_pos hL hp), div_mul_eq_mul_div, div_lt_iff₀ hCS]
    constructor
    · intro h
      have h' : (s * L) * (C_LT * p) < (s * L) * (s * C_S) := by linarith
      exact lt_of_mul_lt_mul_left h' (mul_pos hs hL).le
    · intro h
      have h' := mul_lt_mul_of_pos_left h (mul_pos hs hL)
      linarith
  · field_simp <;> ring

end Conjectures.Goldbach.SynthB51SatoTateHasseLangTrotterGateAux

theorem Conjectures.Goldbach.SynthB51SatoTateHasseLangTrotterGate : (letI := Classical.propDecidable;
∀ (N : ℕ), 0 < N → ∀ (x : Fin N → ℝ) (eta C_LT C_S delta X : ℝ),
  1 / Real.sqrt 2 < eta → eta ≤ 1 →
  0 < C_LT → 0 < C_S → 0 < delta → Real.exp 1 < X →
  (C_LT / C_S) * (Real.log X) ^ delta < Real.sqrt X →
  Finset.univ.sum (fun i : Fin N => 4 * (x i) ^ (2 : ℕ) - 1) = 0 →
  Finset.univ.sum (fun i : Fin N => 16 * (x i) ^ (4 : ℕ) - 12 * (x i) ^ (2 : ℕ) + 1) = 0 →
  let tailFrac : ℝ := ((Finset.univ.filter (fun i : Fin N => eta ≤ |x i|)).card : ℝ) / (N : ℝ)
  (Finset.univ.sum (fun i : Fin N => (x i) ^ (2 : ℕ))) / (N : ℝ) = 1 / 4 ∧
  (Finset.univ.sum (fun i : Fin N => (x i) ^ (4 : ℕ))) / (N : ℝ) = 1 / 8 ∧
  tailFrac ≤ 1 / (8 * eta ^ (4 : ℕ)) ∧
  1 / (8 * eta ^ (4 : ℕ)) < 1 / (4 * eta ^ (2 : ℕ)) ∧
  C_LT * Real.sqrt X / Real.log X < C_S * X / (Real.log X) ^ (1 + delta)) := by
  intro N hN x eta C_LT C_S delta X heta heta1 hCL hCS hd hX hcmp h2 h4 tailFrac
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heta0 : 0 < eta := lt_trans (by positivity) heta
  have hc := Conjectures.Goldbach.SynthB51SatoTateHasseLangTrotterGateAux.cheb N hN x h2 h4
  have hl := Conjectures.Goldbach.SynthB51SatoTateHasseLangTrotterGateAux.lt C_LT C_S delta X hCL hCS hX
  exact ⟨hc.1, hc.2.1, (Conjectures.Goldbach.SynthB51SatoTateHasseLangTrotterGateAux.tailb N hN x eta heta0 _).2 (le_of_eq hc.2.1), Conjectures.Goldbach.SynthB51SatoTateHasseLangTrotterGateAux.etacmp eta heta0 heta, hl.2.2.1.mpr hcmp⟩
