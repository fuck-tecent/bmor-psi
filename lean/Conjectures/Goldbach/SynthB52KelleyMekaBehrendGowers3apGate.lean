import Mathlib

namespace Conjectures.Goldbach.SynthB52KelleyMekaBehrendGowers3apGateAux

theorem kmb (c C L : ℝ) (hc : 0 < c) (hC : 0 < C) (hL : 0 < L)
    (h : 5040 / (C * c ^ (7 : ℕ)) < L ^ ((1 : ℝ) / 12)) :
    ((c * L ^ ((1 : ℝ) / 12)) ^ (7 : ℕ) / 5040 ≤ Real.exp (c * L ^ ((1 : ℝ) / 12))) ∧
      (Real.exp (-(c * L ^ ((1 : ℝ) / 12))) < C / L ^ ((1 : ℝ) / 2)) := by
  have hw : 0 < L ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hL _
  have e6 : L ^ ((1 : ℝ) / 2) = (L ^ ((1 : ℝ) / 12)) ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
  rw [e6]
  generalize L ^ ((1 : ℝ) / 12) = w at hw h ⊢
  have hu : 0 < c * w := mul_pos hc hw
  have h1 : (c * w) ^ (7 : ℕ) / 5040 ≤ Real.exp (c * w) := by
    have h0 : (c * w) ^ 7 / ((Nat.factorial 7 : ℕ) : ℝ) ≤ Real.exp (c * w) := by
      first
        | exact Real.pow_div_factorial_le_exp (c * w) hu.le 7
        | exact Real.pow_div_factorial_le_exp hu.le 7
    have e : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [e] at h0
    exact h0
  refine ⟨h1, ?_⟩
  rw [div_lt_iff₀ (by positivity)] at h
  have hE : 0 < Real.exp (c * w) := Real.exp_pos _
  rw [Real.exp_neg, lt_div_iff₀ (by positivity), inv_mul_lt_iff₀ hE]
  have h2 : (c * w) ^ (7 : ℕ) / 5040 * C ≤ Real.exp (c * w) * C := mul_le_mul_of_nonneg_right h1 hC.le
  have h3 : w ^ (6 : ℕ) < (c * w) ^ (7 : ℕ) / 5040 * C := by
    have e : (c * w) ^ (7 : ℕ) / 5040 * C = w ^ (6 : ℕ) * (w * (C * c ^ (7 : ℕ))) / 5040 := by ring
    rw [e, lt_div_iff₀ (by norm_num)]
    have h4 := mul_lt_mul_of_pos_left h (by positivity : (0 : ℝ) < w ^ (6 : ℕ))
    linarith
  linarith

theorem kmbeh (c_KM c_B L : ℝ) (hKM : 0 < c_KM) (hcB : 0 < c_B) (hL : 0 < L)
    (h : (c_KM / c_B) ^ ((12 : ℝ) / 5) < L) :
    (c_KM * L ^ ((1 : ℝ) / 12) < c_B * L ^ ((1 : ℝ) / 2)) ∧
      (Real.exp (-(c_B * L ^ ((1 : ℝ) / 2))) < Real.exp (-(c_KM * L ^ ((1 : ℝ) / 12)))) := by
  have hx : 0 < c_KM / c_B := div_pos hKM hcB
  have h1 : c_KM / c_B < L ^ ((5 : ℝ) / 12) := by
    have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hx.le _) h (by norm_num : (0 : ℝ) < 5 / 12)
    rw [← Real.rpow_mul hx.le] at h2
    have e : (12 : ℝ) / 5 * (5 / 12) = 1 := by norm_num
    rw [e, Real.rpow_one] at h2
    exact h2
  rw [div_lt_iff₀ hcB] at h1
  have hw : 0 < L ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hL _
  have e2 : L ^ ((5 : ℝ) / 12) * L ^ ((1 : ℝ) / 12) = L ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hL]
    congr 1
    norm_num
  have h3 := mul_lt_mul_of_pos_right h1 hw
  have e3 : L ^ ((5 : ℝ) / 12) * c_B * L ^ ((1 : ℝ) / 12) = c_B * (L ^ ((5 : ℝ) / 12) * L ^ ((1 : ℝ) / 12)) := by ring
  rw [e3, e2] at h3
  exact ⟨h3, Real.exp_lt_exp.mpr (by linarith)⟩

theorem behl (M d : ℕ) (hM : 2 ≤ M) (hd : 1 ≤ d) (hMd : (M : ℝ) ≤ (2 : ℝ) ^ d) :
    1 / ((d : ℝ) * (8 : ℝ) ^ d) ≤ ((M : ℝ) ^ d / ((d : ℝ) * (M : ℝ) ^ (2 : ℕ))) / ((2 * (M : ℝ)) ^ d) := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hM' := hM0.ne'
  have hd' := hd0.ne'
  have e : ((M : ℝ) ^ d / ((d : ℝ) * (M : ℝ) ^ (2 : ℕ))) / ((2 * (M : ℝ)) ^ d) =
      1 / ((d : ℝ) * (2 : ℝ) ^ d * (M : ℝ) ^ (2 : ℕ)) := by
    rw [mul_pow]
    field_simp <;> ring
  rw [e]
  apply one_div_le_one_div_of_le (by positivity)
  have h2 : (M : ℝ) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ d) ^ 2 := pow_le_pow_left₀ hM0.le hMd 2
  have e2 : (8 : ℝ) ^ d = (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ 2 := by
    have e8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [e8, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [e2]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ d)
  linarith

theorem gow {α : Type} (Ω : Finset α) (a : α → ℝ) (B delta : ℝ) (hB : 0 ≤ B)
    (ha : ∀ ξ ∈ Ω, 0 ≤ a ξ ∧ a ξ ≤ B) :
    (Ω.sum (fun ξ => (a ξ) ^ (4 : ℕ)) ≤ B ^ (2 : ℕ) * Ω.sum (fun ξ => (a ξ) ^ (2 : ℕ))) ∧
    (0 < Ω.sum (fun ξ => (a ξ) ^ (2 : ℕ)) → 0 < delta →
      delta * (Ω.sum (fun ξ => (a ξ) ^ (2 : ℕ))) ^ (2 : ℕ) ≤ Ω.sum (fun ξ => (a ξ) ^ (4 : ℕ)) →
      delta * Ω.sum (fun ξ => (a ξ) ^ (2 : ℕ)) ≤ B ^ (2 : ℕ) ∧
        Real.sqrt (delta * Ω.sum (fun ξ => (a ξ) ^ (2 : ℕ))) ≤ B) := by
  have h1 : Ω.sum (fun ξ => (a ξ) ^ (4 : ℕ)) ≤ B ^ (2 : ℕ) * Ω.sum (fun ξ => (a ξ) ^ (2 : ℕ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ξ hξ
    obtain ⟨h0, hb⟩ := ha ξ hξ
    have h2 : (a ξ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ h0 hb 2
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (a ξ))
    have e : (a ξ) ^ (4 : ℕ) = (a ξ) ^ 2 * (a ξ) ^ 2 := by ring
    rw [e]
    exact h3
  refine ⟨h1, ?_⟩
  intro hL hd hU
  generalize Ω.sum (fun ξ => (a ξ) ^ (2 : ℕ)) = L2 at h1 hL hU ⊢
  generalize Ω.sum (fun ξ => (a ξ) ^ (4 : ℕ)) = U4 at h1 hU
  have h5 : delta * L2 ≤ B ^ (2 : ℕ) := by
    have h6 : (delta * L2) * L2 ≤ B ^ (2 : ℕ) * L2 := by
      have e : (delta * L2) * L2 = delta * L2 ^ (2 : ℕ) := by ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_right h6 hL
  refine ⟨h5, ?_⟩
  calc Real.sqrt (delta * L2) ≤ Real.sqrt (B ^ (2 : ℕ)) := Real.sqrt_le_sqrt h5
    _ = B := Real.sqrt_sq hB

end Conjectures.Goldbach.SynthB52KelleyMekaBehrendGowers3apGateAux

theorem Conjectures.Goldbach.SynthB52KelleyMekaBehrendGowers3apGate : (letI := Classical.propDecidable;
∀ {α : Type} (c_KM c_B C L B delta : ℝ) (M d : ℕ) (Ω : Finset α) (a : α → ℝ),
  0 < c_KM → 0 < c_B → 0 < C → 0 < L → 0 ≤ B → 0 < delta →
  (c_KM / c_B) ^ ((12 : ℝ) / 5) < L →
  5040 / (C * c_KM ^ (7 : ℕ)) < L ^ ((1 : ℝ) / 12) →
  2 ≤ M → 1 ≤ d → (M : ℝ) ≤ (2 : ℝ) ^ d →
  (∀ ξ ∈ Ω, 0 ≤ a ξ ∧ a ξ ≤ B) →
  let L2 : ℝ := Ω.sum (fun ξ => (a ξ) ^ (2 : ℕ))
  let U4 : ℝ := Ω.sum (fun ξ => (a ξ) ^ (4 : ℕ))
  0 < L2 → delta * L2 ^ (2 : ℕ) ≤ U4 →
  (Real.exp (-(c_B * L ^ ((1 : ℝ) / 2))) < Real.exp (-(c_KM * L ^ ((1 : ℝ) / 12)))) ∧
  (Real.exp (-(c_KM * L ^ ((1 : ℝ) / 12))) < C / L ^ ((1 : ℝ) / 2)) ∧
  (1 / ((d : ℝ) * (8 : ℝ) ^ d) ≤ ((M : ℝ) ^ d / ((d : ℝ) * (M : ℝ) ^ (2 : ℕ))) / ((2 * (M : ℝ)) ^ d)) ∧
  (Real.sqrt (delta * L2) ≤ B)) := by
  intro α c_KM c_B C L B delta M d Ω a hKM hcB hC hL hB hdel h1 h2 hM hd hMd ha L2 U4 hL2 hU
  exact ⟨(Conjectures.Goldbach.SynthB52KelleyMekaBehrendGowers3apGateAux.kmbeh c_KM c_B L hKM hcB hL h1).2, (Conjectures.Goldbach.SynthB52KelleyMekaBehrendGowers3apGateAux.kmb c_KM C L hKM hC hL h2).2,
    Conjectures.Goldbach.SynthB52KelleyMekaBehrendGowers3apGateAux.behl M d hM hd hMd, ((Conjectures.Goldbach.SynthB52KelleyMekaBehrendGowers3apGateAux.gow Ω a B delta hB ha).2 hL2 hdel hU).2⟩
