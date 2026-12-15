import Mathlib

open Finset

theorem Conjectures.TriangleLogSaving.R05b : (∀ (K : ℕ) (e r : Fin K → ℝ) (κ ν y : ℝ),
  0 < K → 1 ≤ κ → 0 < ν → 0 < y →
  (∀ j : Fin K, 0 ≤ r j ∧ r j ≤ 1) →
  (∀ j : Fin K, e j ≤ κ ^ 2 * ν ^ 2 * (r j) ^ 2) →
  y * (K : ℝ) * ν ≤ ∑ j : Fin K, e j →
  16 * κ ^ 2 / y ≤ ν →
  let rmin : ℝ := Real.sqrt (y / (2 * κ ^ 2 * ν))
  ∃ rho : ℝ, rmin / Real.sqrt 2 ≤ rho ∧ rho ≤ 1 / Real.sqrt 2 ∧
    y * (K : ℝ) /
      (4 * κ ^ 2 * rho ^ 2 * ν * (1 + Real.logb 2 (1 / rmin ^ 2))) ≤
      ((Finset.univ.filter (fun j : Fin K => rho ≤ r j)).card : ℝ)) := by
  intro K e r κ ν y hK hk hn hy hr he hlo _ rmin
  have hk0 : 0 < κ := by linarith
  have hK0 : 0 < (K:ℝ) := by exact_mod_cast hK
  let A := rmin ^ 2
  have eA : A = y / (2*κ^2*ν) := Real.sq_sqrt (by positivity)
  have a0 : 0 < A := by rw [eA]; positivity
  have total : 2 * A * K ≤ ∑ j, (r j)^2 := by
    have h := hlo.trans (sum_le_sum (s := univ) (fun j _ => he j))
    rw [← mul_sum] at h
    apply le_of_mul_le_mul_left _ (by positivity : 0 < κ^2*ν^2)
    refine le_trans ?_ h
    rw [eA]
    field_simp
    nlinarith
  have a1 : A ≤ 1 := by
    have ht : (∑ j, (r j)^2) ≤ ∑ _j : Fin K, (1:ℝ) := sum_le_sum fun j _ => by
      nlinarith [(hr j).1, (hr j).2]
    simp at ht
    have h := le_of_mul_le_mul_right (show 2*A*K ≤ 1*(K:ℝ) by linarith) hK0
    linarith
  let l := Real.logb 2 (1/A)
  have hl : 0 ≤ l := Real.logb_nonneg (by norm_num) ((le_div_iff₀ a0).mpr (by simpa))
  let m := ⌊l⌋₊
  have ll : (m:ℝ) ≤ l := Nat.floor_le hl
  have lu : l < (m:ℝ)+1 := Nat.lt_floor_add_one l
  have hpow : (2:ℝ)^l = 1/A := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have e₁ : (2:ℝ)^m ≤ 1/A := by
    rw [← hpow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ll
  have e₂ : 1/A ≤ (2:ℝ)^(m+1) := by
    rw [← hpow, ← Real.rpow_natCast]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) lu.le
  let u := fun i : ℕ => 1 / (2:ℝ)^i
  have up (i : ℕ) : 0 < u i := by unfold u; positivity
  have dec (i j : ℕ) (h : i ≤ j) : u j ≤ u i :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have half (i : ℕ) : u (i+1) = u i / 2 := by unfold u; rw [pow_succ]; ring
  have hsmall : u (m+1) ≤ A := by
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(m+1))).mpr
    linarith [(div_le_iff₀ a0).mp e₂]
  have hbig : A ≤ u m := by
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^m)).mpr
    linarith [(le_div_iff₀ a0).mp e₁]
  let ρ := fun i => Real.sqrt (u (i+1))
  have rp (i : ℕ) : 0 < ρ i := Real.sqrt_pos.mpr (up _)
  have rs (i : ℕ) : ρ i ^ 2 = u (i+1) := Real.sq_sqrt (up _).le
  let f := fun (i : ℕ) (j : Fin K) => if ρ i ≤ r j then u i else 0
  have fc (i : ℕ) (j : Fin K) : 0 ≤ f i j := by
    unfold f
    split
    · exact (up i).le
    · exact le_rfl
  have cover (j : Fin K) (n : ℕ) : (r j)^2 ≤ u n + ∑ i ∈ range n, f i j := by
    induction n with
    | zero =>
      simp [u, abs_of_nonneg (hr j).1, (hr j).2]
    | succ n ih =>
      rw [sum_range_succ]
      by_cases hm : ρ n ≤ r j
      · have h : f n j = u n := by simp [f, hm]
        linarith [up (n+1)]
      · have lt : r j < ρ n := lt_of_not_ge hm
        have h : 0 ≤ ∑ i ∈ range n, f i j := sum_nonneg fun i _ => fc i j
        nlinarith [(hr j).1, rs n, fc n j]
  have main : A * K ≤ ∑ i ∈ range (m+1), ∑ j, f i j := by
    have h := sum_le_sum (s := univ) (fun j _ => cover j (m+1))
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_comm] at h
    linarith [mul_le_mul_of_nonneg_left hsmall hK0.le]
  by_contra h
  push Not at h
  have ub (i : ℕ) (hi : i ∈ range (m+1)) :
      (∑ j, f i j) < A * K / (1 + l) := by
    have hfix : rmin / Real.sqrt 2 ≤ ρ i := by
      apply (Real.le_sqrt (by unfold rmin; positivity) (up _).le).mpr
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), half]
      exact div_le_div_of_nonneg_right (hbig.trans (dec i m (by have := mem_range.mp hi; omega)))
        (by norm_num)
    have hupp : ρ i ≤ 1 / Real.sqrt 2 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), one_pow]
      exact (dec 1 (i+1) (by omega)).trans (by simp [u])
    have hlt := h (ρ i) hfix hupp
    let V := univ.filter (fun j => ρ i ≤ r j)
    change (V.card:ℝ) < y * K / (4 * κ ^ 2 * ρ i ^ 2 * ν * (1 + l)) at hlt
    rw [rs, half] at hlt
    have card : (∑ j, f i j) = (V.card:ℝ) * u i := by
      unfold f
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [card, eA]
    have := up i
    field_simp at hlt ⊢
    nlinarith
  have ht := sum_lt_sum_of_nonempty (show (range (m+1)).Nonempty from ⟨0, mem_range.mpr (Nat.succ_pos _)⟩) ub
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at ht
  have hb : (m:ℝ)+1 ≤ 1+l := by linarith
  have hc := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ A * K / (1+l))
  rw [mul_div_cancel₀ _ (by positivity : 1+l ≠ 0)] at hc
  linarith
