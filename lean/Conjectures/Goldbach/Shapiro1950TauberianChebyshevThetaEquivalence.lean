import Mathlib

namespace ShapiroTauberian

lemma coeff_nonneg (X n : ℕ) (hn : 1 ≤ n) : 2 * ((X / 2) / n) ≤ X / n := by
  rw [Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (by omega)]
  have h := Nat.div_mul_le_self X (2 * n)
  have e : 2 * (X / (2 * n)) * n = X / (2 * n) * (2 * n) := by ring
  rw [e]; exact h

lemma diff_le (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, a n) - ∑ n ∈ Finset.Icc 1 (X / 2), a n ≤
      (∑ n ∈ Finset.Icc 1 X, a n * ((X / n : ℕ) : ℝ)) -
        2 * ∑ n ∈ Finset.Icc 1 (X / 2), a n * (((X / 2) / n : ℕ) : ℝ) := by
  have hsub : Finset.Icc 1 (X / 2) ⊆ Finset.Icc 1 X :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self X 2)
  have h1 := Finset.sum_sdiff (f := a) hsub
  have h2 := Finset.sum_sdiff
    (f := fun n : ℕ => a n * ((X / n : ℕ) : ℝ) - 2 * (a n * (((X / 2) / n : ℕ) : ℝ))) hsub
  have h3 : ∑ n ∈ Finset.Icc 1 X,
      (a n * ((X / n : ℕ) : ℝ) - 2 * (a n * (((X / 2) / n : ℕ) : ℝ))) =
      (∑ n ∈ Finset.Icc 1 X, a n * ((X / n : ℕ) : ℝ)) -
        2 * ∑ n ∈ Finset.Icc 1 (X / 2), a n * (((X / 2) / n : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2
    symm
    apply Finset.sum_subset hsub
    intro n hn hn'
    simp only [Finset.mem_Icc, not_and, not_le] at hn hn'
    have : (X / 2) / n = 0 := Nat.div_eq_of_lt (hn' hn.1)
    simp [this]
  have h4 : 0 ≤ ∑ n ∈ Finset.Icc 1 (X / 2),
      (a n * ((X / n : ℕ) : ℝ) - 2 * (a n * (((X / 2) / n : ℕ) : ℝ))) := by
    apply Finset.sum_nonneg
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have := coeff_nonneg X n hn.1
    have h' : (2 : ℝ) * (((X / 2) / n : ℕ) : ℝ) ≤ ((X / n : ℕ) : ℝ) := by exact_mod_cast this
    nlinarith [ha n, mul_nonneg (ha n) (sub_nonneg.mpr h')]
  have h5 : ∑ n ∈ Finset.Icc 1 X \ Finset.Icc 1 (X / 2), a n ≤
      ∑ n ∈ Finset.Icc 1 X \ Finset.Icc 1 (X / 2),
        (a n * ((X / n : ℕ) : ℝ) - 2 * (a n * (((X / 2) / n : ℕ) : ℝ))) := by
    apply Finset.sum_le_sum
    intro n hn
    simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le] at hn
    have e0 : (X / 2) / n = 0 := Nat.div_eq_of_lt (hn.2 hn.1.1)
    have e1 : 1 ≤ X / n := Nat.div_pos hn.1.2 (by omega)
    have e1' : (1 : ℝ) ≤ ((X / n : ℕ) : ℝ) := by exact_mod_cast e1
    simp only [e0, Nat.cast_zero, mul_zero, sub_zero]
    nlinarith [ha n, mul_nonneg (ha n) (sub_nonneg.mpr e1')]
  linarith

lemma T_diff_bound (C : ℝ) (hC : 0 < C) (X : ℕ) (hX : 4 ≤ X) (TX Th : ℝ)
    (h1 : |TX - (X : ℝ) * Real.log X| ≤ C * X)
    (h2 : |Th - ((X / 2 : ℕ) : ℝ) * Real.log ((X / 2 : ℕ) : ℝ)| ≤ C * ((X / 2 : ℕ) : ℝ)) :
    TX - 2 * Th ≤ (2 * C + 4) * X := by
  have hh2 : 2 ≤ X / 2 := by omega
  have hle : 2 * (X / 2) ≤ X := by omega
  have hge : X ≤ 2 * (X / 2) + 1 := by omega
  generalize X / 2 = h at *
  have hle' : (2 : ℝ) * h ≤ X := by exact_mod_cast hle
  have hge' : (X : ℝ) ≤ 2 * h + 1 := by exact_mod_cast hge
  have hh2' : (2 : ℝ) ≤ h := by exact_mod_cast hh2
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  have hlogh' : Real.log h ≤ h - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
    linarith
  have hlogX : Real.log X ≤ Real.log h + 3 := by
    have : Real.log X ≤ Real.log (4 * h) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have a1 := (abs_le.mp h1).2
  have a2 := (abs_le.mp h2).1
  have p1 : (X : ℝ) * Real.log X ≤ X * (Real.log h + 3) :=
    mul_le_mul_of_nonneg_left hlogX (by linarith)
  have p2 : ((X : ℝ) - 2 * h) * Real.log h ≤ 1 * Real.log h :=
    mul_le_mul_of_nonneg_right (by linarith) hlogh
  nlinarith [p1, p2, mul_nonneg hC.le (sub_nonneg.mpr hle')]

lemma small_sum (a : ℕ → ℝ) : ∑ n ∈ Finset.Icc 1 3, a n = a 1 + a 2 + a 3 := by
  have : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [this, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

lemma upper (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (C : ℝ) (hC : 0 < C)
    (hT : ∀ X : ℕ, 2 ≤ X →
      |Finset.sum (Finset.Icc 1 X) (fun n => a n * ((X / n : ℕ) : ℝ)) -
        (X : ℝ) * Real.log (X : ℝ)| ≤ C * (X : ℝ)) :
    ∀ X : ℕ, ∑ n ∈ Finset.Icc 1 X, a n ≤ 2 * (2 * C + 4) * X + (a 1 + a 2 + a 3) := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    by_cases hX : X < 4
    · have hs : ∑ n ∈ Finset.Icc 1 X, a n ≤ ∑ n ∈ Finset.Icc 1 3, a n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          (fun n _ _ => ha n)
      rw [small_sum] at hs
      have : (0 : ℝ) ≤ 2 * (2 * C + 4) * X := by positivity
      linarith
    · rw [not_lt] at hX
      have hd := diff_le a ha X
      have hb := T_diff_bound C hC X hX _ _ (hT X (by omega)) (hT (X / 2) (by omega))
      have hi := ih (X / 2) (by omega)
      have hc : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
        have h := Nat.cast_div_le (α := ℝ) (m := X) (n := 2)
        simpa using h
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * C + 4 by linarith) (sub_nonneg.mpr hc)]

lemma T_le (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, a n * ((X / n : ℕ) : ℝ) ≤
      X * ∑ n ∈ Finset.Icc 1 X, a n / (n : ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have h1 : ((X / n : ℕ) : ℝ) ≤ (X : ℝ) / n := Nat.cast_div_le
  have : (X : ℝ) * (a n / n) = a n * ((X : ℝ) / n) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h1 (ha n)

lemma T_ge (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (X : ℕ) :
    X * (∑ n ∈ Finset.Icc 1 X, a n / (n : ℝ)) - ∑ n ∈ Finset.Icc 1 X, a n ≤
      ∑ n ∈ Finset.Icc 1 X, a n * ((X / n : ℕ) : ℝ) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Icc] at hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
  have h0 : X < X / n * n + n := Nat.lt_div_mul_add hn.1
  have h0' : (X : ℝ) < ((X / n : ℕ) : ℝ) * n + n := by exact_mod_cast h0
  have h1 : (X : ℝ) / n - 1 ≤ ((X / n : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hn0]
    nlinarith
  have : (X : ℝ) * (a n / n) - a n = a n * ((X : ℝ) / n - 1) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h1 (ha n)

lemma lower (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (C c2 : ℝ)
    (hT : ∀ X : ℕ, 2 ≤ X →
      |Finset.sum (Finset.Icc 1 X) (fun n => a n * ((X / n : ℕ) : ℝ)) -
        (X : ℝ) * Real.log (X : ℝ)| ≤ C * (X : ℝ))
    (hA : ∀ X : ℕ, 1 ≤ X → ∑ n ∈ Finset.Icc 1 X, a n ≤ c2 * X)
    (m : ℕ) (hm : 1 ≤ m) (hlogm : 2 * C + c2 + 1 ≤ Real.log m) (X : ℕ) (hX : 2 * m ≤ X) :
    (1 / (m : ℝ)) * X ≤ ∑ n ∈ Finset.Icc 1 X, a n := by
  have hY2 : 2 ≤ X / m := by rw [Nat.le_div_iff_mul_le (by omega)]; exact hX
  have hYm : X / m * m ≤ X := Nat.div_mul_le_self X m
  have hXlt : X < X / m * m + m := Nat.lt_div_mul_add (by omega)
  have hYX : X / m ≤ X := Nat.div_le_self X m
  generalize X / m = Y at *
  have hX2 : 2 ≤ X := by omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hXR : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hYR : (0 : ℝ) < Y := Nat.cast_pos.mpr (by omega)
  have l1 : Real.log X - C ≤ ∑ n ∈ Finset.Icc 1 X, a n / (n : ℝ) := by
    have t := T_le a ha X
    have b := (abs_le.mp (hT X hX2)).1
    have : (X : ℝ) * (Real.log X - C) ≤ X * ∑ n ∈ Finset.Icc 1 X, a n / (n : ℝ) := by linarith
    exact le_of_mul_le_mul_left this hXR
  have l2 : ∑ n ∈ Finset.Icc 1 Y, a n / (n : ℝ) ≤ Real.log Y + C + c2 := by
    have t := T_ge a ha Y
    have b := (abs_le.mp (hT Y hY2)).2
    have u := hA Y (by omega)
    have : (Y : ℝ) * ∑ n ∈ Finset.Icc 1 Y, a n / (n : ℝ) ≤ Y * (Real.log Y + C + c2) := by
      linarith
    exact le_of_mul_le_mul_left this hYR
  have l3 : Real.log m + Real.log Y ≤ Real.log X := by
    rw [← Real.log_mul hmR.ne' hYR.ne']
    apply Real.log_le_log (by positivity)
    have : ((Y * m : ℕ) : ℝ) ≤ X := by exact_mod_cast hYm
    push_cast at this; linarith
  have hsub : Finset.Icc 1 Y ⊆ Finset.Icc 1 X := Finset.Icc_subset_Icc_right hYX
  have s1 := Finset.sum_sdiff (f := fun n : ℕ => a n / (n : ℝ)) hsub
  have s2 : ∑ n ∈ Finset.Icc 1 X \ Finset.Icc 1 Y, a n / (n : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 X \ Finset.Icc 1 Y, a n * ((m : ℝ) / X) := by
    apply Finset.sum_le_sum
    intro n hn
    simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le] at hn
    have hYn : Y + 1 ≤ n := hn.2 hn.1.1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1.1
    have hXn : X < n * m := by
      calc X < Y * m + m := hXlt
        _ = (Y + 1) * m := by ring
        _ ≤ n * m := Nat.mul_le_mul_right m hYn
    have hXn' : (X : ℝ) < n * m := by exact_mod_cast hXn
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (ha n)
    rw [div_le_div_iff₀ hn0 hXR]
    linarith
  have s3 : ∑ n ∈ Finset.Icc 1 X \ Finset.Icc 1 Y, a n * ((m : ℝ) / X) ≤
      (∑ n ∈ Finset.Icc 1 X, a n) * ((m : ℝ) / X) := by
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun n _ _ => ha n)
  have key : 1 ≤ (∑ n ∈ Finset.Icc 1 X, a n) * ((m : ℝ) / X) := by linarith
  have key' : 1 ≤ (∑ n ∈ Finset.Icc 1 X, a n) * (m : ℝ) / X := by rwa [mul_div_assoc]
  rw [le_div_iff₀ hXR] at key'
  have e : (1 / (m : ℝ)) * X = X / m := by ring
  rw [e, div_le_iff₀ hmR]
  linarith

theorem main (a : ℕ → ℝ) (ha : ∀ n : ℕ, 0 ≤ a n)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |Finset.sum (Finset.Icc 1 X) (fun n => a n * ((X / n : ℕ) : ℝ)) -
        (X : ℝ) * Real.log (X : ℝ)| ≤ C * (X : ℝ)) :
    ∃ (c1 c2 : ℝ) (X0 : ℕ), 0 < c1 ∧ 0 < c2 ∧ 2 ≤ X0 ∧
      ∀ X : ℕ, X0 ≤ X →
        c1 * (X : ℝ) ≤ Finset.sum (Finset.Icc 1 X) a ∧
        Finset.sum (Finset.Icc 1 X) a ≤ c2 * (X : ℝ) := by
  obtain ⟨C, hC, hT⟩ := h
  have hM : 0 ≤ a 1 + a 2 + a 3 := by linarith [ha 1, ha 2, ha 3]
  have hU := upper a ha C hC hT
  generalize a 1 + a 2 + a 3 = M at hM hU
  have hc2 : 0 < 2 * (2 * C + 4) + M := by linarith
  have hA : ∀ X : ℕ, 1 ≤ X → ∑ n ∈ Finset.Icc 1 X, a n ≤ (2 * (2 * C + 4) + M) * X := by
    intro X hX
    have h1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith [hU X, mul_nonneg hM (sub_nonneg.mpr h1)]
  generalize 2 * (2 * C + 4) + M = c2 at hc2 hA
  have hmge : Real.exp (2 * C + c2 + 1) ≤ (⌈Real.exp (2 * C + c2 + 1)⌉₊ : ℝ) := Nat.le_ceil _
  generalize ⌈Real.exp (2 * C + c2 + 1)⌉₊ = m at hmge
  have hmR : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hmge
  have hm : 1 ≤ m := Nat.cast_pos.mp hmR
  have hlogm : 2 * C + c2 + 1 ≤ Real.log m := (Real.le_log_iff_exp_le hmR).mpr hmge
  refine ⟨1 / (m : ℝ), c2, 2 * m, by positivity, hc2, by omega, fun X hX => ⟨?_, ?_⟩⟩
  · exact lower a ha C c2 hT hA m hm hlogm X hX
  · exact hA X (by omega)

end ShapiroTauberian

theorem Conjectures.Goldbach.Shapiro1950TauberianChebyshevThetaEquivalence : (letI := Classical.propDecidable;
∀ (a : ℕ → ℝ), (∀ n : ℕ, 0 ≤ a n) →
  (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
    |Finset.sum (Finset.Icc 1 X) (fun n => a n * ((X / n : ℕ) : ℝ)) - (X : ℝ) * Real.log (X : ℝ)| ≤ C * (X : ℝ)) →
  ∃ (c1 c2 : ℝ) (X0 : ℕ), 0 < c1 ∧ 0 < c2 ∧ 2 ≤ X0 ∧
    ∀ X : ℕ, X0 ≤ X →
      c1 * (X : ℝ) ≤ Finset.sum (Finset.Icc 1 X) a ∧
      Finset.sum (Finset.Icc 1 X) a ≤ c2 * (X : ℝ)) := by
  intro a ha h
  exact ShapiroTauberian.main a ha h
