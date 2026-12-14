import Mathlib

theorem Conjectures.Goldbach.GranvilleReciprocalStripMultipleDiscrepancy : (by
  classical
  exact ∀ (N Y w C : ℝ) (r R : ℕ),
    0 < N → 0 < Y → 0 ≤ w → w ≤ 1 → 0 ≤ C → 0 < r → 0 < R →
    let J := Finset.Icc ⌈Y / (r : ℝ)⌉₊ ⌊2 * Y / (r : ℝ)⌋₊
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let B : ℕ → ℂ := fun k => ∑ j ∈ J, e ((k : ℝ) * N ^ 2 / ((r : ℝ) * (j : ℝ)))
    let h : ℝ := ((J.filter (fun j => ρ (N ^ 2 / ((r : ℝ) * (j : ℝ))) ≤ w/2)).card : ℝ)
    |h - w * (J.card : ℝ)| ≤ C * ((J.card : ℝ) / ((R : ℝ) + 1) +
      ∑ k ∈ Finset.Icc 1 R, ‖B k‖ / (k : ℝ)) →
    (∀ k ∈ Finset.Icc 1 R, ‖B k‖ ≤ C *
      (Real.sqrt (k : ℝ) * N / Real.sqrt Y +
        Y * Real.sqrt Y / (Real.sqrt (k : ℝ) * N * (r : ℝ)))) →
    |h - w * Y / (r : ℝ)| ≤ (1+C) * (1 + Y / ((r : ℝ)*((R : ℝ)+1))) +
      C^2 * (2*N*Real.sqrt (R : ℝ) / Real.sqrt Y + 3*Y*Real.sqrt Y / (N*(r : ℝ)))) := by
  classical
  intro N Y w C r R hN hY hw hw1 hc hr hR J ρ e B h hd hb
  have hr' : 0 < (r:ℝ) := by positivity
  have aux (m : ℕ) (hm : 1 ≤ m) :
      (∑ k ∈ Finset.Icc 1 m, 1 / Real.sqrt k) ≤ 2 * Real.sqrt m ∧
      (∑ k ∈ Finset.Icc 1 m, 1 / (Real.sqrt k * (k:ℝ))) ≤ 3 - 2 / Real.sqrt m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
      have hs : 0 < Real.sqrt m := by positivity
      have ht : 0 < Real.sqrt (↑(m+1:ℕ)) := by positivity
      have hv := Real.sq_sqrt (show 0 ≤ (↑(m+1:ℕ):ℝ) by positivity)
      have he : (↑(m+1:ℕ):ℝ) = (m:ℝ)+1 := by norm_cast
      have hl : Real.sqrt m ≤ Real.sqrt (↑(m+1:ℕ)) := Real.sqrt_le_sqrt (by linarith)
      have hh : 1 / Real.sqrt (↑(m+1:ℕ)) ≤
          2 * (Real.sqrt (↑(m+1:ℕ)) - Real.sqrt m) := by
        apply (div_le_iff₀ ht).mpr
        nlinarith [sq_nonneg (Real.sqrt (↑(m+1:ℕ)) - Real.sqrt m), Real.sq_sqrt hm'.le]
      refine ⟨by linarith [ih.1], ?_⟩
      have hh' : 1 / (Real.sqrt (↑(m+1:ℕ)) * (↑(m+1:ℕ):ℝ)) ≤
          2 / Real.sqrt m - 2 / Real.sqrt (↑(m+1:ℕ)) := by
        calc
          _ = (1 / Real.sqrt (↑(m+1:ℕ))) / (↑(m+1:ℕ):ℝ) := by ring
          _ ≤ (2 * (Real.sqrt (↑(m+1:ℕ)) - Real.sqrt m)) /
              (Real.sqrt m * Real.sqrt (↑(m+1:ℕ))) :=
            div_le_div₀ ((by positivity : 0 ≤ 1 / Real.sqrt (↑(m+1:ℕ))).trans hh) hh (by positivity) (by nlinarith)
          _ = _ := by field_simp
      linarith [ih.2]
  obtain ⟨h1,h2⟩ := aux R hR
  have h3 : (∑ k ∈ Finset.Icc 1 R, 1 / (Real.sqrt k * (k:ℝ))) ≤ 3 :=
    h2.trans (sub_le_self _ (by positivity))
  have hsum : (∑ k ∈ Finset.Icc 1 R, ‖B k‖ / (k:ℝ)) ≤
      C * (2*N*Real.sqrt R / Real.sqrt Y + 3*Y*Real.sqrt Y / (N*r)) := by
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 R, C * (N / Real.sqrt Y * (1 / Real.sqrt k) +
          (Y*Real.sqrt Y / (N*r)) * (1 / (Real.sqrt k * (k:ℝ)))) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : 0 < (k:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hs : 0 < Real.sqrt k := by positivity
        refine (div_le_div_of_nonneg_right (hb k hk) hk'.le).trans (le_of_eq ?_)
        field_simp
        simp only [Real.sq_sqrt hk'.le] <;> ring
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hc
        convert add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ N / Real.sqrt Y))
          (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Y*Real.sqrt Y / (N*r))) using 1
        ring
  have hj : |(J.card:ℝ) - Y/r| ≤ 1 := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ Y/(r:ℝ) by positivity)
    have hce := Nat.le_ceil (Y/(r:ℝ))
    have hfl := Nat.floor_le (show 0 ≤ 2*Y/(r:ℝ) by positivity)
    have hft := Nat.lt_floor_add_one (2*Y/(r:ℝ))
    rw [show 2*Y/(r:ℝ) = 2*(Y/r) by ring] at hfl hft
    have hn : ⌈Y / (r:ℝ)⌉₊ ≤ ⌊2*Y/(r:ℝ)⌋₊+1 := by
      apply Nat.ceil_le.mpr
      push_cast
      rw [show 2*Y/(r:ℝ) = 2*(Y/r) by ring]
      linarith [show 0 < Y/(r:ℝ) by positivity]
    unfold J
    rw [Nat.card_Icc, Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]
    rw [show 2*Y/(r:ℝ) = 2*(Y/r) by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hj' : (J.card:ℝ) / (R+1:ℝ) ≤ 1 + Y/((r:ℝ)*(R+1)) := by
    rw [show Y/((r:ℝ)*(R+1)) = Y/r/((R:ℝ)+1) by field_simp]
    rw [← sub_le_iff_le_add, ← sub_div]
    exact (div_le_iff₀ (by positivity : 0 < (R:ℝ)+1)).mpr (by linarith [(abs_le.mp hj).2, Nat.cast_nonneg (α := ℝ) R])
  have hw' : |w * (J.card:ℝ) - w * Y / r| ≤ 1 := by
    rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg hw]
    exact (mul_le_mul hw1 hj (abs_nonneg _) (by norm_num)).trans (by norm_num)
  refine (abs_sub_le h (w*(J.card:ℝ)) (w*Y/r)).trans ?_
  have H := mul_le_mul_of_nonneg_left (add_le_add hj' hsum) hc
  linarith [show 0 ≤ Y/((r:ℝ)*(R+1)) by positivity]
