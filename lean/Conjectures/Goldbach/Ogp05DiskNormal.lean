import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll

-- The modulus costs at most a quarter of the exponent in the uniform estimate.
theorem Conjectures.Goldbach.Ogp05DiskNormal : (by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
     sInf {s : ℝ | ∃ (q : GaussianInt) (χ : GaussianInt → ℂ) (m : ℤ) (t : ℝ),
      1 ≤ N q ∧ N q ≤ Q ∧ (|m| : ℝ) ≤ M ∧ |t| ≤ T ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u * ι u ^ m = 1) ∧
      s = (∑' z : GaussianInt, if Prime z ∧ N z ≤ X then
       (1-(f z * star (χ z) * Complex.exp (-Complex.I * (((j : ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z else 0)/4}
    ∃ C : ℝ, 0 < C ∧ ∀ (X Q M T : ℝ) (f g : GaussianInt → ℂ) (j : ℕ) (β : GaussianInt),
    3 ≤ X → B f → B g → J f j →
    let l := Real.log X
    let b := 1/(200*1000*Real.exp 1000)
    let d := D X Q M T f j
    let L := min (l^(1/200000 : ℝ)) (Real.exp (d/40))
    l^(4/200000 : ℝ) ≤ Q → 4*l^(30/200000 : ℝ)*Real.sqrt X + 20*l ≤ min M T →
    ∀ η q : GaussianInt, 1 ≤ N η → N η ≤ L^(1/100 : ℝ) → q ≠ 0 → N q ≤ L^(b/4) → 
    let R := ‖∑' z : GaussianInt, if N z ≤ X ∧ q ∣ z-β then f z*g (z+η) else 0‖/(Real.pi*X)
    N q * R ≤ C*(Real.exp (-b*d/80)+l^(-b/400000))) := by
  classical
  intro N ι B J D
  obtain ⟨C, hC, hall⟩ := Conjectures.Goldbach.Ogp05DiskAll
  refine ⟨C, hC, ?_⟩
  intro X Q M T f g j β hX hf hg hj l b d L hQ hMT η q hη hηL hq hqL R
  have hR : R ≤ C * L ^ (-b) :=
    hall X Q M T f g j β hX hf hg hj hQ hMT η q hη hηL hq
  have hl : 0 < l := Real.log_pos (by linarith)
  have hb : 0 < b := by unfold b; positivity
  have hL : 0 < L := lt_min (Real.rpow_pos_of_pos hl _) (Real.exp_pos _)
  have h1 : 1 ≤ L := by
    by_contra! h
    exact (not_lt_of_ge (hη.trans hηL)) (Real.rpow_lt_one hL.le h (by norm_num))
  have hr : 0 ≤ R := by
    unfold R
    exact div_nonneg (norm_nonneg _) (mul_pos Real.pi_pos (by linarith)).le
  have hdecay : L ^ (-b/2) ≤ Real.exp (-b*d/80) + l ^ (-b/400000) := by
    unfold L
    rcases le_total (l ^ (1/200000 : ℝ)) (Real.exp (d/40)) with h | h
    · rw [min_eq_left h, ← Real.rpow_mul hl.le,
        show (1/200000 : ℝ) * (-b/2) = -b/400000 by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [min_eq_right h, ← Real.exp_mul,
        show d/40 * (-b/2) = -b*d/80 by ring]
      exact le_add_of_nonneg_right (Real.rpow_pos_of_pos hl _).le
  calc
    N q * R ≤ L ^ (b/4) * (C * L ^ (-b)) :=
      mul_le_mul hqL hR hr (Real.rpow_pos_of_pos hL _).le
    _ = C * L ^ (b/4 + -b) := by rw [Real.rpow_add hL, mul_left_comm]
    _ ≤ C * L ^ (-b/2) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hC.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hdecay hC.le
