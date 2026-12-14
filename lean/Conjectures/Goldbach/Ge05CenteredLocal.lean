import Mathlib

theorem Conjectures.Goldbach.Ge05CenteredLocal : (by
  classical
  exact
    (∀ (k : ℕ) (N_p : Fin k → ℝ) (hit : Fin k → Bool),
      (∀ i : Fin k, 0 < N_p i) →
      (Finset.univ : Finset (Fin k)).prod
          (fun i => (if hit i then (1 : ℝ) else 0) - 1 / N_p i) =
        ((Finset.univ : Finset (Fin k)).powerset).sum (fun I =>
          ((-1 : ℝ) ^ I.card) * (1 / (I.prod N_p)) *
            (((Finset.univ : Finset (Fin k)) \ I).prod
              (fun i => if hit i then (1 : ℝ) else 0)))) ∧
    (let sgn_c : ℂ → ℂ := fun w => if w = 0 then 0 else w / (‖w‖ : ℂ)
     ∀ u v : ℂ, star (sgn_c (u * v)) * u = (‖u‖ : ℂ) * star (sgn_c v)) ∧
    (∀ (F : Type) [Field F] [Fintype F],
      let q : ℤ := Fintype.card F
      (((Finset.univ : Finset (F × F × F)).filter (fun t =>
        t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ t.1 + t.2.1 - t.2.2 ≠ 0)).card : ℤ)
        = (q - 1) * (q^2 - 3*q + 3))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro k N h _
    rw [Finset.prod_sub (fun i => if h i then (1 : ℝ) else 0) (fun i => 1 / N i)]
    apply Finset.sum_congr rfl
    intro I _
    rw [Finset.prod_div_distrib, Finset.prod_const_one, mul_right_comm]
  · dsimp only
    intro u v
    by_cases hu : u = 0
    · simp [hu]
    by_cases hv : v = 0
    · simp [hv]
    simp only [if_neg hu, if_neg hv, if_neg (mul_ne_zero hu hv), Complex.star_def,
      map_div₀, map_mul, norm_mul, Complex.ofReal_mul, Complex.conj_ofReal]
    have e := Complex.mul_conj u
    rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow] at e
    have a : (‖u‖ : ℂ) ≠ 0 := by simp [hu]
    have b : (‖v‖ : ℂ) ≠ 0 := by simp [hv]
    field_simp
    linear_combination (starRingEnd ℂ v) * e
  · intro F _ _
    let q : ℤ := Fintype.card F
    have hz (a : F) :
        (∑ z : F, if z ≠ 0 ∧ a - z ≠ 0 then (1 : ℤ) else 0) =
          q - 2 + (if a = 0 then 1 else 0) := by
      have eq (z : F) : (if z ≠ 0 ∧ a - z ≠ 0 then (1 : ℤ) else 0) =
          (1 - (if z = 0 then 1 else 0)) - (if z = a then (if a = 0 then 0 else 1) else 0) := by
        simp only [sub_ne_zero]
        grind
      simp_rw [eq]
      simp [Finset.sum_sub_distrib, q]
      split <;> ring
    have hy (x : F) (hx : x ≠ 0) :
        (∑ y : F, ∑ z : F, if x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x + y - z ≠ 0 then (1 : ℤ) else 0) =
          q^2 - 3*q + 3 := by
      have eq (y : F) : (∑ z : F, if x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x + y - z ≠ 0 then (1 : ℤ) else 0) =
          (q - 2 - (if y = 0 then q - 2 else 0)) + (if y = -x then 1 else 0) := by
        by_cases h : y = 0
        · simp [h, hx]
        simp only [hx, h, ne_eq, not_false_eq_true, true_and, if_false, sub_zero]
        rw [hz, add_eq_zero_iff_neg_eq]
        simp [eq_comm]
      simp_rw [eq]
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, q]
      ring
    dsimp only
    rw [← Finset.sum_boole, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have eq (x : F) : (∑ y : F, ∑ z : F, if x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x + y - z ≠ 0 then (1 : ℤ) else 0) =
        (q^2 - 3*q + 3) - (if x = 0 then q^2 - 3*q + 3 else 0) := by
      by_cases h : x = 0
      · simp [h]
      rw [hy x h, if_neg h, sub_zero]
    simp_rw [eq]
    simp [Finset.sum_sub_distrib, q]
    ring
