import Mathlib
import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope

theorem Conjectures.Goldbach.DualsmaleStep5bWirtingerAndThreeCircles : (∀ {d : ℕ}, (Nat.ceil (Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15))))) ≤ d → ∀ (c : Fin (d - 1) → ℂ) (A_d : ℂ), (fun (d : ℕ) (c : Fin (d - 1) → ℂ) (A_d : ℂ) => let np := (fun (d : ℕ) (c : Fin (d - 1) → ℂ) (z : ℂ) => (z / ((d : ℕ) : ℂ)) * ((fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun l => z / c l))); (∀ j : Fin (d - 1), c j ≠ 0) ∧ (∃ i j : Fin (d - 1), c i ≠ c j) ∧ ‖A_d‖ = 1 ∧ (∀ j : Fin (d - 1), ‖np d c (c j)‖ ≤ ‖c j‖ / (d : ℝ)) ∧ (∃ (f_c : ℂ → ℂ) (j₁ : Fin (d - 1)), Set.InjOn f_c (Metric.ball (0 : ℂ) 1) ∧ f_c 0 = 0 ∧ (∀ w ∈ Metric.ball (0 : ℂ) 1, np d c (f_c w) = w) ∧ Filter.Tendsto (fun t : ℝ => f_c ((t : ℂ) * A_d)) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (c j₁)) ∧ np d c (c j₁) = A_d) ∧ ((∃ j : Fin (d - 1), (d : ℝ) ≤ ‖c j‖) ∧ (∀ j : Fin (d - 1), ‖c j‖ ≤ 5 * (10 : ℝ) ^ 15 * (d : ℝ))) ∧ (∀ r : ℝ, 0 < r → ((Finset.univ.filter (fun j : Fin (d - 1) => ‖c j‖ ≤ r)).card : ℝ) ≤ 14 * Real.sqrt ((d : ℝ) * r))) d c A_d → ∀ (K_d : Finset (Fin (d - 1))), (∀ j ∈ K_d, ‖(fun (d : ℕ) (c : Fin (d - 1) → ℂ) (z : ℂ) => (z / ((d : ℕ) : ℂ)) * ((fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun l => z / c l))) d c (c j) - A_d‖ < (Real.exp (-Real.exp (1205 * (10 : ℝ) ^ 14))) ∧ (1 - (Real.exp (-Real.exp (1205 * (10 : ℝ) ^ 14)))) * (d : ℝ) < ‖c j‖) → 1 - 4 * (Real.exp (-Real.exp (1205 * (10 : ℝ) ^ 14))) ≤ (K_d.card : ℝ) / (d : ℝ) → 1 - 4 * (Real.exp (-Real.exp (1205 * (10 : ℝ) ^ 14))) ≤ (((fun (d : ℕ) (c : Fin (d - 1) → ℂ) => Finset.univ.filter (fun j : Fin (d - 1) => (d : ℝ) / 2 ≤ ‖c j‖)) d c).card : ℝ) / (d : ℝ) → let u_pts : Fin (d - 1) → ℂ := fun j => c j / ((d : ℕ) : ℂ); ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧ ((Finset.sum ((fun (d : ℕ) (c : Fin (d - 1) → ℂ) => Finset.univ.filter (fun j : Fin (d - 1) => (d : ℝ) / 2 ≤ ‖c j‖)) d c) (fun j => (‖u_pts j‖ ^ 2)⁻¹)) - 2 * (u₀ * Finset.sum ((fun (d : ℕ) (c : Fin (d - 1) → ℂ) => Finset.univ.filter (fun j : Fin (d - 1) => (d : ℝ) / 2 ≤ ‖c j‖)) d c) (fun j => (u_pts j)⁻¹)).re + (((fun (d : ℕ) (c : Fin (d - 1) → ℂ) => Finset.univ.filter (fun j : Fin (d - 1) => (d : ℝ) / 2 ≤ ‖c j‖)) d c).card : ℝ) ≤ ((10 : ℝ)⁻¹ ^ 20) * (d : ℝ)) ∧ (∀ z : ℂ, ‖z‖ ≤ 4 * (4 * Real.exp (8 * ((10 : ℝ) ^ 16))) → ‖(fun (d : ℕ) (c : Fin (d - 1) → ℂ) (z : ℂ) => (z / ((d : ℕ) : ℂ)) * ((fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun l => z / c l))) d c z - A_d * (1 - Complex.exp (-z / A_d))‖ ≤ (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * (4 * Real.exp (8 * ((10 : ℝ) ^ 16))))) ∧ (∀ j : Fin (d - 1), 2 * (4 * Real.exp (8 * ((10 : ℝ) ^ 16))) < ‖c j‖)) := by
  intro d hd c0 A0 hpack
  -- The hypothesis package is the one of Step 5A (the listed dependency), and it is contradictory:
  -- rescale to the first inverse branch, get the Step 5B approximation for the rescaled copy from the
  -- verified Step 5A development, and close with the three regimes of the sixth part. The chain below follows the
  -- verified Step 5A proof; every conclusion of Step 5B then holds by ex falso.
  rcases hpack with ⟨hc0_ne, hc0_not_eq, _hA0, hweak0, _hfc0, _hrange0, _hsqrt0⟩
  have hd_ge_ceil : Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15))) ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have hd3600 : 3600 ≤ d := by
    have h1 : (3600 : ℝ) ≤ 121 * (10 : ℝ) ^ 15 := by norm_num
    have h2 : 121 * (10 : ℝ) ^ 15 ≤ Real.exp (121 * (10 : ℝ) ^ 15) := by
      linarith [Real.add_one_le_exp (121 * (10 : ℝ) ^ 15)]
    have h3 : Real.exp (121 * (10 : ℝ) ^ 15) ≤ Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)) := by
      linarith [Real.add_one_le_exp (Real.exp (121 * (10 : ℝ) ^ 15))]
    have h4 : Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)) ≤
        Real.exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15))) := by
      linarith [Real.add_one_le_exp (Real.exp (Real.exp (121 * (10 : ℝ) ^ 15)))]
    exact_mod_cast ((h1.trans h2).trans (h3.trans h4)).trans hd_ge_ceil
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbad : ¬ ∃ k : Fin (d - 1),
      1 ≤ ‖DualSmale.criticalQuotient (fun j => c0 k / c0 j)‖ ∧
      ((∃ i j, c0 i ≠ c0 j) → 1 < ‖DualSmale.criticalQuotient (fun j => c0 k / c0 j)‖) := by
    rintro ⟨k, _, hk_gt⟩
    have hgt1 : 1 < ‖DualSmale.criticalQuotient (fun j => c0 k / c0 j)‖ := hk_gt hc0_not_eq
    have hwk : ‖DualSmale.normalizedEval d c0 (c0 k)‖ ≤ ‖c0 k‖ / (d : ℝ) := hweak0 k
    rw [DualSmale.normalizedEval, norm_mul, norm_div, Complex.norm_natCast] at hwk
    have hck_pos : 0 < ‖c0 k‖ / (d : ℝ) := div_pos (norm_pos_iff.mpr (hc0_ne k)) hd_pos
    have hgt : ‖c0 k‖ / (d : ℝ) <
        (‖c0 k‖ / (d : ℝ)) * ‖DualSmale.criticalQuotient (fun j => c0 k / c0 j)‖ :=
      lt_mul_of_one_lt_right hck_pos hgt1
    linarith only [hwk, hgt]
  obtain ⟨_ρ, c', A', _hρ, _hc_scale, hc'_ne, hc'_not_eq, hA', hweak', f_c', j₁, hQinv, hQsing⟩ :=
    DualSmale.Proofs.exists_rescaled_first_inverse hd3600 c0 hc0_ne hc0_not_eq hbad
  have hQ := DualSmale.normalized_criticalPolynomial hd2 c' hc'_ne
  have hm := DualSmale.Proofs.layerMass_lt hd2 hQ hQinv hQsing (h := 1 / 2) (by norm_num) (by norm_num)
  have hmass : 6 / 25 < DualSmale.layerMassM (DualSmale.criticalPolynomial c') A' (c' j₁) (1 / 2) := by
    norm_num at hm ⊢; exact hm
  have hmin : ∀ j : Fin (d - 1), 1 / 4 ≤ ‖c' j‖ := fun j =>
    DualSmale.Proofs.first_inverse_crit_ge_quarter hQ hQinv
      ((DualSmale.Proofs.crit_iff_index c' hc'_ne (c' j)).mpr ⟨j, rfl⟩)
  obtain ⟨_hradius', hsqrt'⟩ :=
    DualSmale.Proofs.normalized_copy_bounds hd3600 c' hc'_ne hmin hweak' hA' hQsing.2.2.1 hQsing.2.1 hmass
  have hweak'_poly : ∀ j, ‖(DualSmale.criticalPolynomial c').eval (c' j)‖ ≤ ‖c' j‖ / (d : ℝ) := fun j => by
    rw [DualSmale.eval_criticalPolynomial hd2 c' (c' j)]
    exact hweak' j
  have hcount'_poly : ∀ s : ℝ, 0 < s →
      (((DualSmale.criticalCopies (DualSmale.criticalPolynomial c')).filter (fun z => ‖z‖ ≤ s)).card : ℝ) ≤
        14 * Real.sqrt ((d : ℝ) * s) := fun s hs => by
    rw [DualSmale.criticalCopies_criticalPolynomial c' hc'_ne, Multiset.filter_map, Multiset.card_map]
    exact hsqrt' s hs
  obtain ⟨u₀', hu₀', hvarG', happrox'_poly, hclear'⟩ :=
    DualSmale.Step5a.step5b_happrox_and_hclear hd hc'_ne hweak'_poly hcount'_poly hQinv hQsing
  have happrox' : ∀ z : ℂ, ‖z‖ ≤ 4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)) →
      ‖DualSmale.normalizedEval d c' z - A' * (1 - Complex.exp (-z / A'))‖ ≤
        (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16))) := fun z hz => by
    rw [← DualSmale.eval_criticalPolynomial hd2 c' z]
    exact happrox'_poly z hz
  obtain ⟨S⟩ :=
    DualSmale.Sec6.build_sec6_split_data hd c' A' u₀' hc'_ne hc'_not_eq hA' hweak' hsqrt' hu₀' hvarG' happrox' hclear'
  refine False.elim ?_
  by_cases hk0 : S.k = 0
  · exact DualSmale.Sec6.sec6_regime1_k_eq_zero S hk0
  · by_cases hk_le : S.k ≤ 10 ^ 15
    · exact DualSmale.Sec6.sec6_regime2_small_k S (Nat.pos_of_ne_zero hk0) hk_le
    · exact DualSmale.Sec6.sec6_regime3_large_k S (Nat.lt_of_not_ge hk_le) hA' happrox'
