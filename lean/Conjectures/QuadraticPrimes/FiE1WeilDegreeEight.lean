import Conjectures.QuadraticPrimes.FiE1WeilDegreeEight.Bound
import Conjectures.QuadraticPrimes.FiE1WeilDegreeEight.Descent

theorem Conjectures.QuadraticPrimes.FiE1WeilDegreeEight : (∀ (p : ℕ) [Fact p.Prime], 2 < p →
∀ f : Polynomial (ZMod p), Squarefree f → 1 ≤ f.natDegree → f.natDegree ≤ 8 →
  |((∑ t : ZMod p, quadraticChar (ZMod p) (f.eval t) : ℤ) : ℝ)| ≤
    (f.natDegree - (1 : ℝ)) * Real.sqrt p) := by
  intro p hp hp2 f hs hd _
  classical
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  let χ : DirichletCharacter ℂ p :=
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ (x : ZMod p) : χ x = (quadraticChar (ZMod p) x : ℂ) := rfl
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' hch
  have hun : χ u ≠ 1 := by rw [hχ, hu]; norm_num
  have hc : χ ≠ 1 := fun hh => hun (by rw [hh, MulChar.one_apply_coe])
  have hf : f ≠ 0 := by intro hz; simp [hz] at hd
  have hl := Polynomial.leadingCoeff_ne_zero.mpr hf
  let g := f * Polynomial.C f.leadingCoeff⁻¹
  have hm : g.Monic := Polynomial.monic_mul_leadingCoeff_inv hf
  have he : f = g * Polynomial.C f.leadingCoeff := by
    simp [g, mul_assoc, ← Polynomial.C_mul, hl]
  have hg : Squarefree g := fun x hx => hs x (hx.trans ⟨_,he⟩)
  have hdeg : g.natDegree = f.natDegree := by
    rw [show g = f * Polynomial.C f.leadingCoeff⁻¹ from rfl, Polynomial.natDegree_mul hf
      (by simp [hl]), Polynomial.natDegree_C, add_zero]
  let D := Module.finrank (ZMod p) g.SplittingField
  have hD : 0 < D := Module.finrank_pos
  have hb : ‖∑ x : ZMod p, χ (g.eval x)‖ ≤
      ((g.natDegree : ℝ) - 1) * Real.sqrt p := by
    refine FiWeil.descent hp.out χ g hm hg (by omega) ⟨u,u.ne_zero,hun⟩ D hD ?_
    let B := 100 * (g.natDegree * orderOf χ + 2)^2 * (orderOf χ)^2
    refine ⟨max B 1, FiWeil.scale g.natDegree (orderOf χ), by unfold FiWeil.scale; positivity,
      fun k hk => ?_⟩
    have hdk : k ≤ D*k := Nat.le_mul_of_pos_left _ hD
    apply FiWeil.extension_bound hp.out (by omega) χ hc g hm hg (by omega)
    · exact dvd_mul_of_dvd_right (dvd_mul_right D k) _
    · exact (show B ≤ D*k by omega).trans (Nat.lt_pow_self (by omega : 1 < p)).le
  have hn : ‖χ f.leadingCoeff‖ = 1 := by
    rw [hχ]
    by_cases h : quadraticChar (ZMod p) f.leadingCoeff = 1
    · simp [h]
    · rw [(quadraticChar_eq_neg_one_iff_not_one hl).mpr h]
      simp
  have hsum : (∑ x : ZMod p, χ (f.eval x)) =
      (∑ x : ZMod p, χ (g.eval x)) * χ f.leadingCoeff := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_lhs => rw [he, Polynomial.eval_mul, Polynomial.eval_C, map_mul]
  rw [← Complex.norm_intCast, Int.cast_sum, ← hdeg]
  simp_rw [← hχ]
  rw [hsum, norm_mul, hn, mul_one]
  exact hb
