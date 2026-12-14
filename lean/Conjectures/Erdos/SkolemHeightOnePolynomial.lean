import Mathlib
import Conjectures.Erdos.Ms19VojtaProductCount

/- OurGoldbachProofs, general-skolem-decidability §5.2 and §7.1.
   The normalized height operations are the verified OpenAI/math
   library imported by socool1345’s Ms19VojtaProductCount.
   For any rational projective vector with a unit coordinate, scale once to
   clear denominators and once to remove the gcd of all coefficients. -/

open OAI.NumberTheory.Transcendence.Arith Polynomial
open scoped nonZeroDivisors

private theorem skPrimitive {n : ℕ} (v : Fin (n+1) → ℚ) (hv : 1 ∈ Set.range v) :
    ∃ (a : Fin (n+1) → ℤ) (c : ℚ), c ≠ 0 ∧ (Int.cast ∘ a : _ → ℚ) = c • v ∧
       Finset.univ.gcd a = 1 := by
  classical
  obtain ⟨i, hi⟩ := hv
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ v
  have hb' : ∀ j, ∃ w : ℤ, (w : ℚ) = ((b.val : ℤ) : ℚ) * v j := by
    intro j
    obtain ⟨w, hw⟩ := hb j
    exact ⟨w, by simpa [Algebra.smul_def] using hw⟩
  choose w hw using hb'
  have hb0 : ((b.val : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero b.property
  have hwi : w i ≠ 0 := by
    intro he
    exact hb0 (by simpa [hi, he] using (hw i).symm)
  have hg : (↑(Finset.univ.gcd w) : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.gcd_ne_zero_iff.mpr ⟨i, Finset.mem_univ i, hwi⟩)
  obtain ⟨a, ha, hprim⟩ := Finset.extract_gcd w Finset.univ_nonempty
  refine ⟨a, (↑(Finset.univ.gcd w) : ℚ)⁻¹ * ↑b.val,
    mul_ne_zero (inv_ne_zero hg) hb0, ?_, hprim⟩
  funext j
  change (a j : ℚ) = _ * _ * v j
  rw [mul_assoc, ← hw j, ha j (Finset.mem_univ j), Int.cast_mul, inv_mul_cancel_left₀ hg]

private theorem skBound {K : Type} [Field K] [NumberField K] (x : K) (D : ℕ)
    (hd : (minpoly ℚ x).natDegree ≤ D) (hx : Height.logHeight₁ x ≤ (Module.finrank ℚ K : ℝ)) :
    affineHeight (minpoly ℚ x).coeff ≤ Real.log ((6 : ℝ)^D) := by
  let s : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have h := affineHeight_minpoly_le (s x)
  rw [minpoly.algHom_eq s s.injective, height_map, height_eq] at h
  have hlog : 1 ≤ Real.log 3 := by
    exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)).mpr (by linarith [Real.exp_one_lt_d9])
  have hr : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have he := (div_le_one hr).mpr hx
  rw [Real.log_pow, show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (he.trans hlog)) (by positivity)
    |>.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd)
      (add_nonneg (Real.log_nonneg (by norm_num)) (by linarith))))

theorem Conjectures.Erdos.SkolemHeightOnePolynomial : (by
  classical
  exact
    ∀ D : ℕ, 1 ≤ D →
    ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ D →
    ∀ x : K, Height.logHeight₁ x ≤ (Module.finrank ℚ K : ℝ) →
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ D ∧ Polynomial.aeval x P = 0 ∧
      ∀ j : ℕ, (P.coeff j).natAbs ≤ 6^D) := by
  classical
  intro D _ K _ _ hD x hx
  let p := minpoly ℚ x
  have hdeg : p.natDegree ≤ D := (minpoly.natDegree_le x).trans hD
  let v : Fin (D+1) → ℚ := fun i => p.coeff i.val
  have hm : p.Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hv : 1 ∈ Set.range v := ⟨⟨p.natDegree, Nat.lt_succ_of_le hdeg⟩, hm.coeff_natDegree⟩
  obtain ⟨a,c,hc,ha,hg⟩ := skPrimitive v hv
  have ha' (i : Fin (D+1)) : (a i : ℚ) = c * p.coeff i.val := congrFun ha i
  have hbound := (affineHeight_comp_le p.coeff.finite_range (Fin.val (n := D+1))).trans
    (skBound x D hdeg hx)
  change affineHeight v ≤ _ at hbound
  rw [affineHeight_of_one hv, projectiveHeight_eq (Set.finite_range v), Module.finrank_self,
    Nat.cast_one, div_one, ← Height.logHeight_smul_eq_logHeight v hc, ← ha,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hg] at hbound
  have hmax : ((⨆ i, |a i| : ℤ) : ℝ) ≤ (6 : ℝ)^D := by
    exact (Real.log_le_log_iff (by
      obtain ⟨i, hi⟩ := hv
      have hi' : a i ≠ 0 := by
        intro he
        have hi'' := congrFun ha i
        simp [he, hi] at hi''
        exact hc hi''.symm
      exact_mod_cast (abs_pos.mpr hi').trans_le (Finite.le_ciSup (fun j => |a j|) i))
      (by positivity)).mp hbound
  let P := Polynomial.ofFn (D+1) a
  have hmap : P.map (algebraMap ℤ ℚ) = C c * p := by
    ext i
    rw [coeff_map, coeff_C_mul]
    by_cases hi : i < D+1
    · simpa [P, hi] using ha' ⟨i, hi⟩
    · have hie := coeff_eq_zero_of_natDegree_lt (p := p) (n := i) (by omega)
      simp [P, ofFn_coeff_eq_zero_of_ge a (le_of_not_gt hi), hie]
  refine ⟨P, ?_, Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega : 1 ≤ D + 1) a), ?_, ?_⟩
  · intro he
    apply mul_ne_zero (C_ne_zero.mpr hc) hm.ne_zero
    simpa [he] using hmap.symm
  · rw [← aeval_map_algebraMap ℚ x, hmap, map_mul, show aeval x p = 0 from minpoly.aeval ℚ x,
      mul_zero]
  · intro j
    by_cases hj : j < D+1
    · rw [show P.coeff j = a ⟨j, hj⟩ from ofFn_coeff_eq_val_of_lt a hj]
      have hu := (Finite.le_ciSup (fun i => |a i|) ⟨j,hj⟩)
      have hu' : |a ⟨j,hj⟩| ≤ (6 : ℤ)^D := hu.trans (by exact_mod_cast hmax)
      exact_mod_cast (show (↑(a ⟨j,hj⟩).natAbs : ℤ) ≤ (6 : ℤ)^D from by simpa using hu')
    · rw [show P.coeff j = 0 from ofFn_coeff_eq_zero_of_ge a (le_of_not_gt hj)]
      simp
