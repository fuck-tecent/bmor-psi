import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5HeckeL1A

/-!
# 3-4-1 Inequality, Character Lifting, and Nonnegative Taylor Derivatives on `Cyc5`

Continuation of `Cyc5HeckeL1A`:
* 3-4-1 trigonometric inequality `hecke_three_four_one`
* Character lifting `hecke_liftChar` across moduli with exact Euler-factor ratio
* Nonnegativity of Taylor derivatives at `s = 2` for 2-factor and 4-factor real quadratic products
-/

namespace Cyc5Mitsui

open Complex Real Finset

/-! ### Section 3: The 3-4-1 Trigonometric Inequality -/

private lemma hecke_re_tsum_comb {a b c : ℕ → ℂ}
    (ha : Summable a) (hb : Summable b) (hc : Summable c) :
    3 * (∑' n, a n).re + 4 * (∑' n, b n).re + (∑' n, c n).re =
      ∑' n, (3 * (a n).re + 4 * (b n).re + (c n).re) := by
  have hra : Summable (fun n => (a n).re) := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.summable ha
  have hrb : Summable (fun n => (b n).re) := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.summable hb
  have hrc : Summable (fun n => (c n).re) := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.summable hc
  have hta : (∑' n, a n).re = ∑' n, (a n).re := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.hasSum ha.hasSum).tsum_eq.symm
  have htb : (∑' n, b n).re = ∑' n, (b n).re := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.hasSum hb.hasSum).tsum_eq.symm
  have htc : (∑' n, c n).re = ∑' n, (c n).re := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.hasSum hc.hasSum).tsum_eq.symm
  rw [hta, htb, htc, ← tsum_mul_left, ← tsum_mul_left,
    ← (hra.mul_left 3).tsum_add (hrb.mul_left 4),
    ← ((hra.mul_left 3).add (hrb.mul_left 4)).tsum_add hrc]

/-- Classical 3-4-1 inequality for 3-parameter Hecke L-series on `Re(s) > 1`. -/
theorem hecke_three_four_one (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(deriv (hecke_LSeries q 1 0 0 0) (σ : ℂ) /
          hecke_LSeries q 1 0 0 0 (σ : ℂ))).re +
        4 * (-(deriv (hecke_LSeries q χ m k1 k2) ((σ : ℂ) + (t : ℂ) * Complex.I) /
          hecke_LSeries q χ m k1 k2 ((σ : ℂ) + (t : ℂ) * Complex.I))).re +
        (-(deriv (hecke_LSeries q (χ ^ 2) (hecke_sqM χ m k2) (hecke_sqK1 χ k1 k2) (hecke_sqK2 k2))
            ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) /
          hecke_LSeries q (χ ^ 2) (hecke_sqM χ m k2) (hecke_sqK1 χ k1 k2) (hecke_sqK2 k2)
            ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I))).re := by
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I).re := by simp [hσ]
  rw [hecke_neg_logDeriv_eq_vonMangoldt q 1 0 0 0 hs0,
    hecke_neg_logDeriv_eq_vonMangoldt q χ m k1 k2 hs1,
    hecke_neg_logDeriv_eq_vonMangoldt q (χ ^ 2) _ _ _ hs2]
  have hsum0 := hecke_vonMangoldtSeries_summable q 1 0 0 0 hs0
  have hsum1 := hecke_vonMangoldtSeries_summable q χ m k1 k2 hs1
  have hsum2 := hecke_vonMangoldtSeries_summable q (χ ^ 2)
    (hecke_sqM χ m k2) (hecke_sqK1 χ k1 k2) (hecke_sqK2 k2) hs2
  unfold hecke_vonMangoldtSeries
  rw [hecke_re_tsum_comb hsum0 hsum1 hsum2]
  refine tsum_nonneg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hecke_vonMangoldtCoeff_zero]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow_split : ∀ u : ℝ,
        (n : ℂ) ^ (-((σ : ℂ) + (u : ℂ) * Complex.I)) =
          ((n : ℝ) ^ (-σ) : ℝ) * Complex.exp (↑(-u * Real.log (n : ℝ)) * Complex.I) := by
      intro u
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
        ← Complex.ofReal_log hn_pos.le, Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    have hcpow0 : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      have := hcpow_split 0
      simpa using this
    rw [hcpow0, hcpow_split t, hcpow_split (2 * t)]
    unfold hecke_vonMangoldtCoeff
    simp only [Finset.sum_mul, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun x hx => ?_
    have hxp : IsPrimary x := (mem_hecke_normSlice.mp hx).1
    have hlam_nn : 0 ≤ cLambda x := cLambda_nonneg x
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg hn_pos.le _
    by_cases hcop : IsCoprime x (q : Cyc5)
    · let w : ℂ := hecke_grossen q χ m k1 k2 x * Complex.exp (↑(-t * Real.log (n : ℝ)) * Complex.I)
      have hw_norm : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_mul, (hecke_grossen_norm_eq_one_iff q χ m k1 k2 x).mpr ⟨hxp.1, hcop⟩,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hw_sq : w ^ 2 =
          hecke_grossen q (χ ^ 2) (hecke_sqM χ m k2) (hecke_sqK1 χ k1 k2) (hecke_sqK2 k2) x *
            Complex.exp (↑(-(2 * t) * Real.log (n : ℝ)) * Complex.I) := by
        dsimp only [w]
        rw [mul_pow, hecke_grossen_sq q χ m k1 k2 x, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      have h0 : ((cLambda x : ℂ) * hecke_grossen q 1 0 0 0 x * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)).re =
          cLambda x * (n : ℝ) ^ (-σ) := by
        rw [hecke_grossen_principal_zero q hxp.1, hecke_charEval_principal, ite_eq_left hcop, mul_one]
        simp
      have h1 : ((cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x *
          ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (↑(-t * Real.log (n : ℝ)) * Complex.I))).re =
          cLambda x * (n : ℝ) ^ (-σ) * w.re := by
        have hre : (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x *
            ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (↑(-t * Real.log (n : ℝ)) * Complex.I)) =
            (((cLambda x * (n : ℝ) ^ (-σ) : ℝ) : ℂ)) * w := by
          dsimp only [w]; push_cast; ring
        rw [hre, Complex.re_ofReal_mul]
      have h2 : ((cLambda x : ℂ) *
          hecke_grossen q (χ ^ 2) (hecke_sqM χ m k2) (hecke_sqK1 χ k1 k2) (hecke_sqK2 k2) x *
          ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (↑(-(2 * t) * Real.log (n : ℝ)) * Complex.I))).re =
          cLambda x * (n : ℝ) ^ (-σ) * (w ^ 2).re := by
        have hre : (cLambda x : ℂ) *
            hecke_grossen q (χ ^ 2) (hecke_sqM χ m k2) (hecke_sqK1 χ k1 k2) (hecke_sqK2 k2) x *
            ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (↑(-(2 * t) * Real.log (n : ℝ)) * Complex.I)) =
            (((cLambda x * (n : ℝ) ^ (-σ) : ℝ) : ℂ)) * (w ^ 2) := by
          rw [hw_sq]; push_cast; ring
        rw [hre, Complex.re_ofReal_mul]
      rw [h0, h1, h2]
      have hw_re_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq w
        rw [hw_norm, one_pow, Complex.normSq_apply] at this
        linarith
      have hw2_re : (w ^ 2).re = 2 * w.re ^ 2 - 1 := by
        rw [sq, Complex.mul_re]; linarith
      have htrig : 0 ≤ 3 + 4 * w.re + (w ^ 2).re := by
        rw [hw2_re]; nlinarith [sq_nonneg (1 + w.re)]
      have hfac : 3 * (cLambda x * (n : ℝ) ^ (-σ)) + 4 * (cLambda x * (n : ℝ) ^ (-σ) * w.re) +
          cLambda x * (n : ℝ) ^ (-σ) * (w ^ 2).re =
          (cLambda x * (n : ℝ) ^ (-σ)) * (3 + 4 * w.re + (w ^ 2).re) := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg hlam_nn hrpow_nn) htrig
    · rw [hecke_grossen_eq_zero_of_not_coprime q 1 0 0 0 hcop,
        hecke_grossen_eq_zero_of_not_coprime q χ m k1 k2 hcop,
        hecke_grossen_eq_zero_of_not_coprime q (χ ^ 2) _ _ _ hcop]
      simp

/-! ### Section 4: Character Lifting Between Moduli and Euler-Factor Ratio -/

/-- Ring homomorphism `hecke_Mod (q1 * q2) →+* hecke_Mod q1` via `ZMod.castHom`. -/
def hecke_modCast (q1 q2 : ℕ) : hecke_Mod (q1 * q2) →+* hecke_Mod q1 where
  toFun a := ⟨ZMod.castHom (dvd_mul_right q1 q2) (ZMod q1) a.c0,
              ZMod.castHom (dvd_mul_right q1 q2) (ZMod q1) a.c1,
              ZMod.castHom (dvd_mul_right q1 q2) (ZMod q1) a.c2,
              ZMod.castHom (dvd_mul_right q1 q2) (ZMod q1) a.c3⟩
  map_one' := by apply hecke_Mod.ext <;> simp
  map_zero' := by apply hecke_Mod.ext <;> simp
  map_add' x y := by apply hecke_Mod.ext <;> simp
  map_mul' x y := by
    apply hecke_Mod.ext <;>
      simp only [hecke_Mod.mul_c0, hecke_Mod.mul_c1, hecke_Mod.mul_c2, hecke_Mod.mul_c3,
        map_sub, map_add, map_mul]

lemma hecke_modCast_toMod (q1 q2 : ℕ) (x : Cyc5) :
    hecke_modCast q1 q2 (hecke_toMod (q1 * q2) x) = hecke_toMod q1 x := by
  apply hecke_Mod.ext <;> simp [hecke_modCast, hecke_toMod]

/-- Lift a finite Dirichlet character `χ : hecke_Char q1` to modulus `q1 * q2`. -/
noncomputable def hecke_liftChar (q1 q2 : ℕ) (χ : hecke_Char q1) : hecke_Char (q1 * q2) :=
  MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (hecke_modCast q1 q2).toMonoidHom))

lemma hecke_charEval_liftChar (q1 q2 : ℕ) (χ : hecke_Char q1) (x : Cyc5) :
    hecke_charEval (hecke_liftChar q1 q2 χ) x = by
      classical exact if IsCoprime x ((q1 * q2 : ℕ) : Cyc5) then hecke_charEval χ x else 0 := by
  classical
  unfold hecke_charEval hecke_liftChar
  by_cases h : IsCoprime x ((q1 * q2 : ℕ) : Cyc5)
  · rw [ite_eq_left h]
    have hu := (hecke_isUnit_toMod_iff (q1 * q2) x).mpr h
    rw [← hu.unit_spec, MulChar.ofUnitHom_coe]
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulChar.coe_toUnitHom,
      Units.coe_map, hu.unit_spec, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      hecke_modCast_toMod]
  · rw [ite_eq_right h]
    exact MulChar.map_nonunit _ (mt (hecke_isUnit_toMod_iff (q1 * q2) x).mp h)

lemma hecke_liftChar_mul (q1 q2 : ℕ) (χ₁ χ₂ : hecke_Char q1) :
    hecke_liftChar q1 q2 (χ₁ * χ₂) = hecke_liftChar q1 q2 χ₁ * hecke_liftChar q1 q2 χ₂ := by
  ext u
  obtain ⟨x, hx⟩ := hecke_toMod_surjective (q1 * q2) (u : hecke_Mod (q1 * q2))
  have hcop : IsCoprime x ((q1 * q2 : ℕ) : Cyc5) := by
    rw [← hecke_isUnit_toMod_iff, hx]; exact u.isUnit
  have h1 := hecke_charEval_liftChar q1 q2 (χ₁ * χ₂) x
  have h2 := hecke_charEval_liftChar q1 q2 χ₁ x
  have h3 := hecke_charEval_liftChar q1 q2 χ₂ x
  simp only [hecke_charEval, hx, ite_eq_left hcop] at h1 h2 h3
  rw [MulChar.mul_apply, h1, h2, h3, MulChar.mul_apply]

lemma hecke_liftChar_one (q1 q2 : ℕ) :
    hecke_liftChar q1 q2 (1 : hecke_Char q1) = (1 : hecke_Char (q1 * q2)) := by
  ext u
  obtain ⟨x, hx⟩ := hecke_toMod_surjective (q1 * q2) (u : hecke_Mod (q1 * q2))
  have hcop : IsCoprime x ((q1 * q2 : ℕ) : Cyc5) := by
    rw [← hecke_isUnit_toMod_iff, hx]; exact u.isUnit
  have hcop1 : IsCoprime x (q1 : Cyc5) := by
    rw [Nat.cast_mul] at hcop; exact hcop.of_mul_right_left
  have h1 := hecke_charEval_liftChar q1 q2 (1 : hecke_Char q1) x
  simp only [hecke_charEval, hx, ite_eq_left hcop] at h1
  rw [h1, MulChar.one_apply_coe, MulChar.one_apply ((hecke_isUnit_toMod_iff q1 x).mpr hcop1)]

lemma hecke_liftChar_sq_eq_one (q1 q2 : ℕ) {χ : hecke_Char q1} (hχ : χ ^ 2 = 1) :
    (hecke_liftChar q1 q2 χ) ^ 2 = 1 := by
  rw [sq, ← hecke_liftChar_mul, ← sq, hχ, hecke_liftChar_one]

lemma hecke_liftChar_unit_trivial (q1 q2 : ℕ) {χ : hecke_Char q1} {u : Cyc5} (hu : IsUnit u)
    (hχu : hecke_charEval χ u = 1) :
    hecke_charEval (hecke_liftChar q1 q2 χ) u = 1 := by
  rw [hecke_charEval_liftChar]
  have hcop : IsCoprime u ((q1 * q2 : ℕ) : Cyc5) := by
    rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
    exact ⟨v, 0, by rw [mul_comm, hv, zero_mul, add_zero]⟩
  rw [ite_eq_left hcop, hχu]

lemma hecke_liftChar_ne_one (q1 q2 : ℕ) [NeZero q1] [NeZero q2] {χ : hecke_Char q1}
    (hχ : χ ≠ 1) :
    hecke_liftChar q1 q2 χ ≠ 1 := by
  intro h1
  apply hχ
  -- Actually wait: if χ is nontrivial on (hecke_Mod q1)ˣ, does every unit mod q1 lift to a unit mod q1*q2?
  -- By CRT in the PID Cyc5: if IsCoprime x q1, let q2' be the product of prime powers dividing q2 coprime to q1!
  -- Wait: simpler! Take ANY u : (hecke_Mod q1)ˣ; we find x ≡ u (mod q1) with IsCoprime x q2!
  ext u
  rw [MulChar.one_apply_coe]
  obtain ⟨x0, hx0⟩ := hecke_toMod_surjective q1 (u : hecke_Mod q1)
  have hcop0 : IsCoprime x0 (q1 : Cyc5) := by
    rw [← hecke_isUnit_toMod_iff, hx0]; exact u.isUnit
  -- Build b = ∏ primary primes p ∣ q2 with p ∤ x0 and p ∤ q1
  classical
  let P_good := (cPrimeDivisors (q2 : Cyc5)).filter (fun p => ¬ p ∣ (q1 : Cyc5) ∧ ¬ p ∣ x0)
  let b : Cyc5 := ∏ p ∈ P_good, p
  let x : Cyc5 := x0 + (q1 : Cyc5) * b
  have hq2_ne : (q2 : Cyc5) ≠ 0 := by
    intro h0
    have := congrArg Cyc5.c0 h0
    simp only [Cyc5.natCast_c0, Cyc5.zero_c0] at this
    exact NeZero.ne q2 (by exact_mod_cast this)
  have hx_mod1 : hecke_toMod q1 x = (u : hecke_Mod q1) := by
    have hsub : (q1 : Cyc5) ∣ (x - x0) := ⟨b, by dsimp [x]; ring⟩
    rw [(hecke_toMod_eq_iff q1 x x0).mpr hsub, hx0]
  have hcop_x_q1 : IsCoprime x (q1 : Cyc5) := by
    rw [← hecke_isUnit_toMod_iff, hx_mod1]; exact u.isUnit
  -- Every prime divisor p of q2 does NOT divide x!
  have hcop_x_q2 : IsCoprime x (q2 : Cyc5) := by
    -- In a PID (GCDMonoid / EuclideanDomain / IsPrincipalIdealRing), IsCoprime x y ↔ ∀ p, Prime p → ¬ (p ∣ x ∧ p ∣ y)
    have hgcd_unit : IsUnit (Ideal.span ({x, (q2 : Cyc5)} : Set Cyc5)) ∨ True := Or.inr trivial
    -- Use IsPrincipalIdealRing directly: Ideal.span {x, q2} = Ideal.span {g}, show g is a unit!
    let I : Ideal Cyc5 := Ideal.span ({x, (q2 : Cyc5)} : Set Cyc5)
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
    have hgx : g ∣ x :=
      Ideal.mem_span_singleton.mp (by
        change x ∈ Submodule.span Cyc5 {g}
        rw [← hg]
        exact Ideal.subset_span (Set.mem_insert x _))
    have hgq2 : g ∣ (q2 : Cyc5) :=
      Ideal.mem_span_singleton.mp (by
        change (q2 : Cyc5) ∈ Submodule.span Cyc5 {g}
        rw [← hg]
        exact Ideal.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton _)))
    have hg_ne : g ≠ 0 := fun h0 => hq2_ne (zero_dvd_iff.mp (h0 ▸ hgq2))
    have hg_unit : IsUnit g := by
      by_contra hnu
      obtain ⟨p0, hp0_irr, hp0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg_ne
      have hp0_pr : Prime p0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp0_irr
      let p := toPrimary p0
      have hp_prim : IsPrimary p := isPrimary_toPrimary hp0_pr.ne_zero
      have hp_ass : Associated p0 p := toPrimary_associated hp0_pr.ne_zero
      have hp_pr : Prime p := hp_ass.prime hp0_pr
      have hp_dvd_g : p ∣ g := hp_ass.symm.dvd.trans hp0_dvd
      have hp_dvd_x : p ∣ x := hp_dvd_g.trans hgx
      have hp_dvd_q2 : p ∣ (q2 : Cyc5) := hp_dvd_g.trans hgq2
      by_cases hp_q1 : p ∣ (q1 : Cyc5)
      · -- Then p ∣ x and p ∣ q1, contradicting IsCoprime x q1!
        rcases hcop_x_q1 with ⟨a, c, hac⟩
        have hp1 : p ∣ (1 : Cyc5) := hac ▸ dvd_add (hp_dvd_x.mul_left a) (hp_q1.mul_left c)
        exact hp_pr.not_isUnit (isUnit_of_dvd_one hp1)
      · by_cases hp_x0 : p ∣ x0
        · -- Then p ∣ x - x0 = q1 * b; since p ∤ q1, p ∣ b = ∏ P_good, so p ∣ r for some r ∈ P_good
          have hp_qb : p ∣ (q1 : Cyc5) * b := by
            have : (q1 : Cyc5) * b = x - x0 := by dsimp [x]; ring
            rw [this]; exact dvd_sub hp_dvd_x hp_x0
          have hp_b : p ∣ b := (hp_pr.dvd_or_dvd hp_qb).resolve_left hp_q1
          obtain ⟨r, hr_mem, hr_dvd⟩ := hecke_prime_dvd_finset_prod hp_pr hp_b
          have hr_spec := Finset.mem_filter.mp hr_mem
          have hr_div := (mem_cPrimeDivisors hq2_ne).mp hr_spec.1
          obtain ⟨c, hc⟩ := hr_dvd
          rcases hr_div.2.1.irreducible.isUnit_or_isUnit hc with hu | hu
          · exact hp_pr.not_isUnit hu
          · have hass : Associated p r := ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩
            have htp := toPrimary_eq_of_associated hass
            rw [toPrimary_eq_self hp_prim, toPrimary_eq_self hr_div.1] at htp
            exact hr_spec.2.2 (htp ▸ hp_x0)
        · -- Then p ∈ P_good, so p ∣ b, hence p ∣ q1 * b, hence p ∣ x - q1 * b = x0, contradiction!
          have hp_mem : p ∈ P_good := Finset.mem_filter.mpr
            ⟨(mem_cPrimeDivisors hq2_ne).mpr ⟨hp_prim, hp_pr, hp_dvd_q2⟩, hp_q1, hp_x0⟩
          have hp_b : p ∣ b := Finset.dvd_prod_of_mem (fun r : Cyc5 => r) hp_mem
          have hp_x0' : p ∣ x0 := by
            have : x0 = x - (q1 : Cyc5) * b := by dsimp [x]; ring
            rw [this]; exact dvd_sub hp_dvd_x (hp_b.mul_left _)
          exact hp_x0 hp_x0'
    have h1_mem : (1 : Cyc5) ∈ I := by
      rw [hg]; exact Ideal.mem_span_singleton.mpr hg_unit.dvd
    rw [Ideal.mem_span_pair] at h1_mem
    rcases h1_mem with ⟨a, c, hac⟩
    exact ⟨a, c, hac⟩
  have hcop_prod : IsCoprime x ((q1 * q2 : ℕ) : Cyc5) := by
    rw [Nat.cast_mul]; exact hcop_x_q1.mul_right hcop_x_q2
  have hev := hecke_charEval_liftChar q1 q2 χ x
  rw [ite_eq_left hcop_prod, h1, hecke_charEval_principal, ite_eq_left hcop_prod] at hev
  rw [← hx_mod1]
  exact hev.symm

open scoped Classical in
/-- Exact Euler-factor ratio when lifting a unit-trivial character `χ` from modulus `q1` to `q1 * q2` on `Re(s) > 1`. -/
theorem hecke_LSeries_lift_eq (q1 q2 : ℕ) [NeZero q1] [NeZero q2] (χ : hecke_Char q1)
    (hneg : hecke_charEval χ negZeta = 1) (hphi : hecke_charEval χ Cyc5.phiUnit = 1)
    {s : ℂ} (hs : 1 < s.re) :
    hecke_LSeries (q1 * q2) (hecke_liftChar q1 q2 χ) 0 0 0 s =
      hecke_LSeries q1 χ 0 0 0 s *
        ∏ p ∈ (cPrimeDivisors (q2 : Cyc5)).filter (fun p => ¬ p ∣ (q1 : Cyc5)),
          (1 - hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-s)) := by
  have hq2_ne : (q2 : Cyc5) ≠ 0 := by
    intro h0
    have := congrArg Cyc5.c0 h0
    simp only [Cyc5.natCast_c0, Cyc5.zero_c0] at this
    exact NeZero.ne q2 (by exact_mod_cast this)
  -- For unit-trivial χ (and its lift), hecke_grossen · · 0 0 0 x = hecke_charEval · x for x ≠ 0!
  have hgr_eq : ∀ {r : ℕ} [NeZero r] (ψ : hecke_Char r),
      hecke_charEval ψ negZeta = 1 → hecke_charEval ψ Cyc5.phiUnit = 1 →
      ∀ {x : Cyc5}, x ≠ 0 → hecke_grossen r ψ 0 0 0 x = hecke_charEval ψ x := by
    intro r _ ψ hn hp x hx
    have hts : hecke_torsionShift ψ = 0 := by
      have huniq := (Classical.choose_spec
        (hecke_exists_unique_fin10_of_pow_ten (hecke_charEval_negZeta_pow_ten ψ))).2
      have h0 : hecke_charEval ψ negZeta =
          Complex.exp (↑(-(2 * Real.pi * ((⟨0, by decide⟩ : Fin 10).val : ℝ) / 10)) * Complex.I) := by
        rw [hn]; simp
      have heq := huniq ⟨0, by decide⟩ h0
      unfold hecke_torsionShift; rw [← heq]; rfl
    have hc0 : hecke_c ψ 0 = 0 := by simp [hecke_c, hts]
    have ha10 : hecke_a1 ψ 0 0 = 0 := by simp [hecke_a1, hc0]
    have halp0 : hecke_alpha ψ 0 = 0 := by
      unfold hecke_alpha; rw [phiZpow_one, hp, zpow_zero, mul_one]; exact hecke_phaseOfUnit_one
    have htau0 : hecke_tau ψ 0 0 = 0 := by simp [hecke_tau, halp0]
    simp [hecke_grossen, hx, ha10, htau0]
  have hneg' : hecke_charEval (hecke_liftChar q1 q2 χ) negZeta = 1 :=
    hecke_liftChar_unit_trivial q1 q2 isUnit_negZeta hneg
  have hphi' : hecke_charEval (hecke_liftChar q1 q2 χ) Cyc5.phiUnit = 1 :=
    hecke_liftChar_unit_trivial q1 q2 isUnit_phiUnit hphi
  -- Compare Euler products for X ≥ q2^4 (so all prime divisors of q2 lie in cPrimaryPrimes X)!
  let D := (cPrimeDivisors (q2 : Cyc5)).filter (fun p => ¬ p ∣ (q1 : Cyc5))
  have hD_sub : ∀ X : ℕ, q2 ^ 4 ≤ X → D ⊆ cPrimaryPrimes X := by
    intro X hX p hp
    have hdiv := (mem_cPrimeDivisors hq2_ne).mp (Finset.mem_filter.mp hp).1
    refine mem_cPrimaryPrimes.mpr ⟨hdiv.1, hdiv.2.1, ?_⟩
    obtain ⟨c, hc⟩ := hdiv.2.2
    have hc_ne : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hq2_ne)
    have hle : cyc5Norm p ≤ cyc5Norm (q2 : Cyc5) := by
      rw [hc, cyc5Norm_mul]; exact Nat.le_mul_of_pos_right _ (cyc5Norm_pos hc_ne)
    rw [cyc5Norm_natCast] at hle
    exact hle.trans hX
  have he1 := hecke_euler_product (q1 * q2) (hecke_liftChar q1 q2 χ) 0 0 0 hs
  have he2 := (hecke_euler_product q1 χ 0 0 0 hs).mul_const
    (∏ p ∈ D, (1 - hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-s)))
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      (∏ p ∈ cPrimaryPrimes X,
        (1 - hecke_grossen (q1 * q2) (hecke_liftChar q1 q2 χ) 0 0 0 p * (cyc5Norm p : ℂ) ^ (-s))⁻¹) =
      (∏ p ∈ cPrimaryPrimes X,
        (1 - hecke_grossen q1 χ 0 0 0 p * (cyc5Norm p : ℂ) ^ (-s))⁻¹) *
        ∏ p ∈ D, (1 - hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-s)) := by
    filter_upwards [Filter.eventually_ge_atTop (q2 ^ 4)] with X hX
    have hsub := hD_sub X hX
    rw [← Finset.prod_sdiff hsub, ← Finset.prod_sdiff hsub, mul_assoc]
    have hsdiff_eq :
        ∏ p ∈ cPrimaryPrimes X \ D,
          (1 - hecke_grossen (q1 * q2) (hecke_liftChar q1 q2 χ) 0 0 0 p * (cyc5Norm p : ℂ) ^ (-s))⁻¹ =
        ∏ p ∈ cPrimaryPrimes X \ D,
          (1 - hecke_grossen q1 χ 0 0 0 p * (cyc5Norm p : ℂ) ^ (-s))⁻¹ := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_pr := mem_cPrimaryPrimes.mp (Finset.mem_sdiff.mp hp).1
      have hp_notD := (Finset.mem_sdiff.mp hp).2
      rw [hgr_eq (hecke_liftChar q1 q2 χ) hneg' hphi' hp_pr.1.1,
        hgr_eq χ hneg hphi hp_pr.1.1, hecke_charEval_liftChar]
      by_cases hcop : IsCoprime p ((q1 * q2 : ℕ) : Cyc5)
      · rw [ite_eq_left hcop]
      · rw [ite_eq_right hcop]
        -- Since p is prime and not coprime to q1 * q2, p ∣ q1 * q2, so p ∣ q1 or p ∣ q2.
        -- Since p ∉ D, we MUST have p ∣ q1, so ¬ IsCoprime p q1, hence hecke_charEval χ p = 0!
        have hp_dvd_prod : p ∣ ((q1 * q2 : ℕ) : Cyc5) := by
          by_contra hndvd
          exact hcop (hp_pr.2.1.irreducible.coprime_iff_not_dvd.mpr hndvd)
        rw [Nat.cast_mul] at hp_dvd_prod
        have hp_q1 : p ∣ (q1 : Cyc5) := by
          rcases hp_pr.2.1.dvd_or_dvd hp_dvd_prod with h1 | h2
          · exact h1
          · by_contra hnq1
            exact hp_notD (Finset.mem_filter.mpr
              ⟨(mem_cPrimeDivisors hq2_ne).mpr ⟨hp_pr.1, hp_pr.2.1, h2⟩, hnq1⟩)
        have hncop1 : ¬ IsCoprime p (q1 : Cyc5) := by
          rintro ⟨a, b, hab⟩
          exact hp_pr.2.1.not_isUnit (isUnit_of_dvd_one (hab ▸ dvd_add (dvd_mul_left p a) (hp_q1.mul_left b)))
        rw [(hecke_charEval_eq_zero_iff χ p).mpr hncop1]
    have hD_lift :
        ∏ p ∈ D, (1 - hecke_grossen (q1 * q2) (hecke_liftChar q1 q2 χ) 0 0 0 p * (cyc5Norm p : ℂ) ^ (-s))⁻¹ = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hdiv := (mem_cPrimeDivisors hq2_ne).mp (Finset.mem_filter.mp hp).1
      rw [hgr_eq (hecke_liftChar q1 q2 χ) hneg' hphi' hdiv.1.1, hecke_charEval_liftChar]
      have hncop : ¬ IsCoprime p ((q1 * q2 : ℕ) : Cyc5) := by
        rintro ⟨a, b, hab⟩
        have hpd : p ∣ ((q1 * q2 : ℕ) : Cyc5) := by
          rw [Nat.cast_mul]; exact hdiv.2.2.mul_left _
        exact hdiv.2.1.not_isUnit (isUnit_of_dvd_one (hab ▸ dvd_add (dvd_mul_left p a) (hpd.mul_left b)))
      rw [ite_eq_right hncop]; simp
    have hD_cancel :
        (∏ p ∈ D, (1 - hecke_grossen q1 χ 0 0 0 p * (cyc5Norm p : ℂ) ^ (-s))⁻¹) *
          (∏ p ∈ D, (1 - hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-s))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p hp => ?_
      have hdiv := (mem_cPrimeDivisors hq2_ne).mp (Finset.mem_filter.mp hp).1
      rw [hgr_eq χ hneg hphi hdiv.1.1]
      have hne : 1 - hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-s) ≠ 0 := by
        have h5 := five_le_cyc5Norm_of_prime hdiv.2.1
        have hlt : ‖hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-s)‖ < 1 := by
          rw [norm_mul, hecke_norm_natCast_cpow _ (by omega) s]
          have hrpow : (cyc5Norm p : ℝ) ^ (-s.re) < 1 := by
            simpa using Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < cyc5Norm p))
              (by linarith : -s.re < 0)
          calc ‖hecke_charEval χ p‖ * (cyc5Norm p : ℝ) ^ (-s.re)
              ≤ 1 * (cyc5Norm p : ℝ) ^ (-s.re) :=
                mul_le_mul_of_nonneg_right (hecke_norm_charEval_le_one χ p) (by positivity)
            _ < 1 := by linarith
        intro h0
        have : hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-s) = 1 := by linear_combination -h0
        rw [this, norm_one] at hlt; exact lt_irrefl 1 hlt
      exact inv_mul_cancel₀ hne
    rw [hsdiff_eq, hD_lift, hD_cancel]
  exact tendsto_nhds_unique he1 (he2.congr' (hev.mono fun _ h => h.symm))

/-! ### Section 5: Nonnegative Power-Series Derivatives at `s = 2` (for Siegel's Theorem) -/

/-- If `h : ℝ → ℝ` is smooth (`C^n` for all `n`) at `0` with all `iteratedDeriv k h 0 ≥ 0`, then `exp ∘ h`
also has `iteratedDeriv k (exp ∘ h) 0 ≥ 0` for all `k` and `(exp ∘ h) 0 ≥ 1`. -/
lemma hecke_iteratedDeriv_exp_nonneg {h : ℝ → ℝ} (hsm : ∀ n : ℕ, ContDiffAt ℝ n h 0)
    (hnn : ∀ k : ℕ, 0 ≤ iteratedDeriv k h 0) :
    1 ≤ (Real.exp ∘ h) 0 ∧ ∀ k : ℕ, 0 ≤ iteratedDeriv k (Real.exp ∘ h) 0 := by
  have h1 : 1 ≤ (Real.exp ∘ h) 0 := by
    simp only [Function.comp_apply]
    simpa using Real.exp_le_exp.mpr (hnn 0)
  refine ⟨h1, fun k => ?_⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, Function.comp_apply]
      exact (Real.exp_pos _).le
    | succ k =>
      have hderiv_eq : deriv (Real.exp ∘ h) =ᶠ[nhds 0] (fun t => (Real.exp ∘ h) t * deriv h t) := by
        filter_upwards [(hsm 1).eventually (by simp)] with t ht
        have hd : HasDerivAt h (deriv h t) t :=
          (ht.differentiableAt (by simp)).hasDerivAt
        exact (hd.exp).deriv
      have hstep : iteratedDeriv (k + 1) (Real.exp ∘ h) 0 =
          iteratedDeriv k (fun t => (Real.exp ∘ h) t * deriv h t) 0 := by
        rw [iteratedDeriv_succ']
        exact Filter.EventuallyEq.iteratedDeriv_eq k hderiv_eq
      rw [hstep]
      have hsm_exp : ContDiffAt ℝ k (Real.exp ∘ h) 0 :=
        (Real.contDiff_exp.contDiffAt.of_le le_top).comp 0 (hsm k)
      have hsm_dh : ContDiffAt ℝ k (deriv h) 0 :=
        (hsm (k + 1)).derivWithin (by simp)
      change 0 ≤ iteratedDeriv k ((Real.exp ∘ h) * deriv h) 0
      rw [iteratedDeriv_mul hsm_exp hsm_dh]
      refine Finset.sum_nonneg fun j hj => ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hih : 0 ≤ iteratedDeriv j (Real.exp ∘ h) 0 := ih j (Nat.lt_succ_of_le hj_le)
      have hdh : 0 ≤ iteratedDeriv (k - j) (deriv h) 0 := by
        rw [← iteratedDeriv_succ']
        exact hnn (k - j + 1)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hih) hdh

/-- For a real Dirichlet series `h(w) = ∑' n, b_n * n^(-(2 - w))` with `0 ≤ b_n ≤ C * #(normSlice n)`,
`h` is smooth on `(-∞, 1)` and has `iteratedDeriv k h 0 = ∑' n, b_n * (log n)^k * n^(-2) ≥ 0`. -/
lemma hecke_real_dirichlet_iteratedDeriv_nonneg {b : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hb_nn : ∀ n : ℕ, 0 ≤ b n) (hb_le : ∀ n : ℕ, b n ≤ B * ((hecke_normSlice n).card : ℝ)) :
    let h : ℝ → ℝ := fun w => ∑' n : ℕ, b n * (n : ℝ) ^ (-(2 - w))
    (∀ m : ℕ, ContDiffAt ℝ m h 0) ∧
    (∀ k : ℕ, iteratedDeriv k h 0 = ∑' n : ℕ, b n * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-2 : ℝ)) ∧
    (∀ k : ℕ, 0 ≤ iteratedDeriv k h 0) := by
  intro h
  have hsum_k : ∀ (k : ℕ) (σ : ℝ), 1 < σ →
      Summable (fun n : ℕ => b n * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-σ)) := by
    intro k σ hσ
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (hb_nn n) (pow_nonneg (Real.log_natCast_nonneg n) k))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun n => ?_) ((hecke_summable_normSlice_log_pow_rpow hσ k).mul_left B)
    have h1 := hb_le n
    have h2 : 0 ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-σ) :=
      mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc b n * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-σ)
        = b n * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-σ)) := by ring
      _ ≤ (B * ((hecke_normSlice n).card : ℝ)) * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-σ)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = B * (((hecke_normSlice n).card : ℝ) * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-σ)) := by ring
  -- Prove by induction on k that on t = {w | w < 1/2}, iteratedDeriv k h w = ∑' n, b n * (log n)^k * n^(-(2 - w))
  let t : Set ℝ := Set.Iio (1 / 2 : ℝ)
  have ht_open : IsOpen t := isOpen_Iio
  have ht_prec : IsPreconnected t := (convex_Iio (1 / 2 : ℝ)).isPreconnected
  have h0_mem : (0 : ℝ) ∈ t := by dsimp [t]; norm_num
  have hderiv_k : ∀ k : ℕ, ∀ w ∈ t,
      HasDerivAt (fun u : ℝ => ∑' n : ℕ, b n * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(2 - u)))
        (∑' n : ℕ, b n * (Real.log (n : ℝ)) ^ (k + 1) * (n : ℝ) ^ (-(2 - w))) w := by
    intro k w hw
    have hσ0 : (1 : ℝ) < 3 / 2 := by norm_num
    have hu : Summable (fun n : ℕ =>
        B * (((hecke_normSlice n).card : ℝ) * (Real.log (n : ℝ)) ^ (k + 1) * (n : ℝ) ^ (-(3 / 2 : ℝ)))) :=
      (hecke_summable_normSlice_log_pow_rpow hσ0 (k + 1)).mul_left B
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n u => b n * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(2 - u)))
      (g' := fun n u => b n * (Real.log (n : ℝ)) ^ (k + 1) * (n : ℝ) ^ (-(2 - u)))
      hu ht_open ht_prec ?_ ?_ h0_mem ?_ hw
    · intro n u _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hb0 : b 0 = 0 := le_antisymm (by simpa [hecke_normSlice_zero] using hb_le 0) (hb_nn 0)
        simp only [hb0, zero_mul]
        exact hasDerivAt_const u 0
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hlin : HasDerivAt (fun v : ℝ => -(2 - v)) 1 u := by
          have := ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).neg
          exact this.congr_deriv (by ring)
        have hrp := (hlin.const_rpow hn_pos).const_mul (b n * (Real.log (n : ℝ)) ^ k)
        refine hrp.congr_deriv ?_
        rw [pow_succ]; ring
    · intro n u hu_mem
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hb0 : b 0 = 0 := le_antisymm (by simpa [hecke_normSlice_zero] using hb_le 0) (hb_nn 0)
        simp [hb0, hecke_normSlice_zero]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hnn : 0 ≤ b n * (Real.log (n : ℝ)) ^ (k + 1) * (n : ℝ) ^ (-(2 - u)) :=
          mul_nonneg (mul_nonneg (hb_nn n) (pow_nonneg (Real.log_natCast_nonneg n) _))
            (Real.rpow_nonneg hn_pos.le _)
        rw [Real.norm_of_nonneg hnn]
        have hu_lt : u < 1 / 2 := hu_mem
        have hrpow_le : (n : ℝ) ^ (-(2 - u)) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
        have h1 := hb_le n
        calc b n * (Real.log (n : ℝ)) ^ (k + 1) * (n : ℝ) ^ (-(2 - u))
            ≤ (B * ((hecke_normSlice n).card : ℝ)) * (Real.log (n : ℝ)) ^ (k + 1) *
                (n : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
          _ = B * (((hecke_normSlice n).card : ℝ) * (Real.log (n : ℝ)) ^ (k + 1) *
                (n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
    · have := hsum_k k 2 (by norm_num)
      simpa using this
  have hiter_eq : ∀ k : ℕ, Set.EqOn (iteratedDeriv k h)
      (fun w : ℝ => ∑' n : ℕ, b n * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(2 - w))) t := by
    intro k
    induction k with
    | zero =>
      intro w _
      simp [h]
    | succ k ih =>
      intro w hw
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k h =ᶠ[nhds w]
          (fun u : ℝ => ∑' n : ℕ, b n * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(2 - u))) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨t, ht_open.mem_nhds hw, ih⟩
      rw [hev.deriv_eq, (hderiv_k k w hw).deriv]
  have hcd_all : ∀ m : ℕ, ∀ j : ℕ, ContDiffOn ℝ m
      (fun w : ℝ => ∑' n : ℕ, b n * (Real.log (n : ℝ)) ^ j * (n : ℝ) ^ (-(2 - w))) t := by
    intro m
    induction m with
    | zero =>
      intro j
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun w hw => (hderiv_k j w hw).continuousAt.continuousWithinAt
    | succ m ih =>
      intro j
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen ht_open]
      refine ⟨fun w hw => (hderiv_k j w hw).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      refine (ih (j + 1)).congr fun w hw => ?_
      exact (hderiv_k j w hw).deriv
  have hsm : ∀ m : ℕ, ContDiffAt ℝ m h 0 := fun m =>
    ((hcd_all m 0).congr (fun w _ => by simp [h])).contDiffAt (ht_open.mem_nhds h0_mem)
  refine ⟨hsm, fun k => ?_, fun k => ?_⟩
  · simpa using hiter_eq k h0_mem
  · rw [show iteratedDeriv k h 0 =
      ∑' n : ℕ, b n * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-2 : ℝ) by simpa using hiter_eq k h0_mem]
    exact tsum_nonneg fun n =>
      mul_nonneg (mul_nonneg (hb_nn n) (pow_nonneg (Real.log_natCast_nonneg n) k))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Helper: for unit-trivial `χ`, `hecke_grossen q χ 0 0 0 x = hecke_charEval χ x` for `x ≠ 0`. -/
lemma hecke_grossen_unit_trivial {q : ℕ} [NeZero q] (χ : hecke_Char q)
    (hneg : hecke_charEval χ negZeta = 1) (hphi : hecke_charEval χ Cyc5.phiUnit = 1)
    {x : Cyc5} (hx : x ≠ 0) :
    hecke_grossen q χ 0 0 0 x = hecke_charEval χ x := by
  have hts : hecke_torsionShift χ = 0 := by
    have huniq := (Classical.choose_spec
      (hecke_exists_unique_fin10_of_pow_ten (hecke_charEval_negZeta_pow_ten χ))).2
    have h0 : hecke_charEval χ negZeta =
        Complex.exp (↑(-(2 * Real.pi * ((⟨0, by decide⟩ : Fin 10).val : ℝ) / 10)) * Complex.I) := by
      rw [hneg]; simp
    have heq := huniq ⟨0, by decide⟩ h0
    unfold hecke_torsionShift; rw [← heq]; rfl
  have hc0 : hecke_c χ 0 = 0 := by simp [hecke_c, hts]
  have ha10 : hecke_a1 χ 0 0 = 0 := by simp [hecke_a1, hc0]
  have halp0 : hecke_alpha χ 0 = 0 := by
    unfold hecke_alpha; rw [phiZpow_one, hphi, zpow_zero, mul_one]; exact hecke_phaseOfUnit_one
  have htau0 : hecke_tau χ 0 0 = 0 := by simp [hecke_tau, halp0]
  simp [hecke_grossen, hx, ha10, htau0]

/-- Helper: for a real quadratic unit-trivial character `χ`, `hecke_logSum q χ 0 0 0 (σ : ℂ)` is real
for `1 < σ`. -/
lemma hecke_logSum_real_of_real_quad {q : ℕ} [NeZero q] (χ : hecke_Char q)
    (hsq : χ ^ 2 = 1) (hneg : hecke_charEval χ negZeta = 1)
    (hphi : hecke_charEval χ Cyc5.phiUnit = 1) {σ : ℝ} (hσ : 1 < σ) :
    hecke_logSum q χ 0 0 0 (σ : ℂ) =
      (((∑' n : ℕ, (∑ x ∈ hecke_normSlice n,
        (cLambda x / Real.log (cyc5Norm x : ℝ)) * (hecke_charEval χ x).re) * (n : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
  unfold hecke_logSum
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hecke_logCoeff_zero, hecke_normSlice_zero]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
    rw [hcpow, Complex.ofReal_mul]
    congr 1
    unfold hecke_logCoeff
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxp := (mem_hecke_normSlice.mp hx).1
    rw [hecke_grossen_unit_trivial χ hneg hphi hxp.1, Complex.ofReal_mul]
    congr 1
    apply Complex.ext
    · simp
    · simp [hecke_charEval_im_eq_zero_of_sq_eq_one hsq x]

/-- For a real quadratic unit-trivial character `χ`, the 2-factor product
`G(2 - w) = ζ_K(2 - w) * L_q(2 - w, χ)` satisfies `iteratedDeriv k G 0 ≥ iteratedDeriv k (L_q(4 - 2·, 1)) 0 ≥ 0`
and `G(2) ≥ 1`. -/
theorem hecke_twoFactor_iteratedDeriv_ge {q : ℕ} [NeZero q] (χ : hecke_Char q)
    (hsq : χ ^ 2 = 1) (hneg : hecke_charEval χ negZeta = 1)
    (hphi : hecke_charEval χ Cyc5.phiUnit = 1) :
    let G : ℝ → ℝ := fun w =>
      (hecke_LSeries 1 1 0 0 0 ((2 - w : ℝ) : ℂ) *
        hecke_LSeries q χ 0 0 0 ((2 - w : ℝ) : ℂ)).re
    let L2 : ℝ → ℝ := fun w =>
      (hecke_LSeries q 1 0 0 0 ((4 - 2 * w : ℝ) : ℂ)).re
    1 ≤ G 0 ∧
    (∀ k : ℕ, 0 ≤ iteratedDeriv k L2 0) ∧
    (∀ k : ℕ, iteratedDeriv k L2 0 ≤ iteratedDeriv k G 0) := by
  intro G L2
  have hre_quad : ∀ x : Cyc5, -1 ≤ (hecke_charEval χ x).re ∧ (hecke_charEval χ x).re ≤ 1 := by
    intro x
    have hre := hecke_charEval_re_mem_of_sq_eq_one hsq x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hre
    rcases hre with h | h | h <;> rw [h] <;> norm_num
  -- Define b1(n) = logCoeff(1,1) + logCoeff(q,χ) and b2(n) = coefficient of n^(-s) in hecke_logSum q 1 0 0 0 (2s)
  let b1 : ℕ → ℝ := fun n =>
    ∑ x ∈ hecke_normSlice n,
      (cLambda x / Real.log (cyc5Norm x : ℝ)) * (1 + (hecke_charEval χ x).re)
  let b2 : ℕ → ℝ := fun n =>
    if _ : Nat.sqrt n * Nat.sqrt n = n then
      ∑ y ∈ hecke_normSlice (Nat.sqrt n),
        (cLambda y / Real.log (cyc5Norm y : ℝ)) * (hecke_charEval (1 : hecke_Char q) y).re
    else 0
  let bd : ℕ → ℝ := fun n => b1 n - b2 n
  have hb2_le_b1 : ∀ n : ℕ, 0 ≤ b2 n ∧ b2 n ≤ b1 n := by
    intro n
    dsimp only [b1, b2]
    split_ifs with hsqn
    · set m := Nat.sqrt n
      have hm : m * m = n := hsqn
      constructor
      · refine Finset.sum_nonneg fun y _ => mul_nonneg (hecke_cLambda_div_log_le_one y).1 ?_
        rw [hecke_charEval_principal]; split_ifs <;> norm_num
      · -- Map each y ∈ hecke_normSlice m with cLambda y > 0 and IsCoprime y q to x = toPrimary (y^2) ∈ hecke_normSlice n!
        letI : DecidablePred (fun y : Cyc5 => 0 < cLambda y ∧ IsCoprime y (q : Cyc5)) := Classical.decPred _
        let Y := (hecke_normSlice m).filter (fun y => 0 < cLambda y ∧ IsCoprime y (q : Cyc5))
        have hb2_eq : ∑ y ∈ hecke_normSlice m,
            (cLambda y / Real.log (cyc5Norm y : ℝ)) * (hecke_charEval (1 : hecke_Char q) y).re =
            ∑ y ∈ Y, (cLambda y / Real.log (cyc5Norm y : ℝ)) := by
          have hsub : ∑ y ∈ Y, (cLambda y / Real.log (cyc5Norm y : ℝ)) *
                (hecke_charEval (1 : hecke_Char q) y).re =
              ∑ y ∈ hecke_normSlice m, (cLambda y / Real.log (cyc5Norm y : ℝ)) *
                (hecke_charEval (1 : hecke_Char q) y).re := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
            rw [Finset.mem_filter] at hnot
            by_cases hcop : IsCoprime y (q : Cyc5)
            · have hlam0 : cLambda y = 0 := by
                have hle : ¬ (0 < cLambda y) := fun hpos => hnot ⟨hy, hpos, hcop⟩
                linarith [cLambda_nonneg y]
              simp [hlam0]
            · rw [hecke_charEval_principal, ite_eq_right hcop]; simp
          rw [← hsub]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hcop := (Finset.mem_filter.mp hy).2.2
          rw [hecke_charEval_principal, ite_eq_left hcop, Complex.one_re, mul_one]
        rw [hb2_eq]
        have hass_pow : ∀ {a b : Cyc5} (k : ℕ), Associated a b → Associated (a ^ k) (b ^ k) := by
          intro a b k ⟨u, hu⟩
          exact ⟨u ^ k, by rw [← hu, mul_pow, Units.val_pow_eq_pow_val]⟩
        -- Injection y ↦ toPrimary (y ^ 2) from Y into hecke_normSlice n
        let g : Cyc5 → Cyc5 := fun y => toPrimary (y ^ 2)
        have hg_mem : ∀ y ∈ Y, g y ∈ hecke_normSlice n := by
          intro y hy
          have hym := mem_hecke_normSlice.mp (Finset.mem_filter.mp hy).1
          rw [mem_hecke_normSlice]
          refine ⟨isPrimary_toPrimary (pow_ne_zero 2 hym.1.1), ?_⟩
          rw [cyc5Norm_toPrimary, cyc5Norm_pow, hym.2, sq, hm]
        have hg_inj : ∀ a ∈ Y, ∀ b ∈ Y, g a = g b → a = b := by
          intro y1 hy1 y2 hy2 heq
          have h1 := Finset.mem_filter.mp hy1
          have h2 := Finset.mem_filter.mp hy2
          have hm1 := mem_hecke_normSlice.mp h1.1
          have hm2 := mem_hecke_normSlice.mp h2.1
          obtain ⟨p1, k1, hp1, hk1, ha1⟩ := (cLambda_pos_iff y1).mp h1.2.1
          obtain ⟨p2, k2, hp2, hk2, ha2⟩ := (cLambda_pos_iff y2).mp h2.2.1
          let q1 := toPrimary p1
          let q2 := toPrimary p2
          have hq1_p : IsPrimary q1 := isPrimary_toPrimary hp1.ne_zero
          have hq2_p : IsPrimary q2 := isPrimary_toPrimary hp2.ne_zero
          have hq1_pr : Prime q1 := (toPrimary_associated hp1.ne_zero).prime hp1
          have hq2_pr : Prime q2 := (toPrimary_associated hp2.ne_zero).prime hp2
          have hy1_eq : y1 = toPrimary (q1 ^ k1) := by
            have := toPrimary_eq_of_associated (ha1.trans (hass_pow k1 (toPrimary_associated hp1.ne_zero)))
            rwa [toPrimary_eq_self hm1.1] at this
          have hy2_eq : y2 = toPrimary (q2 ^ k2) := by
            have := toPrimary_eq_of_associated (ha2.trans (hass_pow k2 (toPrimary_associated hp2.ne_zero)))
            rwa [toPrimary_eq_self hm2.1] at this
          have hg1 : g y1 = toPrimary (q1 ^ (2 * k1)) := by
            dsimp only [g]
            have hass : Associated (y1 ^ 2) (q1 ^ (2 * k1)) := by
              rw [mul_comm, pow_mul]
              exact hass_pow 2 (ha1.trans (hass_pow k1 (toPrimary_associated hp1.ne_zero)))
            exact toPrimary_eq_of_associated hass
          have hg2 : g y2 = toPrimary (q2 ^ (2 * k2)) := by
            dsimp only [g]
            have hass : Associated (y2 ^ 2) (q2 ^ (2 * k2)) := by
              rw [mul_comm, pow_mul]
              exact hass_pow 2 (ha2.trans (hass_pow k2 (toPrimary_associated hp2.ne_zero)))
            exact toPrimary_eq_of_associated hass
          rw [hg1, hg2] at heq
          obtain ⟨hp_eq, hk_eq⟩ := hecke_prime_pow_unique hq1_p hq1_pr hq2_p hq2_pr
            (by omega) (by omega) heq
          have hk12 : k1 = k2 := by omega
          rw [hy1_eq, hy2_eq, hp_eq, hk12]
        have hterm_eq : ∀ y ∈ Y,
            cLambda y / Real.log (cyc5Norm y : ℝ) =
              (cLambda (g y) / Real.log (cyc5Norm (g y) : ℝ)) * (1 + (hecke_charEval χ (g y)).re) := by
          intro y hy
          have h1 := Finset.mem_filter.mp hy
          have hm1 := mem_hecke_normSlice.mp h1.1
          obtain ⟨p0, k, hp0, hk, hass⟩ := (cLambda_pos_iff y).mp h1.2.1
          have hgy_ass : Associated (g y) (p0 ^ (2 * k)) :=
            (toPrimary_associated (pow_ne_zero 2 hm1.1.1)).symm.trans
              (by rw [mul_comm, pow_mul]; exact hass_pow 2 hass)
          have hlam_y : cLambda y = Real.log (cyc5Norm p0 : ℝ) := by
            rw [cLambda_of_associated hass, cLambda_of_associated (toPrimary_associated (pow_ne_zero k hp0.ne_zero)),
              hecke_cLambda_prime_pow hp0 hk]
          have hlam_gy : cLambda (g y) = Real.log (cyc5Norm p0 : ℝ) := by
            rw [cLambda_of_associated hgy_ass,
              cLambda_of_associated (toPrimary_associated (pow_ne_zero (2 * k) hp0.ne_zero)),
              hecke_cLambda_prime_pow hp0 (by omega)]
          have hnorm_gy : cyc5Norm (g y) = cyc5Norm y ^ 2 := by
            rw [cyc5Norm_toPrimary, cyc5Norm_pow]
          have hχ_gy : (hecke_charEval χ (g y)).re = 1 := by
            have hgy_ne : g y ≠ 0 := (isPrimary_toPrimary (pow_ne_zero 2 hm1.1.1)).1
            have hgr1 := hecke_grossen_of_associated q χ 0 0 0 (toPrimary_associated (pow_ne_zero 2 hm1.1.1)).symm
            rw [hecke_grossen_unit_trivial χ hneg hphi hgy_ne,
              hecke_grossen_unit_trivial χ hneg hphi (pow_ne_zero 2 hm1.1.1),
              hecke_charEval_pow, ← hecke_charEval_sq_char, hsq, hecke_charEval_principal] at hgr1
            rw [ite_eq_left h1.2.2] at hgr1
            rw [hgr1, Complex.one_re]
          rw [hlam_y, hlam_gy, hnorm_gy, hχ_gy, Nat.cast_pow, Real.log_pow]
          ring
        calc ∑ y ∈ Y, (cLambda y / Real.log (cyc5Norm y : ℝ))
            = ∑ y ∈ Y, (cLambda (g y) / Real.log (cyc5Norm (g y) : ℝ)) *
                (1 + (hecke_charEval χ (g y)).re) := Finset.sum_congr rfl hterm_eq
          _ = ∑ x ∈ Y.image g, (cLambda x / Real.log (cyc5Norm x : ℝ)) *
                (1 + (hecke_charEval χ x).re) :=
                (Finset.sum_image (f := fun x => (cLambda x / Real.log (cyc5Norm x : ℝ)) *
                  (1 + (hecke_charEval χ x).re)) hg_inj).symm
          _ ≤ ∑ x ∈ hecke_normSlice n, (cLambda x / Real.log (cyc5Norm x : ℝ)) *
                (1 + (hecke_charEval χ x).re) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.image_subset_iff.mpr hg_mem) fun x _ _ => ?_
              have h1p : 0 ≤ 1 + (hecke_charEval χ x).re := by have := hre_quad x; linarith
              exact mul_nonneg (hecke_cLambda_div_log_le_one x).1 h1p
    · refine ⟨le_rfl, Finset.sum_nonneg fun x _ => ?_⟩
      have hre := hecke_charEval_re_mem_of_sq_eq_one hsq x
      have h1p : 0 ≤ 1 + (hecke_charEval χ x).re := by have := hre_quad x; linarith
      exact mul_nonneg (hecke_cLambda_div_log_le_one x).1 h1p
  have hbd_nn : ∀ n : ℕ, 0 ≤ bd n := fun n => sub_nonneg.mpr (hb2_le_b1 n).2
  have hbd_le : ∀ n : ℕ, bd n ≤ 2 * ((hecke_normSlice n).card : ℝ) := by
    intro n
    have hb2_nn := (hb2_le_b1 n).1
    have hb1_le : b1 n ≤ 2 * ((hecke_normSlice n).card : ℝ) := by
      dsimp only [b1]
      calc ∑ x ∈ hecke_normSlice n,
              (cLambda x / Real.log (cyc5Norm x : ℝ)) * (1 + (hecke_charEval χ x).re)
          ≤ ∑ _x ∈ hecke_normSlice n, (2 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h1p : 0 ≤ 1 + (hecke_charEval χ x).re ∧ 1 + (hecke_charEval χ x).re ≤ 2 := by
              have := hre_quad x; constructor <;> linarith
            calc (cLambda x / Real.log (cyc5Norm x : ℝ)) * (1 + (hecke_charEval χ x).re)
                ≤ 1 * 2 := mul_le_mul (hecke_cLambda_div_log_le_one x).2 h1p.2 h1p.1 zero_le_one
              _ = 2 := one_mul 2
        _ = 2 * ((hecke_normSlice n).card : ℝ) := by simp [mul_comm]
    linarith
  have hb2_le_card : ∀ n : ℕ, b2 n ≤ 2 * ((hecke_normSlice n).card : ℝ) := fun n =>
    (hb2_le_b1 n).2.trans (by
      have := hbd_le n; have := hbd_nn n; have := (hb2_le_b1 n).1
      dsimp only [b1]
      calc ∑ x ∈ hecke_normSlice n,
              (cLambda x / Real.log (cyc5Norm x : ℝ)) * (1 + (hecke_charEval χ x).re)
          ≤ ∑ _x ∈ hecke_normSlice n, (2 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h1p : 0 ≤ 1 + (hecke_charEval χ x).re ∧ 1 + (hecke_charEval χ x).re ≤ 2 := by
              have := hre_quad x; constructor <;> linarith
            calc (cLambda x / Real.log (cyc5Norm x : ℝ)) * (1 + (hecke_charEval χ x).re)
                ≤ 1 * 2 := mul_le_mul (hecke_cLambda_div_log_le_one x).2 h1p.2 h1p.1 zero_le_one
              _ = 2 := one_mul 2
        _ = 2 * ((hecke_normSlice n).card : ℝ) := by simp [mul_comm])
  let hd : ℝ → ℝ := fun w => ∑' n : ℕ, bd n * (n : ℝ) ^ (-(2 - w))
  let h2 : ℝ → ℝ := fun w => ∑' n : ℕ, b2 n * (n : ℝ) ^ (-(2 - w))
  obtain ⟨hd_sm, _, hd_nn⟩ := hecke_real_dirichlet_iteratedDeriv_nonneg (by norm_num) hbd_nn hbd_le
  obtain ⟨h2_sm, _, h2_nn⟩ := hecke_real_dirichlet_iteratedDeriv_nonneg (by norm_num)
    (fun n => (hb2_le_b1 n).1) hb2_le_card
  obtain ⟨hEd_ge1, hEd_nn⟩ := hecke_iteratedDeriv_exp_nonneg hd_sm hd_nn
  obtain ⟨hE2_ge1, hE2_nn⟩ := hecke_iteratedDeriv_exp_nonneg h2_sm h2_nn
  -- On w < 1/2, L2 w = exp(h2 w) and G w = exp(hd w) * exp(h2 w)!
  have hL2_eq : ∀ w : ℝ, w < 1 / 2 → L2 w = (Real.exp ∘ h2) w := by
    intro w hw
    have hs2 : 1 < ((4 - 2 * w : ℝ) : ℂ).re := by simp; linarith
    have hs2' : 1 < (4 - 2 * w : ℝ) := by linarith
    dsimp only [L2]
    rw [hecke_LSeries_eq_exp_logSum q 1 0 0 0 hs2]
    have hlog := hecke_logSum_real_of_real_quad (1 : hecke_Char q) (by simp)
      (by rw [hecke_charEval_principal, ite_eq_left (by rcases isUnit_iff_exists_inv.mp isUnit_negZeta with ⟨v, hv⟩; exact ⟨v, 0, by rw [mul_comm, hv, zero_mul, add_zero]⟩)])
      (by rw [hecke_charEval_principal, ite_eq_left (by rcases isUnit_iff_exists_inv.mp isUnit_phiUnit with ⟨v, hv⟩; exact ⟨v, 0, by rw [mul_comm, hv, zero_mul, add_zero]⟩)])
      hs2'
    rw [hlog, ← Complex.ofReal_exp, Complex.ofReal_re]
    simp only [Function.comp_apply]
    apply congrArg Real.exp
    -- Reindex ∑' m, f m * m^(-(4 - 2w)) = ∑' n, b2 n * n^(-(2 - w)) via n = m * m
    have hsq_inj : Function.Injective (fun m : ℕ => m * m) := by
      intro m1 m2 h
      dsimp only at h
      have h1 := Nat.sqrt_eq m1
      have h2 := Nat.sqrt_eq m2
      rw [← h1, ← h2, h]
    have htsum_sq : h2 w = ∑' m : ℕ, b2 (m * m) * ((m * m : ℕ) : ℝ) ^ (-(2 - w)) := by
      dsimp only [h2]
      refine (hsq_inj.tsum_eq ?_).symm
      intro n hn
      by_contra hnot
      have hnot_eq : Nat.sqrt n * Nat.sqrt n ≠ n := fun hsq_n => hnot ⟨Nat.sqrt n, hsq_n⟩
      exact hn (by simp [b2, hnot_eq])
    rw [htsum_sq]
    refine tsum_congr fun m => ?_
    have hex : Nat.sqrt (m * m) * Nat.sqrt (m * m) = m * m := by rw [Nat.sqrt_eq]
    simp only [b2, dif_pos hex, Nat.sqrt_eq]
    congr 1
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.cast_zero, mul_zero]
      rw [Real.zero_rpow (by linarith : -(4 - 2 * w) ≠ 0),
        Real.zero_rpow (by linarith : -(2 - w) ≠ 0)]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [Nat.cast_mul, ← sq, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_pos.le]
      congr 1; push_cast; ring
  have hG_eq : ∀ w : ℝ, w < 1 / 2 → G w = (Real.exp ∘ hd) w * (Real.exp ∘ h2) w := by
    intro w hw
    have hs1 : 1 < ((2 - w : ℝ) : ℂ).re := by simp; linarith
    have hs1' : 1 < (2 - w : ℝ) := by linarith
    dsimp only [G]
    rw [hecke_LSeries_eq_exp_logSum 1 1 0 0 0 hs1, hecke_LSeries_eq_exp_logSum q χ 0 0 0 hs1,
      ← Complex.exp_add]
    have hlog1 := hecke_logSum_real_of_real_quad (1 : hecke_Char 1) (by simp)
      (by rw [hecke_charEval_principal, ite_eq_left (by rcases isUnit_iff_exists_inv.mp isUnit_negZeta with ⟨v, hv⟩; exact ⟨v, 0, by rw [mul_comm, hv, zero_mul, add_zero]⟩)])
      (by rw [hecke_charEval_principal, ite_eq_left (by rcases isUnit_iff_exists_inv.mp isUnit_phiUnit with ⟨v, hv⟩; exact ⟨v, 0, by rw [mul_comm, hv, zero_mul, add_zero]⟩)])
      hs1'
    have hlogχ := hecke_logSum_real_of_real_quad χ hsq hneg hphi hs1'
    rw [hlog1, hlogχ, ← Complex.ofReal_add, ← Complex.ofReal_exp, Complex.ofReal_re]
    simp only [Function.comp_apply, ← Real.exp_add]
    apply congrArg Real.exp
    have hsum_hd : Summable (fun n : ℕ => bd n * (n : ℝ) ^ (-(2 - w))) :=
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (hbd_nn n) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (fun n => by
          have h1 := hbd_le n
          have h2' : (n : ℝ) ^ (-(2 - w)) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · rw [Nat.cast_zero, Real.zero_rpow (by linarith : -(2 - w) ≠ 0),
                Real.zero_rpow (by norm_num : -(3 / 2 : ℝ) ≠ 0)]
            · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
          calc bd n * (n : ℝ) ^ (-(2 - w))
              ≤ (2 * ((hecke_normSlice n).card : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul h1 h2' (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
            _ = 2 * (((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring)
        ((hecke_summable_normSlice_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2)
    have hsum_h2 : Summable (fun n : ℕ => b2 n * (n : ℝ) ^ (-(2 - w))) :=
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (hb2_le_b1 n).1 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (fun n => by
          have h1 := hb2_le_card n
          have h2' : (n : ℝ) ^ (-(2 - w)) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · rw [Nat.cast_zero, Real.zero_rpow (by linarith : -(2 - w) ≠ 0),
                Real.zero_rpow (by norm_num : -(3 / 2 : ℝ) ≠ 0)]
            · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
          calc b2 n * (n : ℝ) ^ (-(2 - w))
              ≤ (2 * ((hecke_normSlice n).card : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul h1 h2' (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
            _ = 2 * (((hecke_normSlice n).card : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring)
        ((hecke_summable_normSlice_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2)
    have hsum1 : Summable (fun n : ℕ =>
        (∑ x ∈ hecke_normSlice n, (cLambda x / Real.log (cyc5Norm x : ℝ)) *
          (hecke_charEval (1 : hecke_Char 1) x).re) * (n : ℝ) ^ (-(2 - w))) := by
      refine Summable.of_norm_bounded (hecke_summable_normSlice_rpow hs1') fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      gcongr
      calc |∑ x ∈ hecke_normSlice n, (cLambda x / Real.log (cyc5Norm x : ℝ)) *
              (hecke_charEval (1 : hecke_Char 1) x).re|
          ≤ ∑ x ∈ hecke_normSlice n, |(cLambda x / Real.log (cyc5Norm x : ℝ)) *
              (hecke_charEval (1 : hecke_Char 1) x).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ hecke_normSlice n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_mul, abs_of_nonneg (hecke_cLambda_div_log_le_one x).1]
            have hre1 : |(hecke_charEval (1 : hecke_Char 1) x).re| ≤ 1 := by
              rw [hecke_charEval_principal]; split_ifs <;> norm_num
            calc (cLambda x / Real.log (cyc5Norm x : ℝ)) * |(hecke_charEval (1 : hecke_Char 1) x).re|
                ≤ 1 * 1 := mul_le_mul (hecke_cLambda_div_log_le_one x).2 hre1 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = ((hecke_normSlice n).card : ℝ) := by simp
    have hsumχ : Summable (fun n : ℕ =>
        (∑ x ∈ hecke_normSlice n, (cLambda x / Real.log (cyc5Norm x : ℝ)) *
          (hecke_charEval χ x).re) * (n : ℝ) ^ (-(2 - w))) := by
      refine Summable.of_norm_bounded (hecke_summable_normSlice_rpow hs1') fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      gcongr
      calc |∑ x ∈ hecke_normSlice n, (cLambda x / Real.log (cyc5Norm x : ℝ)) *
              (hecke_charEval χ x).re|
          ≤ ∑ x ∈ hecke_normSlice n, |(cLambda x / Real.log (cyc5Norm x : ℝ)) *
              (hecke_charEval χ x).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ hecke_normSlice n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_mul, abs_of_nonneg (hecke_cLambda_div_log_le_one x).1]
            have hre1 : |(hecke_charEval χ x).re| ≤ 1 := abs_le.mpr (hre_quad x)
            calc (cLambda x / Real.log (cyc5Norm x : ℝ)) * |(hecke_charEval χ x).re|
                ≤ 1 * 1 := mul_le_mul (hecke_cLambda_div_log_le_one x).2 hre1 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = ((hecke_normSlice n).card : ℝ) := by simp
    rw [← hsum1.tsum_add hsumχ, ← hsum_hd.tsum_add hsum_h2]
    refine tsum_congr fun n => ?_
    have hb_eq : bd n + b2 n = b1 n := sub_add_cancel _ _
    rw [← add_mul, ← add_mul, hb_eq]
    congr 1
    dsimp only [b1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcop1 : IsCoprime x ((1 : ℕ) : Cyc5) := ⟨0, 1, by simp⟩
    rw [hecke_charEval_principal, ite_eq_left hcop1, Complex.one_re]
    ring
  have hG_ev : G =ᶠ[nhds 0] (fun w => (Real.exp ∘ hd) w * (Real.exp ∘ h2) w) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Iio (1 / 2 : ℝ), isOpen_Iio.mem_nhds (by norm_num), hG_eq⟩
  have hL2_ev : L2 =ᶠ[nhds 0] (Real.exp ∘ h2) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Iio (1 / 2 : ℝ), isOpen_Iio.mem_nhds (by norm_num), hL2_eq⟩
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · rw [hG_eq 0 (by norm_num)]
    exact one_le_mul_of_one_le_of_one_le hEd_ge1 hE2_ge1
  · rw [hL2_ev.iteratedDeriv_eq k]
    exact hE2_nn k
  · rw [hL2_ev.iteratedDeriv_eq k, hG_ev.iteratedDeriv_eq k]
    have hsm1 : ContDiffAt ℝ k (Real.exp ∘ hd) 0 :=
      (Real.contDiff_exp.contDiffAt.of_le le_top).comp 0 (hd_sm k)
    have hsm2 : ContDiffAt ℝ k (Real.exp ∘ h2) 0 :=
      (Real.contDiff_exp.contDiffAt.of_le le_top).comp 0 (h2_sm k)
    change iteratedDeriv k (Real.exp ∘ h2) 0 ≤ iteratedDeriv k ((Real.exp ∘ hd) * (Real.exp ∘ h2)) 0
    rw [iteratedDeriv_mul hsm1 hsm2]
    have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    have hterm_nn : ∀ j ∈ Finset.range (k + 1),
        0 ≤ (k.choose j : ℝ) * iteratedDeriv j (Real.exp ∘ hd) 0 *
          iteratedDeriv (k - j) (Real.exp ∘ h2) 0 := fun j _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hEd_nn j)) (hE2_nn (k - j))
    have hle := Finset.single_le_sum hterm_nn h0_mem
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero] at hle
    calc iteratedDeriv k (Real.exp ∘ h2) 0
        = 1 * iteratedDeriv k (Real.exp ∘ h2) 0 := (one_mul _).symm
      _ ≤ (Real.exp ∘ hd) 0 * iteratedDeriv k (Real.exp ∘ h2) 0 :=
          mul_le_mul_of_nonneg_right hEd_ge1 (hE2_nn k)
      _ ≤ _ := hle

/-- For two real quadratic unit-trivial characters `χ₁, χ₂` modulo `Q`, the 4-factor product
`F(2 - w) = L_Q(2 - w, 1) * L_Q(2 - w, χ₁) * L_Q(2 - w, χ₂) * L_Q(2 - w, χ₁*χ₂)`
has `F(2) ≥ 1` and `iteratedDeriv k F 0 ≥ 0` for all `k : ℕ`. -/
theorem hecke_fourFactor_iteratedDeriv_nonneg {Q : ℕ} [NeZero Q]
    (χ₁ χ₂ : hecke_Char Q)
    (hsq1 : χ₁ ^ 2 = 1) (hneg1 : hecke_charEval χ₁ negZeta = 1)
    (hphi1 : hecke_charEval χ₁ Cyc5.phiUnit = 1)
    (hsq2 : χ₂ ^ 2 = 1) (hneg2 : hecke_charEval χ₂ negZeta = 1)
    (hphi2 : hecke_charEval χ₂ Cyc5.phiUnit = 1) :
    let F : ℝ → ℝ := fun w =>
      (hecke_LSeries Q 1 0 0 0 ((2 - w : ℝ) : ℂ) *
        hecke_LSeries Q χ₁ 0 0 0 ((2 - w : ℝ) : ℂ) *
        hecke_LSeries Q χ₂ 0 0 0 ((2 - w : ℝ) : ℂ) *
        hecke_LSeries Q (χ₁ * χ₂) 0 0 0 ((2 - w : ℝ) : ℂ)).re
    1 ≤ F 0 ∧ ∀ k : ℕ, 0 ≤ iteratedDeriv k F 0 := by
  intro F
  have hsq12 : (χ₁ * χ₂) ^ 2 = 1 := by rw [mul_pow, hsq1, hsq2, one_mul]
  have hneg12 : hecke_charEval (χ₁ * χ₂) negZeta = 1 := by
    rw [hecke_charEval_mul_char, hneg1, hneg2, mul_one]
  have hphi12 : hecke_charEval (χ₁ * χ₂) Cyc5.phiUnit = 1 := by
    rw [hecke_charEval_mul_char, hphi1, hphi2, mul_one]
  classical
  have hre_quad : ∀ (ψ : hecke_Char Q), ψ ^ 2 = 1 → ∀ x : Cyc5,
      -1 ≤ (hecke_charEval ψ x).re ∧ (hecke_charEval ψ x).re ≤ 1 := by
    intro ψ hψ x
    have hre := hecke_charEval_re_mem_of_sq_eq_one hψ x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hre
    rcases hre with h | h | h <;> rw [h] <;> norm_num
  let b : ℕ → ℝ := fun n =>
    ∑ x ∈ hecke_normSlice n,
      (cLambda x / Real.log (cyc5Norm x : ℝ)) *
        ((hecke_charEval (1 : hecke_Char Q) x).re + (hecke_charEval χ₁ x).re +
          (hecke_charEval χ₂ x).re + (hecke_charEval (χ₁ * χ₂) x).re)
  have hfac : ∀ x : Cyc5,
      (hecke_charEval (1 : hecke_Char Q) x).re + (hecke_charEval χ₁ x).re +
        (hecke_charEval χ₂ x).re + (hecke_charEval (χ₁ * χ₂) x).re =
      if IsCoprime x (Q : Cyc5) then
        (1 + (hecke_charEval χ₁ x).re) * (1 + (hecke_charEval χ₂ x).re)
      else 0 := by
    intro x
    by_cases hcop : IsCoprime x (Q : Cyc5)
    · rw [ite_eq_left hcop, hecke_charEval_principal, ite_eq_left hcop, Complex.one_re,
        hecke_charEval_mul_char, Complex.mul_re,
        hecke_charEval_im_eq_zero_of_sq_eq_one hsq1 x,
        hecke_charEval_im_eq_zero_of_sq_eq_one hsq2 x]
      ring
    · rw [ite_eq_right hcop,
        (hecke_charEval_eq_zero_iff (1 : hecke_Char Q) x).mpr hcop,
        (hecke_charEval_eq_zero_iff χ₁ x).mpr hcop,
        (hecke_charEval_eq_zero_iff χ₂ x).mpr hcop,
        (hecke_charEval_eq_zero_iff (χ₁ * χ₂) x).mpr hcop]
      simp
  have hb_nn : ∀ n : ℕ, 0 ≤ b n := by
    intro n
    refine Finset.sum_nonneg fun x _ => ?_
    rw [hfac x]
    split_ifs
    · have h1 : 0 ≤ 1 + (hecke_charEval χ₁ x).re := by have := hre_quad χ₁ hsq1 x; linarith
      have h2 : 0 ≤ 1 + (hecke_charEval χ₂ x).re := by have := hre_quad χ₂ hsq2 x; linarith
      exact mul_nonneg (hecke_cLambda_div_log_le_one x).1 (mul_nonneg h1 h2)
    · simp
  have hb_le : ∀ n : ℕ, b n ≤ 4 * ((hecke_normSlice n).card : ℝ) := by
    intro n
    dsimp only [b]
    calc ∑ x ∈ hecke_normSlice n,
            (cLambda x / Real.log (cyc5Norm x : ℝ)) *
              ((hecke_charEval (1 : hecke_Char Q) x).re + (hecke_charEval χ₁ x).re +
                (hecke_charEval χ₂ x).re + (hecke_charEval (χ₁ * χ₂) x).re)
        ≤ ∑ _x ∈ hecke_normSlice n, (4 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [hfac x]
          split_ifs
          · have h1 : 0 ≤ 1 + (hecke_charEval χ₁ x).re ∧ 1 + (hecke_charEval χ₁ x).re ≤ 2 := by
              have := hre_quad χ₁ hsq1 x; constructor <;> linarith
            have h2 : 0 ≤ 1 + (hecke_charEval χ₂ x).re ∧ 1 + (hecke_charEval χ₂ x).re ≤ 2 := by
              have := hre_quad χ₂ hsq2 x; constructor <;> linarith
            calc (cLambda x / Real.log (cyc5Norm x : ℝ)) *
                    ((1 + (hecke_charEval χ₁ x).re) * (1 + (hecke_charEval χ₂ x).re))
                ≤ 1 * (2 * 2) := mul_le_mul (hecke_cLambda_div_log_le_one x).2
                  (mul_le_mul h1.2 h2.2 h2.1 (by linarith)) (mul_nonneg h1.1 h2.1) zero_le_one
              _ = 4 := by norm_num
          · simp
      _ = 4 * ((hecke_normSlice n).card : ℝ) := by simp [mul_comm]
  let h : ℝ → ℝ := fun w => ∑' n : ℕ, b n * (n : ℝ) ^ (-(2 - w))
  obtain ⟨hsm, _, hnn⟩ := hecke_real_dirichlet_iteratedDeriv_nonneg (by norm_num) hb_nn hb_le
  obtain ⟨hE1, hEnn⟩ := hecke_iteratedDeriv_exp_nonneg hsm hnn
  have hF_eq : ∀ w : ℝ, w < 1 / 2 → F w = (Real.exp ∘ h) w := by
    intro w hw
    have hs1 : 1 < ((2 - w : ℝ) : ℂ).re := by simp; linarith
    have hs1' : 1 < (2 - w : ℝ) := by linarith
    dsimp only [F]
    rw [hecke_LSeries_eq_exp_logSum Q 1 0 0 0 hs1,
      hecke_LSeries_eq_exp_logSum Q χ₁ 0 0 0 hs1,
      hecke_LSeries_eq_exp_logSum Q χ₂ 0 0 0 hs1,
      hecke_LSeries_eq_exp_logSum Q (χ₁ * χ₂) 0 0 0 hs1,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hlog0 := hecke_logSum_real_of_real_quad (1 : hecke_Char Q) (by simp)
      (by rw [hecke_charEval_principal, ite_eq_left (by rcases isUnit_iff_exists_inv.mp isUnit_negZeta with ⟨v, hv⟩; exact ⟨v, 0, by rw [mul_comm, hv, zero_mul, add_zero]⟩)])
      (by rw [hecke_charEval_principal, ite_eq_left (by rcases isUnit_iff_exists_inv.mp isUnit_phiUnit with ⟨v, hv⟩; exact ⟨v, 0, by rw [mul_comm, hv, zero_mul, add_zero]⟩)])
      hs1'
    have hlog1 := hecke_logSum_real_of_real_quad χ₁ hsq1 hneg1 hphi1 hs1'
    have hlog2 := hecke_logSum_real_of_real_quad χ₂ hsq2 hneg2 hphi2 hs1'
    have hlog12 := hecke_logSum_real_of_real_quad (χ₁ * χ₂) hsq12 hneg12 hphi12 hs1'
    rw [hlog0, hlog1, hlog2, hlog12, ← Complex.ofReal_add, ← Complex.ofReal_add,
      ← Complex.ofReal_add, ← Complex.ofReal_exp, Complex.ofReal_re]
    simp only [Function.comp_apply]
    apply congrArg Real.exp
    have hsum_char : ∀ (ψ : hecke_Char Q), ψ ^ 2 = 1 →
        Summable (fun n : ℕ =>
          (∑ x ∈ hecke_normSlice n, (cLambda x / Real.log (cyc5Norm x : ℝ)) *
            (hecke_charEval ψ x).re) * (n : ℝ) ^ (-(2 - w))) := by
      intro ψ hψ
      refine Summable.of_norm_bounded (hecke_summable_normSlice_rpow hs1') fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      gcongr
      calc |∑ x ∈ hecke_normSlice n, (cLambda x / Real.log (cyc5Norm x : ℝ)) *
              (hecke_charEval ψ x).re|
          ≤ ∑ x ∈ hecke_normSlice n, |(cLambda x / Real.log (cyc5Norm x : ℝ)) *
              (hecke_charEval ψ x).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ hecke_normSlice n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_mul, abs_of_nonneg (hecke_cLambda_div_log_le_one x).1]
            have hre1 : |(hecke_charEval ψ x).re| ≤ 1 := abs_le.mpr (hre_quad ψ hψ x)
            calc (cLambda x / Real.log (cyc5Norm x : ℝ)) * |(hecke_charEval ψ x).re|
                ≤ 1 * 1 := mul_le_mul (hecke_cLambda_div_log_le_one x).2 hre1 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = ((hecke_normSlice n).card : ℝ) := by simp
    have hs_0 := hsum_char 1 (by simp)
    have hs_1 := hsum_char χ₁ hsq1
    have hs_2 := hsum_char χ₂ hsq2
    have hs_12 := hsum_char (χ₁ * χ₂) hsq12
    rw [← hs_0.tsum_add hs_1, ← (hs_0.add hs_1).tsum_add hs_2,
      ← ((hs_0.add hs_1).add hs_2).tsum_add hs_12]
    refine tsum_congr fun n => ?_
    dsimp only [b]
    rw [← add_mul, ← add_mul, ← add_mul]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hF_ev : F =ᶠ[nhds 0] (Real.exp ∘ h) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Iio (1 / 2 : ℝ), isOpen_Iio.mem_nhds (by norm_num), hF_eq⟩
  exact ⟨by rw [hF_eq 0 (by norm_num)]; exact hE1, fun k => by rw [hF_ev.iteratedDeriv_eq k]; exact hEnn k⟩

end Cyc5Mitsui
