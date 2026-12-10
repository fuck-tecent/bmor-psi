import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ErrorTermAux1
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Interp

/-!
Helpers for `error_integral` (family ERROR TERM), part 1: continuity on the product of the two
lines `Re = 1/2 + η` of the kernel `Wker`, of `Lam` and of the main term `Mmain`, and the crude
bound `|Lam - Mmain| ≤ K q^3 (1+|x|)(1+|y|)` valid on the whole plane.
-/

namespace GouB2

/-! ### Continuity on the lines -/

lemma eti_sg_continuous (η : ℝ) : Continuous (fun x : ℝ => sg η x) := continuous_vln (1 / 2 + η)

lemma eti_zl_continuous (η : ℝ) : Continuous (fun w : ℝ => zl η w) := continuous_vln (2 * η)

lemma eti_sg_add (η x y : ℝ) : sg η x + sg η y - 1 = zl η (x + y) := by
  apply Complex.ext
  · simp only [sg, zl, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_re, mul_zero, mul_one, sub_zero, add_zero]
    ring
  · simp only [sg, zl, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]

/-- The kernel is continuous on the product of the two lines. -/
lemma eti_Wker_continuous (η : ℝ) (hη : 0 < η) :
    Continuous (fun p : ℝ × ℝ => Wker (sg η p.1) (sg η p.2)) := by
  have hsg := eti_sg_continuous η
  have hΓ : Continuous (fun x : ℝ => Complex.Gamma (sg η x)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (mel_gamma_continuousAt (z := sg η x) (by rw [sg_re]; linarith)).comp_of_eq
      hsg.continuousAt rfl
  have hE : Continuous (fun p : ℝ × ℝ => Efun (sg η p.1 + sg η p.2)) :=
    et_Efun_continuous.comp ((hsg.comp continuous_fst).add (hsg.comp continuous_snd))
  unfold Wker
  exact ((hΓ.comp continuous_fst).mul (hΓ.comp continuous_snd)).mul hE

/-- `Lam` is continuous on the product of the two lines (GRH: no zero of `L` on the lines). -/
lemma eti_Lam_continuous (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) (q : ℕ)
    [NeZero q] : Continuous (fun p : ℝ × ℝ => Lam q (sg η p.1) (sg η p.2)) := by
  unfold Lam
  refine continuous_finsetSum _ fun χ hχ => ?_
  have hp := interp_mem_prim hχ
  exact (continuous_const.mul
    ((mel_line_continuous hGRH η hη hη' χ hp).comp continuous_fst)).mul
    ((mel_line_continuous hGRH η hη hη' (star χ) (mel_star_primitive χ hp)).comp continuous_snd)

lemma eti_circle_re (r : ℝ) (hr : 0 < r) (θ : ℝ) : |(circleMap (0 : ℂ) r θ).re| ≤ r := by
  have h := Complex.abs_re_le_norm (circleMap (0 : ℂ) r θ)
  rw [norm_circleMap_zero, abs_of_pos hr] at h
  exact h

/-- Joint continuity of `Zq` in the two line parameters and the two angles of the torus. -/
lemma eti_Zq_torus_continuous (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ) :
    Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
      Zq q (sg η x.1.1 + circleMap 0 (η / 8) x.2.1) (sg η x.1.2 + circleMap 0 (η / 8) x.2.2)
        (sg η x.1.1) (sg η x.1.2)) := by
  have hr : 0 < η / 8 := by positivity
  have hsg := eti_sg_continuous η
  have hcm : Continuous (circleMap (0 : ℂ) (η / 8)) := continuous_circleMap 0 (η / 8)
  have cC : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => sg η x.1.1) :=
    hsg.comp (continuous_fst.comp continuous_fst)
  have cD : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => sg η x.1.2) :=
    hsg.comp (continuous_snd.comp continuous_fst)
  have cA : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => sg η x.1.1 + circleMap 0 (η / 8) x.2.1) :=
    cC.add (hcm.comp (continuous_fst.comp continuous_snd))
  have cB : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => sg η x.1.2 + circleMap 0 (η / 8) x.2.2) :=
    cD.add (hcm.comp (continuous_snd.comp continuous_snd))
  have r1 : ∀ x : (ℝ × ℝ) × (ℝ × ℝ), 1 + 3 * η / 2 ≤
      (sg η x.1.1 + circleMap 0 (η / 8) x.2.1 + (sg η x.1.2 + circleMap 0 (η / 8) x.2.2)).re := by
    intro x
    have h1 := abs_le.mp (eti_circle_re (η / 8) hr x.2.1)
    have h2 := abs_le.mp (eti_circle_re (η / 8) hr x.2.2)
    simp only [Complex.add_re, sg_re]
    linarith [h1.1, h2.1]
  have r2 : ∀ x : (ℝ × ℝ) × (ℝ × ℝ), 1 + 3 * η / 2 ≤ (sg η x.1.1 + sg η x.1.2).re := by
    intro x
    simp only [Complex.add_re, sg_re]
    linarith
  have r3 : ∀ x : (ℝ × ℝ) × (ℝ × ℝ), 1 + 3 * η / 2 ≤
      (sg η x.1.1 + circleMap 0 (η / 8) x.2.1 + sg η x.1.2).re := by
    intro x
    have h1 := abs_le.mp (eti_circle_re (η / 8) hr x.2.1)
    simp only [Complex.add_re, sg_re]
    linarith [h1.1]
  have r4 : ∀ x : (ℝ × ℝ) × (ℝ × ℝ), 1 + 3 * η / 2 ≤
      (sg η x.1.2 + circleMap 0 (η / 8) x.2.2 + sg η x.1.1).re := by
    intro x
    have h2 := abs_le.mp (eti_circle_re (η / 8) hr x.2.2)
    simp only [Complex.add_re, sg_re]
    linarith [h2.1]
  have hne : ∀ w : ℂ, 1 + 3 * η / 2 ≤ w.re → w ≠ 1 := by
    intro w hw h
    rw [h, Complex.one_re] at hw
    linarith
  exact et_Zq_continuous q _ _ _ _ cA cB cC cD (fun x => hne _ (r1 x)) (fun x => hne _ (r2 x))
    (fun x => hne _ (r3 x)) (fun x => hne _ (r4 x))
    (fun x => et_zetaQ_ne_zero q _ (by linarith [r3 x]))
    (fun x => et_zetaQ_ne_zero q _ (by linarith [r4 x]))
    (fun x => by linarith [r2 x]) (fun x => by linarith [r3 x]) (fun x => by linarith [r4 x])

/-- A mixed coefficient depending continuously on a parameter is continuous. -/
lemma eti_mix_continuous (r : ℝ) (hr : 0 < r) (F : ℝ × ℝ → ℂ → ℂ → ℂ)
    (hF : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
      F x.1 (circleMap 0 r x.2.1) (circleMap 0 r x.2.2))) :
    Continuous (fun p : ℝ × ℝ => mixCoeff r (F p)) := by
  have hcm : Continuous (circleMap (0 : ℂ) r) := continuous_circleMap 0 r
  have hd := et_deriv_circleMap_continuous r
  have hne : ∀ θ : ℝ, circleMap (0 : ℂ) r θ ≠ 0 := fun θ => circleMap_ne_center hr.ne'
  -- the integrand of the double angle integral, jointly continuous
  have hG : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => etG r (F x.1) x.2.1 x.2.2) := by
    unfold etG
    exact (hd.comp (continuous_snd.comp continuous_snd)).smul (hF.div₀
      (((hcm.comp (continuous_fst.comp continuous_snd)).pow 2).mul
        ((hcm.comp (continuous_snd.comp continuous_snd)).pow 2))
      (fun x => mul_ne_zero (pow_ne_zero 2 (hne x.2.1)) (pow_ne_zero 2 (hne x.2.2))))
  have hg : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
      ((z.1.1, (z.1.2, z.2)) : (ℝ × ℝ) × (ℝ × ℝ))) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hG' : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℝ => etG r (F z.1.1) z.1.2 z.2) := by
    have h := hG.comp hg
    exact h
  have hI : Continuous (fun y : (ℝ × ℝ) × ℝ =>
      ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (F y.1) y.2 θ2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume)
      (f := fun (y : (ℝ × ℝ) × ℝ) (θ2 : ℝ) => etG r (F y.1) y.2 θ2) hG' 0 (2 * Real.pi)
  have hO : Continuous (fun y : (ℝ × ℝ) × ℝ => deriv (circleMap (0 : ℂ) r) y.2 •
      ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (F y.1) y.2 θ2) :=
    (hd.comp continuous_snd).smul hI
  have hJ : Continuous (fun p : ℝ × ℝ => ∫ θ1 in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap (0 : ℂ) r) θ1 • ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (F p) θ1 θ2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume)
      (f := fun (p : ℝ × ℝ) (θ1 : ℝ) => deriv (circleMap (0 : ℂ) r) θ1 •
        ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (F p) θ1 θ2) hO 0 (2 * Real.pi)
  have e : (fun p : ℝ × ℝ => mixCoeff r (F p)) = fun p : ℝ × ℝ =>
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 2 * ∫ θ1 in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap (0 : ℂ) r) θ1 • ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG r (F p) θ1 θ2 := by
    funext p
    rw [et_mix_param]
  rw [e]
  exact continuous_const.mul hJ

/-- The diagonal mixed coefficient is continuous on the product of the two lines. -/
lemma eti_Zmix_continuous (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ) :
    Continuous (fun p : ℝ × ℝ => Zmix η q (sg η p.1) (sg η p.2)) := by
  have hr : 0 < η / 8 := by positivity
  have h := eti_mix_continuous (η / 8) hr
    (fun (p : ℝ × ℝ) (u v : ℂ) => Zq q (sg η p.1 + u) (sg η p.2 + v) (sg η p.1) (sg η p.2))
    (eti_Zq_torus_continuous η hη hη' q)
  exact h

lemma eti_Xqe_continuous (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q e : ℕ) (hq : 0 < q) :
    Continuous (fun x : ℝ => Xqe q e (sg η x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (differentiableAt_Xqe q e hq (sg η x) (by rw [sg_re]; linarith)).continuousAt.comp_of_eq
    (eti_sg_continuous η).continuousAt rfl

lemma eti_Xdiff_continuous (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ) [NeZero q] :
    Continuous (fun p : ℝ × ℝ => Xdiff q (sg η p.1) (sg η p.2)) := by
  have hq : 0 < q := NeZero.pos q
  have h0 := eti_Xqe_continuous η hη hη' q 0 hq
  have h1 := eti_Xqe_continuous η hη hη' q 1 hq
  unfold Xdiff
  exact ((continuous_const.mul (h0.comp continuous_fst)).mul (h0.comp continuous_snd)).sub
    ((continuous_const.mul (h1.comp continuous_fst)).mul (h1.comp continuous_snd))

lemma eti_Cq_continuous (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ) :
    Continuous (fun w : ℝ => Cq q (zl η w)) := by
  have hzl := eti_zl_continuous η
  have hre : ∀ w : ℝ, (zl η w).re = 2 * η := fun w => zl_re η w
  have hζ : Continuous (fun w : ℝ => riemannZeta (1 - zl η w)) := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    have hne : 1 - zl η w ≠ 1 := by
      intro h
      have h2 := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, hre] at h2
      linarith
    exact (differentiableAt_riemannZeta hne).continuousAt.comp_of_eq
      (continuous_const.sub hzl).continuousAt rfl
  have hG : Continuous (fun w : ℝ => Gq q (zl η w)) :=
    et_Gq_continuous q _ hzl (2 * η) (by linarith) (by linarith) hre
  have hP : Continuous (fun w : ℝ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (zl η w - 1))) := by
    refine continuous_finsetProd _ fun p hp => ?_
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact continuous_const.sub ((hzl.sub continuous_const).const_cpow (Or.inl hp0))
  unfold Cq
  exact ((continuous_const.mul hζ).mul hG).mul hP

/-- The main term (3.10) is continuous on the product of the two lines. -/
lemma eti_Mmain_continuous (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ) [NeZero q] :
    Continuous (fun p : ℝ × ℝ => Mmain η q (sg η p.1) (sg η p.2)) := by
  have hC : Continuous (fun p : ℝ × ℝ => Cq q (sg η p.1 + sg η p.2 - 1)) := by
    have e : (fun p : ℝ × ℝ => Cq q (sg η p.1 + sg η p.2 - 1)) =
        fun p : ℝ × ℝ => Cq q (zl η (p.1 + p.2)) := by
      funext p
      rw [eti_sg_add]
    rw [e]
    exact (eti_Cq_continuous η hη hη' q).comp (continuous_fst.add continuous_snd)
  unfold Mmain
  exact (continuous_const.mul (eti_Zmix_continuous η hη hη' q)).add
    ((eti_Xdiff_continuous η hη hη' q).mul hC)

/-! ### Crude bound on the whole plane -/

lemma eti_Me_le (q : ℕ) [NeZero q] (e : ℕ) : ((Me q e : ℕ) : ℝ) ≤ q := by
  have h1 : Me q e ≤ (prim q).card := by
    unfold Me
    exact Finset.card_filter_le _ _
  exact (Nat.cast_le.mpr h1).trans (interp_card_prim_le q)

lemma eti_one_add_abs_add (x y : ℝ) : 1 + |x + y| ≤ (1 + |x|) * (1 + |y|) := by
  have h := abs_add_le x y
  nlinarith [abs_nonneg x, abs_nonneg y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

/-- Trivial bound for `Lam - Mmain` on the two lines, all heights: `≤ K q^3 (1+|x|)(1+|y|)`. -/
theorem eti_crude_bound (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], 1 < q → ∀ x y : ℝ,
      ‖Lam q (sg η x) (sg η y) - Mmain η q (sg η x) (sg η y)‖ ≤
        K * (q : ℝ) ^ 3 * ((1 + |x|) * (1 + |y|)) := by
  obtain ⟨CL, hCL, hL⟩ := logDeriv_LFunction_bound hGRH η hη
  obtain ⟨Cz, hCz, hZ⟩ := Zmix_bound η hη hη'
  obtain ⟨Cx, hCx, hX⟩ := Xqe_line_bound η hη hη'
  obtain ⟨Cc, hCc, hC⟩ := Cq_line_bound η hη hη' 1 one_pos
  refine ⟨4 * CL ^ 2 + 2 * Cz + 2 * Cx ^ 2 * Cc, by positivity, ?_⟩
  intro q _ hq x y
  have hq0 : 0 < q := by omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hqpos : (0 : ℝ) < q := by linarith
  have hax : 0 ≤ |x| := abs_nonneg x
  have hay : 0 ≤ |y| := abs_nonneg y
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (1 + |x|) * (1 + |y|) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hPdef]; nlinarith [mul_nonneg hax hay]
  -- logarithmic derivatives on the line
  have hLD : ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ t : ℝ,
      ‖LD χ (sg η t)‖ ≤ CL * (2 * (q : ℝ) * (1 + |t|)) := by
    intro χ hχ t
    have h := hL q χ hχ (sg η t) (sg_re η t).ge (Or.inl hq)
    rw [sg_im] at h
    have hat : 0 ≤ |t| := abs_nonneg t
    have hpos : 0 ≤ (q : ℝ) * (2 + |t|) := by positivity
    have hlog : Real.log ((q : ℝ) * (2 + |t|)) ≤ (q : ℝ) * (2 + |t|) := Real.log_le_self hpos
    refine h.trans (mul_le_mul_of_nonneg_left (hlog.trans ?_) hCL.le)
    nlinarith
  have hLam : ‖Lam q (sg η x) (sg η y)‖ ≤
      (q : ℝ) * (CL * (2 * (q : ℝ) * (1 + |x|)) * (CL * (2 * (q : ℝ) * (1 + |y|)))) := by
    unfold Lam
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ χ ∈ prim q, ‖χ (-1 : ZMod q) * LD χ (sg η x) * LD (star χ) (sg η y)‖ ≤
        CL * (2 * (q : ℝ) * (1 + |x|)) * (CL * (2 * (q : ℝ) * (1 + |y|))) := by
      intro χ hχ
      have hp := interp_mem_prim hχ
      rw [norm_mul, norm_mul]
      have h1 : ‖χ (-1 : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have h2 := hLD χ hp x
      have h3 := hLD (star χ) (mel_star_primitive χ hp) y
      have hb2 : 0 ≤ CL * (2 * (q : ℝ) * (1 + |x|)) := by positivity
      calc ‖χ (-1 : ZMod q)‖ * ‖LD χ (sg η x)‖ * ‖LD (star χ) (sg η y)‖
          ≤ 1 * (CL * (2 * (q : ℝ) * (1 + |x|))) * (CL * (2 * (q : ℝ) * (1 + |y|))) :=
            mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _)
              (by rw [one_mul]; exact hb2)
        _ = CL * (2 * (q : ℝ) * (1 + |x|)) * (CL * (2 * (q : ℝ) * (1 + |y|))) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (interp_card_prim_le q) (by positivity)
  -- the functional-equation factors
  have hXle : ∀ (e : ℕ), (e = 0 ∨ e = 1) → ∀ t : ℝ, ‖Xqe q e (sg η t)‖ ≤ Cx := by
    intro e he t
    refine (hX q e hq0 he t).trans ?_
    have h1 : (q : ℝ) ^ (-η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
    calc Cx * (q : ℝ) ^ (-η) ≤ Cx * 1 := mul_le_mul_of_nonneg_left h1 hCx.le
      _ = Cx := mul_one _
  have hMe : ∀ e : ℕ, ‖((Me q e : ℕ) : ℂ)‖ ≤ (q : ℝ) := by
    intro e
    rw [Complex.norm_natCast]
    exact eti_Me_le q e
  have hXpart : ∀ (e : ℕ), (e = 0 ∨ e = 1) →
      ‖((Me q e : ℕ) : ℂ) * Xqe q e (sg η x) * Xqe q e (sg η y)‖ ≤ (q : ℝ) * Cx * Cx := by
    intro e he
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hMe e) (hXle e he x) (norm_nonneg _) hqpos.le) (hXle e he y)
      (norm_nonneg _) (by positivity)
  have hXdiff : ‖Xdiff q (sg η x) (sg η y)‖ ≤ 2 * ((q : ℝ) * Cx * Cx) := by
    unfold Xdiff
    refine (norm_sub_le _ _).trans ?_
    have h0 := hXpart 0 (Or.inl rfl)
    have h1 := hXpart 1 (Or.inr rfl)
    linarith
  have hDelta : ‖Delta q‖ ≤ 2 * (q : ℝ) := by
    unfold Delta
    refine (norm_sub_le _ _).trans ?_
    have h0 := hMe 0
    have h1 := hMe 1
    linarith
  have hCq : ‖Cq q (sg η x + sg η y - 1)‖ ≤ Cc * (q : ℝ) * P := by
    rw [eti_sg_add]
    have h := hC q hq0 (x + y)
    rw [Real.rpow_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hPdef]
    exact eti_one_add_abs_add x y
  have hMmain : ‖Mmain η q (sg η x) (sg η y)‖ ≤
      2 * (q : ℝ) * Cz + 2 * ((q : ℝ) * Cx * Cx) * (Cc * (q : ℝ) * P) := by
    unfold Mmain
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hP0 : 0 ≤ P := by linarith
    exact add_le_add
      (mul_le_mul hDelta (hZ q hq0 x y) (norm_nonneg _) (by positivity))
      (mul_le_mul hXdiff hCq (norm_nonneg _) (by positivity))
  -- collect
  have hq3 : (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith [mul_pos hqpos hqpos]
  have hq2 : (q : ℝ) * (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith [mul_pos hqpos hqpos]
  have hq3pos : 0 < (q : ℝ) ^ 3 := by positivity
  have hP0 : 0 ≤ P := by linarith
  have e1 : (q : ℝ) * (CL * (2 * (q : ℝ) * (1 + |x|)) * (CL * (2 * (q : ℝ) * (1 + |y|)))) =
      4 * CL ^ 2 * ((q : ℝ) ^ 3 * P) := by
    rw [hPdef]; ring
  have e2 : 2 * (q : ℝ) * Cz ≤ 2 * Cz * ((q : ℝ) ^ 3 * P) := by
    have h : (q : ℝ) ≤ (q : ℝ) ^ 3 * P := by nlinarith
    nlinarith
  have e3 : 2 * ((q : ℝ) * Cx * Cx) * (Cc * (q : ℝ) * P) ≤
      2 * Cx ^ 2 * Cc * ((q : ℝ) ^ 3 * P) := by
    have h : (q : ℝ) * (q : ℝ) * P ≤ (q : ℝ) ^ 3 * P := mul_le_mul_of_nonneg_right hq2 hP0
    have hc : 0 ≤ 2 * Cx ^ 2 * Cc := by positivity
    calc 2 * ((q : ℝ) * Cx * Cx) * (Cc * (q : ℝ) * P)
        = 2 * Cx ^ 2 * Cc * ((q : ℝ) * (q : ℝ) * P) := by ring
      _ ≤ 2 * Cx ^ 2 * Cc * ((q : ℝ) ^ 3 * P) := mul_le_mul_of_nonneg_left h hc
  calc ‖Lam q (sg η x) (sg η y) - Mmain η q (sg η x) (sg η y)‖
      ≤ ‖Lam q (sg η x) (sg η y)‖ + ‖Mmain η q (sg η x) (sg η y)‖ := norm_sub_le _ _
    _ ≤ 4 * CL ^ 2 * ((q : ℝ) ^ 3 * P) + (2 * Cz * ((q : ℝ) ^ 3 * P) +
          2 * Cx ^ 2 * Cc * ((q : ℝ) ^ 3 * P)) := by
        rw [← e1]
        exact add_le_add hLam (hMmain.trans (add_le_add e2 e3))
    _ = (4 * CL ^ 2 + 2 * Cz + 2 * Cx ^ 2 * Cc) * (q : ℝ) ^ 3 * ((1 + |x|) * (1 + |y|)) := by
        rw [hPdef]; ring

end GouB2
