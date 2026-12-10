import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ErrorTermAux1
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Interp

/-!
Helpers for the family ERROR TERM, part 2: the pointwise form of Lemma 3.1 on the box
(`Lam_error_box`). `Lam` is the mixed coefficient of `Rsgn`; on the torus the parity identity and
the algebra of (3.9) express `Rsgn` minus the two main terms through the two errors of the
untwisted ratios formula; the trivial bound for circle integrals finishes.
-/

namespace GouB2

lemma et_L_differentiable (q : ℕ) [NeZero q] (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ∈ prim q) :
    Differentiable ℂ (DirichletCharacter.LFunction χ) ∧
      Differentiable ℂ (DirichletCharacter.LFunction (star χ)) := by
  have hp := interp_mem_prim hχ
  exact ⟨DirichletCharacter.differentiable_LFunction (primitive_ne_one χ hp (by omega)),
    DirichletCharacter.differentiable_LFunction
      (primitive_ne_one (star χ) (mel_star_primitive χ hp) (by omega))⟩

/-- `Lam` is the mixed coefficient of the parity-weighted ratios sum. -/
lemma et_Lam_eq_mix (q : ℕ) [NeZero q] (hq : 1 < q) (s t : ℂ) (r : ℝ) (hr : 0 < r) :
    Lam q s t = mixCoeff r (fun u v => Rsgn q (s + u) (t + v) s t) := by
  have hcm : Continuous (circleMap (0 : ℂ) r) := continuous_circleMap 0 r
  have e : (fun u v : ℂ => Rsgn q (s + u) (t + v) s t) = fun u v => ∑ χ ∈ prim q,
      (χ (-1 : ZMod q) *
        (DirichletCharacter.LFunction χ (s + u) / DirichletCharacter.LFunction χ s)) *
        (DirichletCharacter.LFunction (star χ) (t + v) /
          DirichletCharacter.LFunction (star χ) t) := by
    funext u v
    unfold Rsgn
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [mul_div_mul_comm]
    ring
  rw [e, et_mix_sum r hr]
  · unfold Lam
    refine Finset.sum_congr rfl (fun χ hχ => ?_)
    obtain ⟨d1, d2⟩ := et_L_differentiable q hq χ hχ
    have hs1 : Differentiable ℂ (fun u : ℂ => s + u) := by fun_prop
    have hs2 : Differentiable ℂ (fun v : ℂ => t + v) := by fun_prop
    have hg : Differentiable ℂ (fun u : ℂ => χ (-1 : ZMod q) *
        (DirichletCharacter.LFunction χ (s + u) / DirichletCharacter.LFunction χ s)) :=
      ((d1.comp hs1).div_const _).const_mul _
    have hh : Differentiable ℂ (fun v : ℂ => DirichletCharacter.LFunction (star χ) (t + v) /
        DirichletCharacter.LFunction (star χ) t) := (d2.comp hs2).div_const _
    refine ((et_mix_prod r hr _ _ hg hh).trans ?_).symm
    have D1 : deriv (fun u : ℂ => χ (-1 : ZMod q) *
        (DirichletCharacter.LFunction χ (s + u) / DirichletCharacter.LFunction χ s)) 0 =
        χ (-1 : ZMod q) * LD χ s := by
      have h0 : HasDerivAt (fun u : ℂ => DirichletCharacter.LFunction χ (s + u))
          (deriv (DirichletCharacter.LFunction χ) (s + 0)) 0 :=
        HasDerivAt.comp_const_add s 0 (d1 (s + 0)).hasDerivAt
      have h1 := ((h0.div_const (DirichletCharacter.LFunction χ s)).const_mul
        (χ (-1 : ZMod q))).deriv
      rw [h1, add_zero]
      rfl
    have D2 : deriv (fun v : ℂ => DirichletCharacter.LFunction (star χ) (t + v) /
        DirichletCharacter.LFunction (star χ) t) 0 = LD (star χ) t := by
      have h0 : HasDerivAt (fun v : ℂ => DirichletCharacter.LFunction (star χ) (t + v))
          (deriv (DirichletCharacter.LFunction (star χ)) (t + 0)) 0 :=
        HasDerivAt.comp_const_add t 0 (d2 (t + 0)).hasDerivAt
      have h1 := (h0.div_const (DirichletCharacter.LFunction (star χ) t)).deriv
      rw [h1, add_zero]
      rfl
    rw [D1, D2]
  · intro χ hχ
    obtain ⟨d1, d2⟩ := et_L_differentiable q hq χ hχ
    have c1 : Continuous (fun p : ℝ × ℝ =>
        DirichletCharacter.LFunction χ (s + circleMap 0 r p.1)) :=
      d1.continuous.comp (continuous_const.add (hcm.comp continuous_fst))
    have c2 : Continuous (fun p : ℝ × ℝ =>
        DirichletCharacter.LFunction (star χ) (t + circleMap 0 r p.2)) :=
      d2.continuous.comp (continuous_const.add (hcm.comp continuous_snd))
    exact (continuous_const.mul (c1.div_const _)).mul (c2.div_const _)

/-- `Rsgn` is continuous on the torus. -/
lemma et_Rsgn_torus_continuous (q : ℕ) [NeZero q] (hq : 1 < q) (s t : ℂ) (r : ℝ) :
    Continuous (fun p : ℝ × ℝ =>
      Rsgn q (s + circleMap 0 r p.1) (t + circleMap 0 r p.2) s t) := by
  have hcm : Continuous (circleMap (0 : ℂ) r) := continuous_circleMap 0 r
  unfold Rsgn
  refine continuous_finsetSum _ (fun χ hχ => ?_)
  obtain ⟨d1, d2⟩ := et_L_differentiable q hq χ hχ
  have c1 : Continuous (fun p : ℝ × ℝ =>
      DirichletCharacter.LFunction χ (s + circleMap 0 r p.1)) :=
    d1.continuous.comp (continuous_const.add (hcm.comp continuous_fst))
  have c2 : Continuous (fun p : ℝ × ℝ =>
      DirichletCharacter.LFunction (star χ) (t + circleMap 0 r p.2)) :=
    d2.continuous.comp (continuous_const.add (hcm.comp continuous_snd))
  exact continuous_const.mul ((c1.mul c2).div_const _)

/-- The algebra of (3.3) and (3.9): the parity-weighted ratios sum minus its two main terms,
expressed through the errors of the two untwisted ratios formulas. -/
lemma et_torus_identity (q : ℕ) [NeZero q] (hq : 1 < q) (a b s t : ℂ)
    (ha0 : 0 < a.re) (ha1 : a.re < 1) (hb0 : 0 < b.re) (hb1 : b.re < 1)
    (hd : hdiff q a b ≠ 0) :
    Rsgn q a b s t - (Delta q * Zq q a b s t + Xdiff q a b * Zq q (1 - b) (1 - a) s t) =
      (2 * (Rsum q (1 - b) (1 - a) s t - raw q (1 - b) (1 - a) s t) -
        hsum q a b * (Rsum q a b s t - raw q a b s t)) / hdiff q a b := by
  have hq0 : 0 < q := by omega
  have hpar := parity_identity q hq a b s t ha0 ha1 hb0 hb1
  have hcard := et_card_prim q
  have hΔ : Delta q = (Me q 0 : ℂ) - (Me q 1 : ℂ) := rfl
  have xa0 := et_Xqe_mul q 0 hq0 a ha0 ha1
  have xb0 := et_Xqe_mul q 0 hq0 b hb0 hb1
  have xa1 := et_Xqe_mul q 1 hq0 a ha0 ha1
  have xb1 := et_Xqe_mul q 1 hq0 b hb0 hb1
  have e0 : Xqe q 0 a * Xqe q 0 b * (Xqe q 0 (1 - b) * Xqe q 0 (1 - a)) = 1 := by
    linear_combination (Xqe q 0 b * Xqe q 0 (1 - b)) * xa0 + xb0
  have e1 : Xqe q 1 a * Xqe q 1 b * (Xqe q 1 (1 - b) * Xqe q 1 (1 - a)) = 1 := by
    linear_combination (Xqe q 1 b * Xqe q 1 (1 - b)) * xa1 + xb1
  have key : hdiff q a b *
      (Delta q * Zq q a b s t + Xdiff q a b * Zq q (1 - b) (1 - a) s t) =
      2 * raw q (1 - b) (1 - a) s t - hsum q a b * raw q a b s t := by
    unfold raw Hq hdiff hsum Xdiff
    rw [hΔ, hcard, sub_sub_cancel, sub_sub_cancel]
    linear_combination (2 * (Me q 0 : ℂ) * Zq q (1 - b) (1 - a) s t) * e0 +
      (2 * (Me q 1 : ℂ) * Zq q (1 - b) (1 - a) s t) * e1
  rw [eq_div_iff hd]
  linear_combination hpar - key

/-- Continuity on the torus of the reflected term of (3.9). -/
lemma et_F3_continuous (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ) [NeZero q]
    (hq : 1 < q) (s t : ℂ) (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) :
    Continuous (fun p : ℝ × ℝ =>
      Xdiff q (s + circleMap 0 (η / 8) p.1) (t + circleMap 0 (η / 8) p.2) *
        Zq q (1 - (t + circleMap 0 (η / 8) p.2)) (1 - (s + circleMap 0 (η / 8) p.1)) s t) := by
  have hr : 0 < η / 8 := by positivity
  have hq0 : 0 < q := by omega
  have hcm : Continuous (circleMap (0 : ℂ) (η / 8)) := continuous_circleMap 0 _
  have hre : ∀ θ : ℝ, |(circleMap (0 : ℂ) (η / 8) θ).re| ≤ η / 8 :=
    fun θ => (Complex.abs_re_le_norm _).trans (et_cm_norm _ hr θ).le
  have hne : ∀ θ : ℝ, circleMap (0 : ℂ) (η / 8) θ ≠ 0 := fun θ => circleMap_ne_center hr.ne'
  have cX : ∀ (e : ℕ) (w : ℂ), w.re = 1 / 2 + η → ∀ (pr : ℝ × ℝ → ℝ), Continuous pr →
      Continuous (fun p : ℝ × ℝ => Xqe q e (w + circleMap 0 (η / 8) (pr p))) := by
    intro e w hw pr hpr
    refine continuous_iff_continuousAt.mpr (fun p => ?_)
    have h1 : (w + circleMap 0 (η / 8) (pr p)).re < 1 := by
      rw [Complex.add_re, hw]
      linarith [(abs_le.mp (hre (pr p))).2]
    exact (differentiableAt_Xqe q e hq0 _ h1).continuousAt.comp_of_eq
      ((continuous_const.add (hcm.comp hpr)).continuousAt) rfl
  have cXd : Continuous (fun p : ℝ × ℝ =>
      Xdiff q (s + circleMap 0 (η / 8) p.1) (t + circleMap 0 (η / 8) p.2)) := by
    unfold Xdiff
    exact ((continuous_const.mul (cX 0 s hs _ continuous_fst)).mul
      (cX 0 t ht _ continuous_snd)).sub
      ((continuous_const.mul (cX 1 s hs _ continuous_fst)).mul (cX 1 t ht _ continuous_snd))
  refine cXd.mul ?_
  have gst : 1 < (s + t).re := by
    rw [Complex.add_re, hs, ht]
    linarith
  have gA : ∀ p : ℝ × ℝ, 3 / 4 ≤ (1 - (t + circleMap 0 (η / 8) p.2) + t).re := by
    intro p
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
    linarith [(abs_le.mp (hre p.2)).2]
  have gB : ∀ p : ℝ × ℝ, 3 / 4 ≤ (1 - (s + circleMap 0 (η / 8) p.1) + s).re := by
    intro p
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
    linarith [(abs_le.mp (hre p.1)).2]
  exact et_Zq_continuous q (fun p : ℝ × ℝ => 1 - (t + circleMap 0 (η / 8) p.2))
    (fun p : ℝ × ℝ => 1 - (s + circleMap 0 (η / 8) p.1)) (fun _ => s) (fun _ => t)
    (continuous_const.sub (continuous_const.add (hcm.comp continuous_snd)))
    (continuous_const.sub (continuous_const.add (hcm.comp continuous_fst)))
    continuous_const continuous_const
    (fun p => by
      intro h
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at h'
      rw [hs, ht] at h'
      linarith [(abs_le.mp (hre p.1)).1, (abs_le.mp (hre p.2)).1])
    (fun _ => interp_ne_one_of_re gst)
    (fun p => by
      intro h
      exact hne p.2 (by linear_combination (-1 : ℂ) * h))
    (fun p => by
      intro h
      exact hne p.1 (by linear_combination (-1 : ℂ) * h))
    (fun p => et_zetaQ_ne_zero_GRH hGRH q _ (by linarith [gA p]))
    (fun p => et_zetaQ_ne_zero_GRH hGRH q _ (by linarith [gB p]))
    (fun _ => by linarith [gst]) gA gB

/-- Pointwise form of Lemma 3.1 on the box. -/
theorem Lam_error_box_aux (ω : ℝ) (hω : 0 < ω) (hω' : ω ≤ 1 / 2) (hRC : RC ω) (hGRH : GRH) :
    ∀ ε : ℝ, 0 < ε → ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 16 ∧ ∀ η : ℝ, 0 < η → η < η₁ →
      ∃ C : ℝ, 0 < C ∧ ∃ D : ℝ, 0 ≤ D ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ x y : ℝ,
          |x| ≤ 5 * Real.log (2 * (q : ℝ)) → |y| ≤ 5 * Real.log (2 * (q : ℝ)) →
          ‖Lam q (sg η x) (sg η y) - Mmain η q (sg η x) (sg η y)‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + |x| + |y|) ^ D *
              Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|)) := by
  intro ε hε
  obtain ⟨η₁, hη₁, hη₁', hoff⟩ := ratios_offline ω hω hω' hRC hGRH ε hε
  refine ⟨η₁, hη₁, hη₁', fun η hη hηlt => ?_⟩
  have hη16 : η < 1 / 16 := lt_of_lt_of_le hηlt hη₁'
  obtain ⟨C₀, hC₀, D, hD, hE⟩ := hoff η hη hηlt
  obtain ⟨Cp, hCp, hpar⟩ := parity_coeff_bounds η hη hη16
  have hr : 0 < η / 8 := by positivity
  refine ⟨3 * C₀ * Cp / (η / 8) ^ 2, by positivity, D, hD, ?_⟩
  intro q _ hq x y hx hy
  have hq0 : 0 < q := by omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hlog : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hx10 : |x| ≤ 10 * Real.log (2 * (q : ℝ)) := by linarith
  have hy10 : |y| ≤ 10 * Real.log (2 * (q : ℝ)) := by linarith
  have hcm : Continuous (circleMap (0 : ℂ) (η / 8)) := continuous_circleMap 0 _
  have c1 := et_Rsgn_torus_continuous q hq (sg η x) (sg η y) (η / 8)
  have c2 : Continuous (fun p : ℝ × ℝ => Zq q (sg η x + circleMap 0 (η / 8) p.1)
      (sg η y + circleMap 0 (η / 8) p.2) (sg η x) (sg η y)) :=
    et_Zq_diag_continuous η hη q (fun _ : ℝ × ℝ => sg η x) (fun _ => sg η y)
      (fun p => circleMap 0 (η / 8) p.1) (fun p => circleMap 0 (η / 8) p.2)
      continuous_const continuous_const (hcm.comp continuous_fst) (hcm.comp continuous_snd)
      (fun _ => sg_re η x) (fun _ => sg_re η y)
      (fun p => (et_cm_norm _ hr p.1).le) (fun p => (et_cm_norm _ hr p.2).le)
  have c3 := et_F3_continuous hGRH η hη hη16 q hq (sg η x) (sg η y) (sg_re η x) (sg_re η y)
  have hA : Lam q (sg η x) (sg η y) - Mmain η q (sg η x) (sg η y) =
      mixCoeff (η / 8) (fun u v =>
        (Rsgn q (sg η x + u) (sg η y + v) (sg η x) (sg η y) -
          Delta q * Zq q (sg η x + u) (sg η y + v) (sg η x) (sg η y)) -
        Xdiff q (sg η x + u) (sg η y + v) *
          Zq q (1 - (sg η y + v)) (1 - (sg η x + u)) (sg η x) (sg η y)) := by
    have m1 := et_mix_sub (η / 8) hr
      (fun u v => Rsgn q (sg η x + u) (sg η y + v) (sg η x) (sg η y) -
        Delta q * Zq q (sg η x + u) (sg η y + v) (sg η x) (sg η y))
      (fun u v => Xdiff q (sg η x + u) (sg η y + v) *
        Zq q (1 - (sg η y + v)) (1 - (sg η x + u)) (sg η x) (sg η y))
      (c1.sub (continuous_const.mul c2)) c3
    have m2 := et_mix_sub (η / 8) hr
      (fun u v => Rsgn q (sg η x + u) (sg η y + v) (sg η x) (sg η y))
      (fun u v => Delta q * Zq q (sg η x + u) (sg η y + v) (sg η x) (sg η y))
      c1 (continuous_const.mul c2)
    have m3 := et_mix_const_mul (η / 8) (Delta q)
      (fun u v => Zq q (sg η x + u) (sg η y + v) (sg η x) (sg η y))
    have m4 := et_Lam_eq_mix q hq (sg η x) (sg η y) (η / 8) hr
    have m5 := kernel_mix hGRH η hη hη16 q hq x y
    rw [m1, m2, m3, ← m4, m5]
    unfold Mmain Zmix
    ring
  have hB : ∀ u v : ℂ, ‖u‖ = η / 8 → ‖v‖ = η / 8 →
      ‖(Rsgn q (sg η x + u) (sg η y + v) (sg η x) (sg η y) -
          Delta q * Zq q (sg η x + u) (sg η y + v) (sg η x) (sg η y)) -
        Xdiff q (sg η x + u) (sg η y + v) *
          Zq q (1 - (sg η y + v)) (1 - (sg η x + u)) (sg η x) (sg η y)‖ ≤
      3 * C₀ * Cp * ((q : ℝ) ^ (1 - ω + ε) * (1 + |x| + |y|) ^ D *
        Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|))) := by
    intro u v hu hv
    obtain ⟨hd0, hinv, hratio⟩ := hpar q hq0 x y u v hu.le hv.le
    obtain ⟨hE1, hE2⟩ := hE q hq x y u v hx10 hy10 hu hv
    have hur := abs_le.mp ((Complex.abs_re_le_norm u).trans hu.le)
    have hvr := abs_le.mp ((Complex.abs_re_le_norm v).trans hv.le)
    have ha : (sg η x + u).re = 1 / 2 + η + u.re := by rw [Complex.add_re, sg_re]
    have hb : (sg η y + v).re = 1 / 2 + η + v.re := by rw [Complex.add_re, sg_re]
    have hid := et_torus_identity q hq (sg η x + u) (sg η y + v) (sg η x) (sg η y)
      (by rw [ha]; linarith [hur.1]) (by rw [ha]; linarith [hur.2])
      (by rw [hb]; linarith [hvr.1]) (by rw [hb]; linarith [hvr.2]) hd0
    rw [sub_sub, hid]
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ (1 - ω + ε) * (1 + |x| + |y|) ^ D := ⟨_, rfl⟩
    obtain ⟨EX, hEX⟩ : ∃ EX : ℝ, EX = Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|)) :=
      ⟨_, rfl⟩
    have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
    have hEX0 : 0 ≤ EX := by rw [hEX]; positivity
    have hE1' : ‖Rsum q (sg η x + u) (sg η y + v) (sg η x) (sg η y) -
        raw q (sg η x + u) (sg η y + v) (sg η x) (sg η y)‖ ≤ C₀ * Q := by
      rw [hQ, ← mul_assoc]
      exact hE1
    have hE2' : ‖Rsum q (1 - (sg η y + v)) (1 - (sg η x + u)) (sg η x) (sg η y) -
        raw q (1 - (sg η y + v)) (1 - (sg η x + u)) (sg η x) (sg η y)‖ ≤ C₀ * Q := by
      rw [hQ, ← mul_assoc]
      exact hE2
    rw [← hEX] at hinv hratio
    rw [← hQ, ← hEX]
    generalize Rsum q (sg η x + u) (sg η y + v) (sg η x) (sg η y) -
      raw q (sg η x + u) (sg η y + v) (sg η x) (sg η y) = E at hE1' ⊢
    generalize Rsum q (1 - (sg η y + v)) (1 - (sg η x + u)) (sg η x) (sg η y) -
      raw q (1 - (sg η y + v)) (1 - (sg η x + u)) (sg η x) (sg η y) = Ev at hE2' ⊢
    generalize hsum q (sg η x + u) (sg η y + v) = hs at hratio ⊢
    generalize hdiff q (sg η x + u) (sg η y + v) = hd at hinv hratio ⊢
    have e : (2 * Ev - hs * E) / hd = 2 * Ev * hd⁻¹ - hs / hd * E := by ring
    rw [e]
    have h1 : ‖2 * Ev * hd⁻¹‖ ≤ 2 * (C₀ * Q) * (Cp * EX) := by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have := mul_le_mul hE2' hinv (norm_nonneg _) (by positivity)
      linarith
    have h2 : ‖hs / hd * E‖ ≤ (Cp * EX) * (C₀ * Q) := by
      rw [norm_mul]
      exact mul_le_mul hratio hE1' (norm_nonneg _) (by positivity)
    calc ‖2 * Ev * hd⁻¹ - hs / hd * E‖ ≤ ‖2 * Ev * hd⁻¹‖ + ‖hs / hd * E‖ := norm_sub_le _ _
      _ ≤ 2 * (C₀ * Q) * (Cp * EX) + (Cp * EX) * (C₀ * Q) := add_le_add h1 h2
      _ = 3 * C₀ * Cp * (Q * EX) := by ring
  rw [hA]
  refine (et_mix_norm_le (η / 8) hr _ _ hB).trans (le_of_eq ?_)
  ring

end GouB2
