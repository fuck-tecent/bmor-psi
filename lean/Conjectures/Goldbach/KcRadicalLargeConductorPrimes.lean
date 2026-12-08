import Mathlib
import Main
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh

/-!
Power saving for characters of large conductor over primes, with a twist p^(iu).

GRH is a theorem in this library (LFunction_eq_zero_re from the pinned package), so the bound
comes from the smooth explicit formula GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic with
the two real test functions v -> g v * cos (u v) and v -> g v * sin (u v), where g is a smooth
plateau in the logarithmic variable.  Their combined Laplace transform at z is the Laplace
transform of g at z + i u, which decays like |Im z + u|^(-3); zeros are counted in unit windows
(GoldbachGallagherArc.I_window_order_le, I_poisson_packing) and in the cubic tail
(GoldbachZeroCount.primitive_tsum_tail_norm_bound).

Conventions: L = log N, delta = exp (-(2 * L^(1/30))) is the transition width in the
logarithmic variable, Q is the conductor, psi the primitive character.

Layout: preamble (definitions, frozen) then regions EF, CRIT, WT, SHARP, PRIME, NUM, MAIN, FINAL.
-/

namespace KcRad

open MeasureTheory

/-- Smooth plateau in the logarithmic variable: equal to 1 on [α, β] and to 0 outside
(α - δ, β + δ). -/
noncomputable def wt (α β δ : ℝ) (v : ℝ) : ℝ :=
  Real.smoothTransition ((v - α) / δ + 1) - Real.smoothTransition ((v - β) / δ)

/-- Smooth twisted von Mangoldt sum: the sum over n of ψ(n) Λ(n) g(log n) n^(iu), written with
two real test functions. -/
noncomputable def smoothSum {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (g : ℝ → ℝ) (u : ℝ) : ℂ :=
  GoldbachR581.mangoldtSum ψ (fun v => g v * Real.cos (u * v)) +
    Complex.I * GoldbachR581.mangoldtSum ψ (fun v => g v * Real.sin (u * v))

/-- Sharp twisted von Mangoldt sum over the integers of [a, b]. -/
noncomputable def sharpSum {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (a b : ℕ) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc a b, ψ (n : ZMod Q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
    ((n : ℂ) ^ ((u : ℂ) * Complex.I))

/-- Logarithmically weighted twisted prime sum over the primes of [a, b]. -/
noncomputable def thetaSum {m : ℕ} (χ : DirichletCharacter ℂ m) (a b : ℕ) (u : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc a b).filter Nat.Prime, χ (p : ZMod m) *
    ((p : ℂ) ^ ((u : ℂ) * Complex.I)) * ((Real.log (p : ℝ) : ℝ) : ℂ)

/-! ### Region EF -/

/-- The cosine and sine twists recombine into the Laplace transform at the shifted point. -/
theorem ef_laplace_shift (g : ℝ → ℝ) (hgc : Continuous g) (hgs : HasCompactSupport g)
    (u : ℝ) (z : ℂ) :
    GoldbachR581.laplaceTransform (fun v => g v * Real.cos (u * v)) z +
      Complex.I * GoldbachR581.laplaceTransform (fun v => g v * Real.sin (u * v)) z =
    GoldbachR581.laplaceTransform g (z + (u : ℂ) * Complex.I) := by
  unfold GoldbachR581.laplaceTransform
  have hcc : Continuous (fun s : ℝ => ((g s * Real.cos (u * s) : ℝ) : ℂ) *
      Complex.exp (z * (s : ℂ))) := by fun_prop
  have hsc : Continuous (fun s : ℝ => ((g s * Real.sin (u * s) : ℝ) : ℂ) *
      Complex.exp (z * (s : ℂ))) := by fun_prop
  have hcs : HasCompactSupport (fun s : ℝ => ((g s * Real.cos (u * s) : ℝ) : ℂ) *
      Complex.exp (z * (s : ℂ))) := by
    refine hgs.mono (fun s hs => ?_)
    rw [Function.mem_support] at hs ⊢
    intro h0
    apply hs
    simp [h0]
  have hss : HasCompactSupport (fun s : ℝ => ((g s * Real.sin (u * s) : ℝ) : ℂ) *
      Complex.exp (z * (s : ℂ))) := by
    refine hgs.mono (fun s hs => ?_)
    rw [Function.mem_support] at hs ⊢
    intro h0
    apply hs
    simp [h0]
  have hI1 : Integrable (fun s : ℝ => ((g s * Real.cos (u * s) : ℝ) : ℂ) *
      Complex.exp (z * (s : ℂ))) := hcc.integrable_of_hasCompactSupport hcs
  have hI2 : Integrable (fun s : ℝ => ((g s * Real.sin (u * s) : ℝ) : ℂ) *
      Complex.exp (z * (s : ℂ))) := hsc.integrable_of_hasCompactSupport hss
  rw [← integral_const_mul, ← integral_add hI1 (hI2.const_mul Complex.I)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
  have he : Complex.exp ((z + (u : ℂ) * Complex.I) * (s : ℂ)) =
      Complex.exp (z * (s : ℂ)) *
        (((Real.cos (u * s) : ℝ) : ℂ) + ((Real.sin (u * s) : ℝ) : ℂ) * Complex.I) := by
    have h1 : (z + (u : ℂ) * Complex.I) * (s : ℂ) =
        z * (s : ℂ) + ((u * s : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only []
  rw [he]
  push_cast
  ring

/-- Explicit formula with the linear phase: the smooth twisted sum is the trivial-zero sum
(at most twice the mass of g) plus the critical-zero sum of the shifted Laplace transform. -/
theorem ef_bound {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (hψ : ψ.IsPrimitive)
    (hQ : Q ≠ 1) (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hsupp : tsupport g ⊆ Set.Icc a b) (u : ℝ) :
    ‖smoothSum ψ g u‖ ≤ 2 * (∫ x : ℝ, ‖g x‖) +
      ‖∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm ψ
        (fun w : ℂ => GoldbachR581.laplaceTransform g (w + (u : ℂ) * Complex.I)) z‖ := by
  have ha0 : 0 < a := by linarith
  have hgc : Continuous g := hg.continuous
  have hgs : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hsupp
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hgI : Function.support g ⊆ Set.Ici a :=
    subset_closure.trans (hsupp.trans Set.Icc_subset_Ici_self)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => g v * Real.cos (u * v)) :=
    hg.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hsd : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => g v * Real.sin (u * v)) :=
    hg.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hcc : Continuous (fun v : ℝ => g v * Real.cos (u * v)) := hcd.continuous
  have hsc : Continuous (fun v : ℝ => g v * Real.sin (u * v)) := hsd.continuous
  have hct : tsupport (fun v : ℝ => g v * Real.cos (u * v)) ⊆ Set.Icc a b :=
    (tsupport_mul_subset_left (f := g) (g := fun v : ℝ => Real.cos (u * v))).trans hsupp
  have hst : tsupport (fun v : ℝ => g v * Real.sin (u * v)) ⊆ Set.Icc a b :=
    (tsupport_mul_subset_left (f := g) (g := fun v : ℝ => Real.sin (u * v))).trans hsupp
  have hccs : HasCompactSupport (fun v : ℝ => g v * Real.cos (u * v)) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hct
  have hscs : HasCompactSupport (fun v : ℝ => g v * Real.sin (u * v)) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hst
  have hcdec := GoldbachGallagherArc.C_cubicDecay hcd hct
  have hsdec := GoldbachGallagherArc.C_cubicDecay hsd hst
  have ecos := GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic hψ hcc hct hab hcdec ha0
  have esin := GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic hψ hsc hst hab hsdec ha0
  simp only [hQ, ite_false] at ecos esin
  -- trivial zeros
  have hTc := (GoldbachR581.summable_norm_laplace_dirichletTrivialZero ψ
    (hcc.integrable_of_hasCompactSupport hccs)
    (subset_closure.trans (hct.trans Set.Icc_subset_Ici_self)) ha0).of_norm
  have hTs := (GoldbachR581.summable_norm_laplace_dirichletTrivialZero ψ
    (hsc.integrable_of_hasCompactSupport hscs)
    (subset_closure.trans (hst.trans Set.Icc_subset_Ici_self)) ha0).of_norm
  have hT : (∑' n, GoldbachR581.laplaceTransform g
        (GoldbachR581.dirichletTrivialZero ψ n + (u : ℂ) * Complex.I)) =
      (∑' n, GoldbachR581.laplaceTransform (fun v : ℝ => g v * Real.cos (u * v))
        (GoldbachR581.dirichletTrivialZero ψ n)) +
        Complex.I *
          ∑' n, GoldbachR581.laplaceTransform (fun v : ℝ => g v * Real.sin (u * v))
            (GoldbachR581.dirichletTrivialZero ψ n) := by
    rw [← tsum_mul_left, ← Summable.tsum_add hTc (hTs.mul_left _)]
    refine tsum_congr (fun n => ?_)
    exact (ef_laplace_shift g hgc hgs u _).symm
  -- critical zeros
  have hZc := (GoldbachR581.summable_norm_laplace_dirichletCriticalZero_of_cubic ψ hcdec).of_norm
  have hZs := (GoldbachR581.summable_norm_laplace_dirichletCriticalZero_of_cubic ψ hsdec).of_norm
  have hterm : ∀ z : ℂ, GoldbachR581.dirichletCriticalZeroTerm ψ
        (fun w : ℂ => GoldbachR581.laplaceTransform g (w + (u : ℂ) * Complex.I)) z =
      GoldbachR581.dirichletCriticalZeroTerm ψ
        (GoldbachR581.laplaceTransform (fun v : ℝ => g v * Real.cos (u * v))) z +
      Complex.I * GoldbachR581.dirichletCriticalZeroTerm ψ
        (GoldbachR581.laplaceTransform (fun v : ℝ => g v * Real.sin (u * v))) z := by
    intro z
    unfold GoldbachR581.dirichletCriticalZeroTerm
    split_ifs
    · simp only []
      rw [← ef_laplace_shift g hgc hgs u z]
      ring
    · simp
  have hZ : (∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm ψ
        (fun w : ℂ => GoldbachR581.laplaceTransform g (w + (u : ℂ) * Complex.I)) z) =
      (∑' z, GoldbachR581.dirichletCriticalZeroTerm ψ
        (GoldbachR581.laplaceTransform (fun v : ℝ => g v * Real.cos (u * v))) z) +
      Complex.I * ∑' z, GoldbachR581.dirichletCriticalZeroTerm ψ
        (GoldbachR581.laplaceTransform (fun v : ℝ => g v * Real.sin (u * v))) z := by
    rw [← tsum_mul_left, ← Summable.tsum_add hZc (hZs.mul_left _)]
    exact tsum_congr hterm
  have hmain : smoothSum ψ g u =
      -(∑' n, GoldbachR581.laplaceTransform g
        (GoldbachR581.dirichletTrivialZero ψ n + (u : ℂ) * Complex.I)) -
      ∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm ψ
        (fun w : ℂ => GoldbachR581.laplaceTransform g (w + (u : ℂ) * Complex.I)) z := by
    unfold smoothSum
    rw [ecos, esin, hT, hZ]
    ring
  -- bound for the trivial zeros
  have hM0 : 0 ≤ ∫ x : ℝ, ‖g x‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hr : Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hpt : ∀ n : ℕ, ‖GoldbachR581.laplaceTransform g
      (GoldbachR581.dirichletTrivialZero ψ n + (u : ℂ) * Complex.I)‖ ≤
      (∫ x : ℝ, ‖g x‖) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hz : (GoldbachR581.dirichletTrivialZero ψ n).re ≤ -(2 * (n : ℝ)) :=
      GoldbachGallagherArc.E_trivialZero_re_le ψ n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hre : (GoldbachR581.dirichletTrivialZero ψ n + (u : ℂ) * Complex.I).re =
        (GoldbachR581.dirichletTrivialZero ψ n).re := by simp
    have hz0 : (GoldbachR581.dirichletTrivialZero ψ n + (u : ℂ) * Complex.I).re ≤ 0 := by
      rw [hre]
      linarith
    have hz0' : (GoldbachR581.dirichletTrivialZero ψ n).re ≤ 0 := by linarith
    have hexp : Real.exp ((GoldbachR581.dirichletTrivialZero ψ n + (u : ℂ) * Complex.I).re *
        a) ≤ (1 / 2 : ℝ) ^ n := by
      rw [hre]
      calc Real.exp ((GoldbachR581.dirichletTrivialZero ψ n).re * a)
          ≤ Real.exp ((n : ℝ) * (-2)) := by
            apply Real.exp_le_exp.mpr
            nlinarith [mul_nonneg (sub_nonneg.mpr ha) (neg_nonneg.mpr hz0')]
        _ = Real.exp (-2) ^ n := Real.exp_nat_mul _ _
        _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_nonneg _) hr n
    have h1 := GoldbachR581.norm_laplaceTransform_le_of_re_nonpos hgi hgI hz0
    exact h1.trans (mul_le_mul_of_nonneg_left hexp hM0)
  have hsum : HasSum (fun n : ℕ => (∫ x : ℝ, ‖g x‖) * (1 / 2 : ℝ) ^ n)
      ((∫ x : ℝ, ‖g x‖) * 2) :=
    hasSum_geometric_two.mul_left _
  have hfin := tsum_of_norm_bounded hsum hpt
  rw [hmain]
  calc ‖-(∑' n, GoldbachR581.laplaceTransform g
        (GoldbachR581.dirichletTrivialZero ψ n + (u : ℂ) * Complex.I)) -
      ∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm ψ
        (fun w : ℂ => GoldbachR581.laplaceTransform g (w + (u : ℂ) * Complex.I)) z‖
      ≤ ‖-(∑' n, GoldbachR581.laplaceTransform g
        (GoldbachR581.dirichletTrivialZero ψ n + (u : ℂ) * Complex.I))‖ +
      ‖∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm ψ
        (fun w : ℂ => GoldbachR581.laplaceTransform g (w + (u : ℂ) * Complex.I)) z‖ :=
        norm_sub_le _ _
    _ ≤ _ := by
        rw [norm_neg]
        linarith

/-! ### Region CRIT -/

/-- Comparison of the cubic kernel with the Poisson kernel of width two. -/
theorem crit_kernel_le (x : ℝ) : 1 / (1 + |x| ^ 3) ≤ 2 * (4 / (4 + x ^ 2)) := by
  have ht : 0 ≤ |x| := abs_nonneg x
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hx2]
  have h1 : (0 : ℝ) < 1 + |x| ^ 3 := by positivity
  have h2 : (0 : ℝ) < 4 + |x| ^ 2 := by positivity
  have h3 : 2 * (4 / (4 + |x| ^ 2)) = 8 / (4 + |x| ^ 2) := by ring
  rw [h3, div_le_div_iff₀ h1 h2]
  rcases le_total |x| 1 with h | h
  · nlinarith [pow_nonneg ht 3]
  · nlinarith [pow_nonneg ht 3, mul_nonneg (sq_nonneg |x|) (sub_nonneg.mpr h)]

/-- Beyond the height 2|u| + 4 the shifted cubic kernel is at most eight times the centred
one. -/
theorem crit_tail_kernel {A u γ : ℝ} (hA : 0 ≤ A) (hγ : 2 * |u| + 4 < |γ|) :
    A / (1 + |γ + u| ^ 3) ≤ 8 * A / |γ| ^ 3 := by
  have hu : 0 ≤ |u| := abs_nonneg u
  have hγ0 : 0 < |γ| := by linarith
  have hlow : |γ| / 2 ≤ |γ + u| := by
    have h := abs_sub_abs_le_abs_sub γ (-u)
    rw [abs_neg, sub_neg_eq_add] at h
    linarith
  have hcube : (|γ| / 2) ^ 3 ≤ |γ + u| ^ 3 := pow_le_pow_left₀ (by positivity) hlow 3
  have hden : |γ| ^ 3 / 8 ≤ 1 + |γ + u| ^ 3 := by
    have e : (|γ| / 2) ^ 3 = |γ| ^ 3 / 8 := by ring
    linarith
  have hpos : 0 < |γ| ^ 3 / 8 := by positivity
  calc A / (1 + |γ + u| ^ 3) ≤ A / (|γ| ^ 3 / 8) := div_le_div_of_nonneg_left hA hpos hden
    _ = 8 * A / |γ| ^ 3 := by
        field_simp

/-- A nonvanishing critical-zero term sits at a zero on the critical line, where it is bounded
by the multiplicity times the cubic kernel. -/
theorem crit_term_spec {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q)
    (hRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2)
    (F : ℂ → ℂ) (A u : ℝ)
    (hF : ∀ γ : ℝ, ‖F ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ ≤ A / (1 + |γ + u| ^ 3))
    (z : ℂ) (hz : ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ ≠ 0) :
    0 < z.re ∧ z.re < 1 ∧ DirichletCharacter.LFunction ψ z = 0 ∧ z.re = 1 / 2 ∧
      ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ ≤
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) *
          (A / (1 + |z.im + u| ^ 3)) := by
  have hstrip : z.re ∈ Set.Ioo (0 : ℝ) 1 := by
    by_contra hcon
    exact hz (by rw [GoldbachR581.dirichletCriticalZeroTerm, ite_eq_right hcon, norm_zero])
  have hord : GoldbachR581.dirichletOrder ψ z ≠ 0 := by
    intro h0
    exact hz (by
      rw [GoldbachR581.dirichletCriticalZeroTerm, ite_eq_left hstrip, h0, Int.cast_zero,
        zero_mul, norm_zero])
  have hnat := GoldbachGallagherArc.G_dirichletOrder_eq_natOrder ψ hstrip.2
  have hLzero : DirichletCharacter.LFunction ψ z = 0 := by
    by_contra hne
    have ha : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) z :=
      GoldbachR581.analyticAt_dirichletL_of_regular_parameter (.inl (by
        intro he
        have h1 := hstrip.2
        norm_num [he] at h1))
    have horder := (ha.analyticOrderAt_eq_zero).2 hne
    apply hord
    rw [hnat]
    simp [analyticOrderNatAt, horder]
  have hRe := hRH z hstrip.1 hstrip.2 hLzero
  refine ⟨hstrip.1, hstrip.2, hLzero, hRe, ?_⟩
  have hzeq : (1 / 2 : ℂ) + (z.im : ℂ) * Complex.I = z := by
    apply Complex.ext
    · simp [hRe]
    · simp
  have hb := hF z.im
  rw [hzeq] at hb
  rw [GoldbachR581.dirichletCriticalZeroTerm, ite_eq_left hstrip, hnat, Int.cast_natCast,
    norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

/-- Critical-zero sum of a function with cubic decay around the ordinate -u, under the Riemann
hypothesis for ψ. -/
theorem crit_bound {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (hψ : ψ.IsPrimitive)
    (hRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2)
    (F : ℂ → ℂ) (A u : ℝ) (hA : 0 ≤ A)
    (hF : ∀ γ : ℝ, ‖F ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ ≤ A / (1 + |γ + u| ^ 3)) :
    ‖∑' z : ℂ, GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ ≤
      600 * A * (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6) := by
  classical
  have hT4 : (4 : ℝ) ≤ 2 * |u| + 4 := by linarith [abs_nonneg u]
  have hT2 : (2 : ℝ) ≤ 2 * |u| + 4 := by linarith
  have hQ : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQT1 : 1 ≤ (Q : ℝ) * (2 * |u| + 4) := by nlinarith
  have hL : 0 ≤ Real.log ((Q : ℝ) * (2 * |u| + 4)) := Real.log_nonneg hQT1
  have hspec := crit_term_spec ψ hRH F A u hF
  -- the high part
  have hhi_spec : ∀ z : ℂ,
      (if 2 * |u| + 4 < |z.im| then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0) ≠ 0 →
      z.re = 1 / 2 ∧ 2 * |u| + 4 ≤ |z.im| ∧
      (if 2 * |u| + 4 < |z.im| then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0) ≤
        (8 * A) * ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) / |z.im| ^ 3) := by
    intro z hz
    have hTz : 2 * |u| + 4 < |z.im| := by
      by_contra hcon
      exact hz (ite_eq_right hcon)
    rw [ite_eq_left hTz] at hz ⊢
    obtain ⟨-, -, -, hre, hb⟩ := hspec z hz
    refine ⟨hre, hTz.le, hb.trans ?_⟩
    have hk := crit_tail_kernel hA hTz
    calc (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) * (A / (1 + |z.im + u| ^ 3))
        ≤ (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) * (8 * A / |z.im| ^ 3) :=
          mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
      _ = (8 * A) * ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) / |z.im| ^ 3) := by
          ring
  obtain ⟨hhi_sum, hhi_bound⟩ := GoldbachZeroCount.primitive_tsum_tail_norm_bound ψ hψ hT2
    (by positivity : (0 : ℝ) ≤ 8 * A)
    (fun z : ℂ =>
      if 2 * |u| + 4 < |z.im| then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0)
    (fun z => by
      by_cases h : 2 * |u| + 4 < |z.im|
      · rw [ite_eq_left h]
        exact norm_nonneg _
      · rw [ite_eq_right h]) hhi_spec
  have hhi_le : (∑' z : ℂ,
      (if 2 * |u| + 4 < |z.im| then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0)) ≤
      4 * A * (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6) := by
    refine hhi_bound.trans ?_
    have hsq : (16 : ℝ) ≤ (2 * |u| + 4) ^ 2 := by nlinarith
    have hpos : (0 : ℝ) < (2 * |u| + 4) ^ 2 := by positivity
    have hdiv : 8 * (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6) / (2 * |u| + 4) ^ 2 ≤
        (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6) / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have h := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 8 * A)
    linarith
  -- the low part
  obtain ⟨Z, hZ⟩ := GoldbachZeroCount.exists_nontrivial_character_zero_finset ψ (2 * |u| + 4)
  have hZline : ∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im| ≤ 2 * |u| + 4 := by
    intro z hz
    obtain ⟨h0, h1, him, hLz⟩ := (hZ z).mp hz
    exact ⟨hRH z h0 h1 hLz, him⟩
  have hlo_off : ∀ z : ℂ, z ∉ Z →
      (if |z.im| ≤ 2 * |u| + 4 then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0) = 0 := by
    intro z hz
    by_cases h1 : |z.im| ≤ 2 * |u| + 4
    · rw [ite_eq_left h1]
      by_contra hne
      obtain ⟨h0, h2, hLz, -, -⟩ := hspec z hne
      exact hz ((hZ z).mpr ⟨h0, h2, h1, hLz⟩)
    · rw [ite_eq_right h1]
  have hlo_sum : Summable (fun z : ℂ =>
      if |z.im| ≤ 2 * |u| + 4 then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0) :=
    summable_of_ne_finset_zero (s := Z) hlo_off
  have hlo_eq : (∑' z : ℂ,
      (if |z.im| ≤ 2 * |u| + 4 then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0)) =
      Finset.sum Z (fun z =>
        if |z.im| ≤ 2 * |u| + 4 then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0) :=
    tsum_eq_sum (s := Z) (fun z hz => hlo_off z hz)
  have hM : ∀ c : ℝ, Finset.sum (Z.filter (fun z => |z.im - c| ≤ 1))
      (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ)) ≤
      (82 / 10) * (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6) :=
    fun c => GoldbachGallagherArc.I_window_order_le ψ hψ (2 * |u| + 4) hT2 Z hZline c
  have hpack : Finset.sum Z (fun z =>
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) *
        (4 / (4 + (z.im + u) ^ 2))) ≤
      32 * ((82 / 10) * (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6)) := by
    have h := GoldbachGallagherArc.I_poisson_packing Z (fun z : ℂ => z.im)
      (fun z => (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ))
      (fun _ _ => Nat.cast_nonneg _)
      (by positivity : (0 : ℝ) ≤ (82 / 10) * (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6)) hM
      one_pos le_rfl (-u)
    rw [div_one] at h
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro z _
    have e : (1 * (-u - z.im)) ^ 2 = (z.im + u) ^ 2 := by ring
    rw [e]
  have hlo_term : ∀ z ∈ Z,
      (if |z.im| ≤ 2 * |u| + 4 then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0) ≤
      (2 * A) * ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) *
        (4 / (4 + (z.im + u) ^ 2))) := by
    intro z hz
    have hk := crit_kernel_le (z.im + u)
    have hord : (0 : ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) :=
      Nat.cast_nonneg _
    have hker : (0 : ℝ) ≤ 4 / (4 + (z.im + u) ^ 2) := by positivity
    have hrhs : 0 ≤ (2 * A) * ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) *
        (4 / (4 + (z.im + u) ^ 2))) := by positivity
    rw [ite_eq_left (hZline z hz).2]
    by_cases hne : ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ = 0
    · rw [hne]
      exact hrhs
    · obtain ⟨-, -, -, -, hb⟩ := hspec z hne
      refine hb.trans ?_
      have hAk : A / (1 + |z.im + u| ^ 3) ≤ A * (2 * (4 / (4 + (z.im + u) ^ 2))) := by
        have h := mul_le_mul_of_nonneg_left hk hA
        have e : A * (1 / (1 + |z.im + u| ^ 3)) = A / (1 + |z.im + u| ^ 3) := by ring
        rw [e] at h
        exact h
      have h := mul_le_mul_of_nonneg_left hAk hord
      linarith
  have hlo_le : (∑' z : ℂ,
      (if |z.im| ≤ 2 * |u| + 4 then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0)) ≤
      (5248 / 10) * A * (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6) := by
    rw [hlo_eq]
    have h1 := Finset.sum_le_sum hlo_term
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left hpack (by positivity : (0 : ℝ) ≤ 2 * A)
    linarith
  -- assembly
  have hsplit : ∀ z : ℂ, ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ =
      (if |z.im| ≤ 2 * |u| + 4 then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0) +
      (if 2 * |u| + 4 < |z.im| then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0) := by
    intro z
    by_cases h1 : |z.im| ≤ 2 * |u| + 4
    · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr h1), add_zero]
    · rw [ite_eq_right h1, ite_eq_left (not_le.mp h1), zero_add]
  have hnsum : Summable (fun z : ℂ => ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖) := by
    have h := hlo_sum.add hhi_sum
    refine h.congr ?_
    intro z
    exact (hsplit z).symm
  have hnorm := norm_tsum_le_tsum_norm hnsum
  have htsum : (∑' z : ℂ, ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖) =
      (∑' z : ℂ,
        (if |z.im| ≤ 2 * |u| + 4 then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0)) +
      (∑' z : ℂ,
        (if 2 * |u| + 4 < |z.im| then ‖GoldbachR581.dirichletCriticalZeroTerm ψ F z‖ else 0)) := by
    rw [← hlo_sum.tsum_add hhi_sum]
    exact tsum_congr hsplit
  have hLA : 0 ≤ A * (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6) :=
    mul_nonneg hA (by linarith)
  rw [htsum] at hnorm
  linarith

/-! ### Region WT -/

theorem wt_contDiff (α β δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (wt α β δ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (v - α) / δ + 1) :=
    ((contDiff_id.sub contDiff_const).div_const δ).add contDiff_const
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (v - β) / δ) :=
    (contDiff_id.sub contDiff_const).div_const δ
  exact (Real.smoothTransition.contDiff.comp h1).sub (Real.smoothTransition.contDiff.comp h2)

theorem wt_eq_one {α β δ : ℝ} (hδ : 0 < δ) {v : ℝ} (h1 : α ≤ v) (h2 : v ≤ β) :
    wt α β δ v = 1 := by
  have e1 : Real.smoothTransition ((v - α) / δ + 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by
      have : 0 ≤ (v - α) / δ := div_nonneg (by linarith) hδ.le
      linarith)
  have e2 : Real.smoothTransition ((v - β) / δ) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  simp only [wt, e1, e2, sub_zero]

theorem wt_eq_zero {α β δ : ℝ} (hδ : 0 < δ) (hαβ : α ≤ β) {v : ℝ}
    (h : v ≤ α - δ ∨ β + δ ≤ v) : wt α β δ v = 0 := by
  rcases h with h | h
  · have e1 : Real.smoothTransition ((v - α) / δ + 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by
        have : (v - α) / δ ≤ -1 := by
          rw [div_le_iff₀ hδ]
          linarith
        linarith)
    have e2 : Real.smoothTransition ((v - β) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    simp only [wt, e1, e2, sub_zero]
  · have e1 : Real.smoothTransition ((v - α) / δ + 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by
        have : 0 ≤ (v - α) / δ := div_nonneg (by linarith) hδ.le
        linarith)
    have e2 : Real.smoothTransition ((v - β) / δ) = 1 :=
      Real.smoothTransition.one_of_one_le (by
        rw [le_div_iff₀ hδ]
        linarith)
    simp only [wt, e1, e2, sub_self]

theorem wt_mem_Icc {α β δ : ℝ} (hδ : 0 < δ) (hαβ : α ≤ β) (v : ℝ) :
    0 ≤ wt α β δ v ∧ wt α β δ v ≤ 1 := by
  by_cases hv : v ≤ β
  · have e2 : Real.smoothTransition ((v - β) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    simp only [wt, e2, sub_zero]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · have e1 : Real.smoothTransition ((v - α) / δ + 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by
        have : 0 ≤ (v - α) / δ := div_nonneg (by linarith) hδ.le
        linarith)
    simp only [wt, e1]
    have a := Real.smoothTransition.nonneg ((v - β) / δ)
    have b := Real.smoothTransition.le_one ((v - β) / δ)
    constructor <;> linarith

theorem wt_tsupport {α β δ : ℝ} (hδ : 0 < δ) (hαβ : α ≤ β) :
    tsupport (wt α β δ) ⊆ Set.Icc (α - δ) (β + δ) := by
  refine closure_minimal (fun v hv => ?_) isClosed_Icc
  by_contra hc
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hc
  exact (Function.mem_support.mp hv) (wt_eq_zero hδ hαβ (hc.imp le_of_lt le_of_lt))

theorem wt_integral_norm_le {α β δ : ℝ} (hδ : 0 < δ) (hαβ : α ≤ β) :
    (∫ x : ℝ, ‖wt α β δ x‖) ≤ β - α + 2 * δ := by
  have hle : ∀ x : ℝ, ‖wt α β δ x‖ ≤
      Set.indicator (Set.Icc (α - δ) (β + δ)) (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (α - δ) (β + δ)
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (wt_mem_Icc hδ hαβ x).1]
      exact (wt_mem_Icc hδ hαβ x).2
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      have h0 : wt α β δ x = 0 := wt_eq_zero hδ hαβ (hx.imp le_of_lt le_of_lt)
      rw [h0, norm_zero]
  have hint : Integrable (Set.indicator (Set.Icc (α - δ) (β + δ)) (fun _ => (1 : ℝ))) :=
    (continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator
      measurableSet_Icc
  calc (∫ x : ℝ, ‖wt α β δ x‖)
      ≤ ∫ x : ℝ, Set.indicator (Set.Icc (α - δ) (β + δ)) (fun _ => (1 : ℝ)) x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => norm_nonneg _)) hint
          (Filter.Eventually.of_forall hle)
    _ = β - α + 2 * δ := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const,
          Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        ring

theorem wt_aux_phi3_zero {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    iteratedDeriv 3 Real.smoothTransition x = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · have h : Real.smoothTransition =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [h.iteratedDeriv_eq 3, iteratedDeriv_const]
    simp
  · have h : Real.smoothTransition =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [h.iteratedDeriv_eq 3, iteratedDeriv_const]
    simp

theorem wt_aux_phi3_cont : Continuous (iteratedDeriv 3 Real.smoothTransition) :=
  ContDiff.continuous_iteratedDeriv 3 (Real.smoothTransition.contDiff (n := ⊤))
    (WithTop.coe_le_coe.mpr le_top)

theorem wt_aux_phi3_integrable : Integrable (iteratedDeriv 3 Real.smoothTransition) :=
  wt_aux_phi3_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc (fun _ hx => wt_aux_phi3_zero hx))

theorem wt_aux_iterDeriv (a c : ℝ) :
    iteratedDeriv 3 (fun v : ℝ => Real.smoothTransition (a * v + c)) =
      fun v => a ^ 3 * iteratedDeriv 3 Real.smoothTransition (a * v + c) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => Real.smoothTransition (y + c)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have h1 : ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞) (fun y : ℝ => Real.smoothTransition (y + c)) :=
    h0.of_le (WithTop.coe_le_coe.mpr le_top)
  have h2 := iteratedDeriv_comp_const_mul h1 a
  have h3 : iteratedDeriv 3 (fun y : ℝ => Real.smoothTransition (y + c)) =
      fun t => iteratedDeriv 3 Real.smoothTransition (t + c) :=
    iteratedDeriv_comp_add_const 3 Real.smoothTransition c
  rw [h3] at h2
  exact h2

theorem wt_aux_deriv3_eq (α β δ v : ℝ) :
    iteratedDeriv 3 (wt α β δ) v =
      δ⁻¹ ^ 3 * (iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * v + (1 - α / δ)) -
        iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * v + (-β / δ))) := by
  have hc : ∀ c : ℝ, ContDiff ℝ ((3 : ℕ) : WithTop ℕ∞)
      (fun x : ℝ => Real.smoothTransition (δ⁻¹ * x + c)) := by
    intro c
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.smoothTransition (δ⁻¹ * x + c)) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    exact h0.of_le (WithTop.coe_le_coe.mpr le_top)
  have hw : wt α β δ = (fun x : ℝ => Real.smoothTransition (δ⁻¹ * x + (1 - α / δ))) -
      (fun x : ℝ => Real.smoothTransition (δ⁻¹ * x + (-β / δ))) := by
    funext x
    simp only [wt, Pi.sub_apply]
    congr 2 <;> ring
  rw [hw, iteratedDeriv_sub (hc _).contDiffAt (hc _).contDiffAt, wt_aux_iterDeriv,
    wt_aux_iterDeriv]
  ring

/-- The third derivative of the plateau has mass of order δ^(-2), uniformly in α and β. -/
theorem wt_deriv3 : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ α β δ : ℝ, α ≤ β → 0 < δ →
    (∫ x : ℝ, ‖iteratedDeriv 3 (wt α β δ) x‖) ≤ C₃ / δ ^ 2 := by
  refine ⟨2 * ∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖,
    mul_nonneg zero_le_two (integral_nonneg (fun x => norm_nonneg _)), ?_⟩
  intro α β δ _ hδ
  have hGi : Integrable (fun x : ℝ => ‖iteratedDeriv 3 Real.smoothTransition x‖) :=
    wt_aux_phi3_integrable.norm
  have hshift : ∀ c : ℝ,
      (∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * x + c)‖) =
        δ * ∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖ := by
    intro c
    have h1 := MeasureTheory.Measure.integral_comp_mul_left
      (fun y : ℝ => ‖iteratedDeriv 3 Real.smoothTransition (y + c)‖) δ⁻¹
    have h2 := integral_add_right_eq_self
      (fun y : ℝ => ‖iteratedDeriv 3 Real.smoothTransition y‖) c (μ := volume)
    rw [h2, inv_inv, abs_of_pos hδ, smul_eq_mul] at h1
    exact h1
  have hshifti : ∀ c : ℝ,
      Integrable (fun x : ℝ => ‖iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * x + c)‖) := by
    intro c
    exact (hGi.comp_add_right c).comp_mul_left' (inv_ne_zero hδ.ne')
  have hpt : ∀ x : ℝ, ‖iteratedDeriv 3 (wt α β δ) x‖ ≤
      δ⁻¹ ^ 3 * (‖iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * x + (1 - α / δ))‖ +
        ‖iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * x + (-β / δ))‖) := by
    intro x
    rw [wt_aux_deriv3_eq, norm_mul, norm_pow, norm_inv, Real.norm_of_nonneg hδ.le]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  calc (∫ x : ℝ, ‖iteratedDeriv 3 (wt α β δ) x‖)
      ≤ ∫ x : ℝ, δ⁻¹ ^ 3 *
          (‖iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * x + (1 - α / δ))‖ +
            ‖iteratedDeriv 3 Real.smoothTransition (δ⁻¹ * x + (-β / δ))‖) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => norm_nonneg _))
          (((hshifti _).add (hshifti _)).const_mul _) (Filter.Eventually.of_forall hpt)
    _ = δ⁻¹ ^ 3 * (δ * (∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖) +
          δ * ∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖) := by
        rw [integral_const_mul, integral_add (hshifti _) (hshifti _), hshift, hshift]
    _ = (2 * ∫ x : ℝ, ‖iteratedDeriv 3 Real.smoothTransition x‖) / δ ^ 2 := by
        field_simp
        ring

/-! ### Region SHARP -/

theorem sh_cpow (n : ℕ) (hn : 1 ≤ n) (u : ℝ) :
    (n : ℂ) ^ ((u : ℂ) * Complex.I) =
      ((Real.cos (u * Real.log (n : ℝ)) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (u * Real.log (n : ℝ)) : ℝ) : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg n)).symm
  have harg : (Real.log (n : ℝ) : ℂ) * ((u : ℂ) * Complex.I) =
      ((u * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero hn0, hlog, harg, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  ring

theorem sh_mangoldt_finite {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (h : ℝ → ℝ) (M : ℕ)
    (hz : ∀ n : ℕ, M < n → h (Real.log (n : ℝ)) = 0) :
    GoldbachR581.mangoldtSum ψ h =
      ∑ n ∈ Finset.range (M + 1),
        (ψ (n : ZMod Q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) *
          ((h (Real.log (n : ℝ)) : ℝ) : ℂ) := by
  unfold GoldbachR581.mangoldtSum
  rw [tsum_eq_sum (s := Finset.range (M + 1))]
  intro n hn
  rw [Finset.mem_range] at hn
  rw [hz n (by omega)]
  simp

theorem sh_smooth_finite {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (g : ℝ → ℝ) (u : ℝ) (M : ℕ)
    (hz : ∀ n : ℕ, M < n → g (Real.log (n : ℝ)) = 0) :
    smoothSum ψ g u = ∑ n ∈ Finset.range (M + 1),
      ψ (n : ZMod Q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        ((n : ℂ) ^ ((u : ℂ) * Complex.I)) * ((g (Real.log (n : ℝ)) : ℝ) : ℂ) := by
  have hc : ∀ n : ℕ, M < n →
      (fun v : ℝ => g v * Real.cos (u * v)) (Real.log (n : ℝ)) = 0 := by
    intro n hn
    simp only [hz n hn, zero_mul]
  have hs : ∀ n : ℕ, M < n →
      (fun v : ℝ => g v * Real.sin (u * v)) (Real.log (n : ℝ)) = 0 := by
    intro n hn
    simp only [hz n hn, zero_mul]
  unfold smoothSum
  rw [sh_mangoldt_finite ψ (fun v : ℝ => g v * Real.cos (u * v)) M hc,
    sh_mangoldt_finite ψ (fun v : ℝ => g v * Real.sin (u * v)) M hs, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · rw [sh_cpow n hpos u]
    push_cast
    ring

theorem sh_coef_norm {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (n : ℕ) (u : ℝ) :
    ‖ψ (n : ZMod Q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((n : ℂ) ^ ((u : ℂ) * Complex.I))‖ ≤ ArithmeticFunction.vonMangoldt n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · have hre : ((u : ℂ) * Complex.I).re = 0 := by simp
    have h1 := DirichletCharacter.norm_le_one ψ (n : ZMod Q)
    have h2 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n :=
      ArithmeticFunction.vonMangoldt_nonneg
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hpos, hre, Real.rpow_zero,
      Complex.norm_real, Real.norm_of_nonneg h2, mul_one]
    calc ‖ψ (n : ZMod Q)‖ * ArithmeticFunction.vonMangoldt n
        ≤ 1 * ArithmeticFunction.vonMangoldt n := mul_le_mul_of_nonneg_right h1 h2
      _ = ArithmeticFunction.vonMangoldt n := one_mul _

theorem sh_exp_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) : Real.exp δ ≤ 1 + 2 * δ := by
  have h := Real.exp_bound_div_one_sub_of_interval hδ.le (by linarith : δ < 1)
  have h1 : (0 : ℝ) < 1 - δ := by linarith
  have h2 : 1 / (1 - δ) ≤ 1 + 2 * δ := by
    rw [div_le_iff₀ h1]
    nlinarith
  linarith

theorem sh_pointwise (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (n : ℕ) (hn : n ≤ Nat.floor ((b : ℝ) * Real.exp δ)) :
    ArithmeticFunction.vonMangoldt n *
      |(if a ≤ n ∧ n ≤ b then (1 : ℝ) else 0) -
        wt (Real.log (a : ℝ)) (Real.log (b : ℝ)) δ (Real.log (n : ℝ))| ≤
      if n ∈ Finset.Ioo (Nat.floor ((a : ℝ) * Real.exp (-δ))) a ∪
          Finset.Ioc b (Nat.floor ((b : ℝ) * Real.exp δ))
        then Real.log (3 * (b : ℝ)) else 0 := by
  have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hlogab : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log (by linarith) habR
  have hw := wt_mem_Icc hδ hlogab (Real.log (n : ℝ))
  have hL : 0 ≤ Real.log (3 * (b : ℝ)) := Real.log_nonneg (by linarith)
  by_cases hS : n ∈ Finset.Ioo (Nat.floor ((a : ℝ) * Real.exp (-δ))) a ∪
      Finset.Ioc b (Nat.floor ((b : ℝ) * Real.exp δ))
  · rw [ite_eq_left hS]
    have hvm : ArithmeticFunction.vonMangoldt n ≤ Real.log (3 * (b : ℝ)) := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simpa using hL
      · refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
        apply Real.log_le_log (by exact_mod_cast hpos)
        have h1 : (n : ℝ) ≤ ((Nat.floor ((b : ℝ) * Real.exp δ) : ℕ) : ℝ) := by
          exact_mod_cast hn
        have h2 : ((Nat.floor ((b : ℝ) * Real.exp δ) : ℕ) : ℝ) ≤ (b : ℝ) * Real.exp δ :=
          Nat.floor_le (by positivity)
        have h3 := sh_exp_le hδ hδ1
        have h4 : (b : ℝ) * Real.exp δ ≤ b * (1 + 2 * δ) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
        have h5 : (b : ℝ) * δ ≤ b * (1 / 2) := mul_le_mul_of_nonneg_left hδ1 (by linarith)
        linarith
    have habs : |(if a ≤ n ∧ n ≤ b then (1 : ℝ) else 0) -
        wt (Real.log (a : ℝ)) (Real.log (b : ℝ)) δ (Real.log (n : ℝ))| ≤ 1 := by
      rw [abs_le]
      split_ifs <;> constructor <;> linarith [hw.1, hw.2]
    calc ArithmeticFunction.vonMangoldt n *
          |(if a ≤ n ∧ n ≤ b then (1 : ℝ) else 0) -
            wt (Real.log (a : ℝ)) (Real.log (b : ℝ)) δ (Real.log (n : ℝ))|
        ≤ Real.log (3 * (b : ℝ)) * 1 := mul_le_mul hvm habs (abs_nonneg _) hL
      _ = Real.log (3 * (b : ℝ)) := mul_one _
  · rw [ite_eq_right hS]
    rw [Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ioc, not_or] at hS
    obtain ⟨hS1, hS2⟩ := hS
    have hnb : n ≤ b := by
      by_contra h
      exact hS2 ⟨by omega, hn⟩
    by_cases han : a ≤ n
    · have hanR : (a : ℝ) ≤ n := by exact_mod_cast han
      have hnbR : (n : ℝ) ≤ b := by exact_mod_cast hnb
      have h1 : wt (Real.log (a : ℝ)) (Real.log (b : ℝ)) δ (Real.log (n : ℝ)) = 1 :=
        wt_eq_one hδ (Real.log_le_log (by linarith) hanR)
          (Real.log_le_log (by linarith) hnbR)
      rw [ite_eq_left ⟨han, hnb⟩, h1]
      simp
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simp
      · have hnx : n ≤ Nat.floor ((a : ℝ) * Real.exp (-δ)) := by
          by_contra h
          exact hS1 ⟨by omega, by omega⟩
        have h0 : wt (Real.log (a : ℝ)) (Real.log (b : ℝ)) δ (Real.log (n : ℝ)) = 0 := by
          apply wt_eq_zero hδ hlogab
          left
          have h1 : (n : ℝ) ≤ (a : ℝ) * Real.exp (-δ) :=
            (Nat.le_floor_iff (by positivity)).mp hnx
          have h2 := Real.log_le_log (by exact_mod_cast hpos) h1
          rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h2
          linarith
        rw [ite_eq_right (fun h => han h.1), h0]
        simp

theorem sh_card (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (((Finset.Ioo (Nat.floor ((a : ℝ) * Real.exp (-δ))) a ∪
      Finset.Ioc b (Nat.floor ((b : ℝ) * Real.exp δ))).card : ℕ) : ℝ) ≤
      4 * δ * (b : ℝ) + 2 := by
  have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hexp := sh_exp_le hδ hδ1
  have hneg : 1 - δ ≤ Real.exp (-δ) := Real.one_sub_le_exp_neg δ
  have hneg1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hone : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le
  have hxa : Nat.floor ((a : ℝ) * Real.exp (-δ)) ≤ a :=
    Nat.floor_le_of_le (by nlinarith)
  have hbM : b ≤ Nat.floor ((b : ℝ) * Real.exp δ) := Nat.le_floor (by nlinarith)
  have hx1 : (a : ℝ) * Real.exp (-δ) <
      ((Nat.floor ((a : ℝ) * Real.exp (-δ)) : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM1 : ((Nat.floor ((b : ℝ) * Real.exp δ) : ℕ) : ℝ) ≤ (b : ℝ) * Real.exp δ :=
    Nat.floor_le (by positivity)
  have hc := Finset.card_union_le (Finset.Ioo (Nat.floor ((a : ℝ) * Real.exp (-δ))) a)
    (Finset.Ioc b (Nat.floor ((b : ℝ) * Real.exp δ)))
  rw [Nat.card_Ioo, Nat.card_Ioc] at hc
  have hc1 : (Finset.Ioo (Nat.floor ((a : ℝ) * Real.exp (-δ))) a ∪
      Finset.Ioc b (Nat.floor ((b : ℝ) * Real.exp δ))).card ≤
      (a - Nat.floor ((a : ℝ) * Real.exp (-δ))) + (Nat.floor ((b : ℝ) * Real.exp δ) - b) := by
    omega
  have hc2 : (((Finset.Ioo (Nat.floor ((a : ℝ) * Real.exp (-δ))) a ∪
      Finset.Ioc b (Nat.floor ((b : ℝ) * Real.exp δ))).card : ℕ) : ℝ) ≤
      ((a - Nat.floor ((a : ℝ) * Real.exp (-δ)) : ℕ) : ℝ) +
        ((Nat.floor ((b : ℝ) * Real.exp δ) - b : ℕ) : ℝ) := by
    exact_mod_cast hc1
  rw [Nat.cast_sub hxa, Nat.cast_sub hbM] at hc2
  have e1 : (a : ℝ) * (1 - Real.exp (-δ)) ≤ a * δ :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e2 : (b : ℝ) * Real.exp δ ≤ b * (1 + 2 * δ) :=
    mul_le_mul_of_nonneg_left hexp (by linarith)
  have e3 : (a : ℝ) * δ ≤ b * δ := mul_le_mul_of_nonneg_right habR hδ.le
  have e4 : 0 ≤ δ * (b : ℝ) := mul_nonneg hδ.le (by linarith)
  linarith

/-- Unsmoothing: the sharp sum over [a, b] differs from the smooth sum with the plateau on
[log a, log b] only by the integers of the two transition zones. -/
theorem sharp_sub_smooth {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (a b : ℕ) (ha : 3 ≤ a)
    (hab : a ≤ b) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (u : ℝ) :
    ‖sharpSum ψ a b u - smoothSum ψ (wt (Real.log (a : ℝ)) (Real.log (b : ℝ)) δ) u‖ ≤
      (4 * δ * (b : ℝ) + 2) * Real.log (3 * (b : ℝ)) := by
  have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb0 : (0 : ℝ) < b := by linarith
  have hlogab : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log (by linarith) habR
  have hone : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le
  have hbM : b ≤ Nat.floor ((b : ℝ) * Real.exp δ) := Nat.le_floor (by nlinarith)
  have hL : 0 ≤ Real.log (3 * (b : ℝ)) := Real.log_nonneg (by linarith)
  have hzero : ∀ n : ℕ, Nat.floor ((b : ℝ) * Real.exp δ) < n →
      wt (Real.log (a : ℝ)) (Real.log (b : ℝ)) δ (Real.log (n : ℝ)) = 0 := by
    intro n hn
    apply wt_eq_zero hδ hlogab
    right
    have h1 : (b : ℝ) * Real.exp δ < n := (Nat.floor_lt (by positivity)).mp hn
    have h2 := Real.log_le_log (by positivity) h1.le
    rw [Real.log_mul hb0.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    exact h2
  have hsharp : sharpSum ψ a b u =
      ∑ n ∈ Finset.range (Nat.floor ((b : ℝ) * Real.exp δ) + 1),
        ψ (n : ZMod Q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((n : ℂ) ^ ((u : ℂ) * Complex.I)) *
            (((if a ≤ n ∧ n ≤ b then (1 : ℝ) else 0 : ℝ)) : ℂ) := by
    unfold sharpSum
    rw [← Finset.sum_subset (s₁ := Finset.Icc a b)
      (s₂ := Finset.range (Nat.floor ((b : ℝ) * Real.exp δ) + 1))]
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [ite_eq_left (Finset.mem_Icc.mp hn)]
      simp
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_range]
      omega
    · intro n _ hn
      rw [Finset.mem_Icc] at hn
      rw [ite_eq_right hn]
      simp
  rw [hsharp, sh_smooth_finite ψ _ u _ hzero, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.range (Nat.floor ((b : ℝ) * Real.exp δ) + 1),
        ‖ψ (n : ZMod Q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((n : ℂ) ^ ((u : ℂ) * Complex.I)) *
              (((if a ≤ n ∧ n ≤ b then (1 : ℝ) else 0 : ℝ)) : ℂ) -
          ψ (n : ZMod Q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((n : ℂ) ^ ((u : ℂ) * Complex.I)) *
              ((wt (Real.log (a : ℝ)) (Real.log (b : ℝ)) δ (Real.log (n : ℝ)) : ℝ) : ℂ)‖
      ≤ ∑ n ∈ Finset.range (Nat.floor ((b : ℝ) * Real.exp δ) + 1),
          (if n ∈ Finset.Ioo (Nat.floor ((a : ℝ) * Real.exp (-δ))) a ∪
              Finset.Ioc b (Nat.floor ((b : ℝ) * Real.exp δ))
            then Real.log (3 * (b : ℝ)) else 0) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        rw [Finset.mem_range] at hn
        rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        refine le_trans ?_ (sh_pointwise a b ha hab δ hδ hδ1 n (by omega))
        exact mul_le_mul_of_nonneg_right (sh_coef_norm ψ n u) (abs_nonneg _)
    _ = (((Finset.range (Nat.floor ((b : ℝ) * Real.exp δ) + 1) ∩
          (Finset.Ioo (Nat.floor ((a : ℝ) * Real.exp (-δ))) a ∪
            Finset.Ioc b (Nat.floor ((b : ℝ) * Real.exp δ)))).card : ℕ) : ℝ) *
          Real.log (3 * (b : ℝ)) := by
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((Finset.Ioo (Nat.floor ((a : ℝ) * Real.exp (-δ))) a ∪
          Finset.Ioc b (Nat.floor ((b : ℝ) * Real.exp δ))).card : ℕ) : ℝ) *
          Real.log (3 * (b : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ hL
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    _ ≤ (4 * δ * (b : ℝ) + 2) * Real.log (3 * (b : ℝ)) :=
        mul_le_mul_of_nonneg_right (sh_card a b ha hab δ hδ hδ1) hL

/-! ### Region PRIME -/

/-- The twist has modulus one at positive integers. -/
theorem pr_norm_twist (n : ℕ) (hn : 0 < n) (u : ℝ) :
    ‖(n : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

/-- Termwise comparison of the prime sum and the von Mangoldt sum. -/
theorem pr_term_bound {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (u : ℝ) (n : ℕ)
    (hn : 0 < n) (hcop : n.Prime → Nat.Coprime n m) :
    ‖(if n.Prime then χ (n : ZMod m) * ((n : ℂ) ^ ((u : ℂ) * Complex.I)) *
          ((Real.log (n : ℝ) : ℝ) : ℂ) else 0) -
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((n : ℂ) ^ ((u : ℂ) * Complex.I))‖ ≤
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) := by
  by_cases hp : n.Prime
  · simp only [hp, ite_true]
    apply le_of_eq
    rw [norm_eq_zero]
    have hic : IsCoprime (n : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr (hcop hp)
    have hχ := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hic
    rw [Int.cast_natCast, Int.cast_natCast] at hχ
    rw [hχ, ArithmeticFunction.vonMangoldt_apply_prime hp]
    ring
  · simp only [hp, ite_false]
    rw [zero_sub, norm_neg, norm_mul, norm_mul, pr_norm_twist n hn u, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one _ _
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    calc ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ * ArithmeticFunction.vonMangoldt n
        ≤ 1 * ArithmeticFunction.vonMangoldt n := mul_le_mul_of_nonneg_right h1 hΛ
      _ = ArithmeticFunction.vonMangoldt n := one_mul _

/-- Passage from the character to its primitive character and from primes to von Mangoldt
weights: only proper prime powers contribute to the difference. -/
theorem theta_sub_sharp {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (a b : ℕ) (ha : 1 ≤ a)
    (hab : a ≤ b) (hcop : ∀ p ∈ Finset.Icc a b, p.Prime → Nat.Coprime p m) (u : ℝ) :
    ‖thetaSum χ a b u - sharpSum χ.primitiveCharacter a b u‖ ≤
      2 * Real.sqrt (b : ℝ) * Real.log (b : ℝ) := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_trans ha hab)
  have hdiff : thetaSum χ a b u - sharpSum χ.primitiveCharacter a b u =
      ∑ n ∈ Finset.Icc a b,
        ((if n.Prime then χ (n : ZMod m) * ((n : ℂ) ^ ((u : ℂ) * Complex.I)) *
          ((Real.log (n : ℝ) : ℝ) : ℂ) else 0) -
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((n : ℂ) ^ ((u : ℂ) * Complex.I))) := by
    unfold thetaSum sharpSum
    rw [Finset.sum_filter, Finset.sum_sub_distrib]
  rw [hdiff]
  have hsub : Finset.Icc a b ⊆ Finset.Ioc 0 b := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_Ioc]
    omega
  have hnn : ∀ n ∈ Finset.Ioc 0 b, n ∉ Finset.Icc a b →
      (0 : ℝ) ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) := by
    intro n _ _
    by_cases hp : n.Prime
    · simp [hp]
    · simp only [hp, ite_false]
      exact ArithmeticFunction.vonMangoldt_nonneg
  have hterm : ∀ n ∈ Finset.Icc a b,
      ‖(if n.Prime then χ (n : ZMod m) * ((n : ℂ) ^ ((u : ℂ) * Complex.I)) *
          ((Real.log (n : ℝ) : ℝ) : ℂ) else 0) -
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((n : ℂ) ^ ((u : ℂ) * Complex.I))‖ ≤
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) := by
    intro n hn
    have hn' := hn
    rw [Finset.mem_Icc] at hn'
    exact pr_term_bound χ u n (by omega) (hcop n hn)
  calc ‖∑ n ∈ Finset.Icc a b,
        ((if n.Prime then χ (n : ZMod m) * ((n : ℂ) ^ ((u : ℂ) * Complex.I)) *
          ((Real.log (n : ℝ) : ℝ) : ℂ) else 0) -
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((n : ℂ) ^ ((u : ℂ) * Complex.I)))‖
      ≤ ∑ n ∈ Finset.Icc a b, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) :=
        norm_sum_le_of_le _ hterm
    _ ≤ ∑ n ∈ Finset.Ioc 0 b, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    _ = Chebyshev.psi (b : ℝ) - Chebyshev.theta (b : ℝ) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        by_cases hp : Nat.Prime n
        · simp [hp]
        · simp [hp]
    _ ≤ 2 * Real.sqrt (b : ℝ) * Real.log (b : ℝ) := Chebyshev.psi_sub_theta_le hb1

/-- The logarithm of an integer at least three is at least one. -/
theorem pr_one_le_log (n : ℕ) (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) (he.trans h3)

/-- A nonzero real times its reciprocal, as complex numbers. -/
theorem pr_log_mul_inv (x : ℝ) (hx : x ≠ 0) : ((x : ℝ) : ℂ) * ((1 / x : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, mul_one_div_cancel hx, Complex.ofReal_one]

/-- The algebra of one step of the summation by parts. -/
theorem pr_alg (G F c l w w' : ℂ) (hl : l * w' = 1) :
    (G + c) - (F + c * l) * w' = (G - F * w) + F * (w - w') := by
  linear_combination (-c) * hl

/-- Summation by parts, inductive form: the unweighted sum minus the weighted sum times the
last weight is controlled by the total variation of the weight. -/
theorem pr_abel_step (c : ℕ → ℂ) (a : ℕ) (ha : 3 ≤ a) (B : ℝ) (b : ℕ) (hab : a ≤ b)
    (hB : ∀ x : ℕ, a ≤ x → x ≤ b →
      ‖∑ n ∈ Finset.Icc a x, c n * ((Real.log (n : ℝ) : ℝ) : ℂ)‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc a b, c n -
        (∑ n ∈ Finset.Icc a b, c n * ((Real.log (n : ℝ) : ℝ) : ℂ)) *
          ((1 / Real.log (b : ℝ) : ℝ) : ℂ)‖ ≤
      B * (1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hl := pr_one_le_log a ha
    have h0 : Real.log (a : ℝ) ≠ 0 := by linarith
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton, mul_assoc,
      pr_log_mul_inv _ h0, mul_one, sub_self, sub_self, mul_zero, norm_zero]
  | succ b hab ih =>
    have ihb := ih (fun x hx hxb => hB x hx (by omega))
    have hF := hB b hab (by omega)
    have hlb := pr_one_le_log b (by omega)
    have hlb' := pr_one_le_log (b + 1) (by omega)
    have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hbb : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ b + 1)
    have hmono : 1 / Real.log ((b + 1 : ℕ) : ℝ) ≤ 1 / Real.log (b : ℝ) :=
      one_div_le_one_div_of_le (by linarith) (Real.log_le_log hb0 hbb)
    have hlw : ((Real.log ((b + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        ((1 / Real.log ((b + 1 : ℕ) : ℝ) : ℝ) : ℂ) = 1 :=
      pr_log_mul_inv _ (by linarith)
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      pr_alg _ _ _ _ ((1 / Real.log (b : ℝ) : ℝ) : ℂ) _ hlw, ← Complex.ofReal_sub]
    calc ‖(∑ n ∈ Finset.Icc a b, c n -
            (∑ n ∈ Finset.Icc a b, c n * ((Real.log (n : ℝ) : ℝ) : ℂ)) *
              ((1 / Real.log (b : ℝ) : ℝ) : ℂ)) +
          (∑ n ∈ Finset.Icc a b, c n * ((Real.log (n : ℝ) : ℝ) : ℂ)) *
            ((1 / Real.log (b : ℝ) - 1 / Real.log ((b + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖
        ≤ ‖∑ n ∈ Finset.Icc a b, c n -
            (∑ n ∈ Finset.Icc a b, c n * ((Real.log (n : ℝ) : ℝ) : ℂ)) *
              ((1 / Real.log (b : ℝ) : ℝ) : ℂ)‖ +
          ‖(∑ n ∈ Finset.Icc a b, c n * ((Real.log (n : ℝ) : ℝ) : ℂ)) *
            ((1 / Real.log (b : ℝ) - 1 / Real.log ((b + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ B * (1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ)) +
          B * (1 / Real.log (b : ℝ) - 1 / Real.log ((b + 1 : ℕ) : ℝ)) := by
          refine add_le_add ihb ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_right hF (by linarith)
      _ = B * (1 / Real.log (a : ℝ) - 1 / Real.log ((b + 1 : ℕ) : ℝ)) := by ring

/-- Summation by parts with the decreasing weight 1 / log n. -/
theorem abel_log (c : ℕ → ℂ) (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (B : ℝ)
    (hB : ∀ x : ℕ, a ≤ x → x ≤ b →
      ‖∑ n ∈ Finset.Icc a x, c n * ((Real.log (n : ℝ) : ℝ) : ℂ)‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc a b, c n‖ ≤ B := by
  have h := pr_abel_step c a ha B b hab hB
  have hF := hB b hab le_rfl
  have hla := pr_one_le_log a ha
  have hlb := pr_one_le_log b (by omega)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hF
  have hwb : 0 ≤ 1 / Real.log (b : ℝ) := div_nonneg zero_le_one (by linarith)
  have hwa : 1 / Real.log (a : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hla
  have hsplit : ∑ n ∈ Finset.Icc a b, c n =
      (∑ n ∈ Finset.Icc a b, c n -
        (∑ n ∈ Finset.Icc a b, c n * ((Real.log (n : ℝ) : ℝ) : ℂ)) *
          ((1 / Real.log (b : ℝ) : ℝ) : ℂ)) +
      (∑ n ∈ Finset.Icc a b, c n * ((Real.log (n : ℝ) : ℝ) : ℂ)) *
        ((1 / Real.log (b : ℝ) : ℝ) : ℂ) := by ring
  have hlast : ‖(∑ n ∈ Finset.Icc a b, c n * ((Real.log (n : ℝ) : ℝ) : ℂ)) *
      ((1 / Real.log (b : ℝ) : ℝ) : ℂ)‖ ≤ B * (1 / Real.log (b : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwb]
    exact mul_le_mul_of_nonneg_right hF hwb
  rw [hsplit]
  calc ‖(∑ n ∈ Finset.Icc a b, c n -
          (∑ n ∈ Finset.Icc a b, c n * ((Real.log (n : ℝ) : ℝ) : ℂ)) *
            ((1 / Real.log (b : ℝ) : ℝ) : ℂ)) +
        (∑ n ∈ Finset.Icc a b, c n * ((Real.log (n : ℝ) : ℝ) : ℂ)) *
          ((1 / Real.log (b : ℝ) : ℝ) : ℂ)‖
      ≤ B * (1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ)) + B * (1 / Real.log (b : ℝ)) :=
        (norm_add_le _ _).trans (add_le_add h hlast)
    _ = B * (1 / Real.log (a : ℝ)) := by ring
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left hwa hB0
    _ = B := mul_one B

/-- Removal of the logarithmic weight from the prime sum. -/
theorem prime_sum_le_of_theta {m : ℕ} (χ : DirichletCharacter ℂ m) (a b : ℕ) (ha : 3 ≤ a)
    (hab : a ≤ b) (u B : ℝ) (hB : ∀ x : ℕ, a ≤ x → x ≤ b → ‖thetaSum χ a x u‖ ≤ B) :
    ‖∑ p ∈ (Finset.Icc a b).filter Nat.Prime,
      (χ ((p : ℕ) : ZMod m) : ℂ) * ((p : ℂ) ^ ((u : ℂ) * Complex.I))‖ ≤ B := by
  have hth : ∀ x : ℕ, ∑ n ∈ Finset.Icc a x,
      (if n.Prime then χ (n : ZMod m) * ((n : ℂ) ^ ((u : ℂ) * Complex.I)) else 0) *
        ((Real.log (n : ℝ) : ℝ) : ℂ) = thetaSum χ a x u := by
    intro x
    unfold thetaSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases hp : n.Prime
    · simp only [hp, ite_true]
    · simp only [hp, ite_false, zero_mul]
  have h := abel_log
    (fun n => if n.Prime then χ (n : ZMod m) * ((n : ℂ) ^ ((u : ℂ) * Complex.I)) else 0)
    a b ha hab B (fun x hx hxb => by rw [hth x]; exact hB x hx hxb)
  rw [Finset.sum_filter]
  exact h

/-! ### Region NUM -/

/-- Eventual domination of a power by the exponential. -/
theorem num_ev (C s : ℝ) : ∀ᶠ y : ℝ in Filter.atTop, C * y ^ s ≤ Real.exp y := by
  have h := (tendsto_exp_div_rpow_atTop s).eventually_ge_atTop C
  filter_upwards [h, Filter.eventually_gt_atTop (0 : ℝ)] with y hy hy0
  have hp : 0 < y ^ s := Real.rpow_pos_of_pos hy0 s
  exact (le_div_iff₀ hp).mp hy

/-- The final polynomial inequality in abstract variables. -/
theorem num_final (L E S Z M : ℝ) (hL : 1 ≤ L) (hE : 1 ≤ E) (hM : 0 ≤ M) (hLZ : L ≤ Z)
    (h192 : 192 * L ≤ E) (hS : (32 + 2400 * M) * Z * E ^ 5 ≤ S) :
    6 * S * L + 16 * (S ^ 2 / E ^ 2) * L + 4 * L + 4 + 1200 * M * E ^ 4 * S * Z ≤ S ^ 2 / E := by
  have hE0 : 0 < E := by linarith
  have hZ1 : 1 ≤ Z := le_trans hL hLZ
  have hE5 : 1 ≤ E ^ 5 := one_le_pow₀ hE
  have hE4 : 1 ≤ E ^ 4 := one_le_pow₀ hE
  have hZE : 1 ≤ Z * E ^ 5 := by nlinarith
  have hS1 : 1 ≤ S := by
    have h1 : 32 * (Z * E ^ 5) ≤ (32 + 2400 * M) * Z * E ^ 5 := by
      have : 0 ≤ M * (Z * E ^ 5) := by positivity
      nlinarith
    linarith
  have hS0 : 0 < S := by linarith
  obtain ⟨P, hP⟩ : ∃ P, P = S * Z * E ^ 6 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hMP : 0 ≤ M * P := mul_nonneg hM hP0
  have t1 : 16 * S ^ 2 * L ≤ S ^ 2 * E / 12 := by
    nlinarith [mul_le_mul_of_nonneg_left h192 (sq_nonneg S)]
  have t2 : 32 * P + 2400 * (M * P) ≤ S ^ 2 * E := by
    have h1 : S * ((32 + 2400 * M) * Z * E ^ 5) ≤ S * S := mul_le_mul_of_nonneg_left hS hS0.le
    have h2 : S * ((32 + 2400 * M) * Z * E ^ 5) * E ≤ S * S * E :=
      mul_le_mul_of_nonneg_right h1 hE0.le
    have h3 : S * ((32 + 2400 * M) * Z * E ^ 5) * E = 32 * P + 2400 * (M * P) := by
      rw [hP]; ring
    have h4 : S * S * E = S ^ 2 * E := by ring
    linarith
  have hE26 : E ^ 2 ≤ E ^ 6 := pow_le_pow_right₀ hE (by norm_num)
  have hE20 : 0 ≤ E ^ 2 := by positivity
  have t3 : S * L * E ^ 2 ≤ P := by
    rw [hP]
    have h1 : S * L ≤ S * Z := mul_le_mul_of_nonneg_left hLZ hS0.le
    exact mul_le_mul h1 hE26 hE20 (by positivity)
  have t4 : L * E ^ 2 ≤ P := by
    have h1 : L * E ^ 2 ≤ S * (L * E ^ 2) := by
      have : 0 ≤ L * E ^ 2 := by positivity
      nlinarith
    have h2 : S * (L * E ^ 2) = S * L * E ^ 2 := by ring
    linarith
  have t5 : E ^ 2 ≤ L * E ^ 2 := by nlinarith
  have hmain : (6 * S * L + 16 * (S ^ 2 / E ^ 2) * L + 4 * L + 4 + 1200 * M * E ^ 4 * S * Z) * E ^ 2
      ≤ S ^ 2 * E := by
    have h1 : (6 * S * L + 16 * (S ^ 2 / E ^ 2) * L + 4 * L + 4 + 1200 * M * E ^ 4 * S * Z) * E ^ 2
        = 6 * (S * L * E ^ 2) + 16 * S ^ 2 * L + 4 * (L * E ^ 2) + 4 * E ^ 2 + 1200 * (M * P) := by
      have h0 : S ^ 2 / E ^ 2 * E ^ 2 = S ^ 2 := div_mul_cancel₀ _ (by positivity)
      rw [hP]
      linear_combination 16 * L * h0
    rw [h1]
    linarith
  have h5 : S ^ 2 / E = S ^ 2 * E / E ^ 2 := by field_simp
  rw [h5, le_div_iff₀ (by positivity)]
  exact hmain

/-- The fifth conclusion, with all largeness as explicit hypotheses. -/
theorem num_five (A₀ C₀ C₃ : ℝ) (hA0 : 0 < A₀) (hC0 : 0 < C₀) (hC3 : 0 ≤ C₃) (N : ℕ)
    (L E d G Ei : ℝ) (hLdef : L = Real.log (N : ℝ)) (hL : 5 ≤ L) (hE : 1 ≤ E)
    (h192 : 192 * L ≤ E) (hd : d = (E ^ 2)⁻¹) (hEi : Ei = E⁻¹) (hG8 : 8 ≤ G)
    (hGE : (E ^ 6) ^ 2 ≤ G)
    (hK : (32 + 2400 * ((2 + C₃) * (C₀ + 12))) * L ^ (A₀ + 1) ≤ E)
    (κ Q : ℕ) (Pp u x : ℝ) (hκ : (κ : ℝ) ≤ L ^ A₀) (hQ1 : 1 ≤ Q) (hQN : Q ≤ N ^ κ)
    (hPp : G ≤ Pp) (hPpN : Pp ≤ (N : ℝ)) (hu : |u| ≤ (N : ℝ) ^ C₀) (hx : Pp < x)
    (hx2 : x ≤ 2 * Pp) :
    2 * Real.sqrt x * Real.log x + (4 * d * x + 2) * Real.log (3 * x) + 4 +
      600 * ((2 + C₃ / d ^ 2) * Real.exp ((Real.log x + d) / 2)) *
        (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6) ≤ Pp * Ei := by
  have hL0 : 0 < L := by linarith
  have hE0 : 0 < E := by linarith
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    by_contra hcon
    have h1 : Real.log (N : ℝ) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg N) (not_lt.mp hcon)
    linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hPp0 : 0 < Pp := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨S, hSdef⟩ : ∃ S, S = Real.sqrt Pp := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hSdef]; exact Real.sqrt_pos.mpr hPp0
  have hS2 : S ^ 2 = Pp := by rw [hSdef]; exact Real.sq_sqrt hPp0.le
  have hE6 : 0 < E ^ 6 := by positivity
  have hES : E ^ 6 ≤ S := by
    rw [hSdef]
    exact (Real.le_sqrt' hE6).mpr (le_trans hGE hPp)
  have hlog2 : Real.log 2 ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog6 : Real.log 6 ≤ 5 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have hlx : Real.log x ≤ 2 * L := by
    have h1 : Real.log x ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hx0 (by linarith)
    rw [Real.log_mul (by norm_num) hN0.ne', ← hLdef] at h1
    linarith
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hl3 : Real.log (3 * x) ≤ 2 * L := by
    have h1 : Real.log (3 * x) ≤ Real.log (6 * (N : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hN0.ne', ← hLdef] at h1
    linarith
  have hl30 : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have hsx : Real.sqrt x ≤ 3 / 2 * S := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · have h1 : (3 / 2 * S) ^ 2 = 9 / 4 * Pp := by rw [← hS2]; ring
      rw [h1]
      linarith
  have hsx0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hE2 : (2 : ℝ) ≤ E ^ 2 := by
    have h1 : (2 : ℝ) * 1 ≤ E * E := mul_le_mul (by linarith) hE (by norm_num) hE0.le
    have h2 : E ^ 2 = E * E := sq E
    linarith
  have hd0 : 0 < d := by rw [hd]; positivity
  have hdle : d ≤ 1 / 2 := by
    rw [hd, show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hE2
  have hexpd : Real.exp d ≤ 2 := by
    have h1 := Real.add_one_le_exp (-d)
    have h2 : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos d
    have h4 : (-d + 1) * Real.exp d ≤ Real.exp (-d) * Real.exp d :=
      mul_le_mul_of_nonneg_right h1 h3.le
    have h5 : 0 ≤ (1 / 2 - d) * Real.exp d := mul_nonneg (sub_nonneg.mpr hdle) h3.le
    have h6 : (-d + 1) * Real.exp d = 1 / 2 * Real.exp d + (1 / 2 - d) * Real.exp d := by ring
    linarith
  obtain ⟨ex, hexdef⟩ : ∃ ex, ex = Real.exp ((Real.log x + d) / 2) := ⟨_, rfl⟩
  have hex0 : 0 < ex := by rw [hexdef]; exact Real.exp_pos _
  have hex2 : ex ^ 2 = x * Real.exp d := by
    rw [hexdef, sq, ← Real.exp_add,
      show (Real.log x + d) / 2 + (Real.log x + d) / 2 = Real.log x + d by ring,
      Real.exp_add, Real.exp_log hx0]
  have hexS : ex ≤ 2 * S := by
    have h1 : ex ^ 2 ≤ (2 * S) ^ 2 := by
      rw [hex2]
      have h2 : x * Real.exp d ≤ (2 * Pp) * 2 :=
        mul_le_mul hx2 hexpd (Real.exp_pos d).le (by linarith)
      have h3 : (2 * S) ^ 2 = 4 * Pp := by rw [← hS2]; ring
      rw [h3]
      linarith
    exact (pow_le_pow_iff_left₀ hex0.le (by positivity) two_ne_zero).mp h1
  have hE4 : 1 ≤ E ^ 4 := one_le_pow₀ hE
  have hc : 2 + C₃ / d ^ 2 ≤ (2 + C₃) * E ^ 4 := by
    have h1 : C₃ / d ^ 2 = C₃ * E ^ 4 := by
      rw [hd, inv_pow, div_inv_eq_mul]; ring
    rw [h1]
    linarith
  have hc0 : 0 ≤ 2 + C₃ / d ^ 2 := by positivity
  have hQ1r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by linarith
  have hZdef : L ^ (A₀ + 1) = L ^ A₀ * L := by rw [Real.rpow_add hL0, Real.rpow_one]
  have hlQ : Real.log (Q : ℝ) ≤ L ^ (A₀ + 1) := by
    have h1 : (Q : ℝ) ≤ (N : ℝ) ^ κ := by exact_mod_cast hQN
    have h2 : Real.log (Q : ℝ) ≤ Real.log ((N : ℝ) ^ κ) := Real.log_le_log hQ0 h1
    rw [Real.log_pow, ← hLdef] at h2
    have h3 : (κ : ℝ) * L ≤ L ^ A₀ * L := mul_le_mul_of_nonneg_right hκ hL0.le
    linarith
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hlu : Real.log (2 * |u| + 4) ≤ 5 + C₀ * L := by
    have hNC : 1 ≤ (N : ℝ) ^ C₀ := Real.one_le_rpow hN1.le hC0.le
    have h1 : Real.log (2 * |u| + 4) ≤ Real.log (6 * (N : ℝ) ^ C₀) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN0, ← hLdef] at h1
    linarith
  have hZL : L ≤ L ^ (A₀ + 1) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
      (by linarith : (1 : ℝ) ≤ A₀ + 1)
    rwa [Real.rpow_one] at h1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = L ^ (A₀ + 1) := ⟨_, rfl⟩
  rw [← hZ] at hlQ hZL hK
  obtain ⟨T, hT⟩ : ∃ T, T = Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6 := ⟨_, rfl⟩
  have hTle : T ≤ (C₀ + 12) * Z := by
    rw [hT, Real.log_mul hQ0.ne' (by positivity)]
    have h5 : C₀ * L ≤ C₀ * Z := mul_le_mul_of_nonneg_left hZL hC0.le
    linarith
  have hT0 : 0 ≤ T := by
    have h1 : 0 ≤ Real.log ((Q : ℝ) * (2 * |u| + 4)) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hQ1r (by linarith))
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = (2 + C₃) * (C₀ + 12) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  rw [← hM] at hK
  have hSK : (32 + 2400 * M) * Z * E ^ 5 ≤ S := by
    have h1 : (32 + 2400 * M) * Z * E ^ 5 ≤ E * E ^ 5 :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    have h2 : E * E ^ 5 = E ^ 6 := by ring
    linarith
  have hfin := num_final L E S Z M (by linarith) hE hM0 hZL h192 hSK
  have A1 : 2 * Real.sqrt x * Real.log x ≤ 6 * S * L := by
    have h1 : Real.sqrt x * Real.log x ≤ (3 / 2 * S) * (2 * L) :=
      mul_le_mul hsx hlx hlx0 (by positivity)
    linarith
  have hdP : d * Pp = S ^ 2 / E ^ 2 := by
    rw [hd, hS2, div_eq_mul_inv, mul_comm]
  have A2 : (4 * d * x + 2) * Real.log (3 * x) ≤ 16 * (S ^ 2 / E ^ 2) * L + 4 * L := by
    have h1 : 4 * d * x + 2 ≤ 8 * (d * Pp) + 2 := by
      have h0 : d * x ≤ d * (2 * Pp) := mul_le_mul_of_nonneg_left hx2 hd0.le
      linarith
    have h2 : (4 * d * x + 2) * Real.log (3 * x) ≤ (8 * (d * Pp) + 2) * (2 * L) :=
      mul_le_mul h1 hl3 hl30 (by positivity)
    rw [hdP] at h2
    linarith
  have A3 : 600 * ((2 + C₃ / d ^ 2) * ex) * T ≤ 1200 * M * E ^ 4 * S * Z := by
    have h1 : (2 + C₃ / d ^ 2) * ex ≤ ((2 + C₃) * E ^ 4) * (2 * S) :=
      mul_le_mul hc hexS hex0.le (by positivity)
    have h2 : ((2 + C₃ / d ^ 2) * ex) * T ≤ (((2 + C₃) * E ^ 4) * (2 * S)) * ((C₀ + 12) * Z) :=
      mul_le_mul h1 hTle hT0 (by positivity)
    have h3 : 1200 * M * E ^ 4 * S * Z
        = 600 * ((((2 + C₃) * E ^ 4) * (2 * S)) * ((C₀ + 12) * Z)) := by
      rw [hM]; ring
    rw [h3]
    linarith
  have hR : Pp * Ei = S ^ 2 / E := by rw [hEi, hS2, div_eq_mul_inv]
  rw [hR, ← hexdef, ← hT]
  linarith

/-- All conclusions for one N, given the largeness of y = L^(1/30). -/
theorem num_main (As A₀ C₀ C₃ : ℝ) (hA0 : 0 < A₀) (hC0 : 0 < C₀) (hC3 : 0 ≤ C₃)
    (N : ℕ) (L y : ℝ) (hLdef : L = Real.log (N : ℝ)) (hy : y = L ^ ((1 : ℝ) / 30))
    (h2 : 2 ≤ y) (h192 : 192 * y ^ (30 : ℝ) ≤ Real.exp y)
    (hK : (32 + 2400 * ((2 + C₃) * (C₀ + 12))) * y ^ (30 * (A₀ + 1)) ≤ Real.exp y)
    (hAsy : 1 * y ^ (30 * As) ≤ Real.exp y) :
    1 ≤ L ∧
      8 ≤ Real.exp (L ^ ((4 : ℝ) / 5)) ∧
      L ^ As < Real.exp (L ^ ((4 : ℝ) / 5)) ∧
      Real.exp (-(2 * y)) ≤ 1 / 2 ∧
      ∀ (κ Q : ℕ) (Pp u x : ℝ), (κ : ℝ) ≤ L ^ A₀ → 1 ≤ Q → Q ≤ N ^ κ →
        Real.exp (L ^ ((4 : ℝ) / 5)) ≤ Pp → Pp ≤ (N : ℝ) →
        |u| ≤ (N : ℝ) ^ C₀ → Pp < x → x ≤ 2 * Pp →
        2 * Real.sqrt x * Real.log x +
          (4 * Real.exp (-(2 * y)) * x + 2) *
            Real.log (3 * x) + 4 +
          600 * ((2 + C₃ / (Real.exp (-(2 * y))) ^ 2) *
            Real.exp ((Real.log x +
              Real.exp (-(2 * y))) / 2)) *
            (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6) ≤
          Pp * Real.exp (-y) := by
  have hLnn : 0 ≤ L := by rw [hLdef]; exact Real.log_natCast_nonneg N
  have e30 : y ^ (30 : ℝ) = L := by
    rw [hy, ← Real.rpow_mul hLnn]; norm_num
  have eA : y ^ (30 * (A₀ + 1)) = L ^ (A₀ + 1) := by
    rw [hy, ← Real.rpow_mul hLnn]; congr 1; ring
  have eAs : y ^ (30 * As) = L ^ As := by
    rw [hy, ← Real.rpow_mul hLnn]; congr 1; ring
  have e24 : L ^ ((4 : ℝ) / 5) = y ^ (24 : ℕ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hLnn]; congr 1; norm_num
  have e30n : L = y ^ (30 : ℕ) := by
    rw [← e30, ← Real.rpow_natCast]; norm_num
  have hy23 : (12 : ℝ) ≤ y ^ 23 := by
    calc (12 : ℝ) ≤ 2 ^ 23 := by norm_num
      _ ≤ y ^ 23 := pow_le_pow_left₀ (by norm_num) h2 23
  have hy24 : 12 * y ≤ y ^ 24 := by
    have h1 : y ^ 24 = y ^ 23 * y := by ring
    nlinarith
  have hL5 : 5 ≤ L := by
    rw [e30n]
    calc (5 : ℝ) ≤ 2 ^ 30 := by norm_num
      _ ≤ y ^ 30 := pow_le_pow_left₀ (by norm_num) h2 30
  rw [e30] at h192
  rw [eA] at hK
  rw [eAs] at hAsy
  have c2 : 8 ≤ Real.exp (L ^ ((4 : ℝ) / 5)) := by
    rw [e24]
    have h1 := Real.add_one_le_exp (y ^ 24)
    linarith
  have hd : Real.exp (-(2 * y)) = ((Real.exp y) ^ 2)⁻¹ := by
    rw [Real.exp_neg, two_mul, Real.exp_add, sq]
  have hGE : ((Real.exp y) ^ 6) ^ 2 ≤ Real.exp (L ^ ((4 : ℝ) / 5)) := by
    rw [e24, ← pow_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  refine ⟨by linarith, c2, ?_, ?_, ?_⟩
  · rw [e24]
    calc L ^ As ≤ Real.exp y := by linarith
      _ < Real.exp (y ^ 24) := Real.exp_lt_exp.mpr (by linarith)
  · have h1 := Real.add_one_le_exp (2 * y)
    rw [Real.exp_neg, show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  · intro κ Q Pp u x hκ hQ1 hQN hPp hPpN hu hx hx2
    exact num_five A₀ C₀ C₃ hA0 hC0 hC3 N L (Real.exp y) (Real.exp (-(2 * y)))
      (Real.exp (L ^ ((4 : ℝ) / 5))) (Real.exp (-y)) hLdef hL5 (Real.one_le_exp (by linarith))
      h192 hd (Real.exp_neg y) c2 hGE hK κ Q Pp u x hκ hQ1 hQN hPp hPpN hu hx hx2

/-- All the largeness in N that the assembly uses.  Here L = log N and the transition width is
δ = exp (-(2 * L^(1/30))). -/
theorem numeric (As A₀ C₀ C₃ : ℝ) (hAs : 1 ≤ As) (hA0 : 0 < A₀) (hC0 : 0 < C₀) (hC3 : 0 ≤ C₃) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      1 ≤ Real.log (N : ℝ) ∧
      8 ≤ Real.exp ((Real.log (N : ℝ)) ^ ((4 : ℝ) / 5)) ∧
      (Real.log (N : ℝ)) ^ As < Real.exp ((Real.log (N : ℝ)) ^ ((4 : ℝ) / 5)) ∧
      Real.exp (-(2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 30))) ≤ 1 / 2 ∧
      ∀ (κ Q : ℕ) (Pp u x : ℝ), (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ → 1 ≤ Q → Q ≤ N ^ κ →
        Real.exp ((Real.log (N : ℝ)) ^ ((4 : ℝ) / 5)) ≤ Pp → Pp ≤ (N : ℝ) →
        |u| ≤ (N : ℝ) ^ C₀ → Pp < x → x ≤ 2 * Pp →
        2 * Real.sqrt x * Real.log x +
          (4 * Real.exp (-(2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 30))) * x + 2) *
            Real.log (3 * x) + 4 +
          600 * ((2 + C₃ / (Real.exp (-(2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 30)))) ^ 2) *
            Real.exp ((Real.log x +
              Real.exp (-(2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 30)))) / 2)) *
            (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6) ≤
          Pp * Real.exp (-(Real.log (N : ℝ)) ^ ((1 : ℝ) / 30)) := by
  have _hAs1 : 1 ≤ As := hAs
  have hK := num_ev (32 + 2400 * ((2 + C₃) * (C₀ + 12))) (30 * (A₀ + 1))
  have h192 := num_ev 192 30
  have hAsy := num_ev 1 (30 * As)
  have htend : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ ((1 : ℝ) / 30))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev := htend.eventually
    ((hK.and (h192.and hAsy)).and (Filter.eventually_ge_atTop (2 : ℝ)))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 3 N₁, le_max_left _ _, ?_⟩
  intro N hN
  obtain ⟨⟨hK1, h1921, hAs1⟩, h21⟩ := hN₁ N (le_trans (le_max_right _ _) hN)
  exact num_main As A₀ C₀ C₃ hA0 hC0 hC3 N _ _ rfl rfl h21 h1921 hK1 hAs1

/-! ### Region MAIN -/

/-- Bound for the smooth twisted sum of a primitive character of conductor larger than one. -/
theorem smooth_bound {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (hψ : ψ.IsPrimitive)
    (hQ : Q ≠ 1)
    (hRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2)
    (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hsupp : tsupport g ⊆ Set.Icc a b) (u : ℝ) :
    ‖smoothSum ψ g u‖ ≤ 2 * (∫ x : ℝ, ‖g x‖) +
      600 * (((∫ x : ℝ, ‖g x‖) + ∫ x : ℝ, ‖iteratedDeriv 3 g x‖) * Real.exp (b / 2)) *
        (Real.log ((Q : ℝ) * (2 * |u| + 4)) + 6) := by
  have h1 := ef_bound ψ hψ hQ g hg a b ha hab hsupp u
  have hI0 : 0 ≤ ∫ x : ℝ, ‖g x‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hI3 : 0 ≤ ∫ x : ℝ, ‖iteratedDeriv 3 g x‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hF : ∀ γ : ℝ,
      ‖(fun w : ℂ => GoldbachR581.laplaceTransform g (w + (u : ℂ) * Complex.I))
        ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ ≤
      (((∫ x : ℝ, ‖g x‖) + ∫ x : ℝ, ‖iteratedDeriv 3 g x‖) * Real.exp (b / 2)) /
        (1 + |γ + u| ^ 3) := by
    intro γ
    have h := GoldbachR581.laplaceTransform_contour_bound hg hsupp 3
      ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I + (u : ℂ) * Complex.I)
    have hre : ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I + (u : ℂ) * Complex.I).re = 1 / 2 := by
      simp
    have him : ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I + (u : ℂ) * Complex.I).im = γ + u := by
      simp
    rw [hre, him, max_eq_right (by linarith)] at h
    have hpos : (0 : ℝ) < 1 + |γ + u| ^ 3 := by positivity
    have hb : (1 / 2 : ℝ) * b = b / 2 := by ring
    rw [hb] at h
    rw [le_div_iff₀ hpos]
    linarith [h]
  have h2 := crit_bound ψ hψ hRH
    (fun w : ℂ => GoldbachR581.laplaceTransform g (w + (u : ℂ) * Complex.I))
    (((∫ x : ℝ, ‖g x‖) + ∫ x : ℝ, ‖iteratedDeriv 3 g x‖) * Real.exp (b / 2)) u
    (by positivity) hF
  linarith

/-- The logarithmically weighted prime sum over one interval [a, x] inside a dyadic block. -/
theorem theta_bound_core (C₃ : ℝ)
    (hD3 : ∀ α β δ : ℝ, α ≤ β → 0 < δ →
      (∫ x : ℝ, ‖iteratedDeriv 3 (wt α β δ) x‖) ≤ C₃ / δ ^ 2)
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (hcond : χ.conductor ≠ 1)
    (a x : ℕ) (ha : 8 ≤ a) (hax : a ≤ x) (hx2 : (x : ℝ) ≤ 2 * (a : ℝ))
    (hcop : ∀ p ∈ Finset.Icc a x, p.Prime → Nat.Coprime p m)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (u : ℝ) :
    ‖thetaSum χ a x u‖ ≤
      2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) +
        (4 * δ * (x : ℝ) + 2) * Real.log (3 * (x : ℝ)) + 4 +
        600 * ((2 + C₃ / δ ^ 2) * Real.exp ((Real.log (x : ℝ) + δ) / 2)) *
          (Real.log ((χ.conductor : ℝ) * (2 * |u| + 4)) + 6) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hRH : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ.primitiveCharacter s = 0 → s.re = 1 / 2 :=
    fun s h1 h2 h3 => LFunction_eq_zero_re χ.conductor χ.primitiveCharacter s h1 h2 h3
  have ha3 : 3 ≤ a := by omega
  have ha1 : 1 ≤ a := by omega
  have haR : (8 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have haxR : (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast hax
  have hloga : (3 / 2 : ℝ) ≤ Real.log (a : ℝ) := by
    have h8 : Real.log 8 ≤ Real.log (a : ℝ) := Real.log_le_log (by norm_num) haR
    have h82 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have hlogax : Real.log (a : ℝ) ≤ Real.log (x : ℝ) := Real.log_le_log (by linarith) haxR
  have hlogx2 : Real.log (x : ℝ) ≤ Real.log (a : ℝ) + Real.log 2 := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < (x : ℝ)) hx2
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    linarith
  have t1 := theta_sub_sharp χ a x ha1 hax hcop u
  have t2 := sharp_sub_smooth χ.primitiveCharacter a x ha3 hax δ hδ hδ1 u
  have t3 := smooth_bound χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hcond hRH
    (wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) (wt_contDiff _ _ _)
    (Real.log (a : ℝ) - δ) (Real.log (x : ℝ) + δ) (by linarith) (by linarith)
    (wt_tsupport hδ hlogax) u
  have hI0 := wt_integral_norm_le (α := Real.log (a : ℝ)) (β := Real.log (x : ℝ)) hδ hlogax
  have hI3 := hD3 (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ hlogax hδ
  have hI0' : (∫ v : ℝ, ‖wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ v‖) ≤ 2 := by
    have := Real.log_two_lt_d9
    linarith
  have hQ1 : (1 : ℝ) ≤ (χ.conductor : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hLg : 0 ≤ Real.log ((χ.conductor : ℝ) * (2 * |u| + 4)) + 6 := by
    have h4 : (1 : ℝ) ≤ 2 * |u| + 4 := by linarith [abs_nonneg u]
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQ1 h4)
    linarith
  have hE : 0 ≤ Real.exp ((Real.log (x : ℝ) + δ) / 2) := Real.exp_nonneg _
  have hJ : ((∫ v : ℝ, ‖wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ v‖) +
      ∫ v : ℝ, ‖iteratedDeriv 3 (wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) v‖) *
        Real.exp ((Real.log (x : ℝ) + δ) / 2) ≤
      (2 + C₃ / δ ^ 2) * Real.exp ((Real.log (x : ℝ) + δ) / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hE
  have hmono := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJ (by norm_num : (0 : ℝ) ≤ 600)) hLg
  have htri : ‖thetaSum χ a x u‖ ≤
      ‖thetaSum χ a x u - sharpSum χ.primitiveCharacter a x u‖ +
      ‖sharpSum χ.primitiveCharacter a x u -
        smoothSum χ.primitiveCharacter (wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) u‖ +
      ‖smoothSum χ.primitiveCharacter (wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) u‖ := by
    have e : thetaSum χ a x u =
        (thetaSum χ a x u - sharpSum χ.primitiveCharacter a x u) +
        (sharpSum χ.primitiveCharacter a x u -
          smoothSum χ.primitiveCharacter (wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) u) +
        smoothSum χ.primitiveCharacter (wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) u := by
      ring
    calc ‖thetaSum χ a x u‖ = ‖(thetaSum χ a x u - sharpSum χ.primitiveCharacter a x u) +
        (sharpSum χ.primitiveCharacter a x u -
          smoothSum χ.primitiveCharacter (wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) u) +
        smoothSum χ.primitiveCharacter (wt (Real.log (a : ℝ)) (Real.log (x : ℝ)) δ) u‖ := by
          rw [← e]
      _ ≤ _ := norm_add₃_le
  linarith

theorem kc_main : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    ∀ As : ℝ, 1 ≤ As → ∀ A₀ C₀ : ℝ, 0 < A₀ → 0 < C₀ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → rad N ≤ (Real.log (N : ℝ)) ^ As →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ →
        ∀ [NeZero (N ^ κ)] (χ : DirichletCharacter ℂ (N ^ κ)),
          8 * (Real.log (N : ℝ)) ^ (As + A₀) < (χ.conductor : ℝ) →
        ∀ Pp : ℝ, Real.exp ((Real.log (N : ℝ)) ^ ((4 : ℝ) / 5)) ≤ Pp → Pp ≤ (N : ℝ) →
        ∀ u : ℝ, |u| ≤ (N : ℝ) ^ C₀ →
        ∀ a b : ℕ, Pp < (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * Pp →
        ‖∑ p ∈ (Finset.Icc a b).filter Nat.Prime,
          (χ ((p : ℕ) : ZMod (N ^ κ)) : ℂ) * ((p : ℂ) ^ ((u : ℂ) * Complex.I))‖ ≤
          Pp * Real.exp (-(Real.log (N : ℝ)) ^ ((1 : ℝ) / 30))) := by
  intro rad As hAs A₀ C₀ hA0 hC0
  obtain ⟨C₃, hC3, hD3⟩ := wt_deriv3
  obtain ⟨N₀, hN₀, hnum⟩ := numeric As A₀ C₀ C₃ hAs hA0 hC0 hC3
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN hrad κ hκ1 hκ inst χ hcond Pp hPp1 hPp2 u hu a b ha hab hb
  obtain ⟨hL1, h8, hradlt, hδ1, hfin⟩ := hnum N hN
  have hδ : 0 < Real.exp (-(2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 30))) := Real.exp_pos _
  have hN3 : 3 ≤ N := le_trans hN₀ hN
  have haR : (8 : ℝ) < (a : ℝ) := by linarith
  have ha8 : 8 ≤ a := by exact_mod_cast haR.le
  have hpow : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (As + A₀) :=
    Real.one_le_rpow hL1 (by linarith)
  have hcond1 : χ.conductor ≠ 1 := by
    intro h
    rw [h] at hcond
    norm_num at hcond
    linarith
  have hQ1 : 1 ≤ χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hQle : χ.conductor ≤ N ^ κ :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) χ.conductor_dvd_level
  apply prime_sum_le_of_theta χ a b (by omega) hab u
  intro x hax hxb
  have hxR : (x : ℝ) ≤ (b : ℝ) := by exact_mod_cast hxb
  have haxR : (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast hax
  have hcop : ∀ p ∈ Finset.Icc a x, p.Prime → Nat.Coprime p (N ^ κ) := by
    intro p hp hpp
    apply Nat.Coprime.pow_right
    rw [Nat.Prime.coprime_iff_not_dvd hpp]
    intro hdvd
    have hmem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hdvd, by omega⟩
    have hd : p ∣ N.primeFactors.prod id := Finset.dvd_prod_of_mem id hmem
    have hpos : 0 < N.primeFactors.prod id :=
      Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
    have hle : p ≤ N.primeFactors.prod id := Nat.le_of_dvd hpos hd
    have hleR : (p : ℝ) ≤ ((N.primeFactors.prod id : ℕ) : ℝ) := by exact_mod_cast hle
    have hap : (a : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
    have hradeq : rad N = ((N.primeFactors.prod id : ℕ) : ℝ) := rfl
    linarith
  have key := theta_bound_core C₃ hD3 χ hcond1 a x ha8 hax (by linarith) hcop
    (Real.exp (-(2 * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 30)))) hδ hδ1 u
  have fin := hfin κ χ.conductor Pp u (x : ℝ) hκ hQ1 hQle hPp1 hPp2 hu (by linarith)
    (by linarith)
  exact key.trans fin

end KcRad

/-! ### Region FINAL -/

theorem Conjectures.Goldbach.KcRadicalLargeConductorPrimes : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    ∀ As : ℝ, 1 ≤ As → ∀ A₀ C₀ : ℝ, 0 < A₀ → 0 < C₀ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → rad N ≤ (Real.log (N : ℝ)) ^ As →
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ →
        ∀ [NeZero (N ^ κ)] (χ : DirichletCharacter ℂ (N ^ κ)),
          8 * (Real.log (N : ℝ)) ^ (As + A₀) < (χ.conductor : ℝ) →
        ∀ Pp : ℝ, Real.exp ((Real.log (N : ℝ)) ^ ((4 : ℝ) / 5)) ≤ Pp → Pp ≤ (N : ℝ) →
        ∀ u : ℝ, |u| ≤ (N : ℝ) ^ C₀ →
        ∀ a b : ℕ, Pp < (a : ℝ) → a ≤ b → (b : ℝ) ≤ 2 * Pp →
        ‖∑ p ∈ (Finset.Icc a b).filter Nat.Prime,
          (χ ((p : ℕ) : ZMod (N ^ κ)) : ℂ) * ((p : ℂ) ^ ((u : ℂ) * Complex.I))‖ ≤
          Pp * Real.exp (-(Real.log (N : ℝ)) ^ ((1 : ℝ) / 30))) := by
  exact KcRad.kc_main
