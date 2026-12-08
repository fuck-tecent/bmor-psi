import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real MeasureTheory
variable {K: ℕ}
def labelPoly (x: ℝ) (d: Data K) (Y lam: ℝ) {k: ℕ} (χ: DirichletCharacter ℂ k)
    (τ : ℝ) : ℂ :=
  (Y : ℂ)⁻¹ * ∑ p ∈ d.labels x,
    ((dyadicBump ((∏ i, p i : ℕ) / Y) * (d.bandMass x)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-(2 * π * Complex.I * ((lam * (∏ i, p i : ℕ) / Y : ℝ) : ℂ))) *
      χ (∏ i, p i : ℕ) * ((∏ i, p i : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)
def markedPoly (d: Data K) {k: ℕ} (χ: DirichletCharacter ℂ k) (τ: ℝ): ℂ :=
  (d.Hm : ℂ)⁻¹ * ∑ m ∈ d.mRange, d.α m * χ m * (m : ℂ) ^ ((τ : ℂ) * Complex.I)
private theorem natCast_cpow_mul_ofReal_div_cpow {n: ℕ} (hn: n ≠ 0) {Y: ℝ} (hY: 0 < Y)
    (τ ξ : ℝ) :
    (n : ℂ) ^ ((τ : ℂ) * Complex.I) * (((n : ℝ) / Y : ℝ) : ℂ) ^ ((ξ : ℂ) * Complex.I) =
      Complex.exp (((-(ξ * Real.log Y) : ℝ) : ℂ) * Complex.I) *
        (n : ℂ) ^ (((τ + ξ : ℝ) : ℂ) * Complex.I) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnY : 0 < (n : ℝ) / Y := div_pos hn' hY
  rw [natCast_cpow_mul_I hn, natCast_cpow_mul_I hn,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hnY.ne'), ← Complex.ofReal_log hnY.le,
    Real.log_div hn'.ne' hY.ne', ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring
private theorem norm_ofReal_cpow_mul_I {y: ℝ} (hy: 0 < y) (ξ: ℝ) :
    ‖(y : ℂ) ^ ((ξ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp
private theorem integrable_mul_ofReal_cpow {g: ℝ → ℂ} (hg: Integrable g) {y: ℝ} (hy: 0 < y) :
    Integrable fun ξ : ℝ => g ξ * (y : ℂ) ^ ((ξ : ℂ) * Complex.I) := by
  refine hg.mul_bdd (c := 1) ?_ (Eventually.of_forall fun ξ => (norm_ofReal_cpow_mul_I hy ξ).le)
  exact (Continuous.const_cpow (by fun_prop)
    (Or.inl (Complex.ofReal_ne_zero.2 hy.ne'))).aestronglyMeasurable
private theorem norm_sum_mul_natCast_cpow_le {I: Finset ℕ} (hI: ∀ n ∈ I, n ≠ 0) (c: ℕ → ℂ)
    (t : ℝ) : ‖∑ n ∈ I, c n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ ∑ n ∈ I, ‖c n‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [norm_mul, natCast_cpow_mul_I (hI n hn),
    show (Real.log n : ℂ) * Complex.I * t = ((Real.log n * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
private def labelTerm (x: ℝ) (d: Data K) (Y lam: ℝ) {k: ℕ}
    (χ : DirichletCharacter ℂ k) (τ : ℝ) (a : ℕ) : ℂ :=
  ((dyadicBump (a / Y) * (d.bandMass x)⁻¹ : ℝ) : ℂ) *
    Complex.exp (-(2 * π * Complex.I * ((lam * a / Y : ℝ) : ℂ))) *
    χ a * (a : ℂ) ^ ((τ : ℂ) * Complex.I)
private def tailLabels (x: ℝ) (d: Data (K + 1)): Finset (Fin K → ℕ) :=
  Fintype.piFinset fun i : Fin K => band x (d.a i.succ)
private def dyadPoly (x: ℝ) (d: Data (K + 1)) (Y lam: ℝ) {k: ℕ}
    (χ : DirichletCharacter ℂ k) (PS : Finset ℕ) (τ : ℝ) : ℂ :=
  (Y : ℂ)⁻¹ * ∑ q ∈ PS, ∑ r ∈ tailLabels x d, labelTerm x d Y lam χ τ (q * ∏ i, r i)
private theorem sum_labels_succ (x: ℝ) (d: Data (K + 1)) (F: ℕ → ℂ) :
    ∑ p ∈ d.labels x, F (∏ i, p i) =
      ∑ q ∈ band x (d.a 0), ∑ r ∈ tailLabels x d, F (q * ∏ i, r i) := by
  have h := Finset.filter_piFinset_eq_map_consEquiv (fun i => band x (d.a i))
    (fun _ : Fin K → ℕ => True)
  simp only [Finset.filter_true] at h
  unfold Data.labels tailLabels
  rw [h, sum_map, sum_product]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  simp [Fin.prod_univ_succ]
private theorem continuous_dyadPoly (x: ℝ) (d: Data (K + 1)) (Y lam: ℝ) {k: ℕ}
    (χ : DirichletCharacter ℂ k) {PS : Finset ℕ} (hPS : ∀ q ∈ PS, q ≠ 0) :
    Continuous (dyadPoly x d Y lam χ PS) := by
  unfold dyadPoly
  refine continuous_const.mul (continuous_finsetSum _ fun q hq =>
    continuous_finsetSum _ fun r hr => ?_)
  have hr0 : ∏ i, r i ≠ 0 := prod_ne_zero_iff.2 fun i _ =>
    (TypeII.band_prime ((Fintype.mem_piFinset.1 hr) i)).ne_zero
  have h := continuous_natCast_cpow_mul_I (Nat.mul_ne_zero (hPS q hq) hr0)
  unfold labelTerm
  exact continuous_const.mul h
private theorem labelTerm_eq_integral {x Y lam: ℝ} {d: Data K} (hY: 0 < Y) {g: ℝ → ℂ}
    (hgm : ∀ y : ℝ, 0 < y →
      (dyadicBump y : ℂ) * Complex.exp (-(2 * π * Complex.I * ((lam * y : ℝ) : ℂ))) =
        ∫ ξ, g ξ * (y : ℂ) ^ ((ξ : ℂ) * Complex.I))
    {k : ℕ} (χ : DirichletCharacter ℂ k) (τ : ℝ) {a : ℕ} (ha : 0 < a) :
    labelTerm x d Y lam χ τ a = ((d.bandMass x)⁻¹ : ℂ) * χ a * (a : ℂ) ^ ((τ : ℂ) * Complex.I) *
      ∫ ξ, g ξ * (((a : ℝ) / Y : ℝ) : ℂ) ^ ((ξ : ℂ) * Complex.I) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [← hgm _ (div_pos ha' hY)]
  unfold labelTerm
  rw [show lam * (a : ℝ) / Y = lam * ((a : ℝ) / Y) from mul_div_assoc _ _ _]
  push_cast
  ring
private theorem norm_dyadPoly_le {x Y lam P: ℝ} {d: Data (K + 1)} (hY: 0 < Y) (hP: 1 ≤ P)
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) {PS : Finset ℕ}
    (hPS : ∀ q ∈ PS, q.Prime ∧ P ≤ q ∧ (q : ℝ) < 2 * P) {g : ℝ → ℂ} (hg : Integrable g)
    (hgm : ∀ y : ℝ, 0 < y →
      (dyadicBump y : ℂ) * Complex.exp (-(2 * π * Complex.I * ((lam * y : ℝ) : ℂ))) =
        ∫ ξ, g ξ * (y : ℂ) ^ ((ξ : ℂ) * Complex.I))
    {k : ℕ} (χ : DirichletCharacter ℂ k) (τ : ℝ) :
    ‖dyadPoly x d Y lam χ PS τ‖ ≤ 8 * ∫ ξ, ‖g ξ‖ * ‖primePoly P PS χ ξ τ‖ := by
  set V := d.bandMass x
  set T' := tailLabels x d
  have hP0 : 0 < P := by linarith
  have hq : ∀ q ∈ PS, 0 < q := fun q hq => (hPS q hq).1.pos
  have hr : ∀ r ∈ T', 0 < ∏ i, r i := fun r hr =>
    prod_pos fun i _ => (TypeII.band_prime ((Fintype.mem_piFinset.1 hr) i)).pos
  have hVi : ∀ i, 0 < harmonicMass (band x (d.a i)) := fun i => by linarith [hV i]
  set V' := ∏ i : Fin K, harmonicMass (band x (d.a i.succ))
  have hV' : 0 < V' := prod_pos fun i _ => hVi _
  have hVeq : V = harmonicMass (band x (d.a 0)) * V' := Fin.prod_univ_succ _
  have hV0 : 0 < V := by rw [hVeq]; exact mul_pos (hVi 0) hV'
  have hsum : ∑ r ∈ T', ((∏ i, r i : ℕ) : ℝ)⁻¹ = V' := by
    simp only [V', harmonicMass, T', tailLabels]
    rw [prod_univ_sum]
    refine sum_congr rfl fun r _ => ?_
    push_cast
    rw [← prod_inv_distrib]
    simp [one_div]
  set ind : (Fin K → ℕ) → ℂ := fun r => if P * (∏ i, r i : ℕ) ≤ 4 * Y then 1 else 0
  have hind : ∀ q ∈ PS, ∀ r : Fin K → ℕ,
      labelTerm x d Y lam χ τ (q * ∏ i, r i) = ind r * labelTerm x d Y lam χ τ (q * ∏ i, r i) := by
    intro q hq' r
    by_cases h : P * (∏ i, r i : ℕ) ≤ 4 * Y
    · simp only [ind, h, ↓reduceIte, one_mul]
    · simp only [ind, h, ↓reduceIte, zero_mul]
      have hη : dyadicBump (((q * ∏ i, r i : ℕ) : ℝ) / Y) = 0 := by
        by_contra hne
        have h₁ := (lt_of_dyadicBump_ne_zero hne).2
        rw [div_lt_iff₀ hY] at h₁
        have h₂ : P * (∏ i, r i : ℕ) ≤ ((q * ∏ i, r i : ℕ) : ℝ) := by
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_right (hPS q hq').2.1 (Nat.cast_nonneg _)
        exact h (by linarith)
      unfold labelTerm
      rw [hη, zero_mul, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]
  set c : ℕ → (Fin K → ℕ) → ℂ := fun q r => (V : ℂ)⁻¹ * χ (q * ∏ i, r i : ℕ) *
    ((q * ∏ i, r i : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)
  set y : ℕ → (Fin K → ℕ) → ℝ := fun q r => ((q * ∏ i, r i : ℕ) : ℝ) / Y
  have hy : ∀ q ∈ PS, ∀ r ∈ T', 0 < y q r := fun q hq' r hr' =>
    div_pos (by exact_mod_cast Nat.mul_pos (hq q hq') (hr r hr')) hY
  set W : ℝ → ℂ := fun ξ => (Y : ℂ)⁻¹ * ∑ q ∈ PS, ∑ r ∈ T',
    ind r * (c q r * ((y q r : ℝ) : ℂ) ^ ((ξ : ℂ) * Complex.I))
  have hW : dyadPoly x d Y lam χ PS τ = ∫ ξ, g ξ * W ξ := by
    have hint : ∀ q ∈ PS, ∀ r ∈ T', Integrable fun ξ : ℝ =>
        (Y : ℂ)⁻¹ * ind r * c q r * (g ξ * ((y q r : ℝ) : ℂ) ^ ((ξ : ℂ) * Complex.I)) :=
      fun q hq' r hr' => (integrable_mul_ofReal_cpow hg (hy q hq' r hr')).const_mul _
    calc dyadPoly x d Y lam χ PS τ
        = ∑ q ∈ PS, ∑ r ∈ T', (Y : ℂ)⁻¹ * ind r * c q r *
            ∫ ξ, g ξ * ((y q r : ℝ) : ℂ) ^ ((ξ : ℂ) * Complex.I) := by
          unfold dyadPoly
          rw [mul_sum]
          refine sum_congr rfl fun q hq' => ?_
          rw [mul_sum]
          refine sum_congr rfl fun r hr' => ?_
          rw [hind q hq' r, labelTerm_eq_integral hY hgm χ τ (Nat.mul_pos (hq q hq') (hr r hr'))]
          simp only [c, y]
          ring
      _ = ∑ q ∈ PS, ∑ r ∈ T', ∫ ξ, (Y : ℂ)⁻¹ * ind r * c q r *
            (g ξ * ((y q r : ℝ) : ℂ) ^ ((ξ : ℂ) * Complex.I)) := by
          simp_rw [integral_const_mul]
      _ = ∫ ξ, ∑ q ∈ PS, ∑ r ∈ T', (Y : ℂ)⁻¹ * ind r * c q r *
            (g ξ * ((y q r : ℝ) : ℂ) ^ ((ξ : ℂ) * Complex.I)) := by
          rw [integral_finsetSum _ fun q hq' =>
            integrable_finsetSum _ fun r hr' => hint q hq' r hr']
          refine sum_congr rfl fun q hq' => ?_
          rw [integral_finsetSum _ fun r hr' => hint q hq' r hr']
      _ = ∫ ξ, g ξ * W ξ := by
          congr 1
          ext ξ
          simp only [W, mul_sum]
          refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
          ring
  have hWle : ∀ ξ, ‖W ξ‖ ≤ 8 * ‖primePoly P PS χ ξ τ‖ := by
    intro ξ
    set e := Complex.exp (((-(ξ * Real.log Y) : ℝ) : ℂ) * Complex.I)
    set A : ℕ → ℂ := fun q => χ q * (q : ℂ) ^ (((τ + ξ : ℝ) : ℂ) * Complex.I)
    set Bt : (Fin K → ℕ) → ℂ := fun r =>
      ind r * (χ (∏ i, r i : ℕ) * ((∏ i, r i : ℕ) : ℂ) ^ (((τ + ξ : ℝ) : ℂ) * Complex.I))
    have hfac : W ξ = e * ((Y : ℂ)⁻¹ * (V : ℂ)⁻¹) * ((∑ q ∈ PS, A q) * ∑ r ∈ T', Bt r) := by
      rw [sum_mul_sum]
      simp only [W, mul_sum]
      refine sum_congr rfl fun q hq' => sum_congr rfl fun r hr' => ?_
      show (Y : ℂ)⁻¹ * (ind r * (c q r * ((y q r : ℝ) : ℂ) ^ ((ξ : ℂ) * Complex.I))) =
        e * ((Y : ℂ)⁻¹ * (V : ℂ)⁻¹) * (A q * Bt r)
      have hqr : q * ∏ i, r i ≠ 0 := (Nat.mul_pos (hq q hq') (hr r hr')).ne'
      simp only [c, y, A, Bt, e]
      rw [mul_assoc ((V : ℂ)⁻¹ * χ _), natCast_cpow_mul_ofReal_div_cpow hqr hY,
        Nat.cast_mul (α := ZMod k), map_mul, Nat.cast_mul (α := ℂ),
        Complex.natCast_mul_natCast_cpow]
      ring
    have hA : ∑ q ∈ PS, A q = (P : ℂ) * primePoly P PS χ ξ τ := by
      unfold primePoly
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hP0.ne'), one_mul]
    have hB : ‖∑ r ∈ T', Bt r‖ ≤ 4 * Y / P * V' := by
      refine (norm_sum_le _ _).trans ?_
      rw [← hsum, mul_sum]
      refine sum_le_sum fun r hr' => ?_
      have hb : (0 : ℝ) < (∏ i, r i : ℕ) := by exact_mod_cast hr r hr'
      simp only [Bt, ind]
      rw [norm_mul, norm_mul, natCast_cpow_mul_I (hr r hr').ne',
        show (Real.log (∏ i, r i : ℕ) : ℂ) * Complex.I * ((τ + ξ : ℝ) : ℂ) =
          ((Real.log (∏ i, r i : ℕ) * (τ + ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      by_cases h : P * (∏ i, r i : ℕ) ≤ 4 * Y
      · rw [ite_eq_left h, norm_one, one_mul]
        refine (DirichletCharacter.norm_le_one χ _).trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hP0, ← div_eq_mul_inv, one_mul,
          le_div_iff₀ hb]
        linarith
      · rw [ite_eq_right h, norm_zero, zero_mul]
        positivity
    have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [hfac, hA]
    simp only [norm_mul, norm_inv, Complex.norm_real, he, Real.norm_of_nonneg hY.le,
      Real.norm_of_nonneg hV0.le, Real.norm_of_nonneg hP0.le]
    have hPs := norm_nonneg (primePoly P PS χ ξ τ)
    calc _ ≤ 1 * (Y⁻¹ * V⁻¹) * (P * ‖primePoly P PS χ ξ τ‖ * (4 * Y / P * V')) := by gcongr
      _ = 4 * ‖primePoly P PS χ ξ τ‖ * (V' / V) := by
          field_simp
      _ = 4 * ‖primePoly P PS χ ξ τ‖ * (harmonicMass (band x (d.a 0)))⁻¹ := by
          rw [hVeq, div_mul_cancel_right₀ hV'.ne']
      _ ≤ 4 * ‖primePoly P PS χ ξ τ‖ * 2 := by
          gcongr
          rw [inv_le_comm₀ (hVi 0) two_pos]
          linarith [hV 0]
      _ = 8 * ‖primePoly P PS χ ξ τ‖ := by ring
  have hbd : Integrable fun ξ => 8 * (‖g ξ‖ * ‖primePoly P PS χ ξ τ‖) := by
    have hc : Continuous fun ξ => primePoly P PS χ ξ τ := by
      have h := (continuous_primePoly (P := P) (fun q hq' => (hq q hq').ne') χ).comp
        (continuous_id.prodMk (continuous_const (y := τ)))
      exact h
    exact (hg.norm.mul_bdd (c := 2) hc.norm.aestronglyMeasurable (Eventually.of_forall fun ξ => by
      rw [norm_norm]; exact norm_primePoly_le_two hP hPS χ ξ τ)).const_mul 8
  rw [hW, ← integral_const_mul]
  refine norm_integral_le_of_norm_le hbd (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul]
  calc ‖g ξ‖ * ‖W ξ‖ ≤ ‖g ξ‖ * (8 * ‖primePoly P PS χ ξ τ‖) := by gcongr; exact hWle ξ
    _ = 8 * (‖g ξ‖ * ‖primePoly P PS χ ξ τ‖) := by ring
private theorem integral_norm_markedPoly_mul_sq_le {C CX alo ahi g x B: ℝ} {d: Data K}
    (hd : Admissible C CX alo ahi g x d) (hx : 1 ≤ x) (hL : 1 ≤ Real.log x) (hB : 0 ≤ B)
    (hlog : Real.log (4 * d.X) ≤ 2 * Real.log x) {k : ℕ} (χ₂ χ₃ : DirichletCharacter ℂ k) :
    ∫ τ in (-(d.X * Real.log x ^ B))..(d.X * Real.log x ^ B),
        ‖markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ‖ ^ 2 ≤
      10584 * Real.log x ^ (meanExp C + B) := by
  set L := Real.log x
  set T := d.X * L ^ B
  have hL0 : 0 < L := by linarith
  have hγ : 0 ≤ d.γ := (Real.rpow_nonneg hL0.le _).trans hd.γ_ge
  have hHm : 1 ≤ d.Hm := (Real.one_le_rpow hx hγ).trans hd.Hm_ge
  have hHn : 1 ≤ d.Hn := (Real.one_le_rpow hx hγ).trans hd.Hn_ge
  have hX : 0 < d.X := mul_pos (by linarith) (by linarith)
  have hT : 0 ≤ T := by positivity
  have hLC : 0 ≤ L ^ C := Real.rpow_nonneg hL0.le _
  have hu : ∀ m ∈ d.mRange, ‖d.α m * χ₂ m‖ ≤ L ^ C := by
    intro m _
    rw [norm_mul]
    by_cases h : d.α m = 0
    · rw [h, norm_zero, zero_mul]
      exact hLC
    · calc ‖d.α m‖ * ‖χ₂ m‖ ≤ L ^ C * 1 := mul_le_mul (hd.α_supp m h).2.2.2
            (DirichletCharacter.norm_le_one χ₂ _) (norm_nonneg _) hLC
        _ = L ^ C := mul_one _
  have hv : ∀ n ∈ d.nRange, ‖d.β n * χ₃ n‖ ≤ L ^ C := by
    intro n _
    rw [norm_mul]
    by_cases h : d.β n = 0
    · rw [h, norm_zero, zero_mul]
      exact hLC
    · calc ‖d.β n‖ * ‖χ₃ n‖ ≤ L ^ C * 1 := mul_le_mul (hd.β_supp n h).2.2.2
            (DirichletCharacter.norm_le_one χ₃ _) (norm_nonneg _) hLC
        _ = L ^ C := mul_one _
  set N₁ := ⌊2 * d.Hm⌋₊
  set N₂ := ⌊2 * d.Hn⌋₊
  have hI₁ : ∀ m ∈ d.mRange, 1 ≤ m ∧ m ≤ N₁ := fun m hm => by
    rw [Data.mRange, mem_Icc] at hm
    exact ⟨(Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne').trans hm.1, hm.2⟩
  have hI₂ : ∀ n ∈ d.nRange, 1 ≤ n ∧ n ≤ N₂ := fun n hn => by
    rw [Data.nRange, mem_Icc] at hn
    exact ⟨(Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne').trans hn.1, hn.2⟩
  have hmean := integral_norm_sum_mul_sum_sq_le hI₁ hI₂ hLC hLC hu hv
    (a := -T) (b := T) (by linarith)
  have hprod : ∀ τ : ℝ, ‖markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ‖ ^ 2 = d.X⁻¹ ^ 2 *
      ‖(∑ m ∈ d.mRange, d.α m * χ₂ m * (m : ℂ) ^ ((τ : ℂ) * Complex.I)) *
        (∑ n ∈ d.nRange, d.β n * χ₃ n * (n : ℂ) ^ ((τ : ℂ) * Complex.I))‖ ^ 2 := by
    intro τ
    unfold markedPoly unmarkedPoly Data.X
    rw [mul_mul_mul_comm, norm_mul, mul_pow, ← mul_inv, ← Complex.ofReal_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul]
  have hN₁ : (N₁ : ℝ) ≤ 2 * d.Hm := Nat.floor_le (by linarith)
  have hN₂ : (N₂ : ℝ) ≤ 2 * d.Hn := Nat.floor_le (by linarith)
  have hN₁' : 1 ≤ N₁ := Nat.le_floor (by push_cast; linarith)
  have hN₂' : 1 ≤ N₂ := Nat.le_floor (by push_cast; linarith)
  have hN : ((N₁ * N₂ : ℕ) : ℝ) ≤ 4 * d.X := by
    push_cast
    unfold Data.X
    calc (N₁ : ℝ) * N₂ ≤ (2 * d.Hm) * (2 * d.Hn) :=
          mul_le_mul hN₁ hN₂ (Nat.cast_nonneg _) (by linarith)
      _ = 4 * (d.Hm * d.Hn) := by ring
  have hN1 : (1 : ℝ) ≤ ((N₁ * N₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hlogN0 : 0 ≤ Real.log ((N₁ * N₂ : ℕ) : ℝ) := Real.log_nonneg hN1
  have hlogN : 1 + Real.log ((N₁ * N₂ : ℕ) : ℝ) ≤ 3 * L := by
    have := Real.log_le_log (by linarith) hN
    linarith
  have hLB : L ^ B ≤ L ^ (B + 1) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hL1 : L ≤ L ^ (B + 1) := by
    conv_lhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h₁ : T - -T + 8 * ((N₁ * N₂ : ℕ) : ℝ) * (1 + Real.log ((N₁ * N₂ : ℕ) : ℝ)) ≤
      98 * d.X * L ^ (B + 1) := by
    have h : 8 * ((N₁ * N₂ : ℕ) : ℝ) * (1 + Real.log ((N₁ * N₂ : ℕ) : ℝ)) ≤
        8 * (4 * d.X) * (3 * L) := by gcongr
    have h' : d.X * L ^ B ≤ d.X * L ^ (B + 1) := mul_le_mul_of_nonneg_left hLB hX.le
    have h'' : d.X * L ≤ d.X * L ^ (B + 1) := mul_le_mul_of_nonneg_left hL1 hX.le
    simp only [T] at h' ⊢
    linarith
  have h₂ : (L ^ C) ^ 2 * (L ^ C) ^ 2 *
      (((N₁ * N₂ : ℕ) : ℝ) * (1 + Real.log ((N₁ * N₂ : ℕ) : ℝ)) ^ 3) ≤
      L ^ (4 * C) * (108 * d.X * L ^ 3) := by
    have e : (L ^ C) ^ 2 * (L ^ C) ^ 2 = L ^ (4 * C) := by
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      norm_num
      ring_nf
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((N₁ * N₂ : ℕ) : ℝ) * (1 + Real.log ((N₁ * N₂ : ℕ) : ℝ)) ^ 3
        ≤ (4 * d.X) * (3 * L) ^ 3 := by gcongr
      _ = 108 * d.X * L ^ 3 := by ring
  calc d.X⁻¹ ^ 2 * ∫ τ in -T..T, ‖(∑ m ∈ d.mRange, d.α m * χ₂ m *
          (m : ℂ) ^ ((τ : ℂ) * Complex.I)) *
        (∑ n ∈ d.nRange, d.β n * χ₃ n * (n : ℂ) ^ ((τ : ℂ) * Complex.I))‖ ^ 2
      ≤ d.X⁻¹ ^ 2 * ((98 * d.X * L ^ (B + 1)) * (L ^ (4 * C) * (108 * d.X * L ^ 3))) := by
        gcongr
        refine hmean.trans ?_
        exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = 10584 * (L ^ (B + 1) * L ^ (4 * C) * L ^ (3 : ℝ)) := by
        rw [show (L ^ 3 : ℝ) = L ^ (3 : ℝ) by norm_cast]
        field_simp
        ring
    _ = 10584 * L ^ (meanExp C + B) := by
        rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, meanExp]
        ring_nf
theorem continuous_markedPoly {d: Data K} (hHm: 0 < d.Hm) {k: ℕ}
    (χ : DirichletCharacter ℂ k) : Continuous (markedPoly d χ) := by
  unfold markedPoly
  refine continuous_const.mul (continuous_finsetSum _ fun m hm => ?_)
  have h : 0 < m := lt_of_lt_of_le (Nat.ceil_pos.2 hHm) (mem_Icc.1 hm).1
  exact continuous_const.mul (continuous_natCast_cpow_mul_I h.ne')
private theorem eventually_energy_le_succ {C CX alo ahi Dstar g c₄ cG: ℝ} (hC: 0 < C)
    (hD : 0 < Dstar) (hCX : 1 ≤ CX) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data (K + 1), Admissible C CX alo ahi g x d →
      TwistBound (arcExp Dstar C) (freqExp Dstar C) (twistExp Dstar C) c₄ x d →
      KernelBound (freqExp Dstar C) cG x d →
      ∀ (j : ℕ) (lam : ℝ), |lam| ≤ 2 * Real.log x ^ arcExp Dstar C →
      ∀ (k : ℕ), 1 ≤ k → (k : ℝ) ≤ Real.log x ^ arcExp Dstar C →
      ∀ χ₁ χ₂ χ₃ : DirichletCharacter ℂ k,
        ∫ τ in (-(d.X * Real.log x ^ freqExp Dstar C))..(d.X * Real.log x ^ freqExp Dstar C),
            ‖labelPoly x d (2 ^ j) lam χ₁ τ * markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ‖ ^ 2 ≤
          C₀ * Real.log x ^ (-energyExp Dstar C) := by
  obtain ⟨Cg, hCg⟩ := exists_bumpTwist_mellin
  obtain ⟨Ci, hCi⟩ := eventually_integral_isolated_le (K := K + 1) (C := C) (CX := CX)
    (g := g) (B := freqExp Dstar C) (As := sparseExp Dstar C) (cG := cG) halo hahi
  refine ⟨46656 * Cg ^ 2 * (10584 + 4 * c₄ ^ 2 * |Ci|), ?_⟩
  filter_upwards [hCi, eventually_harmonicMass_band halo.le,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (Real.log (4 * CX))),
    eventually_ge_atTop 1] with x hCi hV hLx hx d hd hP4 hG j lam hlam k hk1 hkL χ₁ χ₂ χ₃
  set L := Real.log x
  set A₀ := arcExp Dstar C
  set B := freqExp Dstar C
  set T := d.X * L ^ B
  set Y : ℝ := 2 ^ j
  set M := markedPoly d χ₂
  set N := unmarkedPoly d χ₃
  have hL : 1 ≤ L := le_of_max_le_left hLx
  have hL0 : 0 < L := by linarith
  have hY : 0 < Y := by positivity
  have hA₀ : 0 ≤ A₀ := by
    simp only [A₀, arcExp, edgePrec, momentPrec, squarePrec]
    linarith
  have hB : 0 ≤ B := by
    simp only [B, freqExp, majorPrec, meanExp, squarePrec, arcExp, edgePrec, momentPrec]
    linarith
  have hγ : 0 ≤ d.γ := (Real.rpow_nonneg hL0.le _).trans hd.γ_ge
  have hHm : 1 ≤ d.Hm := (Real.one_le_rpow hx hγ).trans hd.Hm_ge
  have hHn : 1 ≤ d.Hn := (Real.one_le_rpow hx hγ).trans hd.Hn_ge
  have hX : 0 < d.X := mul_pos (by linarith) (by linarith)
  have hT : 0 ≤ T := by positivity
  have hT2 : T ≤ 2 * d.X * L ^ B := by
    have h : 0 ≤ d.X * L ^ B := hT
    rw [mul_assoc]
    linarith
  have hlog : Real.log (4 * d.X) ≤ 2 * L := by
    have h₁ : 4 * d.X ≤ (4 * CX) * x := by
      have := hd.X_le
      unfold Data.X
      linarith
    have h₂ := Real.log_le_log (by positivity) h₁
    rw [Real.log_mul (x := 4 * CX) (y := x) (by positivity) (by linarith)] at h₂
    linarith [le_of_max_le_right hLx]
  have hV' : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) := fun i =>
    (hV (d.a i) (hd.window i).1).1
  have hMc : Continuous M := continuous_markedPoly (by linarith) χ₂
  have hNc : Continuous N := continuous_unmarkedPoly (by linarith) χ₃
  have hMε : ∀ τ, |τ| ≤ T → ‖M τ‖ ≤ c₄ * L ^ (-twistExp Dstar C) := fun τ hτ =>
    hP4 k hk1 hkL χ₂ τ (hτ.trans hT2)
  set Mb := ‖((d.Hm : ℂ))⁻¹‖ * (∑ m ∈ d.mRange, ‖d.α m * χ₂ m‖) *
    (‖((d.Hn : ℂ))⁻¹‖ * ∑ n ∈ d.nRange, ‖d.β n * χ₃ n‖)
  have hMb : ∀ τ, ‖M τ * N τ‖ ≤ Mb := by
    intro τ
    have hm : ∀ m ∈ d.mRange, m ≠ 0 := fun m hm =>
      (lt_of_lt_of_le (Nat.ceil_pos.2 (by linarith)) (mem_Icc.1 hm).1).ne'
    have hn : ∀ n ∈ d.nRange, n ≠ 0 := fun n hn =>
      (lt_of_lt_of_le (Nat.ceil_pos.2 (by linarith)) (mem_Icc.1 hn).1).ne'
    simp only [M, N, markedPoly, unmarkedPoly, norm_mul (_ * _), norm_mul ((d.Hm : ℂ)⁻¹),
      norm_mul ((d.Hn : ℂ)⁻¹)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (norm_sum_mul_natCast_cpow_le hm _ τ) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_sum_mul_natCast_cpow_le hn _ τ) (norm_nonneg _))
      (by positivity) (by positivity)
  have hmean := integral_norm_markedPoly_mul_sq_le hd hx hL hB hlog χ₂ χ₃
  obtain ⟨gm, hgi, hgn, hgm⟩ := hCg lam
  set Wg := ∫ ξ, ‖gm ξ‖
  have hWg0 : 0 ≤ Wg := integral_nonneg fun _ => norm_nonneg _
  have hWg : Wg ≤ |Cg| * (9 * L ^ (2 * A₀)) := by
    have hLA : 1 ≤ L ^ A₀ := Real.one_le_rpow hL hA₀
    have h₁ : (1 + |lam|) ^ 2 ≤ 9 * L ^ (2 * A₀) := by
      have e : L ^ (2 * A₀) = (L ^ A₀) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        ring_nf
      rw [e]
      calc (1 + |lam|) ^ 2 ≤ (3 * L ^ A₀) ^ 2 := by
            gcongr
            linarith
        _ = 9 * (L ^ A₀) ^ 2 := by ring
    calc Wg ≤ Cg * (1 + |lam|) ^ 2 := hgn
      _ ≤ |Cg| * (1 + |lam|) ^ 2 := by gcongr; exact le_abs_self Cg
      _ ≤ |Cg| * (9 * L ^ (2 * A₀)) := by gcongr
  set a₀ := d.a 0
  set P₀ := Real.exp (L ^ a₀)
  set R := ⌊L ^ a₀ / Real.log 2⌋₊
  set ρ : ℕ → ℕ := fun q => ⌊Real.logb 2 (q / P₀)⌋₊
  set PS : ℕ → Finset ℕ := fun r => (band x a₀).filter fun q => ρ q = r
  have ha₀ : alo ≤ a₀ ∧ a₀ ≤ ahi := hd.window 0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hP₀ : 0 < P₀ := Real.exp_pos _
  have hLa : 0 ≤ L ^ a₀ := Real.rpow_nonneg hL0.le _
  have hR : (R : ℝ) * Real.log 2 ≤ L ^ a₀ :=
    (le_div_iff₀ hlog2).1 (Nat.floor_le (div_nonneg hLa hlog2.le))
  have hPS : ∀ r, ∀ q ∈ PS r, q.Prime ∧ P₀ * 2 ^ r ≤ q ∧ (q : ℝ) < 2 * (P₀ * 2 ^ r) := by
    intro r q hq
    simp only [PS, mem_filter] at hq
    obtain ⟨hqb, hqr⟩ := hq
    have hq₁ : P₀ ≤ q := exp_le_of_mem_band hqb
    have hqP : 1 ≤ (q : ℝ) / P₀ := (one_le_div hP₀).2 hq₁
    have hqP0 : 0 < (q : ℝ) / P₀ := by linarith
    have hl0 : 0 ≤ Real.logb 2 ((q : ℝ) / P₀) := Real.logb_nonneg one_lt_two hqP
    have h₁ : (r : ℝ) ≤ Real.logb 2 ((q : ℝ) / P₀) := by
      rw [← hqr]
      exact Nat.floor_le hl0
    have h₂ : Real.logb 2 ((q : ℝ) / P₀) < r + 1 := by
      rw [← hqr]
      exact Nat.lt_floor_add_one _
    rw [Real.le_logb_iff_rpow_le one_lt_two hqP0, Real.rpow_natCast, le_div_iff₀ hP₀] at h₁
    rw [Real.logb_lt_iff_lt_rpow one_lt_two hqP0, div_lt_iff₀ hP₀, Real.rpow_add two_pos,
      Real.rpow_natCast, Real.rpow_one] at h₂
    exact ⟨TypeII.band_prime hqb, by linarith, by linarith⟩
  have hmaps : ∀ q ∈ band x a₀, ρ q ∈ range (R + 1) := by
    intro q hq
    rw [mem_range, Nat.lt_succ_iff]
    have hq₁ : P₀ ≤ q := exp_le_of_mem_band hq
    have hq₂ : (q : ℝ) ≤ Real.exp (2 * L ^ a₀) := le_exp_of_mem_band hq
    have hqP0 : 0 < (q : ℝ) / P₀ := div_pos (by linarith) hP₀
    have h : (q : ℝ) / P₀ ≤ Real.exp (L ^ a₀) := by
      rw [div_le_iff₀ hP₀, ← Real.exp_add]
      convert hq₂ using 2
      ring
    refine Nat.floor_le_floor ?_
    rw [Real.logb]
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    calc Real.log ((q : ℝ) / P₀) ≤ Real.log (Real.exp (L ^ a₀)) := Real.log_le_log hqP0 h
      _ = L ^ a₀ := Real.log_exp _
  have hPr₁ : ∀ r : ℕ, Real.exp (L ^ alo) ≤ P₀ * 2 ^ r := fun r =>
    (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL ha₀.1)).trans
      (le_mul_of_one_le_right hP₀.le (one_le_pow₀ one_le_two))
  have hPr₂ : ∀ r ∈ range (R + 1), P₀ * 2 ^ r ≤ Real.exp (2 * L ^ ahi) := by
    intro r hr
    have hr' : r ≤ R := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have h₁ : (2 : ℝ) ^ r ≤ Real.exp (L ^ a₀) :=
      calc (2 : ℝ) ^ r ≤ 2 ^ R := pow_le_pow_right₀ one_le_two hr'
        _ = Real.exp (R * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
        _ ≤ Real.exp (L ^ a₀) := Real.exp_le_exp.2 hR
    have h₂ : L ^ a₀ ≤ L ^ ahi := Real.rpow_le_rpow_of_exponent_le hL ha₀.2
    calc P₀ * 2 ^ r ≤ P₀ * Real.exp (L ^ a₀) := mul_le_mul_of_nonneg_left h₁ hP₀.le
      _ = Real.exp (2 * L ^ a₀) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (2 * L ^ ahi) := Real.exp_le_exp.2 (by linarith)
  have hR3 : (R : ℝ) + 1 ≤ 3 * L := by
    have h₁ : L ^ a₀ ≤ L := by
      conv_rhs => rw [← Real.rpow_one L]
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    have h₂ : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h₃ : (R : ℝ) * (1 / 2) ≤ R * Real.log 2 :=
      mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg _)
    linarith
  have hdecomp : ∀ τ, labelPoly x d Y lam χ₁ τ =
      ∑ r ∈ range (R + 1), dyadPoly x d Y lam χ₁ (PS r) τ := by
    intro τ
    have h : labelPoly x d Y lam χ₁ τ =
        (Y : ℂ)⁻¹ * ∑ p ∈ d.labels x, labelTerm x d Y lam χ₁ τ (∏ i, p i) := rfl
    rw [h, sum_labels_succ, ← sum_fiberwise_of_maps_to hmaps, mul_sum]
    rfl
  set Eiso := (10584 + 4 * c₄ ^ 2 * |Ci|) * L ^ (-isolatedExp Dstar C)
  have hiso : ∀ r ∈ range (R + 1), ∀ ξ, ∫ τ in (-T)..T,
      (‖primePoly (P₀ * 2 ^ r) (PS r) χ₁ ξ τ‖ * ‖M τ * N τ‖) ^ 2 ≤ Eiso := by
    intro r hr ξ
    refine (hCi d hd hG (P₀ * 2 ^ r) (hPr₁ r) (hPr₂ r hr) (PS r) (hPS r) k χ₁ χ₃ ξ M hMc T
      (c₄ * L ^ (-twistExp Dstar C)) (10584 * L ^ (meanExp C + B)) hT hT2 hMε hmean).trans ?_
    have e₁ : L ^ (-(2 * sparseExp Dstar C)) * L ^ (meanExp C + B) =
        L ^ (-isolatedExp Dstar C - 2) := by
      rw [← Real.rpow_add hL0]
      congr 1
      simp only [sparseExp, B]
      ring
    have e₂ : (L ^ (-twistExp Dstar C)) ^ 2 * L ^ (2 * C + 1) =
        L ^ (-isolatedExp Dstar C - 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
      congr 1
      simp only [twistExp]
      push_cast
      ring
    have h₂ : L ^ (-isolatedExp Dstar C - 2) ≤ L ^ (-isolatedExp Dstar C) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    have h₃ : L ^ (-isolatedExp Dstar C - 3) ≤ L ^ (-isolatedExp Dstar C) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    have h₄ : 0 ≤ L ^ (-isolatedExp Dstar C - 3) := Real.rpow_nonneg hL0.le _
    calc L ^ (-(2 * sparseExp Dstar C)) * (10584 * L ^ (meanExp C + B)) +
          4 * (c₄ * L ^ (-twistExp Dstar C)) ^ 2 * (Ci * L ^ (2 * C + 1))
        = 10584 * (L ^ (-(2 * sparseExp Dstar C)) * L ^ (meanExp C + B)) +
            4 * c₄ ^ 2 * (Ci * ((L ^ (-twistExp Dstar C)) ^ 2 * L ^ (2 * C + 1))) := by ring
      _ = 10584 * L ^ (-isolatedExp Dstar C - 2) +
            4 * c₄ ^ 2 * (Ci * L ^ (-isolatedExp Dstar C - 3)) := by rw [e₁, e₂]
      _ ≤ 10584 * L ^ (-isolatedExp Dstar C) +
            4 * c₄ ^ 2 * (|Ci| * L ^ (-isolatedExp Dstar C)) := add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num))
            (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self Ci) h₃ h₄ (abs_nonneg _))
              (by positivity))
      _ = Eiso := by ring
  have hdyad : ∀ r ∈ range (R + 1), ∫ τ in (-T)..T,
      (‖dyadPoly x d Y lam χ₁ (PS r) τ‖ * ‖M τ * N τ‖) ^ 2 ≤ 8 ^ 2 * Wg ^ 2 * Eiso := by
    intro r hr
    have hP : 1 ≤ P₀ * 2 ^ r :=
      (Real.one_le_exp hLa).trans (le_mul_of_one_le_right hP₀.le (one_le_pow₀ one_le_two))
    have hPS0 : ∀ q ∈ PS r, q ≠ 0 := fun q hq => (hPS r q hq).1.ne_zero
    have hcont : Continuous (Function.uncurry fun ξ τ =>
        ‖primePoly (P₀ * 2 ^ r) (PS r) χ₁ ξ τ‖ * ‖M τ * N τ‖) := by
      have h₁ := continuous_primePoly (P := P₀ * 2 ^ r) hPS0 χ₁
      have h₂ : Continuous fun z : ℝ × ℝ => M z.2 * N z.2 :=
        (hMc.comp continuous_snd).mul (hNc.comp continuous_snd)
      have h₃ := h₁.norm.mul h₂.norm
      exact h₃
    refine integral_sq_le_of_le_integral (by linarith) hgi.norm (fun ξ => norm_nonneg _) hcont
      (fun ξ τ => by positivity) (M := 2 * Mb) (fun ξ τ => ?_) (hiso r hr)
      (fun τ => by positivity) (fun τ => ?_)
    · exact mul_le_mul (norm_primePoly_le_two hP (hPS r) χ₁ ξ τ) (hMb τ) (norm_nonneg _)
        zero_le_two
    · have h := norm_dyadPoly_le hY hP hV' (hPS r) hgi hgm χ₁ τ
      calc ‖dyadPoly x d Y lam χ₁ (PS r) τ‖ * ‖M τ * N τ‖
          ≤ (8 * ∫ ξ, ‖gm ξ‖ * ‖primePoly (P₀ * 2 ^ r) (PS r) χ₁ ξ τ‖) * ‖M τ * N τ‖ :=
            mul_le_mul_of_nonneg_right h (norm_nonneg _)
        _ = 8 * ∫ ξ, ‖gm ξ‖ * (‖primePoly (P₀ * 2 ^ r) (PS r) χ₁ ξ τ‖ * ‖M τ * N τ‖) := by
            rw [mul_assoc, ← integral_mul_const]
            congr 2
            ext ξ
            ring
  have hDc : ∀ r ∈ range (R + 1), Continuous (dyadPoly x d Y lam χ₁ (PS r)) := fun r _ =>
    continuous_dyadPoly x d Y lam χ₁ fun q hq => (hPS r q hq).1.ne_zero
  have hMNc : Continuous fun τ => ‖M τ * N τ‖ := (hMc.mul hNc).norm
  have hpt : ∀ τ, ‖labelPoly x d Y lam χ₁ τ * M τ * N τ‖ ^ 2 ≤ (R + 1) *
      ∑ r ∈ range (R + 1), (‖dyadPoly x d Y lam χ₁ (PS r) τ‖ * ‖M τ * N τ‖) ^ 2 := by
    intro τ
    rw [mul_assoc, norm_mul, hdecomp τ]
    calc (‖∑ r ∈ range (R + 1), dyadPoly x d Y lam χ₁ (PS r) τ‖ * ‖M τ * N τ‖) ^ 2
        ≤ (∑ r ∈ range (R + 1), ‖dyadPoly x d Y lam χ₁ (PS r) τ‖ * ‖M τ * N τ‖) ^ 2 := by
          rw [← sum_mul]
          gcongr
          exact norm_sum_le _ _
      _ ≤ #(range (R + 1)) * ∑ r ∈ range (R + 1),
            (‖dyadPoly x d Y lam χ₁ (PS r) τ‖ * ‖M τ * N τ‖) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (R + 1) * ∑ r ∈ range (R + 1),
            (‖dyadPoly x d Y lam χ₁ (PS r) τ‖ * ‖M τ * N τ‖) ^ 2 := by
          rw [card_range]
          push_cast
          ring
  have hLHS : Continuous fun τ => ‖labelPoly x d Y lam χ₁ τ * M τ * N τ‖ ^ 2 := by
    have e : (fun τ => labelPoly x d Y lam χ₁ τ) =
        fun τ => ∑ r ∈ range (R + 1), dyadPoly x d Y lam χ₁ (PS r) τ := funext hdecomp
    have h : Continuous fun τ => labelPoly x d Y lam χ₁ τ := by
      rw [e]
      exact continuous_finsetSum _ hDc
    exact ((h.mul hMc).mul hNc).norm.pow 2
  have hterm : ∀ r ∈ range (R + 1), Continuous fun τ =>
      (‖dyadPoly x d Y lam χ₁ (PS r) τ‖ * ‖M τ * N τ‖) ^ 2 := fun r hr =>
    ((hDc r hr).norm.mul hMNc).pow 2
  have hRHS : Continuous fun τ => ((R : ℝ) + 1) *
      ∑ r ∈ range (R + 1), (‖dyadPoly x d Y lam χ₁ (PS r) τ‖ * ‖M τ * N τ‖) ^ 2 :=
    continuous_const.mul (continuous_finsetSum _ hterm)
  have hpow : L ^ 2 * (L ^ (2 * A₀)) ^ 2 * L ^ (-isolatedExp Dstar C) ≤
      L ^ (-energyExp Dstar C) := by
    rw [← Real.rpow_natCast (L ^ (2 * A₀)) 2, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast L 2,
      ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    apply Real.rpow_le_rpow_of_exponent_le hL
    simp only [isolatedExp, A₀]
    push_cast
    linarith
  calc ∫ τ in (-T)..T, ‖labelPoly x d Y lam χ₁ τ * M τ * N τ‖ ^ 2
      ≤ ∫ τ in (-T)..T, ((R : ℝ) + 1) *
          ∑ r ∈ range (R + 1), (‖dyadPoly x d Y lam χ₁ (PS r) τ‖ * ‖M τ * N τ‖) ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) (hLHS.intervalIntegrable _ _)
          (hRHS.intervalIntegrable _ _) fun τ _ => hpt τ
    _ = ((R : ℝ) + 1) * ∑ r ∈ range (R + 1), ∫ τ in (-T)..T,
          (‖dyadPoly x d Y lam χ₁ (PS r) τ‖ * ‖M τ * N τ‖) ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
          fun r hr => (hterm r hr).intervalIntegrable _ _]
    _ ≤ ((R : ℝ) + 1) * ∑ r ∈ range (R + 1), 8 ^ 2 * Wg ^ 2 * Eiso := by
        gcongr with r hr
        exact hdyad r hr
    _ = ((R : ℝ) + 1) ^ 2 * (64 * Wg ^ 2 * Eiso) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (3 * L) ^ 2 * (64 * (|Cg| * (9 * L ^ (2 * A₀))) ^ 2 * Eiso) := by gcongr
    _ = 46656 * Cg ^ 2 * (10584 + 4 * c₄ ^ 2 * |Ci|) *
          (L ^ 2 * (L ^ (2 * A₀)) ^ 2 * L ^ (-isolatedExp Dstar C)) := by
        rw [mul_pow |Cg|, sq_abs]
        ring
    _ ≤ 46656 * Cg ^ 2 * (10584 + 4 * c₄ ^ 2 * |Ci|) * L ^ (-energyExp Dstar C) := by
        gcongr
theorem eventually_energy_le {C CX alo ahi Dstar g c₄ cG: ℝ} (hC: 0 < C) (hD: 0 < Dstar)
    (hCX : 1 ≤ CX) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      TwistBound (arcExp Dstar C) (freqExp Dstar C) (twistExp Dstar C) c₄ x d →
      KernelBound (freqExp Dstar C) cG x d →
      ∀ (j : ℕ) (lam : ℝ), |lam| ≤ 2 * Real.log x ^ arcExp Dstar C →
      ∀ (k : ℕ), 1 ≤ k → (k : ℝ) ≤ Real.log x ^ arcExp Dstar C →
      ∀ χ₁ χ₂ χ₃ : DirichletCharacter ℂ k,
        ∫ τ in (-(d.X * Real.log x ^ freqExp Dstar C))..(d.X * Real.log x ^ freqExp Dstar C),
            ‖labelPoly x d (2 ^ j) lam χ₁ τ * markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ‖ ^ 2 ≤
          C₀ * Real.log x ^ (-energyExp Dstar C) := by
  cases K with
  | zero =>
    refine ⟨0, Eventually.of_forall fun x d _ _ _ j lam _ k _ _ χ₁ χ₂ χ₃ => ?_⟩
    have hη : dyadicBump (1 / (2 : ℝ) ^ j) = 0 := by
      have h : (1 : ℝ) / 2 ^ j ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
      unfold dyadicBump
      rw [smoothTransition.zero_of_nonpos (by linarith),
        smoothTransition.zero_of_nonpos (by linarith), sub_zero]
    have h : ∀ τ, labelPoly x d (2 ^ j) lam χ₁ τ = 0 := by
      intro τ
      unfold labelPoly
      rw [sum_eq_zero fun p _ => ?_, mul_zero]
      simp only [Fin.prod_univ_zero, Nat.cast_one, hη, zero_mul, Complex.ofReal_zero]
    simp [h]
  | succ K => exact eventually_energy_le_succ hC hD hCX halo hahi
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open MeasureTheory Finset Real
variable {K: ℕ}
def sideSet (x: ℝ) (d: Data K): Finset ((Fin K → ℕ) × ℕ × ℕ) :=
  d.labels x ×ˢ (d.mRange ×ˢ d.nRange)
def sideLabel (u: (Fin K → ℕ) × ℕ × ℕ): ℕ := ∏ i, u.1 i
def sideProd (u: (Fin K → ℕ) × ℕ × ℕ): ℕ := sideLabel u * u.2.1 * u.2.2
def sideCoeff (x: ℝ) (d: Data K) (Y: ℝ) (u: (Fin K → ℕ) × ℕ × ℕ): ℂ :=
  ((dyadicBump (sideLabel u / Y) * (d.bandMass x)⁻¹ : ℝ) : ℂ) * d.α u.2.1 * d.β u.2.2
def arcSet (A₀ x: ℝ): Finset (Σ _: ℕ, ℕ) :=
  (Icc 1 ⌊Real.log x ^ A₀⌋₊).sigma fun k => (range k).filter fun h => Nat.Coprime h k
def arcTerm (x: ℝ) (d: Data K) (Y: ℝ) (k h: ℕ) (θ: ℝ): ℂ :=
  ∑ v ∈ sideSet x d, ∑ u ∈ sideSet x d, sideCoeff x d Y u * star (sideCoeff x d Y v) *
    ((plateau ((((sideProd u : ℤ) - sideProd v : ℤ) : ℝ) / Y) : ℂ) *
      Complex.exp (2 * π * Complex.I * ((((h : ℝ) / k + θ) *
        ((((sideProd u : ℤ) - sideProd v) - sideLabel u + sideLabel v : ℤ) : ℝ) : ℝ) : ℂ)))
def arcPhase (k h: ℕ) [NeZero k] (A B C: ZMod k): ℂ :=
  (ZMod.toCircle ((h : ZMod k) * (A * B * C - A)) : ℂ)
def sidePhase (x: ℝ) (d: Data K) (Y lam: ℝ) (k h: ℕ) [NeZero k]
    (u : (Fin K → ℕ) × ℕ × ℕ) : ℂ :=
  sideCoeff x d Y u * Complex.exp (-(2 * π * Complex.I * ((lam * sideLabel u / Y : ℝ) : ℂ))) *
    arcPhase k h (sideLabel u) u.2.1 u.2.2
def sidePoly (x: ℝ) (d: Data K) (Y lam: ℝ) (k h: ℕ) [NeZero k] (τ: ℝ): ℂ :=
  ∑ u ∈ sideSet x d, sidePhase x d Y lam k h u *
    ((sideProd u / (d.X * Y) : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I)
theorem majorSquare_eq_sum_side (A₀ x: ℝ) (d: Data K) (Y: ℝ) :
    majorSquare A₀ x d Y = ∑ v ∈ sideSet x d, ∑ u ∈ sideSet x d,
      sideCoeff x d Y u * star (sideCoeff x d Y v) *
        majorWeight A₀ x Y ((sideProd u : ℤ) - sideProd v) (sideLabel v) (sideLabel u) := by
  unfold majorSquare
  rw [Finset.mul_sum, sideSet, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => ?_
  simp only [sideCoeff, sideProd, sideLabel, star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring
private theorem sum_sum_mul_sum_integral {ι κ: Type*} (S: Finset ι) (P: Finset κ)
    (c : ι → ι → ℂ) (f : ι → ι → κ → ℝ → ℂ) (hf : ∀ u v kh, Continuous (f u v kh)) (a b : ℝ) :
    ∑ v ∈ S, ∑ u ∈ S, c u v * ∑ kh ∈ P, ∫ θ in a..b, f u v kh θ =
      ∑ kh ∈ P, ∫ θ in a..b, ∑ v ∈ S, ∑ u ∈ S, c u v * f u v kh θ := by
  calc ∑ v ∈ S, ∑ u ∈ S, c u v * ∑ kh ∈ P, ∫ θ in a..b, f u v kh θ
      = ∑ v ∈ S, ∑ u ∈ S, ∑ kh ∈ P, ∫ θ in a..b, c u v * f u v kh θ := by
        simp_rw [Finset.mul_sum, intervalIntegral.integral_const_mul]
    _ = ∑ kh ∈ P, ∑ v ∈ S, ∑ u ∈ S, ∫ θ in a..b, c u v * f u v kh θ := by
        rw [Finset.sum_congr rfl fun v _ => Finset.sum_comm, Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun kh _ => ?_
        rw [intervalIntegral.integral_finsetSum fun v _ =>
          (continuous_finsetSum _ fun u _ => (hf u v kh).const_mul _).intervalIntegrable _ _]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [intervalIntegral.integral_finsetSum fun u _ =>
          ((hf u v kh).const_mul _).intervalIntegrable _ _]
theorem majorSquare_eq_sum_arcs (A₀ x: ℝ) (d: Data K) (Y: ℝ) :
    majorSquare A₀ x d Y = ∑ kh ∈ arcSet A₀ x,
      ∫ θ in (-(2 * Real.log x ^ A₀ / Y))..(2 * Real.log x ^ A₀ / Y),
        arcTerm x d Y kh.1 kh.2 θ := by
  have hW : ∀ t a b : ℤ, majorWeight A₀ x Y t a b = ∑ kh ∈ arcSet A₀ x,
      ∫ θ in (-(2 * Real.log x ^ A₀ / Y))..(2 * Real.log x ^ A₀ / Y),
        (plateau (t / Y) : ℂ) * Complex.exp (2 * π * Complex.I *
          ((((kh.2 : ℝ) / kh.1 + θ) * ((t - b + a : ℤ) : ℝ) : ℝ) : ℂ)) := by
    intro t a b
    rw [majorWeight, arcIntegral, arcSet, Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← intervalIntegral.integral_const_mul]
  rw [majorSquare_eq_sum_side]
  simp only [hW]
  exact sum_sum_mul_sum_integral _ _ _ _ (fun u v kh => by fun_prop) _ _
private theorem arcs_norm_cpow_imag {w: ℝ} (hw: 0 < w) (τ: ℝ) :
    ‖(w : ℂ) ^ ((τ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hw]
  simp
private theorem star_ofReal_cpow_neg_mul_I {w: ℝ} (hw: 0 < w) (τ: ℝ) :
    star ((w : ℂ) ^ (((-τ : ℝ) : ℂ) * Complex.I)) = (w : ℂ) ^ ((τ : ℂ) * Complex.I) := by
  have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  rw [Complex.cpow_def_of_ne_zero hw', Complex.cpow_def_of_ne_zero hw', Complex.star_def,
    ← Complex.exp_conj, ← Complex.ofReal_log hw.le]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring
private theorem continuous_ofReal_cpow_mul_I {w: ℝ} (hw: 0 < w) :
    Continuous fun τ : ℝ => (w : ℂ) ^ ((τ : ℂ) * Complex.I) :=
  (Complex.continuous_ofReal.mul continuous_const).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.2 hw.ne'))
private theorem arcPhase_natCast (k h: ℕ) [NeZero k] {a m n N: ℕ} (hN: a * m * n = N) :
    arcPhase k h a m n = Complex.exp (2 * π * Complex.I * ((h * ((N : ℤ) - a) : ℤ) : ℂ) / k) := by
  rw [arcPhase, ← ZMod.toCircle_intCast, ← hN]
  push_cast
  rfl
private theorem sidePhase_mul_star_mul_plateauTwist (x: ℝ) (d: Data K) {Y: ℝ} (hY: Y ≠ 0)
    (hX : d.X ≠ 0) (lam : ℝ) (k h : ℕ) [NeZero k] (u v : (Fin K → ℕ) × ℕ × ℕ) :
    sidePhase x d Y lam k h u * star (sidePhase x d Y lam k h v) *
        plateauTwist lam (d.X * ((sideProd u : ℝ) / (d.X * Y) - (sideProd v : ℝ) / (d.X * Y))) =
      sideCoeff x d Y u * star (sideCoeff x d Y v) *
        ((plateau ((((sideProd u : ℤ) - sideProd v : ℤ) : ℝ) / Y) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((((h : ℝ) / k + lam / Y) *
            ((((sideProd u : ℤ) - sideProd v) - sideLabel u + sideLabel v : ℤ) : ℝ) : ℝ) :
              ℂ))) := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  have hy : d.X * ((sideProd u : ℝ) / (d.X * Y) - (sideProd v : ℝ) / (d.X * Y)) =
      (((sideProd u : ℤ) - sideProd v : ℤ) : ℝ) / Y := by
    push_cast
    field_simp
  unfold sidePhase plateauTwist
  rw [hy, arcPhase_natCast k h (N := sideProd u) rfl, arcPhase_natCast k h (N := sideProd v) rfl]
  have key : Complex.exp (-(2 * π * Complex.I * ((lam * sideLabel u / Y : ℝ) : ℂ))) *
      star (Complex.exp (-(2 * π * Complex.I * ((lam * sideLabel v / Y : ℝ) : ℂ)))) *
      Complex.exp (2 * π * Complex.I * ((h * ((sideProd u : ℤ) - sideLabel u) : ℤ) : ℂ) / k) *
      star (Complex.exp (2 * π * Complex.I *
        ((h * ((sideProd v : ℤ) - sideLabel v) : ℤ) : ℂ) / k)) *
      Complex.exp (2 * π * Complex.I *
        ((lam * ((((sideProd u : ℤ) - sideProd v : ℤ) : ℝ) / Y) : ℝ) : ℂ)) =
      Complex.exp (2 * π * Complex.I * ((((h : ℝ) / k + lam / Y) *
        ((((sideProd u : ℤ) - sideProd v) - sideLabel u + sideLabel v : ℤ) : ℝ) : ℝ) : ℂ)) := by
    simp only [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_neg, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      map_intCast, map_natCast]
    push_cast
    field_simp
    ring
  rw [star_mul', star_mul', ← key]
  ring
theorem arcTerm_eq_integral {x Y: ℝ} {d: Data K} (hY: 0 < Y) (hX: 0 < d.X) (k h: ℕ)
    [NeZero k] (lam : ℝ) {Kf : ℝ × ℝ → ℂ} (hKi : Integrable Kf)
    (hK : ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      plateauTwist lam (d.X * (w - w')) =
        ∫ q : ℝ × ℝ, Kf q * (w : ℂ) ^ ((q.1 : ℂ) * Complex.I) *
          (w' : ℂ) ^ ((q.2 : ℂ) * Complex.I))
    (hsupp : ∀ u ∈ sideSet x d, sideCoeff x d Y u ≠ 0 →
      1 ≤ (sideProd u : ℝ) / (d.X * Y) ∧ (sideProd u : ℝ) / (d.X * Y) ≤ 16)
    (hpos : ∀ u ∈ sideSet x d, 0 < sideProd u) :
    arcTerm x d Y k h (lam / Y) =
      ∫ q : ℝ × ℝ, Kf q * (sidePoly x d Y lam k h q.1 * star (sidePoly x d Y lam k h (-q.2))) := by
  set w : (Fin K → ℕ) × ℕ × ℕ → ℝ := fun u => (sideProd u : ℝ) / (d.X * Y) with hw
  have hw0 : ∀ u ∈ sideSet x d, 0 < w u := fun u hu =>
    div_pos (Nat.cast_pos.2 (hpos u hu)) (mul_pos hX hY)
  set φ := sidePhase x d Y lam k h with hφ
  set F : (Fin K → ℕ) × ℕ × ℕ → (Fin K → ℕ) × ℕ × ℕ → ℝ × ℝ → ℂ := fun u v q =>
    Kf q * (φ u * (w u : ℂ) ^ ((q.1 : ℂ) * Complex.I) *
      (star (φ v) * (w v : ℂ) ^ ((q.2 : ℂ) * Complex.I))) with hF
  have hexp : ∀ q : ℝ × ℝ,
      Kf q * (sidePoly x d Y lam k h q.1 * star (sidePoly x d Y lam k h (-q.2))) =
        ∑ v ∈ sideSet x d, ∑ u ∈ sideSet x d, F u v q := by
    intro q
    simp only [sidePoly, star_sum, star_mul']
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [star_ofReal_cpow_neg_mul_I (w := (sideProd v : ℝ) / (d.X * Y)) (hw0 v hv)]
  have hFi : ∀ u ∈ sideSet x d, ∀ v ∈ sideSet x d, Integrable (F u v) := by
    intro u hu v hv
    refine hKi.mul_bdd (c := ‖φ u‖ * ‖φ v‖) ?_ (Filter.Eventually.of_forall fun q => ?_)
    · exact ((continuous_const.mul ((continuous_ofReal_cpow_mul_I (hw0 u hu)).comp
        continuous_fst)).mul (continuous_const.mul ((continuous_ofReal_cpow_mul_I
          (hw0 v hv)).comp continuous_snd))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, arcs_norm_cpow_imag (hw0 u hu),
        arcs_norm_cpow_imag (hw0 v hv), norm_star, mul_one, mul_one]
  rw [show (fun q : ℝ × ℝ => Kf q * (sidePoly x d Y lam k h q.1 *
      star (sidePoly x d Y lam k h (-q.2)))) = fun q => ∑ v ∈ sideSet x d,
        ∑ u ∈ sideSet x d, F u v q from funext hexp,
    integral_finsetSum _ fun v hv => integrable_finsetSum _ fun u hu => hFi u hu v hv]
  unfold arcTerm
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [integral_finsetSum _ fun u hu => hFi u hu v hv]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hFc : ∀ q, F u v q = φ u * star (φ v) *
      (Kf q * (w u : ℂ) ^ ((q.1 : ℂ) * Complex.I) * (w v : ℂ) ^ ((q.2 : ℂ) * Complex.I)) :=
    fun q => by simp only [hF]; ring
  simp only [hFc]
  rw [integral_const_mul]
  by_cases hc : sideCoeff x d Y u = 0 ∨ sideCoeff x d Y v = 0
  · have hφ0 : φ u * star (φ v) = 0 := by
      rcases hc with hc | hc
      · simp [hφ, sidePhase, hc]
      · simp [hφ, sidePhase, hc]
    have hc0 : sideCoeff x d Y u * star (sideCoeff x d Y v) = 0 := by
      rcases hc with hc | hc <;> simp [hc]
    rw [hφ0, hc0, zero_mul, zero_mul]
  · push Not at hc
    obtain ⟨hu₁, hu₂⟩ := hsupp u hu hc.1
    obtain ⟨hv₁, hv₂⟩ := hsupp v hv hc.2
    rw [← hK _ _ hu₁ hu₂ hv₁ hv₂, hφ,
      sidePhase_mul_star_mul_plateauTwist x d hY.ne' hX.ne' lam k h u v]
private theorem ofReal_div_cpow_mul_I {a b: ℝ} (ha: 0 < a) (hb: 0 < b) (τ: ℝ) :
    ((a / b : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I) =
      (a : ℂ) ^ ((τ : ℂ) * Complex.I) * ((b : ℂ) ^ ((τ : ℂ) * Complex.I))⁻¹ := by
  rw [div_eq_mul_inv, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg ha.le (inv_nonneg.2 hb.le), Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hb.le]; exact Real.pi_pos.ne)]
private theorem sum_side_eq_mul (x: ℝ) (d: Data K) {Y: ℝ} (hY: Y ≠ 0) (hHm: d.Hm ≠ 0)
    (hHn : d.Hn ≠ 0) (lam : ℝ) {k : ℕ} (χ₁ χ₂ χ₃ : DirichletCharacter ℂ k) (τ : ℝ) :
    ∑ u ∈ sideSet x d, sideCoeff x d Y u *
        Complex.exp (-(2 * π * Complex.I * ((lam * sideLabel u / Y : ℝ) : ℂ))) *
        (χ₁ (sideLabel u) * χ₂ u.2.1 * χ₃ u.2.2) *
        ((sideProd u : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I) =
      (Y : ℂ) * labelPoly x d Y lam χ₁ τ * ((d.Hm : ℂ) * markedPoly d χ₂ τ) *
        ((d.Hn : ℂ) * unmarkedPoly d χ₃ τ) := by
  simp only [labelPoly, markedPoly, unmarkedPoly]
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hY),
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hHm),
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hHn), Finset.sum_mul_sum, Finset.sum_mul,
    sideSet, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [sideCoeff, sideLabel, sideProd]
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]
  ring
theorem norm_sidePoly_le {x Y: ℝ} {d: Data K} (hY: 0 < Y) (hHm: 0 < d.Hm) (hHn: 0 < d.Hn)
    (k h : ℕ) [NeZero k] (lam : ℝ)
    (hunit : ∀ u ∈ sideSet x d, sideCoeff x d Y u ≠ 0 →
      IsUnit (sideLabel u : ZMod k) ∧ IsUnit (u.2.1 : ZMod k) ∧ IsUnit (u.2.2 : ZMod k))
    (hpos : ∀ u ∈ sideSet x d, 0 < sideProd u) (τ : ℝ) :
    ‖sidePoly x d Y lam k h τ‖ ≤ d.X * Y *
      ∑ χ : DirichletCharacter ℂ k × DirichletCharacter ℂ k × DirichletCharacter ℂ k,
        ‖labelPoly x d Y lam χ.1 τ * markedPoly d χ.2.1 τ * unmarkedPoly d χ.2.2 τ‖ := by
  have hXY : 0 < d.X * Y := mul_pos (mul_pos hHm hHn) hY
  obtain ⟨c, hc, hexp⟩ := exists_dirichletCharacter_expansion (arcPhase k h)
    fun a b c' => by rw [arcPhase, Circle.norm_coe]
  set z : ℂ := (τ : ℂ) * Complex.I with hz
  have h₁ : sidePoly x d Y lam k h τ = (((d.X * Y : ℝ) : ℂ) ^ z)⁻¹ *
      ∑ u ∈ sideSet x d, sidePhase x d Y lam k h u * ((sideProd u : ℕ) : ℂ) ^ z := by
    rw [sidePoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [ofReal_div_cpow_mul_I (Nat.cast_pos.2 (hpos u hu)) hXY, Complex.ofReal_natCast]
    ring
  have h₂ : ∑ u ∈ sideSet x d, sidePhase x d Y lam k h u * ((sideProd u : ℕ) : ℂ) ^ z =
      ∑ χ : DirichletCharacter ℂ k × DirichletCharacter ℂ k × DirichletCharacter ℂ k,
        c χ.1 χ.2.1 χ.2.2 * ((Y : ℂ) * labelPoly x d Y lam χ.1 τ *
          ((d.Hm : ℂ) * markedPoly d χ.2.1 τ) * ((d.Hn : ℂ) * unmarkedPoly d χ.2.2 τ)) := by
    simp only [← sum_side_eq_mul x d hY.ne' hHm.ne' hHn.ne' lam, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Fintype.sum_prod_type]
    by_cases hcu : sideCoeff x d Y u = 0
    · simp [sidePhase, hcu]
    obtain ⟨hu₁, hu₂, hu₃⟩ := hunit u hu hcu
    rw [sidePhase, hexp _ _ _ hu₁ hu₂ hu₃]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ₁ _ => Finset.sum_congr rfl fun χ₂ _ =>
      Finset.sum_congr rfl fun χ₃ _ => ?_
    ring
  rw [h₁, h₂, norm_mul, norm_inv, hz, arcs_norm_cpow_imag hXY, inv_one, one_mul,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
  have hprod : (Y : ℂ) * labelPoly x d Y lam χ.1 τ * ((d.Hm : ℂ) * markedPoly d χ.2.1 τ) *
      ((d.Hn : ℂ) * unmarkedPoly d χ.2.2 τ) = ((d.X * Y : ℝ) : ℂ) *
        (labelPoly x d Y lam χ.1 τ * markedPoly d χ.2.1 τ * unmarkedPoly d χ.2.2 τ) := by
    unfold Data.X
    push_cast
    ring
  rw [norm_mul, hprod, norm_mul, Complex.norm_real, Real.norm_of_nonneg hXY.le]
  exact mul_le_of_le_one_left (by positivity) (hc _ _ _)
end Erdos408.OneSided
end
end

section
namespace Erdos408.OneSided
open MeasureTheory Real
private theorem integrable_inv_one_add_abs_div_sq {X: ℝ} (hX: 0 < X) :
    Integrable fun τ : ℝ => ((1 + |τ| / X) ^ 2)⁻¹ := by
  refine (integrable_inv_one_add_sq.comp_div hX.ne').mono' ?_
    (Filter.Eventually.of_forall fun τ => ?_)
  · exact (Continuous.inv₀ (show Continuous (fun τ : ℝ => (1 + |τ| / X) ^ 2) by fun_prop) (fun τ => by change (1 + |τ| / X) ^ 2 ≠ 0; positivity)).aestronglyMeasurable
  · have ha : 0 ≤ |τ| / X := by positivity
    have hsq : (τ / X) ^ 2 = (|τ| / X) ^ 2 := by rw [div_pow, div_pow, sq_abs]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine inv_anti₀ (by positivity) ?_
    rw [hsq]
    nlinarith
private theorem integrable_inv_one_add_abs_sqFromRegions :
    Integrable fun u : ℝ => ((1 + |u|) ^ 2)⁻¹ := by
  simpa using integrable_inv_one_add_abs_div_sq one_pos
private theorem integral_inv_one_add_abs_sq_le: ∫ u: ℝ, ((1 + |u|) ^ 2)⁻¹ ≤ π := by
  rw [← integral_univ_inv_one_add_sq]
  refine integral_mono integrable_inv_one_add_abs_sqFromRegions integrable_inv_one_add_sq fun u => ?_
  refine inv_anti₀ (by positivity) ?_
  rw [← sq_abs u]
  nlinarith [abs_nonneg u]
private theorem integral_Icc_eq_intervalIntegral (f: ℝ → ℝ) {T: ℝ} (hT: 0 ≤ T) :
    ∫ τ in Set.Icc (-T) T, f τ = ∫ τ in (-T)..T, f τ := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
theorem integral_Ioi_mul_le {f: ℝ → ℝ} (hf: Continuous f) (hf0: ∀ τ, 0 ≤ f τ) {F₀: ℝ}
    (hfF : ∀ τ, f τ ≤ F₀) {X T M : ℝ} (hX : 0 < X) (hXT : X ≤ T)
    (hM : ∀ a b, a ≤ b → ∫ τ in a..b, f τ ≤ M * (1 + (b - a) / X)) :
    ∫ τ in Set.Ioi T, ((1 + |τ| / X) ^ 2)⁻¹ * f τ ≤ 4 * M * X / T := by
  have hT : 0 < T := hX.trans_le hXT
  have hM0 : 0 ≤ M := by
    have h := hM T T le_rfl
    rw [intervalIntegral.integral_same, sub_self, zero_div, add_zero, mul_one] at h
    exact h
  set g : ℝ → ℝ := fun τ => ((1 + |τ| / X) ^ 2)⁻¹ * f τ with hg
  have hgc : Continuous g := (Continuous.inv₀ (show Continuous (fun τ : ℝ => (1 + |τ| / X) ^ 2) by fun_prop) (fun τ => by change (1 + |τ| / X) ^ 2 ≠ 0; positivity)).mul hf
  have hgi : Integrable g := by
    refine ((integrable_inv_one_add_abs_div_sq hX).mul_const F₀).mono'
      hgc.aestronglyMeasurable (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hf0 τ))]
    exact mul_le_mul_of_nonneg_left (hfF τ) (by positivity)
  set s : ℕ → Set ℝ := fun j => Set.Ico (2 ^ j * T) (2 ^ (j + 1) * T) with hs
  have hcover : (⋃ j, s j) = Set.Ici T := by
    ext τ
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici, hs]
    constructor
    · rintro ⟨j, hj, -⟩
      exact (le_mul_of_one_le_left hT.le (one_le_pow₀ one_le_two)).trans hj
    · intro hτ
      obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div hT).2 hτ) one_lt_two
      exact ⟨j, (le_div_iff₀ hT).1 hj, (div_lt_iff₀ hT).1 hj'⟩
  have hdisj : Pairwise (Function.onFun Disjoint s) := by
    have hle : ∀ i j : ℕ, i < j → (2 : ℝ) ^ (i + 1) * T ≤ 2 ^ j * T := fun i j hij =>
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hT.le
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro τ hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [hle i j h, hi.2, hj.1]
    · linarith [hle j i h, hi.1, hj.2]
  have hsum := hasSum_integral_iUnion (fun j => measurableSet_Ico) hdisj
    (by rw [hcover]; exact hgi.integrableOn)
  rw [hcover, integral_Ici_eq_integral_Ioi] at hsum
  refine hasSum_le (fun j => ?_) hsum (hasSum_geometric_two' (4 * M * X / T))
  set P : ℝ := 2 ^ j * T with hP
  have hP0 : 0 < P := by positivity
  have hXP : X ≤ P := hXT.trans (le_mul_of_one_le_left hT.le (one_le_pow₀ one_le_two))
  have hlen : 2 ^ (j + 1) * T - P = P := by rw [hP, pow_succ]; ring
  have hpt : ∀ τ ∈ s j, g τ ≤ (X / P) ^ 2 * f τ := by
    intro τ hτ
    have h1 : P / X ≤ 1 + |τ| / X := by
      rw [abs_of_pos (hP0.trans_le hτ.1)]
      have := div_le_div_of_nonneg_right hτ.1 hX.le
      linarith
    refine mul_le_mul_of_nonneg_right ?_ (hf0 τ)
    calc ((1 + |τ| / X) ^ 2)⁻¹ ≤ ((P / X) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 2)
      _ = (X / P) ^ 2 := by rw [← inv_pow, inv_div]
  calc ∫ τ in s j, g τ ≤ ∫ τ in s j, (X / P) ^ 2 * f τ :=
        setIntegral_mono_on hgi.integrableOn
          ((hf.const_mul _).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self) measurableSet_Ico
          hpt
    _ = (X / P) ^ 2 * ∫ τ in P..(2 ^ (j + 1) * T), f τ := by
        rw [integral_const_mul, integral_Ico_eq_integral_Ioc,
          intervalIntegral.integral_of_le (by linarith)]
    _ ≤ (X / P) ^ 2 * (M * (1 + P / X)) := by
        gcongr
        have h := hM P (2 ^ (j + 1) * T) (by linarith)
        rwa [hlen] at h
    _ ≤ (X / P) ^ 2 * (M * (2 * P / X)) := by
        gcongr
        have h1 : 1 ≤ P / X := (one_le_div hX).2 hXP
        have h2 : 2 * P / X = P / X + P / X := by ring
        linarith
    _ = 4 * M * X / T / 2 / 2 ^ j := by
        rw [hP]
        field_simp
        ring
theorem integral_compl_Icc_mul_le {f: ℝ → ℝ} (hf: Continuous f) (hf0: ∀ τ, 0 ≤ f τ)
    {F₀ : ℝ} (hfF : ∀ τ, f τ ≤ F₀) {X T M : ℝ} (hX : 0 < X) (hXT : X ≤ T)
    (hM : ∀ a b, a ≤ b → ∫ τ in a..b, f τ ≤ M * (1 + (b - a) / X)) :
    ∫ τ in (Set.Icc (-T) T)ᶜ, ((1 + |τ| / X) ^ 2)⁻¹ * f τ ≤ 8 * M * X / T := by
  have hgi : Integrable fun τ => ((1 + |τ| / X) ^ 2)⁻¹ * f τ := by
    refine ((integrable_inv_one_add_abs_div_sq hX).mul_const F₀).mono'
      ((Continuous.inv₀ (show Continuous (fun τ : ℝ => (1 + |τ| / X) ^ 2) by fun_prop) (fun τ => by change (1 + |τ| / X) ^ 2 ≠ 0; positivity)).mul hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hf0 τ))]
    exact mul_le_mul_of_nonneg_left (hfF τ) (by positivity)
  have hcompl : (Set.Icc (-T) T)ᶜ = Set.Iio (-T) ∪ Set.Ioi T := by
    ext τ
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) := by
    rw [Set.disjoint_left]
    intro τ h₁ h₂
    rw [Set.mem_Iio] at h₁
    rw [Set.mem_Ioi] at h₂
    linarith [hX.trans_le hXT]
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hgi.integrableOn hgi.integrableOn]
  have hl : ∫ τ in Set.Iio (-T), ((1 + |τ| / X) ^ 2)⁻¹ * f τ =
      ∫ τ in Set.Ioi T, ((1 + |τ| / X) ^ 2)⁻¹ * f (-τ) := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    simp only [abs_neg]
  have hM' : ∀ a b, a ≤ b → ∫ τ in a..b, f (-τ) ≤ M * (1 + (b - a) / X) := by
    intro a b hab
    rw [intervalIntegral.integral_comp_neg]
    calc ∫ τ in -b..-a, f τ ≤ M * (1 + (-a - -b) / X) := hM _ _ (by linarith)
      _ = M * (1 + (b - a) / X) := by ring
  rw [hl]
  have h₁ := integral_Ioi_mul_le (f := fun τ => f (-τ)) (hf.comp continuous_neg)
    (fun τ => hf0 _) (fun τ => hfF _) hX hXT hM'
  have h₂ := integral_Ioi_mul_le hf hf0 hfF hX hXT hM
  refine (add_le_add h₁ h₂).trans (le_of_eq ?_)
  ring
theorem integral_mul_shift_le {g: ℝ → ℝ} (hg: Continuous g) (hg0: ∀ τ, 0 ≤ g τ) {B₀: ℝ}
    (hgB : ∀ τ, g τ ≤ B₀) {X T M E ε : ℝ} (hX : 0 < X) (hXT : X ≤ T) (hε : 0 < ε)
    (hE : ∫ τ in (-T)..T, g τ ^ 2 ≤ E)
    (hM : ∀ a b, a ≤ b → ∫ τ in a..b, g τ ^ 2 ≤ M * (1 + (b - a) / X)) (s : ℝ) :
    ∫ τ, ((1 + |τ| / X) ^ 2)⁻¹ * (g τ * g (τ - s)) ≤
      (ε * E + ε⁻¹ * (M * (1 + 2 * T / X))) / 2 + 8 * M * X / T := by
  have hT : 0 ≤ T := hX.le.trans hXT
  have hB₀ : 0 ≤ B₀ := (hg0 0).trans (hgB 0)
  set k : ℝ → ℝ := fun τ => ((1 + |τ| / X) ^ 2)⁻¹ with hk
  have hkc : Continuous k := Continuous.inv₀ (show Continuous (fun τ : ℝ => (1 + |τ| / X) ^ 2) by fun_prop) (fun τ => by change (1 + |τ| / X) ^ 2 ≠ 0; positivity)
  have hk0 : ∀ τ, 0 ≤ k τ := fun τ => by positivity
  have hk1 : ∀ τ, k τ ≤ 1 := fun τ =>
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hki := integrable_inv_one_add_abs_div_sq hX
  set gs : ℝ → ℝ := fun τ => g (τ - s) with hgs
  have hgsc : Continuous gs := hg.comp (continuous_id.sub continuous_const)
  have hMs : ∀ a b, a ≤ b → ∫ τ in a..b, gs τ ^ 2 ≤ M * (1 + (b - a) / X) := by
    intro a b hab
    rw [intervalIntegral.integral_comp_sub_right (fun τ => g τ ^ 2)]
    calc ∫ τ in (a - s)..(b - s), g τ ^ 2 ≤ M * (1 + (b - s - (a - s)) / X) :=
          hM _ _ (by linarith)
      _ = M * (1 + (b - a) / X) := by ring
  have hdom : ∀ φ : ℝ → ℝ, Continuous φ → (∀ τ, 0 ≤ φ τ) → (∀ τ, φ τ ≤ B₀ ^ 2) →
      Integrable fun τ => k τ * φ τ := by
    intro φ hφ hφ0 hφB
    refine (hki.mul_const (B₀ ^ 2)).mono' (hkc.mul hφ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 τ) (hφ0 τ))]
    exact mul_le_mul_of_nonneg_left (hφB τ) (hk0 τ)
  have hsqB : ∀ τ, g τ ^ 2 ≤ B₀ ^ 2 := fun τ => pow_le_pow_left₀ (hg0 τ) (hgB τ) 2
  have hhi : Integrable fun τ => k τ * (g τ * gs τ) :=
    hdom _ (hg.mul hgsc) (fun τ => mul_nonneg (hg0 _) (hg0 _)) fun τ => by
      rw [sq]; exact mul_le_mul (hgB _) (hgB _) (hg0 _) hB₀
  have hi₁ : Integrable fun τ => k τ * g τ ^ 2 :=
    hdom _ (hg.pow 2) (fun τ => sq_nonneg _) hsqB
  have hi₂ : Integrable fun τ => k τ * gs τ ^ 2 :=
    hdom _ (hgsc.pow 2) (fun τ => sq_nonneg _) fun τ => hsqB _
  rw [← integral_add_compl measurableSet_Icc hhi]
  have hmain : ∫ τ in Set.Icc (-T) T, k τ * (g τ * gs τ) ≤
      (ε * E + ε⁻¹ * (M * (1 + 2 * T / X))) / 2 := by
    have hpt : ∀ τ ∈ Set.Icc (-T) T, k τ * (g τ * gs τ) ≤
        ε / 2 * g τ ^ 2 + ε⁻¹ / 2 * gs τ ^ 2 := by
      intro τ _
      have hgg := mul_nonneg (hg0 τ) (hg0 (τ - s))
      have key : ε * g τ ^ 2 + ε⁻¹ * gs τ ^ 2 - 2 * (g τ * gs τ) =
          ε⁻¹ * (ε * g τ - gs τ) ^ 2 := by
        field_simp
        ring
      have := mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg (ε * g τ - gs τ))
      calc k τ * (g τ * gs τ) ≤ 1 * (g τ * gs τ) := mul_le_mul_of_nonneg_right (hk1 τ) hgg
        _ ≤ ε / 2 * g τ ^ 2 + ε⁻¹ / 2 * gs τ ^ 2 := by linarith
    have hc₁ : Continuous fun τ => g τ ^ 2 := hg.pow 2
    have hc₂ : Continuous fun τ => gs τ ^ 2 := hgsc.pow 2
    calc ∫ τ in Set.Icc (-T) T, k τ * (g τ * gs τ)
        ≤ ∫ τ in Set.Icc (-T) T, (ε / 2 * g τ ^ 2 + ε⁻¹ / 2 * gs τ ^ 2) :=
          setIntegral_mono_on hhi.integrableOn
            ((hc₁.const_mul _).add (hc₂.const_mul _)).integrableOn_Icc measurableSet_Icc hpt
      _ = ε / 2 * (∫ τ in (-T)..T, g τ ^ 2) + ε⁻¹ / 2 * ∫ τ in (-T)..T, gs τ ^ 2 := by
          rw [integral_add (hc₁.const_mul _).integrableOn_Icc (hc₂.const_mul _).integrableOn_Icc,
            integral_const_mul, integral_const_mul, integral_Icc_eq_intervalIntegral _ hT,
            integral_Icc_eq_intervalIntegral _ hT]
      _ ≤ ε / 2 * E + ε⁻¹ / 2 * (M * (1 + (T - -T) / X)) := add_le_add (mul_le_mul_of_nonneg_left hE (by positivity))
            (mul_le_mul_of_nonneg_left (hMs _ _ (by linarith)) (by positivity))
      _ = (ε * E + ε⁻¹ * (M * (1 + 2 * T / X))) / 2 := by ring
  have htail : ∫ τ in (Set.Icc (-T) T)ᶜ, k τ * (g τ * gs τ) ≤ 8 * M * X / T := by
    have hpt : ∀ τ ∈ (Set.Icc (-T) T)ᶜ, k τ * (g τ * gs τ) ≤
        k τ * g τ ^ 2 / 2 + k τ * gs τ ^ 2 / 2 := by
      intro τ _
      have h := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (g τ) (gs τ)) (hk0 τ)
      linarith
    have h₁ : ∫ τ in (Set.Icc (-T) T)ᶜ, k τ * g τ ^ 2 ≤ 8 * M * X / T :=
      integral_compl_Icc_mul_le (hg.pow 2) (fun τ => sq_nonneg _) hsqB hX hXT hM
    have h₂ : ∫ τ in (Set.Icc (-T) T)ᶜ, k τ * gs τ ^ 2 ≤ 8 * M * X / T :=
      integral_compl_Icc_mul_le (hgsc.pow 2) (fun τ => sq_nonneg _) (fun τ => hsqB _) hX hXT hMs
    calc ∫ τ in (Set.Icc (-T) T)ᶜ, k τ * (g τ * gs τ)
        ≤ ∫ τ in (Set.Icc (-T) T)ᶜ, (k τ * g τ ^ 2 / 2 + k τ * gs τ ^ 2 / 2) :=
          setIntegral_mono_on hhi.integrableOn
            ((hi₁.div_const 2).add (hi₂.div_const 2)).integrableOn measurableSet_Icc.compl hpt
      _ = (∫ τ in (Set.Icc (-T) T)ᶜ, k τ * g τ ^ 2) / 2 +
          (∫ τ in (Set.Icc (-T) T)ᶜ, k τ * gs τ ^ 2) / 2 := by
          rw [integral_add (hi₁.div_const 2).integrableOn (hi₂.div_const 2).integrableOn,
            integral_div, integral_div]
      _ ≤ 8 * M * X / T / 2 + 8 * M * X / T / 2 := by gcongr
      _ = 8 * M * X / T := by ring
  exact add_le_add hmain htail
theorem integral_kernel_mul_le {g: ℝ → ℝ} (hg: Continuous g) (hg0: ∀ τ, 0 ≤ g τ)
    {B₀ : ℝ} (hgB : ∀ τ, g τ ≤ B₀) {X T M E ε : ℝ} (hX : 0 < X) (hXT : X ≤ T) (hε : 0 < ε)
    (hE : ∫ τ in (-T)..T, g τ ^ 2 ≤ E)
    (hM : ∀ a b, a ≤ b → ∫ τ in a..b, g τ ^ 2 ≤ M * (1 + (b - a) / X)) :
    Integrable (fun q : ℝ × ℝ =>
        ((1 + |q.1| / X) ^ 2)⁻¹ * ((1 + |q.1 + q.2|) ^ 2)⁻¹ * (g q.1 * g (-q.2))) ∧
      ∫ q : ℝ × ℝ, ((1 + |q.1| / X) ^ 2)⁻¹ * ((1 + |q.1 + q.2|) ^ 2)⁻¹ * (g q.1 * g (-q.2)) ≤
        π * ((ε * E + ε⁻¹ * (M * (1 + 2 * T / X))) / 2 + 8 * M * X / T) := by
  have hT : 0 ≤ T := hX.le.trans hXT
  have hB₀ : 0 ≤ B₀ := (hg0 0).trans (hgB 0)
  have hM0 : 0 ≤ M := by
    have h := hM T T le_rfl
    rw [intervalIntegral.integral_same, sub_self, zero_div, add_zero, mul_one] at h
    exact h
  have hE0 : 0 ≤ E :=
    (intervalIntegral.integral_nonneg (by linarith) fun τ _ => sq_nonneg (g τ)).trans hE
  set k₁ : ℝ → ℝ := fun τ => ((1 + |τ| / X) ^ 2)⁻¹ with hk₁
  set k₂ : ℝ → ℝ := fun u => ((1 + |u|) ^ 2)⁻¹ with hk₂
  have hk₁c : Continuous k₁ := Continuous.inv₀ (show Continuous (fun τ : ℝ => (1 + |τ| / X) ^ 2) by fun_prop) (fun τ => by change (1 + |τ| / X) ^ 2 ≠ 0; positivity)
  have hk₂c : Continuous k₂ := Continuous.inv₀ (show Continuous (fun u : ℝ => (1 + |u|) ^ 2) by fun_prop) (fun u => by change (1 + |u|) ^ 2 ≠ 0; positivity)
  have hk₁i := integrable_inv_one_add_abs_div_sq hX
  have hk₂i := integrable_inv_one_add_abs_sqFromRegions
  have hgg : ∀ a b, g a * g b ≤ B₀ ^ 2 := fun a b => by
    rw [sq]; exact mul_le_mul (hgB a) (hgB b) (hg0 b) hB₀
  set F : ℝ × ℝ → ℝ := fun q => k₁ q.1 * k₂ (q.1 + q.2) * (g q.1 * g (-q.2)) with hF
  have hFc : Continuous F := by
    refine (hk₁c.comp continuous_fst).mul (hk₂c.comp (continuous_fst.add continuous_snd)) |>.mul
      ((hg.comp continuous_fst).mul (hg.comp (continuous_snd.neg)))
  have hDi : Integrable (fun q : ℝ × ℝ => k₁ q.1 * k₂ (q.1 + q.2)) (volume.prod volume) := by
    have hPc : Continuous fun q : ℝ × ℝ => k₁ q.1 * k₂ q.2 :=
      (hk₁c.comp continuous_fst).mul (hk₂c.comp continuous_snd)
    exact ((measurePreserving_prod_add volume volume).integrable_comp
      hPc.aestronglyMeasurable).2 (hk₁i.mul_prod hk₂i)
  have hFi : Integrable F (volume.prod volume) := by
    refine (hDi.mul_const (B₀ ^ 2)).mono' hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    have h0 : 0 ≤ k₁ q.1 * k₂ (q.1 + q.2) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (mul_nonneg (hg0 _) (hg0 _)))]
    exact mul_le_mul_of_nonneg_left (hgg _ _) h0
  rw [Measure.volume_eq_prod]
  refine ⟨hFi, ?_⟩
  set H : ℝ → ℝ → ℝ := fun τ s => k₂ s * (k₁ τ * (g τ * g (τ - s))) with hH
  have hinner : ∀ τ, ∫ σ, F (τ, σ) = ∫ s, H τ s := fun τ => by
    rw [← integral_sub_right_eq_self (fun σ => F (τ, σ)) τ]
    congr 1 with s
    simp only [hF, hH, add_sub_cancel, neg_sub]
    ring
  have hHi : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hHc : Continuous (Function.uncurry H) :=
      (hk₂c.comp continuous_snd).mul ((hk₁c.comp continuous_fst).mul
        ((hg.comp continuous_fst).mul (hg.comp (continuous_fst.sub continuous_snd))))
    refine ((hk₁i.mul_prod hk₂i).mul_const (B₀ ^ 2)).mono' hHc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    have h0 : 0 ≤ k₁ q.1 * k₂ q.2 := by positivity
    simp only [Function.uncurry, hH]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hg0 q.1, hg0 (q.1 - q.2)])]
    calc k₂ q.2 * (k₁ q.1 * (g q.1 * g (q.1 - q.2))) =
        (k₁ q.1 * k₂ q.2) * (g q.1 * g (q.1 - q.2)) := by ring
      _ ≤ (k₁ q.1 * k₂ q.2) * B₀ ^ 2 := mul_le_mul_of_nonneg_left (hgg _ _) h0
  rw [integral_prod F hFi]
  simp only [hinner]
  rw [integral_integral_swap hHi]
  set Bnd : ℝ := (ε * E + ε⁻¹ * (M * (1 + 2 * T / X))) / 2 + 8 * M * X / T with hBnd
  have hBnd0 : 0 ≤ Bnd := by positivity
  have hJ : ∀ s, ∫ τ, H τ s = k₂ s * ∫ τ, k₁ τ * (g τ * g (τ - s)) := fun s =>
    integral_const_mul _ _
  simp only [hJ]
  calc ∫ s, k₂ s * ∫ τ, k₁ τ * (g τ * g (τ - s)) ≤ ∫ s, k₂ s * Bnd := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => ?_)
          (hk₂i.mul_const Bnd) (Filter.Eventually.of_forall fun s => ?_)
        · exact mul_nonneg (by positivity) (integral_nonneg fun τ => by
            positivity [hg0 τ, hg0 (τ - s)])
        · exact mul_le_mul_of_nonneg_left
            (integral_mul_shift_le hg hg0 hgB hX hXT hε hE hM s) (by positivity)
    _ = (∫ s, k₂ s) * Bnd := integral_mul_const _ _
    _ ≤ π * Bnd := mul_le_mul_of_nonneg_right integral_inv_one_add_abs_sq_le hBnd0
end Erdos408.OneSided
end

section
noncomputable section
namespace Erdos408.OneSided
open MeasureTheory Finset Real
variable {K: ℕ}
private theorem norm_natCast_cpow_mul_I_le (n: ℕ) (τ: ℝ) :
    ‖(n : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hτ : (τ : ℂ) * Complex.I = 0
    · simp [hτ]
    · simp [Complex.zero_cpow hτ]
  · rw [Complex.norm_natCast_cpow_of_pos hn]
    simp
private theorem dyadicBump_div_le {a Y: ℝ} (ha: 0 ≤ a) (hY: 0 < Y) :
    dyadicBump (a / Y) ≤ 4 * Y / a := by
  by_cases h : dyadicBump (a / Y) = 0
  · rw [h]
    positivity
  obtain ⟨h₁, h₂⟩ := lt_of_dyadicBump_ne_zero h
  have ha' : 0 < a := lt_of_le_of_ne ha fun h0 => by rw [← h0, zero_div] at h₁; linarith
  rw [div_lt_iff₀ hY] at h₂
  calc dyadicBump (a / Y) ≤ 1 := dyadicBump_le_one _
    _ ≤ 4 * Y / a := by rw [le_div_iff₀ ha']; linarith
private theorem sum_labels_inv (x: ℝ) (d: Data K) :
    ∑ p ∈ d.labels x, ((∏ i, p i : ℕ) : ℝ)⁻¹ = d.bandMass x := by
  unfold Data.bandMass Data.labels harmonicMass
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
  simp only [one_div]
private theorem norm_labelPoly_le (x: ℝ) (d: Data K) {Y: ℝ} (hY: 0 < Y) (lam: ℝ) {k: ℕ}
    (χ : DirichletCharacter ℂ k) (τ : ℝ) : ‖labelPoly x d Y lam χ τ‖ ≤ 4 := by
  have hV : 0 ≤ d.bandMass x :=
    Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun p _ => by positivity
  unfold labelPoly
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY.le]
  calc Y⁻¹ * ‖∑ p ∈ d.labels x, ((dyadicBump ((∏ i, p i : ℕ) / Y) * (d.bandMass x)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(2 * π * Complex.I * ((lam * (∏ i, p i : ℕ) / Y : ℝ) : ℂ))) *
          χ (∏ i, p i : ℕ) * ((∏ i, p i : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      ≤ Y⁻¹ * ∑ p ∈ d.labels x, 4 * Y * (d.bandMass x)⁻¹ * ((∏ i, p i : ℕ) : ℝ)⁻¹ := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        have hη := dyadicBump_div_le (Nat.cast_nonneg (∏ i, p i)) hY
        have hexp : ‖Complex.exp (-(2 * π * Complex.I *
            ((lam * (∏ i, p i : ℕ) / Y : ℝ) : ℂ)))‖ = 1 := by
          rw [show -(2 * π * Complex.I * ((lam * (∏ i, p i : ℕ) / Y : ℝ) : ℂ)) =
            ((-(2 * π * (lam * (∏ i, p i : ℕ) / Y)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, norm_mul, hexp, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (dyadicBump_nonneg _) (inv_nonneg.2 hV))]
        calc dyadicBump ((∏ i, p i : ℕ) / Y) * (d.bandMass x)⁻¹ * 1 * ‖χ (∏ i, p i : ℕ)‖ *
              ‖((∏ i, p i : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖
            ≤ 4 * Y / (∏ i, p i : ℕ) * (d.bandMass x)⁻¹ * 1 * 1 * 1 := by
              gcongr
              · exact χ.norm_le_one _
              · exact norm_natCast_cpow_mul_I_le _ _
          _ = 4 * Y * (d.bandMass x)⁻¹ * ((∏ i, p i : ℕ) : ℝ)⁻¹ := by ring
    _ = 4 * ((d.bandMass x)⁻¹ * d.bandMass x) := by
        rw [← Finset.mul_sum, sum_labels_inv]
        field_simp
    _ ≤ 4 := by
        rcases hV.eq_or_lt with h | h
        · rw [← h, inv_zero, zero_mul]
          norm_num
        · rw [inv_mul_cancel₀ h.ne', mul_one]
private theorem continuous_labelPoly (x: ℝ) (d: Data K) (Y lam: ℝ) {k: ℕ}
    (χ : DirichletCharacter ℂ k) : Continuous (labelPoly x d Y lam χ) := by
  unfold labelPoly
  refine continuous_const.mul (continuous_finsetSum _ fun p hp =>
    continuous_const.mul (continuous_natCast_cpow_mul_I ?_))
  rw [Finset.prod_ne_zero_iff]
  exact fun i _ => (TypeII.band_prime (Fintype.mem_piFinset.1 hp i)).ne_zero
private theorem norm_markedPoly_le {d: Data K} (hHm: 0 < d.Hm) {k: ℕ}
    (χ : DirichletCharacter ℂ k) (τ : ℝ) :
    ‖markedPoly d χ τ‖ ≤ d.Hm⁻¹ * ∑ m ∈ d.mRange, ‖d.α m‖ := by
  unfold markedPoly
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hHm.le]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, norm_mul]
  calc ‖d.α m‖ * ‖χ m‖ * ‖(m : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤ ‖d.α m‖ * 1 * 1 := by
        gcongr
        · exact χ.norm_le_one _
        · exact norm_natCast_cpow_mul_I_le _ _
    _ = ‖d.α m‖ := by ring
private theorem norm_unmarkedPoly_le {d: Data K} (hHn: 0 < d.Hn) {k: ℕ}
    (ψ : DirichletCharacter ℂ k) (τ : ℝ) :
    ‖unmarkedPoly d ψ τ‖ ≤ d.Hn⁻¹ * ∑ n ∈ d.nRange, ‖d.β n‖ := by
  unfold unmarkedPoly
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hHn.le]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_mul]
  calc ‖d.β n‖ * ‖ψ n‖ * ‖(n : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤ ‖d.β n‖ * 1 * 1 := by
        gcongr
        · exact ψ.norm_le_one _
        · exact norm_natCast_cpow_mul_I_le _ _
    _ = ‖d.β n‖ := by ring
theorem integral_norm_labelPoly_mul_sq_le {C CX alo ahi g x: ℝ} {d: Data K}
    (hd : Admissible C CX alo ahi g x d) (hx : 1 ≤ x) (hL : 1 ≤ Real.log x)
    (hlog : Real.log (4 * d.X) ≤ 2 * Real.log x) {Y : ℝ} (hY : 0 < Y) (lam : ℝ) {k : ℕ}
    (χ₁ χ₂ χ₃ : DirichletCharacter ℂ k) {a b : ℝ} (hab : a ≤ b) :
    ∫ τ in a..b, ‖labelPoly x d Y lam χ₁ τ * markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ‖ ^ 2 ≤
      165888 * Real.log x ^ meanExp C * (1 + (b - a) / d.X) := by
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hγ : 0 ≤ d.γ := (Real.rpow_nonneg hL0.le _).trans hd.γ_ge
  have hHm : 1 ≤ d.Hm := (Real.one_le_rpow hx hγ).trans hd.Hm_ge
  have hHn : 1 ≤ d.Hn := (Real.one_le_rpow hx hγ).trans hd.Hn_ge
  have hX : 0 < d.X := mul_pos (by linarith) (by linarith)
  have hc₁ : Continuous fun τ => markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ :=
    (continuous_markedPoly (by linarith) χ₂).mul (continuous_unmarkedPoly (by linarith) χ₃)
  have hc₂ : Continuous fun τ =>
      labelPoly x d Y lam χ₁ τ * markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ :=
    ((continuous_labelPoly x d Y lam χ₁).mul (continuous_markedPoly (by linarith) χ₂)).mul
      (continuous_unmarkedPoly (by linarith) χ₃)
  have h16 : ∫ τ in a..b, ‖labelPoly x d Y lam χ₁ τ * markedPoly d χ₂ τ *
      unmarkedPoly d χ₃ τ‖ ^ 2 ≤
        16 * ∫ τ in a..b, ‖markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab ((hc₂.norm.pow 2).intervalIntegrable _ _)
      (((hc₁.norm.pow 2).const_mul _).intervalIntegrable _ _) fun τ _ => ?_
    rw [mul_assoc, norm_mul, mul_pow, show (16 : ℝ) = 4 ^ 2 by norm_num]
    gcongr
    exact norm_labelPoly_le x d hY lam χ₁ τ
  have hLC : 0 ≤ L ^ C := Real.rpow_nonneg hL0.le _
  have hu : ∀ m ∈ d.mRange, ‖d.α m * χ₂ m‖ ≤ L ^ C := by
    intro m _
    rw [norm_mul]
    by_cases h : d.α m = 0
    · rw [h, norm_zero, zero_mul]
      exact hLC
    · calc ‖d.α m‖ * ‖χ₂ m‖ ≤ L ^ C * 1 :=
            mul_le_mul (hd.α_supp m h).2.2.2 (χ₂.norm_le_one _) (norm_nonneg _) hLC
        _ = L ^ C := mul_one _
  have hv : ∀ n ∈ d.nRange, ‖d.β n * χ₃ n‖ ≤ L ^ C := by
    intro n _
    rw [norm_mul]
    by_cases h : d.β n = 0
    · rw [h, norm_zero, zero_mul]
      exact hLC
    · calc ‖d.β n‖ * ‖χ₃ n‖ ≤ L ^ C * 1 :=
            mul_le_mul (hd.β_supp n h).2.2.2 (χ₃.norm_le_one _) (norm_nonneg _) hLC
        _ = L ^ C := mul_one _
  set N₁ := ⌊2 * d.Hm⌋₊
  set N₂ := ⌊2 * d.Hn⌋₊
  have hI₁ : ∀ m ∈ d.mRange, 1 ≤ m ∧ m ≤ N₁ := fun m hm => by
    rw [Data.mRange, Finset.mem_Icc] at hm
    exact ⟨(Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne').trans hm.1, hm.2⟩
  have hI₂ : ∀ n ∈ d.nRange, 1 ≤ n ∧ n ≤ N₂ := fun n hn => by
    rw [Data.nRange, Finset.mem_Icc] at hn
    exact ⟨(Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne').trans hn.1, hn.2⟩
  have hmean := integral_norm_sum_mul_sum_sq_le hI₁ hI₂ hLC hLC hu hv hab
  have hprod : ∀ τ : ℝ, ‖markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ‖ ^ 2 = d.X⁻¹ ^ 2 *
      ‖(∑ m ∈ d.mRange, d.α m * χ₂ m * (m : ℂ) ^ ((τ : ℂ) * Complex.I)) *
        (∑ n ∈ d.nRange, d.β n * χ₃ n * (n : ℂ) ^ ((τ : ℂ) * Complex.I))‖ ^ 2 := by
    intro τ
    unfold markedPoly unmarkedPoly Data.X
    rw [mul_mul_mul_comm, norm_mul, mul_pow, ← mul_inv, ← Complex.ofReal_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp_rw [hprod] at h16
  rw [intervalIntegral.integral_const_mul] at h16
  have hN₁ : (N₁ : ℝ) ≤ 2 * d.Hm := Nat.floor_le (by linarith)
  have hN₂ : (N₂ : ℝ) ≤ 2 * d.Hn := Nat.floor_le (by linarith)
  have hN₁' : 1 ≤ N₁ := Nat.le_floor (by push_cast; linarith)
  have hN₂' : 1 ≤ N₂ := Nat.le_floor (by push_cast; linarith)
  have hN : ((N₁ * N₂ : ℕ) : ℝ) ≤ 4 * d.X := by
    push_cast
    unfold Data.X
    calc (N₁ : ℝ) * N₂ ≤ (2 * d.Hm) * (2 * d.Hn) :=
          mul_le_mul hN₁ hN₂ (Nat.cast_nonneg _) (by linarith)
      _ = 4 * (d.Hm * d.Hn) := by ring
  have hN1 : (1 : ℝ) ≤ ((N₁ * N₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hlogN0 : 0 ≤ Real.log ((N₁ * N₂ : ℕ) : ℝ) := Real.log_nonneg hN1
  have hlogN : 1 + Real.log ((N₁ * N₂ : ℕ) : ℝ) ≤ 3 * L := by
    have := Real.log_le_log (by linarith) hN
    linarith
  have h₁ : b - a + 8 * ((N₁ * N₂ : ℕ) : ℝ) * (1 + Real.log ((N₁ * N₂ : ℕ) : ℝ)) ≤
      b - a + 96 * d.X * L := by
    have h : 8 * ((N₁ * N₂ : ℕ) : ℝ) * (1 + Real.log ((N₁ * N₂ : ℕ) : ℝ)) ≤
        8 * (4 * d.X) * (3 * L) := by gcongr
    linarith
  have h₂ : (L ^ C) ^ 2 * (L ^ C) ^ 2 *
      (((N₁ * N₂ : ℕ) : ℝ) * (1 + Real.log ((N₁ * N₂ : ℕ) : ℝ)) ^ 3) ≤
      L ^ (4 * C) * (108 * d.X * L ^ 3) := by
    have e : (L ^ C) ^ 2 * (L ^ C) ^ 2 = L ^ (4 * C) := by
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      norm_num
      ring_nf
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((N₁ * N₂ : ℕ) : ℝ) * (1 + Real.log ((N₁ * N₂ : ℕ) : ℝ)) ^ 3
        ≤ (4 * d.X) * (3 * L) ^ 3 := by gcongr
      _ = 108 * d.X * L ^ 3 := by ring
  set y := (b - a) / d.X with hy
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hX.le
  set P := L ^ (4 * C) * L ^ 3 with hP
  have hP0 : 0 ≤ P := by positivity
  have hPL : P * L = L ^ meanExp C := by
    rw [hP, meanExp, mul_assoc, ← pow_succ, ← Real.rpow_natCast, ← Real.rpow_add hL0]
    norm_num
  have hkey : P * (y + 96 * L) ≤ 96 * (P * L) * (1 + y) := by
    have h := mul_nonneg (mul_nonneg hP0 hy0) (show 0 ≤ 96 * L - 1 by linarith)
    have e : 96 * (P * L) * (1 + y) - P * (y + 96 * L) = P * y * (96 * L - 1) := by ring
    linarith
  calc ∫ τ in a..b, ‖labelPoly x d Y lam χ₁ τ * markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ‖ ^ 2
      ≤ 16 * (d.X⁻¹ ^ 2 * ((b - a + 96 * d.X * L) * (L ^ (4 * C) * (108 * d.X * L ^ 3)))) := by
        refine h16.trans ?_
        gcongr
        refine hmean.trans ?_
        have h96 : 0 < 96 * d.X * L := by positivity
        exact mul_le_mul h₁ h₂ (by positivity) (by linarith)
    _ = 1728 * (P * (y + 96 * L)) := by
        rw [hy, hP]
        field_simp
        ring
    _ ≤ 1728 * (96 * (P * L) * (1 + y)) := by gcongr
    _ = 165888 * L ^ meanExp C * (1 + y) := by rw [← hPL]; ring
private theorem intervalIntegral_sq_sum_le {ι: Type*} (s: Finset ι) {f: ι → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) {a b : ℝ} (hab : a ≤ b) :
    ∫ τ in a..b, (∑ i ∈ s, f i τ) ^ 2 ≤ #s * ∑ i ∈ s, ∫ τ in a..b, f i τ ^ 2 := by
  have h₁ : Continuous fun τ => (∑ i ∈ s, f i τ) ^ 2 :=
    (continuous_finsetSum _ fun i _ => hf i).pow 2
  have h₂ : Continuous fun τ => (#s : ℝ) * ∑ i ∈ s, f i τ ^ 2 :=
    (continuous_finsetSum _ fun i _ => (hf i).pow 2).const_mul _
  calc ∫ τ in a..b, (∑ i ∈ s, f i τ) ^ 2 ≤ ∫ τ in a..b, (#s : ℝ) * ∑ i ∈ s, f i τ ^ 2 :=
        intervalIntegral.integral_mono_on hab (h₁.intervalIntegrable _ _)
          (h₂.intervalIntegrable _ _) fun τ _ => sq_sum_le_card_mul_sum_sq (s := s)
            (f := fun i => f i τ)
    _ = #s * ∑ i ∈ s, ∫ τ in a..b, f i τ ^ 2 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (f := fun i τ => f i τ ^ 2) fun i _ =>
            ((hf i).pow 2).intervalIntegrable _ _]
theorem norm_arcTerm_le {x Y: ℝ} {d: Data K} (hY: 0 < Y) (hHm: 0 < d.Hm) (hHn: 0 < d.Hn)
    (k h : ℕ) [NeZero k] (lam : ℝ) {Kf : ℝ × ℝ → ℂ} {c T M E ε : ℝ} (hKi : Integrable Kf)
    (hKb : ∀ τ σ : ℝ, ‖Kf (τ, σ)‖ ≤ c * ((1 + |τ| / d.X) ^ 2)⁻¹ * ((1 + |τ + σ|) ^ 2)⁻¹)
    (hK : ∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
      plateauTwist lam (d.X * (w - w')) =
        ∫ q : ℝ × ℝ, Kf q * (w : ℂ) ^ ((q.1 : ℂ) * Complex.I) *
          (w' : ℂ) ^ ((q.2 : ℂ) * Complex.I))
    (hsupp : ∀ u ∈ sideSet x d, sideCoeff x d Y u ≠ 0 →
      1 ≤ (sideProd u : ℝ) / (d.X * Y) ∧ (sideProd u : ℝ) / (d.X * Y) ≤ 16)
    (hpos : ∀ u ∈ sideSet x d, 0 < sideProd u)
    (hunit : ∀ u ∈ sideSet x d, sideCoeff x d Y u ≠ 0 →
      IsUnit (sideLabel u : ZMod k) ∧ IsUnit (u.2.1 : ZMod k) ∧ IsUnit (u.2.2 : ZMod k))
    (hXT : d.X ≤ T) (hε : 0 < ε)
    (hE : ∀ χ₁ χ₂ χ₃ : DirichletCharacter ℂ k, ∫ τ in (-T)..T,
      ‖labelPoly x d Y lam χ₁ τ * markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ‖ ^ 2 ≤ E)
    (hM : ∀ χ₁ χ₂ χ₃ : DirichletCharacter ℂ k, ∀ a b : ℝ, a ≤ b → ∫ τ in a..b,
      ‖labelPoly x d Y lam χ₁ τ * markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ‖ ^ 2 ≤
        M * (1 + (b - a) / d.X)) :
    ‖arcTerm x d Y k h (lam / Y)‖ ≤ c * (d.X * Y) ^ 2 *
      (π * ((ε * (((Fintype.card (DirichletCharacter ℂ k) : ℝ) ^ 3) ^ 2 * E) +
          ε⁻¹ * (((Fintype.card (DirichletCharacter ℂ k) : ℝ) ^ 3) ^ 2 * M *
            (1 + 2 * T / d.X))) / 2 +
        8 * (((Fintype.card (DirichletCharacter ℂ k) : ℝ) ^ 3) ^ 2 * M) * d.X / T)) := by
  have hX : 0 < d.X := mul_pos hHm hHn
  set n : ℝ := (Fintype.card (DirichletCharacter ℂ k) : ℝ) ^ 3 with hn
  set Q : DirichletCharacter ℂ k × DirichletCharacter ℂ k × DirichletCharacter ℂ k → ℝ → ℂ :=
    fun χ τ => labelPoly x d Y lam χ.1 τ * markedPoly d χ.2.1 τ * unmarkedPoly d χ.2.2 τ
    with hQ
  set g : ℝ → ℝ := fun τ => ∑ χ, ‖Q χ τ‖ with hg
  have hQc : ∀ χ, Continuous (Q χ) := fun χ =>
    ((continuous_labelPoly x d Y lam χ.1).mul (continuous_markedPoly hHm χ.2.1)).mul
      (continuous_unmarkedPoly hHn χ.2.2)
  have hgc : Continuous g := continuous_finsetSum _ fun χ _ => (hQc χ).norm
  have hg0 : ∀ τ, 0 ≤ g τ := fun τ => Finset.sum_nonneg fun χ _ => norm_nonneg _
  have hgB : ∀ τ, g τ ≤ ∑ _χ : DirichletCharacter ℂ k × DirichletCharacter ℂ k ×
      DirichletCharacter ℂ k, 4 * (d.Hm⁻¹ * ∑ m ∈ d.mRange, ‖d.α m‖) *
        (d.Hn⁻¹ * ∑ n ∈ d.nRange, ‖d.β n‖) := fun τ =>
    Finset.sum_le_sum fun χ _ => by
      rw [hQ, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (norm_labelPoly_le x d hY lam χ.1 τ)
        (norm_markedPoly_le hHm χ.2.1 τ) (norm_nonneg _) (by norm_num))
        (norm_unmarkedPoly_le hHn χ.2.2 τ) (norm_nonneg _) (by positivity)
  have hcard : (#(Finset.univ : Finset (DirichletCharacter ℂ k × DirichletCharacter ℂ k ×
      DirichletCharacter ℂ k)) : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, hn]
    push_cast
    ring
  have hn0 : 0 ≤ n := by positivity
  have hEg : ∫ τ in (-T)..T, g τ ^ 2 ≤ n ^ 2 * E := by
    refine (intervalIntegral_sq_sum_le _ (fun χ => (hQc χ).norm) (by linarith)).trans ?_
    rw [hcard]
    calc n * ∑ χ : DirichletCharacter ℂ k × DirichletCharacter ℂ k × DirichletCharacter ℂ k,
          ∫ τ in (-T)..T, ‖Q χ τ‖ ^ 2
        ≤ n * ∑ _χ : DirichletCharacter ℂ k × DirichletCharacter ℂ k ×
            DirichletCharacter ℂ k, E := by
          gcongr with χ
          exact hE χ.1 χ.2.1 χ.2.2
      _ = n ^ 2 * E := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hMg : ∀ a b, a ≤ b → ∫ τ in a..b, g τ ^ 2 ≤ n ^ 2 * M * (1 + (b - a) / d.X) := by
    intro a b hab
    refine (intervalIntegral_sq_sum_le _ (fun χ => (hQc χ).norm) hab).trans ?_
    rw [hcard]
    calc n * ∑ χ : DirichletCharacter ℂ k × DirichletCharacter ℂ k × DirichletCharacter ℂ k,
          ∫ τ in a..b, ‖Q χ τ‖ ^ 2
        ≤ n * ∑ _χ : DirichletCharacter ℂ k × DirichletCharacter ℂ k ×
            DirichletCharacter ℂ k, M * (1 + (b - a) / d.X) := by
          gcongr with χ
          exact hM χ.1 χ.2.1 χ.2.2 a b hab
      _ = n ^ 2 * M * (1 + (b - a) / d.X) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  obtain ⟨hInt, hBound⟩ := integral_kernel_mul_le hgc hg0 hgB hX hXT hε hEg hMg
  have hc0 : 0 ≤ c := by
    have h0 := (norm_nonneg _).trans (hKb 0 0)
    simpa using h0
  have hG : ∀ τ, ‖sidePoly x d Y lam k h τ‖ ≤ d.X * Y * g τ :=
    norm_sidePoly_le hY hHm hHn k h lam hunit hpos
  rw [arcTerm_eq_integral hY hX k h lam hKi hK hsupp hpos]
  calc ‖∫ q : ℝ × ℝ, Kf q * (sidePoly x d Y lam k h q.1 * star (sidePoly x d Y lam k h (-q.2)))‖
      ≤ ∫ q : ℝ × ℝ, ‖Kf q * (sidePoly x d Y lam k h q.1 *
          star (sidePoly x d Y lam k h (-q.2)))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ q : ℝ × ℝ, c * (d.X * Y) ^ 2 * (((1 + |q.1| / d.X) ^ 2)⁻¹ *
          ((1 + |q.1 + q.2|) ^ 2)⁻¹ * (g q.1 * g (-q.2))) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => norm_nonneg _)
          (hInt.const_mul _) (Filter.Eventually.of_forall fun q => ?_)
        obtain ⟨τ, σ⟩ := q
        dsimp only
        rw [norm_mul, norm_mul, norm_star]
        calc ‖Kf (τ, σ)‖ * (‖sidePoly x d Y lam k h τ‖ * ‖sidePoly x d Y lam k h (-σ)‖)
            ≤ (c * ((1 + |τ| / d.X) ^ 2)⁻¹ * ((1 + |τ + σ|) ^ 2)⁻¹) *
                ((d.X * Y * g τ) * (d.X * Y * g (-σ))) := by
              gcongr
              · exact hKb τ σ
              · exact hG τ
              · exact hG (-σ)
          _ = _ := by ring
    _ = c * (d.X * Y) ^ 2 * ∫ q : ℝ × ℝ, ((1 + |q.1| / d.X) ^ 2)⁻¹ *
          ((1 + |q.1 + q.2|) ^ 2)⁻¹ * (g q.1 * g (-q.2)) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound (by positivity)
end Erdos408.OneSided
end
end

section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
private theorem eventually_rpow_lt_roughLevel (A: ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ A < roughLevel x := by
  have hexp := (tendsto_exp_div_rpow_atTop (A / 0.24)).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.24)).comp Real.tendsto_log_atTop)
  filter_upwards [hexp.eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hL
  have hx' : 1 < Real.exp (Real.log x ^ (0.24 : ℝ)) / (Real.log x ^ (0.24 : ℝ)) ^ (A / 0.24) :=
    hx
  rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ (by norm_num),
    one_lt_div (by positivity)] at hx'
  exact hx'
private theorem card_arcSet_le (A₀ x: ℝ) (hL: 0 < Real.log x) :
    (#(arcSet A₀ x) : ℝ) ≤ Real.log x ^ (2 * A₀) := by
  set N := ⌊Real.log x ^ A₀⌋₊
  have hcard : #(arcSet A₀ x) ≤ N * N := by
    rw [arcSet, card_sigma]
    calc ∑ k ∈ Icc 1 N, #((range k).filter fun h => Nat.Coprime h k)
        ≤ ∑ _k ∈ Icc 1 N, N := sum_le_sum fun k hk =>
          (card_filter_le _ _).trans ((card_range k).le.trans (mem_Icc.1 hk).2)
      _ = N * N := by rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  have hN : (N : ℝ) ≤ Real.log x ^ A₀ := Nat.floor_le (by positivity)
  calc (#(arcSet A₀ x) : ℝ) ≤ (N : ℝ) * N := by exact_mod_cast hcard
    _ ≤ Real.log x ^ A₀ * Real.log x ^ A₀ := mul_le_mul hN hN (by positivity) (by positivity)
    _ = Real.log x ^ (2 * A₀) := by rw [← Real.rpow_add hL, two_mul]
private theorem arcBound_le {L X Y C₀ CE n A₀ P C₄ B A' : ℝ} (hL: 1 ≤ L) (hX: 0 < X)
    (hY : 0 < Y) (hn0 : 0 ≤ n) (hn : n ≤ L ^ (3 * A₀)) (hP : 0 ≤ P) (hC₄ : 0 ≤ C₄)
    (hB : B = P + C₄) (hA' : A' = 5 * P + 4 * C₄) :
    |C₀| * (2 * L ^ A₀) ^ 4 / X * (X * Y) ^ 2 *
      (π * ((L ^ (A' - P) * (n ^ 2 * (|CE| * L ^ (-A'))) +
          (L ^ (A' - P))⁻¹ * (n ^ 2 * (165888 * L ^ C₄) * (1 + 2 * (X * L ^ B) / X))) / 2 +
        8 * (n ^ 2 * (165888 * L ^ C₄)) * X / (X * L ^ B))) ≤
      16 * π * |C₀| * (|CE| / 2 + 3 * 165888 / 2 + 8 * 165888) * X * Y ^ 2 *
        L ^ (10 * A₀ - P) := by
  have hL0 : 0 < L := by linarith
  set u := L ^ (-P) with hu
  have hu0 : 0 ≤ u := by positivity
  have e₁ : L ^ (A' - P) * L ^ (-A') = u := by
    rw [hu, ← Real.rpow_add hL0]
    congr 1
    ring
  have e₂ : (L ^ (A' - P))⁻¹ * L ^ C₄ * L ^ B ≤ u := by
    rw [hu, ← Real.rpow_neg hL0.le, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by rw [hB, hA']; linarith)
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL (by rw [hB]; linarith)
  have e₃ : 1 + 2 * (X * L ^ B) / X ≤ 3 * L ^ B := by
    have h : 2 * (X * L ^ B) / X = 2 * L ^ B := by field_simp
    rw [h]
    linarith
  have e₄ : L ^ C₄ * X / (X * L ^ B) = u := by
    rw [hu, show -P = C₄ - B by rw [hB]; ring, Real.rpow_sub hL0]
    field_simp
  have hΦ : (L ^ (A' - P) * (n ^ 2 * (|CE| * L ^ (-A'))) +
        (L ^ (A' - P))⁻¹ * (n ^ 2 * (165888 * L ^ C₄) * (1 + 2 * (X * L ^ B) / X))) / 2 +
      8 * (n ^ 2 * (165888 * L ^ C₄)) * X / (X * L ^ B) ≤
      n ^ 2 * (|CE| / 2 + 3 * 165888 / 2 + 8 * 165888) * u := by
    have t₁ : L ^ (A' - P) * (n ^ 2 * (|CE| * L ^ (-A'))) = n ^ 2 * |CE| * u := by
      rw [← e₁]
      ring
    have t₂ : (L ^ (A' - P))⁻¹ * (n ^ 2 * (165888 * L ^ C₄) * (1 + 2 * (X * L ^ B) / X)) ≤
        n ^ 2 * 165888 * 3 * u :=
      calc (L ^ (A' - P))⁻¹ * (n ^ 2 * (165888 * L ^ C₄) * (1 + 2 * (X * L ^ B) / X))
          ≤ (L ^ (A' - P))⁻¹ * (n ^ 2 * (165888 * L ^ C₄) * (3 * L ^ B)) := by gcongr
        _ = n ^ 2 * 165888 * 3 * ((L ^ (A' - P))⁻¹ * L ^ C₄ * L ^ B) := by ring
        _ ≤ n ^ 2 * 165888 * 3 * u := by gcongr
    have t₃ : 8 * (n ^ 2 * (165888 * L ^ C₄)) * X / (X * L ^ B) = n ^ 2 * (8 * 165888) * u := by
      rw [← e₄]
      ring
    rw [t₁, t₃]
    linarith
  have hcoef : |C₀| * (2 * L ^ A₀) ^ 4 / X * (X * Y) ^ 2 =
      16 * |C₀| * L ^ (4 * A₀) * X * Y ^ 2 := by
    rw [mul_pow, show (L ^ A₀) ^ 4 = L ^ (4 * A₀) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring]
    field_simp
    ring
  have hn2 : n ^ 2 ≤ L ^ (6 * A₀) :=
    calc n ^ 2 ≤ (L ^ (3 * A₀)) ^ 2 := pow_le_pow_left₀ hn0 hn 2
      _ = L ^ (6 * A₀) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        congr 1
        push_cast
        ring
  have hexp : L ^ (4 * A₀) * L ^ (6 * A₀) * u = L ^ (10 * A₀ - P) := by
    rw [hu, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    ring
  rw [hcoef]
  calc 16 * |C₀| * L ^ (4 * A₀) * X * Y ^ 2 *
        (π * ((L ^ (A' - P) * (n ^ 2 * (|CE| * L ^ (-A'))) +
          (L ^ (A' - P))⁻¹ * (n ^ 2 * (165888 * L ^ C₄) * (1 + 2 * (X * L ^ B) / X))) / 2 +
        8 * (n ^ 2 * (165888 * L ^ C₄)) * X / (X * L ^ B)))
      ≤ 16 * |C₀| * L ^ (4 * A₀) * X * Y ^ 2 *
          (π * (n ^ 2 * (|CE| / 2 + 3 * 165888 / 2 + 8 * 165888) * u)) := by gcongr
    _ ≤ 16 * |C₀| * L ^ (4 * A₀) * X * Y ^ 2 *
          (π * (L ^ (6 * A₀) * (|CE| / 2 + 3 * 165888 / 2 + 8 * 165888) * u)) := by gcongr
    _ = 16 * π * |C₀| * (|CE| / 2 + 3 * 165888 / 2 + 8 * 165888) * X * Y ^ 2 *
          (L ^ (4 * A₀) * L ^ (6 * A₀) * u) := by ring
    _ = _ := by rw [hexp]
theorem eventually_majorSquare {C CX alo ahi Dstar g c₄ cG: ℝ} (hC: 0 < C) (hD: 0 < Dstar)
    (hCX : 1 ≤ CX) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) :
    ∃ C₃ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      TwistBound (arcExp Dstar C) (freqExp Dstar C) (twistExp Dstar C) c₄ x d →
      KernelBound (freqExp Dstar C) cG x d → ∀ j : ℕ,
      ‖majorSquare (arcExp Dstar C) x d (2 ^ j)‖ ≤
        C₃ * d.X * 2 ^ j * Real.log x ^ (-(squarePrec Dstar + 1)) := by
  obtain ⟨C₀, hsep⟩ := exists_plateauTwist_separation
  obtain ⟨CE, hEn⟩ := eventually_energy_le (K := K) (g := g) (c₄ := c₄) (cG := cG) hC hD hCX
    halo hahi
  set A₀ := arcExp Dstar C with hA₀
  set B := freqExp Dstar C with hB
  set A' := energyExp Dstar C with hA'
  set C₄ := meanExp C with hC₄
  set P := majorPrec Dstar + 13 * A₀ with hP
  set c₁ : ℝ := |CE| / 2 + 3 * 165888 / 2 + 8 * 165888 with hc₁
  have hA₀0 : 0 < A₀ := by
    simp only [hA₀, arcExp, edgePrec, momentPrec, squarePrec]
    linarith
  have hC₄0 : 0 < C₄ := by
    simp only [hC₄, meanExp]
    linarith
  have hP0 : 0 < P := by
    simp only [hP, majorPrec, squarePrec]
    linarith
  have hBP : B = P + C₄ := by simp only [hB, hP, hC₄, hA₀, freqExp]
  have hA'P : A' = 5 * P + 4 * C₄ := by
    simp only [hA', hP, hC₄, hA₀, energyExp, freqExp]
    ring
  have hCX0 : 0 < CX := by linarith
  refine ⟨64 * π * |C₀| * c₁, ?_⟩
  filter_upwards [hEn, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log (4 * CX)), eventually_ge_atTop 1,
    (tendsto_id.atTop_div_const hCX0).eventually_ge_atTop 2,
    eventually_rpow_lt_of_mem_band (by linarith : (0 : ℝ) < alo) A₀,
    eventually_rpow_lt_roughLevel A₀] with x hEx hL hL4 hx1 hx2 hband hrough
  intro d hd hP4 hKB j
  set L := Real.log x with hLdef
  set Y : ℝ := 2 ^ j with hYdef
  have hL0 : 0 < L := by linarith
  have hY : 0 < Y := by positivity
  have hx0 : 0 < x := by linarith
  have hHm : 0 < d.Hm := (Real.rpow_pos_of_pos hx0 _).trans_le hd.Hm_ge
  have hHn : 0 < d.Hn := (Real.rpow_pos_of_pos hx0 _).trans_le hd.Hn_ge
  have hX : 0 < d.X := mul_pos hHm hHn
  have hX2 : 2 ≤ d.X := hx2.trans hd.X_ge
  have hlog : Real.log (4 * d.X) ≤ 2 * L := by
    have h₁ : 4 * d.X ≤ 4 * CX * x := by
      have := hd.X_le
      unfold Data.X
      linarith
    calc Real.log (4 * d.X) ≤ Real.log (4 * CX * x) := Real.log_le_log (by positivity) h₁
      _ = Real.log (4 * CX) + L := Real.log_mul (by positivity) hx0.ne'
      _ ≤ 2 * L := by linarith
  have hmem : ∀ u ∈ sideSet x d, u.1 ∈ d.labels x ∧ u.2.1 ∈ d.mRange ∧ u.2.2 ∈ d.nRange :=
    fun u hu => by simpa only [sideSet, mem_product] using hu
  have hpos : ∀ u ∈ sideSet x d, 0 < sideProd u := by
    intro u hu
    obtain ⟨hp, hm, hn⟩ := hmem u hu
    have hl : sideLabel u ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
      (TypeII.band_prime (Fintype.mem_piFinset.1 hp i)).ne_zero
    have hm0 : u.2.1 ≠ 0 :=
      (lt_of_lt_of_le (Nat.ceil_pos.2 hHm) (Finset.mem_Icc.1 hm).1).ne'
    have hn0 : u.2.2 ≠ 0 :=
      (lt_of_lt_of_le (Nat.ceil_pos.2 hHn) (Finset.mem_Icc.1 hn).1).ne'
    exact Nat.pos_of_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero hl hm0) hn0)
  have hcoeff : ∀ u, sideCoeff x d Y u ≠ 0 → dyadicBump (sideLabel u / Y) ≠ 0 ∧
      d.α u.2.1 ≠ 0 ∧ d.β u.2.2 ≠ 0 := by
    intro u hcu
    refine ⟨fun h0 => hcu ?_, fun h0 => hcu ?_, fun h0 => hcu ?_⟩ <;> simp [sideCoeff, h0]
  have hsupp : ∀ u ∈ sideSet x d, sideCoeff x d Y u ≠ 0 →
      1 ≤ (sideProd u : ℝ) / (d.X * Y) ∧ (sideProd u : ℝ) / (d.X * Y) ≤ 16 := by
    intro u _ hcu
    obtain ⟨hη, hα, hβ⟩ := hcoeff u hcu
    obtain ⟨ha₁, ha₂⟩ := lt_of_dyadicBump_ne_zero hη
    rw [lt_div_iff₀ hY, one_mul] at ha₁
    rw [div_lt_iff₀ hY] at ha₂
    obtain ⟨hm₁, hm₂, -, -⟩ := hd.α_supp _ hα
    obtain ⟨hn₁, hn₂, -, -⟩ := hd.β_supp _ hβ
    have hN : (sideProd u : ℝ) = sideLabel u * u.2.1 * u.2.2 := by
      simp only [sideProd, Nat.cast_mul]
    have hXY : d.X * Y = Y * d.Hm * d.Hn := by unfold Data.X; ring
    rw [hN, hXY]
    constructor
    · rw [le_div_iff₀ (by positivity), one_mul]
      exact mul_le_mul (mul_le_mul ha₁.le hm₁ hHm.le (by positivity)) hn₁ hHn.le (by positivity)
    · rw [div_le_iff₀ (by positivity)]
      calc (sideLabel u : ℝ) * u.2.1 * u.2.2 ≤ (4 * Y) * (2 * d.Hm) * (2 * d.Hn) :=
            mul_le_mul (mul_le_mul ha₂.le hm₂ (by positivity) (by positivity)) hn₂
              (by positivity) (by positivity)
        _ = 16 * (Y * d.Hm * d.Hn) := by ring
  set U : ℝ := 16 * π * |C₀| * c₁ * d.X * Y ^ 2 * L ^ (10 * A₀ - P) with hU
  have harc : ∀ kh ∈ arcSet A₀ x,
      ∀ θ ∈ Set.uIoc (-(2 * L ^ A₀ / Y)) (2 * L ^ A₀ / Y), ‖arcTerm x d Y kh.1 kh.2 θ‖ ≤ U := by
    rintro ⟨k, h⟩ hkh θ hθ
    simp only [arcSet, mem_sigma, mem_Icc, mem_filter, mem_range] at hkh
    have hk1 : 1 ≤ k := hkh.1.1
    have hkL : (k : ℝ) ≤ L ^ A₀ :=
      (Nat.cast_le.2 hkh.1.2).trans (Nat.floor_le (by positivity))
    have : NeZero k := ⟨by omega⟩
    obtain ⟨lam, rfl⟩ : ∃ lam, θ = lam / Y := ⟨Y * θ, by field_simp⟩
    have hδ : 0 ≤ 2 * L ^ A₀ / Y := by positivity
    rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at hθ
    have hlam : |lam| ≤ 2 * L ^ A₀ := by
      have h₁ : |lam / Y| ≤ 2 * L ^ A₀ / Y := abs_le.2 ⟨hθ.1.le, hθ.2⟩
      rw [abs_div, abs_of_pos hY, div_le_div_iff_of_pos_right hY] at h₁
      exact h₁
    have hΛ : 1 ≤ 2 * L ^ A₀ := by
      have := Real.one_le_rpow hL hA₀0.le
      linarith
    obtain ⟨Kf, hKi, hKb, hK⟩ := hsep (2 * L ^ A₀) d.X lam hΛ hX2 hlam
    have hndvd : ∀ q : ℕ, L ^ A₀ < q → ¬q ∣ k := fun q hq hqk => by
      have : (q : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd (by omega) hqk
      linarith
    have hrough' : ∀ m : ℕ, m ≠ 0 → IsRough x m → Nat.Coprime m k := fun m hm hm' =>
      Nat.coprime_of_dvd fun q hq hqm => hndvd q
        (hrough.trans (hm' q (Nat.mem_primeFactors.2 ⟨hq, hqm, hm⟩)))
    have hunit : ∀ u ∈ sideSet x d, sideCoeff x d Y u ≠ 0 →
        IsUnit (sideLabel u : ZMod k) ∧ IsUnit (u.2.1 : ZMod k) ∧ IsUnit (u.2.2 : ZMod k) := by
      intro u hu hcu
      obtain ⟨hp, -, -⟩ := hmem u hu
      obtain ⟨-, hα, hβ⟩ := hcoeff u hcu
      obtain ⟨hm₁, -, hmr, -⟩ := hd.α_supp _ hα
      obtain ⟨hn₁, -, hnr, -⟩ := hd.β_supp _ hβ
      have hm0 : u.2.1 ≠ 0 := by
        rintro h0
        rw [h0, Nat.cast_zero] at hm₁
        linarith
      have hn0 : u.2.2 ≠ 0 := by
        rintro h0
        rw [h0, Nat.cast_zero] at hn₁
        linarith
      refine ⟨(ZMod.isUnit_iff_coprime _ _).2 ?_, (ZMod.isUnit_iff_coprime _ _).2
        (hrough' _ hm0 hmr), (ZMod.isUnit_iff_coprime _ _).2 (hrough' _ hn0 hnr)⟩
      exact Nat.Coprime.prod_left fun i _ =>
        (Nat.Prime.coprime_iff_not_dvd (TypeII.band_prime (Fintype.mem_piFinset.1 hp i))).2
          (hndvd _ (hband _ (hd.window i).1 _ (Fintype.mem_piFinset.1 hp i)))
    have hE : ∀ χ₁ χ₂ χ₃ : DirichletCharacter ℂ k, ∫ τ in (-(d.X * L ^ B))..(d.X * L ^ B),
        ‖labelPoly x d Y lam χ₁ τ * markedPoly d χ₂ τ * unmarkedPoly d χ₃ τ‖ ^ 2 ≤
          |CE| * L ^ (-A') := fun χ₁ χ₂ χ₃ =>
      (hEx d hd hP4 hKB j lam hlam k hk1 hkL χ₁ χ₂ χ₃).trans
        (mul_le_mul_of_nonneg_right (le_abs_self CE) (by positivity))
    have hM := fun (χ₁ χ₂ χ₃ : DirichletCharacter ℂ k) (a b : ℝ) (hab : a ≤ b) =>
      integral_norm_labelPoly_mul_sq_le hd hx1 hL hlog hY lam χ₁ χ₂ χ₃ hab
    have hn : ((Fintype.card (DirichletCharacter ℂ k) : ℝ) ^ 3) ≤ L ^ (3 * A₀) := by
      have h₁ : (Fintype.card (DirichletCharacter ℂ k) : ℝ) ≤ L ^ A₀ :=
        (Nat.cast_le.2 (card_dirichletCharacter_le k)).trans hkL
      calc ((Fintype.card (DirichletCharacter ℂ k) : ℝ) ^ 3) ≤ (L ^ A₀) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 3
        _ = L ^ (3 * A₀) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
          congr 1
          push_cast
          ring
    have hXT : d.X ≤ d.X * L ^ B :=
      le_mul_of_one_le_right hX.le (Real.one_le_rpow hL (by rw [hBP]; linarith))
    refine (norm_arcTerm_le hY hHm hHn k h lam (c := |C₀| * (2 * L ^ A₀) ^ 4 / d.X) hKi
      (fun τ σ => (hKb τ σ).trans (by gcongr; exact le_abs_self _)) hK hsupp hpos hunit hXT
      (Real.rpow_pos_of_pos hL0 (A' - P)) hE hM).trans ?_
    exact arcBound_le hL hX hY (by positivity) hn hP0.le hC₄0.le hBP hA'P
  rw [majorSquare_eq_sum_arcs]
  have hexp : L ^ (2 * A₀) * L ^ (10 * A₀ - P) * L ^ A₀ = L ^ (-(squarePrec Dstar + 1)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    rw [hP, majorPrec]
    ring
  have hδ : 0 ≤ 2 * L ^ A₀ / Y := by positivity
  calc ‖∑ kh ∈ arcSet A₀ x, ∫ θ in (-(2 * L ^ A₀ / Y))..(2 * L ^ A₀ / Y),
        arcTerm x d Y kh.1 kh.2 θ‖
      ≤ ∑ kh ∈ arcSet A₀ x, ‖∫ θ in (-(2 * L ^ A₀ / Y))..(2 * L ^ A₀ / Y),
          arcTerm x d Y kh.1 kh.2 θ‖ := norm_sum_le _ _
    _ ≤ ∑ _kh ∈ arcSet A₀ x, U * |2 * L ^ A₀ / Y - -(2 * L ^ A₀ / Y)| :=
        Finset.sum_le_sum fun kh hkh =>
          intervalIntegral.norm_integral_le_of_norm_le_const (harc kh hkh)
    _ = #(arcSet A₀ x) * (U * (4 * L ^ A₀ / Y)) := by
        rw [Finset.sum_const, nsmul_eq_mul, abs_of_nonneg (by linarith)]
        ring
    _ ≤ L ^ (2 * A₀) * (U * (4 * L ^ A₀ / Y)) := by
        gcongr
        exact card_arcSet_le A₀ x hL0
    _ = 64 * π * |C₀| * c₁ * d.X * Y * (L ^ (2 * A₀) * L ^ (10 * A₀ - P) * L ^ A₀) := by
        rw [hU]
        field_simp
        ring
    _ = 64 * π * |C₀| * c₁ * d.X * Y * L ^ (-(squarePrec Dstar + 1)) := by rw [hexp]
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
theorem rowPairing_eq (q A₀ x: ℝ) (d: Data K) (Y d₀: ℝ) :
    rowPairing q A₀ x d Y d₀ = (stateMass x d : ℂ) *
      ∑ u ∈ states x d Y d₀, ∑ u' ∈ states x d Y d₀,
        star (star (d.α (u.1.1 / listProd u.2)) * d.β u.1.2) *
          (rowEntry q A₀ x d Y d₀ u u' * (star (d.α (u'.1.1 / listProd u'.2)) * d.β u'.1.2)) := by
  unfold rowPairing stateInner
  congr 1
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [← sum_coe_sort (states x d Y d₀)]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_coe_sort (states x d Y d₀)]
  rfl
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset
theorem sum_sum_ite_mul_eq_le (A B: Finset ℕ) {N: ℕ} (hN: N ≠ 0) :
    ∑ m ∈ A, ∑ n ∈ B, (if m * n = N then (1 : ℝ) else 0) ≤ N.divisors.card := by
  have hm : ∀ m, ∑ n ∈ B, (if m * n = N then (1 : ℝ) else 0) ≤ if m ∣ N then 1 else 0 := by
    intro m
    rw [sum_boole]
    split_ifs with hdvd
    · have hcard : #{n ∈ B | m * n = N} ≤ 1 := by
        refine card_le_one.2 fun n hn n' hn' => ?_
        rw [mem_filter] at hn hn'
        have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => hN (by rw [← hn.2, h0, zero_mul])
        exact Nat.eq_of_mul_eq_mul_left hm0 (hn.2.trans hn'.2.symm)
      exact_mod_cast hcard
    · rw [Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff]
      exact fun n _ hmn => hdvd ⟨n, hmn.symm⟩
  calc ∑ m ∈ A, ∑ n ∈ B, (if m * n = N then (1 : ℝ) else 0)
      ≤ ∑ m ∈ A, (if m ∣ N then (1 : ℝ) else 0) := sum_le_sum fun m _ => hm m
    _ = #{m ∈ A | m ∣ N} := by rw [sum_boole]
    _ ≤ N.divisors.card := by
        refine Nat.cast_le.2 (card_le_card fun m hm => ?_)
        rw [mem_filter] at hm
        exact Nat.mem_divisors.2 ⟨hm.2, hN⟩
theorem sum_sum_mul_le (A B: Finset ℕ) {M: ℕ}
    (hAB : ∀ m ∈ A, ∀ n ∈ B, 1 ≤ m * n ∧ m * n ≤ M) {G : ℕ → ℝ} (hG : ∀ k, 0 ≤ G k) :
    ∑ m ∈ A, ∑ n ∈ B, G (m * n) ≤ ∑ k ∈ Icc 1 M, (k.divisors.card : ℝ) * G k := by
  have hsplit : ∀ m ∈ A, ∀ n ∈ B,
      G (m * n) = ∑ k ∈ Icc 1 M, (if m * n = k then (1 : ℝ) else 0) * G k := by
    intro m hm n hn
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_Icc.2 (hAB m hm n hn))]
  calc ∑ m ∈ A, ∑ n ∈ B, G (m * n)
      = ∑ k ∈ Icc 1 M, (∑ m ∈ A, ∑ n ∈ B, (if m * n = k then (1 : ℝ) else 0)) * G k := by
        rw [sum_congr rfl fun m hm => sum_congr rfl fun n hn => hsplit m hm n hn]
        simp_rw [Finset.sum_mul]
        exact (sum_congr rfl fun m _ => sum_comm).trans sum_comm
    _ ≤ ∑ k ∈ Icc 1 M, (k.divisors.card : ℝ) * G k := by
        refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (hG k)
        exact sum_sum_ite_mul_eq_le A B (by linarith [(mem_Icc.1 hk).1])
theorem card_filter_abs_sub_le (s: Finset ℕ) (c: ℝ) {a w: ℝ} (ha: 0 < a) (hw: 0 ≤ w) :
    (#{l ∈ s | |c - a * ((l : ℕ) : ℝ)| ≤ w} : ℝ) ≤ 2 * w / a + 1 := by
  set T := {l ∈ s | |c - a * ((l : ℕ) : ℝ)| ≤ w}
  rcases T.eq_empty_or_nonempty with hT | hT
  · rw [hT, card_empty, Nat.cast_zero]
    positivity
  set l₀ := T.min' hT
  have hl₀ : |c - a * l₀| ≤ w := (mem_filter.1 (T.min'_mem hT)).2
  have hsub : T ⊆ Icc l₀ (l₀ + ⌊2 * w / a⌋₊) := by
    intro l hl
    have hle : l₀ ≤ l := T.min'_le l hl
    have hlw : |c - a * l| ≤ w := (mem_filter.1 hl).2
    refine mem_Icc.2 ⟨hle, ?_⟩
    have hdiff : ((l - l₀ : ℕ) : ℝ) ≤ 2 * w / a := by
      rw [Nat.cast_sub hle, le_div_iff₀ ha]
      have h₁ := (abs_le.1 hl₀).2
      have h₂ := (abs_le.1 hlw).1
      nlinarith
    have := Nat.le_floor hdiff
    omega
  calc (#T : ℝ) ≤ #(Icc l₀ (l₀ + ⌊2 * w / a⌋₊)) := by exact_mod_cast card_le_card hsub
    _ = ⌊2 * w / a⌋₊ + 1 := by
        rw [Nat.card_Icc, show l₀ + ⌊2 * w / a⌋₊ + 1 - l₀ = ⌊2 * w / a⌋₊ + 1 by omega]
        push_cast
        ring
    _ ≤ 2 * w / a + 1 := by
        gcongr
        exact Nat.floor_le (by positivity)
theorem sum_sum_sum_comm {α β γ M: Type*} [AddCommMonoid M] (A: Finset α) (B: Finset β)
    (C : Finset γ) (f : α → β → γ → M) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a b c = ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, f a b c :=
  (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
open scoped Classical in
theorem sum_ite_exists_le (A B: Finset ℕ) {a b Z: ℕ} (ha: 0 < a) (hb: 0 < b)
    (hZ : ∀ m ∈ A, ∀ n ∈ B, ∀ h, 1 ≤ h → m * n - 1 = a * h → h ≤ Z) :
    ∑ m ∈ A, ∑ n ∈ B, ∑ r ∈ A, ∑ s ∈ B,
        (if ∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h then (1 : ℝ) else 0) ≤
      ∑ h ∈ Icc 1 Z, ((1 + a * h).divisors.card : ℝ) * (1 + b * h).divisors.card := by
  have hind : ∀ m ∈ A, ∀ n ∈ B, ∀ r s : ℕ,
      (if ∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h then (1 : ℝ) else 0) ≤
        ∑ h ∈ Icc 1 Z, (if m * n = 1 + a * h then (1 : ℝ) else 0) *
          (if r * s = 1 + b * h then 1 else 0) := by
    intro m hm n hn r s
    split_ifs with hex
    · obtain ⟨h, h1, hmn, hrs⟩ := hex
      have hah : 1 ≤ a * h := Nat.mul_pos ha h1
      have hbh : 1 ≤ b * h := Nat.mul_pos hb h1
      refine le_trans ?_ (single_le_sum (f := fun h => (if m * n = 1 + a * h then (1 : ℝ)
        else 0) * (if r * s = 1 + b * h then 1 else 0)) (fun h _ => by positivity)
        (mem_Icc.2 ⟨h1, hZ m hm n hn h h1 hmn⟩))
      rw [ite_eq_left (by omega), ite_eq_left (by omega), one_mul]
    · exact sum_nonneg fun h _ => by positivity
  calc ∑ m ∈ A, ∑ n ∈ B, ∑ r ∈ A, ∑ s ∈ B,
        (if ∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h then (1 : ℝ) else 0)
      ≤ ∑ m ∈ A, ∑ n ∈ B, ∑ r ∈ A, ∑ s ∈ B, ∑ h ∈ Icc 1 Z,
          (if m * n = 1 + a * h then (1 : ℝ) else 0) * (if r * s = 1 + b * h then 1 else 0) :=
        sum_le_sum fun m hm => sum_le_sum fun n hn => sum_le_sum fun r _ =>
          sum_le_sum fun s _ => hind m hm n hn r s
    _ = ∑ h ∈ Icc 1 Z, (∑ m ∈ A, ∑ n ∈ B, if m * n = 1 + a * h then (1 : ℝ) else 0) *
          ∑ r ∈ A, ∑ s ∈ B, if r * s = 1 + b * h then (1 : ℝ) else 0 := by
        rw [sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_sum_sum_comm _ _ _ _,
          sum_sum_sum_comm]
        refine sum_congr rfl fun h _ => ?_
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
    _ ≤ ∑ h ∈ Icc 1 Z, ((1 + a * h).divisors.card : ℝ) * (1 + b * h).divisors.card := by
        refine sum_le_sum fun h _ => mul_le_mul (sum_sum_ite_mul_eq_le A B (by omega))
          (sum_sum_ite_mul_eq_le A B (by omega)) ?_ (Nat.cast_nonneg _)
        exact sum_nonneg fun r _ => sum_nonneg fun s _ => by positivity
theorem sum_ite_abs_le (A B: Finset ℕ) {M: ℕ}
    (hAB : ∀ m ∈ A, ∀ n ∈ B, 1 ≤ m * n ∧ m * n ≤ M) {a b Y : ℝ} (hY : 0 < Y) (ha : Y < a)
    (hb : Y < b) :
    ∑ m ∈ A, ∑ n ∈ B, ∑ r ∈ A, ∑ s ∈ B,
        (if |b * ((m * n : ℕ) : ℝ) - a * ((r * s : ℕ) : ℝ)| ≤ 5 * Y then (1 : ℝ) else 0) ≤
      11 * ∑ k ∈ Icc 1 M, (k.divisors.card : ℝ) ^ 2 := by
  set g : ℕ → ℕ → ℝ := fun k l => if |b * (k : ℝ) - a * (l : ℝ)| ≤ 5 * Y then 1 else 0
  set τ : ℕ → ℝ := fun k => (k.divisors.card : ℝ)
  have hg : ∀ k l, 0 ≤ g k l := fun k l => by simp only [g]; split_ifs <;> norm_num
  have hrow : ∀ k, ∑ l ∈ Icc 1 M, g k l ≤ 11 := by
    intro k
    simp only [g]
    rw [sum_boole]
    refine (card_filter_abs_sub_le _ _ (hY.trans ha) (by linarith)).trans ?_
    rw [div_add_one (by linarith), div_le_iff₀ (by linarith)]
    linarith
  have hcol : ∀ l, ∑ k ∈ Icc 1 M, g k l ≤ 11 := by
    intro l
    simp only [g]
    simp_rw [abs_sub_comm (b * _)]
    rw [sum_boole]
    refine (card_filter_abs_sub_le _ _ (hY.trans hb) (by linarith)).trans ?_
    rw [div_add_one (by linarith), div_le_iff₀ (by linarith)]
    linarith
  calc ∑ m ∈ A, ∑ n ∈ B, ∑ r ∈ A, ∑ s ∈ B, g (m * n) (r * s)
      ≤ ∑ k ∈ Icc 1 M, τ k * ∑ r ∈ A, ∑ s ∈ B, g k (r * s) :=
        sum_sum_mul_le A B hAB (G := fun k => ∑ r ∈ A, ∑ s ∈ B, g k (r * s))
          fun k => sum_nonneg fun r _ => sum_nonneg fun s _ => hg _ _
    _ ≤ ∑ k ∈ Icc 1 M, τ k * ∑ l ∈ Icc 1 M, τ l * g k l :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_sum_mul_le A B hAB (hg k))
          (Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ Icc 1 M, ∑ l ∈ Icc 1 M, (τ k ^ 2 / 2 * g k l + τ l ^ 2 / 2 * g k l) := by
        refine sum_le_sum fun k _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun l _ => ?_
        have := hg k l
        nlinarith [sq_nonneg (τ k - τ l)]
    _ = ∑ k ∈ Icc 1 M, τ k ^ 2 / 2 * ∑ l ∈ Icc 1 M, g k l +
          ∑ l ∈ Icc 1 M, τ l ^ 2 / 2 * ∑ k ∈ Icc 1 M, g k l := by
        simp only [sum_add_distrib]
        congr 1
        · simp only [mul_sum]
        · rw [sum_comm]
          simp only [mul_sum]
    _ ≤ ∑ k ∈ Icc 1 M, τ k ^ 2 / 2 * 11 + ∑ l ∈ Icc 1 M, τ l ^ 2 / 2 * 11 := by
        gcongr with k _ l _
        · exact hrow k
        · exact hcol l
    _ = 11 * ∑ k ∈ Icc 1 M, τ k ^ 2 := by
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun k _ => by ring
end Erdos408.OneSided
end

section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
theorem norm_plateau_le (u: ℝ): ‖((plateau u: ℝ): ℂ)‖ ≤ 1 := by
  unfold plateau
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _
theorem abs_lt_of_plateau_ne_zero {u: ℝ} (h: plateau u ≠ 0): |u| < 5 := by
  by_contra hu
  exact h (smoothTransition.zero_of_nonpos (by linarith))
theorem norm_arcIntegral_le (A₀: ℝ) {x Y: ℝ} (hL: 0 < Real.log x) (hY: 0 < Y) (n: ℤ) :
    ‖arcIntegral A₀ x Y n‖ ≤ 4 * Real.log x ^ (3 * A₀) / Y := by
  set L := Real.log x
  set N := ⌊L ^ A₀⌋₊
  have hLA : 0 ≤ L ^ A₀ := Real.rpow_nonneg hL.le _
  have hc : 0 ≤ 2 * L ^ A₀ / Y := by positivity
  have harc : ∀ h k : ℕ, ‖∫ θ in (-(2 * L ^ A₀ / Y))..(2 * L ^ A₀ / Y),
      Complex.exp (2 * π * Complex.I * ((((h : ℝ) / k + θ) * n : ℝ) : ℂ))‖ ≤
        4 * L ^ A₀ / Y := by
    intro h k
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun θ _ => ?_).trans ?_
    · rw [show 2 * π * Complex.I * ((((h : ℝ) / k + θ) * n : ℝ) : ℂ) =
          ((2 * π * (((h : ℝ) / k + θ) * n) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact (Complex.norm_exp_ofReal_mul_I _).le
    · rw [one_mul, sub_neg_eq_add, abs_of_nonneg (by linarith)]
      exact le_of_eq (by ring)
  calc ‖arcIntegral A₀ x Y n‖
      ≤ ∑ k ∈ Icc 1 N, ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k),
          4 * L ^ A₀ / Y := by
        unfold arcIntegral
        refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
        exact (norm_sum_le _ _).trans (sum_le_sum fun h _ => harc h k)
    _ ≤ ∑ _k ∈ Icc 1 N, (N : ℝ) * (4 * L ^ A₀ / Y) := by
        refine sum_le_sum fun k hk => ?_
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (card_filter_le _ _).trans ((card_range k).le.trans (mem_Icc.1 hk).2)
    _ = (N : ℝ) * N * (4 * L ^ A₀ / Y) := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_assoc]
    _ ≤ L ^ A₀ * L ^ A₀ * (4 * L ^ A₀ / Y) := by
        have hN : (N : ℝ) ≤ L ^ A₀ := Nat.floor_le hLA
        gcongr
    _ = 4 * L ^ (3 * A₀) / Y := by
        rw [show 3 * A₀ = A₀ + A₀ + A₀ by ring, Real.rpow_add hL, Real.rpow_add hL]
        ring
theorem norm_majorWeight_le (A₀: ℝ) {x Y: ℝ} (hL: 0 < Real.log x) (hY: 0 < Y)
    (t a b : ℤ) :
    ‖majorWeight A₀ x Y t a b‖ ≤
      4 * Real.log x ^ (3 * A₀) / Y * (if |(t : ℝ)| ≤ 5 * Y then 1 else 0) := by
  unfold majorWeight
  split_ifs with ht
  · rw [mul_one, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_plateau_le _) |>.trans
      (norm_arcIntegral_le A₀ hL hY _)
  ·
    have hψ : plateau (t / Y) = 0 := by
      by_contra hψ
      have := abs_lt_of_plateau_ne_zero hψ
      rw [abs_div, abs_of_pos hY, div_lt_iff₀ hY] at this
      exact ht this.le
    rw [hψ, mul_zero, Complex.ofReal_zero, zero_mul, norm_zero]
open scoped Classical in
noncomputable def pairError (A₀ x : ℝ) (d : Data K) (Y : ℝ) (a b : ℕ) : ℂ :=
  ∑ m ∈ d.mRange, ∑ n ∈ d.nRange, ∑ r ∈ d.mRange, ∑ s ∈ d.nRange,
    d.α m * star (d.α r) * d.β n * star (d.β s) *
      ((if ∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h then 1 else 0) -
        majorWeight A₀ x Y (b * m * n - a * r * s) a b)
theorem cauchySquare_sub_majorSquare (A₀ x: ℝ) (d: Data K) (Y: ℝ) :
    cauchySquare x d Y - majorSquare A₀ x d Y =
      ((d.bandMass x)⁻¹ ^ 2 : ℝ) * ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
        (dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y) : ℝ) *
          pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) := by
  unfold cauchySquare majorSquare pairError
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p' _ => ?_
  rw [← mul_sub]
  congr 1
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun s _ => ?_
  split_ifs <;> ring
theorem norm_pairError_le (A₀: ℝ) {C x: ℝ} {d: Data K} (hL: 0 < Real.log x)
    (hα : ∀ m, ‖d.α m‖ ≤ Real.log x ^ C) (hβ : ∀ n, ‖d.β n‖ ≤ Real.log x ^ C)
    (hHm : 1 ≤ d.Hm) (hHn : 1 ≤ d.Hn) {Y : ℝ} (hY : 0 < Y) {a b : ℕ} (ha : Y < a)
    (hb : Y < b) :
    ‖pairError A₀ x d Y a b‖ ≤ Real.log x ^ (4 * C) *
      (∑ h ∈ Icc 1 ⌊4 * d.X / Y⌋₊, ((1 + a * h).divisors.card : ℝ) *
          (1 + b * h).divisors.card +
        4 * Real.log x ^ (3 * A₀) / Y *
          (11 * ∑ k ∈ Icc 1 (⌊2 * d.Hm⌋₊ * ⌊2 * d.Hn⌋₊), (k.divisors.card : ℝ) ^ 2)) := by
  classical
  set L := Real.log x
  set w := 4 * L ^ (3 * A₀) / Y
  have hw : 0 ≤ w := by positivity
  have ha0 : 0 < a := by exact_mod_cast hY.trans ha
  have hb0 : 0 < b := by exact_mod_cast hY.trans hb
  have hrange : ∀ m ∈ d.mRange, ∀ n ∈ d.nRange,
      1 ≤ m * n ∧ m * n ≤ ⌊2 * d.Hm⌋₊ * ⌊2 * d.Hn⌋₊ ∧ ((m * n : ℕ) : ℝ) ≤ 4 * d.X := by
    intro m hm n hn
    rw [Data.mRange, mem_Icc] at hm
    rw [Data.nRange, mem_Icc] at hn
    have hm1 : 1 ≤ m := (Nat.one_le_ceil_iff.2 (by linarith)).trans hm.1
    have hn1 : 1 ≤ n := (Nat.one_le_ceil_iff.2 (by linarith)).trans hn.1
    have hm2 : (m : ℝ) ≤ 2 * d.Hm := (Nat.le_floor_iff (by linarith)).1 hm.2
    have hn2 : (n : ℝ) ≤ 2 * d.Hn := (Nat.le_floor_iff (by linarith)).1 hn.2
    refine ⟨Nat.mul_le_mul hm1 hn1, Nat.mul_le_mul hm.2 hn.2, ?_⟩
    push_cast
    unfold Data.X
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hZ : ∀ m ∈ d.mRange, ∀ n ∈ d.nRange, ∀ h, 1 ≤ h → m * n - 1 = a * h →
      h ≤ ⌊4 * d.X / Y⌋₊ := by
    intro m hm n hn h h1 hmn
    refine Nat.le_floor ?_
    have hah : ((a * h : ℕ) : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have := (hrange m hm n hn).2.2
    push_cast at hah this
    have hYh : Y * h ≤ a * h := mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg _)
    rw [le_div_iff₀ hY]
    linarith
  have hcoef : ∀ m n r s : ℕ, ‖d.α m * star (d.α r) * d.β n * star (d.β s)‖ ≤ L ^ (4 * C) := by
    intro m n r s
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star,
      show 4 * C = C + C + C + C by ring, Real.rpow_add hL, Real.rpow_add hL, Real.rpow_add hL]
    gcongr
    exacts [hα m, hα r, hβ n, hβ s]
  have hterm : ∀ m n r s : ℕ,
      ‖d.α m * star (d.α r) * d.β n * star (d.β s) *
        ((if ∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h then 1 else 0) -
          majorWeight A₀ x Y (b * m * n - a * r * s) a b)‖ ≤
      L ^ (4 * C) * ((if ∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h then 1 else 0) +
        w * (if |(b : ℝ) * ((m * n : ℕ) : ℝ) - a * ((r * s : ℕ) : ℝ)| ≤ 5 * Y then 1 else 0)) := by
    intro m n r s
    rw [norm_mul]
    refine mul_le_mul (hcoef m n r s) ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
      (norm_nonneg _) (by positivity)
    · split_ifs <;> simp
    · refine (norm_majorWeight_le A₀ hL hY _ _ _).trans_eq ?_
      push_cast
      simp only [w, L]
      ring_nf
  calc ‖pairError A₀ x d Y a b‖
      ≤ ∑ m ∈ d.mRange, ∑ n ∈ d.nRange, ∑ r ∈ d.mRange, ∑ s ∈ d.nRange,
          L ^ (4 * C) * ((if ∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h then 1 else 0) +
            w * (if |(b : ℝ) * ((m * n : ℕ) : ℝ) - a * ((r * s : ℕ) : ℝ)| ≤ 5 * Y then 1
              else 0)) := by
        unfold pairError
        refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
        exact (norm_sum_le _ _).trans (sum_le_sum fun s _ => hterm m n r s)
    _ = L ^ (4 * C) * (∑ m ∈ d.mRange, ∑ n ∈ d.nRange, ∑ r ∈ d.mRange, ∑ s ∈ d.nRange,
          (if ∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h then (1 : ℝ) else 0) +
          w * ∑ m ∈ d.mRange, ∑ n ∈ d.nRange, ∑ r ∈ d.mRange, ∑ s ∈ d.nRange,
            (if |(b : ℝ) * ((m * n : ℕ) : ℝ) - a * ((r * s : ℕ) : ℝ)| ≤ 5 * Y then (1 : ℝ)
              else 0)) := by
        simp only [mul_sum, ← sum_add_distrib, mul_add]
    _ ≤ _ := by
        gcongr
        · exact sum_ite_exists_le _ _ ha0 hb0 hZ
        · exact sum_ite_abs_le _ _ (fun m hm n hn => ⟨(hrange m hm n hn).1,
            (hrange m hm n hn).2.1⟩) hY ha hb
theorem norm_pairError_le_of (A₀: ℝ) {C x: ℝ} {d: Data K} (hL: 1 ≤ Real.log x)
    (hα : ∀ m, ‖d.α m‖ ≤ Real.log x ^ C) (hβ : ∀ n, ‖d.β n‖ ≤ Real.log x ^ C)
    (hHm : 1 ≤ d.Hm) (hHn : 1 ≤ d.Hn) (hX : 1 ≤ d.X)
    (hlog : 1 + Real.log (17 * d.X) ≤ 2 * Real.log x) {Y : ℝ} (hY : 0 < Y)
    (h34 : (17 * d.X) ^ (3 / 4 : ℝ) ≤ d.X / Y) {a b : ℕ} (ha : Y < a) (hb : Y < b)
    (ha4 : (a : ℝ) < 4 * Y) (hb4 : (b : ℝ) < 4 * Y) :
    ‖pairError A₀ x d Y a b‖ ≤ d.X / Y * Real.log x ^ (4 * C) * Real.log x ^ 3 *
      (160 + 1408 * Real.log x ^ (3 * A₀)) := by
  set L := Real.log x
  set Z := ⌊4 * d.X / Y⌋₊
  set M := ⌊2 * d.Hm⌋₊ * ⌊2 * d.Hn⌋₊
  have hL0 : 0 < L := by linarith
  have h17 : 1 ≤ 17 * d.X := by linarith
  have hXY : 0 ≤ d.X / Y := div_nonneg (by linarith) hY.le
  have hcube : ∀ N : ℕ, (N : ℝ) ≤ 17 * d.X → (1 + Real.log N) ^ 3 ≤ (2 * L) ^ 3 := by
    intro N hN
    have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    refine pow_le_pow_left₀ (by linarith) ?_ 3
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      linarith [Real.log_nonneg h17]
    · linarith [Real.log_le_log (by exact_mod_cast h0) hN]
  have hM : (M : ℝ) ≤ 4 * d.X := by
    have h₁ : (⌊2 * d.Hm⌋₊ : ℝ) ≤ 2 * d.Hm := Nat.floor_le (by linarith)
    have h₂ : (⌊2 * d.Hn⌋₊ : ℝ) ≤ 2 * d.Hn := Nat.floor_le (by linarith)
    simp only [M, Nat.cast_mul]
    unfold Data.X
    nlinarith [Nat.cast_nonneg (α := ℝ) ⌊2 * d.Hm⌋₊, Nat.cast_nonneg (α := ℝ) ⌊2 * d.Hn⌋₊]
  have hS : ∑ k ∈ Icc 1 M, (k.divisors.card : ℝ) ^ 2 ≤ 32 * d.X * L ^ 3 := by
    refine (sum_card_divisors_sq_le M).trans ?_
    calc (M : ℝ) * (1 + Real.log M) ^ 3 ≤ (4 * d.X) * (2 * L) ^ 3 :=
          mul_le_mul hM (hcube M (by linarith)) (by positivity) (by linarith)
      _ = 32 * d.X * L ^ 3 := by ring
  have hZ : (Z : ℝ) ≤ 4 * d.X / Y := Nat.floor_le (by positivity)
  have hprog : ∀ l : ℕ, (l : ℝ) < 4 * Y →
      ∑ h ∈ Icc 1 Z, (((1 + l * h).divisors.card : ℕ) : ℝ) ^ 2 ≤ 160 * (d.X / Y) * L ^ 3 := by
    intro l hl
    have hlZ : ((1 + l * Z : ℕ) : ℝ) ≤ 17 * d.X := by
      push_cast
      have : (l : ℝ) * Z ≤ 4 * Y * (4 * d.X / Y) :=
        mul_le_mul hl.le hZ (Nat.cast_nonneg _) (by linarith)
      rw [show 4 * Y * (4 * d.X / Y) = 16 * d.X by field_simp; ring] at this
      linarith
    refine (sum_card_divisors_one_add_mul_sq_le l Z).trans ?_
    have h₁ : ((1 + l * Z : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ d.X / Y :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hlZ (by norm_num)).trans h34
    calc 4 * (Z + ((1 + l * Z : ℕ) : ℝ) ^ (3 / 4 : ℝ)) * (1 + Real.log ((1 + l * Z : ℕ) : ℝ)) ^ 3
        ≤ 4 * (4 * d.X / Y + d.X / Y) * (2 * L) ^ 3 :=
          mul_le_mul (by gcongr) (hcube _ hlZ)
            (pow_nonneg (by linarith [Real.log_natCast_nonneg (1 + l * Z)]) 3) (by positivity)
      _ = 160 * (d.X / Y) * L ^ 3 := by ring
  have hR : ∑ h ∈ Icc 1 Z, ((1 + a * h).divisors.card : ℝ) * (1 + b * h).divisors.card ≤
      160 * (d.X / Y) * L ^ 3 := by
    calc ∑ h ∈ Icc 1 Z, ((1 + a * h).divisors.card : ℝ) * (1 + b * h).divisors.card
        ≤ ∑ h ∈ Icc 1 Z, ((((1 + a * h).divisors.card : ℕ) : ℝ) ^ 2 +
            (((1 + b * h).divisors.card : ℕ) : ℝ) ^ 2) / 2 :=
          sum_le_sum fun h _ => by
            nlinarith [sq_nonneg (((1 + a * h).divisors.card : ℝ) - (1 + b * h).divisors.card)]
      _ = (∑ h ∈ Icc 1 Z, (((1 + a * h).divisors.card : ℕ) : ℝ) ^ 2 +
            ∑ h ∈ Icc 1 Z, (((1 + b * h).divisors.card : ℕ) : ℝ) ^ 2) / 2 := by
          rw [← sum_add_distrib, sum_div]
      _ ≤ (160 * (d.X / Y) * L ^ 3 + 160 * (d.X / Y) * L ^ 3) / 2 := by
          gcongr
          exacts [hprog a ha4, hprog b hb4]
      _ = 160 * (d.X / Y) * L ^ 3 := by ring
  refine (norm_pairError_le A₀ hL0 hα hβ hHm hHn hY ha hb).trans ?_
  have hLA : 0 ≤ L ^ (3 * A₀) := Real.rpow_nonneg hL0.le _
  calc L ^ (4 * C) * (∑ h ∈ Icc 1 Z, ((1 + a * h).divisors.card : ℝ) *
          (1 + b * h).divisors.card +
        4 * L ^ (3 * A₀) / Y * (11 * ∑ k ∈ Icc 1 M, (k.divisors.card : ℝ) ^ 2))
      ≤ L ^ (4 * C) * (160 * (d.X / Y) * L ^ 3 +
          4 * L ^ (3 * A₀) / Y * (11 * (32 * d.X * L ^ 3))) := by
        gcongr
    _ = d.X / Y * L ^ (4 * C) * L ^ 3 * (160 + 1408 * L ^ (3 * A₀)) := by
        field_simp
        ring
end Erdos408.OneSided
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
