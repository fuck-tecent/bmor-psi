import Conjectures.TriangleLogSaving.Am110a.Kernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Conjectures.TriangleLogSaving.Pc04.KernExplicit

open MeasureTheory Set Filter AM110Seed AM110Tent
open scoped Topology ArithmeticFunction.vonMangoldt

noncomputable section

/-- Smoothly vanishing-at-zero bilateral exponential kernel on `(0, ∞)` centered at `L ≥ 0`. -/
def hKern (L u : ℝ) : ℝ :=
  if 0 < u then
    Real.exp (-2 * |u - L|) - Real.exp (-2 * L) * (5 * Real.exp (-2 * u) - 4 * Real.exp (-3 * u))
  else 0

/-- Exact Laplace transform of `hKern L` for `Re(w) < 2`, `w ≠ -2`. -/
def hHat (L : ℝ) (w : ℂ) : ℂ :=
  4 * Complex.exp (w * (L : ℂ)) / (4 - w ^ 2) -
    20 * Complex.exp ((-2 * L : ℝ) : ℂ) / ((2 + w) * (2 - w) * (3 - w))

def fCos (L s u : ℝ) : ℝ := hKern L u * Real.cos (s * u)
def fSin (L s u : ℝ) : ℝ := hKern L u * Real.sin (s * u)

/-- Dirichlet series term appearing on the prime side of the explicit formula. -/
def dirTerm (L s : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ((Λ n * hKern L (Real.log n) / Real.sqrt n : ℝ) : ℂ) * ((n : ℂ) ^ (-(s : ℂ) * Complex.I))

lemma hKern_zero (L : ℝ) : hKern L 0 = 0 := by
  simp [hKern]

lemma hKern_of_nonpos {L u : ℝ} (hu : u ≤ 0) : hKern L u = 0 := by
  simp [hKern, not_lt.mpr hu]

lemma fCos_zero (L s : ℝ) : fCos L s 0 = 0 := by
  simp [fCos, hKern_zero]

lemma fSin_zero (L s : ℝ) : fSin L s 0 = 0 := by
  simp [fSin, hKern_zero]

lemma hKern_continuous {L : ℝ} (hL : 0 ≤ L) : Continuous (hKern L) := by
  let g : ℝ → ℝ := fun u =>
    Real.exp (-2 * |u - L|) - Real.exp (-2 * L) * (5 * Real.exp (-2 * u) - 4 * Real.exp (-3 * u))
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 : g 0 = 0 := by
    simp [g, abs_of_nonneg hL]
    ring
  have heq : hKern L = Set.piecewise (Set.Ioi (0 : ℝ)) g (fun _ => 0) := by
    ext u
    simp [hKern, Set.piecewise, g]
  rw [heq]
  refine Continuous.piecewise (fun u hu => ?_) hg continuous_const
  rw [frontier_Ioi, Set.mem_singleton_iff] at hu
  subst hu
  exact hg0

lemma hKern_abs_le {L u : ℝ} (hL : 0 ≤ L) : |hKern L u| ≤ 10 * Real.exp (-2 * |u - L|) := by
  by_cases hu : 0 < u
  · simp only [hKern, ite_eq_left hu]
    have h1 : |u - L| ≤ u + L := by
      rw [abs_le]
      constructor <;> linarith
    have he1 : Real.exp (-2 * L) * Real.exp (-2 * u) ≤ Real.exp (-2 * |u - L|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (-2 * L) * Real.exp (-3 * u) ≤ Real.exp (-2 * |u - L|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hrewrite :
        Real.exp (-2 * |u - L|) - Real.exp (-2 * L) * (5 * Real.exp (-2 * u) - 4 * Real.exp (-3 * u)) =
        Real.exp (-2 * |u - L|) - 5 * (Real.exp (-2 * L) * Real.exp (-2 * u)) +
          4 * (Real.exp (-2 * L) * Real.exp (-3 * u)) := by ring
    rw [hrewrite]
    have htri := abs_add_le
      (Real.exp (-2 * |u - L|) - 5 * (Real.exp (-2 * L) * Real.exp (-2 * u)))
      (4 * (Real.exp (-2 * L) * Real.exp (-3 * u)))
    have htri2 := abs_sub (Real.exp (-2 * |u - L|)) (5 * (Real.exp (-2 * L) * Real.exp (-2 * u)))
    have ha1 : |Real.exp (-2 * |u - L|)| = Real.exp (-2 * |u - L|) := abs_of_pos (Real.exp_pos _)
    have ha2 : |5 * (Real.exp (-2 * L) * Real.exp (-2 * u))| =
        5 * (Real.exp (-2 * L) * Real.exp (-2 * u)) := by
      rw [abs_of_pos (by positivity)]
    have ha3 : |4 * (Real.exp (-2 * L) * Real.exp (-3 * u))| =
        4 * (Real.exp (-2 * L) * Real.exp (-3 * u)) := by
      rw [abs_of_pos (by positivity)]
    linarith
  · simp only [hKern, ite_eq_right hu, abs_zero]
    positivity

lemma hKern_exp_decay {L u : ℝ} (hL : 0 ≤ L) (_hu : 0 < u) :
    |hKern L u| ≤ 10 * Real.exp (2 * L) * Real.exp (-2 * u) := by
  refine (hKern_abs_le hL).trans ?_
  have h1 : u - L ≤ |u - L| := le_abs_self _
  have h2 : -2 * |u - L| ≤ 2 * L + (-2 * u) := by linarith
  calc
    10 * Real.exp (-2 * |u - L|) ≤ 10 * Real.exp (2 * L + (-2 * u)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num)
    _ = 10 * Real.exp (2 * L) * Real.exp (-2 * u) := by rw [Real.exp_add]; ring

lemma integrableOn_hKern_exp_Ioi {L : ℝ} (hL : 0 ≤ L) {w : ℂ} (hw : w.re < 2) :
    IntegrableOn (fun u : ℝ => (hKern L u : ℂ) * Complex.exp (w * (u : ℂ))) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun u : ℝ => (hKern L u : ℂ) * Complex.exp (w * (u : ℂ))) :=
    (Complex.continuous_ofReal.comp (hKern_continuous hL)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hneg : w.re - 2 < 0 := by linarith
  have hdom : IntegrableOn (fun u : ℝ => (10 * Real.exp (2 * L)) * Real.exp ((w.re - 2) * u))
      (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi hneg 0).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (w * (u : ℂ)).re = w.re * u := by
    simp [Complex.mul_re]
  rw [hre]
  calc
    |hKern L u| * Real.exp (w.re * u)
      ≤ (10 * Real.exp (2 * L) * Real.exp (-2 * u)) * Real.exp (w.re * u) :=
        mul_le_mul_of_nonneg_right (hKern_exp_decay hL hu) (Real.exp_pos _).le
    _ = (10 * Real.exp (2 * L)) * Real.exp ((w.re - 2) * u) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

lemma integral_cexp_Ioc {a : ℂ} (ha : a ≠ 0) {L : ℝ} (hL : 0 ≤ L) :
    (∫ u in Ioc (0 : ℝ) L, Complex.exp (a * (u : ℂ))) = (Complex.exp (a * (L : ℂ)) - 1) / a := by
  rw [← intervalIntegral.integral_of_le hL]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun t : ℝ => Complex.exp (a * (t : ℂ)) / a) (Complex.exp (a * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => a * (t : ℂ)) a x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a
    have h2 := (Complex.hasDerivAt_exp (a * (x : ℂ))).comp x h1
    simpa [mul_div_cancel_right₀ _ ha] using h2.div_const a
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (a * (t : ℂ))) volume 0 L :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [sub_div]

lemma integral_cexp_Ioi {a : ℂ} (ha : a.re < 0) (b : ℝ) :
    (∫ u in Ioi b, Complex.exp (a * (u : ℂ))) = -Complex.exp (a * (b : ℂ)) / a := by
  exact integral_exp_mul_complex_Ioi ha b

lemma integral_hKern_exp {L : ℝ} (hL : 0 ≤ L) {w : ℂ} (hw : w.re < 2) (hw2 : w ≠ -2) :
    (∫ u in Ioi (0 : ℝ), (hKern L u : ℂ) * Complex.exp (w * (u : ℂ))) = hHat L w := by
  have hw2' : 2 + w ≠ 0 := by
    intro h
    apply hw2
    linear_combination h
  have hw2m : w - 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hw3m : w - 3 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hre2 : (w - 2).re < 0 := by simp; linarith
  have hre3 : (w - 3).re < 0 := by simp; linarith
  -- Split hKern into the bilateral piece and the two exponential correction pieces
  let g1 : ℝ → ℂ := fun u => (Real.exp (-2 * |u - L|) : ℂ) * Complex.exp (w * (u : ℂ))
  let g2 : ℝ → ℂ := fun u =>
    ((5 * Real.exp (-2 * L) : ℝ) : ℂ) * Complex.exp ((w - 2) * (u : ℂ))
  let g3 : ℝ → ℂ := fun u =>
    ((4 * Real.exp (-2 * L) : ℝ) : ℂ) * Complex.exp ((w - 3) * (u : ℂ))
  have hg_eq : ∀ u ∈ Ioi (0 : ℝ),
      (hKern L u : ℂ) * Complex.exp (w * (u : ℂ)) = g1 u - g2 u + g3 u := by
    intro u hu
    have hu0 : 0 < u := hu
    simp only [hKern, ite_eq_left hu0, g1, g2, g3,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_exp]
    have he2 : Complex.exp ((-2 : ℂ) * (u : ℂ)) * Complex.exp (w * (u : ℂ)) =
        Complex.exp ((w - 2) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he3 : Complex.exp ((-3 : ℂ) * (u : ℂ)) * Complex.exp (w * (u : ℂ)) =
        Complex.exp ((w - 3) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hmul :
        (Complex.exp ((-2 : ℂ) * (|u - L| : ℝ)) -
          Complex.exp ((-2 : ℂ) * (L : ℂ)) * (5 * Complex.exp ((-2 : ℂ) * (u : ℂ)) -
            4 * Complex.exp ((-3 : ℂ) * (u : ℂ)))) * Complex.exp (w * (u : ℂ)) =
        Complex.exp ((-2 : ℂ) * (|u - L| : ℝ)) * Complex.exp (w * (u : ℂ)) -
          5 * Complex.exp ((-2 : ℂ) * (L : ℂ)) * (Complex.exp ((-2 : ℂ) * (u : ℂ)) * Complex.exp (w * (u : ℂ))) +
          4 * Complex.exp ((-2 : ℂ) * (L : ℂ)) * (Complex.exp ((-3 : ℂ) * (u : ℂ)) * Complex.exp (w * (u : ℂ))) := by
      ring
    simp only [Complex.ofReal_neg, Complex.ofReal_ofNat] at hmul ⊢
    rw [hmul, he2, he3]
  have hg2_int : IntegrableOn g2 (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_complex_Ioi hre2 0).const_mul _
  have hg3_int : IntegrableOn g3 (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_complex_Ioi hre3 0).const_mul _
  have hg1_int : IntegrableOn g1 (Ioi (0 : ℝ)) := by
    have hcont : Continuous g1 := by unfold g1; fun_prop
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (2 * L) * Real.exp ((w.re - 2) * u)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    simp only [g1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have h1 : u - L ≤ |u - L| := le_abs_self _
    have h2 : -2 * |u - L| + w.re * u ≤ 2 * L + (w.re - 2) * u := by linarith
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr h2
  rw [setIntegral_congr_fun measurableSet_Ioi hg_eq]
  have h12 : IntegrableOn (fun u => g1 u - g2 u) (Ioi (0 : ℝ)) := hg1_int.sub hg2_int
  rw [integral_add h12 hg3_int, integral_sub hg1_int hg2_int]
  -- Evaluate g2 and g3 integrals
  have hI2 : (∫ u in Ioi (0 : ℝ), g2 u) =
      ((5 * Real.exp (-2 * L) : ℝ) : ℂ) * (-(1 : ℂ) / (w - 2)) := by
    dsimp only [g2]
    rw [integral_const_mul, integral_cexp_Ioi hre2 0]
    simp
  have hI3 : (∫ u in Ioi (0 : ℝ), g3 u) =
      ((4 * Real.exp (-2 * L) : ℝ) : ℂ) * (-(1 : ℂ) / (w - 3)) := by
    dsimp only [g3]
    rw [integral_const_mul, integral_cexp_Ioi hre3 0]
    simp
  -- Split g1 integral on Ioi 0 = Ioc 0 L ∪ Ioi L
  have hI1 : (∫ u in Ioi (0 : ℝ), g1 u) =
      Complex.exp ((-2 * L : ℝ) : ℂ) * ((Complex.exp ((2 + w) * (L : ℂ)) - 1) / (2 + w)) +
      Complex.exp ((2 * L : ℝ) : ℂ) * (-Complex.exp ((w - 2) * (L : ℂ)) / (w - 2)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hL,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hg1_int.mono_set (Set.Ioc_subset_Ioi_self))
          (hg1_int.mono_set (Set.Ioi_subset_Ioi hL))]
    have hleft : (∫ u in Ioc (0 : ℝ) L, g1 u) =
        Complex.exp ((-2 * L : ℝ) : ℂ) * ((Complex.exp ((2 + w) * (L : ℂ)) - 1) / (2 + w)) := by
      have heqL : ∀ u ∈ Ioc (0 : ℝ) L,
          g1 u = Complex.exp ((-2 * L : ℝ) : ℂ) * Complex.exp ((2 + w) * (u : ℂ)) := by
        intro u hu
        simp only [g1, abs_of_nonpos (sub_nonpos.mpr hu.2), Complex.ofReal_exp]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioc heqL, integral_const_mul, integral_cexp_Ioc hw2' hL]
    have hright : (∫ u in Ioi L, g1 u) =
        Complex.exp ((2 * L : ℝ) : ℂ) * (-Complex.exp ((w - 2) * (L : ℂ)) / (w - 2)) := by
      have heqR : ∀ u ∈ Ioi L,
          g1 u = Complex.exp ((2 * L : ℝ) : ℂ) * Complex.exp ((w - 2) * (u : ℂ)) := by
        intro u hu
        have hgt : L < u := hu
        simp only [g1, abs_of_pos (sub_pos.mpr hgt), Complex.ofReal_exp]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi heqR, integral_const_mul, integral_cexp_Ioi hre2 L]
    rw [hleft, hright]
  rw [hI1, hI2, hI3]
  -- Algebraic simplification to hHat L w
  have he_a : Complex.exp ((-2 * L : ℝ) : ℂ) * Complex.exp ((2 + w) * (L : ℂ)) =
      Complex.exp (w * (L : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he_b : Complex.exp ((2 * L : ℝ) : ℂ) * Complex.exp ((w - 2) * (L : ℂ)) =
      Complex.exp (w * (L : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2mw : 2 - w ≠ 0 := by intro h; apply hw2m; linear_combination -h
  have h3mw : 3 - w ≠ 0 := by intro h; apply hw3m; linear_combination -h
  have hfac : (4 : ℂ) - w ^ 2 = (2 + w) * (2 - w) := by ring
  unfold hHat
  rw [hfac, ← mul_div_assoc, mul_sub, he_a, mul_one, ← mul_div_assoc, mul_neg, he_b]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_exp, Complex.ofReal_neg]
  field_simp [hw2', hw2m, hw3m, h2mw, h3mw]
  ring

lemma lap_eq_Ioi_of_nonpos {f : ℝ → ℝ} (hf : ∀ u ≤ 0, f u = 0) (z : ℂ) :
    lap f z = ∫ u in Ioi (0 : ℝ), (f u : ℂ) * Complex.exp (z * (u : ℂ)) := by
  unfold lap
  have hcompl : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := Set.compl_Ioi
  have hzero : ∀ u ∈ Iic (0 : ℝ), (f u : ℂ) * Complex.exp (z * (u : ℂ)) = 0 := by
    intro u hu
    simp [hf u hu]
  by_cases hi : Integrable (fun u : ℝ => (f u : ℂ) * Complex.exp (z * (u : ℂ)))
  · rw [← integral_add_compl measurableSet_Ioi hi, hcompl,
        setIntegral_congr_fun measurableSet_Iic hzero, integral_zero, add_zero]
  · have hni : ¬ IntegrableOn (fun u : ℝ => (f u : ℂ) * Complex.exp (z * (u : ℂ))) (Ioi (0 : ℝ)) := by
      intro hion
      apply hi
      have hiic : IntegrableOn (fun u : ℝ => (f u : ℂ) * Complex.exp (z * (u : ℂ))) (Ioi (0 : ℝ))ᶜ := by
        rw [hcompl]
        exact (integrableOn_zero).congr_fun (fun u hu => (hzero u hu).symm) measurableSet_Iic
      rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ))]
      exact integrableOn_union.mpr ⟨hion, hiic⟩
    rw [integral_undef hi, integral_undef hni]

lemma physicalPole_fCos {L s : ℝ} (hL : 0 ≤ L) {w : ℂ} (hw : w.re < 5 / 2)
    (hw1 : (w - 1 / 2) + (s : ℂ) * Complex.I ≠ -2)
    (hw2 : (w - 1 / 2) - (s : ℂ) * Complex.I ≠ -2) :
    physicalPole (fCos L s) w =
      (hHat L ((w - 1 / 2) + (s : ℂ) * Complex.I) +
       hHat L ((w - 1 / 2) - (s : ℂ) * Complex.I)) / 2 := by
  unfold physicalPole fCos
  have hre1 : ((w - 1 / 2) + (s : ℂ) * Complex.I).re < 2 := by simp; linarith
  have hre2 : ((w - 1 / 2) - (s : ℂ) * Complex.I).re < 2 := by simp; linarith
  have heq : ∀ u : ℝ,
      ((hKern L u * Real.cos (s * u) : ℝ) : ℂ) * Complex.exp ((w - 1 / 2) * (u : ℂ)) =
      ((hKern L u : ℂ) * Complex.exp (((w - 1 / 2) + (s : ℂ) * Complex.I) * (u : ℂ)) +
       (hKern L u : ℂ) * Complex.exp (((w - 1 / 2) - (s : ℂ) * Complex.I) * (u : ℂ))) / 2 := by
    intro u
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
    have h1 : Complex.exp (((s * u : ℝ) : ℂ) * Complex.I) * Complex.exp ((w - 1 / 2) * (u : ℂ)) =
        Complex.exp (((w - 1 / 2) + (s : ℂ) * Complex.I) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-((s * u : ℝ) : ℂ) * Complex.I) * Complex.exp ((w - 1 / 2) * (u : ℂ)) =
        Complex.exp (((w - 1 / 2) - (s : ℂ) * Complex.I) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← h1, ← h2]
    ring
  simp_rw [heq]
  rw [integral_div,
      integral_add (integrableOn_hKern_exp_Ioi hL hre1) (integrableOn_hKern_exp_Ioi hL hre2),
      integral_hKern_exp hL hre1 hw1, integral_hKern_exp hL hre2 hw2]

lemma physicalPole_fSin {L s : ℝ} (hL : 0 ≤ L) {w : ℂ} (hw : w.re < 5 / 2)
    (hw1 : (w - 1 / 2) + (s : ℂ) * Complex.I ≠ -2)
    (hw2 : (w - 1 / 2) - (s : ℂ) * Complex.I ≠ -2) :
    physicalPole (fSin L s) w =
      (hHat L ((w - 1 / 2) + (s : ℂ) * Complex.I) -
       hHat L ((w - 1 / 2) - (s : ℂ) * Complex.I)) / (2 * Complex.I) := by
  unfold physicalPole fSin
  have hre1 : ((w - 1 / 2) + (s : ℂ) * Complex.I).re < 2 := by simp; linarith
  have hre2 : ((w - 1 / 2) - (s : ℂ) * Complex.I).re < 2 := by simp; linarith
  have heq : ∀ u : ℝ,
      ((hKern L u * Real.sin (s * u) : ℝ) : ℂ) * Complex.exp ((w - 1 / 2) * (u : ℂ)) =
      ((hKern L u : ℂ) * Complex.exp (((w - 1 / 2) + (s : ℂ) * Complex.I) * (u : ℂ)) -
       (hKern L u : ℂ) * Complex.exp (((w - 1 / 2) - (s : ℂ) * Complex.I) * (u : ℂ))) /
        (2 * Complex.I) := by
    intro u
    rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.exp (((s * u : ℝ) : ℂ) * Complex.I) * Complex.exp ((w - 1 / 2) * (u : ℂ)) =
        Complex.exp (((w - 1 / 2) + (s : ℂ) * Complex.I) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-((s * u : ℝ) : ℂ) * Complex.I) * Complex.exp ((w - 1 / 2) * (u : ℂ)) =
        Complex.exp (((w - 1 / 2) - (s : ℂ) * Complex.I) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← h1, ← h2]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  simp_rw [heq]
  rw [integral_div,
      integral_sub (integrableOn_hKern_exp_Ioi hL hre1) (integrableOn_hKern_exp_Ioi hL hre2),
      integral_hKern_exp hL hre1 hw1, integral_hKern_exp hL hre2 hw2]

lemma physicalPole_comb {L s : ℝ} (hL : 0 ≤ L) {w : ℂ} (hw : w.re < 5 / 2)
    (hw1 : (w - 1 / 2) + (s : ℂ) * Complex.I ≠ -2)
    (hw2 : (w - 1 / 2) - (s : ℂ) * Complex.I ≠ -2) :
    physicalPole (fCos L s) w - Complex.I * physicalPole (fSin L s) w =
      hHat L ((w - 1 / 2) - (s : ℂ) * Complex.I) := by
  rw [physicalPole_fCos hL hw hw1 hw2, physicalPole_fSin hL hw hw1 hw2]
  field_simp [Complex.I_ne_zero]
  ring

lemma hHat_line_bound {L : ℝ} (hL : 0 ≤ L) (y : ℝ) :
    ‖hHat L ((3 / 2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 / (1 + |y|) ^ 2) := by
  set z : ℂ := (3 / 2 : ℂ) + (y : ℂ) * Complex.I
  have hzre : z.re = 3 / 2 := by simp [z]
  have hzim : z.im = y := by simp [z]
  have h2pz_re : (2 + z).re = 7 / 2 := by simp [z]; norm_num
  have h2pz_im : (2 + z).im = y := by simp [z]
  have h2mz_re : (2 - z).re = 1 / 2 := by simp [z]; norm_num
  have h2mz_im : (2 - z).im = -y := by simp [z]
  have h3mz_re : (3 - z).re = 3 / 2 := by simp [z]; norm_num
  have h2pz_ge : (1 + |y|) / 2 ≤ ‖2 + z‖ := by
    have h1 : (7 / 2 : ℝ) ≤ ‖2 + z‖ := by
      have := Complex.abs_re_le_norm (2 + z)
      rw [h2pz_re, abs_of_pos (by norm_num)] at this
      exact this
    have h2 : |y| ≤ ‖2 + z‖ := by
      have := Complex.abs_im_le_norm (2 + z)
      rwa [h2pz_im] at this
    linarith
  have h2mz_ge : (1 + |y|) / 4 ≤ ‖2 - z‖ := by
    have h1 : (1 / 2 : ℝ) ≤ ‖2 - z‖ := by
      have := Complex.abs_re_le_norm (2 - z)
      rw [h2mz_re, abs_of_pos (by norm_num)] at this
      exact this
    have h2 : |y| ≤ ‖2 - z‖ := by
      have := Complex.abs_im_le_norm (2 - z)
      rwa [h2mz_im, abs_neg] at this
    linarith
  have h3mz_ge : (1 : ℝ) ≤ ‖3 - z‖ := by
    have := Complex.abs_re_le_norm (3 - z)
    rw [h3mz_re, abs_of_pos (by norm_num)] at this
    linarith
  have hprod_ge : (1 + |y|) ^ 2 / 8 ≤ ‖(2 + z) * (2 - z)‖ := by
    rw [norm_mul]
    have hmul := mul_le_mul h2pz_ge h2mz_ge (by positivity) (norm_nonneg _)
    linarith
  have hprod3_ge : (1 + |y|) ^ 2 / 8 ≤ ‖(2 + z) * (2 - z) * (3 - z)‖ := by
    rw [norm_mul]
    calc
      (1 + |y|) ^ 2 / 8 = ((1 + |y|) ^ 2 / 8) * 1 := (mul_one _).symm
      _ ≤ ‖(2 + z) * (2 - z)‖ * ‖3 - z‖ :=
        mul_le_mul hprod_ge h3mz_ge zero_le_one (norm_nonneg _)
  have h4z : 4 - z ^ 2 = (2 + z) * (2 - z) := by ring
  have hexp1 : ‖Complex.exp (z * (L : ℂ))‖ = Real.exp ((3 / 2 : ℝ) * L) := by
    rw [Complex.norm_exp]
    simp [hzre]
  have hexp2 : ‖Complex.exp ((-2 * L : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    simp only [Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  unfold hHat
  refine (norm_sub_le _ _).trans ?_
  rw [h4z, norm_div, norm_div, norm_mul (4 : ℂ), norm_mul (20 : ℂ),
      Complex.norm_ofNat, Complex.norm_ofNat, hexp1]
  have ht1 : 4 * Real.exp ((3 / 2 : ℝ) * L) / ‖(2 + z) * (2 - z)‖ ≤
      4 * Real.exp ((3 / 2 : ℝ) * L) * (8 / (1 + |y|) ^ 2) := by
    have hinv : 1 / ‖(2 + z) * (2 - z)‖ ≤ 8 / (1 + |y|) ^ 2 := by
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hprod_ge) (by positivity)]
      linarith
    calc
      4 * Real.exp ((3 / 2 : ℝ) * L) / ‖(2 + z) * (2 - z)‖
        = 4 * Real.exp ((3 / 2 : ℝ) * L) * (1 / ‖(2 + z) * (2 - z)‖) := by ring
      _ ≤ 4 * Real.exp ((3 / 2 : ℝ) * L) * (8 / (1 + |y|) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
  have ht2 : 20 * ‖Complex.exp ((-2 * L : ℝ) : ℂ)‖ / ‖(2 + z) * (2 - z) * (3 - z)‖ ≤
      20 * (8 / (1 + |y|) ^ 2) := by
    have hinv : 1 / ‖(2 + z) * (2 - z) * (3 - z)‖ ≤ 8 / (1 + |y|) ^ 2 := by
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hprod3_ge) (by positivity)]
      linarith
    calc
      20 * ‖Complex.exp ((-2 * L : ℝ) : ℂ)‖ / ‖(2 + z) * (2 - z) * (3 - z)‖
        ≤ 20 * 1 / ‖(2 + z) * (2 - z) * (3 - z)‖ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp2 (by norm_num)) (norm_nonneg _)
      _ = 20 * (1 / ‖(2 + z) * (2 - z) * (3 - z)‖) := by ring
      _ ≤ 20 * (8 / (1 + |y|) ^ 2) := mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hcomb : 4 * Real.exp ((3 / 2 : ℝ) * L) * (8 / (1 + |y|) ^ 2) + 20 * (8 / (1 + |y|) ^ 2) ≤
      (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 / (1 + |y|) ^ 2) := by
    have hnonneg : 0 ≤ (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) / (1 + |y|) ^ 2 := by positivity
    nlinarith [show 4 * Real.exp ((3 / 2 : ℝ) * L) * (8 / (1 + |y|) ^ 2) + 20 * (8 / (1 + |y|) ^ 2) =
                8 * ((4 * Real.exp ((3 / 2 : ℝ) * L) + 20) / (1 + |y|) ^ 2) by ring,
               show (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 / (1 + |y|) ^ 2) =
                16 * ((4 * Real.exp ((3 / 2 : ℝ) * L) + 20) / (1 + |y|) ^ 2) by ring]
  linarith

lemma inv_one_add_abs_shift (s t : ℝ) :
    1 / (1 + |2 * Real.pi * t + s|) ^ 2 ≤ (1 + |s|) ^ 2 / (1 + |t|) ^ 2 := by
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h1 : 1 + |t| ≤ (1 + |s|) * (1 + |2 * Real.pi * t + s|) := by
    have htri : |2 * Real.pi * t| ≤ |2 * Real.pi * t + s| + |s| := by
      have := abs_sub (2 * Real.pi * t + s) s
      simpa using this
    have h2 : |t| ≤ |2 * Real.pi * t| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [abs_nonneg t]
    nlinarith [abs_nonneg s, abs_nonneg (2 * Real.pi * t + s)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow] at hsq
  linarith

lemma lineWeight_fCos_cont_int {L s : ℝ} (hL : 0 ≤ L) :
    Continuous (lineWeight (fCos L s)) ∧ Integrable (lineWeight (fCos L s)) := by
  have hcont : Continuous (lineWeight (fCos L s)) := by
    unfold lineWeight fCos
    exact (Complex.continuous_ofReal.comp ((hKern_continuous hL).mul (by fun_prop))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine ⟨hcont, ?_⟩
  have hion : IntegrableOn (lineWeight (fCos L s)) (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => 10 * Real.exp (2 * L) * Real.exp (-(1 / 2 : ℝ) * u))
        (Ioi (0 : ℝ)) := (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [lineWeight, fCos, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : ((3 / 2 : ℂ) * (u : ℂ)).re = (3 / 2 : ℝ) * u := by simp
    rw [hre]
    have hcos : |Real.cos (s * u)| ≤ 1 := Real.abs_cos_le_one _
    calc
      |hKern L u| * |Real.cos (s * u)| * Real.exp ((3 / 2 : ℝ) * u)
        ≤ |hKern L u| * 1 * Real.exp ((3 / 2 : ℝ) * u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (abs_nonneg _)) (Real.exp_pos _).le
      _ ≤ (10 * Real.exp (2 * L) * Real.exp (-2 * u)) * Real.exp ((3 / 2 : ℝ) * u) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (hKern_exp_decay hL hu) (Real.exp_pos _).le
      _ = 10 * Real.exp (2 * L) * Real.exp (-(1 / 2 : ℝ) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hiic : IntegrableOn (lineWeight (fCos L s)) (Ioi (0 : ℝ))ᶜ := by
    rw [Set.compl_Ioi]
    refine integrableOn_zero.congr_fun (fun u hu => ?_) measurableSet_Iic
    simp [lineWeight, fCos, hKern_of_nonpos hu]
  rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ))]
  exact integrableOn_union.mpr ⟨hion, hiic⟩

lemma lineWeight_fSin_cont_int {L s : ℝ} (hL : 0 ≤ L) :
    Continuous (lineWeight (fSin L s)) ∧ Integrable (lineWeight (fSin L s)) := by
  have hcont : Continuous (lineWeight (fSin L s)) := by
    unfold lineWeight fSin
    exact (Complex.continuous_ofReal.comp ((hKern_continuous hL).mul (by fun_prop))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine ⟨hcont, ?_⟩
  have hion : IntegrableOn (lineWeight (fSin L s)) (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => 10 * Real.exp (2 * L) * Real.exp (-(1 / 2 : ℝ) * u))
        (Ioi (0 : ℝ)) := (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [lineWeight, fSin, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : ((3 / 2 : ℂ) * (u : ℂ)).re = (3 / 2 : ℝ) * u := by simp
    rw [hre]
    have hsin : |Real.sin (s * u)| ≤ 1 := Real.abs_sin_le_one _
    calc
      |hKern L u| * |Real.sin (s * u)| * Real.exp ((3 / 2 : ℝ) * u)
        ≤ |hKern L u| * 1 * Real.exp ((3 / 2 : ℝ) * u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin (abs_nonneg _)) (Real.exp_pos _).le
      _ ≤ (10 * Real.exp (2 * L) * Real.exp (-2 * u)) * Real.exp ((3 / 2 : ℝ) * u) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (hKern_exp_decay hL hu) (Real.exp_pos _).le
      _ = 10 * Real.exp (2 * L) * Real.exp (-(1 / 2 : ℝ) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hiic : IntegrableOn (lineWeight (fSin L s)) (Ioi (0 : ℝ))ᶜ := by
    rw [Set.compl_Ioi]
    refine integrableOn_zero.congr_fun (fun u hu => ?_) measurableSet_Iic
    simp [lineWeight, fSin, hKern_of_nonpos hu]
  rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ))]
  exact integrableOn_union.mpr ⟨hion, hiic⟩

lemma linefun_fCos_eq {L s : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    linefun (fCos L s) t =
      (hHat L ((3 / 2 : ℂ) + ((2 * Real.pi * t + s : ℝ) : ℂ) * Complex.I) +
       hHat L ((3 / 2 : ℂ) + ((2 * Real.pi * t - s : ℝ) : ℂ) * Complex.I)) / 2 := by
  have hsub : sLine t - 1 / 2 = line t := by
    unfold sLine
    ring
  have h1 : linefun (fCos L s) t = physicalPole (fCos L s) (sLine t) := by
    unfold linefun physicalPole
    rw [hsub, lap_eq_Ioi_of_nonpos (fun u hu => by simp [fCos, hKern_of_nonpos hu])]
  rw [h1]
  have hre : (sLine t).re < 5 / 2 := by rw [sLine_re]; norm_num
  have hw1 : (sLine t - 1 / 2) + (s : ℂ) * Complex.I ≠ -2 := by
    intro h; have := congrArg Complex.re h; rw [hsub] at this; simp [line] at this; norm_num at this
  have hw2 : (sLine t - 1 / 2) - (s : ℂ) * Complex.I ≠ -2 := by
    intro h; have := congrArg Complex.re h; rw [hsub] at this; simp [line] at this; norm_num at this
  rw [physicalPole_fCos hL hre hw1 hw2, hsub]
  have he1 : line t + (s : ℂ) * Complex.I =
      (3 / 2 : ℂ) + ((2 * Real.pi * t + s : ℝ) : ℂ) * Complex.I := by
    unfold line; push_cast; ring
  have he2 : line t - (s : ℂ) * Complex.I =
      (3 / 2 : ℂ) + ((2 * Real.pi * t - s : ℝ) : ℂ) * Complex.I := by
    unfold line; push_cast; ring
  rw [he1, he2]

lemma linefun_fSin_eq {L s : ℝ} (hL : 0 ≤ L) (t : ℝ) :
    linefun (fSin L s) t =
      (hHat L ((3 / 2 : ℂ) + ((2 * Real.pi * t + s : ℝ) : ℂ) * Complex.I) -
       hHat L ((3 / 2 : ℂ) + ((2 * Real.pi * t - s : ℝ) : ℂ) * Complex.I)) / (2 * Complex.I) := by
  have hsub : sLine t - 1 / 2 = line t := by
    unfold sLine
    ring
  have h1 : linefun (fSin L s) t = physicalPole (fSin L s) (sLine t) := by
    unfold linefun physicalPole
    rw [hsub, lap_eq_Ioi_of_nonpos (fun u hu => by simp [fSin, hKern_of_nonpos hu])]
  rw [h1]
  have hre : (sLine t).re < 5 / 2 := by rw [sLine_re]; norm_num
  have hw1 : (sLine t - 1 / 2) + (s : ℂ) * Complex.I ≠ -2 := by
    intro h; have := congrArg Complex.re h; rw [hsub] at this; simp [line] at this; norm_num at this
  have hw2 : (sLine t - 1 / 2) - (s : ℂ) * Complex.I ≠ -2 := by
    intro h; have := congrArg Complex.re h; rw [hsub] at this; simp [line] at this; norm_num at this
  rw [physicalPole_fSin hL hre hw1 hw2, hsub]
  have he1 : line t + (s : ℂ) * Complex.I =
      (3 / 2 : ℂ) + ((2 * Real.pi * t + s : ℝ) : ℂ) * Complex.I := by
    unfold line; push_cast; ring
  have he2 : line t - (s : ℂ) * Complex.I =
      (3 / 2 : ℂ) + ((2 * Real.pi * t - s : ℝ) : ℂ) * Complex.I := by
    unfold line; push_cast; ring
  rw [he1, he2]

lemma hHat_meas (L : ℝ) : Measurable (hHat L) := by
  unfold hHat
  fun_prop

lemma hHat_line_meas (L : ℝ) :
    Measurable (fun y : ℝ => hHat L ((3 / 2 : ℂ) + (y : ℂ) * Complex.I)) :=
  (hHat_meas L).comp
    (measurable_const.add (Complex.continuous_ofReal.measurable.mul measurable_const))

lemma integrable_inv_one_add_abs_sq : Integrable (fun t : ℝ => (1 : ℝ) / (1 + |t|) ^ 2) := by
  have hle : ∀ t : ℝ, ‖(1 : ℝ) / (1 + |t|) ^ 2‖ ≤ 1 / (1 + t ^ 2) := by
    intro t
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith [abs_nonneg t]
  have hcont : Continuous (fun t : ℝ => (1 : ℝ) / (1 + |t|) ^ 2) :=
    continuous_const.div ((continuous_const.add continuous_abs).pow 2)
      (fun t => ne_of_gt (by positivity : 0 < (1 + |t|) ^ 2))
  have hint : Integrable (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) := by
    simpa [one_div] using integrable_inv_one_add_sq
  exact hint.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hle)

lemma linefun_fCos_bound_int {L s : ℝ} (hL : 0 ≤ L) :
    ∃ Q : ℝ, 0 ≤ Q ∧ (∀ t : ℝ, ‖linefun (fCos L s) t‖ ≤ Q / (1 + |t|) ^ 2) ∧
      Integrable (linefun (fCos L s)) := by
  let Q : ℝ := 16 * (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (1 + |s|) ^ 2
  have hbd_fn : ∀ t : ℝ, ‖linefun (fCos L s) t‖ ≤ Q / (1 + |t|) ^ 2 := by
    intro t
    rw [linefun_fCos_eq hL t, norm_div, Complex.norm_ofNat]
    refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)).trans ?_
    have hb1 := hHat_line_bound hL (2 * Real.pi * t + s)
    have hb2 := hHat_line_bound hL (2 * Real.pi * t - s)
    have hs1 := inv_one_add_abs_shift s t
    have hs2 : 1 / (1 + |2 * Real.pi * t - s|) ^ 2 ≤ (1 + |s|) ^ 2 / (1 + |t|) ^ 2 := by
      simpa [sub_eq_add_neg, abs_neg] using inv_one_add_abs_shift (-s) t
    have hM : 0 ≤ 4 * Real.exp ((3 / 2 : ℝ) * L) + 20 := by positivity
    have h1' : ‖hHat L ((3 / 2 : ℂ) + ((2 * Real.pi * t + s : ℝ) : ℂ) * Complex.I)‖ ≤
        Q / (1 + |t|) ^ 2 := by
      calc
        _ ≤ (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 / (1 + |2 * Real.pi * t + s|) ^ 2) := hb1
        _ = (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 * (1 / (1 + |2 * Real.pi * t + s|) ^ 2)) := by ring
        _ ≤ (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 * ((1 + |s|) ^ 2 / (1 + |t|) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs1 (by norm_num)) hM
        _ = Q / (1 + |t|) ^ 2 := by unfold Q; ring
    have h2' : ‖hHat L ((3 / 2 : ℂ) + ((2 * Real.pi * t - s : ℝ) : ℂ) * Complex.I)‖ ≤
        Q / (1 + |t|) ^ 2 := by
      calc
        _ ≤ (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 / (1 + |2 * Real.pi * t - s|) ^ 2) := hb2
        _ = (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 * (1 / (1 + |2 * Real.pi * t - s|) ^ 2)) := by ring
        _ ≤ (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 * ((1 + |s|) ^ 2 / (1 + |t|) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2 (by norm_num)) hM
        _ = Q / (1 + |t|) ^ 2 := by unfold Q; ring
    linarith
  refine ⟨Q, by positivity, hbd_fn, ?_⟩
  have hmeas : Measurable (linefun (fCos L s)) := by
    have he : linefun (fCos L s) = fun t =>
        (hHat L ((3 / 2 : ℂ) + ((2 * Real.pi * t + s : ℝ) : ℂ) * Complex.I) +
         hHat L ((3 / 2 : ℂ) + ((2 * Real.pi * t - s : ℝ) : ℂ) * Complex.I)) / 2 :=
      funext (linefun_fCos_eq hL)
    rw [he]
    have ha1 : Measurable (fun t : ℝ => 2 * Real.pi * t + s) :=
      (measurable_const.mul measurable_id).add measurable_const
    have ha2 : Measurable (fun t : ℝ => 2 * Real.pi * t - s) :=
      (measurable_const.mul measurable_id).sub measurable_const
    exact (((hHat_line_meas L).comp ha1).add ((hHat_line_meas L).comp ha2)).div_const _
  refine (integrable_inv_one_add_abs_sq.const_mul Q).mono' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => (hbd_fn t).trans_eq (by ring)

lemma linefun_fSin_bound_int {L s : ℝ} (hL : 0 ≤ L) :
    ∃ Q : ℝ, 0 ≤ Q ∧ (∀ t : ℝ, ‖linefun (fSin L s) t‖ ≤ Q / (1 + |t|) ^ 2) ∧
      Integrable (linefun (fSin L s)) := by
  let Q : ℝ := 16 * (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (1 + |s|) ^ 2
  have hbd_fn : ∀ t : ℝ, ‖linefun (fSin L s) t‖ ≤ Q / (1 + |t|) ^ 2 := by
    intro t
    rw [linefun_fSin_eq hL t, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)).trans ?_
    have hb1 := hHat_line_bound hL (2 * Real.pi * t + s)
    have hb2 := hHat_line_bound hL (2 * Real.pi * t - s)
    have hs1 := inv_one_add_abs_shift s t
    have hs2 : 1 / (1 + |2 * Real.pi * t - s|) ^ 2 ≤ (1 + |s|) ^ 2 / (1 + |t|) ^ 2 := by
      simpa [sub_eq_add_neg, abs_neg] using inv_one_add_abs_shift (-s) t
    have hM : 0 ≤ 4 * Real.exp ((3 / 2 : ℝ) * L) + 20 := by positivity
    have h1' : ‖hHat L ((3 / 2 : ℂ) + ((2 * Real.pi * t + s : ℝ) : ℂ) * Complex.I)‖ ≤
        Q / (1 + |t|) ^ 2 := by
      calc
        _ ≤ (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 / (1 + |2 * Real.pi * t + s|) ^ 2) := hb1
        _ = (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 * (1 / (1 + |2 * Real.pi * t + s|) ^ 2)) := by ring
        _ ≤ (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 * ((1 + |s|) ^ 2 / (1 + |t|) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs1 (by norm_num)) hM
        _ = Q / (1 + |t|) ^ 2 := by unfold Q; ring
    have h2' : ‖hHat L ((3 / 2 : ℂ) + ((2 * Real.pi * t - s : ℝ) : ℂ) * Complex.I)‖ ≤
        Q / (1 + |t|) ^ 2 := by
      calc
        _ ≤ (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 / (1 + |2 * Real.pi * t - s|) ^ 2) := hb2
        _ = (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 * (1 / (1 + |2 * Real.pi * t - s|) ^ 2)) := by ring
        _ ≤ (4 * Real.exp ((3 / 2 : ℝ) * L) + 20) * (16 * ((1 + |s|) ^ 2 / (1 + |t|) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2 (by norm_num)) hM
        _ = Q / (1 + |t|) ^ 2 := by unfold Q; ring
    linarith
  refine ⟨Q, by positivity, hbd_fn, ?_⟩
  have hmeas : Measurable (linefun (fSin L s)) := by
    have he : linefun (fSin L s) = fun t =>
        (hHat L ((3 / 2 : ℂ) + ((2 * Real.pi * t + s : ℝ) : ℂ) * Complex.I) -
         hHat L ((3 / 2 : ℂ) + ((2 * Real.pi * t - s : ℝ) : ℂ) * Complex.I)) / (2 * Complex.I) :=
      funext (linefun_fSin_eq hL)
    rw [he]
    have ha1 : Measurable (fun t : ℝ => 2 * Real.pi * t + s) :=
      (measurable_const.mul measurable_id).add measurable_const
    have ha2 : Measurable (fun t : ℝ => 2 * Real.pi * t - s) :=
      (measurable_const.mul measurable_id).sub measurable_const
    exact (((hHat_line_meas L).comp ha1).sub ((hHat_line_meas L).comp ha2)).div_const _
  refine (integrable_inv_one_add_abs_sq.const_mul Q).mono' hmeas.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => (hbd_fn t).trans_eq (by ring)

lemma primeTerm_comb (L s : ℝ) (n : ℕ) :
    primeTerm (fCos L s) n - Complex.I * primeTerm (fSin L s) n = dirTerm L s n := by
  by_cases hn : n = 0
  · simp [primeTerm, dirTerm, hn]
  · simp only [primeTerm, dirTerm, ite_eq_right hn, fCos, fSin]
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hcpow : ((n : ℂ) ^ (-(s : ℂ) * Complex.I)) =
        (Real.cos (s * Real.log n) : ℂ) - Complex.I * (Real.sin (s * Real.log n) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hnpos.le]
      have he : ((Real.log n : ℝ) : ℂ) * (-(s : ℂ) * Complex.I) =
          ((-(s * Real.log n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [he, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hcpow]
    push_cast
    ring

lemma summable_primeTerm_fCos {L s : ℝ} (hL : 0 ≤ L) : Summable (primeTerm (fCos L s)) := by
  obtain ⟨hC, hi⟩ := lineWeight_fCos_cont_int (s := s) hL
  obtain ⟨_, _, _, hq⟩ := linefun_fCos_bound_int (s := s) hL
  exact (primeSide hC hi hq).summable

lemma summable_primeTerm_fSin {L s : ℝ} (hL : 0 ≤ L) : Summable (primeTerm (fSin L s)) := by
  obtain ⟨hC, hi⟩ := lineWeight_fSin_cont_int (s := s) hL
  obtain ⟨_, _, _, hq⟩ := linefun_fSin_bound_int (s := s) hL
  exact (primeSide hC hi hq).summable

/-- Exact Montgomery explicit formula for `hKern L` at height `s` under RH. -/
theorem mont_explicit_pointwise (Z : AnalyticNumberTheory.RiemannZeta.ZetaZeroEnumeration)
    (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 ≤ L) (s : ℝ) :
    Summable (fun n => hHat L ((((Z.zero n).im - s : ℝ) : ℂ) * Complex.I)) ∧
    Summable (fun n => hHat L ((AnalyticNumberTheory.RiemannZeta.trivialZetaZero n - 1 / 2) -
      (s : ℂ) * Complex.I)) ∧
    Summable (dirTerm L s) ∧
    (∑' n, dirTerm L s n) =
      hHat L ((1 / 2 : ℂ) - (s : ℂ) * Complex.I) -
      (∑' n, hHat L ((((Z.zero n).im - s : ℝ) : ℂ) * Complex.I)) -
      (∑' n, hHat L ((AnalyticNumberTheory.RiemannZeta.trivialZetaZero n - 1 / 2) -
        (s : ℂ) * Complex.I)) := by
  obtain ⟨hCc, hic⟩ := lineWeight_fCos_cont_int (s := s) hL
  obtain ⟨Qc, hQc, hLc, hqc⟩ := linefun_fCos_bound_int (s := s) hL
  obtain ⟨hZs_c, hTs_c, heq_c⟩ := compare_L1 Z hCc hic hqc (fCos_zero L s) Qc hQc hLc
  obtain ⟨hCs, his⟩ := lineWeight_fSin_cont_int (s := s) hL
  obtain ⟨Qs, hQs, hLs, hqs⟩ := linefun_fSin_bound_int (s := s) hL
  obtain ⟨hZs_s, hTs_s, heq_s⟩ := compare_L1 Z hCs his hqs (fSin_zero L s) Qs hQs hLs
  have hPs_c := summable_primeTerm_fCos (s := s) hL
  have hPs_s := summable_primeTerm_fSin (s := s) hL
  -- Identify combined terms for zeros, trivial zeros, pole 1, and primes
  have hZ_comb : ∀ n,
      physicalPole (fCos L s) (Z.zero n) - Complex.I * physicalPole (fSin L s) (Z.zero n) =
        hHat L ((((Z.zero n).im - s : ℝ) : ℂ) * Complex.I) := by
    intro n
    have hre : (Z.zero n).re = 1 / 2 := root_re hRH (Z.mem_strip n)
    have hsub : Z.zero n - 1 / 2 = ((Z.zero n).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    have hw1 : (Z.zero n - 1 / 2) + (s : ℂ) * Complex.I ≠ -2 := by
      intro h; have := congrArg Complex.re h; rw [hsub] at this; simp at this
    have hw2 : (Z.zero n - 1 / 2) - (s : ℂ) * Complex.I ≠ -2 := by
      intro h; have := congrArg Complex.re h; rw [hsub] at this; simp at this
    rw [physicalPole_comb hL (by linarith : (Z.zero n).re < 5 / 2) hw1 hw2, hsub]
    congr 1; push_cast; ring
  have hT_comb : ∀ n,
      physicalPole (fCos L s) (AnalyticNumberTheory.RiemannZeta.trivialZetaZero n) -
        Complex.I * physicalPole (fSin L s) (AnalyticNumberTheory.RiemannZeta.trivialZetaZero n) =
        hHat L ((AnalyticNumberTheory.RiemannZeta.trivialZetaZero n - 1 / 2) -
          (s : ℂ) * Complex.I) := by
    intro n
    have hre : (AnalyticNumberTheory.RiemannZeta.trivialZetaZero n).re = -2 * ((n : ℝ) + 1) := by
      simp [AnalyticNumberTheory.RiemannZeta.trivialZetaZero]
    have hw1 : (AnalyticNumberTheory.RiemannZeta.trivialZetaZero n - 1 / 2) +
        (s : ℂ) * Complex.I ≠ -2 := by
      intro h
      have := congrArg Complex.re h
      simp [hre] at this
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hw2 : (AnalyticNumberTheory.RiemannZeta.trivialZetaZero n - 1 / 2) -
        (s : ℂ) * Complex.I ≠ -2 := by
      intro h
      have := congrArg Complex.re h
      simp [hre] at this
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact physicalPole_comb hL (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) hw1 hw2
  have h1_comb :
      physicalPole (fCos L s) 1 - Complex.I * physicalPole (fSin L s) 1 =
        hHat L ((1 / 2 : ℂ) - (s : ℂ) * Complex.I) := by
    have hw1 : ((1 : ℂ) - 1 / 2) + (s : ℂ) * Complex.I ≠ -2 := by
      intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    have hw2 : ((1 : ℂ) - 1 / 2) - (s : ℂ) * Complex.I ≠ -2 := by
      intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    have h := physicalPole_comb hL (w := (1 : ℂ)) (by norm_num) hw1 hw2
    convert h using 2; norm_num
  have hZ_sum : Summable (fun n => hHat L ((((Z.zero n).im - s : ℝ) : ℂ) * Complex.I)) := by
    simpa only [hZ_comb] using hZs_c.sub (hZs_s.mul_left Complex.I)
  have hT_sum : Summable (fun n => hHat L
      ((AnalyticNumberTheory.RiemannZeta.trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I)) := by
    simpa only [hT_comb] using hTs_c.sub (hTs_s.mul_left Complex.I)
  have hP_sum : Summable (dirTerm L s) := by
    simpa only [primeTerm_comb] using hPs_c.sub (hPs_s.mul_left Complex.I)
  refine ⟨hZ_sum, hT_sum, hP_sum, ?_⟩
  calc
    (∑' n, dirTerm L s n)
      = ∑' n, (primeTerm (fCos L s) n - Complex.I * primeTerm (fSin L s) n) := by
          simp_rw [primeTerm_comb]
    _ = (∑' n, primeTerm (fCos L s) n) - Complex.I * (∑' n, primeTerm (fSin L s) n) := by
          rw [hPs_c.tsum_sub (hPs_s.mul_left Complex.I), tsum_mul_left]
    _ = (physicalPole (fCos L s) 1 - Complex.I * physicalPole (fSin L s) 1) -
        ((∑' n, physicalPole (fCos L s) (Z.zero n)) -
          Complex.I * (∑' n, physicalPole (fSin L s) (Z.zero n))) -
        ((∑' n, physicalPole (fCos L s) (AnalyticNumberTheory.RiemannZeta.trivialZetaZero n)) -
          Complex.I * (∑' n, physicalPole (fSin L s)
            (AnalyticNumberTheory.RiemannZeta.trivialZetaZero n))) := by
          rw [heq_c, heq_s]; ring
    _ = hHat L ((1 / 2 : ℂ) - (s : ℂ) * Complex.I) -
        (∑' n, hHat L ((((Z.zero n).im - s : ℝ) : ℂ) * Complex.I)) -
        (∑' n, hHat L ((AnalyticNumberTheory.RiemannZeta.trivialZetaZero n - 1 / 2) -
          (s : ℂ) * Complex.I)) := by
          rw [h1_comb, ← tsum_mul_left, ← hZs_c.tsum_sub (hZs_s.mul_left Complex.I),
              ← tsum_mul_left, ← hTs_c.tsum_sub (hTs_s.mul_left Complex.I)]
          simp_rw [hZ_comb, hT_comb]

end

end Conjectures.TriangleLogSaving.Pc04.KernExplicit
