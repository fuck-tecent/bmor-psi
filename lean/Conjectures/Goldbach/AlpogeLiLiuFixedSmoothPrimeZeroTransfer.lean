import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.LiLiuOddCharacterProjection

section
open MeasureTheory Set GoldbachR581
open scoped ContDiff

namespace FixedTransfer
noncomputable section
def window (u : ℝ) : ℝ :=
  Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))

def logWindow (X t : ℝ) : ℝ := window (Real.exp t / X)

theorem window_bounds (u : ℝ) : 0 ≤ window u ∧ window u ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
   (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
     (Real.smoothTransition.le_one _)⟩

theorem window_support {u : ℝ} (hu : window u ≠ 0) : 3/8 < u ∧ u < 5/8 := by
  constructor
  · by_contra! h
    exact hu (by rw [window, Real.smoothTransition.zero_of_nonpos (by linarith : 16*(u-3/8) ≤ 0), zero_mul])
  · by_contra! h
    exact hu (by rw [window, Real.smoothTransition.zero_of_nonpos (by linarith : 16*(5/8-u) ≤ 0), mul_zero])

theorem window_smooth : ContDiff ℝ ∞ window := by
  unfold window
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem logWindow_smooth (X : ℝ) : ContDiff ℝ ∞ (logWindow X) :=
  window_smooth.comp (Real.contDiff_exp.div_const X)

theorem logWindow_support {X : ℝ} (hX : 0 < X) :
    tsupport (logWindow X) ⊆ Icc (Real.log (3*X/8)) (Real.log (5*X/8)) := by
  refine isClosed_Icc.closure_subset_iff.mpr ?_
  intro t ht
  have hw := window_support (show window (Real.exp t / X) ≠ 0 from ht)
  constructor
  · rw [Real.log_le_iff_le_exp (by positivity)]
    linarith [(lt_div_iff₀ hX).mp hw.1]
  · rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [(div_lt_iff₀ hX).mp hw.2]

theorem primitive_formula {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hp : χ.IsPrimitive) {X : ℝ} (hX : 3 ≤ X) :
    mangoldtSum χ (logWindow X) = (if d = 1 then laplaceTransform (logWindow X) 1 else 0) -
      (∑' n, laplaceTransform (logWindow X) (dirichletTrivialZero χ n)) -
      ∑' z, dirichletCriticalZeroTerm χ (laplaceTransform (logWindow X)) z :=
  mangoldtSum_eq_full_zero_sums hp (logWindow_smooth X) (logWindow_support (by linarith))
    (Real.log_pos (by linarith))

theorem window_summable {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {X : ℝ} (hX : 0 < X) :
    Summable fun z => ‖dirichletCriticalZeroTerm χ (laplaceTransform (logWindow X)) z‖ :=
  summable_norm_laplace_dirichletCriticalZero χ (logWindow_smooth X) (logWindow_support hX)

end
end FixedTransfer
end

section
open Finset
namespace FixedTransfer
noncomputable section
open scoped Classical
def LocalGRH (N : ℕ) : Prop :=
  ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
    ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
abbrev Zeros {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :=
  {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}
def zeroTerm (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ) : ℂ :=
  (analyticOrderNatAt χ.LFunction z : ℂ) * (N : ℂ)^(Complex.I * (z.im : ℂ)) *
  (∫ u in Set.Icc (3/8 : ℝ) (5/8), (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)))
def zeroSum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑' z : Zeros χ, zeroTerm N χ z.val
def primeSum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  (1 / Real.sqrt (N : ℝ)) * ∑ n ∈ Icc 1 N,
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (window ((n : ℝ)/N) : ℂ)
def moment {N : ℕ} [NeZero N] (f : DirichletCharacter ℂ N → ℂ) : ℝ :=
  (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
    if χ (-1 : ZMod N) = -1 then ‖f χ‖^2 else 0
def budget (N : ℕ) : ℝ := 2 * Real.log N / Real.sqrt N

def AnalyticInput : Prop := ∀ (N : ℕ) [NeZero N], 625001627654 ≤ N → Even N → LocalGRH N →
  ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
    (Summable fun z : Zeros χ => ‖zeroTerm N χ z.val‖) ∧ ‖zeroSum χ + primeSum χ‖ ≤ budget N
def Stability : Prop := ∀ (N : ℕ) [NeZero N], 625001627654 ≤ N → Even N →
  ∀ (f g : DirichletCharacter ℂ N → ℂ),
    (∀ χ, χ (-1 : ZMod N) = -1 → ‖f χ + g χ‖ ≤ budget N) →
    |moment f - moment g| ≤ 2 * budget N * Real.sqrt (moment g) + (budget N)^2
def Projection : Prop := ∀ (N : ℕ) [NeZero N], 625001627654 ≤ N → Even N →
  Real.sqrt (moment (primeSum (N := N))) ≤ Real.log N
def Scalar : Prop := ∀ N : ℕ, 625001627654 ≤ N →
  2 * budget N * Real.log N + (budget N)^2 ≤ 1/32
theorem assemble (ha : AnalyticInput) (hs : Stability) (hp : Projection) (hb : Scalar) : (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let window : ℝ → ℝ := fun u =>
      Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))
    let zeroTerm : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ χ z =>
        (analyticOrderNatAt χ.LFunction z : ℂ) *
          (N : ℂ)^(Complex.I * (z.im : ℂ)) *
          (∫ u in Set.Icc (3/8 : ℝ) (5/8),
            (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)))
    let zeroSet : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → Type :=
      fun N _ χ => {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}
    ∀ N : ℕ, 625001627654 ≤ N → Even N → localGRH N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        let converges : Prop := ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
          Summable (fun z : zeroSet N χ => ‖zeroTerm N χ z.val‖)
        let C : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then
            ‖∑' z : zeroSet N χ, zeroTerm N χ z.val‖^2 else 0
        let P : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then
            ‖(1 / Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) *
              (window ((n : ℝ)/N) : ℂ)‖^2 else 0
        converges ∧ |C-P| ≤ 1/32) := by
  dsimp only
  intro N hN he hgrh inst
  let : NeZero N := inst
  have h := ha N hN he hgrh
  constructor
  · exact fun χ ho => (h χ ho).1
  · change |moment (zeroSum (N := N)) - moment (primeSum (N := N))| ≤ _
    have hpos : 0 ≤ budget N := by
      unfold budget
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))) (Real.sqrt_nonneg _)
    exact (hs N hN he _ _ (fun χ ho => (h χ ho).2)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (hp N hN he) (by positivity : 0 ≤ 2 * budget N)) (le_refl _)).trans (hb N hN))
end
end FixedTransfer
end

section
open Complex Filter Set DirichletCharacter GoldbachR581
open scoped Topology
namespace FixedTransfer
noncomputable section
def eulerFactor {d : ℕ} (χ : DirichletCharacter ℂ d) (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ)^(-s))

theorem eulerFactor_ne_zero {d N : ℕ} (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 0 < s.re) :
    eulerFactor χ N s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have ht : ‖(p : ℂ)^(-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hprime.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (by simpa)
  have hh := (mul_le_of_le_one_left (norm_nonneg ((p : ℂ)^(-s))) (χ.norm_le_one p)).trans_lt ht
  intro he
  rw [← norm_mul, ← sub_eq_zero.mp he, norm_one] at hh
  exact lt_irrefl _ hh

theorem eulerFactor_analytic {d N : ℕ} (χ : DirichletCharacter ℂ d) (s : ℂ) :
    AnalyticAt ℂ (eulerFactor χ N) s := by
  apply Differentiable.analyticAt
  intro t
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  fun_prop

theorem changeLevel_zero_order {d N : ℕ} [NeZero d] [NeZero N] (hd : d ∣ N)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hr : 0 < s.re) (hs : s ≠ 1) :
    ((changeLevel hd χ).LFunction s = 0 ↔ χ.LFunction s = 0) ∧
    analyticOrderNatAt (changeLevel hd χ).LFunction s = analyticOrderNatAt χ.LFunction s := by
  have he := eulerFactor_ne_zero (N := N) χ hr
  constructor
  · rw [LFunction_changeLevel hd χ (.inr hs), mul_eq_zero]
    exact or_iff_left he
  · have hg : (changeLevel hd χ).LFunction =ᶠ[𝓝 s] χ.LFunction * eulerFactor χ N := by
      filter_upwards [eventually_ne_nhds hs] with z hz
      exact LFunction_changeLevel hd χ (.inr hz)
    simp only [analyticOrderNatAt, analyticOrderAt_congr hg,
      analyticOrderAt_mul (analyticAt_dirichletL_of_regular_parameter (.inl hs))
        (eulerFactor_analytic χ s), analyticOrderAt_eq_zero.mpr (Or.inr he), add_zero]
end
end FixedTransfer
end

section
open MeasureTheory Set Complex GoldbachR581
namespace FixedTransfer
noncomputable section

def mellinWindow (z : ℂ) : ℂ :=
  ∫ u in Icc (3/8 : ℝ) (5/8), (window u : ℂ) * (u : ℂ)^(z-1)

theorem laplace_mellin {X : ℝ} (hX : 0 < X) (z : ℂ) :
    laplaceTransform (logWindow X) z = (X : ℂ)^z * mellinWindow z := by
  let f (u : ℝ) : ℂ := (window u : ℂ) * (u : ℂ)^(z-1)
  have hrest : (∫ u in Ioi (0 : ℝ), f u) = mellinWindow z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro u hu
      exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/8) hu.1
    · intro u hu
      have hz : window u = 0 := by
        by_contra hn
        have hh := window_support hn
        exact hu.2 ⟨hh.1.le,hh.2.le⟩
      simp [f,hz]
  rw [← hrest, ← MeasureTheory.integral_comp_exp f, ← integral_const_mul]
  unfold laplaceTransform
  rw [← integral_add_right_eq_self (fun t : ℝ => (logWindow X t : ℂ) *
    Complex.exp (z * (t : ℂ))) (Real.log X)]
  apply integral_congr_ae
  filter_upwards with t
  have hx : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX.ne'
  have ht : (↑(Real.exp t) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hlog : Complex.log (Real.exp t : ℝ) = (t : ℂ) := by
    rw [← ofReal_log (Real.exp_pos _).le, Real.log_exp]
  simp only [logWindow, f, Real.exp_add, Real.exp_log hX, mul_div_cancel_right₀ _ hX.ne',
    Complex.real_smul, Complex.cpow_def_of_ne_zero ht, Complex.cpow_def_of_ne_zero hx,
    ← Complex.ofReal_log hX.le, hlog, ofReal_add, mul_add, Complex.exp_add]
  rw [Complex.ofReal_exp, show (t : ℂ)*(z-1) = z*t-t by ring, Complex.exp_sub]
  field_simp
theorem laplace_on_line {X : ℝ} (hX : 0 < X) {z : ℂ} (hz : z.re = 1/2) :
    laplaceTransform (logWindow X) z = (Real.sqrt X : ℂ) *
      ((X : ℂ)^(I * (z.im : ℂ)) *
       ∫ u in Icc (3/8 : ℝ) (5/8), (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ)+I*(z.im : ℂ))) := by
  have e : z = 1/2 + I*(z.im : ℂ) := by
    apply Complex.ext <;> simp [hz]
  have ez : z-1 = -(1/2 : ℂ)+I*(z.im : ℂ) := by linear_combination e
  have es : (X : ℂ)^(1/2 : ℂ) = (Real.sqrt X : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hX.le]
    norm_num
  rw [laplace_mellin hX, mellinWindow, ez]
  conv_lhs => arg 1; rw [e, Complex.cpow_add _ _ (ofReal_ne_zero.mpr hX.ne'),es]
  ring
end
end FixedTransfer
end

section
open Complex GoldbachR581 DirichletCharacter Set

namespace FixedTransfer
noncomputable section

theorem order_eq_natOrder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re < 1) : dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
  have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
    intro he
    norm_num [he] at hz))
  have hm := meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
  simp

theorem critical_on_actual_line {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z : ℂ} (hz : z.re = 1/2) :
    dirichletCriticalZeroTerm χ (laplaceTransform (logWindow N)) z =
      (Real.sqrt N : ℂ) * zeroTerm N χ z := by
  have hs : z.re ∈ Ioo (0 : ℝ) 1 := by rw [hz]; constructor <;> norm_num
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [dirichletCriticalZeroTerm, ite_eq_left hs, order_eq_natOrder χ hs.2,
    Int.cast_natCast, laplace_on_line hN hz]
  simp only [zeroTerm, Complex.ofReal_natCast]
  ring

theorem summable_zeroTerm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Summable fun z : Zeros χ => ‖zeroTerm N χ z.val‖ := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h := (window_summable χ hN).subtype (fun z => z.re = 1/2 ∧ χ.LFunction z = 0)
  apply (h.mul_left (Real.sqrt N)⁻¹).congr
  intro z
  change (Real.sqrt N)⁻¹ * ‖dirichletCriticalZeroTerm χ (laplaceTransform (logWindow N)) z.val‖ = _
  rw [critical_on_actual_line χ z.property.1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr hN), inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hN).ne']

end
end FixedTransfer
end

section
open Complex GoldbachR581 DirichletCharacter Set

namespace FixedTransfer
noncomputable section

theorem critical_sum_changeLevel {N d : ℕ} [NeZero N] [NeZero d] (hd : d ∣ N)
    (ψ : DirichletCharacter ℂ d) (hp : ψ.IsPrimitive) (hg : LocalGRH N) :
    (∑' z : ℂ, dirichletCriticalZeroTerm ψ (laplaceTransform (logWindow N)) z) =
      (Real.sqrt N : ℂ) * zeroSum (changeLevel hd ψ) := by
  classical
  let f := dirichletCriticalZeroTerm ψ (laplaceTransform (logWindow N))
  let S : Set ℂ := {z | z.re = 1/2 ∧ (changeLevel hd ψ).LFunction z = 0}
  have hS : Function.support f ⊆ S := by
    intro z hz
    change dirichletCriticalZeroTerm ψ (laplaceTransform (logWindow N)) z ≠ 0 at hz
    by_cases hstrip : z.re ∈ Ioo (0 : ℝ) 1
    · have hne : z ≠ 1 := by
        intro he
        simpa [he] using hstrip.2
      have hzero : ψ.LFunction z = 0 := by
        by_contra h
        have ha : AnalyticAt ℂ ψ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl hne)
        have ho := ha.analyticOrderAt_eq_zero.mpr h
        apply hz
        simp [dirichletCriticalZeroTerm, hstrip, order_eq_natOrder ψ hstrip.2, analyticOrderNatAt, ho]
      exact ⟨hg d inferInstance hd ψ hp z hstrip.1 hstrip.2 hzero,
        (changeLevel_zero_order hd ψ hstrip.1 hne).1.mpr hzero⟩
    · exact (hz (by simp [dirichletCriticalZeroTerm, hstrip])).elim
  change ∑' z, f z = _
  rw [← tsum_subtype_eq_of_support_subset hS]
  change ∑' z : S, f z = (Real.sqrt N : ℂ) * ∑' z : S, zeroTerm N (changeLevel hd ψ) z.val
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  have hz := z.property.1
  have hs : z.val.re ∈ Ioo (0 : ℝ) 1 := by rw [hz]; constructor <;> norm_num
  have hne : z.val ≠ 1 := by intro he; norm_num [he] at hz
  have ho := (changeLevel_zero_order hd ψ hs.1 hne).2
  change dirichletCriticalZeroTerm ψ (laplaceTransform (logWindow N)) z.val = _
  rw [← critical_on_actual_line (changeLevel hd ψ) z.property.1]
  simp only [dirichletCriticalZeroTerm, ite_eq_left hs, order_eq_natOrder _ hs.2, ho]

end
end FixedTransfer
end

section
open Finset ArithmeticFunction GoldbachR581 DirichletCharacter

namespace FixedTransfer
noncomputable section

theorem mangoldt_eq_finite {d N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ d) :
    mangoldtSum ψ (logWindow N) =
      ∑ n ∈ Icc 1 N, (vonMangoldt n : ℂ) * ψ (n : ZMod d) * (window ((n : ℝ)/N) : ℂ) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold mangoldtSum
  rw [tsum_eq_sum (s := Icc 1 N)]
  · apply sum_congr rfl
    intro n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    rw [logWindow, Real.exp_log hn', mul_comm (ψ _) _]
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hbig : N < n := by simpa [mem_Icc, Nat.one_le_iff_ne_zero, hn0] using hn
    have hw : window ((n : ℝ)/N) = 0 := by
      by_contra h
      have hs := (div_lt_iff₀ hN).mp (window_support h).2
      have : (N : ℝ) < n := by exact_mod_cast hbig
      linarith
    simp [logWindow, Real.exp_log hn',hw]

private theorem powExponent_le {p i j : ℕ} {X : ℝ} (hp : p.Prime)
    (ha : X < ((p^i : ℕ) : ℝ)) (hb : ((p^j : ℕ) : ℝ) ≤ 2*X) : j ≤ i := by
  by_contra! h
  have step : 2*p^i ≤ p^j := calc
    _ ≤ p*p^i := Nat.mul_le_mul_right _ hp.two_le
    _ = p^(i+1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right hp.pos h
  have hstep : 2*((p^i:ℕ):ℝ) ≤ ((p^j:ℕ):ℝ) := by exact_mod_cast step
  linarith

private theorem sumLogPrimes {N : ℕ} (hN : 0 < N) :
    ∑ p ∈ N.primeFactors, Real.log p ≤ Real.log N := by
  rw [← Real.log_prod]
  · apply Real.log_le_log
    · exact prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    · have h : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
      rw [← Nat.cast_prod]
      exact_mod_cast h
  · intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem changeLevel_mangoldt_bound {d N : ℕ} [NeZero N] (hd : d ∣ N)
    (ψ : DirichletCharacter ℂ d) :
    ‖mangoldtSum (changeLevel hd ψ) (logWindow N) - mangoldtSum ψ (logWindow N)‖ ≤ Real.log N := by
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hR : 0 < (N : ℝ) := by exact_mod_cast hN
  let F (n : ℕ) := (vonMangoldt n : ℂ) * ψ (n : ZMod d) * (window ((n : ℝ)/N) : ℂ)
  let B : Finset ℕ := (Icc 1 N).filter (fun n : ℕ => ¬ n.Coprime N ∧ IsPrimePow n ∧ window ((n : ℝ)/N) ≠ 0)
  have hbmem {n : ℕ} (hn : n ∈ B) : n.minFac ∈ N.primeFactors := by
    obtain ⟨_, hc, hpow, _⟩ := mem_filter.mp hn
    have hp := Nat.minFac_prime hpow.ne_one
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hN.ne'⟩
    by_contra h
    apply hc
    rw [← hpow.minFac_pow_factorization_eq]
    exact Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr h)
  have real_mem {n : ℕ} (hn : n ∈ B) : 3/8*(N:ℝ) < n ∧ (n:ℝ) ≤ 2*(3/8*(N:ℝ)) := by
    have hw := window_support (mem_filter.mp hn).2.2.2
    have hh := (div_lt_iff₀ hR).mp hw.2
    exact ⟨(lt_div_iff₀ hR).mp hw.1, by linarith⟩
  have hinj : Set.InjOn Nat.minFac B := by
    intro n hn m hm heq
    have hnP := (mem_filter.mp hn).2.2.1
    have hmP := (mem_filter.mp hm).2.2.1
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hnP.ne_one
    have en : p^(n.factorization p) = n := hnP.minFac_pow_factorization_eq
    have em : p^(m.factorization p) = m := by simpa [p,heq] using hmP.minFac_pow_factorization_eq
    have hnr := real_mem hn
    have hmr := real_mem hm
    rw [← en] at hnr
    rw [← em] at hmr
    have he := Nat.le_antisymm (powExponent_le hp hmr.1 hnr.2) (powExponent_le hp hnr.1 hmr.2)
    exact en.symm.trans ((congrArg (p^·) he).trans em)
  have diff : mangoldtSum (changeLevel hd ψ) (logWindow N) - mangoldtSum ψ (logWindow N) =
      -∑ n ∈ B, F n := by
    rw [mangoldt_eq_finite, mangoldt_eq_finite, ← sum_sub_distrib, ← sum_neg_distrib]
    simp only [B, sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases hc : n.Coprime N
    · have he := changeLevel_eq_cast_of_dvd' ψ hd (Nat.isCoprime_iff_coprime.mpr hc)
      simp [hc,show changeLevel hd ψ (n : ZMod N) = ψ (n : ZMod d) by exact_mod_cast he]
    · have he : (changeLevel hd ψ) (n : ZMod N) = 0 :=
        MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime _ _).mp h))
      by_cases hp : IsPrimePow n
      · by_cases hw : window ((n : ℝ)/N) = 0 <;> simp [F,hc,he,hp,hw]
      · simp [hc,he,hp,vonMangoldt_eq_zero_iff.mpr hp]
  rw [diff, norm_neg]
  calc
    _ ≤ ∑ n ∈ B, ‖F n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ B, Real.log n.minFac := by
      refine sum_le_sum fun n hn => ?_
      have hpow := (mem_filter.mp hn).2.2.1
      have hn0 := vonMangoldt_nonneg (n := n)
      have hw := window_bounds ((n:ℝ)/N)
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn0,
        abs_of_nonneg hw.1]
      calc
        _ ≤ vonMangoldt n * 1 * 1 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (ψ.norm_le_one n) hn0) hw.2 hw.1 (by positivity)
        _ = Real.log n.minFac := by simp [vonMangoldt_apply,hpow]
    _ = ∑ p ∈ B.image Nat.minFac, Real.log p := (sum_image (f := fun p : ℕ => Real.log p) hinj).symm
    _ ≤ ∑ p ∈ N.primeFactors, Real.log p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
        exact hbmem hn
      · intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ ≤ _ := sumLogPrimes hN
end
end FixedTransfer
end

section
open MeasureTheory Set GoldbachR581

namespace FixedTransfer
noncomputable section

theorem trivial_sum_le_two {d : ℕ} (χ : DirichletCharacter ℂ d) {X : ℝ} (hX : 8 ≤ X) :
    ‖∑' n, laplaceTransform (logWindow X) (dirichletTrivialZero χ n)‖ ≤ 2 := by
  classical
  let a := Real.log (3*X/8)
  let b := Real.log (5*X/8)
  have hX₀ : 0 < X := by linarith
  have hab : a ≤ b := Real.log_le_log (by positivity) (by linarith)
  have ha : Real.log 2 ≤ a := Real.log_le_log (by norm_num) (by linarith)
  have hwidth : b - a ≤ 1 := by
    dsimp [a,b]
    rw [← Real.log_div (by positivity) (by positivity),
      show 5 * X / 8 / (3 * X / 8) = 5/3 by field_simp]
    exact (Real.log_le_log (by norm_num) (by norm_num : (5 : ℝ)/3 ≤ 2)).trans
      (by linarith [Real.log_two_lt_d9])
  have hsup : tsupport (logWindow X) ⊆ Icc a b := logWindow_support hX₀
  have hsub : Function.support (logWindow X) ⊆ Icc a b := subset_closure.trans hsup
  have hcomp : HasCompactSupport (logWindow X) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hsup
  have hcont := (logWindow_smooth X).continuous
  have hint : Integrable (logWindow X) := hcont.integrable_of_hasCompactSupport hcomp
  have hmass : (∫ t, ‖logWindow X t‖) ≤ 1 := by
    have e : (∫ t, ‖logWindow X t‖) = ∫ t in Icc a b, ‖logWindow X t‖ := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1
      symm
      apply indicator_eq_self.2
      intro t ht
      exact hsub (Function.mem_support.mpr fun h => (Function.mem_support.mp ht) (by simp [h]))
    rw [e, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab (hcont.norm.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) (f := fun t => ‖logWindow X t‖) (g := fun _ => (1 : ℝ))
      (fun t _ => by rw [logWindow, Real.norm_eq_abs, abs_of_nonneg (window_bounds _).1]; exact (window_bounds _).2)
    exact (by simpa using hm : (∫ t in a..b, ‖logWindow X t‖) ≤ b-a).trans hwidth
  have hl : Function.support (logWindow X) ⊆ Ici (Real.log 2) := fun t ht => ha.trans (hsub ht).1
  have bound (n : ℕ) : ‖laplaceTransform (logWindow X) (dirichletTrivialZero χ n)‖ ≤ (1/2 : ℝ)^n := by
    have hre : (dirichletTrivialZero χ n).re ≤ -(n : ℝ) := by
      unfold dirichletTrivialZero
      split_ifs <;> simp [Complex.mul_re] <;> linarith
    refine (norm_laplaceTransform_le_of_re_nonpos hint hl (dirichletTrivialZero_re_nonpos χ n)).trans ?_
    refine (mul_le_mul_of_nonneg_right hmass (Real.exp_nonneg _)).trans ?_
    rw [one_mul, show (1/2 : ℝ)^n = Real.exp ((n : ℝ)*(-Real.log 2)) by
      rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right hre (Real.log_nonneg (by norm_num))).trans_eq (by ring)
  have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1)
  have hs := hg.of_nonneg_of_le (fun n => norm_nonneg _) bound
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum bound hg).trans ?_)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem trivial_sum_le_log {d : ℕ} (χ : DirichletCharacter ℂ d) {N : ℕ} (hN : 625001627654 ≤ N) :
    ‖∑' n, laplaceTransform (logWindow N) (dirichletTrivialZero χ n)‖ ≤ Real.log N := by
  have hx : (16 : ℝ) ≤ N := by exact_mod_cast (show 16 ≤ N by omega)
  refine (trivial_sum_le_two χ (by linarith : (8 : ℝ) ≤ N)).trans ?_
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx
  rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

end
end FixedTransfer
end

section
open Complex GoldbachR581 DirichletCharacter

namespace FixedTransfer
noncomputable section

theorem analytic_of_estimates
    (hfinite : ∀ {d N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ d),
      mangoldtSum ψ (logWindow N) = ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod d) * (window ((n : ℝ)/N) : ℂ))
    (hlevel : ∀ {d N : ℕ} [NeZero N] (hd : d ∣ N) (ψ : DirichletCharacter ℂ d),
      ‖mangoldtSum (changeLevel hd ψ) (logWindow N) - mangoldtSum ψ (logWindow N)‖ ≤ Real.log N)
    (htrivial : ∀ {d : ℕ} (ψ : DirichletCharacter ℂ d) {N : ℕ}, 625001627654 ≤ N →
      ‖∑' n, laplaceTransform (logWindow N) (dirichletTrivialZero ψ n)‖ ≤ Real.log N) :
    AnalyticInput := by
  intro N inst hN _ hg χ ho
  refine ⟨summable_zeroTerm χ, ?_⟩
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hn : χ.conductor ≠ 1 := by
    intro hc
    have he := χ.eq_one_iff_conductor_eq_one.mpr hc
    have ho₁ : (1 : DirichletCharacter ℂ N).Odd := he ▸ ho
    exact (DirichletCharacter.not_even_and_odd (1 : DirichletCharacter ℂ N)) ⟨DirichletCharacter.even_one, ho₁⟩
  have hp := primitive_formula χ.primitiveCharacter_isPrimitive (X := (N : ℝ))
    (by exact_mod_cast (show 3 ≤ N by omega))
  rw [ite_eq_right hn, zero_sub, critical_sum_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hg, χ.changeLevel_primitiveCharacter] at hp
  have hl := hlevel χ.conductor_dvd_level χ.primitiveCharacter
  rw [χ.changeLevel_primitiveCharacter] at hl
  have ht := htrivial χ.primitiveCharacter hN
  let M := mangoldtSum χ (logWindow N)
  let T := ∑' n, laplaceTransform (logWindow N) (dirichletTrivialZero χ.primitiveCharacter n)
  let D := M - mangoldtSum χ.primitiveCharacter (logWindow N)
  have heq : (Real.sqrt (N : ℝ) : ℂ) * zeroSum χ + M = D - T := by
    dsimp only [D, T]
    rw [hp]
    ring
  have hnorm : ‖(Real.sqrt (N : ℝ) : ℂ) * zeroSum χ + M‖ ≤ 2 * Real.log N := by
    rw [heq]
    exact (norm_sub_le _ _).trans (by change ‖D‖ + ‖T‖ ≤ _; linarith [show ‖D‖ ≤ Real.log N from hl, show ‖T‖ ≤ Real.log N from ht])
  have hpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hscale : (Real.sqrt (N : ℝ) : ℂ) * (zeroSum χ + primeSum χ) =
      (Real.sqrt (N : ℝ) : ℂ) * zeroSum χ + M := by
    rw [mul_add, primeSum, ← hfinite χ]
    simp [M, hpos.ne']
  rw [← hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at hnorm
  exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using hnorm)

end
end FixedTransfer
end

section
namespace FixedTransfer

theorem analytic_verified : AnalyticInput :=
  analytic_of_estimates mangoldt_eq_finite changeLevel_mangoldt_bound trivial_sum_le_log

end FixedTransfer
end

section
open Finset
namespace FixedTransfer
noncomputable section
open scoped Classical

def oddFamily (N : ℕ) : Finset (DirichletCharacter ℂ N) :=
  univ.filter (fun χ => χ (-1 : ZMod N) = -1)

theorem oddFamily_card (N : ℕ) [NeZero N] (hN : 2 < N) :
    2 * (oddFamily N).card = N.totient := by
  let : Fact (2 < N) := ⟨hN⟩
  have hall := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N
  rw [Nat.card_eq_fintype_card] at hall
  have hz := DirichletCharacter.sum_characters_eq_zero ℂ (ZMod.neg_one_ne_one (n := N))
  have hc : 2 * ((oddFamily N).card : ℂ) = (N.totient : ℂ) := calc
    2 * ((oddFamily N).card : ℂ) = ∑ χ ∈ oddFamily N, (2 : ℂ) := by
      simp [nsmul_eq_mul, mul_comm]
    _ = ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1 : ZMod N)) := by
      rw [oddFamily, sum_filter]
      apply sum_congr rfl
      intro χ _
      rcases χ.even_or_odd with he | ho
      · have hh : χ (-1 : ZMod N) = 1 := he
        norm_num [hh]
      · have hh : χ (-1 : ZMod N) = -1 := ho
        norm_num [hh]
    _ = (N.totient : ℂ) := by rw [sum_sub_distrib, hz]; simp [hall]
  exact_mod_cast hc

theorem stability_verified : Stability := by
  classical
  intro N _ hN _ f g hfg
  let s := oddFamily N
  let p : ℝ := 2 / (N.totient : ℝ)
  let B := budget N
  have ht : (0 : ℝ) < N.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < N by omega))
  have hp : 0 ≤ p := (div_pos (by norm_num) ht).le
  have hcard : 2 * (s.card : ℝ) = (N.totient : ℝ) := by
    exact_mod_cast oddFamily_card N (by omega)
  have hmass : p * s.card = 1 := by
    dsimp [p]
    field_simp
    linarith
  have hB : 0 ≤ B := div_nonneg
    (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))))
    (Real.sqrt_nonneg _)
  have hm (u : DirichletCharacter ℂ N → ℂ) :
      moment u = p * ∑ χ ∈ s, ‖u χ‖^2 := by
    simp only [moment,p,s,oddFamily,Finset.sum_filter]
  have hpoint (χ : DirichletCharacter ℂ N) (hχ : χ ∈ s) :
      |‖f χ‖^2 - ‖g χ‖^2| ≤ 2 * B * ‖g χ‖ + B^2 := by
    have ho : χ (-1 : ZMod N) = -1 := (Finset.mem_filter.mp hχ).2
    have hdiff : |‖f χ‖ - ‖g χ‖| ≤ B :=
      (show |‖f χ‖ - ‖g χ‖| ≤ ‖f χ + g χ‖ by
        simpa using abs_norm_sub_norm_le (f χ) (-g χ)).trans (hfg χ ho)
    have hline := (le_abs_self (‖f χ‖ - ‖g χ‖)).trans hdiff
    calc
      |‖f χ‖^2 - ‖g χ‖^2| = |‖f χ‖ - ‖g χ‖| * (‖f χ‖ + ‖g χ‖) := by
        rw [show ‖f χ‖^2 - ‖g χ‖^2 = (‖f χ‖-‖g χ‖)*(‖f χ‖+‖g χ‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      _ ≤ B * (2 * ‖g χ‖ + B) :=
        mul_le_mul hdiff (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hB
      _ = _ := by ring
  have hc : (∑ χ ∈ s, ‖g χ‖)^2 ≤ s.card * ∑ χ ∈ s, ‖g χ‖^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun χ => ‖g χ‖)
  have hmean : p * (∑ χ ∈ s, ‖g χ‖) ≤ Real.sqrt (moment g) := by
    apply Real.le_sqrt_of_sq_le
    rw [hm g, mul_pow]
    calc
      p^2 * (∑ χ ∈ s, ‖g χ‖)^2 ≤ p^2 * (s.card * ∑ χ ∈ s, ‖g χ‖^2) :=
        mul_le_mul_of_nonneg_left hc (sq_nonneg p)
      _ = (p * s.card) * (p * ∑ χ ∈ s, ‖g χ‖^2) := by ring
      _ = _ := by rw [hmass, one_mul]
  calc
    |moment f - moment g| = p * |∑ χ ∈ s, (‖f χ‖^2 - ‖g χ‖^2)| := by
      rw [hm f,hm g,← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg hp]
    _ ≤ p * ∑ χ ∈ s, |‖f χ‖^2 - ‖g χ‖^2| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ s) hp
    _ ≤ p * ∑ χ ∈ s, (2 * B * ‖g χ‖ + B^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) hp
    _ = 2 * B * (p * ∑ χ ∈ s, ‖g χ‖) + (p * s.card) * B^2 := by
      rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [hmass,one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hmean (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB)) (le_refl (B^2))

end
end FixedTransfer
end

section
namespace FixedTransfer
open Finset
theorem projection_verified : Projection := by
  classical
  intro N _ hN he
  let w : ℕ → ℝ := fun n => window ((n : ℝ) / N)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hw : ∀ n : ℕ, w n ≠ 0 → 3 * n ≥ N ∧ 3 * n ≤ 2 * N := by
    intro n hn
    have hh := window_support hn
    have ha := (lt_div_iff₀ hNr).mp hh.1
    have hb := (div_lt_iff₀ hNr).mp hh.2
    constructor
    · exact_mod_cast (show (N : ℝ) ≤ 3 * (n : ℝ) by linarith)
    · exact_mod_cast (show 3 * (n : ℝ) ≤ 2 * (N : ℝ) by linarith)
  have e := Conjectures.Goldbach.LiLiuOddCharacterProjection N w he (by omega) hw
  let a (n : ℕ) : ℝ := if Nat.Coprime (n * (N - n)) N then
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n) *
          w n * w (N - n) else 0
  let b (n : ℕ) : ℝ := if Nat.Coprime n N then
        ArithmeticFunction.vonMangoldt n ^ 2 * w n ^ 2 else 0
  change (1 / (N : ℝ)) * ∑ n ∈ Icc 1 N, a n =
    (1 / (N : ℝ)) * ∑ n ∈ Icc 1 N, b n - moment (primeSum (N := N)) at e
  have hwa (n : ℕ) : 0 ≤ w n ∧ w n ≤ 1 := window_bounds _
  have ha (n : ℕ) : 0 ≤ a n := by
    unfold a
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg)
        (ArithmeticFunction.vonMangoldt_nonneg)) (hwa n).1) (hwa _).1
    · exact le_rfl
  have hb (n : ℕ) (hn : n ∈ Icc 1 N) : b n ≤ (Real.log N)^2 := by
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    have hl : ArithmeticFunction.vonMangoldt n ≤ Real.log N :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hn2))
    unfold b
    split_ifs
    · have hw2 : w n ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (hwa n).1 (hwa n).2 2
      exact (mul_le_of_le_one_right (sq_nonneg _) hw2).trans
        (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hl 2)
    · exact sq_nonneg _
  have hsum := Finset.sum_le_sum hb
  have hcard : (Icc 1 N).card = N := by simp
  simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have hdb := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hNr.le)
  have hda : 0 ≤ (1 / (N : ℝ)) * ∑ n ∈ Icc 1 N, a n := mul_nonneg (one_div_nonneg.mpr hNr.le) (Finset.sum_nonneg (fun i _ => ha i))
  have hid : (1 / (N : ℝ)) * ((N : ℝ) * (Real.log N)^2) = (Real.log N)^2 := by
    field_simp
  rw [hid] at hdb
  exact (Real.sqrt_le_iff).mpr ⟨hlog, by linarith⟩

end FixedTransfer
end

section
namespace FixedTransfer
theorem scalar_verified : Scalar := by
  intro N hN
  let X : ℝ := N
  have hx : (625001627654 : ℝ) ≤ X := by dsimp [X]; exact_mod_cast hN
  have hx0 : 0 < X := by linarith
  let t := Real.sqrt (Real.sqrt X)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = Real.sqrt X := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hxsq := Real.sq_sqrt hx0.le
  have ht4 : t^4 = X := by calc
    t^4 = (t^2)^2 := by ring
    _ = X := by rw [ht2,hxsq]
  have ht : 640 ≤ t := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h ht0 (by decide : 4 ≠ 0)
    rw [ht4] at hh
    norm_num at hh
    linarith
  have htpos : 0 < t := by linarith
  have hlog512 : Real.log 512 ≤ 9 := by
    rw [show (512:ℝ) = 2^9 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlogt := Real.log_le_sub_one_of_pos (div_pos htpos (by norm_num : (0:ℝ) < 512))
  rw [Real.log_div htpos.ne' (by norm_num)] at hlogt
  have hlogX : Real.log X ≤ t/16 := by
    rw [← ht4,Real.log_pow]
    linarith
  have hl : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hsmall : (Real.log X)^2 ≤ (Real.sqrt X)/256 := by
    have h := pow_le_pow_left₀ hl hlogX 2
    nlinarith [ht2]
  have hs : 1 ≤ Real.sqrt X := by nlinarith [sq_nonneg (t-640), ht2]
  have hss : 0 < Real.sqrt X := by linarith
  change 2 * (2 * Real.log X / Real.sqrt X) * Real.log X +
    (2 * Real.log X / Real.sqrt X)^2 ≤ 1/32
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hsmall hss.le,
    mul_nonneg hss.le (sub_nonneg.mpr hs)]
end FixedTransfer
end

theorem Conjectures.Goldbach.AlpogeLiLiuFixedSmoothPrimeZeroTransfer : (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let window : ℝ → ℝ := fun u =>
      Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))
    let zeroTerm : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ χ z =>
        (analyticOrderNatAt χ.LFunction z : ℂ) *
          (N : ℂ)^(Complex.I * (z.im : ℂ)) *
          (∫ u in Set.Icc (3/8 : ℝ) (5/8),
            (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)))
    let zeroSet : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → Type :=
      fun N _ χ => {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}
    ∀ N : ℕ, 625001627654 ≤ N → Even N → localGRH N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        let converges : Prop := ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
          Summable (fun z : zeroSet N χ => ‖zeroTerm N χ z.val‖)
        let C : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then
            ‖∑' z : zeroSet N χ, zeroTerm N χ z.val‖^2 else 0
        let P : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then
            ‖(1 / Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) *
              (window ((n : ℝ)/N) : ℂ)‖^2 else 0
        converges ∧ |C-P| ≤ 1/32) := by
  exact FixedTransfer.assemble FixedTransfer.analytic_verified FixedTransfer.stability_verified
    FixedTransfer.projection_verified FixedTransfer.scalar_verified
