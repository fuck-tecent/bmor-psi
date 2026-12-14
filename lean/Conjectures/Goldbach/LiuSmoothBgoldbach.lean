import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.LiLiuOddCharacterProjection
import Conjectures.Goldbach.LiLiuPrimePowerRemoval

-- Generalization of the repository proof AlpogeLiLiuFixedSmoothPrimeZeroTransfer
-- to arbitrary nonnegative smooth weights on the same interval.
open scoped ContDiff
namespace Paired
class Win where
  w : ℝ → ℝ
  bounds : ∀ u, 0 ≤ w u ∧ w u ≤ 1
  supp : ∀ {u}, w u ≠ 0 → 3/8 < u ∧ u < 5/8
  smooth : ContDiff ℝ ∞ w
end Paired
open Paired
section
variable [W : Win]
section
open MeasureTheory Set GoldbachR581
open scoped ContDiff

namespace WideTransfer
noncomputable section
def window := W.w
theorem window_bounds (u : ℝ) : 0 ≤ window u ∧ window u ≤ 1 := W.bounds u
theorem window_support {u : ℝ} (hu : window u ≠ 0) : 3/8 < u ∧ u < 5/8 := W.supp hu
theorem window_smooth : ContDiff ℝ ∞ window := W.smooth
def logWindow (X t : ℝ) : ℝ := window (Real.exp t / X)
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
end WideTransfer
end

section
open Finset
namespace WideTransfer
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
end
end WideTransfer
end

section
open Complex Filter Set DirichletCharacter GoldbachR581
open scoped Topology
namespace WideTransfer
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
end WideTransfer
end

section
open MeasureTheory Set Complex GoldbachR581
namespace WideTransfer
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
end WideTransfer
end

section
open Complex GoldbachR581 DirichletCharacter Set

namespace WideTransfer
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
end WideTransfer
end

section
open Complex GoldbachR581 DirichletCharacter Set

namespace WideTransfer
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
end WideTransfer
end

section
open Finset ArithmeticFunction GoldbachR581 DirichletCharacter

namespace WideTransfer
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
end WideTransfer
end

section
open MeasureTheory Set GoldbachR581

namespace WideTransfer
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
end WideTransfer
end

section
open Complex GoldbachR581 DirichletCharacter

namespace WideTransfer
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
end WideTransfer
end

section
namespace WideTransfer

theorem analytic_verified : AnalyticInput :=
  analytic_of_estimates mangoldt_eq_finite changeLevel_mangoldt_bound trivial_sum_le_log

end WideTransfer
end

section
open Finset
namespace WideTransfer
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
end WideTransfer
end

section
namespace WideTransfer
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

end WideTransfer
end

section
namespace WideTransfer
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
end WideTransfer
end

namespace WideTransfer
theorem transfer {N : ℕ} [NeZero N] (hN : 625001627654 ≤ N) (he : Even N)
    (hgrh : LocalGRH N) :
    |moment (zeroSum (N := N)) - moment (primeSum (N := N))| ≤ 1/32 := by
  have h := analytic_verified N hN he hgrh
  have hp := projection_verified N hN he
  have hpos : 0 ≤ budget N := by
    unfold budget
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))) (Real.sqrt_nonneg _)
  exact (stability_verified N hN he _ _ (fun χ ho => (h χ ho).2)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * budget N)) (le_refl _)).trans (scalar_verified N hN))
end WideTransfer
end

namespace Paired
open Filter
noncomputable section
def twinFactor (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
def twinConst := ∏' p : ℕ, twinFactor p
def singularSeriesS (n : ℕ) : ℝ :=
  2 * twinConst * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
-- Euler product estimates from TernaryPrimeVertexFootprintDispersion.SourceGaussianSmoothing
private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a t)
    have ha1 := hf1 a (Finset.mem_insert_self a t)
    have ih' := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have hsum0 : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hprod0 : 0 ≤ ∏ i ∈ t, (1 - f i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma sum_inv_sq_from_four (M : ℕ) :
    ∑ k ∈ Finset.Icc 4 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 3 := by
  have hle : ∑ k ∈ Finset.Icc 4 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc 4 M, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega : 1 ≤ k)
    rw [hksub]
    have hpos1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (4 : ℝ) ≤ k by exact_mod_cast hk4]
    have hpos2 : (0 : ℝ) < (k : ℝ) := by linarith
    have h1 : (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
      field_simp [hpos1.ne', hpos2.ne']; ring
    rw [h1]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htel : ∑ k ∈ Finset.Icc 4 M, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) ≤ 1 / 3 := by
    by_cases hM : M < 4
    · have : Finset.Icc 4 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]; norm_num
    · push Not at hM
      have hrec : ∀ m : ℕ, 3 ≤ m →
          ∑ k ∈ Finset.Icc 4 m, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) =
            1 / 3 - 1 / (m : ℝ) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          have : Finset.Icc 4 3 = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this, Finset.sum_empty]; norm_num
        | succ m hm ih =>
          have hIcc : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Icc 4 m := by simp
          rw [hIcc, Finset.sum_insert hnot, ih]
          simp only [Nat.add_sub_cancel]
          ring
      rw [hrec M (by omega)]
      have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith
  exact hle.trans htel

private lemma twinFactor_pos_local (p : ℕ) : 0 < twinFactor p := by
  unfold twinFactor
  split_ifs with h
  · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  · norm_num

private lemma summable_log_twinFactor_local : Summable (fun p : ℕ => Real.log (twinFactor p)) := by
  have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun k : ℕ => (2 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    have h2 := (summable_nat_add_iff 2).mpr hbase
    exact (h2.mul_left 2).congr (fun k => by ring)
  have hdom : Summable (fun p : ℕ => if p < 3 then (0 : ℝ) else (2 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [← summable_nat_add_iff 3]
    refine hshift.congr fun k => ?_
    have hk : ¬ (k + 3 < 3) := by omega
    rw [ite_eq_right hk]; congr 1; push_cast; ring
  have hnorm : Summable (fun p : ℕ => ‖Real.log (twinFactor p)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hdom
    unfold twinFactor
    by_cases h : Nat.Prime p ∧ 2 < p
    · rw [ite_eq_left h, ite_eq_right (by omega : ¬ (p < 3))]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      set x : ℝ := 1 / ((p : ℝ) - 1) ^ 2
      have hx0 : 0 < x := one_div_pos.mpr (sq_pos_of_pos (by linarith : 0 < (p : ℝ) - 1))
      have hx_le : x ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      have h1mx_pos : 0 < 1 - x := by linarith
      have hlog_neg : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1mx_pos.le (by linarith)
      have hlog_ge : -2 * x ≤ Real.log (1 - x) := by
        have h1 : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
          Real.log_le_sub_one_of_pos (one_div_pos.mpr h1mx_pos)
        rw [one_div, Real.log_inv] at h1
        have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
          rw [← one_div, show 1 / (1 - x) - 1 = x / (1 - x) by field_simp [h1mx_pos.ne']; ring]
          rw [div_le_iff₀ h1mx_pos]; nlinarith
        linarith
      rw [Real.norm_eq_abs, abs_of_nonpos hlog_neg]
      dsimp only [x] at hlog_ge ⊢
      linarith [show -2 * (1 / ((p : ℝ) - 1) ^ 2) = -(2 / ((p : ℝ) - 1) ^ 2) by ring]
    · rw [ite_eq_right h, Real.log_one, norm_zero]
      split_ifs <;> positivity
  exact hnorm.of_norm

/-- The twin prime constant satisfies `twinConst ≥ 1 / 2`. -/
lemma twinConst_ge_half : (1 / 2 : ℝ) ≤ twinConst := by
  have hfin : ∀ P : ℕ, 4 ≤ P → (1 / 2 : ℝ) ≤ ∏ p ∈ Finset.range (P + 1), twinFactor p := by
    intro P hP
    have h3 : (3 : ℕ) ∈ Finset.range (P + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase _ _ h3]
    have ht3 : twinFactor 3 = 3 / 4 := by
      unfold twinFactor
      rw [ite_eq_left ⟨Nat.prime_three, by norm_num⟩]
      norm_num
    rw [ht3]
    let g : ℕ → ℝ := fun p => if Nat.Prime p ∧ 3 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
    have hfac : ∀ p ∈ (Finset.range (P + 1)).erase 3, twinFactor p = 1 - g p := by
      intro p hp
      have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
      unfold twinFactor g
      by_cases h : Nat.Prime p ∧ 2 < p
      · have h3lt : 3 < p := by omega
        rw [ite_eq_left h, ite_eq_left ⟨h.1, h3lt⟩]
      · have hnot : ¬ (Nat.Prime p ∧ 3 < p) := fun ⟨h1, h2⟩ => h ⟨h1, by omega⟩
        rw [ite_eq_right h, ite_eq_right hnot, sub_zero]
    rw [Finset.prod_congr rfl hfac]
    have hg0 : ∀ p ∈ (Finset.range (P + 1)).erase 3, 0 ≤ g p := fun p _ => by
      dsimp only [g]; split_ifs <;> positivity
    have hg1 : ∀ p ∈ (Finset.range (P + 1)).erase 3, g p ≤ 1 := fun p _ => by
      dsimp only [g]
      split_ifs with h
      · have hp4 : (3 : ℝ) ≤ (p : ℝ) - 1 := by
          have : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
          linarith
        rw [div_le_one (by positivity)]; nlinarith
      · norm_num
    have hprod_ge := prod_one_sub_ge_one_sub_sum _ g hg0 hg1
    have hsum_le : ∑ p ∈ (Finset.range (P + 1)).erase 3, g p ≤ 1 / 3 := by
      let S := ((Finset.range (P + 1)).erase 3).filter (fun p => Nat.Prime p ∧ 3 < p)
      have h1 : ∑ p ∈ (Finset.range (P + 1)).erase 3, g p =
          ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by
        dsimp only [S, g]
        rw [Finset.sum_filter]
      rw [h1]
      have hinj : Set.InjOn (fun p : ℕ => p - 1) (S : Set ℕ) := by
        intro p1 hp1 p2 hp2 heq
        have h1' : 3 < p1 := (Finset.mem_filter.mp hp1).2.2
        have h2' : 3 < p2 := (Finset.mem_filter.mp hp2).2.2
        dsimp only at heq
        omega
      have himg : S.image (fun p : ℕ => p - 1) ⊆ Finset.Icc 4 P := by
        intro k hk
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
        have hp_r : p < P + 1 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
        have hp_gt : 3 < p := (Finset.mem_filter.mp hp).2.2
        have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
        have hp_ge5 : 5 ≤ p := by
          by_contra hlt; push Not at hlt
          have : p = 4 := by omega
          rw [this] at hp_prime; exact absurd hp_prime (by decide)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h2 : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 =
          ∑ k ∈ S.image (fun p : ℕ => p - 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun p hp => ?_
        have h1' : 1 ≤ p := by have := (Finset.mem_filter.mp hp).2.2; omega
        have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub h1'
        rw [hsub]
      rw [h2]
      exact (Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)).trans
        (sum_inv_sq_from_four P)
    nlinarith
  have hhas : HasProd twinFactor twinConst := by
    have h := summable_log_twinFactor_local.hasSum.rexp
    have h' : HasProd twinFactor (Real.exp (∑' p : ℕ, Real.log (twinFactor p))) :=
      h.congr_fun fun p => (Real.exp_log (twinFactor_pos_local p)).symm
    rwa [← h'.tprod_eq] at h'
  have htend : Tendsto (fun P : ℕ => ∏ p ∈ Finset.range (P + 1), twinFactor p) atTop (nhds twinConst) := by
    have h1 := hhas.tendsto_prod_nat
    exact h1.comp (tendsto_add_atTop_nat 1)
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨4, hfin⟩)

/-- The singular series satisfies `1 ≤ singularSeriesS n` for every `n : ℕ`. -/
lemma singularSeriesS_ge_one (n : ℕ) : (1 : ℝ) ≤ singularSeriesS n := by
  unfold singularSeriesS
  have h1 : (1 : ℝ) ≤ 2 * twinConst := by linarith [twinConst_ge_half]
  have h2 : (1 : ℝ) ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have hstep : ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p) →
        (1 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        have ha2 : (2 : ℝ) < (a : ℝ) := by exact_mod_cast hs a (Finset.mem_insert_self a s)
        have h1a : (1 : ℝ) ≤ ((a : ℝ) - 1) / ((a : ℝ) - 2) := by
          rw [one_le_div (by linarith)]; linarith
        have h1s : (1 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
          ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
        nlinarith
    exact hstep _ fun p hp => (Finset.mem_filter.mp hp).2
  nlinarith

theorem ss_eq (n : ℕ) : singularSeriesS n =
      2 * (∏' p : {p : ℕ // p.Prime ∧ 2 < p},
        (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) *
        ∏ p ∈ n.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  unfold singularSeriesS twinConst
  congr 2
  rw [← tprod_subtype_eq_of_mulSupport_subset (s := {p : ℕ | p.Prime ∧ 2 < p})]
  · apply tprod_congr; intro p; exact if_pos p.property
  · intro p hp
    by_contra h
    exact hp (if_neg h)
end
end Paired

namespace Paired
noncomputable section
open scoped Classical
def GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
  0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2
def twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
def S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
def V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
def R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
def Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
def Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
def D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
def J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
def H := fun (W : ℝ → ℂ) (X : ℝ) (N : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else
  (S (k*N):ℂ)*(2*((J W (k*N/X)).re:ℂ)-D W (k*N/X))
def f := fun (W : ℝ → ℂ) (t : ℝ) => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)
def term := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) =>
  let s := (1/2:ℂ)+(γ:ℂ)*Complex.I
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let L := χ.primitiveCharacter.completedLFunction
  if L s=0 then ((analyticOrderAt L s).toNat:ℂ)*f W γ*Complex.exp (((a*γ*Real.log N:ℝ):ℂ)*Complex.I) else 0
def K := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] =>
  (2/(N.totient:ℝ))*∑ χ : DirichletCharacter ℂ N, if χ (-1:ZMod N) = -1 then ‖∑' γ : ℝ, term W a N χ γ‖^2 else 0
def main := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) =>
  a*Real.log N*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2) + (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
def FF := ∀ W, Good W → ∀ b ε : ℝ, 1≤b → b<2 → 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n → ∀ a : ℝ, 1≤a → a≤b →
  let X := (n:ℝ)^a
  ‖(K W a n:ℂ)-main W a n-H W X n‖ ≤ C*(n:ℝ)^(a/2-1+ε)

open WideTransfer MeasureTheory Filter Set Complex DirichletCharacter

def wc (w : Win) (x : ℝ) : ℂ := w.w x

theorem order_completion {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (z : ℂ)
    (hz : z.re = 1/2) :
    (χ.LFunction z = 0 ↔ χ.completedLFunction z = 0) ∧
    analyticOrderNatAt χ.LFunction z = (analyticOrderAt χ.completedLFunction z).toNat := by
  have h0 : z ≠ 0 := by intro h; norm_num [h] at hz
  have h1 : z ≠ 1 := by intro h; norm_num [h] at hz
  have hn : χ.gammaFactor z ≠ 0 := by
    unfold gammaFactor
    split <;> apply Gammaℝ_ne_zero_of_re_pos <;> simp [hz] <;> norm_num
  constructor
  · rw [χ.LFunction_eq_completed_div_gammaFactor z (.inl h0), div_eq_zero_iff]
    exact or_iff_left hn
  have hd : DifferentiableOn ℂ χ.completedLFunction ({0,1}ᶜ : Set ℂ) := by
    intro x hx
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
    exact (χ.differentiableAt_completedLFunction x (.inl hx.1) (.inl hx.2)).differentiableWithinAt
  have ha := hd.analyticAt (z := z)
    ((show IsClosed ({0,1} : Set ℂ) from (Set.finite_singleton (1:ℂ) |>.insert 0).isClosed).isOpen_compl.mem_nhds (by simp [h0,h1]))
  let g : ℂ → ℂ := fun s => (χ.gammaFactor s)⁻¹
  have hg : Differentiable ℂ g := by
    unfold g gammaFactor
    by_cases h : χ.Even
    · simp only [h, ite_true]; exact differentiable_Gammaℝ_inv
    · simp only [h, ite_false]
      exact differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  have he : χ.LFunction =ᶠ[nhds z] χ.completedLFunction * g := by
    filter_upwards [eventually_ne_nhds h0] with y hy
    rw [χ.LFunction_eq_completed_div_gammaFactor y (.inl hy), div_eq_mul_inv]
    rfl
  rw [analyticOrderNatAt, analyticOrderAt_congr he, analyticOrderAt_mul ha (hg.analyticAt z),
    (hg.analyticAt z).analyticOrderAt_eq_zero.mpr (inv_ne_zero hn), add_zero]

theorem matchM (w : Win) (t : ℝ) :
    f (wc w) t = ∫ u in Icc (3/8 : ℝ) (5/8), (w.w u : ℂ) *
      (u : ℂ)^(-(1/2 : ℂ)+I*(t : ℂ)) := by
  unfold f mellin
  rw [show (1/2:ℂ)+t*I-1 = -(1/2:ℂ)+I*t by ring]
  simp only [wc, smul_eq_mul, mul_comm (_ ^ (_ : ℂ)) (↑(w.w _) : ℂ)]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · intro u hu; exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/8) hu.1
  · intro u hu
    have hz : w.w u = 0 := by
      by_contra hn
      exact hu.2 ⟨(w.supp hn).1.le,(w.supp hn).2.le⟩
    simp [hz]

set_option maxHeartbeats 1200000 in
theorem matchZero (w : Win) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    (∑' t : ℝ, term (wc w) 1 N χ t) = @zeroSum w N _ χ := by
  letI : Win := w
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc (z : ℂ) (hz : z.re = 1/2) :
      (χ.LFunction z = 0 ↔ χ.primitiveCharacter.completedLFunction z = 0) ∧
      analyticOrderNatAt χ.LFunction z =
        (analyticOrderAt χ.primitiveCharacter.completedLFunction z).toNat := by
    have h := changeLevel_zero_order χ.conductor_dvd_level χ.primitiveCharacter
      (by rw [hz]; norm_num : 0 < z.re) (by intro e; norm_num [e] at hz)
    rw [χ.changeLevel_primitiveCharacter] at h
    have hh := order_completion χ.primitiveCharacter z hz
    exact ⟨h.1.trans hh.1, h.2.trans hh.2⟩
  let i : Zeros χ → ℝ := fun z => z.val.im
  have hi : Function.Injective i := by
    intro z y he
    exact Subtype.ext (Complex.ext (z.property.1.trans y.property.1.symm) he)
  have hs : Function.support (term (wc w) 1 N χ) ⊆ range i := by
    intro t ht
    have hr : ((1/2:ℂ)+t*I).re = 1/2 := by norm_num
    have hz : χ.primitiveCharacter.completedLFunction ((1/2:ℂ)+t*I) = 0 := by
      by_contra h
      exact ht (by simp only [term, ite_eq_right h])
    exact ⟨⟨_, hr, (hc _ hr).1.mpr hz⟩, by simp [i]⟩
  rw [← hi.tsum_eq hs]
  apply tsum_congr
  intro z
  have hz := hc z.val z.property.1
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hpow : (N : ℂ) ^ (I * (z.val.im : ℂ)) =
      Complex.exp (((1 * z.val.im * Real.log N : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast NeZero.ne N)]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hN.le]
    push_cast
    congr 1
    ring
  have e : (1/2:ℂ) + (z.val.im : ℂ)*I = z.val := by
    apply Complex.ext <;> simp [z.property.1]
  simp only [i, term, e, ite_eq_left (hz.1.mp z.property.2), zeroTerm, hz.2, hpow, matchM]
  unfold window
  ring

theorem matchK (w : Win) (N : ℕ) [NeZero N] :
    K (wc w) 1 N = moment (@zeroSum w N _) := by
  simp only [K, moment, matchZero]
end
end Paired

namespace Paired
open WideTransfer MeasureTheory Filter Set
noncomputable section
def d (w : Win) := ∫ x in (0:ℝ)..1, w.w x * w.w (1-x)
def diag (w : Win) (n : ℕ) : ℝ :=
  (1 / (n:ℝ)) * ∑ m ∈ Finset.Icc 1 n, if Nat.Coprime m n then
    V m ^ 2 * w.w (m/n) ^ 2 else 0
def pairs (w : Win) (n : ℕ) : ℝ :=
  (1 / (n:ℝ)) * ∑ m ∈ Finset.Icc 1 n, if Nat.Coprime (m*(n-m)) n then
    V m * V (n-m) * w.w (m/n) * w.w ((n-m:ℕ)/n) else 0

theorem support (w : Win) : tsupport (wc w) ⊆ Icc (3/8:ℝ) (5/8) := by
  refine isClosed_Icc.closure_subset_iff.mpr ?_
  intro x hx
  have h := w.supp (u := x) (fun e => hx (by simp [wc,e]))
  exact ⟨h.1.le,h.2.le⟩

theorem good (w : Win) : Good (wc w) :=
  ⟨Complex.ofRealCLM.contDiff.comp w.smooth,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (support w),
    fun _ hx => lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/8) ((support w) hx).1⟩

theorem jzero (w : Win) {y : ℝ} (hy : 1 ≤ y) : J (wc w) y = 0 := by
  have h (x : ℝ) : wc w (x+y) * star (wc w x) = 0 := by
    by_cases hx : w.w x = 0
    · simp [wc,hx]
    have hz : w.w (x+y) = 0 := by
      by_contra hn
      linarith [(w.supp hx).1,(w.supp hn).2]
    simp [wc,hz]
  simp only [J,h,integral_zero]

theorem dzero (w : Win) {y : ℝ} (hy : 2 ≤ y) : D (wc w) y = 0 := by
  have h (x : ℝ) : wc w x * star (wc w (y-x)) = 0 := by
    by_cases hx : w.w x = 0
    · simp [wc,hx]
    have hz : w.w (y-x) = 0 := by
      by_contra hn
      linarith [(w.supp hx).2,(w.supp hn).2]
    simp [wc,hz]
  simp only [D,h,intervalIntegral.integral_zero]

theorem hvalue (w : Win) (n : ℕ) [NeZero n] (he : Even n) :
    H (wc w) n n = -((singularSeriesS n : ℂ) * d w) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hD : D (wc w) 1 = (d w : ℂ) := by
    unfold D d
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_complex_ofReal]
    simp [wc,Complex.star_def]
  have hS : S n = singularSeriesS n := by
    rw [S, ite_eq_left he, singularSeriesS, Finset.prod_filter]
    rfl
  unfold H
  rw [tsum_eq_single 1]
  · simp [hn, hD, hS, jzero w (le_refl 1)]
  intro k hk
  by_cases h : k = 0
  · simp [h]
  have h2 : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  simp [h, hn, dzero w h2, jzero w (show 1 ≤ (k:ℝ) by linarith)]

theorem pairIdentity (w : Win) (n : ℕ) [NeZero n] (hn : 4 ≤ n) (he : Even n) :
    pairs w n = diag w n - moment (@primeSum w n _) := by
  refine Conjectures.Goldbach.LiLiuOddCharacterProjection n (fun m => w.w (m/n)) he hn ?_
  intro m hm
  have h := w.supp hm
  have hnr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  constructor
  · exact_mod_cast (show (n:ℝ) ≤ 3 * m by linarith [(lt_div_iff₀ hnr).mp h.1])
  · exact_mod_cast (show 3 * (m:ℝ) ≤ 2 * n by linarith [(div_lt_iff₀ hnr).mp h.2])

def residual (w : Win) (n : ℕ) :=
  pairs w n - diag w n + main (wc w) 1 n - singularSeriesS n * d w

set_option maxHeartbeats 1000000 in
theorem edge (g : GRH) (ff : FF) (w : Win) :
    ∀ᶠ n : ℕ in atTop, Even n → |residual w n| ≤ 1/32 + 1/1024 := by
  obtain ⟨C,hC,M,hM⟩ := ff _ (good w) 1 (1/4) le_rfl (by norm_num) (by norm_num)
  have ht : Tendsto (fun n : ℕ => C * (n:ℝ)^(-(1/4:ℝ))) atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
      tendsto_natCast_atTop_atTop).const_mul C
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 625001627654,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1024))] with n hn hn' hsmall
  intro he
  letI : NeZero n := ⟨by omega⟩
  have h := hM n hn 1 le_rfl le_rfl
  dsimp only at h hsmall
  rw [Real.rpow_one, hvalue w n he, matchK, show (1:ℝ)/2-1+1/4 = -(1/4:ℝ) by norm_num,
    sub_neg_eq_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs] at h
  have hl : LocalGRH n := fun q _ _ χ => g q χ
  have hp := @transfer w n _ hn' he hl
  unfold residual
  rw [pairIdentity w n (by omega) he, abs_le]
  rw [abs_le] at hp h
  constructor <;> linarith
end
end Paired

namespace Paired
open MeasureTheory Filter Set
noncomputable section

def left : Win where
  w := fun x => Real.smoothTransition (128*(x-3/8))*Real.smoothTransition (128*(1/2-x))
  bounds := fun x =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _)⟩
  supp := by
    intro x hx
    constructor
    · by_contra! h
      exact hx (by rw [Real.smoothTransition.zero_of_nonpos (by linarith : 128*(x-3/8) ≤ 0),zero_mul])
    · by_contra! h
      exact hx (by rw [Real.smoothTransition.zero_of_nonpos (by linarith : 128*(1/2-x) ≤ 0),mul_zero])
  smooth :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

def right : Win where
  w := fun x => left.w (1-x)
  bounds := fun _ => left.bounds _
  supp := by
    intro x hx
    have h := left.supp hx
    constructor <;> linarith
  smooth := left.smooth.comp (contDiff_const.sub contDiff_id)

theorem cut (x : ℝ) (hx : 1/2 ≤ x) : left.w x = 0 := by
  change Real.smoothTransition (128*(x-3/8))*Real.smoothTransition (128*(1/2-x)) = 0
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : 128*(1/2-x) ≤ 0),mul_zero]

theorem split_at (x : ℝ) : left.w x = 0 ∨ right.w x = 0 := by
  rcases le_total (1/2) x with h|h
  · exact .inl (cut x h)
  · exact .inr (cut (1-x) (by linarith))

def both : Win where
  w := fun x => left.w x + right.w x
  bounds := by
    intro x
    rcases split_at x with h|h
    · rw [h,zero_add]; exact right.bounds x
    · rw [h,add_zero]; exact left.bounds x
  supp := by
    intro x hx
    by_cases h : left.w x = 0
    · rw [h,zero_add] at hx; exact right.supp hx
    · exact left.supp h
  smooth := left.smooth.add right.smooth

theorem single_d : d left = 0 ∧ d right = 0 := by
  have h (x : ℝ) : left.w x * left.w (1-x) = 0 := mul_eq_zero.mpr (split_at x)
  have e (x : ℝ) : right.w x * right.w (1-x) = 0 := by
    exact h (1-x)
  simp only [d,h,e,intervalIntegral.integral_zero,and_self]

theorem both_d : 7/64 ≤ d both := by
  let p (x : ℝ) := both.w x * both.w (1-x)
  have hc : Continuous p :=
    both.smooth.continuous.mul (both.smooth.continuous.comp (continuous_const.sub continuous_id))
  have hp (x : ℝ) : 0 ≤ p x := mul_nonneg (both.bounds _).1 (both.bounds _).1
  have eq (x : ℝ) (hx : x ∈ Icc (49/128:ℝ) (63/128)) : p x = 1 := by
    obtain ⟨h1,h2⟩ := hx
    have hl : left.w x = 1 := by
      change Real.smoothTransition (128*(x-3/8))*Real.smoothTransition (128*(1/2-x)) = 1
      rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 128*(x-3/8)),
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 128*(1/2-x)),mul_one]
    change (left.w x + left.w (1-x)) * (left.w (1-x) + left.w (1-(1-x))) = 1
    simp [hl,cut (1-x) (by linarith)]
  have he : (∫ x in (49/128:ℝ)..(63/128), p x) = ∫ _x in (49/128:ℝ)..(63/128), (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (49/128:ℝ) ≤ 63/128)]
    exact eq
  calc
    (7/64:ℝ) = ∫ x in (49/128:ℝ)..(63/128), p x := by rw [he]; norm_num
    _ ≤ d both := intervalIntegral.integral_mono_interval (by norm_num) (by norm_num)
      (by norm_num) (Eventually.of_forall hp) (hc.intervalIntegrable _ _)

theorem sq_add (x : ℝ) : both.w x ^ 2 = left.w x ^ 2 + right.w x ^ 2 := by
  change (left.w x + right.w x)^2 = _
  rcases split_at x with h|h <;> simp [h]

theorem diag_add (n : ℕ) : diag both n = diag left n + diag right n := by
  unfold diag
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  split_ifs <;> simp [sq_add, mul_add]

def integralWeight (w : Win) (r : ℝ → ℝ) := ∫ x in Ioi (0:ℝ), ‖wc w x‖^2 * r x

theorem integral_restrict (w : Win) (r : ℝ → ℝ) :
    integralWeight w r = ∫ x in Icc (3/8:ℝ) (5/8), w.w x ^ 2 * r x := by
  unfold integralWeight
  simp only [wc,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · intro u hu; exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/8) hu.1
  · intro u hu
    have hz : w.w u = 0 := by
      by_contra hn
      exact hu.2 ⟨(w.supp hn).1.le,(w.supp hn).2.le⟩
    simp [hz]

theorem integral_additive (r : ℝ → ℝ) (hr : ContinuousOn r (Icc (3/8:ℝ) (5/8))) :
    integralWeight both r = integralWeight left r + integralWeight right r := by
  have hi (w : Win) : IntegrableOn (fun x => w.w x^2 * r x) (Icc (3/8:ℝ) (5/8)) :=
    ((w.smooth.continuous.pow 2).continuousOn.mul hr).integrableOn_compact isCompact_Icc
  simp only [integral_restrict, sq_add,add_mul]
  exact integral_add (hi left) (hi right)

theorem main_add (n : ℕ) :
    main (wc both) 1 n = main (wc left) 1 n + main (wc right) 1 n := by
  have h₁ := integral_additive (fun _ => 1) continuousOn_const
  have h₂ := integral_additive Real.log (Real.continuousOn_log.mono (by
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/8) hx.1)))
  simp only [integralWeight,mul_one] at h₁ h₂
  unfold main
  rw [h₁,h₂]
  ring

theorem nonneg_pairs (w : Win) (n : ℕ) : 0 ≤ pairs w n := by
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro m _
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg) (w.bounds _).1) (w.bounds _).1
  · exact le_rfl

theorem lower (g : GRH) (ff : FF) :
    ∀ᶠ n : ℕ in atTop, Even n → (1/128) * singularSeriesS n ≤ pairs both n := by
  filter_upwards [edge g ff left,edge g ff right,edge g ff both] with n hl hr hb
  intro he
  have a := (abs_le.mp (hl he)).2
  have b := (abs_le.mp (hr he)).2
  have c := (abs_le.mp (hb he)).1
  unfold residual at a b c
  rw [single_d.1] at a
  rw [single_d.2] at b
  rw [main_add,diag_add] at c
  have h := singularSeriesS_ge_one n
  have hd := mul_le_mul_of_nonneg_left both_d (show 0 ≤ singularSeriesS n by linarith)
  linarith [nonneg_pairs left n, nonneg_pairs right n]
end
end Paired

open Paired Filter

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.LiuSmoothBgoldbach : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
      0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let H := fun (W : ℝ → ℂ) (X : ℝ) (N : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else
      (S (k*N):ℂ)*(2*((J W (k*N/X)).re:ℂ)-D W (k*N/X))
    let f := fun (W : ℝ → ℂ) (t : ℝ) => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)
    let term := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) =>
      let s := (1/2:ℂ)+(γ:ℂ)*Complex.I
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      let L := χ.primitiveCharacter.completedLFunction
      if L s=0 then ((analyticOrderAt L s).toNat:ℂ)*f W γ*Complex.exp (((a*γ*Real.log N:ℝ):ℂ)*Complex.I) else 0
    let K := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] =>
      (2/(N.totient:ℝ))*∑ χ : DirichletCharacter ℂ N, if χ (-1:ZMod N) = -1 then ‖∑' γ : ℝ, term W a N χ γ‖^2 else 0
    let main := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) =>
      a*Real.log N*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2) + (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
    let FF := ∀ W, Good W → ∀ b ε : ℝ, 1≤b → b<2 → 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n → ∀ a : ℝ, 1≤a → a≤b →
      let X := (n:ℝ)^a
      ‖(K W a n:ℂ)-main W a n-H W X n‖ ≤ C*(n:ℝ)^(a/2-1+ε)
    GRH → FF → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) := by
  change Paired.GRH → Paired.FF → _
  intro g ff
  have hsup : ∀ u : ℝ, both.w u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3 := by
    intro u h
    obtain ⟨h1,h2⟩ := both.supp h
    constructor <;> linarith
  obtain ⟨c,hc,M,hM⟩ := Conjectures.Goldbach.LiLiuPrimePowerRemoval
    both.w (1/128) (by norm_num) (fun u => (both.bounds u).1) (fun u => (both.bounds u).2) hsup
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lower g ff)
  refine ⟨max 2 (max M N), ?_⟩
  intro n hn he
  have h := hN n (by omega) he
  rw [ss_eq] at h
  have hcount := hM n (by omega) he h
  dsimp only at hcount
  rw [← ss_eq] at hcount
  have hS : 0 < singularSeriesS n := lt_of_lt_of_le zero_lt_one (singularSeriesS_ge_one n)
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.log_pos hn'
  have hcard := lt_of_lt_of_le (by positivity) hcount
  have hne := Finset.card_pos.mp (Nat.cast_pos.mp hcard)
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hr,hp,_,_,hq⟩ := Finset.mem_filter.mp hp
  exact ⟨p,n-p,hp,hq,Nat.add_sub_of_le (Finset.mem_Icc.mp hr).2⟩
