import Conjectures.TriangleLogSaving.Am114.Wing
namespace MEdge
open MeasureTheory Set AM110Seed AnalyticNumberTheory.RiemannZeta
open scoped FourierTransform ArithmeticFunction.vonMangoldt
noncomputable section

theorem half_norm {a b : ℂ} {c : ℝ} (p : ‖a+b‖ ≤ c) (m : ‖a-b‖ ≤ c) :
    ‖a‖ ≤ c ∧ ‖b‖ ≤ c := by
  have h := (norm_add_le (a+b) (a-b)).trans (add_le_add p m)
  have k := (norm_sub_le (a+b) (a-b)).trans (add_le_add p m)
  rw [show a+b+(a-b)=2*a by ring,norm_mul,Complex.norm_ofNat] at h
  rw [show a+b-(a-b)=2*b by ring,norm_mul,Complex.norm_ofNat] at k
  constructor <;> linarith

theorem lines_est {L : ℝ} (hL : 0 ≤ L) (s t : ℝ) :
    ‖linefun (ct L s) t‖ ≤ ceiling L s / (1+|t|)^2 ∧
    ‖linefun (st L s) t‖ ≤ ceiling L s / (1+|t|)^2 := by
  have p := line_est hL s t
  have m := line_est hL (-s) t
  rw [←lap_mix hL] at p
  rw [←lap_diff hL s, show ceiling L (-s) = ceiling L s by simp [ceiling]] at m
  simpa only [linefun,norm_mul,Complex.norm_I,mul_one] using half_norm p m

theorem line_integrable {f : ℝ → ℝ} (hi : Integrable (lineWeight f)) {q : ℝ} (hq : 0 ≤ q)
    (hb : ∀ t, ‖linefun f t‖ ≤ q / (1+|t|)^2) : Integrable (linefun f) := by
  have hc : Continuous (linefun f) := by
    rw [show linefun f = 𝓕⁻ (lineWeight f) from funext (linefun_eq f),
      ← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hi)]
    exact (Real.Lp.fourierTransformInv _).continuous
  apply (AM110Tent.shape_integrable.const_mul q).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  refine (hb t).trans ?_
  unfold AM110Tent.shape
  rw [div_eq_mul_inv,←Real.rpow_natCast,←Real.rpow_neg (by positivity : 0 ≤ 1+|t|)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by norm_num)) hq

def Formula (Z : ZetaZeroEnumeration) (f : ℝ → ℝ) :=
  Summable (fun n => physicalPole f (Z.zero n)) ∧
  Summable (fun n => physicalPole f (trivialZetaZero n)) ∧
  (∑' n, primeTerm f n) = physicalPole f 1 -
      (∑' n, physicalPole f (Z.zero n)) - ∑' n, physicalPole f (trivialZetaZero n)

theorem formula_base (Z : ZetaZeroEnumeration) {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hc : Continuous f) (h : ∀ u, u ≤ 0 ∨ 2*L ≤ u → f u = 0)
    (s : ℝ) (hb : ∀ t, ‖linefun f t‖ ≤ ceiling L s/(1+|t|)^2) :
    Formula Z f := by
  have hi : Integrable (lineWeight f) := by
    refine AM110Tent.integrable_compact_lap hc (r:=2*L) ?_ _
    intro u hu
    apply h u
    by_cases h0 : u ≤ 0
    · exact Or.inl h0
    · rw [abs_of_pos (not_le.mp h0)] at hu
      exact Or.inr hu
  have hC : Continuous (lineWeight f) := by
    unfold lineWeight
    fun_prop
  exact AM110Tent.compare_L1 Z hC hi (line_integrable hi (ceiling_nonneg hL s) hb)
    (h 0 (Or.inl le_rfl)) (ceiling L s) (ceiling_nonneg hL s) hb

theorem prime_mix (x t : ℝ) (n : ℕ) :
    primeTerm (ct (Real.log x) t) n + primeTerm (st (Real.log x) t) n*Complex.I =
    (coeff x n:ℂ)*wave (Real.log n) t := by
  by_cases hn : n=0
  · simp [hn,primeTerm,coeff]
  have hw : wave (Real.log n) t = jet (cz t) (Real.log n) := by
    unfold wave jet cz
    push_cast
    congr 1
    ring
  rw [primeTerm,primeTerm,ite_eq_right hn,ite_eq_right hn,hw,coeff]
  push_cast
  linear_combination ((Λ n:ℂ)/(Real.sqrt n:ℂ))*mix (Real.log x) t (Real.log n)

theorem prime_support {x : ℝ} (hx : 1 ≤ x) {f : ℝ → ℝ}
    (h : ∀ u, u ≤ 0 ∨ 2*Real.log x ≤ u → f u = 0) :
    (∑' n, primeTerm f n) = ∑ n ∈ band x, primeTerm f n := by
  apply tsum_eq_sum
  intro n hn
  by_cases hz : n=0
  · simp [primeTerm,hz]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hz
  have ht : x^2 < (n : ℝ) := by
    apply Nat.lt_of_floor_lt
    by_contra! h'
    exact hn (Finset.mem_Icc.mpr ⟨hn1,h'⟩)
  have hx' : 0 < x := by linarith
  have hl : 2*Real.log x ≤ Real.log n := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using (Real.log_le_log (by positivity) ht.le)
  simp [primeTerm,h (Real.log n) (Or.inr hl)]

def plot (L t : ℝ) (w : ℂ) := shape L (w-1/2+cz t)

theorem plot_mix {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (w : ℂ) :
    physicalPole (ct L t) w + physicalPole (st L t) w * Complex.I =
    plot L t w := by
  rw [pole_lap (ct_vanish L t),pole_lap (st_vanish L t),lap_mix hL]
  rfl

theorem plot_sum {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (W : ℕ → ℂ)
    (hc : Summable (fun n => physicalPole (ct L t) (W n)))
    (hs : Summable (fun n => physicalPole (st L t) (W n))) :
    Summable (fun n => plot L t (W n)) ∧
    (∑' n, plot L t (W n)) = (∑' n, physicalPole (ct L t) (W n)) +
      (∑' n, physicalPole (st L t) (W n))*Complex.I := by
  simp_rw [← plot_mix hL]
  simpa only [tsum_mul_right] using
    And.intro (hc.add (hs.mul_right Complex.I)) (hc.tsum_add (hs.mul_right Complex.I))

theorem formula (Z : ZetaZeroEnumeration) {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    let L := Real.log x
    Summable (fun n => plot L t (Z.zero n)) ∧
    Summable (fun n => plot L t (trivialZetaZero n)) ∧
    primes x t = plot L t 1 - (∑' n, plot L t (Z.zero n))
      - ∑' n, plot L t (trivialZetaZero n) := by
  let L := Real.log x
  have hL := Real.log_nonneg hx
  obtain ⟨zc,tc,hc⟩ := formula_base Z hL (ct_ok L t) (ct_vanish L t) t
    (fun s => (lines_est hL t s).1)
  obtain ⟨zs,ts,hs⟩ := formula_base Z hL (st_ok L t) (st_vanish L t) t
    (fun s => (lines_est hL t s).2)
  have hp : primes x t =
      (∑' n, primeTerm (ct L t) n) + (∑' n, primeTerm (st L t) n)*Complex.I := by
    rw [prime_support hx (ct_vanish L t),prime_support hx (st_vanish L t),
      Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => (prime_mix x t n).symm)
  obtain ⟨az,ez⟩ := plot_sum hL t Z.zero zc zs
  obtain ⟨atv,etv⟩ := plot_sum hL t trivialZetaZero tc ts
  refine ⟨az,atv,?_⟩
  rw [hp,hc,hs,ez,etv,←plot_mix hL]
  ring

end
end MEdge
