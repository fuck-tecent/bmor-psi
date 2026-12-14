import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part012TwoFrames
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part024DiskExcursions
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part054MomentFlags

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.PowerSeries
section

/-!
# Polylogarithmic power series on the open disk

Use the convergent series and its derivative in the open disk. Re-centering
the moment sequence in the derivative leaves a single elementary
differential, giving a triangular system for the moments.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

open Filter Topology

section

open PeriodRelations.TateSpan
variable (n : ℕ) {z : ℂ}

lemma hasSum_li (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => z^(k+1) / ((k:ℂ)+1)^n) (li n z) :=
  FrameInterpolation.converges n hz

lemma li_deriv (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (li (n+1)) (li n z / z) z :=
  FrameInterpolation.li_deriv n hz hz0

lemma li_one (hz : ‖z‖ < 1) :
    li 1 z = -Complex.log (1-z) :=
  FrameInterpolation.li_one hz

@[simp] lemma li_at_zero : li n 0 = 0 := by simp [li]

lemma li_zero (hz : ‖z‖ < 1) : li 0 z = z / (1-z) := by
  apply (hasSum_li 0 hz).unique
  simpa [div_eq_mul_inv, pow_succ'] using (hasSum_geometric_of_norm_lt_one hz).mul_left z

lemma norm_li_term (z : ℂ) (k : ℕ) :
    ‖z^(k+1) / ((k:ℂ)+1)^n‖ ≤ ‖z‖ * ‖z‖^k := by
  rw [norm_div, norm_pow, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast, pow_succ']
  exact div_le_self (by positivity) (one_le_pow₀ (by simp))

lemma li_tail_general (K) (hz : ‖z‖ < 1) :
    ‖li n z - ∑ k ∈ Finset.range K, z^(k+1) / ((k:ℂ)+1)^n‖ ≤
      ‖z‖^(K+1) / (1-‖z‖) := by
  rw [norm_sub_rev, pow_succ']
  exact norm_sub_le_of_geometric_bound_of_hasSum hz (norm_li_term n z) (hasSum_li n hz) K

lemma li_tail (K) (hz : ‖z‖ ≤ 1/2) :
    ‖li n z - ∑ k ∈ Finset.range K, z^(k+1) / ((k:ℂ)+1)^n‖ ≤ 2 * ‖z‖^(K+1) := by
  refine (li_tail_general n K (by linarith : ‖z‖ < 1)).trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_iff_one_le_mul₀' (by linarith)).mpr (by linarith)) (by positivity)

lemma norm_li (hz : ‖z‖ < 1) : ‖li n z‖ ≤ ‖z‖/(1-‖z‖) := by
  simpa using li_tail_general n 0 hz

lemma norm_li_small (hz : ‖z‖ ≤ 1/2) : ‖li n z‖ ≤ 2 * ‖z‖ := by
  simpa using li_tail n 0 hz

lemma li_deriv_at_zero : HasDerivAt (li n) 1 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have h (d : ℝ) (hd : 0 < d) : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < d :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [h (1/2) (by positivity), h (c/2) (by positivity)] with z hz hz'
  simp only [li_at_zero, sub_zero, smul_eq_mul, mul_one]
  have : ‖li n z - z‖ ≤ 2 * ‖z‖^2 := by simpa using li_tail n 1 hz.le
  exact this.trans (by rw [sq, ← mul_assoc]; gcongr; linarith)

lemma li_ana (hz : ‖z‖ < 1) : AnalyticAt ℂ (li n) z := by
  have h : {t : ℂ | ‖t‖ < 1} ∈ 𝓝 z :=
    continuous_norm.continuousAt.preimage_mem_nhds (gt_mem_nhds hz)
  cases n with
  | zero =>
    have hne : 1-z ≠ 0 := sub_ne_zero.mpr fun e => by rw [← e] at hz; simp at hz
    exact ((analyticAt_id.div (analyticAt_const.sub analyticAt_id) hne).congr
      (mem_of_superset h fun _ hz => (li_zero hz).symm))
  | succ n =>
    refine DifferentiableOn.analyticAt (fun t ht => ?_) h
    by_cases he : t = 0
    · subst t; exact (li_deriv_at_zero _).differentiableAt.differentiableWithinAt
    exact (li_deriv _ ht he).differentiableAt.differentiableWithinAt

end

lemma centeredMoment_ana {w : ℂ} (hw : ‖spin w‖ < 1) (k) : AnalyticAt ℂ (centeredMoment · k) w :=
  analyticAt_const.mul (((li_ana _ hw).comp (spin_ana _)).div_const)

lemma uncenteredMoment_ana {w : ℂ} (hw : ‖spin w‖ < 1) (k) : AnalyticAt ℂ (uncenteredMoment · k) w := by
  simp_rw [uncenteredMoment, binomialShift_apply]
  have := centeredMoment_ana hw
  fun_prop

lemma centeredMoment_zero {w : ℂ} (hw : ‖spin w‖ < 1) :
    centeredMoment w 0 = -(Complex.log (1 - spin w) / tatePeriod) := by
  simp [centeredMoment, li_one hw, neg_div]

private lemma centeredMoment_deriv {w : ℂ} (hw : ‖spin w‖ < 1) (k : ℕ) :
    HasDerivAt (centeredMoment · k) (k.factorial * (li k (spin w) / tatePeriod ^ k)) w := by
  convert! (((li_deriv k hw (spin_ne w)).comp w (spin_deriv w)).div_const
    (tatePeriod ^ (k+1))).const_mul (k.factorial : ℂ) using 1
  have h := tatePeriod_ne_zero
  have h' := spin_ne w
  rw [pow_succ]
  field_simp

lemma centeredMoment_deriv_zero {w : ℂ} (hw : ‖spin w‖ < 1) :
    HasDerivAt (centeredMoment · 0) (spin w / (1-spin w)) w := by
  simpa [li_zero hw] using centeredMoment_deriv hw 0

lemma centeredMoment_deriv_succ {w : ℂ} (hw : ‖spin w‖ < 1) (k : ℕ) :
    HasDerivAt (centeredMoment · (k+1)) (((k:ℂ)+1) * centeredMoment w k) w := by
  simpa [Nat.factorial_succ, centeredMoment, mul_assoc] using centeredMoment_deriv hw (k+1)

private lemma moving_deriv {w : ℂ} (hw : ‖spin w‖ < 1) (k : ℕ) :
    HasDerivAt (fun t => binomialShift (w-t) (centeredMoment t) k) (0^k * (spin w / (1-spin w))) w := by
  cases k with
  | zero => simpa using centeredMoment_deriv_zero hw
  | succ k =>
    let f (j : ℕ) (t : ℂ) := (k+1).choose j * (w-t)^(k+1-j) * centeredMoment t j
    have hf (j) (hj : j ∈ Finset.range k) : HasDerivAt (f j) 0 w := by
      replace hj := Finset.mem_range.mp hj
      have hp : HasDerivAt (fun t => (w-t)^(k+1-j)) 0 w := by
        simpa [zero_pow (by omega : k+1-j-1 ≠ 0)] using!
          ((hasDerivAt_id' w).const_sub w).pow (k+1-j)
      simpa [f, zero_pow (by omega : k+1-j ≠ 0)] using!
        (hp.const_mul ((k+1).choose j : ℂ)).mul (centeredMoment_deriv hw j)
    have hsum : HasDerivAt (fun t => ∑ j ∈ Finset.range k, f j t) 0 w := by
      simpa using HasDerivAt.fun_sum hf
    have hf' : HasDerivAt (f k) (-(((k:ℂ)+1) * centeredMoment w k)) w := by
      simpa [f, add_mul] using!
        (((hasDerivAt_id' w).const_sub w).const_mul ((k:ℂ)+1)).fun_mul (centeredMoment_deriv hw k)
    have hf'' : HasDerivAt (f (k+1)) (((k:ℂ)+1) * centeredMoment w k) w := by
      simpa [f] using centeredMoment_deriv_succ hw k
    change HasDerivAt (fun t => ∑ j ∈ Finset.range (k+1+1), f j t) _ _
    simpa [Finset.sum_range_succ] using (hsum.fun_add hf').fun_add hf''

/-- Differentiation of an uncentered moment becomes a pure power.
Evaluate the logarithms in a fixed branch. -/
lemma uncenteredMoment_deriv {w : ℂ} (hw : ‖spin w‖ < 1) (k : ℕ) :
    HasDerivAt (uncenteredMoment · k) ((-w)^k * (spin w / (1-spin w))) w := by
  have he : (uncenteredMoment · k) = fun t => binomialShift (-w) (binomialShift (w-t) (centeredMoment t)) k := by
    funext t
    rw [uncenteredMoment, binomialShift_binomialShift, ← add_sub_assoc, neg_add_cancel, zero_sub]
  rw [he, show (-w)^k = binomialShift (-w) (fun j => 0^j) k by rw [binomialShift_pow, add_zero]]
  simp_rw [binomialShift_apply (-w), Finset.sum_mul]
  exact HasDerivAt.fun_sum fun j _ => by
    rw [mul_assoc _ (0^j)]
    exact (moving_deriv hw j).const_mul _

lemma norm_tau : ‖tatePeriod‖ = 2 * Real.pi := by
  simp [tatePeriod]

lemma one_le_norm_tau : 1 ≤ ‖tatePeriod‖ := by rw [norm_tau]; linarith [Real.pi_gt_three]

lemma norm_centeredMoment {w : ℂ} (hw : ‖spin w‖ < 1) (k : ℕ) :
    ‖centeredMoment w k‖ ≤ k.factorial * (‖spin w‖ / (1-‖spin w‖)) := by
  rw [centeredMoment, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ one_le_norm_tau)).trans (norm_li _ hw)

lemma norm_binomialShift (x : ℂ) (f : ℕ → ℂ) (n : ℕ) (B : ℝ) (h : ∀ j ≤ n, ‖f j‖ ≤ B) :
    ‖binomialShift x f n‖ ≤ (1 + ‖x‖)^n * B := by
  rw [binomialShift_apply, add_pow, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, one_pow, one_mul,
    mul_comm (‖x‖ ^ _)]
  exact mul_le_mul_of_nonneg_left (h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    (by positivity)

lemma norm_centeredMoment_outer {w : ℂ} (hw : ‖spin w‖ ≤ 3/4) (k : ℕ) :
    ‖centeredMoment w k‖ ≤ k.factorial * 3 := by
  have hw' : ‖spin w‖ < 1 := hw.trans_lt (by norm_num)
  refine (norm_centeredMoment hw' k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma norm_uncenteredMoment_outer {w : ℂ} (hw : ‖spin w‖ ≤ 3/4) (k : ℕ) :
    ‖uncenteredMoment w k‖ ≤ (1 + ‖w‖)^k * (k.factorial * 3) := by
  rw [← norm_neg w]
  refine norm_binomialShift _ _ _ _ fun j hj => (norm_centeredMoment_outer hw j).trans ?_
  gcongr

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.MomentContinuation
section

/-!
# Analytic continuation of polylogarithmic moments

Restore an uncentered moment from an unwrapped logarithm and the logarithms
of the sheet factors. After factoring the normalized exponential, specialize
the moment multiplier at the zero of each factor. The remaining differential
has an analytic primitive on the half-level ball. This gives the derivative
and change-of-branch formulas.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

open Metric Filter Topology

variable {N : ℕ} [NeZero N]

lemma prod_sheetFactor (w : ℂ) :
    ∏ b : ZMod N, sheetFactor w b = 1 - spin w := by
  let ζ := spin (1/N)
  have h : IsPrimitiveRoot ζ N := spin_primitive N
  rw [← spin_div_pow (N := N) w, ← one_pow N,
    h.pow_sub_pow_eq_prod_sub_mul _ _ (NeZero.pos N)]
  refine Finset.prod_bij (fun b _ => ζ ^ (-b).val) ?_ ?_ ?_ (fun b _ => sheetFactor_eq _ _)
  · intro b _
    rw [Polynomial.mem_nthRootsFinset (NeZero.pos N), pow_right_comm, h.pow_eq_one, one_pow]
  · intro b _ b' _ he
    exact neg_injective (ZMod.val_injective _ (h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) he))
  · intro z hz
    rw [Polynomial.mem_nthRootsFinset (NeZero.pos N)] at hz
    obtain ⟨k,hk,rfl⟩ := h.eq_pow_of_pow_eq_one hz
    exact ⟨-k, Finset.mem_univ _, by rw [neg_neg, ZMod.val_natCast_of_lt hk]⟩

lemma sheetFactor_ne {w : ℂ} (h : 1 - spin w ≠ 0) (b : ZMod N) :
    sheetFactor w b ≠ 0 := by
  rw [← prod_sheetFactor (N := N), Finset.prod_ne_zero_iff] at h
  exact h b (Finset.mem_univ _)

lemma spin_sum_sheet {w : ℂ} {W : ZMod N → ℂ} (h : ∀ b, spin (W b) = sheetFactor w b) :
    spin (∑ b, W b) = 1 - spin w := by
  rw [spin_sum]
  simp_rw [h, prod_sheetFactor]

section
variable (b : ZMod N)

private lemma sheetFactor_rep : sheetFactor b.valMinAbs b = 0 := by
  simpa [ZMod.coe_valMinAbs] using sheetFactor_cast (N := N) b.valMinAbs b.valMinAbs

private lemma sheetFactor_branch {w : ℂ} (hw : ‖w‖ < N/2) (h : sheetFactor w b = 0) :
    w = b.valMinAbs := by
  obtain ⟨k,hk⟩ := spin_eq_one.mp (sub_eq_zero.mp h).symm
  rw [div_eq_iff (by exact_mod_cast NeZero.ne N), sub_eq_iff_eq_add] at hk
  let n : ℤ := k * N + b.val
  have he : w = (n : ℂ) := by simpa [n] using hk
  rw [he, Complex.norm_intCast] at hw
  have hi := abs_lt.mp hw
  have : b.valMinAbs = n := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨by simp [n], ?_, ?_⟩
    · exact_mod_cast show -(N:ℝ) < (n:ℝ)*2 by linarith
    · exact_mod_cast show (n:ℝ)*2 ≤ (N:ℝ) by linarith
  rwa [this]

private lemma sheetFactor_unramified (w : ℂ) : deriv (sheetFactor · b) w ≠ 0 := by
  have hd : HasDerivAt (sheetFactor · b) (-((tatePeriod) * spin ((w - b.val)/N) * (1/N))) w :=
    ((spin_deriv _).comp w (((hasDerivAt_id' w).sub_const _).div_const _)).const_sub 1
  rw [hd.deriv]
  simp [tatePeriod_ne_zero, NeZero.ne N]

private lemma sheetFactor_unit {w : ℂ} (hw : ‖w‖ < N/2) :
    dslope (sheetFactor · b) b.valMinAbs w ≠ 0 := by
  by_cases e : w = b.valMinAbs
  · rw [e, dslope_same]
    exact sheetFactor_unramified b _
  intro h
  apply e
  apply sheetFactor_branch b hw
  rw [← sub_smul_dslope_of_zero (f := (sheetFactor · b)) (sheetFactor_rep b), h, smul_zero]

private def regularizedCoefficient (k : ℕ) (w : ℂ) :=
  -(dslope (fun z : ℂ => (-z)^k) b.valMinAbs w) /
    dslope (sheetFactor · b) b.valMinAbs w / (tatePeriod)

private lemma regularizedCoefficient_mul {w : ℂ} (hw : ‖w‖ < N/2) (k) :
    regularizedCoefficient b k w * ((tatePeriod) * sheetFactor w b) = (-(b.valMinAbs : ℂ))^k - (-w)^k := by
  rw [regularizedCoefficient, ← mul_assoc, div_mul_cancel₀ _ tatePeriod_ne_zero,
    ← sub_smul_dslope_of_zero (f := (sheetFactor · b)) (sheetFactor_rep b), smul_eq_mul,
    mul_comm (w - _), ← mul_assoc, div_mul_cancel₀ _ (sheetFactor_unit b hw), neg_mul,
    mul_comm, ← smul_eq_mul, sub_smul_dslope, neg_sub]

private lemma regularizedCoefficient_diff (k) :
    DifferentiableOn ℂ (regularizedCoefficient b k) (ball 0 (N/2)) := by
  have hf : DifferentiableOn ℂ (sheetFactor · b) Set.univ :=
    fun w _ => (sheetFactor_ana w b).differentiableAt.differentiableWithinAt
  have hs {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g Set.univ) :
      DifferentiableOn ℂ (dslope g b.valMinAbs) (ball 0 (N/2)) :=
    ((Complex.differentiableOn_dslope univ_mem).mpr hg).mono (Set.subset_univ _)
  exact (((hs (g := fun z => (-z)^k) (by fun_prop)).neg.div (hs hf)) (fun w hw =>
    sheetFactor_unit b (by simpa using hw))).div_const _

end

private def sheetMoment (W : ZMod N → ℂ) (k : ℕ) :=
  ∑ b, (-(b.valMinAbs : ℂ))^k * W b

private def anchor : ℂ := Complex.I / 4

section
variable (N)

private def regularDerivative (k : ℕ) (w : ℂ) :=
  ∑ b : ZMod N, regularizedCoefficient b k w * deriv (sheetFactor · b) w

private lemma regularDerivative_diff (k) :
    DifferentiableOn ℂ (regularDerivative N k) (ball 0 (N/2)) := by
  exact DifferentiableOn.fun_sum fun b _ =>
    (regularizedCoefficient_diff b k).mul (fun w _ =>
      (sheetFactor_ana w b).deriv.differentiableAt.differentiableWithinAt)

private lemma exists_regularPrimitive (k) :
    ∃ f : ℂ → ℂ,
      f anchor = uncenteredMoment anchor k + sheetMoment (principalSheetLog (N := N) anchor) k ∧
      (∀ w ∈ ball 0 (N/2), HasDerivAt f (regularDerivative N k w) w) :=
  (regularDerivative_diff N k).isExactOn_ball.with_val_at ..

private def regularPrimitive (k) := (exists_regularPrimitive N k).choose

private lemma regularPrimitive_diff (k) (w) (hw : ‖w‖ < N/2) :
    HasDerivAt (regularPrimitive N k) (regularDerivative N k w) w :=
  (exists_regularPrimitive N k).choose_spec.2 w (by simpa)

private lemma regularPrimitive_ana (k) :
    AnalyticOnNhd ℂ (regularPrimitive N k) (ball 0 (N/2)) :=
  DifferentiableOn.analyticOnNhd (fun w hw =>
    ((exists_regularPrimitive N k).choose_spec.2 w hw).differentiableAt.differentiableWithinAt)
    isOpen_ball

end

/-- Restored moment (on the half-level ball). -/
def continueMoment (w : ℂ) (W : ZMod N → ℂ) (k : ℕ) :=
  regularPrimitive N k w - sheetMoment W k

lemma continueMoment_add (w : ℂ) (W V : ZMod N → ℂ) (k : ℕ) :
    continueMoment w (W+V) k =
      continueMoment w W k - ∑ b, (-(b.valMinAbs : ℂ))^k * V b := by
  simp [continueMoment, sheetMoment, mul_add, Finset.sum_add_distrib, sub_add_eq_sub_sub]

lemma continueMoment_ana {z : ℂ} {w : ℂ → ℂ} {W : ℂ → ZMod N → ℂ}
    (hw : AnalyticAt ℂ w z) (hW : ∀ b, AnalyticAt ℂ (fun t => W t b) z)
    (h : ‖w z‖ < N/2) (k) :
    AnalyticAt ℂ (fun t => continueMoment (w t) (W t) k) z :=
  ((regularPrimitive_ana N k _ (by simpa)).comp hw).sub
    (Finset.analyticAt_fun_sum _ fun b _ => analyticAt_const.mul (hW b))

lemma continueMoment_deriv {z : ℂ} {w : ℂ → ℂ} {W : ℂ → ZMod N → ℂ}
    (hw : AnalyticAt ℂ w z) (hW : ∀ b, AnalyticAt ℂ (fun t => W t b) z)
    (h : ‖w z‖ < N/2) (hs : ∀ b, ∀ᶠ t in 𝓝 z, spin (W t b) = sheetFactor (w t) b) (k) :
    HasDerivAt (fun t => continueMoment (w t) (W t) k)
      (-(deriv (fun t => ∑ b, W t b) z) * (-w z)^k) z := by
  let d b := deriv (fun t => W t b) z
  have hd (b) : HasDerivAt (fun t => W t b) (d b) z :=
    (hW b).differentiableAt.hasDerivAt
  have he (b) : deriv (sheetFactor · b) (w z) * deriv w z =
      tatePeriod * sheetFactor (w z) b * d b := by
    rw [← (hs b).self_of_nhds]
    exact (((sheetFactor_ana (w z) b).differentiableAt.hasDerivAt.comp z
      hw.differentiableAt.hasDerivAt).congr_of_eventuallyEq (hs b)).unique
        ((spin_deriv _).comp z (hd b))
  have hl : HasDerivAt (fun t => sheetMoment (W t) k) (sheetMoment d k) z :=
    HasDerivAt.fun_sum (fun b _ => (hd b).const_mul _)
  have ht := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => hd b)
  convert! ((regularPrimitive_diff N k _ h).comp z hw.differentiableAt.hasDerivAt).fun_sub hl using 1
  rw [ht.deriv, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, regularDerivative, sheetMoment,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc (regularizedCoefficient ..), he, ← mul_assoc, regularizedCoefficient_mul b h]
  ring

variable (N)

private lemma neg_deriv_sum_principalSheetLog {w} (hw : ‖spin w‖ < 1) :
    -(deriv (fun t => ∑ b : ZMod N, principalSheetLog t b) w) = spin w / (1 - spin w) := by
  let g t := ∑ b : ZMod N, principalSheetLog t b
  have hg : AnalyticAt ℂ g w := Finset.analyticAt_fun_sum _ fun _ _ => principalSheetLog_ana hw _
  have he : (fun t => spin (g t)) =ᶠ[𝓝 w] fun t => 1 - spin t := by
    filter_upwards [continuous_spin.norm.continuousAt.eventually (gt_mem_nhds hw)] with t ht
    exact spin_sum_sheet fun _ => spin_principalSheetLog ht _
  have hd : tatePeriod * spin (g w) * deriv g w = -(tatePeriod * spin w) :=
    ((spin_deriv _).comp w hg.differentiableAt.hasDerivAt).unique
      (((spin_deriv w).const_sub 1).congr_of_eventuallyEq he)
  rw [← show spin (g w) = 1 - spin w from he.self_of_nhds, eq_div_iff (spin_ne _)]
  apply mul_left_cancel₀ tatePeriod_ne_zero
  change tatePeriod * (-deriv g w * spin (g w)) = _
  linear_combination -hd

lemma continueMoment_principalSheetLog {w} (hw : ‖spin w‖ < 1) (h : ‖w‖ < N/2) (k) :
    continueMoment w (principalSheetLog (N := N) w) k = uncenteredMoment w k := by
  let s := ball (0 : ℂ) (N/2) ∩ {z | 0 < z.im}
  have hs : IsOpen s := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hc : Convex ℝ s := (convex_ball ..).inter (convex_halfSpace_im_gt _)
  have ha : anchor ∈ s := by
    have : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
    norm_num [s, anchor]
    linarith
  have hu {z} (hz : z ∈ s) := norm_spin_lt_one.mpr hz.2
  have hd {z} (hz : z ∈ s) : HasDerivAt (fun z => continueMoment z (principalSheetLog (N := N) z) k)
      ((-z)^k * (spin z / (1-spin z))) z := by
    rw [← neg_deriv_sum_principalSheetLog N (hu hz), mul_comm]
    exact continueMoment_deriv analyticAt_id (principalSheetLog_ana (hu hz)) (by simpa using hz.1)
      (fun _ => (hs.eventually_mem hz).mono fun _ ht => spin_principalSheetLog (hu ht) _) k
  have hw' : w ∈ s := ⟨by simpa, norm_spin_lt_one.mp hw⟩
  refine hs.eqOn_of_deriv_eq (g := (uncenteredMoment · k)) hc.isPreconnected
    (fun z hz => (hd hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (uncenteredMoment_deriv (hu hz) k).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_) ha ?_ hw'
  · rw [(hd hz).deriv, (uncenteredMoment_deriv (hu hz) k).deriv]
  · exact sub_eq_iff_eq_add.mpr (exists_regularPrimitive N k).choose_spec.1

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

end
end
