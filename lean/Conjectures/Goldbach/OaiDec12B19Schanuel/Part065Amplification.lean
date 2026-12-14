import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part064Multiplicity
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part001Poisson
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part026Plane
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part043FiniteProduct
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part060FourthMoment

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Cylinder
section

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

open Complex Filter Metric Set InnerProductSpace
open scoped Topology

private abbrev tube (R : ℝ) : Set ℂ := {z | R ≤ ‖exp z - 1‖}

private theorem wrap_exp (z : ℂ) : exp (log (exp z)) = exp z :=
  Complex.exp_log (Complex.exp_ne_zero z)

private theorem re_lift (z : ℂ) : (Complex.re) (log (exp z)) = (Complex.re) z := by
  rw [log_re, norm_exp, Real.log_exp]

private theorem lift_le (z : ℂ) : ‖log (exp z)‖ ≤ |(Complex.re) z| + Real.pi := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [re_lift, log_im]
  gcongr
  exact abs_arg_le_pi _

private theorem nonpos_on_tube {f : ℂ → ℝ} {R C : ℝ} (hR : 0 < R)
    (h : Subharmonic f (tube R)) (per : ∀ z, f (log (exp z)) = f z)
    (edge : ∀ z, R = ‖exp z - 1‖ → f z ≤ 0)
    (far : ∀ z ∈ tube R, C ≤ |(Complex.re) z| → f z ≤ 0) :
    ∀ z ∈ tube R, f z ≤ 0 := by
  intro x hx
  by_contra! hx'
  have ht : IsClosed (tube R) := isClosed_le continuous_const (by fun_prop)
  let K := closedBall (0 : ℂ) (C + Real.pi) ∩ tube R
  have hK : IsCompact K := (isCompact_closedBall ..).inter_right ht
  have lift (z : ℂ) (hz : z ∈ tube R) (hz' : 0 < f z) : log (exp z) ∈ K := by
    have hr : |(Complex.re) z| < C := lt_of_not_ge fun hf => hz'.not_ge (far z hz hf)
    constructor
    · rw [mem_closedBall, dist_zero_right]
      exact (lift_le z).trans (by gcongr)
    · change R ≤ _
      rw [wrap_exp]
      exact hz
  obtain ⟨a, ha, ha'⟩ := hK.exists_isMaxOn ⟨_, lift x hx hx'⟩ (h.continuousOn.mono inter_subset_right)
  have hapos : 0 < f a := hx'.trans_le (by simpa only [mem_ofPred, per] using ha' (lift x hx hx'))
  have top (z : ℂ) (hz : z ∈ tube R) : f z ≤ f a := by
    by_contra! he
    exact he.not_ge (by simpa only [mem_ofPred, per] using ha' (lift z hz (hapos.trans he)))
  let M := {z | z ∈ tube R ∧ f z = f a}
  have hM : IsClopen M := by
    have hopen : IsOpen M := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hz, ez⟩
      have hi : R < ‖exp z - 1‖ := lt_of_le_of_ne hz (by intro H; linarith [edge z H])
      have ht : tube R ∈ 𝓝 z := by
        have hc : ContinuousAt (fun w => ‖exp w - 1‖) z := by fun_prop
        exact mem_of_superset (hc (lt_mem_nhds hi)) (fun w hw => show R ≤ ‖exp w - 1‖ from le_of_lt hw)
      have hm : IsLocalMax f z := Filter.mem_of_superset ht fun w hw =>
        show f w ≤ f z from (top w hw).trans_eq ez.symm
      filter_upwards [ht, h.of_localMax (mem_interior_iff_mem_nhds.mpr ht) hm] with w hw he
      exact ⟨hw, he.trans ez⟩
    exact ⟨ht.isClosed_eq h.continuousOn continuousOn_const, hopen⟩
  have : 0 ∈ M := hM.eq_univ ⟨a, ha.2, rfl⟩ ▸ mem_univ _
  exact hR.not_ge (by simpa using show R ≤ ‖exp 0 - 1‖ from this.1)

private def wall (R : ℝ) (z : ℂ) : ℝ :=
  2 * (Real.log ‖exp z - 1‖ - Real.log R + 1) - (Complex.re) z

private theorem wall_harmonic {R : ℝ} (hR : 0 < R) :
    HarmonicOnNhd (wall R) (tube R) := by
  intro z hz
  have hp : HarmonicAt (fun t => Real.log ‖exp t - 1‖) z :=
    AnalyticAt.harmonicAt_log_norm (by fun_prop) (norm_pos_iff.mp (hR.trans_le hz))
  exact (((hp.sub (harmonicAt_const (Real.log R))).add
    (harmonicAt_const 1)).const_smul (c := 2)).sub analyticAt_id.harmonicAt_re

private theorem wall_ge {R : ℝ} (hR : 0 < R) (hs : R ≤ 1)
    (z : ℂ) (hz : z ∈ tube R) : |(Complex.re) z| ≤ wall R z := by
  change R ≤ ‖exp z - 1‖ at hz
  have hc : ‖exp z‖ * R ≤ ‖exp z - 1‖ * 2 := by
    calc
      _ ≤ (‖exp z - 1‖ + 1) * R := by
        apply mul_le_mul_of_nonneg_right _ hR.le
        simpa using norm_add_le (exp z - 1) 1
      _ ≤ _ := by nlinarith [norm_nonneg (exp z - 1)]
  rw [norm_exp] at hc
  have hc' := Real.log_le_log (mul_pos (Real.exp_pos _) hR) hc
  rw [Real.log_mul (by positivity) hR.ne', Real.log_exp,
    Real.log_mul (hR.trans_le hz).ne' (by norm_num)] at hc'
  unfold wall
  rw [abs_le]
  constructor <;> linarith [Real.log_le_log hR hz,
    Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)]

/-- On the cylindrical imaginary-axis circle we are controlled by the value
on a small disk, plus (growth slope) times (log inverse radius), regardless of
additive growth constant. -/
theorem corona {f : ℂ → ℝ}
    (h : Subharmonic f univ) (per : ∀ z w, exp z = exp w → f z = f w)
    {b : ℝ} (hb : 0 < b) (growth : ∃ C, ∀ z, f z ≤ C + b * ‖z‖)
    {R D : ℝ} (hR : 0 < R) (hs : R ≤ 1 / 2) (small : ∀ z, ‖z‖ ≤ 2 * R → f z ≤ D) :
    ∀ z, (Complex.re) z = 0 → f z ≤ D + 4 * b * (2 - Real.log R) := by
  have hs' : R ≤ 1 := by linarith
  have wrap z : f (log (exp z)) = f z := per _ _ (wrap_exp _)
  have close z (hz : ‖exp z - 1‖ ≤ R) : f z ≤ D := by
    rw [← wrap]
    apply small
    have := norm_log_one_add_half_le_self (hz.trans hs)
    rw [add_sub_cancel] at this
    linarith
  obtain ⟨C, hC⟩ := growth
  let g (z : ℂ) := f z + -D + (-2 * b) * wall R z
  have hcmp : ∀ z ∈ tube R, g z ≤ 0 := by
    apply nonpos_on_tube (C := (C - D) / b + Real.pi) hR
    · exact ((h.mono (subset_univ _)).add_const _).add
        (Subharmonic.harmonicOnNhd fun z hz => ((wall_harmonic hR z hz).const_smul (c := -2 * b)))
    · intro z
      simp only [g, wrap, wall, re_lift, wrap_exp]
    · intro z hz
      exact add_nonpos (by linarith [close z hz.ge]) (mul_nonpos_of_nonpos_of_nonneg
        (by linarith) ((abs_nonneg _).trans (wall_ge hR hs' z hz.le)))
    · intro z hz hfar
      rw [← le_sub_iff_add_le, div_le_iff₀ hb] at hfar
      have hx := hC (log (exp z))
      rw [wrap] at hx
      dsimp [g]
      nlinarith [mul_le_mul_of_nonneg_left (wall_ge hR hs' z hz) hb.le,
        mul_le_mul_of_nonneg_left (lift_le z) hb.le]
  intro z hz
  rcases le_total R ‖exp z - 1‖ with hfar|hnear
  · have hn : ‖exp z - 1‖ ≤ 1 + 1 := by
      simpa [norm_exp, hz] using norm_sub_le (exp z) 1
    have hw : wall R z ≤ 2 * (2 - Real.log R) := by
      unfold wall
      linarith [Real.log_le_sub_one_of_pos (hR.trans_le hfar)]
    have hg := hcmp z hfar
    dsimp [g] at hg
    nlinarith [mul_le_mul_of_nonneg_left hw hb.le]
  · exact (close z hnear).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (by linarith [Real.log_nonpos hR.le hs'])))

end OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Signed
section

/-!
Signed phase query on a fractional digit band.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

open OAI.NumberTheory.Transcendence.Arith Complex
open scoped ComplexConjugate

/-- `true`: tive; `false`: conjugated. -/
def twist : Bool → ℂ ≃+* ℂ
  | true => RingEquiv.refl ℂ
  | false => conjAe.toRingEquiv

@[simp] theorem twist_true (z : ℂ) : twist true z = z := rfl
@[simp] theorem twist_false (z : ℂ) : twist false z = conj z := rfl

variable (s : Bool)

@[simp] theorem twist_real (x : ℝ) : twist s x = (x : ℂ) := by cases s <;> simp
@[simp] theorem norm_twist (x : ℂ) : ‖twist s x‖ = ‖x‖ := by cases s <;> simp

theorem twist_mem {z : ℂ} (hz : z ∈ gaussian) : twist s z ∈ gaussian := by
  cases s
  · obtain ⟨z,rfl⟩ := hz
    exact ⟨star z, GaussianInt.toComplex_star z⟩
  · exact hz

/-- Gaussian integers in any fixed bounded set form a finite set. -/
theorem finite_gaussian (B : ℝ) :
    {z | z ∈ gaussian ∧ ‖z‖ ≤ B}.Finite := by
  let N := ⌈B⌉
  have h := Set.finite_Icc (-N) N
  refine ((h.prod h).image (fun p => (p.1 : ℂ) + p.2 * I)).subset ?_
  rintro z ⟨hz,hB⟩
  obtain ⟨a,b,e⟩ := mem_gaussian.mp hz
  have hr : |(a : ℝ)| ≤ N := by
    simpa [e] using (abs_re_le_norm z).trans (hB.trans (Int.le_ceil _))
  have hi : |(b : ℝ)| ≤ N := by
    simpa [e] using (abs_im_le_norm z).trans (hB.trans (Int.le_ceil _))
  exact ⟨(a,b), ⟨abs_le.mp (by exact_mod_cast hr), abs_le.mp (by exact_mod_cast hi)⟩, e.symm⟩

variable {n : ℕ}

def color (x : Line n) : ℂ := twist s x.frac

theorem frac_eq (x : Line n) : x.frac = (x.1.frac : ℂ) + I * x.2.frac := by
  apply Complex.ext <;> simp [Line.frac]

theorem color_eq (x : Line n) : color s x = x.1.frac + twist s I * x.2.frac := by
  simp [color, frac_eq]

theorem color_le (x : Line n) : ‖color s x‖ ≤ 2 := by
  simp only [color, norm_twist]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  change |x.1.frac| + |x.2.frac| ≤ 2
  rw [abs_of_nonneg x.1.frac_nonneg, abs_of_nonneg x.2.frac_nonneg]
  linarith [x.1.frac_lt_one, x.2.frac_lt_one]

@[simp] theorem color_zero : color s (0 : Line n) = 0 := by simp [color_eq]

private theorem bit_add_mem (x y : Bits n) :
    ((x+y).frac : ℂ) - (x.frac + y.frac) ∈ gaussian := by
  rcases Bits.frac_add x y with h|h
  · rw [h, ofReal_add, sub_self]; exact gaussian.zero_mem
  · rw [← ofReal_add, ← h, ofReal_add, ofReal_one, sub_add_cancel_left]
    exact gaussian.neg_mem gaussian.one_mem

theorem color_add_mem (x y : Line n) :
    color s (x+y) - (color s x + color s y) ∈ gaussian := by
  convert gaussian.add_mem (bit_add_mem x.1 y.1)
    (gaussian.mul_mem (twist_mem s I_mem_gaussian) (bit_add_mem x.2 y.2)) using 1
  simp [color_eq]
  ring

theorem color_sub_mem (x y : Line n) :
    color s (x-y) - (color s x - color s y) ∈ gaussian := by
  convert gaussian.neg_mem (color_add_mem s (x-y) y) using 1
  rw [sub_add_cancel]
  ring

theorem color_chart_symm (a b : ℕ) (h : n = a+b) (x : Line a × Line b) :
    color s ((Line.chart a b h).symm x) = color s x.1 / 2^b + color s x.2 := by
  rw [color_eq]
  change ((((Bits.chart a b h).symm (x.1.1, x.2.1)).frac : ℝ) : ℂ) +
    twist s I * ((((Bits.chart a b h).symm (x.1.2, x.2.2)).frac : ℝ) : ℂ) = _
  rw [Bits.chart_symm_frac, Bits.chart_symm_frac, color_eq, color_eq]
  push_cast
  ring

end OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Width
section

/-!
The number of whole bits tested at a given target length.
-/
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

def slots (r : ℝ) : ℕ := ⌊r / Real.log 2⌋₊

private theorem logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

variable {r r' k : ℝ}

theorem slots_mono (h : r ≤ r') : slots r ≤ slots r' :=
  Nat.floor_mono (div_le_div_of_nonneg_right h logTwo_pos.le)

theorem slots_le {n : ℕ} (hk : 0 < k) (h : k ≤ 2^n) : slots (Real.log k) ≤ n := by
  unfold slots
  have h' := Real.log_le_log hk h
  rw [Real.log_pow] at h'
  exact (Nat.floor_mono ((div_le_iff₀ logTwo_pos).mpr h')).trans_eq (Nat.floor_natCast n)

theorem width_slots_le (hr : 0 ≤ r) : width (Bits (slots r)) ≤ r := by
  rw [Bits.width_eq]
  exact (le_div_iff₀ logTwo_pos).mp (Nat.floor_le (div_nonneg hr logTwo_pos.le))

theorem slots_residue (r : ℝ) : r ≤ width (Bits (slots r)) + 1 := by
  rw [Bits.width_eq]
  have h : r < ((slots r:ℝ)+1) * Real.log 2 :=
    (div_lt_iff₀ logTwo_pos).mp (Nat.lt_floor_add_one _)
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem mesh_le (hr : 0 ≤ r) : (2 : ℝ) ^ slots r ≤ Real.exp r := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, ← Bits.width_eq]
  exact width_slots_le hr

end OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Rounding
section

/-!
# Signed color under conjugation and rounding
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace DigitPhase

open OAI.NumberTheory.Transcendence.Arith Complex

variable {n : ℕ}

theorem color_bar_mem (s : Bool) (x : Line n) :
    color s (Line.bar n x) - color (!s) x ∈ gaussian := by
  have h := color_sub_mem s (x.1,0) (0,x.2)
  rw [show ((x.1,0) : Line n) - (0,x.2) = Line.bar n x by simp [Line.bar_apply]] at h
  convert h using 1
  cases s <;> simp [color_eq]
  ring

theorem gaussian_separated {z w : ℂ} (hz : z ∈ gaussian) (hw : w ∈ gaussian)
    (h : z ≠ w) :
    1 ≤ dist z w := by
  obtain ⟨a,e⟩ := gaussian.sub_mem hz hw
  have he : ((Zsqrtd.norm a).natAbs : ℝ) = dist z w ^ 2 := by
    rw [GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_real_norm, e, normSq_eq_norm_sq,
      ← dist_eq_norm]
  have hh : (0:ℝ) < (Zsqrtd.norm a).natAbs := he.symm ▸ pow_pos (dist_pos.mpr h) _
  apply le_of_sq_le_sq _ dist_nonneg
  rw [← he, one_pow]
  exact_mod_cast Nat.succ_le_iff.mpr (Nat.cast_pos.mp hh)

private theorem bit_approx (n : ℕ) (x : ℝ) :
    ∃ a : ℤ, |((Bits.rd n x).val : ℝ) - x - (2 ^ n) * a| ≤ 1 := by
  obtain ⟨a,e⟩ : ((2^n : ℕ):ℤ) ∣ (Bits.rd n x).val - ⌊x⌋ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact sub_self _)
  have e' := congrArg (Int.cast : ℤ → ℝ) e
  push_cast at e'
  exact ⟨a, abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩⟩

theorem line_wrap (n : ℕ) (z : ℂ) :
    ∃ d ∈ gaussian, ‖(Line.rd n z).value - z - 2 ^ n * d‖ ≤ 2 := by
  obtain ⟨a,ha⟩ := bit_approx n z.re
  obtain ⟨b,hb⟩ := bit_approx n z.im
  refine ⟨_, mem_gaussian.mpr ⟨a,b,rfl⟩, (norm_le_abs_re_add_abs_im _).trans ?_⟩
  have e : (2 : ℂ)^n = ((2^n:ℝ):ℂ) := by simp
  rw [e]
  simpa [Line.value_re, Line.value_im, Line.rd, -ofReal_pow] using
    (add_le_add ha hb).trans (show (1:ℝ)+1 ≤ 2 by norm_num)

theorem color_round (s : Bool) {α β : Type} [Fintype α]
    (g : Matrix β α ℂ) (x : ComplexDigits n α) (b : β) :
    ∃ d ∈ gaussian,
      ‖color s (ComplexDigits.round g x b) - (∑ j, twist s (g b j) * color s (x j)) - d‖ ≤ 2 / 2^n := by
  rw [ComplexDigits.round_apply]
  obtain ⟨d,hd,h⟩ := line_wrap n (∑ j, g b j * (x j).value)
  refine ⟨twist s d, twist_mem s hd, ?_⟩
  simp only [color, ← map_mul, ← map_sum, ← map_sub, norm_twist, Line.frac_eq, real_smul,
    ofReal_inv, ofReal_pow, ofReal_ofNat]
  simp_rw [mul_left_comm (g b _) ((2^n)⁻¹ : ℂ)]
  rw [← Finset.mul_sum, ← mul_sub, le_div_iff₀' (by positivity),
    show (2:ℝ)^n = ‖(2:ℂ)^n‖ by simp, ← norm_mul, mul_sub, mul_inv_cancel_left₀ (by simp)]
  exact h

end DigitPhase

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.PhaseCost
section

/-!
# Paying for a phase query

Here and below we work at ghost temperature 1; no other temperature
is needed in the returned activation API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval Alphabet

local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))

namespace MatrixAction

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]

/-- Costs of `z` on `x` as the frequency list varies. -/
def paySet (x : A X) (z : X → ℂ) : Set ℝ :=
  {r | ∃ (Q : Type) (_ : Alphabet Q) (_ : Fintype Q) (_ : DecidableEq Q)
    (w : Q → ℂ), (∀ i, ‖w i‖ ≤ 1) ∧ T.fee x 1 w z = r}

/-- Price of a phase query at ghost temperature 1. -/
def pay (x : A X) (z : X → ℂ) : ℝ := sSup (T.paySet x z)

theorem fee_mem_paySet (x : A X) (z : X → ℂ) {w : Q → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    T.fee x 1 w z ∈ T.paySet x z :=
  ⟨Q, inferInstance, inferInstance, inferInstance, w, hw, rfl⟩

theorem pay_le {x : A X} {z : X → ℂ} {b : ℝ}
    (h : ∀ {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {w : Q → ℂ}, (∀ i, ‖w i‖ ≤ 1) → T.fee x 1 w z ≤ b) :
    T.pay x z ≤ b := by
  apply csSup_le
  · exact ⟨_, T.fee_mem_paySet x z (w := fun _ : Fin 2 => 0) (by simp)⟩
  rintro _ ⟨Q,_,_,_,_,hw,rfl⟩
  exact h hw

private theorem fee_unit_anchor {z : X → ℂ} {b : ℝ} (hz : ∀ a, ‖z a‖ ≤ b)
    (t : ℝ) {w : Q → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    T.fee (A.anchor X t) t w z ≤ 2 * b := by
  have hb : 0 ≤ b := (norm_nonneg _).trans (hz Classical.ofNonempty)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show √2 ≤ 2 by norm_num) hb)
  apply T.fee_anchor_le
  intro a i
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  simpa using mul_le_mul (hw i) (hz a) (norm_nonneg _) zero_le_one

theorem pay_anchor_le {z : X → ℂ} {b : ℝ} (hz : ∀ a, ‖z a‖ ≤ b) :
    T.pay (A.anchor X 1) z ≤ 2 * b := T.pay_le fun hw => T.fee_unit_anchor hz 1 hw

theorem bddAbove_paySet (x : A X) (z : X → ℂ) :
    BddAbove (T.paySet x z) := by
  obtain ⟨b,hb⟩ := (Set.finite_range fun a => ‖z a‖).bddAbove
  refine ⟨2 * b + 2 * dist x (A.anchor X 1), ?_⟩
  rintro _ ⟨Q,_,_,_,w,hw,rfl⟩
  exact (T.fee_dist ..).trans (by gcongr; exact T.fee_unit_anchor (fun a => hb ⟨a, rfl⟩) 1 hw)

theorem fee_le_pay (x : A X) (z : X → ℂ) {w : Q → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    T.fee x 1 w z ≤ T.pay x z :=
  le_csSup (T.bddAbove_paySet x z) (T.fee_mem_paySet x z hw)

variable (x x' : A X) (y : A Y) (z z' : X → ℂ)

theorem pay_nonneg : 0 ≤ T.pay x z :=
  (T.fee_nonneg ..).trans (T.fee_le_pay x z (w := fun _ : Fin 2 => 0) (by simp))

theorem pay_congr {x : A X} {y : A Y} {z : X → ℂ} {v : Y → ℂ}
    (h : ∀ {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (w : Q → ℂ), T.fee x 1 w z = T.fee y 1 w v) :
    T.pay x z = T.pay y v :=
  le_antisymm
    (T.pay_le fun hw => (h _).le.trans (T.fee_le_pay y v hw))
    (T.pay_le fun hw => (h _).ge.trans (T.fee_le_pay x z hw))

theorem pay_run (e : X ≃ Y) (z : Y → ℂ) :
    T.pay (run e x) z = T.pay x (fun a => z (e a)) :=
  T.pay_congr fun w => T.fee_run e x _ w z

theorem pay_left : T.pay ((Wiring.pack x y)) (fun p => z p.1) = T.pay x z :=
  T.pay_congr fun w => T.fee_spectator x y _ w z

theorem pay_right (v : Y → ℂ) : T.pay ((Wiring.pack x y)) (fun p => v p.2) = T.pay y v :=
  T.pay_congr fun _ => T.fee_spectator' ..

@[simp] theorem pay_zero : T.pay x 0 = 0 :=
  le_antisymm (T.pay_le fun _ => (T.fee_zero ..).le) (T.pay_nonneg ..)

@[simp] theorem pay_neg : T.pay x (-z) = T.pay x z :=
  T.pay_congr fun _ => T.fee_neg ..

theorem pay_add : T.pay x (z + z') ≤ T.pay x z + T.pay x z' :=
  T.pay_le fun hw => (T.fee_add ..).trans (add_le_add (T.fee_le_pay x z hw) (T.fee_le_pay x z' hw))

theorem pay_sub : T.pay x (z - z') ≤ T.pay x z + T.pay x z' := by
  simpa only [sub_eq_add_neg, pay_neg] using T.pay_add x z (-z')

theorem pay_dist : T.pay x z ≤ T.pay x' z + 2 * dist x x' :=
  T.pay_le fun hw => (T.fee_dist x x' ..).trans (by gcongr; exact T.fee_le_pay _ _ hw)

theorem pay_chord (s : I) : T.pay (chord x x' s) z ≤ (1-s) * T.pay x z + s * T.pay x' z :=
  T.pay_le fun hw => (T.fee_chord ..).trans (add_le_add
    (mul_le_mul_of_nonneg_left (T.fee_le_pay x z hw) (sub_nonneg.mpr s.2.2))
    (mul_le_mul_of_nonneg_left (T.fee_le_pay x' z hw) s.2.1))

theorem pay_unit {c : ℂ} (h : ‖c‖ ≤ 1) : T.pay x (c • z) ≤ T.pay x z :=
  T.pay_le fun hw => by
    rw [fee_smul]
    refine T.fee_le_pay x z fun i => ?_
    rw [Pi.smul_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (hw i)

theorem pay_nsmul (n : ℕ) : T.pay x (n • z) ≤ n * T.pay x z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    exact (T.pay_add ..).trans (by simpa [Nat.cast_succ, add_mul] using ih)

theorem pay_smul (n : ℕ) {c : ℂ} (h : ‖c‖ ≤ n) :
    T.pay x (c • z) ≤ n * T.pay x z := by
  by_cases hn : n = 0
  · simp [hn] at h; simp [hn,h]
  rw [show c • z = n • ((c / n) • z) by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_div_cancel₀ _ (by exact_mod_cast hn)]]
  exact (T.pay_nsmul ..).trans (mul_le_mul_of_nonneg_left (T.pay_unit x z (by
    rw [norm_div, Complex.norm_natCast]; exact (div_le_one (by positivity)).mpr h)) (by positivity))

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.LatticeCode
section

/-!
# Lattice corrections and the center of readings

A lattice code has separated corrections on each fiber of a reading.
The correction and the reading jointly determine a second statistic.
A conditional entropy estimate bounds the distance from the center of
the loop of readings to the state determined by that statistic.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.Analysis.FiniteMean

open EllipticTwist CAT Real DiskExit
open scoped Alphabet UpperHalfPlane

variable {X Y S L : Type}

def latticeCorrection (τ : ℍ) (x : X → ℂ) (α : ℂ) (i : Y → X) (q₀ : Y → ℂ)
    (n : X → IntRow) (y : Y) : ℂ :=
  q₀ y + α * (lat τ (n (i y)) - x (i y))

structure LatticeCode [Alphabet Y] (τ : ℍ) (x : X → ℂ) (α : ℂ) (i : Y → X)
    (read : (X → IntRow) → Y → S) (step : Y → L) (q₀ : Y → ℂ) (D : ℝ) : Prop where
  packed (n : X → IntRow) : FiberSeparated (read n) (latticeCorrection τ x α i q₀ n) (1/2)
  refines (n : X → IntRow) : Refines (fun y => (read n y, latticeCorrection τ x α i q₀ n y)) step
  entropy (n : X → IntRow) : shannon (read n) ≤ shannon step + D

variable {τ : ℍ} {x : X → ℂ} {r B ε : ℝ}

def readCenter (A : StateSpace) [Alphabet Y] (P : SimultaneousExit X τ r x B ε)
    (read : (X → IntRow) → Y → S) : A Y :=
  wCenter (P.loop (fun n => A.read (read n) 1) (A.read (read 0) 1))

theorem readCenter_mem [Alphabet Y] {A : StateSpace} (P : SimultaneousExit X τ r x B ε)
    (read : (X → IntRow) → Y → S) {c : Set (A Y)}
    (gc : Geoconvex c) (wc : WClosed c) (g : ∀ n, A.read (read n) 1 ∈ c) :
    readCenter A P read ∈ c :=
  wc _ (fun _ => P.loop_mem gc (fun _ => g _) (fun _ => g _))

theorem CircleIntegralBound.sqrt {f : Circle → ℝ} (h : CircleIntegralBound f B) (nn : ∀ z, 0 ≤ f z) :
    CircleIntegralBound (fun z => √(f z)) (√B) :=
  ⟨h.cont.sqrt, le_sqrt_of_sq_le (h.sq h.cont.sqrt (fun z => (sq_sqrt (nn z)).le)
    (MeasureTheory.integral_nonneg fun _ => sqrt_nonneg _) le_rfl)⟩

variable [Alphabet Y] {D : ℝ}

/-- Step distance estimate by a joint refinement. -/
theorem dist_joint (A : StateSpace) {u : ℝ} {T : Type} {t : Y → T} {s : Y → S} {l : Y → L}
    (hs : Refines t s) (hl : Refines t l)
    (he : shannon s ≤ shannon l + D) (hu : shannon t ≤ shannon s + u) :
    dist (A.read s 1) (A.read l 1) ≤ √D + 2 * √u := by
  rw [show √D + 2 * √u = √u + (√D + √u) by ring]
  refine (dist_triangle _ (A.read t 1) _).trans (add_le_add (le_sqrt_of_sq_le ?_)
    ((le_sqrt_of_sq_le (y := D+u) ?_).trans (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)))
  · rw [dist_comm, A.dist_read_of_refines hs zero_le_one]
    linarith
  · rw [A.dist_read_of_refines hl zero_le_one]
    linarith
  · have b (x : ℝ) : x ≤ √x ^ 2 := (sqrt_le_iff.mp le_rfl).2
    nlinarith [b D, b u, sqrt_nonneg D, sqrt_nonneg u]

variable {i : Y → X} {α : ℂ}

/-- Continuing queries along an exit. -/
def scaledPerturbation (P : SimultaneousExit X τ r x B ε) (α : ℂ) (i : Y → X) : DiskPerturbation Y (‖α‖^2 * B) :=
  let v : DiskPerturbation Y B :=
    ⟨fun z y => P.d z (i y) - x (i y), fun _ => (P.hol _).sub analyticOnNhd_const,
      fun _ => by rw [P.zero, sub_self],
      integral_meanSq_le _ (fun _ => (P.continuous_d _).sub continuous_const)
        (fun _ => P.moment _)⟩
  v.scale α

theorem scaledPerturbation_near (P : SimultaneousExit X τ r x B ε) (α : ℂ) (i : Y → X)
    (q₀ : Y → ℂ) {z : Circle} (hz : P.q z < 1) (y : Y) :
    ‖q₀ y + (scaledPerturbation P α i).d z y - latticeCorrection τ x α i q₀ (P.n z) y‖ ≤ ‖α‖ * 2 * r := by
  simp only [scaledPerturbation, DiskPerturbation.scale, latticeCorrection, add_sub_add_left_eq_sub, ← mul_sub,
    sub_sub_sub_cancel_right, norm_mul]
  rw [mul_assoc, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (P.near _ hz _).le (norm_nonneg _)

omit [Alphabet Y] in
theorem exit_error_nonneg (P : SimultaneousExit X τ r x B ε) : 0 ≤ ε :=
  (MeasureTheory.integral_nonneg P.nonneg).trans P.small

variable {q₀ : Y → ℂ} {read : (X → IntRow) → Y → S} {step : Y → L}

/-- Distance from the loop center to the comparison state at moment scale `M`. -/
theorem LatticeCode.step_bound (h : LatticeCode τ x α i read step q₀ D)
    (A : StateSpace) (P : SimultaneousExit X τ r x B ε) {M : ℝ} (hM : 1 ≤ M)
    (hα : ‖α‖ * 2 * r ≤ M) :
    dist (readCenter A P read) (A.read step 1) ≤
      √D + 2 * √(2 * log M + 8 + (32 / M^2) * (2 * (meanSq q₀ + ‖α‖^2 * B) + M^2) +
        4 * width Y * ε) := by
  let v := scaledPerturbation P α i
  let u := P.loop (fun n => A.read (read n) 1) (A.read (read 0) 1)
  have w := width_nonneg Y
  have q : CircleIntegralBound P.q ε := ⟨P.continuous_q, P.small⟩
  have b := ((CircleIntegralBound.const (2 * log M + 8)).add
    (((v.add_integral_bound q₀).add (.const (M^2))).mul (a := 32 / M^2) (by positivity))).add
      (q.mul (a := 4 * width Y) (by positivity))
  have ml := log_nonneg hM
  have c := (CircleIntegralBound.const (√D)).add ((b.sqrt (by
    intro z
    have := P.nonneg z
    have := meanSq_nonneg (fun y => q₀ y + v.d z y)
    positivity)).mul zero_le_two)
  refine (wCenter_dist_le u _).trans (c.smaller (by fun_prop) ?_).le
  intro z
  rw [← Metric.mem_closedBall]
  refine P.loop_mem (Geoconvex.closedBall _ _) ?_ ?_
  · intro hz
    let d := latticeCorrection τ x α i q₀ (P.n z)
    have m : meanSq d ≤ 2 * (meanSq (fun y => q₀ y + v.d z y) + M ^ 2) :=
      (meanSq_cmp _ _).trans (by
        gcongr
        exact meanSq_le fun y => (scaledPerturbation_near P α i q₀ hz y).trans hα)
    rw [Metric.mem_closedBall]
    refine dist_joint A .fst (h.refines _) (h.entropy _)
      (((h.packed _).shannon_le (by norm_num) hM).trans (add_le_add le_rfl ?_))
    have := P.nonneg z
    refine le_add_of_le_of_nonneg (add_le_add le_rfl ?_) (by positivity)
    exact (mul_le_mul_of_nonneg_left m (by positivity)).trans_eq (by ring)
  · intro hz
    rw [Metric.mem_closedBall]
    refine dist_joint A .id .id (h.entropy 0) ?_
    rw [shannon_id]
    have := meanSq_nonneg (fun y => q₀ y + v.d z y)
    exact le_add_of_nonneg_of_le (shannon_nonneg _)
      (le_add_of_nonneg_of_le (by positivity) (by nlinarith only [w, hz]))

private theorem root_relax {a b t : ℝ} (ht : 0 ≤ t) (h : a ≤ (t/2)^2 * b) :
    2 * √a ≤ t * √b :=
  (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) zero_le_two).trans_eq (by
    rw [sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
    ring)

theorem LatticeCode.rough (h : LatticeCode τ x α i read step q₀ D)
    (A : StateSpace) (P : SimultaneousExit X τ r x B ε)
    {M : ℝ} (hM : 1 ≤ M) (hα : ‖α‖ * 2 * r ≤ M)
    (hq : ∀ y, ‖q₀ y‖ ≤ M) (hB : ‖α‖^2 * B ≤ M^2) :
    dist (readCenter A P read) (A.read step 1) ≤
      √D + 32 * √(1 + log M + width Y * ε) := by
  refine (h.step_bound A P hM hα).trans (add_le_add le_rfl (root_relax (by norm_num) ?_))
  have : 32 / M ^ 2 * (2 * (meanSq q₀ + ‖α‖ ^ 2 * B) + M ^ 2) ≤ 160 := by
    field_simp
    linarith [meanSq_le hq]
  linarith [log_nonneg hM, mul_nonneg (width_nonneg Y) (exit_error_nonneg P)]

theorem LatticeCode.dist_le (h : LatticeCode τ x α i read step q₀ D)
    (A : StateSpace) (P : SimultaneousExit X τ r x B ε)
    (hα : ‖α‖ * 2 * r ≤ 1) (hq : ∀ y, ‖q₀ y‖ ≤ 9) :
    dist (readCenter A P read) (A.read step 1) ≤
      √D + 160 * √(1 + ‖α‖^2 * B + width Y * ε) := by
  refine (h.step_bound A P le_rfl hα).trans (add_le_add le_rfl (root_relax (by norm_num) ?_))
  rw [log_one]
  linarith [meanSq_le hq, (scaledPerturbation P α i).nonneg,
    mul_nonneg (width_nonneg Y) (exit_error_nonneg P)]

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Extremal
section

/-!
# Extremal signed phase tests

`extremalLow` approximately minimizes the maximum of the phase cost and
the excess length. The state `spark` adds an integer band at higher digits.
`DigitPhase.Facts` gives uniform bounds for elliptic comparison.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval Alphabet

open DigitPhase

namespace MatrixAction

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)

/-- Score for low-cost activation. -/
def tariff (s : Bool) {lo : ℕ} (x : A (Line lo)) : ℝ :=
  max (T.pay x (color s)) (A.length x - Real.log k)

/-- Any near-minimizer (existence and bounds in the proof). -/
def extremalLow (s : Bool) (lo : ℕ) : A (Line lo) := by
  classical
  exact if h : ∃ x : A (Line lo), Caps 0 1 x ∧ ∀ y : A (Line lo), Caps 0 1 y →
      T.tariff s x ≤ T.tariff s y + 1 then h.choose else A.anchor _ 0

def spark (s : Bool) (lo hi : ℕ) {n : ℕ} (h : n = lo + hi) : A (Line n) :=
  run (Line.chart lo hi h).symm ((Wiring.pack (T.extremalLow s lo) (A.anchor _ 1)))

end MatrixAction

namespace DigitPhase

/-- Phase query in elliptic coordinates. -/
def tone {n : ℕ} (lo : ℕ) (τ : ℂ) (y : Line n) : ℂ :=
  ((Line.cut 0 lo y).1.frac : ℂ) + τ * ((Line.cut 0 lo y).2.frac : ℂ)

theorem tone_twist {n : ℕ} (lo : ℕ) (s : Bool) (y : Line n) :
    tone lo (twist s Complex.I) y = color s (Line.cut 0 lo y) :=
  (color_eq ..).symm

def step (A : StateSpace) (lo hi : ℕ) {n : ℕ} (h : n = lo + hi) : A (Line n) :=
  run (Line.chart lo hi h).symm ((Wiring.pack (A.anchor _ 0) (A.anchor _ 1)))

structure ExtremalBounds {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀) (s : Bool)
    (lo hi : ℕ) {n : ℕ} (h : n = lo + hi) (B : ℝ) (x : A (Line n)) : Prop where
  lower : Lower 0 x
  pay : T.pay x (tone lo (twist s Complex.I)) ≤ B
  dist_sq : dist x (step A lo hi h) ^ 2 ≤ Real.log k + B

/-- Assembly node. -/
class Facts : Prop where
  spark_ok (C₀ : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {A k} (T : MatrixAction A k C₀) s lo hi {n} (h : n = lo + hi),
      ExtremalBounds T s lo hi h B (T.spark s lo hi h)
  dist_step_gain {A k C₀} (T : MatrixAction A k C₀) (lo hi : ℕ) {n} (h : n = lo + hi)
      (hk : k ≤ 2^lo) {τ : ℂ} (hτ : ‖τ‖ ≤ 4)
      {x : A (Line n)} (hx : Lower 0 x) :
    √(Real.log k) ≤ dist x (step A lo hi h) + 64 * (1 + T.pay x (tone lo τ))
  pair_gain {A k C₀} (T : MatrixAction A k C₀) (lo hi : ℕ) {n} (h : n = lo + hi)
      (hk : k ≤ 2^lo) {τ τ' : ℂ} (hτ : ‖τ‖ ≤ 4) (hτ' : ‖τ'‖ ≤ 4)
      {x : A (Line n × Line n)} (hx : Lower 0 x) :
    √(2 * Real.log k) ≤ dist x ((Wiring.pack (step A lo hi h) (step A lo hi h))) +
      128 * (1 + T.pay x (fun y => tone lo τ y.1) + T.pay x (fun y => tone lo τ' y.2))

end DigitPhase
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.Attainment
section

/-!
# Simultaneous phase and length bounds

One state controls the phase cost, length and squared distance from the
origin. Its finite tensor powers also control phases approximated by a
weighted sum of the original phases and a separated correction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open StateSpace Circuit

def PhaseAttainment : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧
  ∀ {A : StateSpace} {k : ℝ} (T : MatrixAction A k C)
    {X : Type} [Alphabet X] (p : X → ℂ),
    (∀ i, ‖p i‖ ≤ 8) →
    ∃ x : A X, Lower 0 x ∧
      dist x (A.anchor X 0) ^ 2 ≤ Real.log k + K ∧
      A.length x ≤ Real.log k + K ∧
      T.pay x p ≤ K ∧
      ∀ {ι : Type} [Fintype ι] (a : ι → ℂ), (∑ i, ‖a i‖ ^ 2) ≤ 1 →
        ∀ q : (ι → X) → ℂ, (∀ y, ‖q y‖ ≤ 8) →
        ∀ d : (ι → X) → ℂ, (∀ y z, d y ≠ d z → 1/2 ≤ dist (d y) (d z)) →
          (∀ y, ‖q y - (∑ i, a i * p (y i)) - d y‖ ≤ Real.exp (-4*k)) →
          T.pay (packPi (fun _ : ι => x)) q ≤ K

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.DyadicShift
section

/-!
# Digit tick
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval Alphabet

namespace MatrixAction

open DigitPhase ComplexGL

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

variable {n : ℕ}

/-- At the Fourier tick the cost is exactly shear displacement. -/
theorem bill_tick {x : A (Bits n)} (hx : Lower 0 x) :
    T.bill x 1 (digitPhase n (tick n)) = displacement id x (A.anchor _ 1) := by
  let g (a : Bits n) := perm (Equiv.addRight a)
  obtain ⟨U,hU,e⟩ := digitPhase_tick n
  rw [funext e]
  rw [T.bill_const_conj x 1 (fun a => (g a).kronecker (1 : ComplexGL (Fin 2))) hU,
    T.bill_left _ _ _ g]
  refine (T.bill_mask x id zero_le_one (hx (fun a => (Equiv.subRight a).symm))).trans ?_
  rw [displacement, ← dist_run (shear id)]
  have h (w : A (Bits n × Bits n)) :
        run (shear id) (run (shear id).symm w) = w := run_inv' _ _
  rw [h, dist_comm]

private theorem defect_lip [StateSpace.Facts] [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    defect f x y ≤ √(width Y) * displacement f x y := by
  have h := (lipschitz_entropy Prod.snd).dist_le_mul (run (shear f) ((Wiring.pack x y))) ((Wiring.pack x y))
  have e : entropy ((Wiring.pack x y)) Prod.snd = - A.length y :=
    (entropy_pack_right x y id).trans (entropy_id _)
  simp only [Real.dist_eq, entropy_run, e, shannon_snd, sub_neg_eq_add] at h
  exact (le_abs_self _).trans h

theorem tick_length [StateSpace.Facts] {x : A (Bits n)} (hx : Lower 0 x)
    {b : ℝ} (hb : T.bill x 1 (digitPhase n (tick n)) ≤ b) :
    width (Bits n) ≤ A.length x + √(width (Bits n)) * b := by
  rw [T.bill_tick hx] at hb
  let y := A.anchor (Bits n) 1
  have h : D y x ≤ √(width (Bits n)) * b :=
    (defect_lip id x y).trans (by gcongr)
  have hn : 0 ≤ D x y := defect_nonneg ..
  have hy : A.length y = width (Bits n) := by simp [y]
  linarith [D_sub y x]

include T in
/-- The digitPhase can use a fixed frequency list. -/
theorem digitPhase_eq (z : ℂ) :
    digitPhase n z = ticket k (fun a => (a.frac : ℂ)) (fun a =>
      ((2^n : ℂ)^2 / k * z) * (a.frac : ℂ)) := by
  funext a
  simp only [digitPhase, ticket]
  congr 1
  funext i
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one T.one_le_k).ne'
  simp only [digitPulse, pairFreq, Bits.frac]
  split <;> push_cast <;> field_simp

theorem digitPhase_price (x : A (Bits n)) (z : ℂ) :
    T.bill x 1 (digitPhase n z) ≤
      T.pay x (((2^n : ℂ)^2 / k * z) • fun a => (a.frac : ℂ)) := by
  rw [T.digitPhase_eq]
  exact T.fee_le_pay x _ fun i => by
    rw [Complex.norm_real, Real.norm_of_nonneg i.frac_nonneg]
    exact i.frac_lt_one.le

/-- Direct detection when the digit is short enough. -/
theorem direct_length [StateSpace.Facts] (h : 8 * (2 : ℝ)^n ≤ k)
    {x : A (Bits n)} (hx : Lower 0 x) :
    width (Bits n) ≤ A.length x + √(width (Bits n)) * T.pay x (fun a => (a.frac : ℂ)) := by
  refine T.tick_length hx ((T.digitPhase_price ..).trans (T.pay_unit x _ ?_))
  have hk : 0 < k := zero_lt_one.trans_le T.one_le_k
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le,
    norm_pow, norm_pow, Complex.norm_ofNat]
  calc
    _ ≤ _ * (8 / 2^n) := mul_le_mul_of_nonneg_left (norm_tick n) (by positivity)
    _ ≤ 1 := by field_simp; linarith

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Boundary
section

/-!
# Boundary principle for query price
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval NNReal Alphabet

namespace MatrixAction

open Metric MeasureTheory

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

theorem pay_rim {p : ℂ → A X} (hp : WHolo p (closedBall 0 1))
    (hs : ∀ (z : Circle) (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q],
      Soft (Q := Q × Fin 2) (T.bill (p z) 1))
    {f : ℂ → X → ℂ}
    (hc : ∀ a, ContinuousOn (fun z => f z a) (closedBall 0 1))
    (hd : ∀ a, DifferentiableOn ℂ (fun z => f z a) (ball 0 1))
    {z : ℂ} (hz : z ∈ closedBall 0 1) :
    ∃ t : Circle, T.pay (p z) (f z) ≤ T.pay (p t) (f t) + 1 := by
  rcases disk_cases hz with h | ⟨t,rfl⟩
  swap; · exact ⟨t,le_add_of_nonneg_right zero_le_one⟩
  by_contra! low
  apply not_le_of_gt (sub_one_lt (T.pay (p z) (f z)))
  refine T.pay_le ?_
  intro Q _ _ _ w hw
  have h₁ := (discMove.analytic h).continuousOn
  have h₂ := (discMove.analytic h).differentiableOn.mono ball_subset_closedBall
  have h₃ := discMove.maps_closedBall h
  let u : C(Circle, A X) := ⟨fun t => p (discMove z t),
    (hp.continuousOn.comp h₁ h₃).comp_continuous continuous_subtype_val
      (fun t => sphere_subset_closedBall t.property)⟩
  obtain ⟨hcont,hfee⟩ := T.fee_holo 1 w u (fun t => hs (discMove.circle z h t) Q)
    (fun t => f (discMove z t)) (fun a => (hc a).comp h₁ h₃)
    (fun a => (hd a).comp h₂ (discMove.maps_ball h))
  rw [hp.center _ ⟨h₁,h₂⟩ h₃ u (fun _ => rfl), discMove.at_zero] at hfee
  refine hfee.trans ?_
  set B := T.pay (p z) (f z) - 1
  have hw' := fun t : Circle => (T.fee_le_pay _ _ hw).trans
    (show _ ≤ B from le_sub_iff_add_le.mpr (low (discMove.circle z h t)).le)
  exact (integral_mono (loop_integrable hcont) (integrable_const B) hw').trans_eq (by simp)

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Grading
section

/-!
# Displacement of graded components

Also the specialization of Switchable to states with a lower cap.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

variable {A : StateSpace}

lemma StateSpace.Lower.switchable {X : Type} {x : A X} {t : ℝ} (hx : StateSpace.Lower t x) :
    MatrixAction.Switchable x t id := fun _ _ => hx _

namespace MatrixAction

open Circuit CAT StateSpace Filter
open scoped NNReal Topology

local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))

variable {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y] {Z : Type} [Alphabet Z]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
  [StateSpace.SplitLaw]

lemma bill_splitK_le (x : A (X × Y)) (t : ℝ) (g : Y → ComplexGL Q) :
    T.bill (splitK x) t g ≤ T.bill x t (fun a => g a.2) := by
  let c y := T.bill y t (fun a : X × Y => g a.2)
  suffices c (splitState x) ≤ c x by
    rw [← T.bill_spectator' (splitQ x)]
    exact this
  refine split_preserves (s := {y | c y ≤ c x}) ?_ ?_ ?_ (x := x) (le_refl (c x))
  · exact isClosed_le (T.bill_lipschitz t _).continuous continuous_const
  · rintro y hy z hz s
    change c y ≤ _ at hy
    change c z ≤ _ at hz
    refine (T.bill_chord ..).trans (?_ : (1-s)*c y+s*c z ≤ c x)
    exact (add_le_add
      (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr s.2.2))
      (mul_le_mul_of_nonneg_left hz s.2.1)).trans_eq (by ring)
  · intro n y hy
    exact (T.bill_flipPair n y t g).le.trans hy

lemma bill_splitQ_le (x : A (X × Y)) (t : ℝ) (g : X → ComplexGL Q) :
    T.bill (splitQ x) t g ≤ T.bill x t (fun a => g a.1) := by
  have h := T.bill_splitK_le (run (Equiv.prodComm ..) x) t g
  rw [← T.bill_spectator' (splitQ (run (Equiv.prodComm ..) x)), ← splitState,
    split_swap, bill_run, bill_run] at h
  rw [← T.bill_spectator (splitQ x) (splitK x)]
  exact h

lemma fee_splitK_le (x : A (X × Y)) (t : ℝ) (w : Q → ℂ) (z : Y → ℂ) :
    T.fee (splitK x) t w z ≤ T.fee x t w (fun a => z a.2) :=
  T.bill_splitK_le x t (ticket k w z)

lemma fee_splitQ_le (x : A (X × Y)) (t : ℝ) (w : Q → ℂ) (z : X → ℂ) :
    T.fee (splitQ x) t w z ≤ T.fee x t w (fun a => z a.1) :=
  T.bill_splitQ_le x t (ticket k w z)

variable [StateSpace.GradeLaw]

lemma fee_gradeKernel_le (e : X ≃ Y × Z) (x : A X) (t : ℝ) (w : Q → ℂ) (z : Z → ℂ) :
    T.fee (gradeKernel e x) t w z ≤ T.fee x t w (fun a => z (e a).2) := by
  rw [← T.fee_spectator' (gradeQuotient e x), ← grade_pack]
  refine le_of_tendsto ((T.fee_lipschitz t w _).continuous.continuousAt.tendsto.comp
    (tendsto_grade (run e x))) (Eventually.of_forall fun s => ?_)
  rw [Function.comp_apply, gradeStep, fee_spectator']
  exact (T.fee_splitK_le ..).trans ((T.fee_flow (run e x) t Prod.fst s w _).trans_eq (T.fee_run ..))

lemma fee_gradeQuotient_le (e : X ≃ Y × Z) (x : A X) (t : ℝ) (w : Q → ℂ) (z : Y → ℂ) :
    T.fee (gradeQuotient e x) t w z ≤ T.fee x t w (fun a => z (e a).1) := by
  rw [← T.fee_spectator (gradeQuotient e x) (gradeKernel e x), ← grade_pack]
  refine le_of_tendsto ((T.fee_lipschitz t w _).continuous.continuousAt.tendsto.comp
    (tendsto_grade (run e x))) (Eventually.of_forall fun s => ?_)
  rw [Function.comp_apply, gradeStep, fee_spectator]
  conv_lhs =>
    rw [show t = t+s+(-(s:ℝ)) by ring, fee_shift]
  exact (T.fee_splitQ_le ..).trans ((T.fee_flow_add (run e x) t Prod.fst s w
    (Refines.of_comp (g := z))).trans_eq (T.fee_run ..))

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.CenterBound
section

/-!
# Phase estimate at the center of lattice readings

The conclusion bounds both the displacement from the comparison state
and the cost of a nearby phase vector.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open Real EllipticTwist DiskExit StateSpace
open scoped UpperHalfPlane

def CenterEstimate : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧
  ∀ {A : StateSpace} {k : ℝ} (T : MatrixAction A k C)
    {X Y S L : Type} [Alphabet Y] {τ : ℍ} {x : X → ℂ}
    {α : ℂ} {i : Y → X} {read : (X → IntRow) → Y → S} {step : Y → L}
    {q₀ : Y → ℂ} {D : ℝ},
    LatticeCode τ x α i read step q₀ D →
    ∀ {r B ε : ℝ} (P : SimultaneousExit X τ r x B ε),
    ‖α‖ * 2 * r ≤ exp (-4*k) →
    ∀ q : Y → ℂ, (∀ y, ‖q y‖ ≤ 8) → (∀ y, ‖q y - q₀ y‖ ≤ exp (-4*k)) →
    Lower 0 (readCenter A P read) ∧
    dist (readCenter A P read) (A.read step 1) ≤
      √D + K * √(1 + ‖α‖^2 * B + width Y * ε) ∧
    T.pay (readCenter A P read) q ≤ K * √(1 + ‖α‖^2 * B + width Y * ε)

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.LowerBound
section

/-!
# Lower bound in the phase query test

We restrict along an axis and then to a leading digit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval Alphabet

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q K : Type} [Alphabet Q] [Alphabet K]

/-- Peel: phase price doesn't increase when passing to a quotient or kernel
grading (with matched drift term in the latter case). -/
structure Peel : Prop where
  q {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
      (e : X ≃ Q × K) (x : A X) (z : Q → ℂ) :
    T.pay (gradeQuotient e x) z ≤ T.pay x (fun a => z (e a).1)
  k {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
      (e : X ≃ Q × K) {x : A X} (hx : Lower 0 x)
      (z : K → ℂ) (w : Q → ℂ) {c : ℝ} (hw : ∀ b, ‖w b‖ ≤ c) :
    T.pay (gradeKernel e x) z ≤ T.pay x (fun a => z (e a).2 + w (e a).1) + 2*c

variable {T}

theorem Peel.k_only (p : T.Peel) (e : X ≃ Q × K) {x : A X} (hx : Lower 0 x)
    (z : K → ℂ) :
    T.pay (gradeKernel e x) z ≤ T.pay x (fun a => z (e a).2) := by
  simpa using p.k e hx z (fun _ => 0) (c := 0) (by simp)

variable [StateSpace.Facts]

/-- Lower-bound witness on a less wide register. -/
structure Slice (T : MatrixAction A k C₀) (x : A X) (z : X → ℂ) (y : A Y) (w : Y → ℂ)
    (c : ℝ) : Prop where
  lower : Lower 0 y
  pay_le : T.pay y w ≤ T.pay x z + c
  length_le : A.length y ≤ A.length x
  dist_le : dist y (A.anchor _ 0) ≤ dist x (A.anchor _ 0)

theorem Peel.slice (p : T.Peel) (e : X ≃ Q × K) {x : A X} (hx : Lower 0 x)
    (z : X → ℂ) (v : K → ℂ) (w : Q → ℂ) {c : ℝ} (hw : ∀ b, ‖w b‖ ≤ c)
    (hz : ∀ a b, z (e.symm (a,b)) = v b + w a) :
    T.Slice x z (gradeKernel e x) v (2*c) := by
  refine ⟨hx.gradeKernel _, ?_, ?_, ?_⟩
  · rw [show z = fun a => v (e a).2 + w (e a).1 from funext fun a => by simpa using hz (e a).1 (e a).2]
    exact p.k e hx v w hw
  · rw [← grade_length e x]
    exact le_add_of_nonneg_left (by simpa using Lower.le_length (hx.gradeQuotient e))
  · simpa only [gradeKernel_anchor] using dist_gradeKernel e x (A.anchor _ 0)

variable {n m : ℕ}

/-- Read out a leading digit by grading. Also used in small-shear testing. -/
theorem Peel.slice_digit (p : T.Peel) (hm : m ≤ n)
    {x : A (Bits n)} (hx : Lower 0 x) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ∃ y : A (Bits m), T.Slice x (fun a => t * a.frac) y (fun a => t * a.frac) 2 := by
  rw [show (2:ℝ) = 2*1 by simp]
  refine ⟨_, p.slice (Bits.chart (n-m) m (Nat.sub_add_cancel hm).symm)
    hx _ _ (fun b => t * ((b.frac:ℂ) / 2^m)) ?_ ?_⟩
  · intro b
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg b.frac_nonneg, norm_pow,
      Complex.norm_ofNat]
    exact (mul_le_of_le_one_left (div_nonneg b.frac_nonneg (by positivity)) ht).trans
      ((div_le_one (by positivity)).mpr (b.frac_lt_one.le.trans (one_le_pow₀ (by norm_num))))
  · intro a b
    rw [Bits.chart_symm_frac]
    push_cast; ring

theorem Peel.slice_axis (p : T.Peel) {x : A (Line n)} (hx : Lower 0 x)
    {t τ : ℂ} (ht : ‖t‖ ≤ 1) (hτ : ‖τ‖ ≤ 4) :
    ∃ y : A (Bits n),
      T.Slice x (fun a => t * (a.1.frac + τ * a.2.frac)) y (fun a => t * a.frac) 8 := by
  rw [show (8:ℝ) = 2*4 by norm_num]
  refine ⟨_, p.slice (Equiv.prodComm ..) hx _ _ (fun b => t * τ * b.frac) ?_ ?_⟩
  · intro b
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg b.frac_nonneg]
    calc
      ‖t‖ * ‖τ‖ * b.frac ≤ 1 * 4 * 1 := by
        have := b.frac_nonneg; have := b.frac_lt_one.le; gcongr
      _ = 4 := by norm_num
  · intro a b; simp [mul_add, mul_assoc]

/-- Read the lower bound on a digit. -/
structure Gain (x : A X) (r c : ℝ) : Prop where
  length : r ≤ A.length x + 10 + √r * c
  dist_le : √r ≤ dist x (A.anchor _ 0) + c + 4

omit [StateSpace.Facts] in
theorem Gain.mono {x : A X} {r c c' : ℝ} (g : Gain x r c) (h : c ≤ c') :
    Gain x r c' :=
  ⟨g.length.trans (by gcongr), g.dist_le.trans (by gcongr)⟩

omit [StateSpace.Facts] in
theorem Slice.pull {x : A X} {z : X → ℂ} {y : A Y} {w : Y → ℂ} {r c b : ℝ}
    (s : T.Slice x z y w c) (g : Gain y r (T.pay y w + b)) :
    Gain x r (T.pay x z + (c+b)) := by
  have h : Gain x r (T.pay y w + b) :=
    ⟨g.length.trans (by gcongr; exact s.length_le),
      g.dist_le.trans (by gcongr; exact s.dist_le)⟩
  exact h.mono (by rw [← add_assoc]; gcongr; exact s.pay_le)

omit [StateSpace.Facts] in
theorem gain_of_digit (x : A X) {r c : ℝ}
    (hr : width X ≤ r) (he : r ≤ width X + 10) (hc : 0 ≤ c)
    (hl : width X ≤ A.length x + √(width X) * c) :
    Gain x r c := by
  constructor
  · calc
      r ≤ _ := he
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr) hc]
  · have hw := width_nonneg X
    have hl' : A.length x ≤ √(width X) * dist x (A.anchor X 0) := by
      have h := (A.lipschitz_length X).dist_le_mul x (A.anchor X 0)
      rw [Real.dist_eq, length_anchor, zero_mul, sub_zero] at h
      exact (le_abs_self _).trans h
    have hx : √(width X) ≤ dist x (A.anchor X 0) + c := by
      rcases hw.eq_or_lt with h|h
      · rw [← h, Real.sqrt_zero]; positivity
      · apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr h)
        rw [mul_add, Real.mul_self_sqrt hw]
        exact hl.trans (by gcongr)
    refine (Real.sqrt_le_iff.mpr ⟨show 0 ≤ √(width X)+4 by positivity, ?_⟩).trans (by gcongr)
    nlinarith [Real.sq_sqrt hw, Real.sqrt_nonneg (width X)]

theorem Peel.bits_gain (p : T.Peel) (hn : slots (Real.log k) ≤ n)
    {x : A (Bits n)} (hx : Lower 0 x) :
    Gain x (Real.log k) (T.pay x (fun a => (a.frac : ℂ)) + 2) := by
  by_cases hk : 8 ≤ k
  · let m := slots (Real.log (k/8))
    have hr : 0 ≤ Real.log (k/8) := Real.log_nonneg (by linarith)
    have hr' : Real.log (k/8) ≤ Real.log k :=
      Real.log_le_log (by linarith) (by linarith)
    obtain ⟨y,s⟩ := p.slice_digit ((slots_mono hr').trans hn) hx
      (show ‖(1:ℂ)‖ ≤ 1 by simp)
    simp only [one_mul] at s
    rw [← add_zero (2:ℝ)]
    apply s.pull
    rw [add_zero]
    apply gain_of_digit _ ((width_slots_le hr).trans hr') _ (T.pay_nonneg ..)
    · exact T.direct_length (by
        have h := mesh_le hr
        rw [Real.exp_log (by linarith)] at h
        linarith) s.lower
    · have h := slots_residue (Real.log (k/8))
      linarith [Real.log_div (show k ≠ 0 by linarith) (show (8:ℝ) ≠ 0 by norm_num),
        Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]
  · have hl : 0 ≤ A.length x := by simpa using Lower.le_length hx
    have hr := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le T.one_le_k)
    apply Gain.mono (c := 0)
    · constructor
      · linarith
      · rw [Real.sqrt_le_iff]; constructor
        · positivity
        · nlinarith [dist_nonneg (x := x) (y := A.anchor _ 0)]
    · exact add_nonneg (T.pay_nonneg ..) (by norm_num)

theorem Peel.line_gain (p : T.Peel) (hn : slots (Real.log k) ≤ n)
    {τ : ℂ} (hτ : ‖τ‖ ≤ 4)
    {x : A (Line n)} (hx : Lower 0 x) :
    Gain x (Real.log k) (T.pay x (fun a => a.1.frac + τ * a.2.frac) + 10) := by
  obtain ⟨y,s⟩ := p.slice_axis hx (show ‖(1:ℂ)‖ ≤ 1 by simp) hτ
  simp only [one_mul] at s
  rw [show (10:ℝ)=8+2 by norm_num]
  exact s.pull (p.bits_gain hn s.lower)

theorem Peel.color_gain (p : T.Peel) (hn : slots (Real.log k) ≤ n)
    (s : Bool) {x : A (Line n)} (hx : Lower 0 x) :
    Gain x (Real.log k) (T.pay x (color s) + 10) := by
  rw [funext (color_eq s)]
  exact p.line_gain hn (by rw [norm_twist, Complex.norm_I]; norm_num) hx

omit [StateSpace.Facts] in
theorem tone_chart (lo hi : ℕ) (h : n = lo + hi) (τ : ℂ) (a : Line n) :
    tone lo τ a = ((Line.chart lo hi h a).1.1.frac : ℂ) + τ * (Line.chart lo hi h a).1.2.frac := by
  have e : Line.cut 0 lo a = (Line.chart lo hi h a).1 := by
    unfold Line.cut
    rw [Bits.cut_zero_eq_low (by omega), Bits.cut_zero_eq_low (by omega)]
    rfl
  rw [tone, e]

theorem Peel.one (p : T.Peel) (lo hi : ℕ) {n} (h : n = lo + hi)
    (hk : k ≤ 2^lo) {τ : ℂ} (hτ : ‖τ‖ ≤ 4)
    {x : A (Line n)} (hx : Lower 0 x) :
    √(Real.log k) ≤ dist x (step A lo hi h) + 64 * (1 + T.pay x (tone lo τ)) := by
  let e := Line.chart lo hi h
  let v (a : Line lo) : ℂ := a.1.frac + τ * a.2.frac
  have hp : T.pay (gradeQuotient e x) v ≤ T.pay x (tone lo τ) := by
    rw [funext (tone_chart lo hi h τ)]
    exact p.q ..
  have hd := dist_gradeQuotient e x (step A lo hi h)
  rw [show gradeQuotient e (step A lo hi h) = A.anchor _ 0 from gradeQuotient_pack ..] at hd
  have hk' := slots_le (zero_lt_one.trans_le T.one_le_k) hk
  have hg : Gain (gradeQuotient e x) (Real.log k) (T.pay (gradeQuotient e x) v + 10) :=
    p.line_gain hk' hτ (hx.gradeQuotient e)
  linarith [hg.dist_le, T.pay_nonneg x (tone lo τ)]

omit [StateSpace.Facts] in
private theorem pair_scalar {r d a b e f : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha : √r ≤ a + 64 * (1 + e))
    (hb : √r ≤ b + 64 * (1 + f)) (h : a^2+b^2 ≤ d^2) :
    √(2*r) ≤ d + 128 * (1+e+f) := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hs : (1:ℝ) ≤ √2 := by norm_num
  have hd' : a+b ≤ √2 * d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [sq_nonneg (a-b)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < √2 by positivity)
  rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith [le_mul_of_one_le_left (show 0 ≤ 128*(1+e+f) by positivity) hs]

theorem Peel.two (p : T.Peel) (lo hi : ℕ) {n} (h : n = lo + hi)
    (hk : k ≤ 2^lo) {τ τ' : ℂ} (hτ : ‖τ‖ ≤ 4) (hτ' : ‖τ'‖ ≤ 4)
    {x : A (Line n × Line n)} (hx : Lower 0 x) :
    √(2 * Real.log k) ≤ dist x ((Wiring.pack (step A lo hi h) (step A lo hi h))) +
      128 * (1 + T.pay x (fun y => tone lo τ y.1) + T.pay x (fun y => tone lo τ' y.2)) := by
  let e := Equiv.refl (Line n × Line n)
  have h₁ := p.one lo hi h hk hτ (hx.gradeQuotient e)
  have h₂ := p.one lo hi h hk hτ' (hx.gradeKernel e)
  have hd := dist_grade e x (run e.symm ((Wiring.pack (step A lo hi h) (step A lo hi h))))
  rw [gradeQuotient_pack, gradeKernel_pack,
    show ∀ y : A (Line n × Line n), run e.symm y = y from fun y => run_id y] at hd
  refine pair_scalar dist_nonneg (T.pay_nonneg ..) (T.pay_nonneg ..)
    (h₁.trans ?_) (h₂.trans ?_) hd
  · gcongr; exact p.q ..
  · gcongr; exact p.k_only e hx _

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Variation
section

/-!
# Detecting exponential-scale variation by the tick
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval Alphabet

namespace MatrixAction

open DigitPhase Filter

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

variable {n : ℕ}

private theorem digitPhase_psh (x : A (Bits n))
    (h : Soft (Q := Bits n × Fin 2) (T.bill x 1)) :
    Subharmonic (fun z => T.bill x 1 (digitPhase n z)) Set.univ := by
  simp_rw [T.digitPhase_eq]
  let w (a : Bits n) : ℂ := a.frac
  let f (z : ℂ) (a : Bits n) := (2 ^ n)^2 / k * z * w a
  change Subharmonic (fun z => T.fee x 1 w (f z)) _
  exact {
    continuousOn := T.fee_continuousOn x 1 w h (by intro; unfold f; fun_prop)
    local_le z _ := Eventually.of_forall fun r => by
      rw [avg_eq_integral]
      simpa using (T.fee_holo 1 w (.const _ x) (fun _ => h) (fun u => f (z + r * u))
        (by intro; unfold f; fun_prop) (by intro; unfold f; fun_prop)).2 }

/-- The digit-length estimate still works with an exponentially attenuated query.
We use `t/2` as radius in the cylinder estimate. -/
theorem dawn_length [StateSpace.Facts] {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hk : (2 ^ n)^2 ≤ k)
    {x : A (Bits n)} (hx : Lower 0 x)
    (h : Soft (Q := Bits n × Fin 2) (T.bill x 1)) :
    width (Bits n) ≤ A.length x + √(width (Bits n)) *
      (T.pay x ((t:ℂ) • fun a => (a.frac : ℂ)) + 8 * ((2 ^ n)^2 / k) * (3 - Real.log t)) := by
  apply T.tick_length hx
  have hk' : 0 < k := zero_lt_one.trans_le T.one_le_k
  have hn : 0 < ((2^n)^2 / k) := by positivity
  let d (a : Bits n) : ℂ := a.frac
  have hc : ‖(2^n : ℂ)^2 / k‖ = (2^n)^2 / k := by
    simp [abs_of_pos hk']
  refine (corona (T.digitPhase_psh x h) ?_ (b := 2 * ((2^n)^2 / k)) (by positivity) ?_
    (D := T.pay x ((t:ℂ) • d)) (half_pos ht) (by gcongr) ?_ _ (re_tick n)).trans ?_
  · intro _ _ e; rw [digitPhase_congr n e]
  · let y := A.anchor (Bits n) 1
    refine ⟨2 * dist x y, fun z => (T.bill_dist x y ..).trans ?_⟩
    rw [add_comm, mul_assoc 2]
    apply add_le_add le_rfl
    refine (T.digitPhase_price ..).trans (T.pay_anchor_le fun a => ?_)
    rw [Pi.smul_apply, norm_smul, norm_mul, hc, Complex.norm_real,
      Real.norm_of_nonneg a.frac_nonneg]
    exact mul_le_of_le_one_right (by positivity) a.frac_lt_one.le
  · intro z hz
    refine (T.digitPhase_price ..).trans ?_
    have ht'' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [← div_mul_cancel₀ ((2^n)^2 / k * z) ht'', mul_smul]
    apply T.pay_unit
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_mul, hc]
    exact (div_le_one ht).mpr ((mul_le_of_le_one_left (norm_nonneg z)
      ((div_le_one hk').mpr hk)).trans (by linarith))
  · rw [Real.log_div ht.ne' (by norm_num), ← mul_assoc 4 2,
      show (4 : ℝ) * 2 = 8 by norm_num]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]) (by positivity))

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.Bounds
section

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.Analysis.FiniteMean

open CAT StateSpace Circuit Real
open scoped Alphabet

variable {A : StateSpace} {X S : Type} [Alphabet X] {C k : ℝ}

/-- Required small-fee estimate and regularity, at one layer. -/
structure SmallPhaseBound (T : MatrixAction A k C) (F : ℝ) : Prop where
  fine {X : Type} [Alphabet X] {x : A X} (hx : Lower 0 x)
    (q : X → ℂ) (hq : ∀ i, ‖q i‖ ≤ phaseRadius k) : T.pay x q ≤ F
  soft {X Q : Type} [Alphabet X] [Alphabet Q] [Fintype Q] [DecidableEq Q]
    {x : A X} (hx : Lower 0 x) : MatrixAction.Soft (Q := Q) (T.bill x 1)

def UniformPhaseBound : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ F : ℝ, ∀ {A : StateSpace} {k : ℝ} (T : MatrixAction A k C), SmallPhaseBound T F

variable {T : MatrixAction A k C} {F : ℝ}

/-- W comparison in mean square for a query continued by a perturbation. -/
theorem SmallPhaseBound.phaseCost_center_le (aid : SmallPhaseBound T F) (u : C(Circle, A X)) (q : X → ℂ)
    (hu : ∀ z, Lower 0 (u z)) {B B' : ℝ} (v : DiskPerturbation X B)
    {f : Circle → ℝ} (h : CircleIntegralBound f B')
    (hle : ∀ z : Circle, T.pay (u z) (fun i => q i + v.d z i) ^ 2 ≤ f z) :
    T.pay (wCenter u) q ^ 2 ≤ B' := by
  let p z i := q i + v.d z i
  have hol (i) : AnalyticOnNhd ℂ (fun z => p z i) (Metric.closedBall 0 1) :=
    analyticOnNhd_const.add (v.hol i)
  have bn : 0 ≤ B' := (MeasureTheory.integral_nonneg
    (fun z => (sq_nonneg _).trans (hle z))).trans h.le
  apply (le_sqrt (T.pay_nonneg ..) bn).mp
  refine T.pay_le ?_
  intro Q _ _ _ w hw
  obtain ⟨ct, le⟩ := T.fee_holo 1 w u (fun z => aid.soft (hu z)) p
    (fun i => (hol i).continuousOn)
    (fun i => (hol i).differentiableOn.mono Metric.ball_subset_closedBall)
  rw [show p 0 = q by ext i; simp [p, v.zero]] at le
  exact le_sqrt_of_sq_le (h.sq ct
    (fun z => (pow_le_pow_left₀ (T.fee_nonneg ..) (T.fee_le_pay _ _ hw) 2).trans (hle z))
    (T.fee_nonneg ..) le)

theorem convex_pay_sq (T : MatrixAction A k C) (q : X → ℂ) (B : ℝ) :
    Geoconvex {x : A X | T.pay x q ^ 2 ≤ B} := by
  intro a ha b hb t
  rw [Set.mem_ofPred] at ha hb ⊢
  have bn := (sq_nonneg _).trans ha
  apply (le_sqrt (T.pay_nonneg ..) bn).mp
  exact (T.pay_chord _ _ _ t).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ha) (sub_nonneg.mpr t.prop.2))
    (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le hb) t.prop.1)).trans_eq (by ring))

variable {s : X → S} {q d : X → ℂ}

/-- Drift cost at a resolving reading. -/
theorem pay_read_sq_le (T : MatrixAction A k C) (h : Refines s q) :
    T.pay (A.read s 1) q ^ 2 ≤ 2 * meanSq q := by
  let := Fintype.ofFinite X
  refine (le_sqrt (T.pay_nonneg ..) (mul_nonneg zero_le_two (meanSq_nonneg _))).mp (T.pay_le ?_)
  intro Q _ _ _ w hw
  rw [T.fee_read s zero_le_one w h 1, meanSq_eq]
  exact le_sqrt_of_sq_le (T.fee_anchor_sq 1 hw q)

private theorem three {a b c d : ℝ} (ha : 0 ≤ a) (h : a ≤ b + c + 2*d) :
    a^2 ≤ 3*b^2 + 3*c^2 + 12*d^2 := by
  nlinarith [sq_nonneg (b-c), sq_nonneg (b - 2*d), sq_nonneg (c - 2*d),
    pow_le_pow_left₀ ha h 2]

theorem pay_read_le (T : MatrixAction A k C) (s : X → S) (q : X → ℂ) :
    T.pay (A.read s 1) q ^ 2 ≤ 6 * meanSq q + 12 * width X := by
  have h := T.pay_dist (A.read s 1) (A.read id 1) q
  rw [dist_comm] at h
  refine (three (c := 0) (T.pay_nonneg ..) (by rwa [add_zero])).trans ?_
  rw [A.dist_read_of_refines .id zero_le_one, shannon_id]
  linarith [shannon_nonneg s, pay_read_sq_le T (q := q) .id]

def phaseCost (F : ℝ) : ℝ := 3*F^2 + 2000

theorem phaseCost_nonneg : 0 ≤ phaseCost F := by unfold phaseCost; positivity

omit [Alphabet X] in
lemma geoconvex_lower [StateSpace.ControlLaw] : Geoconvex {x : A X | Lower 0 x} :=
  fun _ a _ b => Lower.chord a b

section FiberSeparated

variable [StateSpace.ControlLaw]

/-- A separated approximation to `q` bounds its phase cost at the reading. -/
theorem SmallPhaseBound.phaseCost_le (aid : SmallPhaseBound T F) (h : FiberSeparated s d (1/2))
    (near : meanSq (fun i => q i - d i) ≤ 4 * phaseRadius k ^ 2) :
    T.pay (A.read s 1) q ^ 2 ≤ phaseCost F + 400 * meanSq q := by
  obtain ⟨_, t, p, r, r', hp, e⟩ :=
    h.resolve (phaseRadius_pos k) (phaseRadius_le_one T.one_le_k) near
  have f := aid.fine (lower_read A t zero_le_one) (q - p) hp
  have add : T.pay (A.read t 1) q ≤ F + T.pay (A.read t 1) p := by
    simpa using (T.pay_add (A.read t 1) (q - p) p).trans (add_le_add f le_rfl)
  have g := T.pay_dist (A.read s 1) (A.read t 1) q
  rw [dist_comm] at g
  refine (three (T.pay_nonneg ..) (g.trans (add_le_add add le_rfl))).trans ?_
  rw [A.dist_read_of_refines r zero_le_one]
  have : meanSq (fun i => q i - p i) ≤ 1 :=
    (meanSq_le hp).trans (pow_le_one₀ (phaseRadius_pos k).le (phaseRadius_le_one T.one_le_k))
  unfold phaseCost
  linarith [meanSq_cmp q p, pay_read_sq_le T r', meanSq_nonneg q]

theorem DiskDecodable.lower {x : A X} {p : X → ℂ} {B ρ} (h : DiskDecodable x s p B ρ) :
    Lower 0 x :=
  h.mem geoconvex_lower lower_wCenter (fun _ t _ => lower_read A t zero_le_one)

/-- A disk approximation and a separated correction bound the phase cost. -/
theorem DiskDecodable.phaseCost_le {x : A X} {p : X → ℂ} {B} (h : DiskDecodable x s p B (phaseRadius k ^ 2))
    (aid : SmallPhaseBound T F) (hd : FiberSeparated s d (1/2))
    (near : meanSq (fun i => q i - p i - d i) ≤ phaseRadius k ^ 2) :
    T.pay x q ^ 2 ≤ phaseCost F + 400 * (2 * (meanSq q + B)) := by
  obtain ⟨v, u, rfl, hu⟩ := h
  refine aid.phaseCost_center_le u q (fun z =>
    hu z _ geoconvex_lower (fun _ t _ _ _ _ => lower_read A t zero_le_one)) v
    ((CircleIntegralBound.const _).add ((v.add_integral_bound q).mul (by norm_num))) fun z =>
      hu z _ (convex_pay_sq T _ _) ?_
  intro _ t d' r r' m
  refine aid.phaseCost_le (d := fun i => d i + d' i) ?_ ?_
  · intro i j e
    simpa only [r' e, ne_eq, add_left_inj, dist_add_right] using hd i j (r e)
  · have eq (i : X) :
        q i + v.d z i - (d i + d' i) =
          (q i - p i - d i) + (p i + v.d z i - d' i) := by ring
    simp only [eq]
    exact (meanSq_add ..).trans (by linarith)

end FiberSeparated

/-! ## PhaseAttainment -/

/-- Arbitrary finite tensor of states with disk decoding. -/
theorem DiskDecodable.pi {ι : Type} [f : Fintype ι] {Y S : ι → Type} [∀ i, Alphabet (Y i)]
    {x : ∀ i, A (Y i)} {s : ∀ i, Y i → S i} {p : ∀ i, Y i → ℂ} {B ρ : ι → ℝ}
    (h : ∀ i, DiskDecodable (x i) (s i) (p i) (B i) (ρ i)) :
    DiskDecodable (packPi x) (fun y i => s i (y i)) (fun y => ∑ i, p i (y i)) (∑ i, B i) (∑ i, ρ i) := by
  induction ι, f using nary_induction with
  | empty =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [Subsingleton.elim (packPi x) (A.read _ 1)]
    exact .read A .const
  | peel ι i ih =>
    simp only [Fintype.sum_eq_add_sum_subtype_ne _ i]
    rw [packPi_splitAt x i]
    refine (((h i).prod (ih (fun j => h j))).reindex _).coarsen ?_
    exact fun _ _ e => (Equiv.piSplitAt i S).injective e

theorem PhaseAttainment.of_estimates [StateSpace.Facts] (ell : DiskExit.Elliptic) (small : UniformPhaseBound) :
    PhaseAttainment := by
  intro C c
  obtain ⟨B, b, hb⟩ := exists_diskDecodable ell
  obtain ⟨F, hf⟩ := small C c
  let K := phaseCost F + 800 * (64+B) + 1
  have tol : 0 ≤ phaseCost F := phaseCost_nonneg
  refine ⟨K, by unfold K; linarith, ?_⟩
  have ok (t m : ℝ) (h : t ^ 2 ≤ phaseCost F + 400 * (2 * (m + B))) (hm : m ≤ 8 ^ 2) :
      t ≤ K := by
    unfold K
    linarith [sq_nonneg (t - 1/2)]
  intro A k T X _ p hp
  let s (_ : X) := ()
  obtain ⟨x, hx, len⟩ := hb A T.one_le_k le_rfl s p
  simp only [one_pow, div_one] at hx
  simp [s] at len
  have l : A.length x ≤ log k + K := by
    unfold K
    linarith [meanSq_le hp]
  refine ⟨x, hx.lower, ?_, l, ?_, ?_⟩
  · have : A.anchor X 0 = A.read s 1 := by
      simpa [s] using A.dist_read_sq s le_rfl zero_le_one
    rw [this]
    exact hx.dist_sq.trans ((sub_le_self _ (shannon_nonneg s)).trans l)
  · refine ok _ _ (hx.phaseCost_le (hf T) (d := fun _ => 0) ?_ ?_) (meanSq_le hp)
    · exact fun _ _ _ h => (h rfl).elim
    · simp only [sub_self, meanSq_zero]
      exact sq_nonneg _
  · intro ι _ a ha q hq d hd near
    have mul {C : ℝ} (h : 0 ≤ C) : ∑ i, ‖a i‖ ^ 2 * C ≤ C := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left h ha
    have h := (DiskDecodable.pi (fun i => hx.scale (a i))).mono (mul b) (mul (sq_nonneg _))
    exact ok _ _ (h.phaseCost_le (hf T) (fun y z _ => hd y z) (meanSq_le near)) (meanSq_le hq)

/-! ## Phase bound for lattice codes -/

open EllipticTwist DiskExit
open scoped UpperHalfPlane

theorem LatticeCode.pay_sq [StateSpace.ControlLaw] {Z L : Type} {τ : ℍ} {x : Z → ℂ}
    {α : ℂ} {i : X → Z} {read : (Z → IntRow) → X → S} {step : X → L}
    {q₀ : X → ℂ} {D r B ε : ℝ}
    (h : LatticeCode τ x α i read step q₀ D)
    (aid : SmallPhaseBound T F) (P : SimultaneousExit Z τ r x B ε)
    (hα : ‖α‖ * 2 * r ≤ phaseRadius k) (near : ∀ y, ‖q y - q₀ y‖ ≤ phaseRadius k) :
    T.pay (readCenter A P read) q ^ 2 ≤ phaseCost F +
      400 * (2 * (meanSq q + ‖α‖^2 * B)) + 48 * width X * ε := by
  have w := width_nonneg X
  have a : CircleIntegralBound P.q ε := ⟨P.continuous_q, P.small⟩
  let v := scaledPerturbation P α i
  refine aid.phaseCost_center_le _ _ (fun _ => P.loop_mem geoconvex_lower
    (fun _ => lower_read A _ zero_le_one)
    (fun _ => lower_read A _ zero_le_one)) v
    (((CircleIntegralBound.const _).add ((v.add_integral_bound q).mul (by norm_num))).add (a.mul (by positivity)))
    (fun z => P.loop_mem (convex_pay_sq T _ _) ?_ ?_)
  · intro hz
    have := P.nonneg z
    rw [Set.mem_ofPred]
    refine le_add_of_le_of_nonneg (aid.phaseCost_le (h.packed _) ?_) (by positivity)
    refine (meanSq_le (C := phaseRadius k + phaseRadius k) ?_).trans_eq (by ring)
    intro y
    refine (norm_sub_le_norm_sub_add_norm_sub _ (q₀ y + v.d z y) _).trans ?_
    rw [add_sub_add_right_eq_sub]
    exact add_le_add (near y) ((scaledPerturbation_near P α i q₀ hz y).trans hα)
  · intro hz
    rw [Set.mem_ofPred]
    refine (pay_read_le T _ _).trans (add_le_add ?_ ?_)
    · linarith [meanSq_nonneg (fun y => q y + v.d z y), phaseCost_nonneg (F := F)]
    · nlinarith only [w, hz]

theorem CenterEstimate.of_estimates [StateSpace.Facts] (small : UniformPhaseBound) : CenterEstimate := by
  intro C c
  obtain ⟨F, aid⟩ := small C c
  let V := phaseCost F + 800 * 64
  have tol : 0 ≤ phaseCost F := phaseCost_nonneg
  have v : 160 ≤ √V := le_sqrt_of_sq_le (by unfold V; linarith)
  refine ⟨√V, by linarith, ?_⟩
  intro A k T X Y S L _ τ x α i read step q₀ D h r B ε P hα q hq near
  have t := phaseRadius_le_one T.one_le_k
  refine ⟨readCenter_mem P read geoconvex_lower lower_wCenter (fun _ => lower_read A _ zero_le_one), ?_, ?_⟩
  · refine (h.dist_le A P (hα.trans t) ?_).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right v (sqrt_nonneg _)))
    intro y
    have := norm_sub_le (q y) (q y - q₀ y)
    rw [sub_sub_cancel] at this
    linarith [hq y, (near y).trans t]
  · have b := (scaledPerturbation P α i).nonneg
    have w := mul_nonneg (width_nonneg Y) (exit_error_nonneg P)
    rw [← sqrt_mul (by unfold V; positivity)]
    apply le_sqrt_of_sq_le
    refine (h.pay_sq (aid T) P hα near).trans ?_
    unfold V
    nlinarith only [tol, b, w, meanSq_le hq]

theorem UniformPhaseBound.of_estimates [MatrixAction.LocalBound] : UniformPhaseBound := by
  intro C _
  have z : |(0:ℝ)| ≤ 2 := by norm_num
  have o : |(1:ℝ)| ≤ 2 := by norm_num
  exact ⟨MatrixAction.diskBound C, fun T =>
    { fine := fun hx _ h => T.pay_le fun hw =>
        MatrixAction.LocalBound.tiny_fee T z o hx.switchable hw h
      soft := fun hx => MatrixAction.LocalBound.soft T z o hx.switchable }⟩

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Carry
section

/-!
# Proving the peel and carry estimates
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval NNReal Alphabet

local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {F : Type} [Alphabet F] [Fintype F] [DecidableEq F]

private theorem matched_le {x : A X} (hx : Lower 0 x)
    {w : F → ℂ} (hw : ∀ a, ‖w a‖ ≤ 1) {z : X → ℂ} {B : ℝ} (hz : ∀ a, ‖z a‖ ≤ B) :
    T.fee x 0 w z ≤ 2 * B := by
  rw [T.fee_matched hx.switchable w Refines.id 1]
  exact (T.fee_le_pay _ _ hw).trans (T.pay_anchor_le hz)

/-- Price with entropy estimate. -/
theorem pay_lower_le {x : A X} (hx : Lower 0 x)
    {z : X → ℂ} {B : ℝ} (hz : ∀ a, ‖z a‖ ≤ B) :
    T.pay x z ≤ 2 * B + 2 * √(shannon z) :=
  T.pay_le fun hw => (T.fee_rise x zero_le_one _ z).trans (by
    simpa using add_le_add_left (T.matched_le hx hw hz) (2 * √(shannon z)))

open OAI.NumberTheory.Transcendence.Arith

/-- Uniform bound for the price of any bounded gaussian integer query. -/
def carryPrice (B : ℝ) : ℝ :=
  2 * B + 2 * √(Real.log {z | z ∈ gaussian ∧ ‖z‖ ≤ B}.ncard)

theorem pay_carry {x : A X} (hx : Lower 0 x)
    {z : X → ℂ} (hz : ∀ a, z a ∈ gaussian) {B : ℝ} (hz' : ∀ a, ‖z a‖ ≤ B) :
    T.pay x z ≤ carryPrice B := by
  refine (T.pay_lower_le hx hz').trans ?_
  unfold carryPrice
  gcongr
  refine (shannon_le_range z).trans (Real.log_le_log ?_ ?_)
  · exact_mod_cast (Set.ncard_pos (Set.finite_range z)).mpr (Set.range_nonempty z)
  · apply Nat.cast_le.mpr
    refine Set.ncard_le_ncard ?_ (finite_gaussian B)
    rintro _ ⟨a,rfl⟩
    exact ⟨hz a, hz' a⟩

variable [StateSpace.Facts]
open Filter

theorem peel : T.Peel where
  q e x z := T.pay_le fun hw => (T.fee_gradeQuotient_le ..).trans (T.fee_le_pay _ _ hw)
  k {X Q K} _ _ _ e x hx z v c hv := by
    apply T.pay_le
    intro F _ _ _ w hw
    rw [← T.fee_spectator' (gradeQuotient e x), ← grade_pack]
    refine le_of_tendsto ((T.fee_lipschitz 1 w _).continuous.continuousAt.tendsto.comp
      (tendsto_grade (run e x))) ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    rw [Function.comp_apply, gradeStep, fee_spectator']
    let u (p : Q × K) := v p.1
    let t (p : Q × K) := z p.2 + v p.1
    refine (T.fee_splitK_le ..).trans ?_
    rw [show (fun p : Q × K => z p.2) = t - u by ext p; simp [t,u]]
    refine (T.fee_sub ..).trans (add_le_add ?_ ?_)
    · refine (T.fee_flow (run e x) 1 Prod.fst s w t).trans ?_
      rw [fee_run]
      exact T.fee_le_pay _ _ hw
    · refine (T.fee_ghost_mono _ (show (1:ℝ) ≤ 0 + s by rw [zero_add]; exact_mod_cast hs) w u).trans ?_
      exact (T.fee_flow_add (run e x) 0 Prod.fst s w (Refines.of_comp (g := v))).trans
        (T.matched_le (hx.run e) hw (fun p => hv p.1))

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Shear
section

/-!
# Small shear finite length detection

The short digit tested by harmonic propagation pays for a fixed fraction
of the width scale. No purity hypothesis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval Alphabet

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} {T : MatrixAction A k C₀} {n : ℕ}

/-- Softness hypothesis needed by the tick comparison. -/
def ShearBound (T : MatrixAction A k C₀) : Prop :=
  ∀ (n : ℕ) {x : A (Bits n)}, Lower 0 x →
    Soft (Q := Bits n × Fin 2) (T.bill x 1)

variable [StateSpace.Facts]

theorem Peel.gold (p : T.Peel) (w : T.ShearBound)
    (hn : slots (Real.log k) ≤ n)
    {β t : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1)
    (ht : Real.exp (-(k ^ β)) ≤ t) (ht' : t ≤ 1)
    (s : Bool) {x : A (Line n)} (hx : Lower 0 x) :
    Gain x ((1 - β)/2 * Real.log k) (T.pay x ((t:ℂ) • color s) + 42) := by
  have hk : 0 < k := zero_lt_one.trans_le T.one_le_k
  have hl : 0 ≤ Real.log k := Real.log_nonneg T.one_le_k
  let r := (1 - β)/2 * Real.log k
  have hr : 0 ≤ r := mul_nonneg (by linarith [hβ.2]) hl
  have hr' : r ≤ Real.log k := mul_le_of_le_one_left hl (by linarith [hβ.1])
  have ht₀ : 0 < t := (Real.exp_pos _).trans_le ht
  have ht₁ : ‖(t:ℂ)‖ ≤ 1 := by simpa [abs_of_pos ht₀] using ht'

  obtain ⟨y,s₁⟩ := p.slice_axis hx ht₁
    (show ‖twist s Complex.I‖ ≤ 4 by rw [norm_twist, Complex.norm_I]; norm_num)
  obtain ⟨z,s₂⟩ := p.slice_digit ((slots_mono hr').trans hn) s₁.lower ht₁
  rw [funext (color_eq s), show (42:ℝ) = 8+(2+32) by norm_num]
  apply s₁.pull
  apply s₂.pull

  have hb : 1 ≤ k ^ β := Real.one_le_rpow T.one_le_k hβ.1
  have hm : ((2:ℝ)^slots r)^2 * k ^ β ≤ k := by
    apply le_trans (b := (Real.exp r)^2 * k ^ β)
    · gcongr; exact mesh_le hr
    rw [Real.rpow_def_of_pos hk, sq, ← Real.exp_add, ← Real.exp_add,
      show r + r + Real.log k * β = Real.log k by unfold r; ring, Real.exp_log hk]
  have hm' : ((2:ℝ)^slots r)^2 ≤ k :=
    (le_mul_of_one_le_right (by positivity) hb).trans hm
  have hc : 8 * (((2:ℝ)^slots r)^2 / k) * (3 - Real.log t) ≤ 32 := by
    have h : 3 - Real.log t ≤ 4 * k ^ β := by
      linarith [(Real.le_log_iff_exp_le ht₀).mpr ht]
    apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
    field_simp
    linarith

  refine gain_of_digit z (width_slots_le hr)
    ((slots_residue r).trans (by linarith)) (add_nonneg (T.pay_nonneg ..) (by norm_num)) ?_
  exact (T.dawn_length ht₀ ht' hm' s₂.lower (w _ s₂.lower)).trans (by
    gcongr
    exact le_rfl)

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Decoding
section

/-!
# Finite decoder inequalities

Via carries, the criterion applies even for highly nonlinear tests.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval NNReal Alphabet

local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

variable {n : ℕ} (s : Bool)

private theorem pay_color_sub (f g : X → Line n) {x : A X} (hx : Lower 0 x) :
    T.pay x (fun a => color s (f a - g a)) ≤
      T.pay x (color s ∘ f) + T.pay x (color s ∘ g) + carryPrice 6 := by
  let z := color s ∘ f - color s ∘ g
  let w := fun a => color s (f a - g a)
  change T.pay x w ≤ _
  rw [show w = z + (w-z) by abel]
  refine (T.pay_add ..).trans (add_le_add (T.pay_sub ..)
    (T.pay_carry hx (fun a => color_sub_mem ..) (fun a => ?_)))
  calc
    ‖(w-z) a‖ ≤ ‖w a‖ + ‖z a‖ := norm_sub_le ..
    _ ≤ 2+(2+2) := add_le_add (color_le ..)
      ((norm_sub_le ..).trans (add_le_add (color_le ..) (color_le ..)))
    _ = 6 := by norm_num

/-- The quotient-reading cost comparison. -/
structure Decoding (f : X → Line n) (x : A X) (y z : A (Line n)) : Prop where
  lower : Lower 0 z
  upper (hy : Upper 1 y) : Upper 1 z
  length : A.length z = A.length y - defect f x y
  pay : T.pay z (color s) ≤ T.pay y (color s) + T.pay x (color s ∘ f) + carryPrice 6

variable [StateSpace.Facts]

theorem decode (f : X → Line n) {x : A X} {y : A (Line n)}
    (hx : Lower 0 x) (hy : Lower 0 y) :
    ∃ z, T.Decoding s f x y z := by
  let e := mixQuot (fun a => -f a)
  have he (p) : (e p).1 = p.2 - f p.1 := by simp [e, sub_eq_add_neg, add_comm]
  refine ⟨gradeQuotient e ((Wiring.pack x y)), Lower.gradeQuotient (hx.pack hy) _, upper_gradeQuotient_mix _ _, ?_, ?_⟩
  · rw [gradeQuotient_length, funext he, defect]; ring <;> rfl
  · refine (T.peel.q ..).trans ?_
    simp_rw [he]
    exact (T.pay_color_sub s _ _ (hx.pack hy)).trans_eq
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (T.pay_right ..) (T.pay_left _ _ (color s ∘ f))) rfl)

/-- A small-defect shear decodes the query, by displacement. -/
theorem pay_read (f : X → Line n) {x : A X} {y : A (Line n)}
    (hx : Lower 0 x) (hy : Lower 0 y) :
    T.pay x (color s ∘ f) ≤
      2 * T.pay y (color s) + 2 * displacement f x y + carryPrice 6 := by
  let g : X × Line n → Line n := Prod.snd
  let e := shear f
  let z := color s ∘ g
  have h₁ : T.pay ((Wiring.pack x y)) z = T.pay y (color s) := T.pay_right ..
  have h₂ : T.pay ((Wiring.pack x y)) (color s ∘ (g ∘ e)) ≤ T.pay y (color s) + 2 * displacement f x y := by
    rw [← h₁, ← Function.comp_assoc, Function.comp_def, ← T.pay_run]
    exact T.pay_dist (run e _) ((Wiring.pack x y)) z
  rw [← T.pay_left x y]
  erw [show (fun p => (color s ∘ f) p.1) = fun p => color s (g p - (g ∘ e) p)
    from funext fun p => congrArg (color s) (sub_sub_cancel p.2 (f p.1)).symm]
  exact (T.pay_color_sub s _ _ (hx.pack hy)).trans (add_le_add
    ((add_le_add h₁.le h₂).trans_eq (by rw [← add_assoc, ← two_mul])) le_rfl)

/-- Low band spark certificate with bound B. -/
structure Lit (B : ℝ) (x : A (Line n)) : Prop where
  caps : Caps 0 1 x
  pay : T.pay x (color s) ≤ B
  length : A.length x ≤ Real.log k + B

variable {s T} {B : ℝ}

theorem Lit.dist_sq {x : A (Line n)} (h : T.Lit s B x) :
    dist x (A.anchor _ 0)^2 ≤ Real.log k + B :=
  (show _ ≤ A.length x from by simpa using h.caps.dist_lower).trans h.length

theorem Lit.defect_le {y : A (Line n)} (h : T.Lit s B y) (hn : slots (Real.log k) ≤ n)
    (f : X → Line n) {x : A X} (hx : Lower 0 x) :
    defect f x y ≤
      B + 10 + √(Real.log k) * (T.pay x (color s ∘ f) + (B + carryPrice 6 + 10)) := by
  obtain ⟨z,hz⟩ := T.decode s f hx h.caps.lower
  have hg := (T.peel.color_gain hn s hz.lower).length
  rw [hz.length] at hg
  calc
    defect f x y ≤ B + 10 + √(Real.log k) * (T.pay z (color s) + 10) := by
      linarith only [hg, h.length]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by linarith only [hz.pay, h.pay]) (Real.sqrt_nonneg _))

variable (T s)

theorem extremalLow_near (n : ℕ) :
    Caps 0 1 (T.extremalLow s n) ∧ ∀ y : A (Line n), Caps 0 1 y →
      T.tariff s (T.extremalLow s n) ≤ T.tariff s y + 1 := by
  unfold extremalLow
  split
  · rename_i h
    exact h.choose_spec
  · rename_i h
    exfalso; apply h
    let S := T.tariff s '' {x : A (Line n) | Caps 0 1 x}
    have hb : BddBelow S := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x,_,rfl⟩
      exact (T.pay_nonneg ..).trans (le_max_left ..)
    have hn : S.Nonempty := ⟨_,A.anchor _ 0,caps_anchor A le_rfl zero_le_one,rfl⟩
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn (lt_add_one _)
    exact ⟨x,hx,fun y hy => h.le.trans (add_le_add (csInf_le hb ⟨y,hy,rfl⟩) le_rfl)⟩

/-- Bound for the soft-capped optimizer from a lower-only test state. -/
theorem extremalLow_lit {x : A (Line n)} (hx : Lower 0 x)
    (hp : T.pay x (color s) ≤ B)
    (hl : A.length x ≤ Real.log k + B)
    {C : ℝ} (h₁ : B + 1 ≤ C) (h₂ : 4 + B + carryPrice 6 + 1 ≤ C) :
    T.Lit s C (T.extremalLow s n) := by
  have hy : Caps 0 1 (A.anchor (Line n) 1) := caps_anchor A zero_le_one le_rfl
  obtain ⟨z,hz⟩ := T.decode s id hx hy.lower
  have hz₁ : T.pay z (color s) ≤ C - 1 := by
    refine hz.pay.trans ?_
    rw [Function.comp_id]
    linarith only [h₂, hp, T.pay_anchor_le (color_le s (n := n))]
  have hz₂ : A.length z - Real.log k ≤ C - 1 := by
    have he := D_sub (A.anchor _ 1) x
    unfold D at he
    linarith only [hz.length, he, hl, h₁, defect_nonneg id (A.anchor _ 1) x]
  obtain ⟨hc,h⟩ := T.extremalLow_near s n
  have ht := (h z ⟨zero_le_one,hz.lower,hz.upper hy.upper⟩).trans
    ((add_le_add (max_le hz₁ hz₂) le_rfl).trans_eq (sub_add_cancel ..))
  obtain ⟨hp',hl'⟩ := max_le_iff.mp ht
  exact ⟨hc,hp',by linarith only [hl']⟩

variable {T s}

theorem spark_glint (hl : T.Lit s B (T.extremalLow s n)) (hi : ℕ) {m} (h : m = n + hi) :
    ExtremalBounds T s n hi h B (T.spark s n hi h) := by
  refine ⟨Lower.run (Lower.pack hl.caps.lower (caps_anchor A zero_le_one le_rfl).lower) _, ?_, ?_⟩
  · rw [spark, pay_run]
    simp_rw [tone_chart n hi h, Equiv.apply_symm_apply, ← color_eq]
    erw [pay_left _ _ _ (color s)]
    exact hl.pay
  · rw [spark, step, dist_run, dist_pack_right]
    exact hl.dist_sq

end MatrixAction

namespace DigitPhase

/-- Internal assembly node: availability of lowcost low activations. -/
class DecodingBounds : Prop where
  lit (C₀ : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {A k} (T : MatrixAction A k C₀) s lo,
      T.Lit s B (T.extremalLow s lo)

theorem Facts.of_estimates [StateSpace.Facts] [DecodingBounds] : Facts where
  spark_ok C₀ := by
    obtain ⟨B,hb,h⟩ := DecodingBounds.lit C₀
    exact ⟨B,hb,fun T s lo hi _ e => MatrixAction.spark_glint (h T s lo) hi e⟩
  dist_step_gain T := T.peel.one
  pair_gain T := T.peel.two

end DigitPhase

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.SignedLength
section

/-!
# Length when paying for both signed queries
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval NNReal Alphabet

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

open Complex

private theorem pay_positions {n : ℕ} (x : A (Line n)) :
    T.pay x (fun p => (p.1.frac : ℂ)) ≤ T.pay x (color true) + T.pay x (color false) ∧
    T.pay x (fun p => (p.2.frac : ℂ)) ≤ T.pay x (color true) + T.pay x (color false) := by
  constructor
  · have h : (fun p : Line n => (p.1.frac : ℂ)) =
        (1/2 : ℂ) • (color true + color false) := by
      funext p
      simp [color_eq]; ring
    rw [h]
    exact (T.pay_unit _ _ (by norm_num)).trans (T.pay_add ..)
  · have h : (fun p : Line n => (p.2.frac : ℂ)) =
        (-Complex.I/2 : ℂ) • (color true - color false) := by
      funext p
      simp [color_eq]
      linear_combination (p.2.frac : ℂ) * Complex.I_sq
    rw [h]
    exact (T.pay_unit _ _ (by norm_num)).trans (T.pay_sub ..)

theorem double_length [StateSpace.Facts] {n : ℕ} (hn : slots (Real.log k) ≤ n)
    {x : A (Line n)} (hx : Lower 0 x) :
    2 * Real.log k ≤
      A.length x + 20 + √(Real.log k) * (2 * (T.pay x (color true) + T.pay x (color false) + 2)) := by
  let e := Equiv.refl (Bits n × Bits n)
  obtain ⟨h₁,h₂⟩ := T.pay_positions x
  have g₁ := ((T.peel.bits_gain hn (hx.gradeQuotient e)).mono
    (add_le_add ((T.peel.q ..).trans h₁) le_rfl)).length
  have g₂ := ((T.peel.bits_gain hn (hx.gradeKernel e)).mono
    (add_le_add ((T.peel.k_only e hx _).trans h₂) le_rfl)).length
  linear_combination g₁ + g₂ + grade_length e x

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.MomentBound
section

/-!
# Amplified comparison for the moment method

Taking an arbitrary number of tensor factors doesn't cost in the
relative error. No entropy-of-errors estimate on large ComplexDigits needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval NNReal Alphabet

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

variable {T} {n : ℕ} {s : Bool} {B : ℝ}

private theorem sq_transfer {r d c : ℝ} (h : √r ≤ d+c+4) :
    r ≤ d^2 + √r * (2 * (c+4)) := by
  linarith [(Real.sqrt_le_iff.mp (le_refl (√r))).2, sq_nonneg (d - √r),
    mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg r)]

theorem Gain.dist_sq {x : A X} {r c : ℝ} (h : Gain x r c) :
    r ≤ dist x (A.anchor _ 0)^2 + √r * (2 * (c+4)) :=
  sq_transfer h.dist_le

variable [StateSpace.Facts]

/-- Near equality in the gain bound pins down the state, in metric. -/
theorem Lit.agree {x : A (Line n)} (h : T.Lit s B x)
    (hn : slots (Real.log k) ≤ n) {y : A (Line n)} (hy : Lower 0 y)
    (hp : T.pay y (color s) ≤ B)
    (hd : dist y (A.anchor _ 0)^2 ≤ Real.log k + B) :
    dist x y ^ 2 ≤ 4 * B + √(Real.log k) * (8 * (B+14)) := by
  let mid : I := ⟨1/2, by constructor <;> norm_num⟩
  have hm := T.peel.color_gain hn s (Lower.chord h.caps.lower hy mid)
  have hp' := T.pay_chord x y (color s) mid
  rw [show (mid:ℝ) = 1 / 2 from rfl] at hp'
  have hm' := (hm.mono (c' := B+10) (by linarith only [hp', h.pay, hp])).dist_sq
  have hc := cn x y mid (A.anchor _ 0)
  rw [dist_comm, dist_comm _ x, dist_comm (A.anchor _ _) y,
    show (mid:ℝ) = 1 / 2 from rfl] at hc
  linarith only [hm', hc, hd, h.dist_sq]

omit [StateSpace.Facts] [Alphabet X] [Alphabet Y] in
private theorem replace_disp [AddCommGroup Y] (f : X → Y)
    (x y : A X) (z : A Y) :
    displacement f x z ^ 2 ≤
      2 * displacement f y z ^ 2 + 8 * dist x y ^ 2 := by
  have h := dist_triangle4 (run (shear f) ((Wiring.pack x z))) (run (shear f) ((Wiring.pack y z))) ((Wiring.pack y z)) ((Wiring.pack x z))
  rw [dist_run, dist_pack_right, dist_pack_right, dist_comm y x] at h
  apply (sq_le_sq' (by linarith [dist_nonneg (x := run (shear f) ((Wiring.pack x z))) (y := (Wiring.pack x z))]) h).trans
  unfold displacement
  nlinarith only [sq_nonneg (dist (run (shear f) ((Wiring.pack y z))) ((Wiring.pack y z)) - 2 * dist x y)]

/-- Our per-factor error bound. -/
def ampError (B k : ℝ) : ℝ :=
  36*B + 40 + √(Real.log k) * (72*B + 936 + 4*carryPrice 6)

/-- The excess cost of displacement is at most a small error per dimension,
provided an input attaining vector which passes on each row. -/
theorem Lit.amp {x : A (Line n)} (h : T.Lit s B x)
    (hn : slots (Real.log k) ≤ n) {y : A (Line n)} (hy : Lower 0 y)
    (hp : T.pay y (color s) ≤ B)
    (hd : dist y (A.anchor _ 0)^2 ≤ Real.log k + B)
    {J : Type} [Fintype J] (f : ComplexDigits n J → ComplexDigits n J)
    (hr : ∀ j, T.pay (packPi (fun _ : J => y)) (fun a => color s (f a j)) ≤ B) :
    displacement f (packPi (fun _ : J => x)) (packPi (fun _ : J => x)) ^ 2 ≤
      Fintype.card J * ampError B k := by
  let u := packPi (fun _ : J => x)
  let v := packPi (fun _ : J => y)
  have hu : Upper 1 u := Upper.packPi fun _ => h.caps.upper
  have hv : Lower 0 v := Lower.packPi fun _ => hy
  have huv : dist u v ^ 2 ≤
      Fintype.card J * (4 * B + √(Real.log k) * (8 * (B+14))) := by
    rw [sq_packPi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
    exact h.agree hn hy hp hd
  let b := B + 10 + √(Real.log k) * (B + (B + carryPrice 6 + 10))
  have he : defect f v u ≤ Fintype.card J * b := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine (defect_col_pi _ _ (fun _ : J => x)).trans (Finset.sum_le_sum fun j _ =>
      (h.defect_le hn _ hv).trans ?_)
    unfold b
    gcongr
    exact hr j
  have hm := displacement_sq_le f hv hu zero_le_one
  have hs : (Fintype.card J : ℝ) * ampError B k =
      4 * (Fintype.card J * b) +
      8 * (Fintype.card J * (4 * B + √(Real.log k) * (8 * (B+14)))) := by
    unfold b ampError
    ring
  rw [hs]
  exact (replace_disp f u v u).trans
    (add_le_add (by linarith only [hm,he]) (by gcongr))

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Amplification
section

/-!
# Amplified certificate
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval NNReal Alphabet

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

structure Halo (s : Bool) (n : ℕ) (B : ℝ) : Prop where
  lit : T.Lit s B (T.extremalLow s n)
  amp (hn : slots (Real.log k) ≤ n)
      (ht : 2/2^n ≤ Real.exp (-4*k))
      {J : Type} [Fintype J] (g : Matrix J J ℂ)
      (hg : ∀ j, ∑ i, ‖g j i‖ ^ 2 ≤ 1) :
    let x : A (ComplexDigits n J) := packPi fun _ => T.extremalLow s n
    displacement (ComplexDigits.round g) x x ^ 2 ≤ Fintype.card J * ampError B k

theorem halo [StateSpace.Facts] (h : PhaseTest.PhaseAttainment) (C : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {A k} (T : MatrixAction A k C) s n, T.Halo s n B := by
  by_cases hc : 1 ≤ C
  swap
  · exact ⟨1,le_rfl,fun T => (hc T.one_le_C).elim⟩
  obtain ⟨K,h₁,h⟩ := h C hc
  let B := max (K+1) (4+K+carryPrice 6+1)
  have hkb : K ≤ B := (le_add_of_nonneg_right zero_le_one).trans (le_max_left ..)
  refine ⟨B,h₁.trans hkb,?_⟩
  intro A k T s n
  obtain ⟨x,hx,hd,hl,hp,ha⟩ := h T (color s (n := n))
    (fun y => (color_le ..).trans (by norm_num))
  have ht : T.Lit s B (T.extremalLow s n) :=
    T.extremalLow_lit s hx hp hl (le_max_left ..) (le_max_right ..)
  refine ⟨ht,?_⟩
  intro hn h₂ J _ g hg
  refine ht.amp hn hx (hp.trans hkb) (hd.trans (add_le_add le_rfl hkb)) _ fun j => ?_
  choose d hmem herr using fun y : ComplexDigits n J => color_round s g y j
  refine (ha (fun i => twist s (g j i)) (by simpa [norm_twist] using hg j) _
    (fun _ => (color_le ..).trans (by norm_num)) d (fun y z h => ?_)
    (fun y => (herr y).trans h₂)).trans hkb
  exact le_trans (by norm_num) (gaussian_separated (hmem y) (hmem z) h)

end MatrixAction

theorem DigitPhase.DecodingBounds.of_estimates [StateSpace.Facts] (h : PhaseTest.PhaseAttainment) : DigitPhase.DecodingBounds where
  lit C := by
    obtain ⟨B,hb,h⟩ := MatrixAction.halo h C
    exact ⟨B,hb,fun T s n => (h T s n).lit⟩

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end
