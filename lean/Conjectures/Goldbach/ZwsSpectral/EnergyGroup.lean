import Conjectures.Goldbach.ZwsSpectral.BasicGroup
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.ZwsSpectral.DifferencesGroup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Conjectures.Goldbach.ZwsSpectral.IsometrySymmetry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- Energy.lean
section
noncomputable section
namespace SpectralChen

def response (s r : ℝ) : ℝ := 2 * r / (Real.sqrt (s ^ 2 + 10*r/3) + s)

theorem response_nonneg {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    0 ≤ response s r := by
  have hs' : 0 < s := by linarith
  unfold response
  positivity

theorem response_eq {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    s * response s r + response s r ^ 2 * (5/6) = r := by
  have hs' : 0 < s := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ s ^ 2 + 10*r/3 by positivity)
  have he : response s r = 2 * (3/10) * (Real.sqrt (s ^ 2 + 10*r/3) - s) := by
    unfold response
    apply (div_eq_iff (by positivity)).mpr
    linarith
  rw [he]
  linarith

theorem response_cost {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) :
    r / s ≤ response s r + response s r ^ 2 * (5/6) ∧
    response s r + response s r ^ 2 * (5/6) ≤ r := by
  have he := response_eq hs hr
  constructor
  · apply (div_le_iff₀ (show 0 < s by linarith)).mpr
    linarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (response s r))]
  · linarith [mul_nonneg (sub_nonneg.mpr hs) (response_nonneg hs hr)]

namespace WaveData

def F (w : WaveData) (m : ℕ) := w.A m * w.B m

def ratio (w : WaveData) (m : ℕ) :=
  if 3 ≤ m.primeFactorsList.length then max (w.B m / w.A m) 0 else 0

def h (w : WaveData) (m : ℕ) := response w.s (w.ratio m)
def G (w : WaveData) (m : ℕ) := w.A m ^ 2 * w.h m
def G₂ (w : WaveData) (m : ℕ) := w.A m ^ 2 * w.h m ^ 2 * (5/6)
def excess (w : WaveData) (m : ℕ) :=
  if 3 ≤ m.primeFactorsList.length then max (w.F m) 0 else 0

variable (w : WaveData) (m : ℕ)

theorem ratio_nonneg : 0 ≤ w.ratio m := by
  unfold ratio
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem scaled_ratio : w.A m ^ 2 * w.ratio m = w.excess m := by
  unfold ratio excess F
  split
  · rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
    by_cases hA : w.A m = 0
    · simp [hA]
    · congr 1
      field_simp
  · exact mul_zero _

theorem calibrated (hs : 1 ≤ w.s) : w.s * w.G m + w.G₂ m = w.excess m := by
  rw [← w.scaled_ratio m]
  unfold G G₂ h
  linarith only [congrArg (fun t => w.A m ^ 2 * t) (response_eq hs (w.ratio_nonneg m))]

theorem G_nonneg (hs : 1 ≤ w.s) : 0 ≤ w.G m :=
  mul_nonneg (sq_nonneg _) (response_nonneg hs (w.ratio_nonneg m))

theorem G₂_nonneg : 0 ≤ w.G₂ m := by
  unfold G₂
  positivity

theorem cost_le (hs : 1 ≤ w.s) : w.G m + w.G₂ m ≤ |w.F m| := by
  calc
    _ ≤ w.excess m := by
      rw [← w.calibrated m hs]
      exact add_le_add_left (le_mul_of_one_le_left (w.G_nonneg m hs) hs) _
    _ ≤ _ := by
      unfold excess
      split
      · exact max_le (le_abs_self _) (abs_nonneg _)
      · exact abs_nonneg _

end WaveData

open scoped Classical

def primeWeight (n : ℕ) : ℝ := if n.Prime then 1 else 0
def partnerWeight (n : ℕ) : ℝ := if Partner n then 1 else 0

namespace WaveData

def J (w : WaveData) (m : ℕ) :=
  if Partner m then w.b - w.F m else max (-w.F m) 0

theorem left_identity {m : ℕ} (w : WaveData) (hm : 1 < m) :
    w.b * partnerWeight m = w.F m - w.excess m + w.J m := by
  unfold excess J partnerWeight
  by_cases hp : Partner m
  · have hl : ¬3 ≤ m.primeFactorsList.length := by
      have := (partner_iff_length hm).mp hp
      omega
    rw [ite_eq_left hp, ite_eq_left hp, ite_eq_right hl]
    ring
  · have hl : 3 ≤ m.primeFactorsList.length := by
      have := mt (partner_iff_length hm).mpr hp
      omega
    rw [ite_eq_right hp, ite_eq_right hp, ite_eq_left hl]
    rcases le_total (w.F m) 0 with hf | hf
    · rw [max_eq_right hf, max_eq_left (neg_nonneg.mpr hf)]
      ring
    · rw [max_eq_left hf, max_eq_right (neg_nonpos.mpr hf)]
      ring

def energy (w : WaveData) (m y : ℕ) :=
  w.G m * (w.U y * w.V y) + w.G₂ m * w.U y ^ 2

def defect (w : WaveData) (m y : ℕ) := w.G m * (w.U y * (w.V y - w.U y))

def highCost (w : WaveData) (m y : ℕ) :=
  if 4 ≤ y.primeFactorsList.length then w.A m ^ 2 * w.V y ^ 2 else 0

def layer (w : WaveData) (i m y : ℕ) :=
  if y.primeFactorsList.length = i then w.energy m y else 0

def highSquare (w : WaveData) (m y : ℕ) :=
  if 4 ≤ y.primeFactorsList.length then
    (w.A m * w.h m * w.U y + 2 * (3/10) * (w.A m * w.V y)) ^ 2 * (5/6)
  else 0

theorem energy_split (w : WaveData) (m y : ℕ) :
    w.energy m y = (w.G m + w.G₂ m) * w.U y ^ 2 + w.defect m y := by
  unfold energy defect
  ring

theorem high_square (w : WaveData) (m y : ℕ) :
    w.highSquare m y = (if 4 ≤ y.primeFactorsList.length then w.energy m y else 0) +
      (3/10) * w.highCost m y := by
  unfold highSquare highCost energy G G₂
  split <;> ring

theorem high_nonneg (w : WaveData) (m y : ℕ) : 0 ≤ w.highSquare m y := by
  unfold highSquare
  split
  · positivity
  · exact le_rfl

end WaveData
namespace LocalBounds

variable {N : ℕ} {w : WaveData}

theorem prime_layer (hw : LocalBounds N w) (m : ℕ) {y : ℕ} (hy : y ∈ center N) :
    w.layer 1 m y = (3/20) * w.excess m * primeWeight y := by
  unfold WaveData.layer primeWeight
  simp only [← prime_iff_length]
  split
  · next hp =>
      rw [WaveData.energy, hw.primeV y hy hp, hw.primeU y hy hp, ← w.calibrated m hw.s_ge]
      ring
  · ring

theorem small_layer_nonneg (hw : LocalBounds N w) {i : ℕ} (hi : i ≤ 3)
    (m : ℕ) {y : ℕ} (hy : y ∈ center N) : 0 ≤ w.layer i m y := by
  unfold WaveData.layer
  split
  · next he =>
      exact add_nonneg
        (mul_nonneg (w.G_nonneg m hw.s_ge) (hw.low y hy (he.le.trans hi)))
        (mul_nonneg (w.G₂_nonneg m) (sq_nonneg _))
  · exact le_rfl

theorem left_nonneg (hw : LocalBounds N w) {m : ℕ} (hm : m ∈ center N) :
    0 ≤ w.J m * primeWeight (N-m) := by
  apply mul_nonneg
  · unfold WaveData.J
    split
    · next hp => exact sub_nonneg.mpr (hw.left m hm hp)
    · exact le_max_right _ _
  · unfold primeWeight
    split <;> norm_num

theorem projection (hw : LocalBounds N w) (hN : 5 ≤ N)
    (m : ℕ) {y : ℕ} (hy : y ∈ center N) :
    (3/20) * w.excess m * primeWeight y + w.layer 2 m y + w.layer 3 m y +
      w.highSquare m y = w.energy m y + (3/10) * w.highCost m y := by
  rw [← hw.prime_layer m hy, w.high_square]
  have hpos := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil y).mpr
    (center_gt_one hN hy))
  unfold WaveData.layer
  by_cases h : 4 ≤ y.primeFactorsList.length
  · simp [h, show y.primeFactorsList.length ≠ 1 by omega,
      show y.primeFactorsList.length ≠ 2 by omega, show y.primeFactorsList.length ≠ 3 by omega]
  · have h' : y.primeFactorsList.length = 1 ∨ y.primeFactorsList.length = 2 ∨
        y.primeFactorsList.length = 3 := by omega
    rcases h' with e | e | e <;> norm_num [e]

theorem pointwise_energy (hw : LocalBounds N w) (hN : 5 ≤ N)
    (m : ℕ) {y : ℕ} (hy : y ∈ center N) :
    (3/20) * w.excess m * primeWeight y ≤
      (w.G m + w.G₂ m) * w.U y ^ 2 + w.defect m y + (3/10) * w.highCost m y := by
  rw [← w.energy_split, ← hw.projection hN m hy]
  exact le_trans (le_trans (le_add_of_nonneg_right
    (hw.small_layer_nonneg (i := 2) (by decide) m hy))
    (le_add_of_nonneg_right (hw.small_layer_nonneg (i := 3) (by decide) m hy)))
    (le_add_of_nonneg_right (w.high_nonneg m y))

theorem pointwise_returns (hw : LocalBounds N w) (hN : 5 ≤ N) {m : ℕ}
    (hm : m ∈ center N) :
    w.b * (3/20) * (partnerWeight m * primeWeight (N-m)) =
      (3/20) * (w.F m * primeWeight (N-m)) -
      (w.G m + w.G₂ m) * w.U (N-m) ^ 2 - w.defect m (N-m) -
      (3/10) * w.highCost m (N-m) + w.layer 2 m (N-m) + w.layer 3 m (N-m) +
      w.highSquare m (N-m) + (3/20) * (w.J m * primeWeight (N-m)) := by
  have he := hw.projection hN m (reflect_center hm)
  rw [w.energy_split] at he
  have hl := congrArg (fun x => x * primeWeight (N-m))
    (w.left_identity (center_gt_one hN hm))
  linarith only [he, hl]

end LocalBounds
end SpectralChen
end
end

-- Perturbation.lean
section
noncomputable section
namespace SpectralChen

def penalty (s x : ℝ) := response s x + response s x ^ 2 * (5/6)

theorem penalty_sub_le {s t x y : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : penalty s x - penalty t y ≤ |x-y| + |t-s| * y := by
  have hu := response_nonneg hs hx
  have hv := response_nonneg ht hy
  have hv' : response t y ≤ y := by
    have hp := (response_cost ht hy).2
    linarith only [hp, sq_nonneg (response t y)]
  unfold penalty
  rcases le_total (response s x) (response t y) with h | h
  · have hsq := pow_le_pow_left₀ hu h 2
    linarith only [hsq, h, abs_nonneg (x-y), mul_nonneg (abs_nonneg (t-s)) hy]
  · have h₁ := mul_le_mul (le_abs_self (t-s)) hv' hv (abs_nonneg _)
    have h₂ := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)
    linarith only [h₁, h₂, response_eq hs hx, response_eq ht hy, le_abs_self (x-y)]

def charge (s A B : ℝ) := A ^ 2 * penalty s (max (B/A) 0)

lemma scaled_positive_part (A B : ℝ) : A ^ 2 * max (B/A) 0 = max (A*B) 0 := by
  rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
  by_cases h : A = 0
  · simp [h]
  · congr 1
    field_simp

theorem charge_sub_le {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (A B B' : ℝ) :
    charge s A B' - charge t A B ≤ |A * (B'-B)| + |t-s| * |A*B| := by
  unfold charge
  rw [← mul_sub]
  have h := mul_le_mul_of_nonneg_left (penalty_sub_le hs ht
    (le_max_right (B'/A) 0) (le_max_right (B/A) 0)) (sq_nonneg A)
  apply h.trans
  rw [mul_add, mul_left_comm (A ^ 2) |t-s|, scaled_positive_part]
  apply add_le_add
  · rw [← abs_of_nonneg (sq_nonneg A), ← abs_mul,
      mul_sub, scaled_positive_part, scaled_positive_part, mul_sub]
    exact abs_max_sub_max_le_abs _ _ _
  · exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _)

theorem WaveData.cost_eq_charge (w : WaveData) (m : ℕ) :
    w.G m + w.G₂ m =
      if 3 ≤ m.primeFactorsList.length then charge w.s (w.A m) (w.B m) else 0 := by
  unfold G G₂ h ratio charge penalty
  split
  · ring
  · simp [response]

namespace Wave

def limitRatio : ℝ := (73/250) / c

lemma limitRatio_ge : 1 ≤ limitRatio := by norm_num [limitRatio, c]

lemma ratio_error : |limitRatio - ratio| ≤ 0.000000000000001 := by
  norm_num [limitRatio, ratio, d₀, c, e, gap, j, beta, abs_le]

theorem charge_upper (u v v' : ℝ) :
    charge ratio u v' ≤ charge limitRatio u v +
      (0.000000021 * u^2 + 0.000000001 * v^2 + 12500000 * (v'-v)^2) := by
  have hh := charge_sub_le ratio_ge limitRatio_ge u v v'
  have he := mul_le_mul_of_nonneg_right ratio_error (abs_nonneg (u*v))
  have h₁ : |u * (v'-v)| ≤ 0.00000002 * u^2 + 12500000 * (v'-v)^2 := by
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg (u + 25000000 * (v'-v))]
    · linarith only [sq_nonneg (u - 25000000 * (v'-v))]
  have h₂ : |u*v| ≤ (u^2 + v^2) / 2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (u+v), sq_nonneg (u-v)]
  linarith only [hh, he, h₁, h₂, sq_nonneg u, sq_nonneg v]

theorem square_upper (z z' : ℝ) :
    z'^2 ≤ z^2 + (0.00000002 * z^2 + 50000001 * (z'-z)^2) := by
  linarith only [sq_nonneg (z - 50000000 * (z'-z))]

end Wave
end SpectralChen
end
end

-- Regularity.lean
section
noncomputable section
namespace SpectralChen

def radicand (s A B : ℝ) := s^2 * A^4 + (10/3) * A^2 * max (A*B) 0
def firstMass (s A B : ℝ) := A^2 * response s (max (B/A) 0)
def secondMass (s A B : ℝ) := A^2 * response s (max (B/A) 0) ^ 2 * (5/6)

theorem firstMass_eq {s : ℝ} (hs : 1 ≤ s) (A B : ℝ) :
    firstMass s A B = 3/5 * (Real.sqrt (radicand s A B) - s*A^2) := by
  let r := max (B/A) 0
  have hr : 0 ≤ r := le_max_right _ _
  have hsp : 0 < s := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ s ^ 2 + 10*r/3 by positivity)
  have he : response s r = 3/5 * (Real.sqrt (s ^ 2 + 10*r/3) - s) := by
    unfold response
    apply (div_eq_iff (by positivity)).mpr
    linarith only [hsq]
  have hd : Real.sqrt (radicand s A B) = A^2 * Real.sqrt (s ^ 2 + 10*r/3) := by
    have h : radicand s A B = (A^2 * Real.sqrt (s ^ 2 + 10*r/3))^2 := by
      rw [mul_pow, hsq, radicand, ← scaled_positive_part]
      dsimp [r]
      ring
    rw [h, Real.sqrt_sq (by positivity)]
  change A^2 * response s r = _
  rw [he, hd]
  ring

theorem secondMass_eq {s : ℝ} (hs : 1 ≤ s) (A B : ℝ) :
    secondMass s A B = max (A*B) 0 - s * firstMass s A B := by
  rw [← scaled_positive_part, firstMass, secondMass]
  linarith only [congrArg (fun t => A^2 * t)
    (response_eq hs (le_max_right (B/A) 0))]

theorem charge_eq (s A B : ℝ) : charge s A B = firstMass s A B + secondMass s A B := by
  unfold charge penalty firstMass secondMass
  ring

theorem masses_bound {s : ℝ} (hs : 1 ≤ s) (A B : ℝ) :
    0 ≤ firstMass s A B ∧ 0 ≤ secondMass s A B ∧ charge s A B ≤ |A*B| := by
  have hf : 0 ≤ firstMass s A B :=
    mul_nonneg (sq_nonneg _) (response_nonneg hs (le_max_right _ _))
  refine ⟨hf, by unfold secondMass; positivity, ?_⟩
  rw [charge_eq, secondMass_eq hs]
  have hu := max_le (le_abs_self (A*B)) (abs_nonneg _)
  linarith only [hu, le_mul_of_one_le_left hf hs]

theorem sqrt_difference {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u-v| := by
  suffices h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Real.sqrt x - Real.sqrt y ≤ Real.sqrt |x-y| by
    rw [abs_le]
    refine ⟨?_, h u v hu hv⟩
    have h' := h v u hv hu
    rw [abs_sub_comm] at h'
    linarith only [h']
  intro x y hx hy
  rw [sub_le_iff_le_add]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt hy]
  linarith only [le_abs_self (x-y),
    mul_nonneg (Real.sqrt_nonneg |x-y|) (Real.sqrt_nonneg y)]

theorem firstMass_modulus {s : ℝ} (hs : 1 ≤ s) (A B A' B' : ℝ) :
    |firstMass s A B - firstMass s A' B'| ≤
      3/5 * (Real.sqrt |radicand s A B - radicand s A' B'| + |s*A^2 - s*A'^2|) := by
  have hn (a b : ℝ) : 0 ≤ radicand s a b := by
    unfold radicand
    have := le_max_right (a*b) (0:ℝ)
    positivity
  rw [firstMass_eq hs, firstMass_eq hs, ← mul_sub, sub_sub_sub_comm,
    abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/5)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (abs_sub _ _).trans (add_le_add_left
    (sqrt_difference (hn A B) (hn A' B')) _)

theorem firstMass_continuous {X : Type*} [TopologicalSpace X] {A B : X → ℝ}
    {s : ℝ} (hs : 1 ≤ s) (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => firstMass s (A x) (B x)) := by
  simp_rw [firstMass_eq hs, radicand]
  fun_prop

theorem secondMass_continuous {X : Type*} [TopologicalSpace X] {A B : X → ℝ}
    {s : ℝ} (hs : 1 ≤ s) (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => secondMass s (A x) (B x)) := by
  simp_rw [secondMass_eq hs]
  exact ((ha.mul hb).max continuous_const).sub
    (continuous_const.mul (firstMass_continuous hs ha hb))

open MeasureTheory Filter

theorem charge_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : X → ℝ} {s : ℝ} (hs : 1 ≤ s)
    (ha : Measurable A) (hb : Measurable B)
    (ha₂ : Integrable (fun x => A x ^ 2) μ) (hb₂ : Integrable (fun x => B x ^ 2) μ) :
    Integrable (fun x => charge s (A x) (B x)) μ := by
  have hc : Continuous (fun p : ℝ × ℝ => charge s p.1 p.2) := by
    simp_rw [charge_eq]
    exact (firstMass_continuous hs continuous_fst continuous_snd).add
      (secondMass_continuous hs continuous_fst continuous_snd)
  have hm := hc.measurable.comp (ha.prodMk hb)
  simp only [Function.comp_def] at hm
  apply (ha₂.add hb₂).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  obtain ⟨h₁,h₂,h₃⟩ := masses_bound hs (A x) (B x)
  have h₀ : 0 ≤ charge s (A x) (B x) := by rw [charge_eq]; exact add_nonneg h₁ h₂
  rw [Real.norm_eq_abs, abs_of_nonneg h₀]
  apply h₃.trans
  simp only [Pi.add_apply]
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (A x + B x), sq_nonneg (A x - B x)]

end SpectralChen
end
end

-- IsometryProfile.lean
section
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SpectralChen.Shape
open Wave

def wave (F : List ℝ → ℝ) (w : Sample) :=
  F (lengths w.1 w.2 1) / Real.sqrt (residual w.1 w.2 1)

theorem wave_product (F G : List ℝ → ℝ) :
    (fun w => wave F w * wave G w) = liftShape 1 (fun l => F l * G l) := by
  ext w
  rw [wave, wave, div_mul_div_comm, ← sq, Real.sq_sqrt (residual_nonneg zero_lt_one w),
    liftShape, div_eq_mul_inv, mul_comm]

theorem wave_X (t d : ℝ) (ht : 0 ≤ t) (w : Sample) :
    wave (fun l => X l t / Real.sqrt d) w =
      observe 1 w (stepClass 1 t) / Real.sqrt d := by
  rw [step_observation zero_lt_one ht, wave]
  ring

theorem divisor {f : Sample → ℝ} (hf : MemLp f 2 law) (u : ℝ) :
    MemLp (fun w => f w / u) 2 law := by
  simpa only [div_eq_inv_mul] using hf.const_mul u⁻¹

theorem mem_A : MemLp (wave A) 2 law := by
  unfold A
  exact (divisor (observation_mem zero_lt_one (stepClass 1 a)) (Real.sqrt a)).ae_eq
    (Eventually.of_forall fun w => (wave_X a a a_pos.le w).symm)

theorem mem_B : MemLp (wave B) 2 law := by
  unfold B
  exact (divisor (observation_mem zero_lt_one (stepClass 1 b)) (Real.sqrt a)).ae_eq
    (Eventually.of_forall fun w => (wave_X b a b_pos.le w).symm)

theorem mem_U : MemLp (wave U) 2 law := by
  unfold U
  exact (divisor (observation_mem zero_lt_one (stepClass 1 c)) (Real.sqrt c)).ae_eq
    (Eventually.of_forall fun w => (wave_X c c c_pos.le w).symm)

theorem norm_X {t d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 0 < d) :
    (∫ w, wave (fun l => X l t / Real.sqrt d) w ^ 2 ∂law) = t / d := by
  simp only [wave_X t d ht, div_pow, Real.sq_sqrt hd.le]
  rw [integral_div]
  simp only [sq, step_gram zero_lt_one ht ht, min_eq_right ht', min_self]

theorem norm_B : (∫ w, wave B w ^ 2 ∂law) = b/a :=
  norm_X b_pos.le (b_le.trans (by norm_num)) a_pos

theorem norm_A : (∫ w, wave A w ^ 2 ∂law) = 1 := by
  unfold A
  rw [norm_X a_pos.le (by norm_num [a]) a_pos, div_self a_pos.ne']

theorem norm_U : (∫ w, wave U w ^ 2 ∂law) = 1 := by
  unfold U
  rw [norm_X c_pos.le (by norm_num [c]) c_pos, div_self c_pos.ne']

theorem norm_AB : (∫ w, wave A w * wave B w ∂law) = 1 := by
  unfold A B
  simp only [wave_X a a a_pos.le, wave_X b a b_pos.le, div_mul_div_comm,
    Real.mul_self_sqrt a_pos.le]
  rw [integral_div, step_gram zero_lt_one a_pos.le b_pos.le, min_eq_right (show a ≤ 1 by norm_num [a]),
    min_eq_left (by norm_num [a,b,gap]), div_self a_pos.ne']

def longProfileAt (e t : ℝ) :=
  (Iic e).indicator (fun t => alpha - beta*t) t - j * step c t

theorem mem_long (e : ℝ) : MemLp (longProfileAt e) 2 (seg 1) := by
  have hm : MemLp (fun t => alpha - beta*t) 2 (seg 1) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    exact (show Continuous (fun t : ℝ => (alpha - beta*t)^2) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  exact (hm.indicator measurableSet_Iic.nullMeasurableSet).sub
    ((step_mem 1 c).const_mul j)

private theorem affine_integral {u p q : ℝ} (hu : 0 ≤ u) :
    (∫ t, p - q*t ∂seg u) = p*u - q*u^2/2 := by
  rw [seg, ← intervalIntegral.integral_of_le hu, intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) ((show Continuous (fun t => q*t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

def longRampAt (e u : ℝ) := (alpha-beta*e) * ramp (u+e) + beta/2 * ramp (u+e)^2 - j * ramp (u+c)

theorem primitive_long {e : ℝ} (he : 0 < e) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ⟪stepClass 1 t, (mem_long e).toLp _⟫ = -longRampAt e (-t) + (alpha*e-beta*e^2/2-j*c) := by
  rw [step_inner, min_eq_right ht.2]
  have hi : Integrable (fun u => alpha - beta*u) (seg t) :=
    (show Continuous (fun u : ℝ => alpha - beta*u) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hj := ((step_mem t c).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).const_mul j
  unfold longProfileAt
  rw [integral_sub (hi.indicator measurableSet_Iic) hj, integral_const_mul, step, seg,
    setIntegral_indicator measurableSet_Iic, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, Ioc_inter_Iic, setIntegral_const, Real.volume_real_Ioc]
  change (∫ u, alpha-beta*u ∂seg (min t e)) - j * (max (min t c - 0) 0 • (1:ℝ)) = _
  rw [affine_integral (le_min ht.1 he.le), sub_zero, max_eq_left (le_min ht.1 c_pos.le),
    smul_eq_mul, mul_one]
  have hr (u : ℝ) : ramp (-t+u) = u - min t u := by
    simp only [ramp, min_def, max_def]
    split_ifs <;> linarith
  rw [longRampAt, hr, hr]
  ring

def numeratorAt (e : ℝ) (l : List ℝ) :=
  (alpha-beta*e)*X l e + beta/2*Y l e - j*X l c

def columnAt (e : ℝ) (l : List ℝ) := numeratorAt e l / Real.sqrt c

theorem wave_long {e : ℝ} (he₀ : 0 < e) (w : Sample) :
    wave (numeratorAt e) w = observe 1 w ((mem_long e).toLp _) := by
  rw [observe_apply]
  have he : stopped w.1 w.2 1 (fun t => ⟪stepClass 1 t, (mem_long e).toLp _⟫) =
      stopped w.1 w.2 1 (fun t => -longRampAt e (0-t)) := by
    apply stopped_congr _ _ zero_le_one (c := alpha*e-beta*e^2/2-j*c)
    intro t ht
    rw [zero_sub, primitive_long he₀ t ht]
  rw [he, stopped_difference, wave]
  have hd (φ ψ : ℝ → ℝ) (l : List ℝ) :
      diff (fun u => φ u - ψ u) l 0 = diff φ l 0 - diff ψ l 0 := by
    simp_rw [show (fun u => φ u - ψ u) = fun u => φ u + (-1)*ψ u by ext; ring,
      diff_add, diff_smul]
    ring
  unfold longRampAt
  simp only [hd, diff_add, diff_smul, numeratorAt, X, Y]
  rw [diff_shift ramp, diff_shift ramp, diff_shift (fun t => ramp t ^ 2)]
  simp

theorem column_observation {e : ℝ} (he : 0 < e) (w : Sample) :
    wave (columnAt e) w = observe 1 w ((mem_long e).toLp _) / Real.sqrt c := by
  rw [← wave_long he]
  unfold wave columnAt
  ring

theorem mem_column {e : ℝ} (he : 0 < e) : MemLp (wave (columnAt e)) 2 law :=
  (divisor (observation_mem zero_lt_one ((mem_long e).toLp _)) (Real.sqrt c)).ae_eq
    (Eventually.of_forall fun w => (column_observation he w).symm)

theorem mem_V : MemLp (wave V) 2 law := mem_column (c_pos.trans_le c_le_e)

def longProfile := longProfileAt e
def longRamp := longRampAt e

def normAt (e : ℝ) := (alpha^2*e - alpha*beta*e^2 + beta^2*e^3/3 -
  2*j*alpha*c + j*beta*c^2 + j^2*c) / c

private theorem integral_quad {e : ℝ} (he : 0 ≤ e) :
    (∫ t, (alpha-beta*t)^2 ∂seg e) = alpha^2*e-alpha*beta*e^2+beta^2*e^3/3 := by
  have hi (f : ℝ → ℝ) (h : Continuous f) : Integrable f (seg e) :=
    h.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp (x : ℝ) : (alpha-beta*x)^2 = (alpha^2 - (2*alpha*beta)*x) + beta^2*x^2 := by ring
  simp_rw [hp]
  rw [integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)), affine_integral he,
    integral_const_mul, seg, ← intervalIntegral.integral_of_le he, integral_pow]
  norm_num
  ring

theorem norm_column {e : ℝ} (hc : c ≤ e) (he : e ≤ 1) :
    (∫ w, wave (columnAt e) w ^ 2 ∂law) = normAt e := by
  simp_rw [column_observation (c_pos.trans_le hc), div_pow, Real.sq_sqrt c_pos.le]
  rw [integral_div]
  have h := gram zero_lt_one (mem_long e) (mem_long e)
  simp only [← sq] at h
  rw [h, normAt]
  congr 1
  let P := fun t : ℝ => (alpha-beta*t)^2
  let Q := fun t : ℝ => (j^2-2*j*alpha) - (-2*j*beta)*t
  have hsplit (t : ℝ) : longProfileAt e t ^ 2 =
      (Iic e).indicator P t + (Iic c).indicator Q t := by
    by_cases ht : t ≤ c
    · simp [longProfileAt, step, P, Q, ht, ht.trans hc]; ring
    · by_cases ht' : t ≤ e <;> simp [longProfileAt, step, P, Q, ht, ht']
  have hp : Integrable P (seg 1) := (show Continuous P by unfold P; fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have hq : Integrable Q (seg 1) := (show Continuous Q by unfold Q; fun_prop).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  simp_rw [hsplit]
  rw [integral_add (hp.indicator measurableSet_Iic) (hq.indicator measurableSet_Iic),
    seg, setIntegral_indicator measurableSet_Iic, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, Ioc_inter_Iic, inf_eq_right.mpr he,
    inf_eq_right.mpr (show c ≤ 1 by norm_num [c])]
  change (∫ t, (alpha-beta*t)^2 ∂seg e) +
    (∫ t, (j^2-2*j*alpha) - (-2*j*beta)*t ∂seg c) = _
  rw [integral_quad (c_pos.le.trans hc), affine_integral c_pos.le]
  ring

def K := normAt e

theorem norm_V : (∫ w, wave V w ^ 2 ∂law) = K :=
  norm_column c_le_e (by norm_num [e,gap])

theorem norm_UV : (∫ w, wave U w * wave V w ∂law) = 1 := by
  change (∫ w, wave U w * wave (columnAt e) w ∂law) = 1
  unfold U
  have he := c_pos.trans_le c_le_e
  simp_rw [column_observation he, wave_X c c c_pos.le, div_mul_div_comm, Real.mul_self_sqrt c_pos.le]
  rw [integral_div, isometry zero_lt_one, primitive_long he c ⟨c_pos.le, by norm_num [c]⟩]
  norm_num [longRampAt, ramp, alpha, beta, e, gap, c, j]

end SpectralChen.Shape
end
end
