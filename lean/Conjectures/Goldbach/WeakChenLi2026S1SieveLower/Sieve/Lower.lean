import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Integrals
import Mathlib
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Sieve.Weights
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MainTerm

section

/-!
Add a positive fifth-order remainder to the lower profile in
`PortWangSieveS1BaseCountLowerPremise.Integrals`. The j-th auxiliary function is
`(x / (1+x/(j+1)))^j / (j!)^2`, with derivative at most the preceding one
divided by `j+x` for j = 1, ..., 5. Comparing each successive residual
integral gives the explicit correction at s = 6 + x.

The directed-rounding lemmas below adapt the integer certificate from the
same file (Goldbach-Proofs revision c46408e8cfc7ba278353f68faebb1587bc62b920).
The endpoint and the truncation orders are now parameters.
-/

noncomputable section

namespace WangSieve.Certificate.Extension
open MeasureTheory

def barrier (k : ℕ) (d w x : ℝ) : ℝ := (d*x / (x+d))^(k+1) / w

def slope (k : ℕ) (d w x : ℝ) : ℝ :=
  ((k:ℝ)+1) * (d*x / (x+d))^k * (d^2 / (x+d)^2) / w

theorem barrier_deriv (k : ℕ) {d w x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    HasDerivAt (barrier k d w) (slope k d w x) x := by
  have h : HasDerivAt (fun t => d*t/(t+d)) (d^2 / (x+d)^2) x := by
    convert (((hasDerivAt_id' x).const_mul d).div
      ((hasDerivAt_id' x).add_const d) (show x+d ≠ 0 by positivity)) using 1
    ring
  change HasDerivAt (fun t : ℝ => (d*t / (t+d))^(k+1) / w) _ x
  simpa only [Pi.pow_apply, slope, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    using (h.pow (k+1)).div_const w

theorem slope_bound (k : ℕ) {d w u : ℝ} (hd : 0 < d) (hu : 0 ≤ u)
    {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 u)
    (h : ∀ x : ℝ, 0 ≤ x → slope k d w x ≤ F x) :
    barrier k d w u ≤ ∫ x in (0:ℝ)..u, F x := by
  have hcont : ContinuousOn (slope k d w) (Set.Icc 0 u) := by
    intro x hx
    have hx' := hx.1
    unfold slope
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hdiff : ∀ x ∈ Set.uIcc (0:ℝ) u, HasDerivAt (barrier k d w) (slope k d w x) x := by
    rw [Set.uIcc_of_le hu]
    exact fun x hx => barrier_deriv k hd hx.1
  have hi : IntervalIntegrable (slope k d w) volume 0 u := hcont.intervalIntegrable_of_Icc hu
  have hm := intervalIntegral.integral_mono_on hu hi hF (fun x hx => h x hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hi] at hm
  simpa [barrier] using hm

theorem slope1 {x : ℝ} (hx : 0 ≤ x) : slope 0 2 1 x ≤ 1 / (1 + x) := by
  norm_num [slope]
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem slope2 {x : ℝ} (hx : 0 ≤ x) :
    slope 1 3 4 x ≤ barrier 0 2 1 x / (2+x) := by
  norm_num [slope, barrier]
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem slope3 {x : ℝ} (hx : 0 ≤ x) :
    slope 2 4 36 x ≤ barrier 1 3 4 x / (3+x) := by
  norm_num [slope, barrier]
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem slope4 {x : ℝ} (hx : 0 ≤ x) :
    slope 3 5 576 x ≤ barrier 2 4 36 x / (4+x) := by
  norm_num [slope, barrier]
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem slope5 {x : ℝ} (hx : 0 ≤ x) :
    slope 4 6 14400 x ≤ barrier 3 5 576 x / (5+x) := by
  norm_num [slope, barrier]
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem barrier1 {u : ℝ} (hu : 0 ≤ u) : barrier 0 2 1 u ≤ Real.log (1+u) := by
  have hi : IntervalIntegrable (fun x : ℝ => 1 / (1+x)) volume 0 u := by
    apply ContinuousOn.intervalIntegrable_of_Icc hu
    intro x hx
    have hx' := hx.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) u,
      HasDerivAt (fun t : ℝ => Real.log (1+t)) (1 / (1+x)) x := by
    rw [Set.uIcc_of_le hu]
    intro x hx
    have hx' := hx.1
    simpa using (((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).log
      (show (1:ℝ)+x ≠ 0 by positivity))
  have he := slope_bound 0 (d := 2) (w := 1) (by norm_num) hu hi (fun _ hx => slope1 hx)
  rwa [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, add_zero,
    Real.log_one, sub_zero] at he

end WangSieve.Certificate.Extension

end

noncomputable section

namespace WangSieve.Certificate.Extension
open MeasureTheory

theorem barrier2 {u : ℝ} (hu : 0 ≤ u) : barrier 1 3 4 u ≤ primitive u := by
  refine slope_bound 1 (by norm_num) hu (density_integrable hu) ?_
  intro x hx
  exact (slope2 hx).trans (div_le_div_of_nonneg_right (barrier1 hx) (by positivity))

theorem scaled_step {A c u d w : ℝ} {k : ℕ} (ha : 0 ≤ A) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hd : 0 < d) {F G : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 (c+u))
    (hG : IntervalIntegrable G volume 0 (c+u))
    (hpos : ∀ x : ℝ, 0 ≤ x → A * F x ≤ G x)
    (hs : ∀ x : ℝ, 0 ≤ x → A * slope k d w x ≤ G (c+x) - A * F (c+x)) :
    A * barrier k d w u ≤ (∫ x in (0:ℝ)..(c+u), G x) - A * ∫ x in (0:ℝ)..(c+u), F x := by
  let g (x : ℝ) := G x - A * F x
  have hc' : c ≤ c + u := le_add_of_nonneg_right hu
  have hg : IntervalIntegrable g volume 0 (c+u) := hG.sub (hF.const_mul A)
  have hgi : IntervalIntegrable g volume c (c+u) := by
    apply hg.mono_set
    rw [Set.uIcc_of_le hc', Set.uIcc_of_le (hc.trans hc')]
    exact Set.Icc_subset_Icc_left hc
  have hshift : IntervalIntegrable (fun x => g (c+x)) volume 0 u := by
    simpa only [sub_self, add_sub_cancel_left] using hgi.comp_add_left c
  have hsi : IntervalIntegrable (slope k d w) volume 0 u := by
    apply ContinuousOn.intervalIntegrable_of_Icc hu
    intro x hx
    have hx' := hx.1
    unfold slope
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have h1 := mul_le_mul_of_nonneg_left (slope_bound k hd hu hsi (fun _ _ => le_rfl)) ha
  rw [← intervalIntegral.integral_const_mul] at h1
  have h2 := intervalIntegral.integral_mono_on hu (hsi.const_mul A) hshift
    (fun x hx => hs x hx.1)
  rw [intervalIntegral.integral_comp_add_left, add_zero] at h2
  have h3 : (∫ x in c..(c+u), g x) ≤ ∫ x in (0:ℝ)..(c+u), g x := by
    apply intervalIntegral.integral_mono_interval hc hc' le_rfl _ hg
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact sub_nonneg.mpr (hpos x hx.1.le)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hG (hF.const_mul A)]
  exact h1.trans (h2.trans h3)

variable {A : ℝ} {tm tp : ℝ → ℝ} (h : DelayData A tm tp)
include h

theorem third {u : ℝ} (hu : 0 ≤ u) :
    A * barrier 2 4 36 u ≤ (4+u) * (1-tm (4+u)) - A * Real.log (3+u) := by
  have hsi : ∀ x : ℝ, 0 ≤ x →
      A * slope 2 4 36 x ≤ (1+tp (3+x)) - A * baseKernel x := by
    intro x hx
    have hb := (slope3 hx).trans
      (div_le_div_of_nonneg_right (barrier2 hx) (show 0 ≤ 3+x by positivity))
    have hs := mul_le_mul_of_nonneg_left hb h.amp
    have hk := h.kernel_bound hx
    unfold baseKernel at hk ⊢
    rw [div_eq_mul_one_div] at hs
    linarith only [hs, hk]
  have hi := scaled_step (c := 0) (u := u) (k := 2) (d := 4) (w := 36)
    (F := baseKernel) (G := fun x => 1 + tp (3+x)) h.amp le_rfl hu (by norm_num)
    (baseKernel_integrable (by simpa using hu))
    (intervalIntegrable_const.add (h.plus_integrable (by simpa using hu)))
    (fun _ hx => h.first_upper_bound hx) (fun x hx => by simpa using hsi x hx)
  rw [zero_add, baseKernel_integral hu] at hi
  rw [h.lower_eq hu]
  linarith only [hi]

theorem fourth {u : ℝ} (hu : 0 ≤ u) :
    A * barrier 3 5 576 u ≤ (5+u) * (1+tp (5+u)) - A * (1 + primitive (2+u)) := by
  have hsi : ∀ x : ℝ, 0 ≤ x →
      A * slope 3 5 576 x ≤ (1-tm (2+(2+x))) - A * density (2+x) := by
    intro x hx
    have hs := mul_le_mul_of_nonneg_left (slope4 hx) h.amp
    refine hs.trans ?_
    unfold density
    rw [show (2:ℝ)+(2+x) = 4+x by ring, show (1:ℝ)+(2+x) = 3+x by ring,
      ← mul_div_assoc, ← mul_div_assoc, le_sub_iff_add_le, ← add_div,
      div_le_iff₀ (by positivity)]
    linarith only [third h hx]
  have hi := scaled_step (c := 2) (u := u) (k := 3) (d := 5) (w := 576)
    (F := density) (G := fun x => 1 - tm (2+x)) h.amp (by norm_num) hu (by norm_num)
    (density_integrable (by positivity))
    (intervalIntegrable_const.sub (h.minus_integrable (by positivity)))
    (fun _ hx => h.density_bound hx) hsi
  rw [show (5:ℝ)+u = 3+(2+u) by ring, h.upper_eq (by positivity)]
  unfold primitive
  linarith only [hi]

theorem corrected_profile {u : ℝ} (hu : 0 ≤ u) :
    A * (profile (2+u) + barrier 4 6 14400 u) ≤ (6+u) * (1-tm (6+u)) := by
  have hsi : ∀ x : ℝ, 0 ≤ x → A * slope 4 6 14400 x ≤
      (1+tp (3+(2+x))) - A * ((1+primitive (2+x)) * baseKernel (2+x)) := by
    intro x hx
    have hs := mul_le_mul_of_nonneg_left (slope5 hx) h.amp
    refine hs.trans ?_
    unfold baseKernel
    rw [show (3:ℝ)+(2+x) = 5+x by ring, ← div_eq_mul_one_div, ← mul_div_assoc,
      ← mul_div_assoc, le_sub_iff_add_le, ← add_div, div_le_iff₀ (by positivity)]
    linarith only [fourth h hx]
  have hi := scaled_step (c := 2) (u := u) (k := 4) (d := 6) (w := 14400)
    (F := fun x => (1+primitive x) * baseKernel x) (G := fun x => 1 + tp (3+x))
    h.amp (by norm_num) hu (by norm_num) (kernel_integrable (by positivity))
    (intervalIntegrable_const.add (h.plus_integrable (by positivity)))
    (fun _ hx => h.kernel_bound hx) hsi
  rw [show (6:ℝ)+u = 4+(2+u) by ring, h.lower_eq (by positivity),
    profile_as_integral (by positivity)]
  linarith only [hi]

end WangSieve.Certificate.Extension

end

/-!
The finite sums use the directed rounding scheme of
PortWangSieveS1BaseCountLowerPremise.Integrals, now with the endpoint
and the three truncation orders as parameters.
-/

namespace WangSieve.Certificate.Extension
open Finset

def scale : ℕ := 10^12

def floorPower (x y k d : ℕ) : ℕ :=
  scale * x^k / (y^k * d)

def floorCoeff (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => a * floorCoeff a b m / (a+2*b) + floorPower a (a+3*b) (m+1) (m+1)

def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => accum f k + f k

def lowerLog (a b J : ℕ) : ℕ :=
  accum (fun n => floorPower (a+2*b) (a+3*b) (n+1) (n+1)) J

def lowerMoment (a b K M : ℕ) : ℕ :=
  accum (fun m => floorCoeff a b (m+1) *
    accum (fun n => floorPower a (a+b) (n+1) ((m+2)*(m+n+3))) K) M

private theorem cast_accum (f : ℕ → ℕ) (n : ℕ) :
    (accum f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum, Nat.cast_add, ih, Finset.sum_range_succ]

private theorem cast_floor (x y : ℕ) (hy : 0 < y) :
    ((x / y : ℕ) : ℝ) ≤ (x : ℝ) / y := by
  rw [le_div_iff₀ (by exact_mod_cast hy : (0:ℝ) < y)]
  exact_mod_cast Nat.div_mul_le_self x y

private theorem cast_power (x y k d : ℕ) (hy : 0 < y) (hd : 0 < d) :
    (floorPower x y k d : ℝ) ≤ (scale : ℝ) * (((x : ℝ) / y)^k / d) := by
  refine (cast_floor (scale * x^k) (y^k * d) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, div_pow]
  field_simp

private theorem cast_coeff (a b : ℕ) (hb : 0 < b) (m : ℕ) :
    (floorCoeff a b m : ℝ) ≤
      (scale : ℝ) * secondCoeff (a/((a+3*b:ℕ):ℝ)) (a/((a+2*b:ℕ):ℝ)) m := by
  induction m with
  | zero => simp [floorCoeff, secondCoeff]
  | succ m ih =>
    rw [floorCoeff, Nat.cast_add, secondCoeff, mul_add]
    apply add_le_add
    · refine (cast_floor (a * floorCoeff a b m) (a+2*b) (by positivity)).trans ?_
      rw [Nat.cast_mul]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg a)) (Nat.cast_nonneg _)).trans_eq ?_
      ring
    · simpa only [Nat.cast_add, Nat.cast_one] using
        cast_power a (a+3*b) (m+1) (m+1) (by positivity) (by omega)

private theorem cast_lowerLog (a b J : ℕ) (hb : 0 < b) :
    (lowerLog a b J : ℝ) ≤
      (scale : ℝ) * logSum J (((a+2*b:ℕ):ℝ)/((a+3*b:ℕ):ℝ)) := by
  rw [lowerLog, cast_accum, logSum, Finset.mul_sum]
  apply sum_le_sum
  intro n _
  simpa only [Nat.cast_add, Nat.cast_one] using
    cast_power (a+2*b) (a+3*b) (n+1) (n+1) (by positivity) (by omega)

private theorem cast_lowerMoment (a b K M : ℕ) (hb : 0 < b) :
    (lowerMoment a b K M : ℝ) ≤
      (scale : ℝ)^2 * polyMoment K M (a/((a+b:ℕ):ℝ)) (a/((a+3*b:ℕ):ℝ))
        (a/((a+2*b:ℕ):ℝ)) := by
  rw [lowerMoment, cast_accum, polyMoment, Finset.mul_sum]
  apply sum_le_sum
  intro m _
  rw [Nat.cast_mul, sq, mul_mul_mul_comm (scale:ℝ) (scale:ℝ)]
  refine mul_le_mul (cast_coeff a b hb (m+1)) ?_ (Nat.cast_nonneg _) ?_
  · rw [cast_accum, Finset.mul_sum]
    apply sum_le_sum
    intro n _
    simpa only [Nat.cast_mul] using
      cast_power a (a+b) (n+1) ((m+2)*(m+n+3)) (by positivity) (by positivity)
  · exact mul_nonneg (Nat.cast_nonneg _) (secondCoeff_nonneg (by positivity) (by positivity) _)

theorem rounded_profile (a b K M J L U : ℕ) (hb : 0 < b)
    (hL : lowerLog a b J = L) (hU : lowerMoment a b K M = U) :
    (L:ℝ)/1000000000000 + (a:ℝ)/(a+2*(b:ℝ))*((U:ℝ)/1000000000000^2) ≤ profile ((a:ℝ)/b) := by
  have hl := cast_lowerLog a b J hb
  have hm := cast_lowerMoment a b K M hb
  rw [hL, scale] at hl
  rw [hU, scale] at hm
  push_cast at hl hm
  refine le_trans ?_ (profile_minorant K M J (show 0 ≤ (a:ℝ)/b by positivity))
  have e1 : (2+(a:ℝ)/b)/(3+(a:ℝ)/b) = (a+2*(b:ℝ))/(a+3*(b:ℝ)) := by
    field_simp
    ring
  have e2 : ((a:ℝ)/b)/(2+(a:ℝ)/b) = (a:ℝ)/(a+2*(b:ℝ)) := by
    field_simp
    ring
  have e3 : ((a:ℝ)/b)/(1+(a:ℝ)/b) = (a:ℝ)/(a+(b:ℝ)) := by
    field_simp
    ring
  have e4 : ((a:ℝ)/b)/(3+(a:ℝ)/b) = (a:ℝ)/(a+3*(b:ℝ)) := by
    field_simp
    ring
  rw [approx, e1, e2, e3, e4]
  apply add_le_add
  · rw [div_le_iff₀ (by positivity), mul_comm]
    exact hl
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact hm

theorem margin {A γ s u T z : ℝ} {tm tp : ℝ → ℝ}
    (h : DelayData A tm tp) (hA : A = 2 * Real.exp γ) (hu : 0 ≤ u)
    (hs : 6+u ≤ s) (hT : T ≤ profile (2+u))
    (hz : z < 4 / ((100/1149) * (6+u)) * (T + (6*u/(u+6))^5/14400)) :
    z < (2 * Real.exp (-γ) / (100/1149)) * (1-tm s) := by
  have hf := corrected_profile h hu
  have hl := add_le_add_left hT (barrier 4 6 14400 u)
  have hp := mul_le_mul_of_nonneg_left hl h.amp
  have hh := le_trans hp hf
  rw [hA] at hh
  have ht := h.minus_antitone (x := 6+u) (by linarith) hs
  refine hz.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left
    (show 1 - tm (6+u) ≤ 1 - tm s from sub_le_sub_left ht _) (by positivity)))
  have hscl : ∀ X : ℝ, 2 * Real.exp γ * X ≤ (6+u) * (1-tm (6+u)) →
      4 / ((100/1149)*(6+u)) * X ≤ (2 * Real.exp (-γ) / (100/1149)) * (1-tm (6+u)) := by
    intro X hX
    rw [Real.exp_neg]
    have he := Real.exp_pos γ
    field_simp
    linarith only [hX]
  exact hscl _ hh

end WangSieve.Certificate.Extension

namespace WangSieve.Certificate.Extension

private theorem evalLog649 : lowerLog 249 100 100 = 1702928255388 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem evalMoment649 : lowerMoment 249 100 44 27 = 214513970775720447765312 := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem margin649 {A γ : ℝ} {tm tp : ℝ → ℝ}
    (h : DelayData A tm tp) (hA : A = 2 * Real.exp γ) :
    (129020248 / 10000000 : ℝ) <
      (2 * Real.exp (-γ) / (100/1149)) * (1 - tm (649/100)) := by
  have ht := rounded_profile 249 100 44 27 100 1702928255388 214513970775720447765312
    (by decide) evalLog649 evalMoment649
  rw [show ((249:ℕ):ℝ)/((100:ℕ):ℝ) = 2 + 49/100 by norm_num] at ht
  exact margin h hA (u := 49/100) (by norm_num) (by norm_num) ht (by norm_num)

end WangSieve.Certificate.Extension

noncomputable section
namespace WangSieve

open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem suzuki_lower_margin649
    (hA : suzukiLowerSieveAmplitude = 2 * Real.exp Real.eulerMascheroniConstant) :
    (129020248 / 10000000 : ℝ) <
      (2 * Real.exp (-Real.eulerMascheroniConstant) / (100/1149)) *
        suzukiContinuousLowerFactor (649/100) :=
  Certificate.Extension.margin649 suzuki_delay hA

end WangSieve
end

end

section

/-!
Moving a lower-bound sieve to the exact prime set, complementary
variables, and normalisation of the weak Chen S₁ estimate.
-/
noncomputable section
namespace WeakChenS1
open Finset
open scoped Classical

def defect (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1)^2 else 0

def base : ℝ := ∏' l : Nat.Primes, if 2 < l.1 then
  1 - 1 / ((l.1 : ℝ) - 1)^2 else 1

def divisors (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def H (N : ℕ) : ℝ :=
  (∏' p : ℕ, (1 - defect p)) * divisors N * (N : ℝ) / Real.log (N : ℝ)^2

def theta (N : ℕ) : ℝ :=
  base * divisors N * (N : ℝ) / Real.log (N : ℝ)^2

theorem base_eq : base = ∏' p : ℕ, (1 - defect p) := by
  have hs : Function.mulSupport (fun p : ℕ ↦ 1 - defect p) ⊆ {p | Nat.Prime p} := by
    intro p hp
    change Nat.Prime p
    by_contra h
    apply hp
    simp [defect, h]
  rw [← tprod_subtype_eq_of_mulSupport_subset hs]
  unfold base
  apply tprod_congr
  intro p
  by_cases h : 2 < p.val <;> simp [defect, p.property, h]

theorem theta_eq (N : ℕ) : theta N = H N := by
  unfold theta H
  rw [base_eq]

def inputs (N : ℕ) : Finset ℕ := (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
def allowed (N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)
def survives (N : ℕ) (z : ℝ) (m : ℕ) : Prop :=
  ∀ q ∈ allowed N, (q : ℝ) < z → ¬ q ∣ m

def unmarked (N : ℕ) (z : ℝ) : Finset ℕ :=
  (range N).filter (fun p => p ∈ inputs N ∧ survives N z (N - p))

def sifted (N : ℕ) (z : ℝ) : Finset ℕ :=
  (((range (N+1)).filter Nat.Prime).image (fun p => N - p)).filter
    (fun a => ∀ q ∈ (range ⌈z⌉₊).filter
      (fun q => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N), ¬ q ∣ a)

theorem transfer (N : ℕ) {z : ℝ} (hz : z ≤ (N : ℝ)) :
    (unmarked N z).card ≤ (sifted N z).card := by
  refine card_le_card_of_injOn (fun p => N - p) ?_ ?_
  · intro p hp
    obtain ⟨hpN,hi,hs⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hi).2.1
    refine mem_filter.mpr ⟨mem_image.mpr ⟨p, mem_filter.mpr
      ⟨mem_range.mpr ((mem_range.mp hpN).trans (Nat.lt_succ_self N)), hpr⟩, rfl⟩, ?_⟩
    intro q hq
    obtain ⟨hlt,hprime,hn,hco⟩ := mem_filter.mp hq
    have hqz : (q : ℝ) < z := Nat.lt_ceil.mp (mem_range.mp hlt)
    have hqN : q < N := by exact_mod_cast hqz.trans_le hz
    exact hs q (mem_filter.mpr ⟨mem_range.mpr (by omega), hprime,
      lt_of_le_of_ne hprime.two_le hn.symm, hprime.coprime_iff_not_dvd.mp hco⟩) hqz
  · intro p hp q hq h
    have hp' := mem_range.mp (mem_filter.mp hp).1
    have hq' := mem_range.mp (mem_filter.mp hq).1
    change N - p = N - q at h
    omega

def source (a κ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    κ - ε ≤ (∑ p ∈ range N, if p ∈ inputs N ∧ survives N ((N : ℝ)^a) (N-p)
      then (1:ℝ) else 0) / H N

def goal (κ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    (κ - ε) * theta N ≤ ((sifted N ((N : ℝ) ^ (100/1149 : ℝ))).card : ℝ)

theorem source_bound {a κ : ℝ} (hκ : 0 < κ) (h : source a κ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → 0 < H N ∧
      (κ - ε) * H N ≤ ((unmarked N ((N : ℝ)^a)).card : ℝ) := by
  obtain ⟨n,hn⟩ := h (min ε (κ/2)) (lt_min hε (half_pos hκ))
  refine ⟨n, ?_⟩
  intro N hN he
  have hb := hn N hN he
  rw [Finset.sum_boole] at hb
  change κ - min ε (κ/2) ≤ (↑(unmarked N ((N : ℝ)^a)).card : ℝ) / H N at hb
  have hpos : 0 < H N := by
    by_contra! hneg
    have hh := hb.trans (div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg)
    linarith [min_le_right ε (κ / 2)]
  refine ⟨hpos, (le_div_iff₀ hpos).mp (le_trans ?_ hb)⟩
  exact sub_le_sub_left (min_le_left _ _) _

theorem of_source {a κ : ℝ} (ha : 100 / 1149 ≤ a)
    (hκ : 0 < κ) (h : source a κ) : goal κ := by
  intro ε hε
  obtain ⟨n,hn⟩ := source_bound hκ h hε
  refine ⟨max n 4, le_max_right _ _, ?_⟩
  intro N hN he
  obtain ⟨hnN,h4⟩ := max_le_iff.mp hN
  have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have he1 : (N : ℝ) ^ (100/1149 : ℝ) ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1 (show (100/1149 : ℝ) ≤ 1 by norm_num)
  have hm : unmarked N ((N : ℝ)^a) ⊆ unmarked N ((N : ℝ)^(100/1149 : ℝ)) := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h₁,h₂,fun q hq hlt => h₃ q hq
      (hlt.trans_le (Real.rpow_le_rpow_of_exponent_le h1 ha))⟩
  rw [theta_eq]
  exact (hn N hnN he).2.trans (Nat.cast_le.mpr ((card_le_card hm).trans (transfer N he1)))

end WeakChenS1

end
end

section

/-!
The S₁ main term for unpruned Rosser weights. The tolerance and the
transition from the von Mangoldt sum to primes adapt the corresponding
proofs in PortWangSieveS1BaseCountLowerPremise.{Density, MainTerm,
Prefixes, Sieve} (Goldbach-Proofs, Apache-2.0). Only the direct
distribution estimate is needed. There are no exceptional terms.
-/

noncomputable section
namespace WeakChenS1.Wang
open Finset Filter Dyadic2k.RI
open scoped Classical Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open WangSieve (SeedPair exists_seed_pair densityLimit densityRatio densityRatio_bounds
  densityRatio_eq upperThree upperThree_pos cleanRate density_nonneg density_band_nonneg
  density_split universal_half base_pos count_error primeSet primeSet_mem
  band_disjoint band_union band_info band_mem band_gt band_cut band_upper_mass
  oddMass_extend rosser_support cut_level floor_power_tendsto
  eventually_on_block eventually_of_block)
open private WangSieve.prime_divisor_sum from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Prefixes
open private WangSieve.nonprime_sum from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Prefixes

theorem z_pos : 0 < zExp := by norm_num [zExp]

theorem seed_gap {η : ℝ} (hη : η < 1/100000) : η ≤ zExp :=
  hη.le.trans (by norm_num [zExp])

def lowerFactor := suzukiContinuousLowerFactor sieveS

theorem factor_margin :
    (129020248/10000000 : ℝ) < densityLimit zExp * lowerFactor := by
  have hm := WangSieve.suzuki_lower_margin649 rosserSieveAmplitude_eq
  have ht := WangSieve.suzuki_delay.minus_antitone (by norm_num : (2:ℝ) ≤ 649/100)
    (show 649/100 ≤ sieveS by norm_num [sieveS])
  exact hm.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left ht 1) (by positivity))

structure Tolerance (f e : ℝ) : Prop where
  pos : 0 < e
  factor : 0 ≤ f - e
  rate : 0 ≤ cleanRate f e
  ordinary : 129020247 / 10000000 ≤ (densityLimit zExp - e) * cleanRate f e

theorem choose_tolerance {f : ℝ}
    (hm : 129020248 / 10000000 < densityLimit zExp * f) :
    ∃ e : ℝ, Tolerance f e := by
  have hd : 0 < densityLimit zExp := by unfold densityLimit zExp; positivity
  have hf : 0 < f := pos_of_mul_pos_right (by linarith : 0 < densityLimit zExp * f) hd.le
  have hc : Continuous (cleanRate f) := by unfold cleanRate; fun_prop
  have hc0 : cleanRate f 0 = f := by simp [cleanRate]

  have ho : Continuous (fun e : ℝ => (densityLimit zExp - e) * cleanRate f e) := by fun_prop
  have h0 : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have h₁ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < f :=
    (gt_mem_nhds hf).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < cleanRate f e :=
    (hc.continuousAt.eventually (lt_mem_nhds (show 0 < cleanRate f 0 by rwa [hc0]))).filter_mono
      nhdsWithin_le_nhds
  have h₃ : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ),
      129020247 / 10000000 < (densityLimit zExp - e) * cleanRate f e := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply ho.continuousAt.eventually
    exact lt_mem_nhds (show 129020247 / 10000000 < (densityLimit zExp - 0) * cleanRate f 0 by
      rw [sub_zero, hc0]
      linarith)
  obtain ⟨e, hpos, h₁, h₂, h₃⟩ := (h0.and (h₁.and (h₂.and h₃))).exists
  exact ⟨e, hpos, sub_nonneg.mpr h₁.le, h₂.le, h₃.le⟩

theorem exists_tolerance : ∃ e : ℝ, Tolerance lowerFactor e :=
  choose_tolerance factor_margin

theorem lower_mass {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      rosserDensityProduct (largeQ η N) * (lowerFactor-e) ≤
        oddTotientMass (lowerLevel N) (largeLower η N) := by
  filter_upwards [band_cut z_pos.le (by norm_num [sieveS] : 0 < sieveS)
    (by norm_num [zExp, sieveS, lowerExp] : zExp*sieveS < lowerExp),
    (floor_power_tendsto (by norm_num [lowerExp] : 0 < lowerExp)).eventually
      (rosser_lower_density (by norm_num [sieveS] : 2 ≤ sieveS) he)] with N hc hr η
  exact hr (largeQ η N) (fun _ hp => band_gt hp) (hc η)

structure RateReady (e : ℝ) (N : ℕ) : Prop where
  lower : ∀ η : ℝ, rosserDensityProduct (largeQ η N) * (lowerFactor-e) ≤
    oddTotientMass (lowerLevel N) (largeLower η N)
  upper : ∀ η : ℝ, oddTotientMass (lowerLevel N) (largeUpper η N) ≤
    rosserDensityProduct (largeQ η N) * (upperThree+e)
  large_ratio : densityLimit zExp - e ≤ densityRatio zExp N

theorem eventually_rates {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, RateReady e N := by
  filter_upwards [lower_mass he, band_upper_mass z_pos
    (by norm_num [zExp] : zExp * 3 < 49/100) he,
    densityRatio_bounds z_pos (by norm_num [zExp]) he,
    eventually_ge_atTop 1] with N hl hu hL hN
  refine ⟨hl, ?_, hL.1⟩
  intro η
  rw [oddMass_extend (upperLevel_le hN) (w := largeUpper η N)
    (rosser_support (fun _ hp => band_info hp) le_rfl)]
  exact hu η

variable {η e : ℝ} {k N : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem finalWeight_density (hη : η < 1/100000) (hu : N ≤ 2^k) (hN : 1 ≤ N)
    (ht : Tolerance lowerFactor e) (hr : RateReady e N) (hs : SeedPair η e N aL aU) :
    rosserDensityProduct (primeSet zExp N) * cleanRate lowerFactor e ≤
      oddTotientMass (totalLevel k) (finalWeight η N aL aU) := by
  have he := presievedRosser_totient_mass (band_disjoint η zExp N)
    aL aU (largeLower η N) (largeUpper η N)
    hs.lower.prime hs.upper.prime largeLower_prime largeUpper_prime (lowerLevel_budget hu)
    hs.lower.support hs.upper.support largeLower_support (largeUpper_support hN)
  rw [finalWeight, he.1, ← density_split hN (seed_gap hη)]
  exact (presievedRosser_density_bounds (density_nonneg η N) (density_band_nonneg η zExp N)
    ht.factor (add_nonneg upperThree_pos.le ht.pos.le)
    hs.massL hs.massU hs.massV hs.massLU (hr.lower η) (hr.upper η)).1

theorem finalWeight_mass (hη : η < 1/100000) (hu : N ≤ 2^k) (hN : 1 < N)
    (ht : Tolerance lowerFactor e) (hr : RateReady e N) (hs : SeedPair η e N aL aU) :
    (129020247/10000000 : ℝ) * WangSieve.base N ≤
      (N:ℝ) * oddTotientMass (totalLevel k) (finalWeight η N aL aU) := by
  have h := ht.ordinary.trans (mul_le_mul_of_nonneg_right hr.large_ratio ht.rate)
  refine (mul_le_mul_of_nonneg_right h (base_pos universal_half hN).le).trans ?_
  rw [mul_right_comm (densityRatio _ _), densityRatio_eq hN, mul_assoc (N:ℝ)]
  exact mul_le_mul_of_nonneg_left (finalWeight_density hη hu hN.le ht hr hs) (Nat.cast_nonneg _)

theorem eventually_sandwich :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, ∀ m ≠ 0,
      divisorSum (largeLower η N) m ≤ sieveSetIndicator (largeQ η N) m ∧
        sieveSetIndicator (largeQ η N) m ≤ divisorSum (largeUpper η N) m := by
  filter_upwards [cut_level z_pos.le zero_lt_one
    (by norm_num [zExp] : zExp*1 < 49/100),
    (floor_power_tendsto (by norm_num : (0:ℝ) < 49/100)).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with N hcut h2 hN η m hm
  rw [div_one, Real.rpow_one] at hcut
  have hU (p) (hp : p ∈ largeQ η N) : p < WangSieve.upperLevel N :=
    (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hcut)
  have hL (p) (hp : p ∈ largeQ η N) : p < lowerLevel N :=
    (hU p hp).trans_le (upperLevel_le hN)
  exact ⟨(rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (band_info hp).1)
    hL (h2.trans (upperLevel_le hN))).1,
    (rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (band_info hp).1) hU h2).2⟩

def hasSurvived (N m : ℕ) : Prop := WeakChenS1.survives N ((N:ℝ)^zExp) m

theorem primeSet_covers {N m : ℕ}
    (h : ∀ p ∈ primeSet zExp N, ¬p ∣ m) : hasSurvived N m := by
  intro p hp hb
  obtain ⟨_,hpr,h2,hN⟩ := mem_filter.mp hp
  exact h p (primeSet_mem.mpr ⟨hpr, hpr.odd_of_ne_two (by omega), hN,hb.le⟩)

theorem finalWeight_pointwise (hN : 1 ≤ N) (hη : η < 1/100000)
    (hr : ∀ m ≠ 0, divisorSum (largeLower η N) m ≤ sieveSetIndicator (largeQ η N) m ∧
      sieveSetIndicator (largeQ η N) m ≤ divisorSum (largeUpper η N) m)
    (hs : SeedPair η e N aL aU) {m : ℕ} (hm : m ≠ 0) :
    divisorSum (finalWeight η N aL aU) m ≤ if hasSurvived N m then 1 else 0 := by
  have h := presievedRosser_pointwise (band_disjoint η zExp N)
    _ _ _ _ hs.lower.prime hs.upper.prime largeLower_prime largeUpper_prime
    hm (hs.pointwise m hm) (hr m hm)
  refine h.1.trans ?_
  rw [band_union hN (seed_gap hη), sieveSetIndicator]
  split
  · rename_i hgood
    rw [ite_eq_left (primeSet_covers hgood)]
  · split <;> norm_num

def primeFlag (N p : ℕ) : ℝ :=
  if p ∈ inputs N ∧ hasSurvived N (N-p) then 1 else 0

def count (N : ℕ) : ℝ := ∑ p ∈ range N, primeFlag N p

def normalizedSieve (N : ℕ) : ℝ := count N / WangSieve.H N

private theorem term_bound {N n : ℕ} (hn : n ∈ Ico 1 N) {s : ℕ → ℝ}
    (hs : ∀ m ≠ 0, s m ≤ if hasSurvived N m then 1 else 0) :
    vonMangoldt n * s (N-n) ≤ Real.log N * primeFlag N n +
      (if n.Prime ∧ n ∣ N then Real.log n else 0) +
      (if ¬n.Prime then vonMangoldt n else 0) := by
  have hlt := (mem_Ico.mp hn).2
  have h := hs (N-n) (Nat.sub_ne_zero_of_lt hlt)
  have h1 : s (N-n) ≤ 1 := h.trans (by split <;> norm_num)
  by_cases hp : n.Prime
  · have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg _
    have hNn := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hp.pos)
      (Nat.cast_le (α := ℝ) |>.mpr hlt.le)
    rw [vonMangoldt_apply_prime hp]
    by_cases hd : n ∣ N
    · simpa [primeFlag, inputs, hd, hp] using mul_le_of_le_one_right hl h1
    · by_cases hsur : hasSurvived N (N-n)
      · simpa [primeFlag, inputs, hd, hp, hlt, hsur] using
          (mul_le_of_le_one_right hl h1).trans hNn
      · rw [ite_eq_right hsur] at h
        simpa [primeFlag, hp, hd, hsur] using mul_nonpos_of_nonneg_of_nonpos hl h
  · simpa [primeFlag, inputs, hp] using mul_le_of_le_one_right vonMangoldt_nonneg h1

theorem count_comparison {N : ℕ} (hN : 0 < N) {s : ℕ → ℝ}
    (hs : ∀ m ≠ 0, s m ≤ if hasSurvived N m then 1 else 0) :
    (∑ n ∈ Ico 1 N with Odd n, vonMangoldt n * s (N-n)) ≤
      Real.log N * count N + Real.log N + 2 * Real.sqrt N * Real.log N := by
  have hsum := sum_le_sum (s := (Ico 1 N).filter Odd)
    (fun n hn => term_bound (mem_filter.mp hn).1 hs)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  refine hsum.trans (add_le_add (add_le_add ?_ (WangSieve.prime_divisor_sum hN)) (WangSieve.nonprime_sum hN))
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun n hn => mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2
  · intro n _ _
    unfold primeFlag
    split <;> norm_num

theorem finish_count (h : 1/2 ≤ WangSieve.universal) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℕ → ℝ,
    (∀ m ≠ 0, s m ≤ if hasSurvived N m then 1 else 0) →
    (129020245 / 10000000 : ℝ) * WangSieve.base N ≤
      (∑ n ∈ Ico 1 N with Odd n, vonMangoldt n * s (N-n)) →
    (12902021 / 1000000 : ℝ) ≤ normalizedSieve N := by
  filter_upwards [count_error h, eventually_gt_atTop 1] with N he hN s hs hsum
  have hv := hsum.trans (count_comparison (by omega : 0 < N) hs)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hb := base_pos h hN
  have hH : 0 < WangSieve.H N := by
    have h0 := hb
    rw [WangSieve.base_eq hN] at h0
    exact pos_of_mul_pos_right h0 hl.le
  rw [normalizedSieve, le_div_iff₀ hH]
  apply le_of_mul_le_mul_left _ hl
  rw [← mul_assoc, mul_comm (Real.log _), mul_assoc, ← WangSieve.base_eq hN]
  linarith only [he, hv, hb]

theorem lower_count (hd : Distribution) :
    ∀ᶠ N : ℕ in atTop, Even N → (12902021 / 1000000 : ℝ) ≤ normalizedSieve N := by
  obtain ⟨e, ht⟩ := exists_tolerance
  obtain ⟨η, hη, hη', hseed⟩ := exists_seed_pair ht.pos
  apply eventually_of_block
  filter_upwards [hd η hη hη', eventually_on_block hseed,
    eventually_on_block (eventually_rates ht.pos), eventually_on_block eventually_sandwich,
    eventually_on_block (finish_count universal_half),
    eventually_on_block (eventually_gt_atTop 1)] with k hd' hs hr hupp hf hn N hl hu heven
  have hN := hn N hl
  obtain ⟨aL, aU, ha⟩ := hs N hl
  let w := finalWeight η N aL aU
  have hp : ∀ m ≠ 0, divisorSum w m ≤ if hasSurvived N m then 1 else 0 :=
    fun _ h => finalWeight_pointwise hN.le hη' (hupp N hl η) ha h
  apply hf N hl (divisorSum w) hp
  change (129020245/10000000 : ℝ) * WangSieve.base N ≤ FIGold.upperSum N w
  have hmain := finalWeight_mass hη' hu hN ht (hr N hl) ha
  have herr := hd' N heven hl hu aL aU ha.lower ha.upper
  refine le_trans ?_ herr
  linarith only [hmain]

theorem lower_frozen (hd : Distribution) :
    WeakChenS1.source (100/1149) (12902021/1000000) := by
  intro ε hε
  obtain ⟨N₀,h₀⟩ := Filter.eventually_atTop.1 (lower_count hd)
  exact ⟨N₀,fun N hn hN => (sub_le_self _ hε.le).trans (h₀ N hn hN)⟩

end WeakChenS1.Wang
end

end
