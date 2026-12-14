import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PressureExchange
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ActivationLow
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ReflectionProbes

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Statement.lean -/
section

/- # Arithmetic bound: statement -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor NumberField Primes

/- The arithmetic side of the finite comparison.

As needed for the critical line, following r:bound. For the digit prime,
choose the prices uniformly. As the scale tends to infinity with prime
excess, and with fixed growth parameters (including `C`), the gain per
lane of *any* admissible configuration stays bounded above.

We only target a constant upper bound, not vanishing gain.
See the comparison definitions for minor variations in admissibility
conditions, and `Scale` for the scales and excess used here. -/
def ArithmeticBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (_ : Chebotarev K)
    (Q : DigitPrime K),
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
    ∀ (sa : ScaleParams) (g : Gal(K/ℚ)) (C : ℕ),
    ∃ B : ℝ, ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      gain H J V lows y ≤ B

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Sensor/ProductFormula.lean -/
section

/- # Sensor product formula

Completes the sensor laws. For `Law.pf`:

1. Apply the product formula to all sensors (old and new), with
   intercept penalties (see `Arch.pf_sensor`).
2. Restore the non-uniform penalties using the mask and dummy estimates.
3. Take `t` to infinity.
4. Restore the shifts on old sensors using their charge bound. -/

noncomputable section

/- ## Damping a sensor

Lower *all* intercepts of the mask by an amount `r`, then the
head branch by an extra `p` and the non-row taps of the side branch
by an extra `q`. Estimate the cost of those extra changes using a
`ValidCut` called `d`. We are free to choose `q` sufficiently small.

There are two types of costs.

* Covering the original (uniformly lowered) profile from the damped
  profile, with zero also available. This needs to pay only to
  the right of `d`, since the original mask profile is nonpositive
  further left, and the original profile exceeds the damped by
  at most `p` (when `q ≤ p`). We will apply this via the envelope
  theorem.
* The dummy change. The dummy integrand for a sensor is max of the two
  branches minus the row line. Uniform shifts have no effect. To the
  right of `d`, pay `p`. To the left, the side branch already
  dominated, so pay just `q` (zero on a neighborhood of zero,
  where the unchanged row line dominates). -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped Topology RealInnerProductSpace

namespace Tent

/- Cost paid on a half line. -/
def fee (p d x : ℝ) : ℝ := if d < x then p else 0

lemma fee_nonneg {p : ℝ} (hp : 0 ≤ p) (d x : ℝ) : 0 ≤ fee p d x :=
  ite_nonneg hp le_rfl

@[simp] lemma fee_zero (d x : ℝ) : fee 0 d x = 0 := by simp [fee]

variable {p q d t : ℝ}

private lemma budget_aux {u : Plane} (ht : 0 < t) (hu : ‖u‖ = 1) (hp : 0 ≤ p) (hd : 0 < d) :
    Integrable (fun P => fee p d ⟪u, P⟫) (bose t) ∧
    (∫ P, fee p d ⟪u, P⟫ ∂(bose t)) ≤ p / d := by
  let s := {P | d < ⟪u, P⟫}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
  have h : bose t s = _ := BoseMeasure.mass ht hu hd
  have he : (fun P => fee p d ⟪u, P⟫) = s.indicator (fun _ => p) := by
    ext P; simp [fee, s, Set.indicator]
  rw [he]
  refine ⟨(integrable_indicator_iff hs).mpr
    (integrableOn_const (by rw [h]; exact ENNReal.ofReal_lt_top.ne)), ?_⟩
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, measureReal_def,
    h, ENNReal.toReal_ofReal (BoseMeasure.tail_nonneg ht hd), mul_comm _ p, div_eq_mul_inv p]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [BoseMeasure.tail, div_div, ← one_div]
  apply one_div_le_one_div_of_le hd
  exact (div_le_iff₀ ht).mp (by linarith only [Real.add_one_le_exp (d / t)])

lemma budget (ht : 0 < t) (hp : 0 ≤ p) (hd : 0 < d) :
    Integrable (fun P : Plane => fee p d (P 0)) (bose t) ∧
    (∫ P, fee p d (P 0) ∂(bose t)) ≤ p / d := by
  simpa using budget_aux ht norm_axis hp hd

variable {s : Tent} (r : ℝ) {x : ℝ}

private lemma row_damp : (s.damp r p q).row x = s.row x - max r 0 :=
  Line.lower_apply ..

private lemma f_damp (hp : 0 ≤ p) :
    (s.damp r p q).f x = s.f x - (max r 0 + p) := by
  apply eq_of_forall_ge_iff
  intro
  simp only [f_le, sub_le_iff_le_add, damp, Line.lower_apply, max_eq_left hp]

private lemma g_damp (hq : 0 ≤ q) :
    s.g x ≤ (s.damp r p q).g x + (max r 0 + q) := by
  rw [g_le]
  constructor
  · have h := (s.damp r p q).row_le x
    rw [row_damp] at h
    linarith only [h, hq]
  · intro j
    rw [← sub_le_iff_le_add, ← Line.lower_apply]
    nth_rw 1 [← max_eq_left hq]
    exact (s.damp r p q).side_le x j

/- Cover the uniformly lowered mask with the damped one and a half-line fee. -/
lemma lower_le_damp (hd : s.ValidCut d) (hq : 0 ≤ q) (hqp : q ≤ p) (x : ℝ) :
    (s.lower r).W x ≤ max ((s.damp r p q).W x) 0 + fee p d x := by
  rw [W_lower, fee]
  split_ifs with hx
  · refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    unfold W
    rw [← min_add_add_right, sub_eq_add_neg, ← min_add_add_right]
    apply min_le_min
    · rw [f_damp _ (hq.trans hqp)]
      exact le_of_eq (by ring)
    · linarith only [g_damp (p := p) (s := s) (x := x) r hq, hqp]
  · rw [add_zero]
    exact le_max_of_le_right (sub_nonpos.mpr
      ((hd.nonpos (le_of_not_gt hx)).trans (le_max_right _ _)))

private lemma dummy_formula (s : Tent) (P : Plane) :
    s.mask.dummyProfile P = max (s.f (P 0)) (s.g (P 0)) - s.row (P 0) := by
  have hr : s.mask.row () P = s.row (P 0) := Line.pair_apply ..
  rw [Mask.dummyProfile_apply, Fintype.sum_unique, mask_headProfile, mask_sideProfile,
    mask_profile, hr, W]
  linarith only [min_add_max (s.f (P 0)) (s.g (P 0))]

private lemma row_near (hd : 0 < d) (s : Tent) :
    ∃ η, 0 < η ∧ η ≤ d ∧ ∀ x : ℝ, |x| ≤ η → s.g x ≤ s.row x := by
  have h : ∀ᶠ x in 𝓝 (0 : ℝ), s.g x ≤ s.row x := by
    simp only [g_le, le_refl, true_and, eventually_all]
    intro j
    exact ((s.side j).continuous.continuousAt.eventually_lt
      s.row.continuous.continuousAt (by simpa using s.side_lt j)).mono
        fun _ h => h.le
  obtain ⟨η, hη, hn⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  exact ⟨min η d, lt_min hη hd, min_le_right .., fun x h =>
    hn (by simpa [Metric.mem_closedBall] using (le_min_iff.mp h).1)⟩

private lemma dummy_loss (hd : s.ValidCut d) (hq : 0 ≤ q) (hqp : q ≤ p)
    {η : ℝ} (hn : ∀ x : ℝ, |x| ≤ η → s.g x ≤ s.row x) (P : Plane) :
    s.mask.dummyProfile P - (s.damp r p q).mask.dummyProfile P ≤
      fee p d (P 0) + (fee q η (P 0) + fee q η (-(P 0))) := by
  rw [dummy_formula, dummy_formula, row_damp]
  generalize P 0 = x
  have hp := hq.trans hqp
  have hf := le_max_left ((s.damp r p q).f x) ((s.damp r p q).g x)
  have hg := le_max_right ((s.damp r p q).f x) ((s.damp r p q).g x)
  have hf' := f_damp (s := s) (q := q) (x := x) r hp
  have hg' := g_damp (s := s) (p := p) (x := x) r hq
  have hnn := add_nonneg (fee_nonneg hq η x) (fee_nonneg hq η (-x))
  rcases lt_or_ge d x with hx | hx
  · rw [fee, ite_eq_left hx]
    rcases max_choice (s.f x) (s.g x) with e | e
    · linarith only [e, hf, hf', hnn]
    · linarith only [e, hg, hg', hnn, hqp]
  · rw [fee, ite_eq_right hx.not_gt, zero_add,
      max_eq_right ((s.f_mono hx).trans (hd.2.2.trans (s.g_anti hx)))]
    rcases le_or_gt |x| η with h | h
    · have hr := (s.damp r p q).row_le x
      rw [row_damp] at hr
      linarith only [hn x h, hg, hr, hnn]
    · have hz : q ≤ fee q η x + fee q η (-x) := by
        rcases lt_max_iff.mp h with h | h
        · rw [fee, ite_eq_left h]
          exact le_add_of_nonneg_right (fee_nonneg hq ..)
        · rw [add_comm, fee, ite_eq_left h]
          exact le_add_of_nonneg_right (fee_nonneg hq ..)
      linarith only [hg, hg', hz]

/- Choose affordable positive side penalties. `a` allows factoring out a
shared scaling parameter as in the product formula inequality. -/
lemma exists_damp
    (hd : s.ValidCut d) (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ a * δ ≤ p ∧ ∀ t : ℝ, 0 < t →
      s.mask.dummy t ≤ (s.damp r p (a * δ)).mask.dummy t + 3 * (p / d) := by
  obtain ⟨η, hη, hηd, hn⟩ := row_near hd.1 s
  let q := η * (p / d)
  have hq : 0 < q := mul_pos hη (div_pos hp hd.1)
  have hqp : q ≤ p := by
    unfold q
    calc
      _ ≤ d * (p / d) := mul_le_mul_of_nonneg_right hηd (div_pos hp hd.1).le
      _ = p := mul_div_cancel₀ p hd.1.ne'
  refine ⟨q / a, div_pos hq ha, ?_⟩
  rw [mul_div_cancel₀ q ha.ne']
  refine ⟨hqp, fun t ht => ?_⟩
  obtain ⟨if₁, hf₁⟩ := budget ht hp.le hd.1
  obtain ⟨if₂, hf₂⟩ := budget ht hq.le hη
  have hf₃ := budget_aux ht (u := -axis) (by simp) hq.le hη
  simp only [inner_neg_left, axis_inner] at hf₃
  obtain ⟨if₃, hf₃⟩ := hf₃
  have hi := s.mask.integrable_dummyProfile t
  have hi' := (s.damp r p q).mask.integrable_dummyProfile t
  rw [add_comm, ← sub_le_iff_le_add, Mask.dummy, Mask.dummy,
    ← integral_sub hi hi']
  have h := integral_mono (hi.sub hi')
    (if₁.add (if₂.add if₃)) (dummy_loss r hd hq.le hqp hn)
  rw [integral_add' if₁ (if₂.add if₃), integral_add' if₂ if₃] at h
  have : q / η = p / d := mul_div_cancel_left₀ (p / d) hη.ne'
  exact h.trans (by linarith only [hf₁, hf₂, hf₃, this])

end Tent
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

/- ## Barred limits

Existence by a mask bound uniform over scale `t > 0`. The key
simplification here (as compared to general masks) is that despite
the two potentially unbounded branches, each sensor profile `W`
is actually bounded above. Thus the upper bound suffices for a
**finite** ultralimit.

Also derive monotonicity, convexity, and generic `Charged` from
the mask bounds at fixed `t`. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor Real NumberField MeasureTheory

variable [Mask.Law] {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]

/- Pay half-line fees to change systems, using per-sensor cover
or cover by zero. -/
lemma price_fee
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t)
    (p d : S.I → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i)
    (h : ∀ i, (∀ x, (S.tent i).W x ≤ Tent.fee (p i) (d i) x) ∨
      ∃ τ, T.Has (S.z i) τ ∧ ∀ x,
        (S.tent i).W x ≤ max (τ.W x) 0 + Tent.fee (p i) (d i) x) :
    S.price V P t ≤ T.price V P t + ∑ i, p i / d i := by
  have aux (i : S.I) : ∃ g : PL,
      (T.bose V).Read (Signal.C (S.z i)) g ∧ (S.masks i).profile 0 < g 0 ∧
      ∀ x, (S.masks i).profile x ≤ g x + Tent.fee (p i) (d i) (x 0) := by
    have hz : (T.bose V).Read (Signal.C (S.z i)) 0 := by
      rw [← Pair.pl_zero]
      exact .tap (.center _)
    rcases h i with h | ⟨τ, h, h'⟩
    · exact ⟨0, hz, S.neg i, fun x => by simpa [masks] using h (x 0)⟩
    · refine ⟨_, (Has.read V h).sup hz, (S.neg i).trans_le (le_max_right ..), ?_⟩
      exact fun x => by simpa [masks] using h' (x 0)
  choose g hr hg h using aux
  apply le_trans (Pricing.maskPrice_le_sum P ht V S.neg S.z T.neg T.z hr hg)
  apply add_le_add le_rfl
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hi, hb⟩ := Tent.budget ht (hp i) (hd i)
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => posPart_nonneg _) hi ?_) hb
  exact .of_forall fun x => max_le (sub_le_iff_le_add'.mpr (h i x)) (Tent.fee_nonneg (hp i) _ _)

lemma price_mono
    (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t)
    {S T : Sensors R L}
    (h : ∀ j, (∀ x, (S.tent j).W x ≤ 0) ∨ ∃ t, T.Has (S.z j) t ∧
      ∀ x, (S.tent j).W x ≤ max (t.W x) 0) :
    S.price V P t ≤ T.price V P t := by
  simpa using S.price_fee T V P ht (fun _ => 0) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => zero_lt_one) (by simpa using h)

lemma price_empty
    (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t) :
    empty.price V P t = P.price.center V := by
  have : IsEmpty (empty : Sensors R L).I := inferInstanceAs (IsEmpty Empty)
  exact Pricing.maskPrice_empty P ht V _ _

lemma tendsto_price (S : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    Tendsto (S.price V P) barFilter (𝓝 (S.bar V P)) := by
  choose d hd using fun i => (S.tent i).exists_validCut
  let p (i : S.I) := max (S.tent i).row.b 0
  have bound : Set.Icc (P.price.center V) (P.price.center V + ∑ i, p i / d i)
      ∈ Ultrafilter.map (S.price V P) (Ultrafilter.of atTop) := by
    apply barFilter_pos.mono
    intro t ht
    rw [← price_empty V P ht]
    refine ⟨price_mono V P ht (fun i => Empty.elim i), ?_⟩
    refine S.price_fee _ V P ht p d (fun _ => le_max_right ..) (fun i => (hd i).1) ?_
    refine fun i => .inl (fun x => ?_)
    rw [Tent.fee]
    split_ifs with hx
    · exact ((S.tent i).W_le x).trans (le_max_left ..)
    · exact (hd i).nonpos (le_of_not_gt hx)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ bound
  exact tendsto_nhds_limUnder ⟨x, hx⟩

lemma convex_bar (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    ConvexOn ℝ (Set.Ici 0) (fun r => (S ++ T.lower (fun _ => r)).bar V P) := by
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
  apply le_of_tendsto_of_tendsto (tendsto_price ..)
    (((tendsto_price ..).const_smul a).add ((tendsto_price ..).const_smul b))
  filter_upwards [barFilter_pos] with t ht
  let U := S ++ T
  let c (r : ℝ) : U.I → ℝ := Sum.elim (fun _ => 0) (fun _ => -r)
  have he (r : ℝ) (hr : 0 ≤ r) :
      (S ++ T.lower (fun _ => r)).price V P t =
      P.maskPrice t V (fun i => (U.masks i).shift (c r i)) U.z := by
    apply congrArg (fun M => P.maskPrice t V M U.z)
    funext i
    rcases i with i | i
    · change (S.tent i).mask = (S.tent i).mask.shift 0
      simpa only [Tent.lower_zero, max_self, neg_zero] using (S.tent i).mask_lower 0
    · change ((T.tent i).lower r).mask = (T.tent i).mask.shift (-r)
      rw [Tent.mask_lower, max_eq_left hr]
  have hc (r : ℝ) (hr : 0 ≤ r) (i : U.I) : (U.masks i).profile 0 + c r i < 0 := by
    apply add_neg_of_neg_of_nonpos (U.neg i)
    rcases i with i | i
    · exact le_rfl
    · exact neg_nonpos.mpr hr
  have hc' : c (a • x + b • y) = a • c x + b • c y := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rcases i with i | i <;> simp [c, neg_add_rev, add_comm]
  rw [he _ ((convex_Ici 0) hx hy ha hb hab), he x hx, he y hy, hc']
  exact (Pricing.maskPrice_shift P ht V U.masks U.z).2 (hc x hx) (hc y hy) ha hb hab

private lemma bar_lower
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A)
    (p d : S.I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hd : ∀ i, (S.tent i).ValidCut (d i)) :
    (S ++ T).bar V P - (S.lower p ++ T).bar V P ≤ ∑ i, p i / d i := by
  rw [sub_le_iff_le_add']
  apply le_of_tendsto_of_tendsto (tendsto_price ..)
    ((tendsto_price ..).add_const _)
  filter_upwards [barFilter_pos] with t ht
  refine le_trans (price_fee (S ++ T) (S.lower p ++ T) V P ht
    (Sum.elim p (fun _ => 0)) (Sum.elim d (fun _ => 1))
    (Sum.rec hp fun _ => le_rfl)
    (Sum.rec (fun i => (hd i).1) (fun _ => zero_lt_one)) ?_) ?_
  · rintro (i | i)
    · refine .inr ⟨_, ((S.lower p).has i).inl T, fun x => ?_⟩
      change (S.tent i).W x ≤ max (((S.tent i).lower (p i)).W x) 0 +
        Tent.fee (p i) (d i) x
      rw [Tent.W_lower, max_eq_left (hp i), Tent.fee]
      split_ifs with hx
      · exact sub_le_iff_le_add.mp (le_max_left ..)
      · rw [add_zero]
        exact ((hd i).nonpos (le_of_not_gt hx)).trans (le_max_right ..)
    · refine .inr ⟨_, (T.has i).inr _, fun x => ?_⟩
      simp only [Sum.elim_inr, Tent.fee_zero, add_zero]
      exact le_max_left ..
  · simp [sum_append]

variable {K : Type} [Field K] [NumberField K]

lemma charged_generic (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A) :
    ∃ U, 0 ≤ U ∧ S.Charged V P U := by
  obtain ⟨h, hh, hw⟩ : ∃ h, 0 ≤ h ∧ ∀ i l, WidthLE (S.z i l) h := by
    let f (x : S.I × L × InfinitePlace K) := x.2.2 (S.z x.1 x.2.1)
    obtain ⟨h, h'⟩ := (Set.finite_range f).bddAbove
    refine ⟨max h 0, le_max_right .., fun i l => WidthLE.of_place fun v => ?_⟩
    exact (h' (Set.mem_range_self (i, l, v))).trans
      ((le_max_left h 0).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  choose d hd using fun i => (S.tent i).exists_validCut
  refine ⟨(∑ i, h / d i) + 4 * (∑ i, 1 / d i), ?_,
    fun _ => h, fun _ => 0, d, fun _ => hh, fun _ => le_rfl, hw, hd,
    fun T a ha => ?_⟩
  · exact add_nonneg (Finset.sum_nonneg fun i _ => div_nonneg hh (hd i).1.le)
      (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (hd i).1.le))
  · simpa [Finset.mul_sum, mul_div_assoc] using
      S.bar_lower T V P (fun _ => a * h) d (fun _ => mul_nonneg ha hh) hd

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors

/- ## Product formula -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField Real

variable [Mask.Law]
section
variable {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
    (S : Sensors R L) (V : View Plane L)

private lemma press_eq (P : Pricing R A) {t : ℝ} (ht : 0 < t) :
    (S.bose V).press P t = ↑(S.price V P t + S.dummy t : ℝ) :=
  Pricing.press_maskBose P ht V S.neg S.z

/- Choose side penalties and budget to pay for nonuniform damping. -/
private lemma restore
    (P : Pricing R A) {a : ℝ} (ha : 0 < a)
    (r p d : S.I → ℝ) (hp : ∀ j, 0 < p j) (cut : ∀ j, (S.tent j).ValidCut (d j)) :
    ∃ δ : S.I → ℝ, (∀ j, 0 < δ j) ∧ ∀ t : ℝ, 0 < t →
      let T := S.damp r p (fun j => a * δ j)
      (S.lower r).price V P t + S.dummy t ≤
        T.price V P t + T.dummy t + 4 * ∑ j, p j / d j := by
  choose δ hδ hδ' hd using fun j => Tent.exists_damp (r j)
    (cut j) (hp j) ha
  refine ⟨δ, hδ, ?_⟩
  intro t ht T
  have hdum : S.dummy t ≤ T.dummy t + 3 * ∑ j, p j / d j := by
    unfold dummy
    change (∑ j : S.I, _) ≤ (∑ j : S.I, (T.masks j).dummy t) + _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hd j t ht
  have hprice : (S.lower r).price V P t ≤ T.price V P t + ∑ j, p j / d j := by
    refine price_fee (S.lower r) T V P ht p d (fun j => (hp j).le) (fun j => (cut j).1) ?_
    exact fun j => .inr ⟨_, T.has j,
      Tent.lower_le_damp (r j) (cut j) (mul_pos ha (hδ j)).le (hδ' j)⟩
  linarith only [hdum, hprice]

end

section
variable {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
    {V : View Plane L} {S : Sensors (𝓞 K) L} {M c : ℝ}
    (h R d : S.I → ℝ)
    (hh : ∀ j, 0 ≤ h j + R j)
    (hw : ∀ j l, WidthLE (S.z j l) (h j))
    (cut : ∀ j, (S.tent j).ValidCut (d j))
    {D : Finset (FinPlace K)}
    (hm : M = ∑ v : D, v.val.place.weight)
    (hM : 0 < M) (hc : 0 < c)
include hPF hh hw cut hm hM hc

/- Before limits. Combining the product formula with restoration and cancelling dummies. -/
private lemma pf_price :
    ∃ C : ℝ, ∀ (t : ℝ) (ht : 0 < t),
    ∃ P : ∀ v : D, H.Sample i (c / t) v,
      M * (S.lower (fun j => c / M * (h j + R j))).price V (H.global i) t ≤
        (∑ v : D, v.val.place.weight *
          S.price V ((P v).pricing (div_pos hc ht).le) t) +
          c / t * C + c * (4 * ∑ j, exp (-R j) / d j) := by
  let r j := c / M * (h j + R j)
  let p j := c / M * exp (-R j)
  obtain ⟨δ, hδ, hr⟩ := S.restore V (H.global i) (div_pos hc hM) r p d
    (fun j => mul_pos (div_pos hc hM) (exp_pos _)) cut
  let T := S.damp r p (fun j => c / M * δ j)
  obtain ⟨C, hC⟩ := Arch.pf_sensor S V h R δ hh hδ (fun j l => (hw j l).place) hPF
  refine ⟨C, fun t ht => ?_⟩
  obtain ⟨P, hP⟩ := hC D M c t hm hM hc ht _
    (fun _ Q => S.price V (Q.pricing (div_pos hc ht).le) t + S.dummy t)
    (T.press_eq V (H.global i) ht) (fun _ _ => S.press_eq V _ ht)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hm] at hP
  have hsum : M * (∑ j, p j / d j) = c * ∑ j, exp (-R j) / d j := by
    simp only [p, mul_div_assoc, ← Finset.mul_sum]
    rw [← mul_assoc, mul_div_cancel₀ c hM.ne']
  exact ⟨P, by linear_combination M * hr t ht + hP + 4 * hsum⟩

/- Product formula at barred limits, without old sensors. -/
private lemma pf_bar {B : D → ℝ}
    (hb : ∀ ε > 0, ∀ᶠ t in barFilter,
        ∀ (v : D) (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
          S.price V (p.pricing ht) t ≤ B v + ε) :
    M * (S.lower (fun j => c / M * (h j + R j))).bar V (H.global i) ≤
      (∑ v : D, v.val.place.weight * B v) + c * (4 * ∑ j, exp (-R j) / d j) := by
  obtain ⟨C, hC⟩ := pf_price (V := V) (S := S) hPF h R d hh hw cut hm hM hc
  have hz : Tendsto (fun t => c / t * C) barFilter (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop (tendsto_id.mono_left barFilter_le)
      (a := c)).mul_const C)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [add_right_comm, ← add_zero ((∑ v : D, _) + ε)]
  apply le_of_tendsto_of_tendsto ((tendsto_price ..).const_mul M)
    ((hz.const_add _).add_const _)
  filter_upwards [barFilter_pos, hb _ (div_pos hε hM)] with t ht hb'
  obtain ⟨P, hP⟩ := hC t ht
  apply hP.trans
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  apply le_trans (Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (hb' v _ _) v.val.place.weight_pos.le)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hm, mul_div_cancel₀ ε hM.ne']
  exact le_rfl

end

/- Sensor laws from mask estimates and product formula. -/
theorem law : Law where
  tendsto := tendsto_price
  mono V P _ _ h := le_of_tendsto_of_tendsto (tendsto_price ..) (tendsto_price ..)
    (barFilter_pos.mono fun _ ht => price_mono V P ht h)
  convex := convex_bar
  exists_charged := charged_generic
  pf := by
    intro K A L _ _ _ _ _ H i hPF V S T U h R M c d D B old hh hR hw cut hm hM hc hb
    obtain ⟨h', R', d', hh', hR', hw', cut', pay⟩ := old
    have bound := pf_bar (S := S ++ T) hPF
      (Sum.elim h' (fun _ => h)) (Sum.elim R' (fun _ => R)) (Sum.elim d' d)
      (Sum.rec (fun j => add_nonneg (hh' j) (hR' j)) (fun _ => add_nonneg hh hR))
      (Sum.rec hw' hw) (Sum.rec cut' cut) hm hM hc hb
    let r (_ : T.I) := c / M * (h + R)
    have e :
        (fun j : (S ++ T).I => c / M * (Sum.elim h' (fun _ => h) j +
          Sum.elim R' (fun _ => R) j)) =
        Sum.elim (fun j => c / M * (h' j + R' j)) r := by
      funext j; cases j <;> rfl
    rw [e, lower_append, sum_append] at bound
    simp only [Sum.elim_inl, Sum.elim_inr] at bound
    have paid := mul_le_mul_of_nonneg_left (pay (T.lower r) _ (div_pos hc hM).le) hM.le
    rw [← mul_assoc, mul_div_cancel₀ c hM.ne'] at paid
    linear_combination bound + paid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Gain/Final.lean -/
section

/- # Thermal comparison and conclusion of activation

Given the local cover condition on sensors, price them in two ways: at a
thermal sample and at the cold price in the same field. Concatenate the cheap
auxiliary programs realizing all required virtual tags; apply the local envelope
law, then return along the program path. As the program cost can be made
arbitrarily small this yields the required asymptotic inequality, uniform in
the choice of thermal sample. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter

/- Applying new sensors to the old system, after any coefficient-ring map:
this normalizes only the new ones, so collect dummies of old sensors. -/
private lemma balance [Mask.Law]
    {R R' A L : Type} [CommRing R] [CommRing R'] [Field A] [Finite L] [Nonempty L]
    (S T : Sensors R L) (V : View Plane L) (φ : R →+* R') (P : Pricing R' A)
    {t : ℝ} (ht : 0 < t) :
    ((S.map φ).bose V).normPress P t T.masks (fun j => Signal.C (φ ∘ T.z j)) =
      (↑((S ++ T).price V (P.comp φ) t + S.dummy t) : EReal) := by
  let x : S.I → Signal R' L Empty := fun i => Signal.C (φ ∘ S.z i)
  let y : T.I → Signal R' L Empty := fun i => Signal.C (φ ∘ T.z i)
  have hm : (S ++ T).masks = Sum.elim S.masks T.masks := by
    funext i
    cases i <;> rfl
  have hsig : (fun i => Signal.C (φ ∘ (S ++ T).z i)) = Sum.elim x y := by
    funext i
    cases i <;> rfl
  rw [Sensors.price, ← P.maskPrice_map, EReal.coe_add,
    P.coe_maskPrice ht V (S ++ T).neg, hm, hsig]
  change _ = (Bose.empty R' V).normPress P t (Sum.elim S.masks T.masks) (Sum.elim x y) + _
  rw [Bose.normPress_sum _ _ ht, map_one, finsum_eq_sum_of_fintype]
  simp only [y, Signal.rename_C, Sensors.dummy, EReal.sub_add_cancel]
  rfl

variable {K A : Type} [Field K] [NumberField K] [Field A]

/- Fixed roots and pricing data for a place and thermal coefficient. -/
private lemma datum [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (v : FinPlace K) {c : ℝ} (hc : 0 < c) :
    ∃ D : LocalData v.whole A v.resPrime.val,
      D.beta = c * dLog v.resPrime ∧
      ∀ t > 0, ∀ (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
        D.Admissible t (p.atWhole ht) (H.pricing.comp (i.comp v.whole.subtype)) := by
  have hp := v.resPrime.property
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq
    (-(v.resPrime.val : A)) (Nat.sub_pos_of_lt hp.one_lt)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((v.resPrime.val : A)⁻¹ ^ (v.resPrime.val - 1)) (sq_pos_of_pos hp.pos)
  let D : LocalData v.whole A v.resPrime.val :=
    ⟨c, hc, i.comp v.whole.subtype, π, hπ, s, hs⟩
  refine ⟨D, mul_assoc .., fun t ht p ht' => ?_⟩
  refine ⟨ht, rfl, rfl, rfl, ?_, fun l _ h => p.upper l h⟩
  change Real.log (p.av _) = -(c * _) / _
  have h := p.av_map v.resPrime.val
  rw [map_natCast, FinPlace.abv_resPrime] at h
  rw [h, Real.log_rpow (inv_pos.mpr (by exact_mod_cast hp.pos)), Real.log_inv]
  ring

/- Virtual covers suffice in the envelope comparison. -/
private lemma comparison [Mask.Law] [LocalData.EnvelopeLaw]
    [CharZero A] {L : Type} [Finite L]
    (V : View Plane L) (S T : Sensors (𝓞 K) L)
    (minus : T.I → Tent) (v : FinPlace K) (c : ℝ)
    (D : LocalData v.whole A v.resPrime.val) (hβ : D.beta = c * dLog v.resPrime)
    (cov : ∀ j, Covered S V v c (T.z j) (T.tent j) (minus j)) :
    D.Rel
      (fun P t => ((S.map v.toWhole).bose V).normPress P t T.masks
        (fun j => Signal.C (v.toWhole ∘ T.z j)))
      (fun P t => ((S.map v.toWhole).bose V).normPress P t (fun j => (minus j).mask)
        (fun j => Signal.C (v.toWhole ∘ T.z j))) := by
  intro ε hε
  choose α fin hs using cov
  choose n req δ pos cert geom using hs
  obtain ⟨Y, U, e, path, tags⟩ := Bose.VTag.realize
    (fun i : Σ j, α j => (cert i.1 i.2).2) (half_pos hε)
  have := path.finite
  have cover (j : T.I) :
      D.TagCover U (Signal.C (v.toWhole ∘ T.z j))
        (T.masks j).profile (minus j).mask.profile := by
    choose g htag hr using fun a => tags ⟨j, a⟩
    refine ⟨α j, fin j, n j, g, fun _ => δ j,
      fun a => ⟨(cert j a).1, htag a, pos j⟩, fun P => ?_⟩
    simp only [Sensors.masks, Tent.mask_profile]
    intro hp
    obtain ⟨a, hloss, hgt⟩ := geom j P hp
    refine ⟨a, ?_, hgt _ (hr a)⟩
    rw [hβ, mul_left_comm]
    exact hloss
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have rel := LocalData.EnvelopeLaw.compare D U T.masks (fun j => (minus j).mask)
    (fun j => Signal.C (v.toWhole ∘ T.z j)) (fun _ => .center _) T.neg cover
  filter_upwards [rel (ε / 2) (half_pos hε)] with t h P Q hadm
  rw [← add_halves ε, EReal.coe_add]
  apply Bose.Path.compare path hadm.pos
  simpa using h P Q hadm

/- Thermal comparison via virtual covers and the local envelope law. -/
theorem thermal [Sensors.Law] [Mask.Law] [LocalData.EnvelopeLaw] : Thermal := by
  intro K A L _ _ _ _ _ _ H i V S T minus v c hpos cover ε hε
  let T' := { T with tent := minus }
  let Q := H.pricing.comp (i.comp v.whole.subtype)
  obtain ⟨D, hβ, adm⟩ := datum H i v hpos
  have : CharZero A := charZero_of_injective_ringHom i.injective
  have rel := comparison V S T minus v c D hβ cover
  have lim := Sensors.Law.tendsto (S ++ T') V (H.global i)
  filter_upwards [barFilter_pos, (rel (ε / 2) (half_pos hε)).filter_mono barFilter_le,
    lim.eventually (ge_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))] with t ht cmp hlim p ht'
  have h := cmp (p.atWhole ht') Q (adm t ht p ht')
  rw [balance S T V v.toWhole _ ht] at h
  erw [balance S T' V v.toWhole Q ht] at h
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
  change (S ++ T).price V (p.pricing ht') t + S.dummy t ≤
    (S ++ T').price V (H.global i) t + S.dummy t + ε / 2 at h
  change (S ++ T').price V (H.global i) t ≤ _ + _ at hlim
  change _ ≤ (S ++ T').bar V (H.global i) + ε
  linarith only [h, hlim]

/- Activation inequality, given the sensor, mask, and local comparison laws. -/
theorem law [Sensors.Law] [Mask.Law] [LocalData.EnvelopeLaw] : Law :=
  law_of_thermal thermal

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Transfer/Main.lean -/
section

/- # Transfer theorem proof

Reduce failure to cheaply certify to failure in some virtual spectral algebra.
We build stages from the finite-depth pool construction, and apply compactness. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

open Bose Set

variable {R k L X : Type} [CommRing R] [Field k] {T : Bose R L X}
  {π : R →+* k} {p m : ℕ}
  {D : Set Momentum} {g : Momentum → ℝ}

/- Ask for a failing momentum, subject to the constraint that every point
of a label spectrum should be low on each corresponding certificate. -/
private def problem (T : Bose R L X) (p n : ℕ) (z : L → R)
    (hD : IsCompact D) (hg : ContinuousOn g D) : Problem R L where
  D := D
  closed := hD.isClosed
  z := z
  n := n
  constraint y i P Q := ∀ f, T.Tag p i (Signal.C y) f → P ∈ D ∧ f.eval Q ≤ g P
  closed_constraint y i := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun f => isClosed_iInter fun _ =>
      (hD.isClosed.preimage continuous_fst).isClosed_le
        (f.continuous_eval.comp continuous_snd).continuousOn
        (continuous_coe_real_ereal.comp_continuousOn
          (hg.comp continuousOn_fst (fun _ h => h)))

private lemma stage
    (kernel : ∀ x : R, π x = 0 → (p : R) ∣ x)
    (z : L → R) {n : ℕ} (hn : n ≤ m)
    (hD : IsCompact D) (hg : ContinuousOn g D) (pos : ∀ P ∈ D, 0 < g P)
    (d : ℕ) (C : Finset Cut) (F : Finset (L → R))
    {Y : Type} {U : Bose R L Y} {e : X → Y} (he : T.Embeds U e)
    (bad : ¬ ∃ f, U.Tag p n (Signal.C z) f ∧ ∀ P ∈ D, (g P : EReal) < f.eval P)
    {H : ℝ} (hH : ∀ P ∈ D, g P ≤ H)
    {S : Set (Signal R L Y)} (init : ∀ y ∈ F, Signal.C y ∈ S)
    (c : Chain U C H d S) :
    Nonempty (Stage π m (problem T p n z hD hg) d C F) := by
  -- Extract a point failing all profiles.
  have h₀ : ∃ f, U.Tag p n (Signal.C z) f := ⟨_, .read (.tap (.center z))⟩
  have h := mt (compact_tag hD hg h₀) bad
  push Not at h
  obtain ⟨P, hP, h⟩ := h
  -- Fix that gap for the entire ring.
  let G : Gap π m U := ⟨p, kernel, g P, pos P hP⟩
  have hG : G.G ≤ H := hH P hP
  refine ⟨{
    B := Signal R L Y
    s := G.spectra
    P := P
    mem := hP
    fail := ?_
    respects := ?_
    pool := c.pool
    mono := c.mono
    base := fun y hy => c.start.symm.subset (init y hy)
    operations := fun j hj => (c.step j hj).operations
    split := ?_
    product := ?_
  }⟩
  · change P ∈ G.spec n (Signal.C z)
    intro f hf
    rw [min_eq_left hn] at hf
    exact h f hf
  · intro y i Q hq f hf
    exact ⟨hP, G.bound hq (by simpa using! he.tag hf)⟩
  · intro j hj x hx
    obtain ⟨_, hres, parts⟩ := (c.step j hj).resolve x hx
    exact hres.split parts hG
  · intro j hj x hx y hy i Q hq
    obtain ⟨_, hu, -⟩ := (c.step j hj).resolve x hx
    obtain ⟨_, hv, -⟩ := (c.step j hj).resolve y hy
    exact hu.product hv hG hq

/- Transfer from virtual spectral algebras (our r:interface). -/
theorem transfer : Theorem := by
  intro R k L X _ _ _ T π surj p m kernel z n hn D hD g hg pos test Y _ U e he ε hε
  by_contra fail
  have allStages (d C F) (hc : C.Nonempty) :
      Nonempty (Stage π m (problem T p n z hD hg) d C F) := by
    -- Build pools, starting with the finite set of label requests.
    let S : Set (Signal R L Y) := Signal.C '' (F : Set (L → R))
    have hS : Pool U S :=
      ⟨F.finite_toSet.image _, by rintro _ ⟨y, _, rfl⟩; exact .center y⟩
    obtain ⟨b, hb⟩ := (hD.image_of_continuousOn hg).bddAbove
    have hH : 0 < max b 1 := lt_max_of_lt_right one_pos
    have := hc.to_subtype
    obtain ⟨Z, V, f, path, ⟨c⟩⟩ := build_chain (C := C) hH hε d hS
    -- Any successful certificate here would contradict `fail`.
    refine stage kernel z hn hD hg pos d C F (he.trans path.embeds)
      (fun h => fail ⟨_, _, _, path, h⟩)
      (fun P hP => (hb (mem_image_of_mem g hP)).trans (le_max_left ..)) ?_ c
    intro y hy
    exact ⟨_, mem_image_of_mem _ hy, Signal.rename_C _ _⟩
  obtain ⟨A, φ, P, hP, bad, respects⟩ := compactness surj allStages
  exact test P hP A φ (fun y i f hf Q hlt hq => hlt.not_ge
    (respects y i Q hq f hf).2) bad

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Low/Final.lean -/
section

/- # Low sensors: conclusion

The low sensors give both coverage and, via transfer, the initial
activation tags to be used by the high sensors. Installation cost and
archimedean expenses satisfy the promised bounds by tuning resolution. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

open Momentum Primes Real Set NumberField IsLocalRing
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/- Tag-m certificate by transfer (r:eligible). -/
private lemma eligible (tr : Transfer.Theorem)
    {K : Type} [Field K] [NumberField K]
    {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
    {E ι : Type} [Finite E] [Fintype ι] {n C : ℕ}
    {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K}
    (ha : Admissible Q s C V lows y)
    {S : Sensors (𝓞 K) E} {ρ : ℝ} (hρ : 0 < ρ)
    (hr : ∀ i, Reaches S (lows i) ρ)
    (h : Gal(K/ℚ)) (j : Fin n) :
    High.Eligible s h⁻¹ V S (h • y j) := by
  intro T hT
  refine ⟨ρ, hρ, ?_⟩
  intro v hf hv x hx hℓ
  -- Compact target strip: horizontal coordinate log-close to x
  let I := Icc (exp (log x - ρ)) (exp (log x + ρ))
  let D := Momentum.s ⁻¹' ((fun μ : ℝ => (μ : EReal)) '' I)
  have hc : IsCompact D :=
    ((isCompact_Icc.image continuous_coe_real_ereal).isClosed.preimage continuous_s).isCompact
  let μ (P : Momentum) := P.s.toReal
  have hs : ∀ P ∈ D, P.s = μ P ∧ 0 < μ P ∧ |log (μ P) - log x| ≤ ρ := by
    rintro P ⟨u, hu, e⟩
    unfold μ
    rw [← e, EReal.toReal_coe]
    exact ⟨rfl, mem_log_Icc.mp hu⟩
  have cμ : ContinuousOn μ D := by
    refine EReal.continuousOn_toReal.comp continuous_s.continuousOn ?_
    rintro P ⟨u, -, e⟩
    rw [← e]
    simp
  -- Transfer with gap μ · 3/4
  let gap := fun P => μ P * (3 / 4)
  have hgap (P) (hP : P ∈ D) : 0 < gap P := mul_pos (hs P hP).2.1 (by norm_num)
  apply Bose.VTag.mono (req := fun f => ∀ P ∈ D, ↑(gap P) < f.eval P)
  · refine tr ((T.map v.toWhole).bose V) (residue v.whole) residue_surjective
      (v.resPrime_dvd_whole hf.1) (v.toWhole ∘ (h • y j)) (le_refl s.m)
      D hc gap (cμ.mul continuousOn_const) hgap ?_
    intro P hP
    obtain ⟨he, hp, hd⟩ := hs P hP
    refine pass ha (fun i => (hr i).mono hT) j hf hv he hp hℓ ?_
    have hn : (v.resPrime.val : ℝ) ≠ 0 := by exact_mod_cast v.resPrime.property.ne_zero
    simpa only [mul_comm x, log_mul hn hp.ne', log_mul hn hx.ne', add_sub_add_left_eq_sub]
      using hd
  · intro f hf' Y hY hd
    have := hf' (of Y) ⟨_, mem_log_Icc.mpr ⟨hY, hd⟩, (of_s Y).symm⟩
    simpa only [PL.eval_of, gap, μ, of_s, EReal.toReal_coe, EReal.coe_le_coe_iff,
      mul_comm (Y 0)] using this.le

private lemma ample {n m b : ℝ} (hn : 0 ≤ n) (hm : 1 ≤ m) (hb : 2 ≤ b) :
    b ^ 2 * (n * (m ^ 2 * b ^ 50)) + n ≤ n * (m ^ 2 * b ^ 60) := by
  have hb' : 1 ≤ b := by linarith
  calc
    _ = n * (m ^ 2 * b ^ 52 + 1) := by ring
    _ ≤ n * (m ^ 2 * b ^ 52 * 2) := by
      rw [mul_two]
      gcongr
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) (one_le_pow₀ hb')
    _ ≤ n * (m ^ 2 * b ^ 52 * b ^ 8) := by
      gcongr
      exact hb.trans (le_self_pow₀ hb' (by decide))
    _ = _ := by ring

/- Low sensor law from transfer, sensor and mask results. -/
theorem law [Sensors.Law] [Mask.Law] (tr : Transfer.Theorem) : Law := by
  intro K _ _ Q sa C
  filter_upwards [Scale.tendsto_b_real.eventually
    (Resolution.eventually_tuned (log Q.q) (sa.J * C))] with s hs
  obtain ⟨r, ht⟩ := hs
  have ht' : r.Tuned (log Q.q) ((s.m : ℝ) ^ C) s.b := by
    rw [s.m_eq, Nat.cast_pow, ← pow_mul]
    exact ht
  intro A _ P E ι _ _ _ n V lows y ha
  have hρ := pow_pos r.pos 2
  exact ⟨r.sensors lows, Resolution.cost ht' ha.low P,
    Resolution.charged ht' ha.low P
      (ample (Nat.cast_nonneg n) (by exact_mod_cast s.m_pos) ht'.large),
    fun i => (r.reaches lows i).covers hρ.le,
    eligible tr ha hρ (r.reaches lows)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Tents.lean -/
section

/- # Straight tents for the high sensor batches

Nominal, unbent sensor shapes. The gain argument is responsible for bending,
fragmenting into narrow active sets and applying the activation inequality;
here we just need the bounds for a nominal tent with strictly positive slack. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real

variable (r : Radius) (b : Batch)

private def steep (r : Radius) : ℝ := 4 / r.outer

private lemma steep_pos : 0 < steep r := div_pos (by norm_num) r.outer_pos

private lemma depth_lt : b.stage.depth < steep r :=
  lt_of_le_of_lt b.stage.depth_bounds.2
    ((lt_div_iff₀ r.outer_pos).mpr (by linarith [r.outer_small]))

/- The tent for a batch. -/
def shape : Tent :=
  Tent.near (lt_of_lt_of_le (by norm_num) b.stage.depth_bounds.1)
    (depth_lt r b) b.scale_pos

/- Fixed bound on the site coordinates. -/
def bound : ℝ := 2 * steep r

lemma bound_pos : 0 < bound r := mul_pos (by norm_num) (steep_pos r)

lemma shape_small : (shape r b).Small (bound r) := Tent.near_small ..

variable {r b} {x : ℝ}

private lemma shape_neg (h : r.outer ≤ |log x - b.center|) :
    (shape r b).W x < 0 := by
  by_contra! hn
  have steep' : 2 * b.stage.depth < steep r * r.outer := by
    rw [steep, div_mul_cancel₀ _ r.outer_pos.ne']
    linarith [b.stage.depth_bounds.2]
  rw [← b.log_scale] at h
  exact h.not_gt (Tent.near_support _ _ _ (by linarith [r.outer_small]) steep' hn).2

lemma shape_window (r : Radius) {hi : ℝ} (hhi : b.scale ≤ hi) :
    (shape r b).Window (b.left r) (b.right r) hi := by
  have hl : (shape r b).f (b.left r) < (shape r b).g (b.left r) :=
    Tent.near_left _ _ _ (b.left_lt_scale r)
  have hr : (shape r b).g (b.right r) < (shape r b).f (b.right r) :=
    Tent.near_right _ _ _ (b.scale_lt_right r)
  refine ⟨b.left_pos r, (b.left_lt_scale r).trans (b.scale_lt_right r), ?_, hl, ?_, ?_⟩
  · rw [← min_eq_left hl.le]
    apply shape_neg
    rw [Batch.left, log_exp]
    exact le_abs.mpr (Or.inr (by linarith))
  · rw [← min_eq_right hr.le]
    apply shape_neg
    rw [Batch.right, log_exp]
    exact le_abs.mpr (Or.inl (by linarith))
  · intro s
    refine (Tent.near_peak _ _ _ s).trans_lt (lt_of_lt_of_le ?_ hhi)
    exact mul_lt_of_lt_one_left b.scale_pos (by linarith [b.stage.depth_bounds.2])

private lemma shape_high (hx : x ∈ b.core r) :
    (3 / 4 * b.stage.depth) * x ≤ (shape r b).W x := by
  obtain ⟨hx₀, hx⟩ := Batch.mem_core.mp hx
  rw [← b.log_scale] at hx
  refine le_trans ?_ (Tent.near_reach _ _ _ hx₀ (by linarith [r.inner_small]) hx)
  refine mul_le_mul_of_nonneg_right ?_ hx₀.le
  rw [show steep r * (2 * r.inner) = 8 / 1000 by
    unfold steep Radius.inner
    have := r.outer_pos
    field_simp
    ring]
  linarith [b.stage.depth_bounds.1]

/- Core high enough for extraction. -/
lemma shape_high_core (hx : x ∈ b.core r) :
    1 / 100 * x ≤ (shape r b).W x :=
  le_trans (mul_le_mul_of_nonneg_right (by linarith [b.stage.depth_bounds.1])
    (Batch.mem_core.mp hx).1.le) (shape_high hx)

private lemma shape_low (hx : x ∈ b.window r) :
    (shape r b).W x + b.left r / 100 ≤ (b.stage.depth + 1 / 100) * x := by
  rw [shape, Tent.W_near]
  linarith [hx.1, mul_nonneg (steep_pos r).le (abs_nonneg (x - b.scale))]

/- Strict slack for the low-sensor certificate. -/
lemma shape_low_core (hx : x ∈ b.window r) :
    (shape r b).W x + b.left r / 100 ≤ 3 / 4 * x :=
  (shape_low hx).trans (mul_le_mul_of_nonneg_right (by linarith [b.stage.depth_bounds.2])
    (Batch.mem_window.mp hx).1.le)

/- Strict slack for a certificate provided by an installed sensor at an earlier stage. -/
lemma shape_low_boost {b₀ : Batch} (hback : b₀.stage.CanBack b.stage)
    (hx : 0 < x) {p : ℝ} (hp : 0 < p) (hxp : x * p ∈ b₀.halfCore r)
    {y : ℝ} (hy : y ∈ b.window r) (hnear : |log y - log x| ≤ r.inner / 2) :
    (shape r b).W y + b.left r / 100 ≤ (shape r b₀).W (p * y) / p := by
  have hy₀ := (Batch.mem_window.mp hy).1
  have hcore : p * y ∈ b₀.core r := by
    refine Batch.core_of_near_halfCore hxp (mul_pos hp hy₀) ?_
    rwa [mul_comm p y, log_mul hy₀.ne' hp.ne', log_mul hx.ne' hp.ne', add_sub_add_right_eq_sub]
  refine (shape_low hy).trans ((le_div_iff₀ hp).mpr (le_trans ?_ (shape_high hcore)))
  rw [mul_assoc, mul_comm y p]
  refine mul_le_mul_of_nonneg_right ?_ (mul_pos hp hy₀).le
  unfold Stage.CanBack at hback
  linarith [b₀.stage.depth_bounds.1]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/Bridge.lean -/
section

/- # High sensor theorem

Given low-sensor eligibility and budget bound, obtain coverage for output
extraction at bounded cost per lane.

We show the step hypothesis for the scheduling theorem:

* First translate a numerical surplus into tag gains. Combine the eligibility
  property with backing from earlier batches. Each backing used is a
  certificate at tag one, obtained by Frobenius.
* Now the cost estimate follows from the activation inequality.

The scheduling theorem then gives a successful schedule. Install the sensors
according to this schedule; they provide the coverage as required. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open NumberField Primes OAI.NumberTheory.Transcendence.Tensor

variable {K L : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
  {s : Scale q P} {g : Gal(K/ℚ)}
  {V : View Plane L} {n : ℕ} {S : Sensors (𝓞 K) L} {z : Fin n → L → 𝓞 K}

/- Gain at any new sensor. -/
private lemma gains {h : ℝ} {hist : Hist} {block : Block}
    {boost : Band} {gain lo hi : ℝ}
    (sur : Surplus s (primeWeight g) (primeWeight (1 : Gal(K/ℚ))) h hist block boost gain lo hi)
    {j : Fin n} (he : Eligible s g V S (z j)) {b : Batch} (hb : b ∈ block) :
    Gain.Gains (install (shape (radius P)) z S hist) V (z j) (shape (radius P) b)
      (b.left (radius P)) (b.right (radius P)) (h + gain) := by
  let r := radius P
  let T := install (shape r) z S hist
  obtain ⟨ρ, hρ, cert⟩ := he T (fun _ _ => install_has_old _ _ _)
  refine ⟨min ρ (r.inner / 2), lt_min hρ (half_pos r.inner_pos),
    b.left r / 100, div_pos (b.left_pos r) (by norm_num), ?_⟩
  intro x hx
  have hx₀ := (b.left_pos r).trans_le hx.1
  obtain ⟨D, tag, weight, places⟩ := select_places s.core boost sur.disjoint g s.m x
  refine ⟨D, tag, (sur.enough b hb x hx).trans_eq weight.symm, ?_⟩
  intro v hv
  rcases places v hv with ⟨htag, hp, hf⟩ | ⟨htag, hp, hf⟩
  · -- Low-sensor certificate, tag m.
    have cut := sur.cutoff b hb x hx v.resPrime (.inl hp)
    rw [htag]
    refine ⟨cut.le, ?_⟩
    apply Bose.VTag.mono (@cert v hf cut x hx₀ (s.core.mem_primes.mp hp))
    intro f hcert y hy hnear
    exact (shape_low_core hy).trans
      (hcert y ((b.left_pos r).trans_le hy.1) (le_min_iff.mp hnear).1)
  · -- Earlier high sensor, tag 1.
    rw [htag]
    refine ⟨v.resPrime.property.one_lt.le, ?_⟩
    obtain ⟨b₀, hb₀, hstage, hxp⟩ := sur.backing b hb _ (boost.mem_primes.mp hp)
    have told : T.Has ((1 : Gal(K/ℚ)) • z j) (shape r b₀) := by
      rw [one_smul]
      exact install_has _ z S j hb₀
    apply Bose.VTag.of_tag (told.frobTag V hf)
    intro y hy hnear
    rw [PL.rescale_apply, Tent.mask_profile]
    have hp₀ : 0 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.pos
    exact shape_low_boost hstage hx₀ hp₀ hxp hy (le_min_iff.mp hnear).2

/- Step hypothesis, at any scale at which eligibility and initial charge hold. -/
private lemma step [Sensors.Law] [Gain.Law] [Finite L] [Nonempty L] [NeZero n]
    {A : Type} [Field A] [IsAlgClosed A]
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
    {h : ℝ} (hh : 0 ≤ h) (hz : ∀ j l, WidthLE (z j l) h)
    (ch : S.Charged V (H.global i) (n * budget s))
    (he : ∀ j, Eligible s g V S (z j)) :
    Step s (primeWeight g) (primeWeight (1 : Gal(K/ℚ))) h
      (fun hist => (install (shape (radius P)) z S hist).bar V (H.global i) / n) := by
  intro hist
  -- Budget for installing one more block. Only initially do we need a numerical bound.
  obtain ⟨U, hU, charged, init⟩ : ∃ U, 0 ≤ U ∧
      (install (shape (radius P)) z S hist).Charged V (H.global i) U ∧
      (hist = [] → U / n ≤ budget s) := by
    by_cases e : hist = []
    · subst hist
      refine ⟨n * budget s, by unfold budget; positivity, ch, fun _ => ?_⟩
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)]
    · obtain ⟨U, hU, charged⟩ := Sensors.Law.exists_charged
        (install (shape (radius P)) z S hist) V (H.global i)
      exact ⟨U, hU, charged, fun he => (e he).elim⟩
  refine ⟨U / n, init, ?_⟩
  -- Given a surplus, get gains for every incoming sensor and apply activation.
  intro block boost gain lo hi sur
  let r := radius P
  let T := fresh (shape r) z block
  beta_reduce
  rw [install]
  apply normalize_bound (shape r) z r hU sur.gain_ge (NeZero.pos n) sur.lo_pos sur.hi_pos
    (fun b hb => (sur.bounds b hb).1)
  have mem (k : T.I) : block.get k.1 ∈ block := List.mem_iff_get.mpr ⟨_, rfl⟩
  rw [neg_div]
  exact Gain.Law.activation (T := T) (d := fun k => (block.get k.1).left r)
    (u := fun k => (block.get k.1).right r)
    hPF charged hU hh (by linarith [sur.gain_ge]) sur.hi_pos
    (fun k => hz k.2)
    (fun k => shape_window r (sur.bounds _ (mem k)).2)
    (fun k => gains sur (he k.2) (mem k))

/- Extend the low sensors by high sensors for output extraction. -/
theorem law [Sensors.Law] [Gain.Law] : Law := by
  intro K _ _ cheb q P C
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  refine ⟨bound (radius P), bound_pos _, ?_⟩
  filter_upwards [eventually_schedules C hd] with s hs
  intro h exc ell hell hlog A _ _ H i hPF L _ _ n _ V z S hh hz ch he
  have dens (g : Gal(K/ℚ)) : Density (Module.finrank ℚ K) (primeWeight g) :=
    fun B _ => cheb.band g B
  obtain ⟨hist, covers, cost⟩ := hs (dens h⁻¹) (dens 1) exc (step hPF hh hz ch he)
    (by exact_mod_cast hell) hlog
  refine ⟨install (shape (radius P)) z S hist, fun _ _ => install_has_old _ _ _, ?_, ?_⟩
  · exact covers.install_covers _ _ (shape_small _) (fun _ _ => shape_high_core) _
  · have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
    rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne'] at cost
    exact cost

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Extraction/Statement.lean -/
section

/- # Extraction interface -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
open NumberField OAI.NumberTheory.Transcendence.Tensor

/- Recover low residues and exact outputs from sensors, in the sense of
a bound on the digit-characteristic price of the tensor with all the copies.

Uniformity: the large-`m` bound depends on field, log-width and site
constants and tolerance, not number of lanes, labels, lows, or the
auxiliary prime. Efficiency of the sensors is a separate matter.

Both primes are assumed to come with an appropriate residue price.
No Galois or splitting assumptions are used here. `z` can represent e.g.
the tuple of *already conjugated* outputs. -/
class Law : Prop where
  extract (K : Type) [Field K] [NumberField K]
    (w C ε : ℝ) (hw : 0 ≤ w) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ {A : Type} [Field A] (H : ColdPrice A) (i : K →+* A)
        (Q : DigitPrime K) (J : ColdPrice (ZMod Q.q)),
      IsReduction (H.global i) Q.res J →
      ∀ (p : ℕ) [Fact p.Prime] (ρ : 𝓞 K →+* ZMod p) (J' : ColdPrice (ZMod p)),
      IsReduction (H.global i) ρ J' →
      (m : ℝ) ^ 2 ≤ Real.log p →
      ∀ {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
        (V : View Plane E) (lows : ι → Low Q E) (z : Fin n → E → 𝓞 K)
        (S : Sensors (𝓞 K) E),
      (∀ a, S.Covers (lows a).x Q.q (lows a).v) →
      (∀ j, S.CoversSmall (z j) p (1 / 100) C) →
      (∀ j e, WidthLE (z j e) (w * m)) →
      J.center (V.withFinal lows z) ≤ S.bar V (H.global i) + n * ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Extraction/Amplify.lean -/
section

/- # Shared-index amplification estimate

Work at finite scale. For the desired copy, combine each original system
with a catalyst, then take powers. These are the target labels. The source
labels also have an auxiliary interpolation index (one across the whole
power).

* Source classical information: add copies of the interpolation index
  at the desired site and extremes of the small range, and copy the
  masked output vector (the values `z' = z + c*w`) at the desired site.
* Source masks: then supply the catalyst masks too at no extra cost.
* Decode the target information via interpolation.
* Apply additivity. -/

open OAI.NumberTheory.Transcendence.Tensor Real
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

variable {R K L : Type} [CommRing R] [Field K]

/- A single proposed copy: the system, box data and signal,
site to copy to, bound on relevant sensor sites. -/
structure Lane (R L : Type) [CommRing R] where
  S : Sensors R L
  b : Box R
  w : L → b.W
  s : Plane
  d : ℝ

namespace Lane

variable (r : Lane R L)

variable (P : Pricing R K) (t : ℝ)

section

/- Sensors relevant for recovering the copy, used to define the catalyst. -/
abbrev Relevant :=
  {i : r.S.I // r.S.z i = (fun l => (r.w l : R)) ∧ (r.S.tent i).Small r.d}

def catalyst (i : r.Relevant) := (r.S.tent i).catalyst r.s

theorem catalyst_neg (i : r.Relevant) : (r.catalyst i).profile 0 < 0 :=
  (r.S.tent i).catalyst_neg r.s

/- Price of the independent catalyst system. -/
def catalystPrice :=
  P.maskPrice t ⊥ r.catalyst (fun _ (z : r.b.Z) => (z : R))

end

/- ### Labels -/

private abbrev Target := Fin r.b.B → L × r.b.Z
private abbrev Source := r.Target × r.b.C

private def out (l : r.Target) (i : Fin r.b.B) := r.w (l i).1

private def lines (l : r.Source) (i : Fin r.b.B) :=
  r.b.line (l.1 i).2 l.2 (r.out l.1 i)

variable (V : View Plane L)

private def base : View Plane r.Target := (V.prod ⊥).pow r.b.B

private def src : View Plane r.Source :=
  (r.base V).comap Prod.fst ⊔
    View.copy (-r.d • axis) Prod.snd ⊔
    View.copy (r.d • axis) Prod.snd ⊔
    View.copy r.s Prod.snd ⊔
    View.copy r.s r.lines

private lemma tgt :
    r.base V ⊔ View.copy r.s r.out =
      ((V ⊔ View.copy r.s r.w).prod ⊥).pow r.b.B := by
  refine View.ext fun _ _ _ => ?_
  simp [base, out, funext_iff, forall_and]
  intro
  exact forall_comm

private lemma src_has :
    (r.base V).comap Prod.fst ≤ r.src V ∧
    (r.src V).Has (-r.d • axis) Prod.snd ∧
    (r.src V).Has (r.d • axis) Prod.snd ∧
    (r.src V).Has r.s Prod.snd ∧
    (r.src V).Has r.s r.lines := by
  simp only [← View.copy_le_iff, ← sup_le_iff, ← sup_assoc]
  exact le_rfl

/- ### Masks and prices at the stages of the construction -/

/- Amplified masks and signals: original sensors on the label component.
Also used on source via projection. -/
private def original : Fin r.b.B × r.S.I → Mask :=
  fun i => r.S.masks i.2

private def originalSignal : Fin r.b.B × r.S.I → r.Target → R :=
  fun i l => r.S.z i.2 (l i.1).1

private lemma original_neg (i) : (r.original i).profile 0 < 0 := r.S.neg _

/- Augment by catalyst masks on `Z`. -/
private def combined : Fin r.b.B × (r.S.I ⊕ r.Relevant) → Mask :=
  fun i => Sum.elim r.S.masks r.catalyst i.2

private def combinedSignal : Fin r.b.B × (r.S.I ⊕ r.Relevant) → r.Target → R :=
  fun i l => Sum.elim
    (fun j => r.S.z j ∘ Prod.fst)
    (fun _ (p : L × r.b.Z) => (p.2 : R)) i.2 (l i.1)

private lemma combined_neg (i) : (r.combined i).profile 0 < 0 := by
  rcases i with ⟨_, i|i⟩
  · exact r.S.neg i
  · exact r.catalyst_neg i

variable [Finite L]

private def rawPrice (U : View Plane r.Source) :=
  P.maskPrice t U r.original (fun i => r.originalSignal i ∘ Prod.fst)

private def fullPrice :=
  P.maskPrice t (r.src V) r.combined (fun i => r.combinedSignal i ∘ Prod.fst)

private def finalPrice :=
  P.maskPrice t (r.base V ⊔ View.copy r.s r.out) r.combined r.combinedSignal

variable [Mask.Law] [Nonempty L]
    (hp : ∀ x, P.v x ≤ 1) (hi : Function.Injective P.map)
    {t} (ht : 0 < t)

include ht

private lemma rawPrice_base :
    r.rawPrice P t ((r.base V).comap Prod.fst) = r.b.B * r.S.price V P t := by
  rw [rawPrice, P.maskPrice_fst ht _ r.original_neg, base]
  have h := P.maskPrice_pow ht (V.prod (⊥ : View Plane r.b.Z)) r.S.neg
    (fun i => r.S.z i ∘ Prod.fst) r.b.B
  rw [P.maskPrice_prod_labels ht V _ r.S.neg, Price.center_bot, add_zero] at h
  exact h

private lemma finalPrice_eq :
    r.finalPrice P t V =
      r.b.B * (r.S.price (V ⊔ View.copy r.s r.w) P t + r.catalystPrice P t) := by
  rw [finalPrice, tgt, Sensors.price, catalystPrice,
    ← P.maskPrice_prod ht _ _ r.S.neg _ r.catalyst_neg]
  exact P.maskPrice_pow ht _ (M := Sum.elim r.S.masks r.catalyst)
    (Sum.rec r.S.neg r.catalyst_neg) _ _

include hp in
private lemma rawPrice_src :
    r.rawPrice P t (r.src V) ≤ r.b.B * r.S.price V P t +
      (2 * |r.d| + ‖r.s‖) * log r.b.C.card + r.b.B * (‖r.s‖ * log r.b.Z'.card) := by
  -- Four copy-cost bounds.
  have step {J : Type} [Finite J] {U : View Plane r.Source} {p : Plane} {g : r.Source → J}
      (a : ℝ) (h : r.rawPrice P t U ≤ a) :
      r.rawPrice P t (U ⊔ View.copy p g) ≤ a + ‖p‖ * log (Nat.card J) :=
    (P.maskPrice_copy hp ht U r.original_neg _ p g).trans (add_le_add_left h _)
  rw [src]
  refine le_trans (step _ (step _ (step _ (step _ (r.rawPrice_base P V ht).le)))) ?_
  simp [norm_smul, log_pow]
  exact le_of_eq (by ring)

include hp hi in
private lemma interpolate :
    r.finalPrice P t V ≤ r.fullPrice P t V := by
  classical
  -- Translate the interpolation identity to the coefficient field.
  obtain ⟨D, hD⟩ := exists_decoder (I := Fin r.b.B)
    (f := fun w : r.b.W => P.map w) (hi.comp Subtype.val_injective)
    (s := fun c : r.b.C => P.map c) (hi.comp Subtype.val_injective)
    (fun c h => r.b.zero_notMem_C (by
      have hc : (c : R) = 0 := hi (h.trans (map_zero _).symm)
      rw [← hc]; exact c.2))
    (by simpa using r.b.card)
  obtain ⟨h, _, _, hc, hl⟩ := r.src_has V
  refine P.maskPrice_decode hp ht _ r.combined_neg _ _ _ _ h (fun _ => 1)
    (fun l => D l.2 (fun i => P.map (r.lines l i))) ?_ ?_
  · intro _ _ k
    simp only [hc k, hl k]
  · intro l j
    have hj := hD (r.out l) (fun i => P.map (l i).2) j
    split_ifs at hj ⊢ <;> simpa [lines, Box.line] using hj

omit [Finite L] [Nonempty L] [Mask.Law] ht in
private lemma combined_read (i) :
    ((r.src V).maskBose r.original
      (fun j => r.originalSignal j ∘ Prod.fst)).Read
      (Signal.C (r.combinedSignal i ∘ Prod.fst)) (r.combined i).profile := by
  have h := (r.src V).applied_maskBose r.original
    (fun j => r.originalSignal j ∘ Prod.fst)
  rcases i with ⟨k, i|i⟩
  · exact (h (k, i)).read
  · obtain ⟨_, hn, hp, _, hl⟩ := r.src_has V
    refine i.2.2.read_catalyst (s := r.s) (h (k, i)) (fun l => (l.2 : R))
      (z := fun l => (l.1 k).2) (hn.comp _) (hp.comp _) ?_
    intro x y h
    have hh := congrArg (fun a => ((a k : r.b.Z') : R)) (hl h)
    simpa [originalSignal, i.2.1, lines, out, Box.line] using hh

private lemma full_le :
    r.fullPrice P t V ≤ r.rawPrice P t (r.src V) :=
  P.maskPrice_le_of_read ht _ r.combined_neg _ r.original_neg _ (r.combined_read V)

include hp hi

/- Amplification inequality. One catalyst per copy; the cost for
the interpolation index is incurred only once. -/
lemma amplify :
    r.b.B * (r.S.price (V ⊔ View.copy r.s r.w) P t + r.catalystPrice P t) ≤
      r.b.B * r.S.price V P t + (2 * |r.d| + ‖r.s‖) * log r.b.C.card +
      r.b.B * (‖r.s‖ * log r.b.Z'.card) := by
  rw [← r.finalPrice_eq P V ht]
  exact (r.interpolate P V hp hi ht).trans
    ((r.full_le P V ht).trans (r.rawPrice_src P V hp ht))

end Lane
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Extraction/Residue.lean -/
section

/- # Residue extraction costs

Combine reads at a collection of masks and use Frobenius after reduction. -/

open OAI.NumberTheory.Transcendence.Tensor Filter

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

variable {R L α K : Type} [CommRing R] [Finite α] [Field K]

/- Specialization decreases mask price. -/
lemma IsReduction.maskPrice [Mask.Law] [Finite L] [Nonempty L]
    {P : Pricing R K} {k : Type} [Field k]
    {ρ : R →+* k} {J : ColdPrice k} (h : IsReduction P ρ J)
    {t : ℝ} (ht : 0 < t) (V : View Plane L) {M : α → Mask}
    (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R) :
    (J.pricing.comp ρ).maskPrice t V M x ≤ P.maskPrice t V M x := by
  let := Fintype.ofFinite α
  have h' := (V.maskBose M x).press_le (J.pricing.comp ρ) P t h
  rwa [Pricing.press_maskBose _ ht V hM, P.press_maskBose ht V hM,
    EReal.coe_le_coe_iff, add_le_add_iff_right] at h'

/- Mask profiles at a label signal cover all sufficiently large
horizontal momenta up to contraction by a power. -/
def Reach {R L α : Type} (q : ℕ) (v : ℝ)
    (M : α → Mask) (x : α → L → R) (z : L → R) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (i : α), x i = z ∧
    ∀ p : Plane, p 0 = s / q ^ n → v * p 0 ≤ (M i).profile p

variable {q : ℕ} {v : ℝ} {M : α → Mask} {x : α → L → R} {z : L → R}

private lemma reach_read (h : Reach q v M x z) (hv : 0 < v)
    (ρ : R →+* ZMod q) (V : View Plane L) :
    ∃ (g : PL) (A : ℝ), 0 < A ∧ FrobCover q g (v • axis) A ∧
      (V.maskBose M (fun i => ρ ∘ x i)).Read (Signal.C (ρ ∘ z)) g := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp h
  have : Nonempty {i // x i = z} := by
    obtain ⟨_, i, hi, _⟩ := hs s le_rfl
    exact ⟨⟨i, hi⟩⟩
  let f (i : {i // x i = z}) := (M i).profile
  refine ⟨finSup f, max (v * s) 1, by positivity, ?_, .finSup fun i => ?_⟩
  · intro p hp
    rw [real_inner_smul_left, axis_inner] at hp
    have hsp : s ≤ p 0 :=
      le_of_mul_le_mul_left ((le_max_left ..).trans hp.le) hv
    obtain ⟨n, i, hi, hg⟩ := hs _ hsp
    refine ⟨n, ?_⟩
    rw [real_inner_smul_left, axis_inner]
    refine (hg _ ?_).trans (le_finSup f ⟨i, hi⟩ _)
    simp [div_eq_inv_mul]
  · simpa only [i.property] using V.read_maskBose M (fun j => ρ ∘ x j) i

/- Residue copy at cost inverse in the scale. -/
lemma Reach.copy [Mask.Law] [Finite L] [Nonempty L] [Fact q.Prime]
    (h : Reach q v M x z) (hv : 0 < v)
    (ρ : R →+* ZMod q) (J : ColdPrice (ZMod q))
    (hM : ∀ i, (M i).profile 0 < 0) (V : View Plane L) :
    ∃ c : ℝ, ∀ t : ℝ, 0 < t →
      (J.pricing.comp ρ).maskPrice t (V ⊔ View.copy (v • axis) (ρ ∘ z)) M x ≤
        (J.pricing.comp ρ).maskPrice t V M x + c / t := by
  obtain ⟨g, A, hA, hg, hr⟩ := reach_read h hv ρ V
  refine ⟨A * q, fun t ht => ?_⟩
  rw [← Pricing.maskPrice_map, ← Pricing.maskPrice_map]
  exact J.pricing.maskPrice_frob ht hM hr hA hg

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Extraction/Final.lean -/
section

/- # Extraction

* Residue pressure decreases; the lows are recovered there.
* Catalyst price lower bound via coverage after a *different*
  reduction to a large auxiliary characteristic.
* Cancel the catalyst price and take limits. This recovers one exact
  copy, still in characteristic zero.
* Large-scale box choice gives the final error uniformly.
* Accumulate copies. -/

open OAI.NumberTheory.Transcendence.Tensor NumberField Filter Real
open scoped Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

private lemma bar_error {f g : ℝ → ℝ} {a b c : ℝ}
    (hf : Tendsto f barFilter (𝓝 a))
    (hg : Tendsto g barFilter (𝓝 b))
    (h : ∀ t : ℝ, 0 < t → f t ≤ g t + c / t) : a ≤ b := by
  have h0 : Tendsto (fun t => c / t) barFilter (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.mono_left barFilter_le)
  simpa using le_of_tendsto_of_tendsto hf (hg.add h0)
    (barFilter_pos.mono h)

variable {A L : Type} [Field A]
variable [Mask.Law]

private lemma lows_le [Sensors.Law] [Finite L] [Nonempty L]
    {K : Type} [Field K] [NumberField K]
    {Q : DigitPrime K} {P : Pricing (𝓞 K) A} {J : ColdPrice (ZMod Q.q)}
    (h : IsReduction P Q.res J) (V : View Plane L)
    {ι : Type} [Fintype ι] (lows : ι → Low Q L) (S : Sensors (𝓞 K) L)
    (hc : ∀ i, S.Covers (lows i).x Q.q (lows i).v) :
    J.center (V.withLows lows) ≤ S.bar V P := by
  let P' := J.pricing.comp Q.res
  calc
    _ ≤ S.bar (V.withLows lows) P' := by
      refine ge_of_tendsto (Sensors.Law.tendsto ..) ?_
      exact barFilter_pos.mono fun _ ht => P'.center_le_maskPrice ht _ S.neg _
    _ ≤ S.bar V P' + ∑ _i : ι, 0 := by
      apply View.price_join_le_add (fun W => S.bar W P')
      intro W _ i
      have hr : Reach Q.q (lows i).v S.masks S.z (lows i).x := by
        filter_upwards [hc i] with s hs
        obtain ⟨n, t, ⟨k, hk, rfl⟩, ht⟩ := hs
        refine ⟨n, k, hk, fun p hp => ?_⟩
        simpa [Sensors.masks, hp] using ht
      obtain ⟨c, hc⟩ := Reach.copy hr (lows i).v_pos Q.res J S.neg W
      rw [add_zero]
      exact bar_error (Sensors.Law.tendsto ..) (Sensors.Law.tendsto ..) hc
    _ ≤ S.bar V P := by
      rw [Finset.sum_const_zero, add_zero]
      exact le_of_tendsto_of_tendsto (Sensors.Law.tendsto ..) (Sensors.Law.tendsto ..)
        (barFilter_pos.mono fun _ ht => h.maskPrice ht V S.neg _)

namespace Lane

variable {R : Type} [CommRing R] {P : Pricing R A} (r : Lane R L)
    {q : ℕ} [Fact q.Prime] {ρ : R →+* ZMod q} {J : ColdPrice (ZMod q)}
    (h : IsReduction P ρ J) (hz : Function.Injective (fun z : r.b.Z => ρ z))
    (hs : r.s = finalSite)
    (hc : r.S.CoversSmall (fun l => (r.w l : R)) q (1 / 100) r.d)

include h hz hs hc

private lemma catalyst_lower :
    ∃ c : ℝ, ∀ t : ℝ, 0 < t →
      ‖r.s‖ * log r.b.Z.card ≤ r.catalystPrice P t + c / t := by
  let z : r.b.Z → R := Subtype.val
  have hr : Reach q (1 / 100) r.catalyst (fun _ => z) z := by
    filter_upwards [hc] with s hc
    obtain ⟨n, u, ⟨k, hk, rfl⟩, hm, hw⟩ := hc
    refine ⟨n, ⟨k, hk, hm⟩, rfl, fun p hp => ?_⟩
    rw [catalyst, Tent.catalyst, Mask.profile_cap]
    simpa [hs, finalSite, real_inner_smul_left, hp] using hw
  obtain ⟨c, he⟩ := Reach.copy hr (by norm_num) ρ J r.catalyst_neg ⊥
  refine ⟨c, fun t ht => ?_⟩
  let P' := J.pricing.comp ρ
  calc
    _ = P'.price.center (⊥ ⊔ View.copy finalSite (ρ ∘ z)) := by
      rw [hs, bot_sup_eq, View.copy_injective _ (ρ ∘ z) hz, Price.center_atom]
      simp
    _ ≤ _ := ((P'.center_le_maskPrice ht _ r.catalyst_neg _).trans (he t ht)).trans
      (add_le_add_left (h.maskPrice ht _ r.catalyst_neg _) _)

private lemma copy_le [Sensors.Law] [Finite L] [Nonempty L]
    (hp : ∀ x, P.v x ≤ 1) (hi : Function.Injective P.map)
    (V : View Plane L) (δ : ℝ)
    (hC : log r.b.C.card ≤ r.b.B * δ)
    (hZ : log r.b.Z'.card ≤ log r.b.Z.card + δ) :
    r.S.bar (V ⊔ View.copy r.s r.w) P ≤
      r.S.bar V P + (2 * |r.d| + 2 * ‖r.s‖) * δ := by
  obtain ⟨c, he⟩ := r.catalyst_lower h hz hs hc
  refine bar_error (c := c) (Sensors.Law.tendsto ..)
    ((Sensors.Law.tendsto ..).add_const _) ?_
  intro t ht
  -- Cancel the per-copy catalyst cost.
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < r.b.B by exact_mod_cast r.b.pos)
  linear_combination
    amplify r P V hp hi ht +
    (2 * |r.d| + ‖r.s‖) * hC +
    (r.b.B : ℝ) * ‖r.s‖ * hZ +
    (r.b.B : ℝ) * he t ht

end Lane

/- Extraction theorem. -/
theorem law [Sensors.Law] : Law := by
  constructor
  intro K _ _ w d ε hw _ hε
  let C := 2 * |d| + 2 * ‖finalSite‖
  have hs : 0 < ‖finalSite‖ := by norm_num [finalSite, norm_smul]
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [exists_box K w hw (ε / C) (by positivity)] with m hm
  obtain ⟨b, hb, hz, hlogC, hlogZ⟩ := hm
  intro A' _ H i Q J hQ p hp ρ J' hρ hm E ι _ _ _ n V lows z S hlows hc hw
  have hz' := hz p hp.out.pos hm ρ
  let r (j : Fin n) : Lane (𝓞 K) E :=
    ⟨S, b, (fun e => ⟨z j e, hb _ (hw j e)⟩), finalSite, d⟩
  let u (j : Fin n) := View.copy finalSite (r j).w

  have hj : View.copy finalSite (fun e j => z j e) = View.join u := by
    refine View.ext fun _ _ _ => ?_
    simp [u, r, funext_iff]
    exact forall_comm
  rw [View.withFinal, View.withLows_sup, hj]
  refine (lows_le hQ (V ⊔ View.join u) lows S hlows).trans ?_
  rw [show (n : ℝ) * ε = ∑ _ : Fin n, ε from by simp]
  apply View.price_join_le_add (fun W => S.bar W (H.global i))
  intro W _ j
  rw [← mul_div_cancel₀ ε hC.ne']
  exact (r j).copy_le hρ hz' rfl (hc j) trivAV_le_one
    (i.injective.comp (IsFractionRing.injective (𝓞 K) K)) W _ hlogC hlogZ

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Theorem.lean -/
section

/- # The arithmetic bound

This follows r:bound in the manuscript, in the adjusted context
of our finite comparison. It gives an upper bound of five for
the gain per lane. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor Real

namespace Activation

section

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
  {E ι : Type} {n : ℕ}

private lemma withFinal_conj [Finite ι] (V : View Plane E) (lows : ι → Low Q E)
    (y : Fin n → E → 𝓞 K) (g : Gal(K/ℚ)) :
    V.withFinal lows (g • y) = V.withFinal lows y := by
  refine View.ext fun s e e' => ?_
  simp only [View.withFinal, View.rel_sup, View.rel_copy, funext_iff, Pi.smul_apply,
    smul_left_cancel_iff]

private lemma height_bounds (sa : ScaleParams) (s : Scale Q.q sa) (C : ℕ) :
    let h := High.height s (Module.finrank ℚ K) C
    0 ≤ h ∧ h ≤ (Q.c + C) * s.m := by
  change _ ∧ s.m * Q.c + C * _ ≤ (Q.c + C) * s.m
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  constructor
  · change 0 ≤ s.m * Q.c + C * √(log s.m)
    have := Q.c_pos
    positivity
  · rw [add_mul, mul_comm (s.m : ℝ)]
    gcongr
    exact (Real.sqrt_le_sqrt (Real.log_le_self (by linarith))).trans
      (Real.sqrt_le_self_iff.mpr (.inr hm))

end

private lemma residue {K A : Type} [Field K] [NumberField K] [Field A]
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i) {p : ℕ} [Fact p.Prime]
    (ρ : 𝓞 K →+* ZMod p) :
    ∃ J : ColdPrice (ZMod p), Extraction.IsReduction (H.global i) ρ J :=
  hPF.exists_reduction ρ (ZMod.ringHom_surjective ρ)

/- The bound before existentially quantifying prices or the constant. -/
private theorem estimate [Extraction.Law] (low : LowSensors.Law) (high : High.Law)
    {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    (cheb : Chebotarev K) (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (hPF : H.ProductFormulaAt i)
    (J : ColdPrice (ZMod Q.q)) (hJ : Extraction.IsReduction (H.global i) Q.res J)
    (sa : ScaleParams) (g : Gal(K/ℚ)) (C : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      gain (H.restrict i) J V lows y ≤ 5 := by
  obtain ⟨D, hD, stage⟩ := high K cheb Q.q sa C
  have ext := Extraction.Law.extract K (Q.c + C) D 1
    (add_nonneg Q.c_pos.le (Nat.cast_nonneg _)) hD.le zero_lt_one
  filter_upwards [low Q sa C, stage, Scale.tendsto_m_real.eventually cheb.auxPrime,
    Scale.tendsto_m.eventually ext] with s low' stage' aux ext'
  intro excess E _ _ ι _ n _ V lows y adm
  obtain ⟨p, hp, hp', hs⟩ := aux
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨ρ⟩ := hs.exists_map
  obtain ⟨J', hJ'⟩ := residue hPF ρ

  -- Install low sensors, then sensors on outputs (conjugated).
  obtain ⟨S, hS, hc, cover, cert⟩ := low' (H.global i) adm
  have hz (j : Fin n) (e : E) :
      WidthLE ((g • y) j e) (High.height s (Module.finrank ℚ K) C) :=
    (adm.height j e).map (MulSemiringAction.toRingHom _ _ g)
  obtain ⟨h0, hw⟩ := height_bounds Q sa s C
  obtain ⟨T, hST, cover', hT⟩ := stage' g excess p.val p.property.one_lt hp'
    H i hPF V (g • y) S h0 hz hc (cert g)

  -- Recover the label tensor with final copies.
  have bound := ext' H i Q J hJ p.val ρ J' hJ' hp V lows (g • y) T
    (fun a => (cover a).mono hST) cover' (fun j e => (hz j e).mono hw)
  rw [withFinal_conj] at bound
  rw [gain, H.restrict_center, div_le_iff₀ (by exact_mod_cast NeZero.pos n)]
  change _ ≤ H.center V + _ + _ at hS
  linarith only [hS, hT, bound]

end Activation

open Activation

/- Upper bound on normalized excess price, following `r:bound`. -/
theorem arithmeticBound : ArithmeticBound := by
  have := Mask.law
  have := LocalData.envelope
  have := Sensors.law
  have := Gain.law
  have := Extraction.law
  have low : LowSensors.Law := LowSensors.law Transfer.transfer
  have high : High.Law := High.law
  obtain ⟨H, hPF⟩ := @ColdPrice.exists_pf (AlgebraicClosure ℚ) _ _
    (AlgebraicClosure.isAlgebraic ℚ)
  intro K _ _ _ cheb Q
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨J, hJ⟩ := residue (hPF i) Q.res
  exact ⟨H.restrict i, J, fun sa g C =>
    ⟨5, estimate low high cheb Q H i (hPF i) J hJ sa g C⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
