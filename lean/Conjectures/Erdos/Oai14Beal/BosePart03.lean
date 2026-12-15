import Conjectures.Erdos.Oai14Beal.BosePart01
import Conjectures.Erdos.Oai14Beal.BosePart02
import Conjectures.Erdos.Oai14Beal.ConePart02
import Conjectures.Erdos.Oai14Beal.DegreePart02
import Conjectures.Erdos.Oai14Beal.GaussPart01
import Conjectures.Erdos.Oai14Beal.PowerPricePart01
import Mathlib.MeasureTheory.Integral.Layercake

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Bose/Newton.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.BoseSlice
open Cone Finset Real

variable {L : PriceModel} {X D : Type} {M : Leg L X}
variable {s : ℝ}

private theorem rescue_of_spikes [Costs] [Finite X] (c : Plane)
    (h : ∀ w : X, ∃ g ∈ M.space, L.av (g w) = exp (-s) ∧ ∀ v ≠ w, g v = 0) :
    (Body.tap L c id).FrameLE (M.atSite c) s := by
  choose g hg hnorm hzero using h
  have hne (w : X) : g w w ≠ 0 := L.av.pos_iff.mp (by rw [hnorm]; positivity)
  rw [← Leg.tap_atSite]
  suffices hp : ∀ f ∈ (Leg.tap L (id : X → X)).space, L.scl s • f ∈ M.space by
    simpa using Costs.leg_discount c _ (L.scl_ne_zero s) hp
  intro f hf
  let a (w : X) := (L.scl s / g w w) * f w
  have ha (w : X) : L.av (a w) ≤ 1 := by
    simpa [a, hnorm, map_div₀] using (L.mem_int.mp ((Leg.mem_tap.mp hf).1 w))
  let := Fintype.ofFinite X
  have eq : L.scl s • f = ∑ w, a w • g w := by
    funext v
    rw [Finset.sum_apply, sum_eq_single v]
    · simp only [Pi.smul_apply, smul_eq_mul, a]
      rw [mul_right_comm _ (f v) (g v v), div_mul_cancel₀ _ (hne v)]
    · intro w _ hw
      rw [Pi.smul_apply, hzero w v hw.symm, smul_zero]
    · simp
  rw [eq]
  exact M.space.sum_mem (fun w _ => L.smul_mem (ha w) (hg w))

variable {u : L.K}

private theorem spike (hM : M.Closed) (w : X) [Fintype D]
    (hu : L.av u = exp (-s))
    (t : D → X → L.K)
    (ht : ∀ d, u • t d ∈ M.space)
    (hnorm : ∀ d, L.av (t d w) = 1)
    (hk : ∀ v ≠ w, ∃ d, t d v = 0) :
    ∃ g ∈ M.space, L.av (g w) = exp (-(Fintype.card D * s)) ∧ ∀ v ≠ w, g v = 0 := by
  refine ⟨∏ d, u • t d, hM.subring.prod_mem (fun d _ => ht d), ?_, ?_⟩
  · simp only [Finset.prod_apply, map_prod]
    simp [hnorm, hu, ← exp_nat_mul]
  · intro v hv
    obtain ⟨d, hd⟩ := hk v hv
    simp only [Finset.prod_apply]
    exact prod_eq_zero (mem_univ d) (by simp [hd])

private theorem factor_mem {y : X → L.K} (hy : u • y ∈ M.space)
    {z : L.K} (hz : L.av (u*z) ≤ 1) :
    u • (fun v => y v - z) ∈ M.space := by
  change u • (y - fun _ => z) ∈ _
  rw [smul_sub]
  exact M.space.sub_mem hy (M.const_mem _ hz)

private theorem int_mul (hs : 0 ≤ s) (hu : L.av u = exp (-s))
    {z : L.K} (hz : L.av z ≤ 1) : L.av (u*z) ≤ 1 := by
  rw [map_mul, hu]
  exact (mul_le_of_le_one_left (L.av.nonneg _) (by simpa using hs)).trans hz

variable [Costs]

private theorem rescue_label_id [Finite X] (c : Plane)
    (hs : 0 ≤ s) (hu : L.av u = exp (-s)) {x : X → L.K}
    (hx : ∀ i, L.av (x i) ≤ 1) (hsep : Pairwise fun i j => L.av (x i - x j) = 1) :
    (Body.tap L c id).FrameLE ((Leg.power L (u • x)).atSite c)
      (((Nat.card X : ℝ) - 1) * s) := by
  apply rescue_of_spikes
  intro w
  classical
  let := Fintype.ofFinite X
  have : Nonempty X := ⟨w⟩
  have eq : (Nat.card X : ℝ) - 1 = Fintype.card {v // v ≠ w} := by
    simp [Fintype.card_subtype_compl, Nat.card_eq_fintype_card,
      Nat.cast_sub (show 1 ≤ Fintype.card X from Fintype.card_pos)]
  rw [eq]
  have mem := Leg.mem_power (f := u • x) (fun i => int_mul hs hu (hx i))
  exact spike (Leg.closed_power ..) w hu (fun (i : {v // v ≠ w}) v => x v - x i.val)
    (fun i => factor_mem mem (int_mul hs hu (hx i.val)))
    (fun i => hsep i.property.symm)
    (fun v hv => ⟨⟨v,hv⟩, sub_self _⟩)

theorem rescue_label [Finite X] {Y : Type} [Finite Y] (c : Plane) (f : X → Y)
    (hs : 0 ≤ s) (hu : L.av u = exp (-s)) {x : Y → L.K}
    (hx : ∀ i, L.av (x i) ≤ 1) (hsep : Pairwise fun i j => L.av (x i - x j) = 1) :
    (Body.tap L c f).FrameLE ((Leg.power L (fun z => u * x (f z))).atSite c)
      (((Nat.card Y : ℝ) - 1) * s) := by
  have h := (rescue_label_id c hs hu hx hsep).comap f
  rw [Leg.comap_atSite, Leg.comap_power (f := u • x) (fun i => int_mul hs hu (hx i)), Body.comap_tap] at h
  exact h

omit [Costs] in
theorem atSite_sum {α : Type*} (t : Finset α) (f : α → Leg L X) (c : Plane) :
    (∑ i ∈ t, f i).atSite c = ∑ i ∈ t, (f i).atSite c := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [hi, ih]

variable {m n : ℕ}

theorem rescue_slice (c : Plane)
    (hs : 0 ≤ s) (hu : L.av u = exp (-s)) {x : Fin m → L.K}
    (hx : ∀ i, L.av (x i) ≤ 1) (hsep : Pairwise fun i j => L.av (x i - x j) = 1)
    (k : Fin (n*m+1)) :
    (Body.tap L c id).FrameLE
      (∑ i, (Leg.power L (fun v : Slice m n k => u * x (v.val i))).atSite c)
      (k.val * s) := by
  let y (i) (v : Slice m n k) := x (v.val i)
  let M := ∑ i, Leg.power L (u • y i)
  rw [← atSite_sum]
  apply rescue_of_spikes (M := M)
  intro w
  have mem (i) : u • y i ∈ M.space := by
    have h : Leg.power L (u • y i) ≤ M :=
      single_le_sum (f := fun j => Leg.power L (u • y j)) (by simp) (mem_univ i)
    exact h (Leg.mem_power (fun v => int_mul hs hu (hx (v.val i))))
  have hclosed : M.Closed := Leg.Closed.sum (fun _ _ => Leg.closed_power ..)
  let J := Σ i, Fin (w.val i).val
  have eq : Fintype.card J = k.val := by simp [J, sum_val]
  let lab (j : J) : Fin m := ⟨j.2.val, j.2.isLt.trans (w.val j.1).isLt⟩
  rw [← eq]
  refine spike hclosed w hu (fun j v => y j.1 v - x (lab j))
    (fun j => factor_mem (mem j.1) (int_mul hs hu (hx (lab j)))) ?_ ?_
  · intro j
    exact hsep (Fin.ne_of_gt j.2.isLt)
  · intro v hv
    obtain ⟨i, hi⟩ := descent hv
    exact ⟨⟨i, ⟨_, hi⟩⟩, sub_self _⟩

end OAI.NumberTheory.Beal.BoseSlice

end
end
end

/- OAI/NumberTheory/Beal/Bose/Measure.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Set Filter Real
open scoped Topology

open BoseDist Profile MeasureTheory
open scoped ENNReal

variable {F : ℝ → ℝ} {b s : ℝ}

namespace Radial

private theorem cdf_eq (h : Radial F) (x : ℝ) : cdf F x = deriv F x := by
  rw [cdf, dite_eq_left h.mono_deriv, Monotone.stieltjesFunction_eq]
  exact h.cont_deriv.continuousAt.continuousWithinAt.rightLim_eq

private theorem Ioc_eq (h : Radial F) (x y : ℝ) :
    (cdf F).measure (Ioc x y) = ENNReal.ofReal (deriv F y - deriv F x) := by
  rw [StieltjesFunction.measure_Ioc, h.cdf_eq, h.cdf_eq]

theorem zoom_sum (h : Radial F) {ι : Type*} {G : ι → ℝ → ℝ}
    (hg : ∀ i, Radial (G i)) {s : Finset ι} (e : ∀ x, F x = ∑ i ∈ s, G i x) (b : ℝ) :
    zoom F b = ∑ i ∈ s, zoom (G i) b := by
  have ed (x) : deriv F x = ∑ i ∈ s, deriv (G i) x := by
    rw [funext e]
    exact (HasDerivAt.fun_sum fun i _ => ((hg i).diff x).hasDerivAt).deriv
  have em : (cdf F).measure = ∑ i ∈ s, (cdf (G i)).measure := by
    refine Measure.ext_of_Ioc _ _ (fun x y hxy => ?_)
    simp_rw [Measure.finsetSum_apply, h.Ioc_eq, fun i => (hg i).Ioc_eq]
    rw [ed, ed, ← Finset.sum_sub_distrib]
    exact ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.mpr ((hg i).mono_deriv hxy.le)
  unfold zoom
  split
  · rw [em, Measure.map_finset_sum (by fun_prop)]
  · simp

theorem zoom_add (h : Radial F) {G H : ℝ → ℝ} (hg : Radial G) (hh : Radial H)
    (e : ∀ x, F x = G x + H x) (b : ℝ) :
    zoom F b = zoom G b + zoom H b := by
  let g (i : Bool) := if i then G else H
  have r (i) : Radial (g i) := by cases i; exact hh; exact hg
  simpa [g] using h.zoom_sum (s := Finset.univ) r (by simp [g, e]) b

theorem zoom_mul (F : ℝ → ℝ) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    zoom F (b*t) = (zoom F b).map (fun r => t*r) := by
  unfold zoom
  simp only [mul_pos_iff_of_pos_right ht]
  split
  · rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, ← mul_div_assoc, mul_comm t b]
  · simp

private theorem Iic_eq (h : Radial F) (x : ℝ) :
    (cdf F).measure (Iic x) = ENNReal.ofReal (deriv F x) := by
  rw [StieltjesFunction.measure_Iic (l := 0), sub_zero, h.cdf_eq]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  rw [h.cdf_eq, h.deriv_zero ht]

private theorem pos (h : Radial F) : ∀ᵐ x ∂(cdf F).measure, 0 < x := by
  simp only [ae_iff, not_lt]
  change (cdf F).measure (Iic 0) = 0
  rw [h.Iic_eq, h.deriv_zero le_rfl, ENNReal.ofReal_zero]

theorem zoom_tail (h : Radial F) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    zoom F b (Ici r) < ∞ := by
  unfold zoom
  split
  · rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
    refine lt_of_le_of_lt (measure_mono_ae (t := Iic (b/r)) ?_) (by rw [h.Iic_eq]; simp)
    filter_upwards [h.pos] with x hx hrx
    change x ≤ b/r
    rw [le_div_iff₀ hr, mul_comm]
    exact (le_div_iff₀ hx).mp hrx
  · simp

private theorem hinge_int (h : Radial F) (a : ℝ) :
    Integrable (fun x => max (a - x) 0) (cdf F).measure := by
  apply IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Icc 0 a)
  · exact ContinuousOn.integrableOn_Icc (by fun_prop)
  filter_upwards [h.pos] with x hx ha
  have : a < x := lt_of_not_ge fun e => ha ⟨hx.le, e⟩
  exact max_eq_right (sub_nonpos.mpr this.le)

private theorem hinge_eq (h : Radial F) (a : ℝ) :
    ∫ x, max (a - x) 0 ∂(cdf F).measure = F a := by
  rw [(h.hinge_int a).integral_eq_integral_Ioc_meas_le (M := max a 0)
    (.of_forall fun _ => le_max_right ..) (h.pos.mono fun x hx =>
      max_le_max (sub_le_self a hx.le) le_rfl)]
  have hd (t) : HasDerivAt (fun x => -F (a - x)) (deriv F (a - t)) t := by
    simpa using! ((h.diff _).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub a)).neg
  calc
    _ = ∫ t in Ioc 0 (max a 0), deriv F (a - t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have n (x) : 0 ≤ deriv F x := by
        rw [← h.deriv_zero (min_le_right x 0)]; exact h.mono_deriv (min_le_left x 0)
      rw [show {x | t ≤ max (a-x) 0} = Iic (a-t) by
        ext; simp [not_le.mpr ht.1, le_sub_comm]]
      rw [Measure.real, h.Iic_eq, ENNReal.toReal_ofReal (n _)]
    _ = F a := by
      have hc := h.cont_deriv.comp (continuous_const.sub continuous_id' : Continuous (a - ·))
      rw [← intervalIntegral.integral_of_le (le_max_right ..),
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
            (hc.intervalIntegrable ..)]
      rw [h.nonpos (sub_nonpos.mpr (le_max_left ..))]
      simp

private theorem hinge_id (a x : ℝ) (ht : 0 < s / b) :
    max (a - s / (b/x)) 0 = (s/b) * max (a / (s/b) - x) 0 := by
  rw [mul_max_of_nonneg _ _ ht.le, mul_zero, mul_sub, mul_div_cancel₀ _ ht.ne',
    div_div_eq_mul_div, mul_div_right_comm]

theorem integrable_hinge (h : Radial F) (a b : ℝ) (hs : 0 < s) :
    Integrable (fun r => max (a - s / r) 0) (zoom F b) := by
  unfold zoom
  split
  next hb =>
    rw [integrable_map_measure (by fun_prop) (by fun_prop), Function.comp_def]
    simp_rw [fun x => hinge_id a x (div_pos hs hb)]
    exact (h.hinge_int _).const_mul _
  · simp

theorem integral_hinge (h : Radial F) (a : ℝ) (hb : 0 < b) (hs : 0 < s) :
    ∫ r, max (a - s / r) 0 ∂(zoom F b) = (s/b) * F (a / (s/b)) := by
  rw [zoom, ite_eq_left hb, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [fun x => hinge_id a x (div_pos hs hb)]
  rw [integral_const_mul, h.hinge_eq]

def ν (F : ℝ → ℝ) (b : ℝ) : Measure ℝ :=
  (cdf F).measure.map (fun x => log (x / b))

theorem zoom_eq (h : Radial F) (hb : 0 < b) :
    zoom F b = (ν F b).map (fun x => exp (-x)) := by
  rw [zoom, ite_eq_left hb, ν, Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [h.pos] with x hx
  rw [Function.comp_apply, exp_neg, exp_log (div_pos hx hb), inv_div]

private theorem ν_Ioc (h : Radial F) (hb : 0 < b) (x y : ℝ) :
    ν F b (Ioc x y) = ENNReal.ofReal (deriv F (b * exp y) - deriv F (b * exp x)) := by
  rw [ν, Measure.map_apply (by fun_prop) measurableSet_Ioc, ← h.Ioc_eq]
  apply measure_congr
  filter_upwards [h.pos] with z hz
  change log (z / b) ∈ Ioc x y ↔ z ∈ Ioc (b * exp x) (b * exp y)
  rw [mem_Ioc, mem_Ioc, lt_log_iff_exp_lt (div_pos hz hb), log_le_iff_le_exp (div_pos hz hb),
    lt_div_iff₀' hb, div_le_iff₀' hb]

theorem ν_real (h : Radial F) (hb : 0 < b) {x y} (hxy : x ≤ y) :
    (ν F b).real (Ioc x y) = deriv F (b * exp y) - deriv F (b * exp x) := by
  rw [Measure.real, h.ν_Ioc hb, ENNReal.toReal_ofReal]
  apply sub_nonneg.mpr
  apply h.mono_deriv
  gcongr

theorem ν_le (h : Radial F) (hb : 0 < b) : ν F b ≤ volume := by
  let g x := x - deriv F (b * exp x)
  have gm : Monotone g := by
    intro x y hxy
    have k := h.bound (add_le_add_right hxy (log b))
    rw [exp_add, exp_add, exp_log hb] at k
    unfold g
    linarith
  have gc := continuous_id'.sub (h.cont_deriv.comp (continuous_const.mul continuous_exp :
    Continuous (fun x => b * exp x)))
  let G : StieltjesFunction ℝ :=
    ⟨g, gm, fun _ => gc.continuousAt.continuousWithinAt⟩
  have e : volume = ν F b + G.measure := by
    refine Measure.ext_of_Ioc _ _ fun x y hxy => ?_
    have k := h.mono_deriv (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hxy.le) hb.le)
    rw [volume_Ioc, Measure.add_apply, h.ν_Ioc hb, G.measure_Ioc,
      ← ENNReal.ofReal_add (sub_nonneg.mpr k) (sub_nonneg.mpr (G.mono hxy.le))]
    congr 1
    change y - x = _ + (g y - g x)
    unfold g
    ring
  rw [e]
  intro s
  rw [Measure.add_apply]
  exact le_self_add

theorem negExp_me : MeasurableEmbedding (fun x => exp (-x)) :=
  (continuous_exp.comp continuous_neg).measurableEmbedding
    (exp_injective.comp neg_injective)

theorem negExp_eq : logHaar = volume.map (fun x => exp (-x)) := by
  change volume.map exp = volume.map (exp ∘ Neg.neg)
  rw [← Measure.map_map measurable_exp measurable_neg, Measure.map_neg_eq_self]

theorem zoom_le (h : Radial F) (b : ℝ) : zoom F b ≤ logHaar := by
  by_cases hb : 0 < b
  · rw [h.zoom_eq hb, negExp_eq]
    exact Measure.map_mono (h.ν_le hb) negExp_me.measurable
  · rw [zoom, ite_eq_right hb]
    exact bot_le

end Radial
end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Bose/Laws.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable [Costs] {L : LocalModel B p} {I : Sector} {S T V : Shape} {a c d : Plane}
variable {s s' t : ℝ}

section Pull

theorem pull_query_scale {k : ℝ} {u : B} (hs : 0 ≤ s)
    (hu : u ∈ L.O) (hk : L.av u = Real.exp (-k)) :
    (L.query I S a c s).pull a (fun i => S.scale (L.red i u)) = L.query I S a c (s+k) := by
  have hk0 : 0 ≤ k := by simpa [hk] using L.av_le_one hu
  have ht := add_nonneg hs hk0
  apply eq_of_shift (a := -a)
  rw [Probe.shift_pull, shift_query hs, shift_query ht, add_neg_cancel]
  refine eq_of_test (Probe.tap_le_pull _ _ _) (tap_le_query ht) ?_
  rw [test_pull]
  refine eq_of_realizes
    (realizes_weighted hs (av_scl L s) etype
      (x := fun i x => S.scale (approxStage L i u) (select S x)) ?_)
    (realizes_select ht (score_mul (av_scl L s) hk) etype) ?_
  · filter_upwards [L.eventually_mem_S hu] with i hi x
    rw [S.map_scale, π_select, π_approxStage hi]
  · filter_upwards [L.eventually_mem_S hu] with i hi
    rw [weighted_scale, approxStage_val hi]
    rfl

variable {m n : ℕ}

private theorem realizes_unary (g : Shape.Unary m n S T) (hs : 0 ≤ s) :
    (test ((L.query I T 0 c (n*s)).pull 0 (fun _ => g.f))).Realizes
      (fun _ => (weighted T (L.lab.scl s ^ n) (fun x => g.f (select S x))).atSite c) := by
  rw [test_pull]
  refine realizes_weighted (by positivity) (score_pow (av_scl L s) n) etype ?_
  exact .of_forall fun i x => by rw [g.map_f, π_select]

theorem pull_query_unary_le (g : Shape.Unary m n S T) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) ≤ L.query I S a c (m*s) := by
  have hm : 0 ≤ (m : ℝ)*s := by positivity
  have hn : 0 ≤ (n : ℝ)*s := by positivity
  rw [← Probe.shift_le_shift_iff (a := -a), Probe.shift_pull, shift_query hn,
    shift_query hm, add_neg_cancel]
  refine le_of_test (tap_le_query hm) ((realizes_unary g hs).le
    (realizes_select hm (score_pow (av_scl L s) m) etype) ?_)
  exact .of_forall fun _ => Leg.atSite_mono (weighted_unary_le g (int_scl L hs) _) _

theorem pull_query_unary {g : Shape.Unary m n S T} (hg : g.Reflects) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) = L.query I S a c (m*s) := by
  refine le_antisymm (pull_query_unary_le g hs) ?_
  have hm : 0 ≤ (m : ℝ)*s := by positivity
  have hn : 0 ≤ (n : ℝ)*s := by positivity
  rw [← Probe.shift_le_shift_iff (a := -a), Probe.shift_pull, shift_query hn,
    shift_query hm, add_neg_cancel]
  refine le_of_test (Probe.tap_le_pull _ _ _) ((realizes_select hm
    (score_pow (av_scl L s) m) etype).le (realizes_unary g hs) ?_)
  exact .of_forall fun _ => Leg.atSite_mono (le_weighted_unary hg _ _) _

end Pull

private theorem read_bilin (g : Shape.Bilin S T V) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((L.query I V 0 c (s+t)).read (fun _ z => g.f z.1 z.2) :
      Test L.series I (fun i => S.X (L.R i) × T.X (L.R i))) ≤
        (L.query I S 0 c s).read (fun _ => Prod.fst) ⊔
        (L.query I T 0 c t).read (fun _ => Prod.snd) := by
  refine (realizes_weighted (add_nonneg hs ht) (score_mul (av_scl L s) (av_scl L t)) etype
    (x := fun _ z => g.f (select S z.1) (select T z.2)) ?_).le
      ((realizes_select hs (av_scl L s) etype).sup (realizes_select ht (av_scl L t) etype)) ?_
  · exact .of_forall fun i z => by rw [g.map_f, π_select, π_select]
  · refine .of_forall fun i => ?_
    rw [← Leg.atSite_add]
    exact Leg.atSite_mono (weighted_bilin_le g (int_scl L hs) (int_scl L ht) _ _) _

theorem has_query_bilin {W : World L.series} {x y}
    (g : Shape.Bilin S T V) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : W.Has (L.query I S a c s) x)
    (hy : W.Has (L.query I T a c t) y) :
    W.Has (L.query I V a c (s+t)) (fun i z => g.f (x i z) (y i z)) := by
  rw [has_shift_query hs] at hx
  rw [has_shift_query ht] at hy
  rw [has_shift_query (add_nonneg hs ht)]
  have ha := World.assigns_atom.mpr ⟨hx.typed.pair hy.typed,
    (World.has_tap.mp (hx.mono (tap_le_query hs))).2.pair
    (World.has_tap.mp (hy.mono (tap_le_query ht))).2⟩
  have h := Read.le_iff.mp (read_bilin (I := I) (c := c + -a) g hs ht)
    (W.shift (-a)) (fun i z => (x i z, y i z))
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype] at h
  exact (h ⟨⟨ha, hx⟩, ha, hy⟩).2

variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)} {f : ∀ i, X i → L.R i}

omit [Costs] in
theorem select_id {i : ι B} (x : L.R i) :
    (select Shape.id x).val = L.lift i x := coord_select Shape.id x ()

theorem realizes_ask_lift (hs : 0 ≤ s) (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.ask I 0 c s).read f : Read L.series A).Realizes
      (fun i => (Leg.power L.lab (fun z => L.lab.scl s * L.lift i (f i z))).atSite c) :=
  (realizes_select (S := Shape.id) hs (av_scl L s) hf).congr
    (.of_forall fun _ => by rw [weighted_id]; simp_rw [select_id])

omit [Costs] in
theorem mix_nonneg (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1-t)*s + t*s' :=
  (add_nonneg) (mul_nonneg (sub_nonneg.mpr ht.2) hs) (mul_nonneg ht.1 hs')

theorem interp_ask (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    Read.Interp t ((L.ask I 0 c s).read f : Read L.series A) ((L.ask I 0 d s').read f)
      ((L.ask I 0 ((1-t) • c + t • d) ((1-t)*s + t*s')).read f) := by
  have hm := mix_nonneg hs hs' ht
  refine Read.interp_of_slide (realizes_ask_lift hs hf) (realizes_ask_lift hs' hf)
    (realizes_ask_lift hm hf) (.of_forall fun i => ?_)
  have hb {r} (hr : 0 ≤ r) (z) : L.lab.av (L.lift i (f i z)) ≤ Real.exp r :=
    (L.lift_av _).trans (Real.one_le_exp_iff.mpr hr)
  exact Body.slide_power_scl (L := L.lab) (f := fun z => L.lift i (f i z))
    rfl rfl (hb hs) (hb hs') (hb hm)

private theorem interp_test (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Read.Interp t (test (L.query I S 0 c s)) (test (L.query I S 0 d s'))
      (test (L.query I S 0 ((1-t) • c + t • d) ((1-t)*s + t*s'))) := by
  let := Fintype.ofFinite S.D
  unfold test
  rw [read_coord hs etype, read_coord hs' etype, read_coord (mix_nonneg hs hs' ht) etype]
  refine Read.interp_finset_sup (fun j _ => ?_)
  have eq (w : ℝ) : w*((1-t)*s + t*s') = (1-t)*(w*s) + t*(w*s') := by ring
  rw [eq]
  exact interp_ask (by positivity) (by positivity) ht etype

theorem query_interp (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    L.query I S a ((1-t) • c + t • d) ((1-t)*s + t*s') ≤
      L.query I S a c s ⊔ L.query I S a d s' := by
  have eq : (1-t) • c + t • d + -a = (1-t) • (c + -a) + t • (d + -a) := by
    rw [smul_add, smul_add t d, add_add_add_comm _ ((1-t) • -a), ← add_smul,
      sub_add_cancel, one_smul]
  rw [← Probe.shift_le_shift_iff (a := -a), shift_query (mix_nonneg hs hs' ht),
    Probe.shift_sup, shift_query hs, shift_query hs', add_neg_cancel, eq]
  refine le_of_test ((tap_le_query hs).trans le_sup_left) ?_
  rw [test_sup]
  exact (interp_test hs hs' ht).le_sup ht

theorem ub_tap_read_ask {Y : Type} [Finite Y]
    {f : ∀ i, X i → Y} (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    {x : ∀ i, Y → L.R i}
    (hx : ∀ᶠ i in U B, Pairwise (fun y z => L.av (L.lift i (x i y) - L.lift i (x i z)) = 1))
    (hs : 0 ≤ s) :
    (Read.tap c f : Read L.series A).UB
      ((L.ask I a c s).read (fun i z => x i (f i z)))
      (Asymptotic.const (U B) (((Nat.card Y : ℝ) - 1) * s)) := by
  rw [← Asymptotic.mk_const]
  refine (Read.realizes_tap ..).ub (realizes_query_body (S := Shape.id) hs
    (hf.mono fun i hi => hi.post (x i))) (d := fun _ => ((Nat.card Y : ℝ) - 1) * s) ?_
  filter_upwards [hx] with i hi
  rw [comap_queryBody hs, weighted_id]
  simp_rw [Function.comp_apply, select_id]
  exact (BoseSlice.rescue_label (L := L.lab) c (f i) hs (L.lab.av_scl s)
    (x := fun y => L.lift i (x i y)) (fun _ => L.lift_av _) hi).sandwich le_rfl
      (le_add_of_nonneg_left (Body.nonneg _))

theorem queryLaws (L : LocalModel B p) : L.QueryLaws where
  shift_query := shift_query
  res_query := res_query
  tap_le_query := tap_le_query
  query_le_taps := query_le_taps
  query_floor := query_floor
  query_mono := query_mono
  query_interp := query_interp
  pull_query_scale := pull_query_scale
  pull_query_unary_le := pull_query_unary_le
  pull_query_unary := pull_query_unary
  has_query_coord := has_query_coord
  has_query_bilin := has_query_bilin
  cap_query := cap_query
  realizes_read_ask := realizes_read_ask
  realizes_tap_sup_read_ask := realizes_tap_sup_read_ask
  ub_tap_read_ask := ub_tap_read_ask

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Bose/RadialBounds.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable (L : LocalModel B p)
variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]

abbrev radial (I : Sector) (h s : ℝ) := L.ask I 0 (up h) s

abbrev request (I : Sector) (f : ∀ i, X i → L.R i) (h s : ℝ) : Test L.series I X :=
  (radial L I h s).read f

def testPrice (I : Sector) (f : ∀ i, X i → L.R i) (h s : ℝ) : ℝ :=
  Asymptotic.st (request L I f h s).cost

variable [Costs] {h s : ℝ}

section

variable (I : Sector)

theorem radial_of_nonpos (hh : h ≤ 0) (hs : 0 ≤ s) :
    radial L I h s = Probe.tap 0 := by
  refine le_antisymm ?_ (tap_le_ask hs)
  have hle := query_le_taps (L := L) (I := I) (S := Shape.id) (a := 0) (c := up h) hs
  exact hle.trans (sup_le le_rfl (Probe.tap_mono (by simp [hh])))

theorem request_of_nonpos (f : ∀ i, X i → L.R i) (hh : h ≤ 0) (hs : 0 ≤ s) :
    request L I f h s = ⊥ := by
  rw [request, radial_of_nonpos _ _ hh hs, Probe.read_tap etype, Read.tap_zero]

theorem len_le (h : ℝ) (hs : 0 < s) :
    (radial L I h s).len ≤ Asymptotic.const (U B) (boseCost h s) := by
  rcases le_total h 0 with hh|hh
  · rw [radial_of_nonpos _ _ hh hs.le, Probe.len_tap_zero, boseCost_of_nonpos hh, map_zero]
  rw [← cost_test (tap_le_ask hs.le)]
  have hub : (test (radial L I h s)).UB (Read.tap 0 (fun _ => id))
      (Asymptotic.const (U B) (boseCost h s)) := by
    rw [← Asymptotic.mk_const]
    refine ((realizes_ask_lift hs.le etype).add_tap_zero (fun _ => id)).ub
      (Read.realizes_tap ..) (.of_forall fun i => ?_)
    have hd : dist (0 : Plane) (up h) = h := by simp [up, abs_of_nonneg hh]
    rw [← congrArg (fun d => boseCost d s) hd]
    refine Body.wire_power (L := L.lab) (by simp) hs (fun z => ?_) 0 (up h)
    rw [map_mul, PriceModel.av_scl]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (L.lift_av z)
  simpa using hub.cost

theorem len_radial (h : ℝ) (hs : 0 < s) :
    (radial L I h s).len = Asymptotic.const (U B) (L.pot I h s) := by
  rw [pot, Probe.cap_zero]
  refine (Asymptotic.const_st_of_nonneg ?_ (len_le L I h hs)).symm
  rw [← Probe.cap_zero]
  exact Probe.cap_nonneg (tap_le_ask hs.le)

theorem pot_le (h : ℝ) (hs : 0 < s) : L.pot I h s ≤ boseCost h s := by
  have ht := len_le L I h hs
  rwa [len_radial _ _ h hs, Asymptotic.const_le] at ht

theorem cap_ask_eq (a : Plane) (h : ℝ) (hs : 0 < s) :
    (L.ask I a (a + up h) s).cap a = Asymptotic.const (U B) (L.pot I h s) := by
  rw [cap_eq_len_ask hs.le, add_sub_cancel_left]
  exact len_radial _ _ _ hs

variable (f : ∀ i, X i → L.R i)

theorem request_ub (h : ℝ) (hs : 0 < s) :
    (request L I f h s).UB ⊥ (Asymptotic.const (U B) (L.pot I h s)) := by
  rw [← len_radial _ _ _ hs, ← Probe.cap_zero,
    ← Probe.defect_tap_right (tap_le_ask hs.le)]
  exact Probe.read_ub_bot etype _

theorem cost_request_le (h : ℝ) (hs : 0 < s) :
    (request L I f h s).cost ≤ Asymptotic.const (U B) (L.pot I h s) := by
  simpa using (request_ub L I f h hs).cost

theorem cost_request (h : ℝ) (hs : 0 < s) :
    (request L I f h s).cost = Asymptotic.const (U B) (testPrice L I f h s) :=
  (Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) (cost_request_le L I f h hs)).symm

theorem testPrice_le (h : ℝ) (hs : 0 < s) : testPrice L I f h s ≤ L.pot I h s := by
  have ht := cost_request_le L I f h hs
  rwa [cost_request _ _ _ h hs, Asymptotic.const_le] at ht

theorem testPrice_nonneg (h : ℝ) (hs : 0 < s) : 0 ≤ testPrice L I f h s := by
  rw [← Asymptotic.const_nonneg (u := U B), ← cost_request _ _ _ _ hs]
  exact Read.cost_nonneg _

theorem testPrice_id (h : ℝ) (hs : 0 ≤ s) :
    testPrice L I (fun _ => id) h s = L.pot I h s :=
  congrArg Asymptotic.st ((cost_test (tap_le_ask hs)).trans (Probe.cap_zero _).symm)

theorem pot_nonneg (h : ℝ) (hs : 0 < s) : 0 ≤ L.pot I h s := by
  rw [← testPrice_id _ _ _ hs.le]
  exact testPrice_nonneg _ _ _ _ hs

theorem pot_of_nonpos (hh : h ≤ 0) (hs : 0 < s) : L.pot I h s = 0 :=
  le_antisymm ((pot_le _ _ _ hs).trans_eq (boseCost_of_nonpos hh _))
    (pot_nonneg _ _ _ hs)

theorem pot_anti (h : ℝ) {t} (hs : 0 < s) (ht : s ≤ t) :
    L.pot I h t ≤ L.pot I h s := by
  rw [← Asymptotic.const_le (u := U B), ← len_radial _ _ _ hs, ← len_radial _ _ _ (hs.trans_le ht)]
  exact Probe.len_mono (query_mono (S := Shape.id) hs.le ht (fun _ _ => le_rfl))

variable {t : ℝ}

theorem testPrice_scale_le (h : ℝ) (hs : 0 < s) (ht : 0 < t) (ht1 : t ≤ 1) :
    testPrice L I f (t*h) (t*s) ≤ t * testPrice L I f h s := by
  have hb : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.le, ht1⟩
  have hh : Read.Interp t (request L I f 0 0) (request L I f h s)
      (request L I f (t*h) (t*s)) := by
    simpa [request, radial, up_mul] using interp_ask (L := L) (I := I)
      (c := up 0) (d := up h) (f := f) (le_refl 0) hs.le hb etype
  have ha := hh.cost hb
  rwa [request_of_nonpos _ _ _ le_rfl le_rfl, Read.cost_bot, smul_zero, zero_add,
    cost_request _ _ _ _ (mul_pos ht hs), cost_request _ _ _ _ hs,
    ← Asymptotic.const_mul, Asymptotic.const_le] at ha

theorem pot_scale_le (h : ℝ) (hs : 0 < s) (ht : 0 < t) (ht1 : t ≤ 1) :
    L.pot I (t*h) (t*s) ≤ t * L.pot I h s := by
  rw [← testPrice_id _ _ _ hs.le, ← testPrice_id _ _ _ (mul_pos ht hs).le]
  exact testPrice_scale_le _ _ _ _ hs ht ht1

theorem pot_convex (h k : ℝ) (hs : 0 < s) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    L.pot I ((1-t)*h+t*k) s ≤ (1-t)*L.pot I h s + t*L.pot I k s := by
  have hh := (interp_ask (L := L) (I := I) (c := up h) (d := up k)
    (f := fun _ => id) hs.le hs.le ht etype).cost ht
  rw [← up_mul, ← up_mul, ← up_add, show (1-t)*s+t*s=s by ring] at hh
  have eq (x : ℝ) : ((L.ask I 0 (up x) s).read (fun _ => id) : Test _ I L.R).cost =
      Asymptotic.const (U B) (L.pot I x s) :=
    (cost_test (tap_le_ask hs.le)).trans (len_radial _ _ _ hs)
  rwa [eq, eq, eq, ← Asymptotic.const_mul, ← Asymptotic.const_mul, ← map_add, Asymptotic.const_le] at hh

end

variable {I J : Sector}

theorem res_radial (h : ℝ) (hs : 0 ≤ s) (hj : J ≤ I) :
    (radial L I h s).res J = radial L J h s :=
  res_query hs hj

theorem angular_pot (h : ℝ) (hs : 0 < s) :
    Angular (fun I => L.pot I h s) := by
  intro I J K hI
  have he := (radial L I h s).len_split hI
  rw [res_radial _ _ hs.le hI.left_le, res_radial _ _ hs.le hI.right_le] at he
  simp_rw [len_radial _ _ _ hs, ← map_add] at he
  exact Asymptotic.const_inj.mp he

theorem partition_pot {a} (hp : I.Partition a) (h : ℝ) (hs : 0 < s) :
    L.pot I h s = ∑ J ∈ a, L.pot J h s := by
  rw [← Asymptotic.const_inj (u := U B), ← len_radial _ _ _ hs, Probe.len_partition _ hp, map_sum]
  exact Finset.sum_congr rfl fun _ hj => by
    rw [res_radial _ _ hs.le (hp.le hj), len_radial _ _ _ hs]

variable {G : ι B → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable (f : ∀ i, G i →+ L.R i)

theorem len_pull (I : Sector) (h : ℝ) (hs : 0 < s) :
    ((radial L I h s).pull 0 f).len = Asymptotic.const (U B) (testPrice L I (fun i => f i) h s) := by
  rw [← cost_test (Probe.tap_le_pull _ _ _), test_pull]
  exact cost_request _ _ _ _ hs

theorem angular_testPrice (h : ℝ) (hs : 0 < s) :
    Angular (fun I => testPrice L I (fun i => f i) h s) := by
  intro I J K hI
  have he := ((radial L I h s).pull 0 f).len_split hI
  rw [Probe.res_pull _ _ _ hI.left_le, Probe.res_pull _ _ _ hI.right_le,
    res_radial _ _ hs.le hI.left_le, res_radial _ _ hs.le hI.right_le] at he
  simp_rw [len_pull _ _ _ _ hs, ← map_add] at he
  exact Asymptotic.const_inj.mp he

theorem request_ub_of_range {g : ∀ i, X i → L.R i}
    (hg : ∀ᶠ i in U B, ∀ z, g i z ∈ Set.range (f i)) (h : ℝ) (hs : 0 < s) :
    (request L I g h s).UB ⊥ (Asymptotic.const (U B) (testPrice L I (fun i => f i) h s)) := by
  let x (i z) := Classical.epsilon (fun w => f i w = g i z)
  have hx : ∀ᶠ i in U B, g i = (fun z => f i (x i z)) :=
    hg.mono fun i hi => funext fun z => (Classical.epsilon_spec (hi z)).symm
  rw [request, Probe.read_congr etype hx, ← read_pull _ _ etype,
    ← len_pull _ _ _ _ hs, ← Probe.cap_zero, ← Probe.defect_tap_right (Probe.tap_le_pull _ _ _)]
  exact Probe.read_ub_bot etype _

omit [Costs] in
theorem cost_tap {Y : Type} [Finite Y] [Nonempty Y] (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => id) : Test L.series I (fun _ => Y)).cost =
      Asymptotic.const (U B) (I.mass*h*Real.log (Nat.card Y)) := by
  rw [Read.cost_tap_atom]
  simp [hh, Asymptotic.mk_const]

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Bose/Conservation.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Real Topology
variable [Costs] (L : LocalModel B p) {h s : ℝ}
variable {G : ι B → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {m : ℕ}

section Lower

open BoseSlice Finset

variable (I : Sector) (f : ∀ i, G i →+ L.R i)
variable {x : ∀ i, Fin m → L.R i}
variable (hx : ∀ᶠ i in U B, ∀ j, x i j ∈ Set.range (f i))
variable (hsep : ∀ᶠ i in U B,
  Pairwise fun j k => L.av (L.lift i (x i j) - L.lift i (x i k)) = 1)
include hx hsep

theorem testPrice_lower (hm : 0 < m) (hh : 0 < h) (hs : 0 < s) :
    boseCost (I.mass*h) s - boseCost (I.mass*h) (m*s) ≤ testPrice L I (fun i => f i) h s := by
  refine lower (mul_pos I.mass_pos hh) hs hm (fun n D _ => ?_)
  let lab (j : Fin n) i (w : Slice m n D) := x i (w.val j)
  let r j := request L I (lab j) h s
  have hu (j) : (r j).UB ⊥ (Asymptotic.const (U B) (testPrice L I (fun i => f i) h s)) :=
    request_ub_of_range L f (hx.mono fun _ hi _ => hi _) h hs
  have hup := Read.ub_finset_sup (d := univ) (fun j _ => hu j)
  have ha : (Read.tap (up h) (fun _ => id)).UB (univ.sup r)
      (Asymptotic.const (U B) (D.val*s)) := by
    rw [← Asymptotic.mk_const]
    refine (Read.realizes_tap ..).ub
      (Read.realizes_finset_sup (fun j _ => realizes_ask_lift (f := lab j) hs.le etype)) ?_
    exact hsep.mono fun i hi => rescue_slice (L := L.lab) (up h) hs.le (L.lab.av_scl s)
      (x := fun j => L.lift i (x i j)) (fun _ => L.lift_av _) hi D
  have hfin := (ha.trans hup).cost
  rw [cost_tap L hh.le, sum_const, ← map_nsmul, ← map_add] at hfin
  rw [← Asymptotic.const_le (u := U B)]
  simpa [add_comm] using hfin

end Lower

open Seed

omit [Costs] in
theorem eventually_sep {x : Fin m → B} (hx : ∀ j, x j ∈ L.O)
    (hsep : Pairwise fun j k => L.av (x j - x k) = 1) :
    ∀ᶠ i in U B, Pairwise fun j k =>
      L.av (L.lift i (L.red i (x j)) - L.lift i (L.red i (x k))) = 1 :=
  (eventually_all.mpr (fun j => L.eventually_mem_S (hx j))).mono fun _ hi j k h =>
    L.sep_lift_red (hi j) (hi k) (hsep h)

omit [Costs] in
theorem tends_tail (p : Nat.Primes) (d : ℝ) (hs : 0 < s) :
    Tendsto (fun n => boseCost d (q p n * s)) atTop (𝓝 0) :=
  (boseCost_tendsto_atTop d).comp
    ((tendsto_natCast_atTop_atTop.comp (tends_q p)).atTop_mul_const' hs)

theorem pot_lower (I : Sector) (hh : 0 < h) (hs : 0 < s) :
    boseCost (I.mass*h) s ≤ L.pot I h s := by
  obtain ⟨emb⟩ := L.hasQbar
  rw [← testPrice_id _ _ _ hs.le, ← sub_zero (boseCost _ _)]
  refine le_of_tendsto' (tendsto_const_nhds.sub (tends_tail p (I.mass*h) hs)) fun n => ?_
  exact testPrice_lower L I (fun _ => AddMonoidHom.id _)
    (.of_forall fun _ _ => ⟨_, rfl⟩)
    (eventually_sep L (L.teich_mem emb n) (L.teich_sep emb n)) (NeZero.pos _) hh hs

omit [Costs] in
private theorem tends_lower (hh : 0 < h) (hs : 0 < s) :
    Tendsto (fun I : Sector => boseCost (I.mass*h) s) atTop (𝓝 (boseCost h s)) :=
  tendsto_boseCost (by simpa using tends_mass.mul_const h) tendsto_const_nhds hh hs

theorem tends_pot (h : ℝ) (hs : 0 < s) :
    Tendsto (fun I => L.pot I h s) atTop (𝓝 (boseCost h s)) := by
  rcases le_or_gt h 0 with hh|hh
  · rw [boseCost_of_nonpos hh]
    exact tendsto_const_nhds.congr fun I => (pot_of_nonpos L I hh hs).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tends_lower hh hs) tendsto_const_nhds
    (fun I => pot_lower L I hh hs) (fun I => pot_le L I h hs)

theorem pot_scale_small (I : Sector) (h : ℝ) (hs : 0 < s) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    L.pot I (t*h) (t*s) = t * L.pot I h s := by
  apply le_antisymm (pot_scale_le L I h hs ht ht1)
  have hs' := mul_pos ht hs
  have hlim := ((tends_pot L h hs).const_mul t).sub (tends_pot L (t*h) hs')
  rw [boseCost_scale ht.le, sub_self] at hlim
  exact sub_nonpos.mp ((((angular_pot L h hs).mul t).sub (angular_pot L (t*h) hs')).le_of_tendsto
    (fun J => sub_nonneg.mpr (pot_scale_le L J h hs ht ht1)) (fun _ => le_rfl) hlim I)

theorem pot_scale (I : Sector) (h : ℝ) (hs : 0 < s) {t : ℝ} (ht : 0 < t) :
    L.pot I (t*h) (t*s) = t * L.pot I h s := by
  rcases le_total t 1 with ht1|ht1
  · exact pot_scale_small L I h hs ht ht1
  have he := pot_scale_small L I (t*h) (mul_pos ht hs) (inv_pos.mpr ht)
    (inv_le_one_of_one_le₀ ht1)
  rw [inv_mul_cancel_left₀ ht.ne', inv_mul_cancel_left₀ ht.ne'] at he
  rw [he, mul_inv_cancel_left₀ ht.ne']

theorem pot_curvature (I : Sector) (h k : ℝ) (hs : 0 < s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1-t)*L.pot I h s + t*L.pot I k s - L.pot I ((1-t)*h+t*k) s ≤
      (1-t)*boseCost h s + t*boseCost k s - boseCost ((1-t)*h+t*k) s :=
  ((((angular_pot L h hs).mul _).add ((angular_pot L k hs).mul _)).sub
    (angular_pot L _ hs)).le_of_tendsto (fun J => sub_nonneg.mpr (pot_convex L J h k hs ht))
      (fun _ => le_rfl)
      ((((tends_pot L h hs).const_mul _).add ((tends_pot L k hs).const_mul _)).sub
        (tends_pot L _ hs)) I

theorem testPrice_gap (I : Sector) (f : ∀ i, G i →+ L.R i)
    {x : ∀ i, Fin m → L.R i}
    (hx : ∀ᶠ i in U B, ∀ j, x i j ∈ Set.range (f i))
    (hsep : ∀ᶠ i in U B, Pairwise fun j k => L.av (L.lift i (x i j) - L.lift i (x i k)) = 1)
    (hm : 0 < m) (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - testPrice L I (fun i => f i) h s ≤ boseCost h (m*s) := by
  have hs' : 0 < (m : ℝ)*s := by positivity
  have hlim := (tends_pot L h hs).sub ((tends_lower hh hs).sub (tends_lower hh hs'))
  rw [sub_sub_cancel] at hlim
  exact ((angular_pot L h hs).sub (angular_testPrice L f h hs)).le_of_tendsto
    (fun J => sub_nonneg.mpr (testPrice_le L J _ _ hs))
    (fun J => sub_le_sub le_rfl (testPrice_lower L J f hx hsep hm hh hs)) hlim I

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Bose/Recovery.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {L : LocalModel B p} {I : Sector} {h s t : ℝ}
variable {X Y : ι B → Type}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {f g : ∀ i, X i → L.R i} {r : ∀ i, Y i → L.R i}

theorem request_congr (he : ∀ᶠ i in U B, ∀ z, f i z = g i z) :
    request L I f h s = request L I g h s :=
  Probe.read_congr etype (he.mono fun _ hi => funext hi) _

theorem comap_request (L : LocalModel B p) (I : Sector) (f : ∀ i, X i → L.R i) (h s : ℝ)
    (k : ∀ i, Y i → X i) :
    (request L I f h s).comap k = request L I (fun i z => f i (k i z)) h s :=
  Read.comap_read (.of_forall fun _ => Env.local_atom.mpr Env.typed_atom) etype _

theorem testPrice_equiv (e : ∀ i, Y i ≃ X i) (he : ∀ᶠ i in U B, ∀ z, f i (e i z) = r i z) :
    testPrice L I f h s = testPrice L I r h s := by
  rw [testPrice, testPrice, ← Read.cost_comap (iso_atom I e), comap_request, request_congr he]

theorem request_const (x : ∀ i, L.R i) :
    request L I (fun i (_ : X i) => x i) h s = ⊥ := by
  refine Read.ext fun W y hy => ?_
  rw [request, World.sees_read etype, World.sees_bot]
  exact and_iff_left (W.has_const ..)

theorem request_add (f g : ∀ i, X i → L.R i) :
    request L I (fun i z => f i z + g i z) h s ≤ request L I f h s ⊔ request L I g h s := by
  refine Read.le_iff.mpr fun W x => ?_
  unfold request
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype]
  exact fun hx => ⟨hx.1.1, hx.1.2.add hx.2.2⟩

variable [Costs]

theorem request_mul (f g : ∀ i, X i → L.R i) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    request L I (fun i z => f i z * g i z) h (s+t) ≤ request L I f h s ⊔ request L I g h t := by
  refine Read.le_iff.mpr fun W x => ?_
  unfold request
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype]
  exact fun hx => ⟨hx.1.1, has_query_bilin Shape.mul hs ht hx.1.2 hx.2.2⟩

theorem request_pow (f : ∀ i, X i → L.R i) (hs : 0 ≤ s) (n : ℕ) :
    request L I (fun i z => f i z ^ n) h (n*s) ≤ request L I f h s := by
  induction n with
  | zero =>
    simp only [pow_zero]
    rw [request_const]
    exact bot_le
  | succ n ih =>
    simp_rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (request_mul (fun i z => f i z ^ n) f (by positivity) hs).trans
      (sup_le ih le_rfl)

theorem request_le_tap {Z : ι B → Type} (x : ∀ i, X i → Z i) (y : ∀ i, Z i → L.R i)
    (hs : 0 ≤ s) :
    request L I (fun i z => y i (x i z)) h s ≤ Read.tap (up h) x := by
  refine Read.le_iff.mpr fun W z => ?_
  rw [World.sees_tap, request, World.sees_read etype]
  rintro ⟨hz, ha⟩
  have ht := hz.typed (etype (f := fun i w => y i (x i w)))
  have hle : radial L I h s ≤ Probe.tap 0 ⊔ Probe.tap (up h) :=
    query_le_taps (S := Shape.id) hs
  refine ⟨hz, World.Has.mono ?_ hle⟩
  rw [World.has_sup, World.has_tap, World.has_tap]
  exact ⟨⟨ht, hz.zero.map (fun i w => y i (x i w))⟩, ht, ha.map y⟩

theorem request_scale (f : ∀ i, X i → L.R i) {u : B} (hu : u ∈ L.O)
    (hk : L.av u = Real.exp (-t)) (hs : 0 ≤ s) :
    request L I (fun i z => L.red i u * f i z) h s = request L I f h (s+t) := by
  have hp : (radial L I h s).pull 0 (fun i => AddMonoidHom.mulLeft (L.red i u)) =
      radial L I h (s+t) :=
    pull_query_scale (S := Shape.id) hs hu hk
  unfold request
  rw [← hp, read_pull _ _ etype]
  rfl

section

omit [Costs]

omit [Field B] [CharZero B] [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] in
private theorem atom_prod :
    (fun i => Env.atom I (X i × Y i)) =
      fun i => (Env.atom I (X i)).prod (Env.atom I (Y i)) := by
  funext i
  apply Env.ext; intro J x y
  simp [Prod.ext_iff, imp_and]

theorem cost_request_fst (f : ∀ i, X i → L.R i) :
    (request L I (fun i (z : X i × Y i) => f i z.1) h s).cost = (request L I f h s).cost := by
  rw [← comap_request _ _ _ _ _ (fun _ => Prod.fst), atom_prod]
  exact Read.cost_left ..

private theorem decouple {S : Test L.series I X} {T : Test L.series I Y}
    {R : Test L.series I (fun i => X i × Y i)}
    (ht : T.comap (fun _ => Prod.snd) ≤ R) (D : Test L.series I Y)
    (hs : S.comap (fun _ => Prod.fst) ≤ R ⊔ D.comap (fun _ => Prod.snd)) :
    S.cost + T.cost ≤ R.cost := by
  revert R
  unfold Test
  rw [atom_prod]
  exact fun h₁ h₂ => Read.cost_decouple h₁ D h₂

end

variable {q : ∀ i, X i × Y i → L.R i}

theorem testPrice_joint (hs : 0 < s) (ht : 0 < t)
    (hr : request L I (fun i z => r i z.2) h t ≤ request L I q h s)
    (d : ∀ i, Y i → L.R i)
    (hd : ∀ᶠ i in U B, ∀ z, q i z * d i z.2 = f i z.1) :
    testPrice L I f h s + testPrice L I r h t ≤ testPrice L I q h s := by
  rw [← Asymptotic.const_le (u := U B), map_add, ← cost_request _ _ _ _ hs,
    ← cost_request _ _ _ _ ht, ← cost_request _ _ _ _ hs]
  refine decouple ?_ (request L I d h 0) ?_
  · rwa [comap_request]
  · rw [comap_request, comap_request, ← request_congr hd]
    simpa using request_mul (I := I) (h := h) q (fun i z => d i z.2) hs.le (le_refl 0)

theorem testPrice_recover (hs : 0 < s)
    (d : ∀ i, Y i → L.R i)
    (hd : ∀ᶠ i in U B, ∀ z, q i z * d i z.2 = f i z.1) :
    testPrice L I f h s ≤ testPrice L I q h s := by
  refine (le_add_of_nonneg_right (testPrice_nonneg L I (fun i (_ : Y i) => 0) h hs)).trans
    (testPrice_joint hs hs ?_ d hd)
  rw [request_const]
  exact bot_le

theorem testPrice_noise (hs : 0 < s) (ht : 0 < t)
    (g : ∀ i, X i × Y i → L.R i) {u : B}
    (hu : u ∈ L.O) (hk : L.av u = Real.exp (-t))
    (hq : ∀ᶠ i in U B, ∀ z, q i z = f i z.1 + L.red i u * g i z) :
    testPrice L I q h s ≤ testPrice L I f h s + boseCost h t := by
  have ha : request L I q h s ≤
      request L I (fun i z => f i z.1) h s ⊔ request L I g h (s+t) := by
    rw [request_congr hq, ← request_scale g hu hk hs.le]
    exact request_add _ _
  have hb := ((request_ub L I g h (add_pos hs ht)).sup_left _).mono ha le_rfl
  have hc := hb.cost
  rw [sup_bot_eq, cost_request_fst, cost_request _ _ _ _ hs,
    cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le] at hc
  exact hc.trans (add_le_add le_rfl ((pot_anti L I h ht (le_add_of_nonneg_left hs.le)).trans
    (pot_le _ _ _ ht)))

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Bose/Slot.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Real Topology Seed

variable [Costs] (L : LocalModel B p) (I : Sector) {h s : ℝ}
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (emb : A →+* B) (n : ℕ)

abbrev teichLabel (i : ι B) (z : Fin (q p n)) : L.R i :=
  L.red i (emb (teich A z))

abbrev slotLabel (i : ι B) (z : Fin (q p n)) : L.R i :=
  L.red i (emb (slot A z))

private theorem teich_aux (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - boseCost h (q p n * s) ≤
      testPrice L I (teichLabel L emb n) h s + boseCost h (-log (L.av p.val)) := by
  obtain ⟨e, he⟩ := L.teich_extn emb n
  have ha := testPrice_gap L I (fun i => (e i).f) (x := teichLabel L emb n)
    (he.mono fun _ hi => hi.1)
    (eventually_sep L (L.teich_mem emb n) (L.teich_sep emb n)) (NeZero.pos _) hh hs
  refine (sub_le_comm.mp ha).trans ?_
  rw [testPrice_equiv (fun i => (e i).equiv) (.of_forall fun _ _ => rfl)]
  refine testPrice_noise hs (neg_pos.mpr (log_neg L.av_p_pos L.av_p_lt))
    (fun i z => (e i).noise z.2) (natCast_mem L.O p.val)
    (by rw [neg_neg, exp_log L.av_p_pos]) ?_
  filter_upwards [he] with i hi z
  rw [red_natCast]
  exact hi.2 z.1 z.2

theorem teich_bound (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - boseCost h (q p n * s) ≤ testPrice L I (teichLabel L emb n) h s := by
  let k := -log (L.av p.val)
  have hk : 0 < k := neg_pos.mpr (log_neg L.av_p_pos L.av_p_lt)
  rw [← add_zero (testPrice ..)]
  apply ge_of_tendsto (tendsto_const_nhds.add (boseCost_tendsto_atTop h))
  filter_upwards [eventually_ge_atTop k] with r hr
  let t := k / r
  have ht : 0 < t := div_pos hk (hk.trans_le hr)
  have ht1 : t ≤ 1 := (div_le_one (hk.trans_le hr)).mpr hr
  have ha := teich_aux L I emb n (mul_pos ht hh) (mul_pos ht hs)
  have ht' : t*r = -log (L.av p.val) := div_mul_cancel₀ _ (hk.trans_le hr).ne'
  rw [pot_scale _ _ _ hs ht, mul_left_comm (q p n : ℝ) t, ← ht',
    boseCost_scale ht.le, boseCost_scale ht.le] at ha
  rw [← mul_le_mul_iff_of_pos_left ht, mul_sub, mul_add]
  exact ha.trans (add_le_add (testPrice_scale_le _ _ _ _ hs ht ht1) le_rfl)

section Bit

omit [Costs]
variable {m : ℕ} [NeZero m]

private def bit (z : Fin m) : Bool := decide (z = 0)

private def fee (m : ℕ) (b : Bool) : ℝ :=
  if b then log m else 1 / ((m : ℝ) - 1)

omit [NeZero m] in
private theorem fee_budget (hm : 1 < m) (a : Finset Bool) :
    ∑ b ∈ a, exp (-fee m b) ≤ 1 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ a)
    (fun _ _ _ => (exp_pos _).le)).trans ?_
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by positivity
  have hb : exp (-(1 / ((m : ℝ) - 1))) ≤ ((m : ℝ) - 1) / m := by
    rw [exp_neg, inv_le_comm₀ (by positivity) (div_pos (by linarith) hm0), inv_div]
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_add_one (by linarith)]
    gcongr
    linarith
  rw [Fintype.sum_bool]
  change exp (-log m) + exp (-(1 / ((m : ℝ)-1))) ≤ 1
  rw [exp_neg, exp_log hm0, ← one_div]
  refine (add_le_add le_rfl hb).trans ?_
  rw [← add_div, div_le_one hm0]
  linarith

open Finset

private theorem fee_sum (hm : 1 < m) :
    ∑' (z : Fin m), fee m (bit z) = log m + 1 := by
  rw [tsum_fintype, ← add_sum_erase _ _ (mem_univ 0)]
  refine congrArg₂ (· + ·) (by simp [bit, fee]) ?_
  rw [sum_congr (g := fun _ => 1 / ((m : ℝ)-1)) rfl
      (fun i hi => by simp [fee, bit, (mem_erase.mp hi).1]),
    sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hm.le, Nat.cast_one, one_div,
    mul_inv_cancel₀ (sub_pos.mpr (by exact_mod_cast hm : 1 < (m : ℝ))).ne']

theorem bitFee_nonneg (m : ℕ) (hm : 1 ≤ m) : 0 ≤ bitFee m := by
  have hl : 0 ≤ log m := log_nonneg (by exact_mod_cast hm)
  unfold bitFee
  positivity

private theorem fee_bound (hm : 1 < m) (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => bit) : Test L.series I (fun _ => Fin m)).Bound ⊥
      (Asymptotic.const (U B) (h * bitFee m)) := by
  have ha := Read.tap_bound (L := L.series) (I := I) (f := fun _ => bit (m := m))
    (up h) 0 etype (fun _ => fee m)
    (.of_forall fun _ a _ => fee_budget hm a)
  simp only [Read.tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hh, Sector.width_const,
    fee_sum hm, Nat.card_fin, Asymptotic.mk_const] at ha
  exact ha.weaken (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hh I.mass_le_one) (bitFee_nonneg m hm.le)))

end Bit

private theorem recovers_teich (hs : 0 ≤ s) :
    request L I (teichLabel L emb n) h s ≤
      request L I (slotLabel L emb n) h s ⊔ Read.tap (up h) (fun _ => bit) := by
  let mask (i) (b : Bool) : L.R i := if b then 0 else 1
  have hr := request_mul (I := I) (h := h) (slotLabel L emb n)
    (fun i z => mask i (bit z)) hs (le_refl 0)
  have eq (i z) : slotLabel L emb n i z * mask i (bit z) = teichLabel L emb n i z := by
    by_cases hz : z = 0 <;> simp [slotLabel, teichLabel, teich, mask, bit, hz]
  simp_rw [eq, add_zero] at hr
  exact hr.trans (sup_le_sup le_rfl (request_le_tap (fun _ => bit) mask le_rfl))

theorem slot_bound (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s ≤ testPrice L I (slotLabel L emb n) h s +
      (boseCost h (q p n * s) + h * bitFee (q p n)) := by
  rw [add_comm (boseCost ..), ← add_assoc, ← sub_le_iff_le_add]
  refine (teich_bound L I emb n hh hs).trans ?_
  have hb := (((fee_bound L I (one_lt_q p n) hh.le).sup_left _).mono
    (recovers_teich L I emb n hs.le) le_rfl).cost
  rwa [sup_bot_eq, cost_request _ _ _ _ hs, cost_request _ _ _ _ hs, ← map_add,
    Asymptotic.const_le] at hb

omit [Costs] in
theorem tends_bitFee : Tendsto bitFee atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => (log x + 1) / x) atTop (𝓝 0) := by
    simpa only [add_div, zero_add, id] using isLittleO_log_id_atTop.tendsto_div_nhds_zero.add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id)
  exact ht.comp tendsto_natCast_atTop_atTop

theorem tends_slot (hh : 0 < h) (hs : 0 < s) :
    Tendsto (fun n => testPrice L I (slotLabel L emb n) h s) atTop (𝓝 (L.pot I h s)) := by
  have ht : Tendsto (fun n => L.pot I h s - (boseCost h (q p n * s) + h * bitFee (q p n)))
      atTop (𝓝 (L.pot I h s)) := by
    simpa only [mul_zero, zero_add, sub_zero, Function.comp_def] using
      (tendsto_const_nhds (x := L.pot I h s)).sub
        ((tends_tail p h hs).add ((tends_bitFee.comp (tends_q p)).const_mul h))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (slot_bound _ _ emb n hh hs))
    (fun _ => testPrice_le _ _ _ _ hs)

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Bose/SeedTest.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Seed Real Topology
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (L : LocalModel B p) (I : Sector) (emb : A →+* B) {h s b : ℝ}

omit [CharZero A] [IsAlgClosed A] in
theorem eventually_root {x : A} (hx : IsOfFinOrder x) :
    ∀ᶠ i in U B, emb x ∈ L.S i := by
  obtain ⟨n,hn,h⟩ := hx.exists_pow_eq_one
  exact L.eventually_mem_S (L.mem_O_of_isIntegral (IsIntegral.of_pow hn
    (by rw [← map_pow, h, map_one]; exact isIntegral_one)))

omit [CharZero A] [IsAlgClosed A] in
theorem inv_finOrder {x : A} (hx : IsOfFinOrder x) : IsOfFinOrder x⁻¹ := by
  obtain ⟨n, hn, he⟩ := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, he, inv_one]⟩

abbrev seedLabel (b : ℝ) (i : ι B) (x : Seed b) : L.R i :=
  L.red i (emb (Seed.value A x))

private theorem seed_slot [Costs] (hp : p.val < cutoff b) (h : ℝ) (hs : 0 < s) :
    testPrice L I (slotLabel L emb (cutoff b)) h s ≤ testPrice L I (seedLabel L emb b) h s := by
  classical
  let j : Index b := ⟨p, hp⟩
  let := Fintype.ofFinite (Index b)
  let X (k : Index b) := Fin (q k.val (cutoff b))
  let Y := (k : {k // k ≠ j}) → X k.val
  let e : X j × Y ≃ Seed b := (Equiv.piSplitAt j X).symm
  let r (y : Y) := ∏ k, slot A (y k)
  have hr (y : Y) : IsOfFinOrder (r y) :=
    Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul) (by simp)
      (fun _ _ => slot_finOrder A _)
  have he (z) : Seed.value A (e z) = slot A z.1 * r z.2 := by
    rw [Seed.value_eq, Fintype.prod_eq_mul_prod_subtype_ne _ j]
    have eq : ((e z) j, (fun k : {k // k ≠ j} => (e z) k.val)) = z :=
      (Equiv.piSplitAt j X).apply_symm_apply z
    exact congrArg (fun w => slot A w.1 * r w.2) eq
  rw [testPrice_equiv (fun _ => e) (.of_forall fun _ _ => rfl)]
  refine testPrice_recover hs (Y := fun _ => Y)
    (fun i y => L.red i (emb (r y)⁻¹)) ?_
  apply eventually_all.mpr
  intro z
  filter_upwards [eventually_root L emb (Seed.value_finOrder A (e z)),
    eventually_root L emb (inv_finOrder (hr z.2))] with i hv hu
  rw [seedLabel, slotLabel, ← L.red_mul hv hu, ← map_mul, he z, mul_assoc,
    mul_inv_cancel₀ (hr z.2).isUnit.ne_zero, mul_one]

theorem seed_bound [Costs] (h b : ℝ) (hs : 0 < s) :
    L.pot I h s ≤ testPrice L I (seedLabel L emb b) h s + Seed.loss p h b s := by
  unfold Seed.loss
  split
  next hp =>
    rcases le_or_gt h 0 with hh|hh
    · rw [pot_of_nonpos _ _ hh hs, boseCost_of_nonpos hh, max_eq_right hh, zero_mul, zero_add,
        (add_zero)]
      exact testPrice_nonneg _ _ _ _ hs
    rw [max_eq_left hh.le]
    exact (slot_bound L I emb (cutoff b) hh hs).trans
      (add_le_add (seed_slot L I emb hp h hs) le_rfl)
  next =>
    exact (pot_le _ _ _ hs).trans (le_add_of_nonneg_left (testPrice_nonneg _ _ _ _ hs))

theorem ask_seed [Costs] (h b : ℝ) (hs : 0 < s) :
    (L.ask I 0 (up h) s).cap 0 ≤
      (request L I (seedLabel L emb b) h s).cost +
        Asymptotic.const (U B) (Seed.loss p h b s) := by
  change (radial L I h s).cap 0 ≤ _
  rw [Probe.cap_zero, len_radial _ _ _ hs, cost_request _ _ _ _ hs,
    ← map_add, Asymptotic.const_le]
  exact seed_bound _ _ emb h b hs

theorem tends_seed_loss {Z : Type} {z : Filter Z} (p : Nat.Primes) (h : ℝ)
    {b s : Z → ℝ} (hb : Tendsto b z atTop)
    {c : ℝ} (hc : 0 < c) (hs : ∀ᶠ i in z, c ≤ b i * s i) :
    Tendsto (fun i => Seed.loss p h (b i) (s i)) z (𝓝 0) := by
  let m i := q p (cutoff (b i))
  have hcut := tends_cutoff.comp hb
  have ht : Tendsto (fun i => (m i : ℝ)*s i) z atTop := by
    apply tendsto_atTop.mpr
    intro a
    have h0 : Tendsto (fun i => a*b i / m i) z (𝓝 0) := by
      simpa only [mul_div_assoc, m, Function.comp_def, mul_zero] using
        ((tends_div_q p).comp hb).const_mul a
    filter_upwards [h0.eventually (gt_mem_nhds hc), hs,
      hb.eventually (eventually_gt_atTop 0)] with i hi hsi hbi
    have hm : 0 < (m i : ℝ) := by exact_mod_cast NeZero.pos (q p (cutoff (b i)))
    rw [← mul_le_mul_iff_of_pos_right hbi]
    exact ((div_le_iff₀ hm).mp ((show a*b i / m i < c from hi).le.trans hsi)).trans_eq
      (by ring)
  have hz := ((boseCost_tendsto_atTop h).comp ht).add
    ((tends_bitFee.comp ((tends_q p).comp hcut)).const_mul (max h 0))
  rw [mul_zero, zero_add] at hz
  apply hz.congr'
  filter_upwards [hcut.eventually (eventually_gt_atTop p.val)] with i hi
  rw [Seed.loss, ite_eq_left (show p.val < cutoff (b i) from hi)]
  rfl

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Bose/Branch.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Seed Real Topology

variable [Costs] (L : LocalModel B p) (I : Sector) {m : ℕ} {h s : ℝ}

private theorem testPrice_vandermonde [NeZero m] (hh : 0 < h) (hs : 0 < s)
    {f : ∀ i, Fin m → L.R i}
    (hf : ∀ᶠ i in U B, Pairwise fun j k => L.av (L.lift i (f i j) - L.lift i (f i k)) = 1) :
    I.mass*h*log m - (m-1 : ℝ)*s ≤ testPrice L I f h s := by
  have ht : (Read.tap (up h) (fun _ => id)).UB (request L I f h s)
      (Asymptotic.const (U B) (((Nat.card (Fin m) : ℝ) - 1) * s)) :=
    ub_tap_read_ask etype hf hs.le
  have he := ht.cost
  rwa [cost_tap _ hh.le, cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le, Nat.card_fin,
    ← sub_le_iff_le_add] at he

private theorem pot_ge_testPrice_add {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (emb : A →+* B) (n : ℕ)
    (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    I.mass*h*log m - (m-1 : ℝ)*s +
      testPrice L I (slotLabel L emb n) h (m*s) ≤ L.pot I h s := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨x,hx,hxp,hxs⟩ := L.branches hm ha
  choose y hy using fun k : Fin (q p n) => IsAlgClosed.exists_pow_nat_eq (slot A k) hm
  have hyo (k) : IsOfFinOrder (y k) := by
    obtain ⟨d, hd, he⟩ := (slot_finOrder A k).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m*d, mul_pos hm hd, by rw [pow_mul, hy, he]⟩

  let g i (z : Fin m × Fin (q p n)) := L.red i (x z.1) * L.red i (emb (y z.2))
  have hg : ∀ᶠ i in U B, ∀ z, slotLabel L emb n i z.2 = g i z ^ m := by
    apply eventually_all.mpr
    intro z
    filter_upwards [L.eventually_mem_S (hx z.1), eventually_root L emb (hyo z.2)] with i hx' hy'
    unfold g
    rw [slotLabel, mul_pow, ← L.red_pow hx', hxp, red_one, one_mul, ← L.red_pow hy',
      ← map_pow, hy]
  refine le_trans (add_le_add
    (testPrice_vandermonde L I hh hs (f := fun i j => L.red i (x j)) (eventually_sep L hx hxs))
    le_rfl) ?_
  refine le_trans ?_ (testPrice_le L I g h hs)
  refine testPrice_joint hs (by positivity) ?_ (fun i k => L.red i (emb (y k)⁻¹)) ?_
  · rw [request_congr hg]
    exact request_pow g hs.le m
  · apply eventually_all.mpr
    intro z
    filter_upwards [eventually_root L emb (hyo z.2),
      eventually_root L emb (inv_finOrder (hyo z.2))] with i h₁ h₂
    unfold g
    rw [mul_assoc, ← L.red_mul h₁ h₂, ← map_mul, mul_inv_cancel₀ (hyo z.2).isUnit.ne_zero,
      map_one, red_one, mul_one]

theorem ratio_lower (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    I.mass*h*log m - (m-1 : ℝ)*s ≤ L.pot I h s - L.pot I h (m*s) := by
  obtain ⟨emb⟩ := L.hasQbar
  rw [le_sub_iff_add_le]
  exact le_of_tendsto' (tendsto_const_nhds.add (tends_slot L I emb hh (by positivity)))
    (fun n => pot_ge_testPrice_add L I emb n hh hs hm ha)

theorem ratio_upper (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    L.pot I h s - L.pot I h (m*s) ≤ I.mass*h*log m + 2*((m-1 : ℝ)*s) := by
  let d J := L.pot J h s - L.pot J h (m*s)
  have hs' : 0 < (m : ℝ)*s := by positivity
  have hd : Angular d := (angular_pot L h hs).sub (angular_pot L h hs')
  have hlo (J) : J.mass*h*log m - (m-1 : ℝ)*s ≤ d J := ratio_lower L J hh hs hm ha
  let g D := d D - D.mass*h*log m
  have glim : Tendsto g atTop (𝓝 (boseCost h s - boseCost h (m*s) - 1*h*log m)) :=
    ((tends_pot L h hs).sub (tends_pot L h hs')).sub ((tends_mass.mul_const h).mul_const _)
  suffices g I - 2*((m-1 : ℝ)*s) ≤ 0 by
    dsimp only [g,d] at this
    linarith
  refine le_trans (ge_of_tendsto glim ?_) (sub_nonpos.mpr (by
    rw [one_mul]; exact boseCost_sub_nat_le hh.le hs hm))
  filter_upwards [eventually_split I] with D hD
  obtain ⟨J,K,E,h₁,h₂⟩ := hD
  dsimp only [g]
  rw [hd h₁, hd h₂, angular_mass h₁, angular_mass h₂]
  linarith [hlo J, hlo K]

omit [Costs] in
private theorem good_int (k : ℕ) : L.av ((p.val*k+1 : ℕ) : B) = 1 := by
  have hk : L.av (k : B) ≤ 1 := L.av_le_one (natCast_mem L.O _)
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _), map_one]
  rw [map_mul, map_one]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (L.av.nonneg _) hk) L.av_p_lt

private def corr (h s : ℝ) := L.pot I h s + I.mass*h*log s

private theorem corr_mul_low (hh : 0 < h) (hs : 0 < s)
    (hm : 0 < m) (ha : L.av m = 1) :
    corr L I h s - 2*(m*s) ≤ corr L I h (m*s) := by
  unfold corr
  rw [log_mul (by positivity) hs.ne']
  linarith [ratio_upper L I hh hs hm ha]

private theorem corr_mul_up (hh : 0 < h) (hs : 0 < s)
    (hm : 0 < m) (ha : L.av m = 1) :
    corr L I h (m*s) ≤ corr L I h s + m*s := by
  unfold corr
  rw [log_mul (by positivity) hs.ne']
  linarith [ratio_lower L I hh hs hm ha]

omit [Costs] in
private theorem bounds (a t : ℝ) (ha : 0 < a) (hat : a ≤ t) :
    let k := ⌊(t/a - 1) / p.val⌋₊
    let m := p.val*k + 1
    t - p.val*a ≤ m*a ∧ m*a ≤ t := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  let b := (t/a - 1) / p.val
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le (a := b)
    (div_nonneg (sub_nonneg.mpr ((one_le_div ha).mpr hat)) hp.le))
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one b)
  dsimp only
  push_cast
  rw [sub_le_iff_le_add, ← add_mul, ← div_le_iff₀ ha, ← le_div_iff₀ ha]
  unfold b at *
  constructor <;> linarith

theorem ratio_bound {t : ℝ} (hh : 0 < h) (hs : 0 < s) (ht : 0 < t) :
    L.pot I h t + I.mass*h*log t ≤ L.pot I h s + I.mass*h*log s + 2*s + t := by
  let n (i : ℕ) := p.val*i + 1
  let a i := s / (n i : ℝ)
  let m i := n ⌊(t/a i - 1) / p.val⌋₊
  let r i := (m i : ℝ) * a i
  have hn (i) : 0 < n i := Nat.succ_pos _
  have hn' (i) : 0 < (n i : ℝ) := by exact_mod_cast hn i
  have ha (i) : 0 < a i := div_pos hs (hn' _)
  have hr (i) : 0 < r i := mul_pos (hn' _) (ha i)
  have hnTop : Tendsto n atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => by dsimp [n]; nlinarith [p.property.pos]) tendsto_id
  have ha0 : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hnTop)
  have he : ∀ᶠ i in atTop, t-p.val*a i ≤ r i ∧ r i ≤ t :=
    (ha0.eventually (ge_mem_nhds ht)).mono fun i => bounds _ _ (ha i)
  have hlo := (tendsto_const_nhds (x := t)).sub (ha0.const_mul (p.val : ℝ))
  rw [mul_zero, sub_zero] at hlo
  have hlim : Tendsto r atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (he.mono fun _ hi => hi.1) (he.mono fun _ hi => hi.2)
  refine le_of_tendsto (tendsto_const_nhds.add ((hlim.log ht.ne').const_mul _)) ?_
  filter_upwards [he] with i hi
  have hlow := corr_mul_low L I hh (ha i) (hn i) (good_int L i)
  have eq : (n i : ℝ)*a i = s := mul_div_cancel₀ _ (hn' i).ne'
  rw [eq] at hlow
  calc
    _ ≤ corr L I h (r i) := add_le_add (pot_anti L I h (hr i) hi.2) le_rfl
    _ ≤ corr L I h (a i) + r i := corr_mul_up L I hh (ha i) (hn _) (good_int L _)
    _ ≤ _ := add_le_add (sub_le_iff_le_add.mp hlow) hi.2

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Bose/Universality.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter Gauss
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]

variable (A) in
def trial (I : Sector) (b h : ℝ) : Trial A Unit (Seed b) where
  env := Env.atom I (Seed b)
  tap := View.copy 0 id
  S := Unit
  idx _ := Fin (Nat.card (Seed b))
  site _ := up h
  coeff _ k x := (MvPolynomial.X () * MvPolynomial.C (Seed.value A x)) ^ k.val
  sep _ _ hx := hx 0 rfl
  unit _ := ⟨⟨0, Nat.card_pos⟩, fun _ => pow_zero _⟩
  integral _ _ x := pow_mem (mul_mem (intPoly_X ()) (intPoly_C (Seed.value_integral A x))) _

theorem trial_scale (I : Sector) (b h g : ℝ) :
    (trial A I b h).scale g = trial A I b (g*h) := by
  unfold trial Trial.scale
  simp [up_mul, View.map_copy]

variable [Costs] {s : ℝ}

theorem trial_bounds (L : LocalModel B p) {P : PriceAt B} (e : L.toPriceAt = P)
    {a : Arena A B} (ha : a.Generic P) (I : Sector) (b h : ℝ) (hs : 0 < s) :
    L.pot I h s - Seed.loss p h b s ≤
      (trial A I b h).price a P (fun _ => s) ∧
    (trial A I b h).price a P (fun _ => s) ≤ L.pot I h s := by
  subst P
  let T := trial A I b h
  let w (_ : Unit) := s
  let u := a.x w ()
  let c (x : Seed b) := a.emb (Seed.value A x)
  have hu : L.av u = Real.exp (-s) := ha.av_x _ _
  have hc (x) : c x ∈ L.O :=
    L.mem_O_of_isIntegral ((Seed.value_integral A x).map a.emb.toIntAlgHom)
  have leg : T.leg a L.toPriceAt w () = Leg.power L.lab (fun x => u * c x) := by
    refine (T.gen_leg ..).unique ?_
    have ev : (fun k x => a.eval w (T.coeff () k x)) =
        (fun k : Fin (Nat.card (Seed b)) => (fun x => u * c x) ^ k.val) := by
      funext k x
      simp [T, trial, u, c]
    rw [ev]
    refine Leg.gen_power_card (fun x => ?_)
    change L.av (u * c x) ≤ 1
    rw [map_mul, hu]
    exact (mul_le_of_le_one_left (L.av.nonneg _) (Real.exp_le_one_iff.mpr (by linarith))).trans (L.av_le_one (hc x))
  have body : T.body a L.toPriceAt w = Body.tap L.lab 0 id +
      (Leg.power L.lab (fun x => u * c x)).atSite (up h) := by
    unfold Trial.body
    let : Unique T.S := (inferInstance : Unique Unit)
    rw [Fintype.sum_unique]
    erw [leg]
    rfl
  have eq : (request L I (seedLabel L a.emb b) h s).cost =
      Asymptotic.const (U B) (T.price a L.toPriceAt w) := by
    rw [Trial.price, body, ← Asymptotic.mk_const]
    exact ((queryLaws L).realizes_read_ask (x := fun _ => c)
      (etype.and (eventually_all.mpr fun x => L.eventually_mem_S (hc x))) hu hs.le).cost
  constructor
  · have hq := ask_seed L I a.emb h b hs
    rw [eq, ← map_add, ← zero_add (up h), cap_ask_eq L I 0 h hs, Asymptotic.const_le] at hq
    exact sub_le_iff_le_add.mpr hq
  · have hq := cost_request_le L I (seedLabel L a.emb b) h hs
    rw [eq, Asymptotic.const_le] at hq
    exact hq

theorem trial_limit (L : LocalModel B p) {P : PriceAt B} (e : L.toPriceAt = P)
    {a : Arena A B} (ha : a.Generic P) (I : Sector) (h : ℝ) (hs : 0 < s) :
    Tendsto (fun b => (trial A I b h).price a P (fun _ => s)) atTop (𝓝 (L.pot I h s)) := by
  have lo : Tendsto (fun b => L.pot I h s - Seed.loss p h b s) atTop (𝓝 (L.pot I h s - 0)) := by
    refine tendsto_const_nhds.sub (tends_seed_loss p h tendsto_id hs ?_)
    filter_upwards [eventually_ge_atTop 1] with b hb
    exact le_mul_of_one_le_left hs.le hb
  rw [sub_zero] at lo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
    (fun b => (trial_bounds L e ha I b h hs).1) (fun b => (trial_bounds L e ha I b h hs).2)

theorem scale_eq {p'} (L : LocalModel B p) (L' : LocalModel B p') {g} (hg : 0 < g)
    (e : L'.toPriceAt = L.toPriceAt.scale hg) : L.μ = L'.μ := by
  funext I
  rw [μ_def, μ_def]
  congr 1
  funext h
  obtain ⟨emb⟩ := L.hasQbar
  let a : Arena (AlgebraicClosure ℚ) B := ⟨emb, fun r _ => L.lab.scl r⟩
  have ha : a.Generic L.toPriceAt := fun r _ => L.lab.av_scl r
  have hlim := (trial_limit L rfl ha I (g*h) (mul_pos hg one_pos)).const_mul g⁻¹
  rw [pot_scale L I h one_pos hg, inv_mul_cancel_left₀ hg.ne'] at hlim
  have hlim' := trial_limit L' e (ha.scale hg) I h one_pos
  simp_rw [Trial.price_scale, trial_scale] at hlim'
  exact tendsto_nhds_unique hlim hlim'

variable {K : Type} [Field K] [NumberField K] {i : K →+* A} {S : PriceSystem i}
    (Q : Zoom S) (v : FinPlace K)

def colder (j : Q.I) : LocalModel S.B v.resPrime := (Q.coldLab v).lab j

def limitPot (I : Sector) (h s : ℝ) : ℝ :=
  limUnder Q.U (fun j => (colder Q v j).pot I h s)

theorem tends_limitPot (I : Sector) (h : ℝ) (hs : 0 < s) :
    Tendsto (fun j => (colder Q v j).pot I h s) Q.U (𝓝 (limitPot Q v I h s)) := by
  apply tendsto_nhds_limUnder
  exact ((isCompact_Icc (a := 0) (b := boseCost h s)).ultrafilter_le_nhds'
    (Q.U.map fun j => (colder Q v j).pot I h s)
    (show ∀ᶠ j in Q.U.toFilter, (colder Q v j).pot I h s ∈ Set.Icc 0 (boseCost h s) from .of_forall fun j =>
      ⟨pot_nonneg (colder Q v j) I h hs, pot_le _ _ _ hs⟩)).imp fun _ => And.right

theorem angular_limitPot (h : ℝ) (hs : 0 < s) :
    Angular (fun I => limitPot Q v I h s) := by
  intro I J R he
  apply tendsto_nhds_unique (tends_limitPot Q v I h hs)
  exact ((tends_limitPot Q v J h hs).add (tends_limitPot Q v R h hs)).congr
    fun j => (angular_pot (colder Q v j) h hs he).symm

variable (hv : S.Valid) {v' : FinPlace K} {t : ℝ} (ht : 0 < t)
    (z : S.Ω v' t) (L : LocalModel S.B p) (e : L.toPriceAt = S.lab z)
include hv ht z e

theorem le_limitPot (I : Sector) (h : ℝ) (hs : 0 < s) :
    L.pot I h s ≤ limitPot Q v I h s := by
  let T (n : ℕ) := trial A I n h
  let w (_ : Unit) := s
  have lhs := (trial_limit L e (S.generic_lab z) I h hs).comp Q.tendsto_b_real
  have rhs := (tends_limitPot Q v I h hs).add (Q.loss_cold hv v T (fun _ => w))
  rw [add_zero] at rhs
  refine le_of_tendsto_of_tendsto' lhs rhs (fun j => ?_)
  apply (hv.dominated (T (Q.b j)) w ht z).trans
  rw [PriceSystem.loss, ← add_sub_assoc, add_sub_right_comm, le_add_iff_nonneg_left, sub_nonneg]
  exact (trial_bounds (colder Q v j) (Q.coldLab_price v j) (S.generic_lab _) I _ h hs).2

theorem μ_eq_limit : L.μ = fun I => BoseDist.zoom (fun h => limitPot Q v I h 1) := by
  funext I
  rw [μ_def]
  congr 1
  funext h
  have hlo (J) := le_limitPot Q v hv ht z L e J h one_pos
  refine le_antisymm (hlo I) (sub_nonpos.mp ?_)
  have hlim := (tendsto_const_nhds (x := boseCost h 1)).sub (tends_pot L h one_pos)
  rw [sub_self] at hlim
  refine ((angular_limitPot Q v h one_pos).sub (angular_pot L h one_pos)).le_of_tendsto
    (fun J => sub_nonneg.mpr (hlo J)) (fun J => ?_) hlim I
  exact sub_le_sub (le_of_tendsto' (tends_limitPot Q v J h one_pos)
    (fun _ => pot_le _ _ _ one_pos)) le_rfl

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

theorem universality [Cone.Costs] : UnivBose where
  μ_eq_of_scale := scale_eq
  μ_eq := by
    intro _ _ _ _ _ _ _ _ S hv v _ _ _ ht ht' z z' _ _ L L' e e'
    obtain ⟨Q⟩ := Gauss.exists_zoom S
    rw [μ_eq_limit Q v hv ht z L e, μ_eq_limit Q v hv ht' z' L' e']

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end

/- OAI/NumberTheory/Beal/Bose/Zoom.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter Real MeasureTheory
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable [Costs] (L : LocalModel B p) (I : Sector)

private def F (x : ℝ) := L.pot I x 1

private theorem convex_pot {s : ℝ} (hs : 0 < s) :
    ConvexOn ℝ Set.univ (fun x => L.pot I x s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [show a = 1-b by linarith]
  exact pot_convex L I x y hs ⟨hb, by linarith⟩

private theorem regular : Radial (F L I) := by
  unfold F
  refine radial_of_convex (fun _ hx => pot_of_nonpos L I hx one_pos)
    (convex_pot L I one_pos) ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [show a = 1-b by linarith]
  simp only [smul_eq_mul]
  linarith [pot_curvature L I x y one_pos ⟨hb, by linarith⟩]

omit [Costs] in
private theorem μ_eq : L.μ I = BoseDist.zoom (F L I) := L.μ_def I

theorem boseLaws : L.BoseLaws where
  toQueryLaws := queryLaws L
  μ_le_logHaar I b := by
    rw [μ_eq]; exact (regular L I).zoom_le b
  μ_Ici_lt_top I b _ hr := by
    rw [μ_eq]; exact (regular L I).zoom_tail b hr
  μ_mul I b _ ht := by
    rw [μ_eq]; exact Radial.zoom_mul _ b ht
  μ_split {I J K} h b := by
    simp only [μ_eq]
    exact (regular L I).zoom_add (regular L J) (regular L K)
      (fun x => angular_pot L x one_pos h) b
  μ_partition {I} _ h b := by
    simp only [μ_eq]
    exact (regular L I).zoom_sum (regular L) (fun x => partition_pot L h x one_pos) b
  integrable_hinge I b h _ hs := by
    rw [μ_eq]; exact (regular L I).integrable_hinge h b hs
  cap_ask I a h {s b} hb hs := by
    have hp := div_pos hs hb
    rw [cap_ask_eq L I a h hp, μ_eq, (regular L I).integral_hinge h hb hs,
      F, ← pot_scale L I _ one_pos hp, mul_one, mul_div_cancel₀ _ hp.ne']
  cap_ask_le I a h _ hs := by
    rw [cap_ask_eq L I a h hs]
    exact Asymptotic.const_le.mpr (pot_le L I h hs)
  ask_seed I h b _ _ _ _ _ emb hs := ask_seed L I emb h b hs

private def shape (b x : ℝ) := L.pot I x b⁻¹ - x * L.pot I 1 b⁻¹

private theorem shape_c1 {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ConvexOn ℝ Set.univ (shape L I b) ∧
    HasDerivAt (shape L I b) (deriv (F L I) (b*x) - L.pot I 1 b⁻¹) x := by
  unfold shape
  constructor
  · refine (convex_pot L I (inv_pos.mpr hb)).sub
      (g := fun y => y * L.pot I 1 b⁻¹) ⟨convex_univ, ?_⟩
    intros
    simp only [smul_eq_mul]
    apply le_of_eq; ring
  · apply HasDerivAt.fun_sub
    · have e (y) : L.pot I y b⁻¹ = (F L I) (b*y) / b := by
        have h := pot_scale L I y (inv_pos.mpr hb) hb
        rw [mul_inv_cancel₀ hb.ne'] at h
        rw [F, h, mul_div_cancel_left₀ _ hb.ne']
      simp_rw [e]
      simpa [hb.ne'] using!
        (((regular L I).diff _).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul b)).div_const b
    · simpa using! (hasDerivAt_id' x).mul_const (L.pot I 1 b⁻¹)

variable {Z : Type} {l : Filter Z} {b : Z → ℝ} (M : Z → LocalModel B p)

private theorem tends_shape (hb : Tendsto b l atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i => shape (M i) I (b i) x) l (𝓝 (I.mass * (x * log x))) := by
  have hlim := (tendsto_inv_atTop_zero.comp hb).const_mul (2 * (1+x))
  rw [mul_zero] at hlim
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero_norm' ?_ hlim)
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  have hs := inv_pos.mpr hi
  have ht := mul_pos hx hs
  have up := ratio_bound (M i) I hx ht hs
  have lo := ratio_bound (M i) I hx hs ht
  have e := pot_scale (M i) I 1 hs hx
  rw [mul_one] at e
  rw [e, log_mul hx.ne' hs.ne'] at up lo
  simp only [shape, Function.comp_apply, Real.dist_eq, Real.norm_eq_abs, abs_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem tends_d (hb : Tendsto b l atTop) (y : ℝ) :
    Tendsto (fun i => deriv (F (M i) I) (b i * exp y) - (M i).pot I 1 (b i)⁻¹) l
      (𝓝 (I.mass * (y + 1))) := by
  have hd : HasDerivAt (fun x => I.mass * (x * log x)) (I.mass * (y+1)) (exp y) := by
    simpa [(exp_pos y).ne'] using!
      ((hasDerivAt_id' _).mul (hasDerivAt_log (exp_pos y).ne')).const_mul I.mass
  refine deriv_limit (f := fun i => shape (M i) I (b i)) ?_ hd ?_ tendsto_const_nhds
    (tends_shape I M hb (exp_pos y))
  · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi using shape_c1 (M i) I hi _
  · filter_upwards [lt_mem_nhds (exp_pos y)] with x hx using tends_shape I M hb hx

open Radial

private theorem tends_log (hb : Tendsto b l atTop) {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x ∂ν (F (M i) I) (b i)) l
      (𝓝 (I.mass * ∫ x, f x)) := by
  let c := ENNReal.ofReal I.mass
  have hc : c.toReal = I.mass := ENNReal.toReal_ofReal I.mass_pos.le
  rw [← hc, ← smul_eq_mul, ← integral_smul_measure]
  have pos := hb.eventually (eventually_gt_atTop 0)
  refine weak_of_Ioc (pos.mono fun i hi => (regular (M i) I).ν_le hi) ?_ ?_ hf
  · intro s
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left bot_le
      (by simpa [c] using ENNReal.ofReal_le_ofReal I.mass_le_one)
  · intro x y hxy
    rw [Measure.real, Measure.smul_apply, smul_eq_mul, volume_Ioc, ENNReal.toReal_mul, hc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy.le)]
    have h := (tends_d I M hb y).sub (tends_d I M hb x)
    rw [← mul_sub, add_sub_add_right_eq_sub] at h
    apply h.congr'
    filter_upwards [pos] with i hi
    rw [sub_sub_sub_cancel_right, (regular (M i) I).ν_real hi hxy.le]

theorem tends_μ (hb : Tendsto b l atTop) {f : ℝ → ℝ} (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ x, f x ∂(M i).μ I (b i)) l
      (𝓝 (I.mass * ∫ x, f x ∂logHaar)) := by
  rw [negExp_eq, negExp_me.integrable_map_iff] at hf
  rw [negExp_eq, negExp_me.integral_map]
  apply (tends_log I M hb hf).congr'
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  rw [μ_eq, (regular (M i) I).zoom_eq hi, negExp_me.integral_map]
  rfl

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Bose/Existence.lean -/
section
section
namespace OAI.NumberTheory.Beal

open LocalModel.BoseImpl

theorem bose [Cone.Costs] : Bose where
  laws := boseLaws
  tends_μ L I hb _ hf := tends_μ I L hb hf
  tends_seed_loss := tends_seed_loss

theorem univBose [Cone.Costs] : UnivBose := universality

end OAI.NumberTheory.Beal

end
end
