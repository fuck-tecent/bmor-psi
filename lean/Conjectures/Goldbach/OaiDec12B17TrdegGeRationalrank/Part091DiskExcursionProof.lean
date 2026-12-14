import Conjectures.Goldbach.OaiDec12B19Schanuel.Part051Amplification
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part089Path
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part024DiskExcursions
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part080FlagHeightBounds

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.HarmonicEstimates
section

-- Uses private lemmas (bill_psh etc.), to avoid duplicating those proofs.

/-!
# Subharmonic bounds for cutting disks

Sums of potentials give simultaneous cuts. A truncated negative logarithmic
norm controls avoidance of zeros. Potentials for the individual moments
control their excursions along a disk.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.HarmonicEstimates

open OAI.Analysis.Harmonic
open Metric Filter Topology Real OAI.NumberTheory.Transcendence.Schanuel DiskReturn

-- OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Energy
section
open Filter Set Metric Real InnerProductSpace
open scoped Topology ComplexConjugate

private def bill (c : ℝ) (v l r z : ℂ) :=
  ‖v‖^2 + c * (5 - 2 * l.re^2 - 2 * r.re^2 - ‖z‖^2)

private lemma bill_below {c : ℝ} (hc : 0 ≤ c) {l r z : ℂ}
    (hl : |l.re| ≤ 1) (hr : |r.re| ≤ 1) (hz : z ∈ (closedBall (0 : ℂ) 1)) (v : ℂ) :
    ‖v‖ ^ 2 ≤ bill c v l r z := by
  refine le_add_of_nonneg_right (mul_nonneg hc ?_)
  have s {x : ℝ} (h : |x| ≤ 1) : x ^ 2 ≤ (1:ℝ) ^ 2 :=
    sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have hz' : |‖z‖| ≤ 1 := by simpa using hz
  linarith only [s hl, s hr, s hz']

private lemma bill_above {c : ℝ} (hc : 0 ≤ c) (l r z : ℂ) :
    bill c 0 l r z ≤ c * 5 := by
  unfold bill
  rw [norm_zero, zero_pow (by decide), zero_add]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [sq_nonneg l.re, sq_nonneg r.re, sq_nonneg ‖z‖]) hc

private def lin (a z : ℂ) := 2 * conj a * z - (‖a‖ : ℂ) ^ 2

private lemma lin_id (a z : ℂ) : (lin a z).re = ‖z‖^2 - ‖z - a‖^2 := by
  rw [lin, ← Complex.ofReal_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
  ring

private lemma twice (z : ℂ) : (z ^ 2).re = 2 * z.re ^ 2 - ‖z‖ ^ 2 := by
  rw [sq z, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]; ring

private def support (c : ℝ) (v₀ l₀ r₀ z₀ v l r z : ℂ) :=
  lin v₀ v + c * (5 - (lin l₀ l + l^2) - (lin r₀ r + r^2) - lin z₀ z)

private lemma support_id (c : ℝ) (a b d x v l r z : ℂ) :
    (support c a b d x v l r z).re = bill c v l r z +
      (c * (‖l - b‖^2 + ‖r - d‖^2 + ‖z - x‖^2) - ‖v - a‖^2) := by
  simp only [support, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re,
    Complex.re_ofNat, twice, lin_id, bill]
  ring

private lemma increment {F L R : ℂ → ℂ} {x : ℂ} {c : ℝ} (hc : 0 < c)
    (hf : DifferentiableAt ℂ F x) (hl : DifferentiableAt ℂ L x) (hr : DifferentiableAt ℂ R x)
    (hb : ‖deriv F x‖^2 ≤ c * (‖deriv L x‖^2 + ‖deriv R x‖^2)) :
    ∀ᶠ z in 𝓝 x, ‖F z - F x‖^2 ≤ c * (‖L z - L x‖^2 + ‖R z - R x‖^2 + ‖z - x‖^2) := by
  have t {f : ℂ → ℂ} (h : DifferentiableAt ℂ f x) :=
    h.hasDerivAt.tendsto_slope.norm.pow 2
  have h : ∀ᶠ z in 𝓝[≠] x, ‖slope F x z‖^2 < c * (‖slope L x z‖^2 + ‖slope R x z‖^2 + 1) :=
    (t hf).eventually_lt ((((t hl).add (t hr)).add_const 1).const_mul c) (by linarith)
  filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
  by_cases hzx : z = x
  · simp [hzx]
  specialize hz hzx
  simp only [slope_def_field, norm_div, div_pow] at hz
  have hp : 0 < ‖z - x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzx))
  rw [← add_div, div_add_one hp.ne', ← mul_div_assoc, div_lt_div_iff_of_pos_right hp] at hz
  exact hz.le

private lemma bill_continuous {s : Set ℂ} (c : ℝ) {F L R : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F s) (hl : AnalyticOnNhd ℂ L s) (hr : AnalyticOnNhd ℂ R s) :
    ContinuousOn (fun z => bill c (F z) (L z) (R z) z) s := by
  unfold bill
  exact (hf.continuousOn.norm.pow 2).add (continuousOn_const.mul
    (((continuousOn_const.sub (continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn hl.continuousOn).pow 2))).sub
      (continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn hr.continuousOn).pow 2))).sub (continuousOn_id.norm.pow 2)))

private lemma bill_psh {s : Set ℂ} {c : ℝ} (hc : 0 < c) {F L R : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F s) (hl : AnalyticOnNhd ℂ L s) (hr : AnalyticOnNhd ℂ R s)
    (hb : ∀ z ∈ s, ‖deriv F z‖^2 ≤ c * (‖deriv L z‖^2 + ‖deriv R z‖^2)) :
    Subharmonic (fun z => -bill c (F z) (L z) (R z) z) s := by
  refine Subharmonic.of_support (bill_continuous _ hf hl hr).neg ?_
  intro x hx
  let g z := support c (F x) (L x) (R x) x (F z) (L z) (R z) z
  have hg : Subharmonic (fun z => -(g z).re) s := by
    refine Subharmonic.harmonicOnNhd (fun z hz => HarmonicAt.neg (AnalyticAt.harmonicAt_re ?_))
    have hfz := hf z hz
    have hlz := hl z hz
    have hrz := hr z hz
    dsimp [g, support, lin]
    fun_prop
  have hx' := interior_subset hx
  have hint : ∀ᶠ z in 𝓝 x, -(g z).re ≤ -bill c (F z) (L z) (R z) z := by
    filter_upwards [increment hc (hf _ hx').differentiableAt (hl _ hx').differentiableAt
      (hr _ hx').differentiableAt (hb x hx')] with z hz
    unfold g
    rw [support_id]
    exact neg_le_neg (le_add_of_nonneg_right (sub_nonneg.mpr hz))
  refine ⟨_, inter_mem (mem_interior_iff_mem_nhds.mp hx) (eventually_iff.mp hint),
    _, hg.mono inter_subset_left, ?_, fun _ hz => hz.2⟩
  simp [g, support_id]
end

/-- A nonnegative superharmonic potential with value at most `e` at the origin
enforces `P` on its sublevel set below one. -/
def HasCutPotential (e : ℝ) (P : ℂ → Prop) : Prop :=
  ∃ V : ℂ → ℝ, Subharmonic (-V) (closedBall (0 : ℂ) 1) ∧ (∀ z ∈ (closedBall (0 : ℂ) 1), 0 ≤ V z) ∧ V 0 ≤ e ∧
    ∀ z ∈ (closedBall (0 : ℂ) 1), V z < 1 → P z

lemma HasCutPotential.mono {e e' : ℝ} {P} (h : HasCutPotential e P) (he : e ≤ e') : HasCutPotential e' P := by
  obtain ⟨V,ps,nn,c,g⟩ := h
  exact ⟨V, ps, nn, c.trans he, g⟩

lemma exists_cut_forall {ι : Type*} [Fintype ι] {e : ℝ} {P : ι → ℂ → Prop}
    (h : ∀ i, HasCutPotential e (P i)) :
    HasCutPotential (Fintype.card ι * e) (fun z => ∀ i, P i z) := by
  choose V ps nn c g using h
  refine ⟨fun z => ∑ i, V i z, ?_, fun _ hz => Finset.sum_nonneg (fun i _ => nn i _ hz),
    ?_, ?_⟩
  · exact (Subharmonic.sum (u := Finset.univ) (fun i _ => ps i)).congr (by intro; simp)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => c i)
  · exact fun z hz h i => g i z hz ((Finset.single_le_sum (f := fun i => V i z)
      (fun j _ => nn j z hz) (Finset.mem_univ i)).trans_lt h)

variable {p : Bool → ℂ} {H B ε : ℝ} {x t : ℂ} {f : ℂ → ℂ}

lemma HasCutPotential.cut {e : ℝ} {P} (h : HasCutPotential e P) (w : StoppingDisks) (he : e < 1)
    (hf : Returns p H B ε x t f) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) ∧ g 0 = 0 ∧ Set.MapsTo g (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ (closedBall (0 : ℂ) 1), P (g z)) ∧ Returns p H B (ε + e) x t (f ∘ g) := by
  obtain ⟨V,ps,nn,c,good⟩ := h
  obtain ⟨g,hg,h0,hm,hb,hr⟩ := w.cut hf V
    (by simpa using ps.continuousOn.neg) nn (c.trans_lt he) (ps.mono fun _ hz => hz.1)
  have hm' := hm.mono_right ball_subset_closedBall
  exact ⟨g, hg, h0, hm', fun z hz => good _ (hm' hz) (hb z hz),
    hr.mono le_rfl (add_le_add le_rfl c)⟩

open MeasureTheory in
lemma measure_bad_boundary_le (hf : Returns p H B ε x t f) :
    circleMeasure.real {z : Circle | exp (-4.25 * H) ≤ dist (f z) t} ≤ ε := by
  obtain ⟨q,nn,avg,hit⟩ := hf.hit
  have hi : Integrable q circleMeasure :=
    q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := (mul_meas_ge_le_integral_of_nonneg (.of_forall nn) hi 1).trans avg.le
  rw [one_mul] at h
  refine le_trans ?_ h
  exact measureReal_mono (fun z hz => le_of_not_gt fun hq => not_lt_of_ge hz (hit z hq))
    (measure_ne_top _ _)

lemma subharmonic_log_max {a : ℝ} (ha : 0 < a) {s : Set ℂ} (hf : AnalyticOnNhd ℂ f s) :
    Subharmonic (fun z => log (max a ‖f z‖)) s := by
  refine Subharmonic.of_support ((continuousOn_const.sup hf.continuousOn.norm).log
    (fun _ _ => (ha.trans_le (le_max_left ..)).ne')) ?_
  intro z hz
  rcases le_or_gt ‖f z‖ a with h | h
  · exact ⟨_, univ_mem, _, Subharmonic.const (log a), by rw [max_eq_left h],
      fun _ _ => log_le_log ha (le_max_left ..)⟩
  · refine ⟨{z ∈ s | a < ‖f z‖},
      inter_mem (mem_interior_iff_mem_nhds.mp hz)
        ((hf z (interior_subset hz)).continuousAt.norm.eventually (lt_mem_nhds h)),
      fun z => log ‖f z‖,
      Subharmonic.harmonicOnNhd fun y hy => (hf y hy.1).harmonicAt_log_norm
        (norm_pos_iff.mp (ha.trans hy.2)), ?_, ?_⟩
    · rw [max_eq_right h.le]
    · exact fun _ hy => log_le_log (ha.trans hy.2) (le_max_right ..)

lemma from_scale {J T : ℝ} (ht : 0 < T) (V : ℂ → ℝ) (ps : Subharmonic (-V) (closedBall (0 : ℂ) 1))
    (nn : ∀ z ∈ (closedBall (0 : ℂ) 1), 0 ≤ V z) (c : V 0 ≤ J)
    {P : ℂ → Prop} (g : ∀ z ∈ (closedBall (0 : ℂ) 1), V z < T → P z) : HasCutPotential (J / T) P :=
  ⟨fun z => V z / T, (ps.nonneg_mul (inv_pos.mpr ht).le).congr
    (fun _ _ => by simp [div_eq_inv_mul]),
    fun z hz => div_nonneg (nn z hz) ht.le,
    div_le_div_of_nonneg_right c ht.le, fun z hz h => g z hz ((div_lt_one ht).mp h)⟩

variable {J T : ℝ}

/-- Bound the function away from zero on the cut disk. -/
lemma cut_away_from_zeros (hj : 0 ≤ J) (ht : 0 < T) (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1))
    (hl : exp (-J) ≤ ‖f 0‖) (hu : ∀ z ∈ (closedBall (0 : ℂ) 1), ‖f z‖ ≤ exp J) :
    HasCutPotential (2*J / T) (fun z => exp (-T) ≤ ‖f z‖) := by
  let m z := max (exp (-T)) ‖f z‖
  have hp (z) : 0 < m z := (exp_pos _).trans_le (le_max_left ..)
  refine from_scale ht (fun z => J - log (m z)) ?_ ?_ ?_ ?_
  · exact ((subharmonic_log_max (exp_pos (-T)) hf).add_const (-J)).congr
      (fun _ _ => by simp [m, sub_eq_add_neg, add_comm])
  · exact fun z hz => sub_nonneg.mpr ((log_le_iff_le_exp (hp z)).mpr
      (max_le (exp_le_exp.mpr ((neg_nonpos.mpr ht.le).trans hj)) (hu z hz)))
  · linarith only [(le_log_iff_exp_le (hp 0)).mpr (hl.trans (le_max_right ..))]
  · intro z _ h
    by_contra! hx
    rw [show m z = _ from max_eq_left hx.le, log_exp] at h
    linarith only [h, hj]

/-- Bound the norm of a primitive by comparing its derivative to another function. -/
lemma cut_norm_le_of_deriv_le {d M : ℝ} (hd : 0 < d) (ht : 0 < T) (hm : 0 < M)
    {L : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) (hl : AnalyticOnNhd ℂ L (closedBall (0 : ℂ) 1))
    (hf₀ : ‖f 0‖ ≤ d*T) (hlb : ∀ z ∈ (closedBall (0 : ℂ) 1), |(L z).re| ≤ T)
    (hb : ∀ z ∈ (closedBall (0 : ℂ) 1), ‖deriv f z‖ ≤ d * ‖deriv L z‖) :
    HasCutPotential (6*(d*T)^2 / M^2) (fun z => ‖f z‖ ≤ M) := by
  let c := (d*T)^2
  have hc : 0 < c := by unfold c; positivity
  let g z := L z / T
  have hg (z) (hz : z ∈ (closedBall (0 : ℂ) 1)) : |(g z).re| ≤ 1 := by
    unfold g
    rw [Complex.div_ofReal_re, abs_div, abs_of_pos ht, div_le_one ht]
    exact hlb z hz
  let V z := bill c (f z) (g z) 0 z
  have low (z) (hz : z ∈ (closedBall (0 : ℂ) 1)) : ‖f z‖^2 ≤ V z :=
    bill_below hc.le (hg z hz) (by simp) hz _
  refine from_scale (pow_pos hm 2) V ?_ (fun z hz => (sq_nonneg _).trans (low z hz)) ?_
    (fun z hz h => le_of_sq_le_sq ((low z hz).trans h.le) hm.le)
  · refine bill_psh hc hf (L := g) (R := fun _ => 0)
      (fun z hz => (hl z hz).div_const) analyticOnNhd_const ?_
    intro z hz
    apply (pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2).trans_eq
    unfold c g
    rw [((hl z hz).differentiableAt.hasDerivAt.div_const _).deriv, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    simp only [deriv_const', norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, ← mul_pow, mul_assoc, mul_div_cancel₀ _ ht.ne']
  · calc
      V 0 = ‖f 0‖^2 + bill c 0 (g 0) 0 0 := by simp [V, bill]
      _ ≤ (d*T)^2 + c * 5 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hf₀ _) (bill_above hc.le ..)

      _ = _ := by unfold c; ring

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.HarmonicEstimates

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.LocalTransportStability
section

/-!
# Local stability of polylogarithmic transport

A successful excursion disk supplies return labels that persist for nearby
markings. This follows from analytic families of logarithms and locally
constant winding numbers. Compactness then gives a finite common family.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

open Metric Filter Topology

namespace HorizontalDisc
open Real (exp)

lemma uniformize {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Preorder I] [IsDirectedOrder I] [Nonempty I] {K : Set Y} (hc : IsCompact K) (x : X)
    (P : I → X × Y → Prop) (hm : Monotone P)
    (h : ∀ y ∈ K, ∃ i, ∀ᶠ p in 𝓝 (x,y), P i p) :
    ∃ i, ∀ᶠ x' in 𝓝 x, ∀ y ∈ K, P i (x',y) := by
  let S i := interior {p | P i p}
  have hcvr : ({x} : Set X) ×ˢ K ⊆ ⋃ i, S i := by
    rintro ⟨x',y⟩ ⟨hx, hy⟩
    obtain rfl : x' = x := hx
    obtain ⟨i,hi⟩ := h y hy
    exact Set.mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr hi⟩
  have hd : Monotone S := fun _ _ h => interior_mono (fun p => hm h p)
  obtain ⟨i,hi⟩ := (isCompact_singleton.prod hc).elim_directed_cover
    S (fun _ => isOpen_interior) hcvr hd.directed_le
  exact ⟨i, hc.eventually_forall_of_forall_eventually fun _ hy =>
    mem_interior_iff_mem_nhds.mp (hi ⟨rfl, hy⟩)⟩

lemma turns_exists (z : ℂ) : ∃ n : ℤ, z = Complex.log (spin z) / (tatePeriod) + n :=
  spin_eq.mp (spin_log (spin_ne z)).symm

def turns (z : ℂ) : ℤ := (turns_exists z).choose

lemma turns_spec (z : ℂ) : z = Complex.log (spin z) / (tatePeriod) + turns z :=
  (turns_exists z).choose_spec

lemma cont_turns {z} (h : spin z ∈ Complex.slitPlane) : ContinuousAt turns z := by
  rw [Complex.isometry_intCast.isEmbedding.isInducing.continuousAt_iff]
  rw [show Int.cast (R := ℂ) ∘ turns = fun z => z - Complex.log (spin z) / (tatePeriod) from
    funext fun w => (sub_eq_iff_eq_add'.mpr (turns_spec w)).symm]
  exact continuousAt_id.sub ((continuous_spin.continuousAt.clog h).div_const _)

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ}

lemma turns_coordinateLog {x v : s.Q → ℂ} (h : EqOutside i v x) :
    v = coordinateLog i x (spin (v i)) + Pi.single i (turns (v i - x i) : ℂ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa [coordinateLog, spin_sub, add_assoc] using (sub_eq_iff_eq_add'.mp (turns_spec (v i - x i)))
  rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, coordinateLog_still hj]
  exact h j hj

lemma turns_principalSheetLog {z w : ℂ} {b : ZMod N} (h : spin w = sheetFactor z b) :
    w = principalSheetLog z b + turns w := by
  rw [principalSheetLog, ← h]
  exact turns_spec w

lemma a_mem (a : s.Sheet c i (ZMod N)) : a.1.val ∈ s.support c :=
  (s.mem_active.mp a.1.property).1

variable [NeZero N] {ε H : ℝ} {E : ℕ}

/-! ### At one nominal query -/

abbrev Query (s : Shape) := ((s.Q → ℂ) × (s.Q → ℂ)) × ℂ

variable (c i N ε H E)

structure NominalReturnDisk (x y : s.Q → ℂ) (z : ℂ) where
  hpos : 0 < H
  hx : s.EndpointTube c i H E x
  hy : s.EndpointTube c i H E y
  hxy : EqOutside i x y
  hz : dist z (spin (y i)) ≤ exp (-2*H)
  ℓ : ℂ → s.Q → ℂ
  W : ℂ → s.SheetLogFamily N
  diskWitness : s.DiskWitness c i ε H E x y z ℓ W

variable {c i N ε H E} {x y : s.Q → ℂ} {z : ℂ}

namespace NominalReturnDisk

variable (r : NominalReturnDisk c i N ε H E x y z)

include r

lemma hz' : dist z (spin (y i)) ≤ exp (-H) :=
  r.hz.trans (Real.exp_le_exp.mpr (by linarith [r.hpos]))

/-- Log family. -/
def L (t : (Query s × ℂ)) :=
  r.ℓ t.2 - r.ℓ 0 + coordinateLog i t.1.1.2 t.1.2

lemma L_start (p) : r.L (p,0) = coordinateLog i p.1.2 p.2 := by simp [L]

lemma L_nom (t) : r.L ((((x,y),z)),t) = r.ℓ t := by simp [L, r.diskWitness.start]

lemma L_along (p) {t} (ht : t ∈ (closedBall (0 : ℂ) 1)) : EqOutside i (r.L (p,t)) p.1.2 := by
  intro j hj
  rw [L, Pi.add_apply, Pi.sub_apply, coordinateLog_still hj,
    r.diskWitness.along _ ht _ hj, r.diskWitness.along 0 (by simp) _ hj, sub_self, zero_add]

lemma L_ana {t} (ht : t ∈ (closedBall (0 : ℂ) 1)) : AnalyticAt ℂ r.L ((((x,y),z)),t) := by
  unfold L
  refine (((r.diskWitness.reg.logAna _ ht).comp analyticAt_snd).sub analyticAt_const).add ?_
  exact coordinateLog_comp_ana i (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst))
    (analyticAt_snd.comp analyticAt_fst) (r.hz'.trans_lt r.hy.away)

/-- Relative factor. -/
def ratio (a : (s.Sheet c i (ZMod N))) (t : (Query s × ℂ)) :=
  sheetFactor (dot a.1 (r.L t)) a.2 / spin (r.W t.2 a.1 a.2)

/-- Sheet-log family by principal log increment. -/
def Z (t : (Query s × ℂ)) (a : (s.Sheet c i (ZMod N))) :=
  r.W t.2 a.1 a.2 + Complex.log (r.ratio a t) / (tatePeriod)

lemma ratio_nom {t} (ht : t ∈ (closedBall (0 : ℂ) 1)) (a : (s.Sheet c i (ZMod N))) : r.ratio a ((((x,y),z)),t) = 1 := by
  rw [ratio, L_nom, ← r.diskWitness.reg.spin_eq (a_mem a) _ ht, div_self (spin_ne _)]

lemma ratio_ana {t} (ht : t ∈ (closedBall (0 : ℂ) 1)) (a : (s.Sheet c i (ZMod N))) : AnalyticAt ℂ (r.ratio a) ((((x,y),z)),t) := by
  have ha := (r.diskWitness.reg.sheetAna _ (a_mem a) a.2 _ ht).comp (analyticAt_snd (p := ((((x,y),z)),t)))
  exact ((sheetFactor_ana _ _).comp (dot_ana _ (r.L_ana ht))).div (spin_ana_comp ha) (spin_ne _)

lemma Z_nom {t} (ht : t ∈ (closedBall (0 : ℂ) 1)) (a : (s.Sheet c i (ZMod N))) : r.Z ((((x,y),z)),t) a = r.W t a.1 a.2 := by
  simp [Z, r.ratio_nom ht]

lemma Z_ana {t} (ht : t ∈ (closedBall (0 : ℂ) 1)) : AnalyticAt ℂ r.Z ((((x,y),z)),t) := by
  rw [analyticAt_pi_iff]
  intro a
  exact ((r.diskWitness.reg.sheetAna _ (a_mem a) a.2 _ ht).comp analyticAt_snd).add
    ((r.ratio_ana ht a).clog (by simp [r.ratio_nom ht])).div_const

def HasSheetFactors (t : (Query s × ℂ)) : Prop :=
  ∀ a : (s.Sheet c i (ZMod N)), spin (r.Z t a) = sheetFactor (dot a.1 (r.L t)) a.2

lemma foils_ev {t} (ht : t ∈ (closedBall (0 : ℂ) 1)) : ∀ᶠ u in 𝓝 ((((x,y),z)),t), r.HasSheetFactors u := by
  refine eventually_all.mpr fun a => ?_
  filter_upwards [(r.ratio_ana ht a).continuousAt.eventually_ne
    (show _ ≠ 0 by simp [r.ratio_nom ht])] with u hu
  rw [Z, spin_add, spin_log hu, ratio, mul_div_cancel₀ _ (spin_ne _)]

/-! ### Logarithm branches at the perturbed marking

At an exit point encode the label by turns, of
`L_i - x_i` and `Z` (at active sheets). They record precisely the
jumps from the endpoint reference branches, and are locally constant
throughout the joint family where we're reading them: the exponentials
live in the slit plane. To check this on the sheet side, use the
log jump first to see the letter arguments are in the convergence zone.
-/

def off (t : (Query s × ℂ)) := dist (spin (r.L t i)) (spin (t.1.1.1 i))

def wind (t : (Query s × ℂ)) (a : (s.Sheet c i (ZMod N))) := turns (r.Z t a)

def readout (t : (Query s × ℂ)) := (turns (r.L t i - t.1.1.1 i), r.wind t)

lemma L_label (p : Query s) (hp : EqOutside i p.1.1 p.1.2) {t} (ht : t ∈ (closedBall (0 : ℂ) 1)) :
    r.L (p,t) = coordinateLog i p.1.1 (spin (r.L (p,t) i)) + Pi.single i ((r.readout (p,t)).1 : ℂ) :=
  turns_coordinateLog fun j hj => (r.L_along p ht j hj).trans (hp j hj).symm

lemma Z_label {t : (Query s × ℂ)} (hf : r.HasSheetFactors t) (a : (s.Sheet c i (ZMod N))) :
    r.Z t a = principalSheetLog (dot a.1 (r.L t)) a.2 + (r.readout t).2 a :=
  turns_principalSheetLog (hf a)

lemma off_cont {t} (ht : t ∈ (closedBall (0 : ℂ) 1)) : ContinuousAt r.off ((((x,y),z)),t) := by
  have h₁ := continuousAt_pi.mp (r.L_ana ht).continuousAt i
  have h₂ : Continuous (fun u : (Query s × ℂ) => spin (u.1.1.1 i)) := by unfold spin; fun_prop
  unfold off; simp_rw [dist_eq_norm]
  exact ((continuous_spin.continuousAt.comp h₁).sub h₂.continuousAt).norm

lemma wind_cont {t} (ht : t ∈ (closedBall (0 : ℂ) 1))
    (hu : ∀ a ∈ s.support c, ‖spin (dot a (r.L ((((x,y),z)),t)))‖ < 1) :
    ContinuousAt r.wind ((((x,y),z)),t) := by
  refine continuousAt_pi.mpr fun a => ContinuousAt.comp (cont_turns ?_)
    (continuousAt_pi.mp (r.Z_ana ht).continuousAt a)
  rw [(r.foils_ev ht).self_of_nhds a]
  exact sheetFactor_slit (hu _ (a_mem a)) _

lemma local_read {t} (ht : t ∈ (closedBall (0 : ℂ) 1)) (hn : r.off ((((x,y),z)),t) ≤ exp (-4.25*H)) :
    ∀ᶠ u in 𝓝 ((((x,y),z)),t), r.readout u = r.readout ((((x,y),z)),t) := by
  suffices ContinuousAt r.readout ((((x,y),z)),t) from (by simpa using this.tendsto)
  have hn' : r.off ((((x,y),z)),t) ≤ exp (-H) :=
    hn.trans (Real.exp_le_exp.mpr (by linarith [r.hpos]))
  refine ContinuousAt.prodMk ?_ (r.wind_cont ht ?_)
  · refine ContinuousAt.comp (cont_turns ?_)
      ((continuousAt_pi.mp (r.L_ana ht).continuousAt i).sub (by fun_prop))
    rw [spin_sub]
    exact ratio_slit (hn'.trans_lt r.hx.away)
  · intro a ha
    rw [r.L_label (((x,y),z)) r.hxy ht, dot_add, dot_single, spin_add, spin_nat, spin_intCast,
      one_pow, mul_one]
    exact r.hx.upper _ hn' _ ha

lemma local_center : ∀ᶠ p in 𝓝 (((x,y),z)), r.wind (p,0) = 0 := by
  have hm : (0:ℂ) ∈ (closedBall (0 : ℂ) 1) := by simp
  have hc := r.wind_cont hm (by rw [L_start]; exact r.hy.upper _ r.hz')
  have he : r.wind ((((x,y),z)),0) = 0 := by
    funext a
    have H := r.Z_label (r.foils_ev hm).self_of_nhds a
    rw [r.Z_nom hm, r.L_nom, r.diskWitness.init _ (a_mem a)] at H
    exact (Int.cast_eq_zero (α := ℂ)).mp (add_eq_left.mp H.symm)
  have h : Tendsto (fun p => (p, (0:ℂ))) (𝓝 (((x,y),z))) (𝓝 ((((x,y),z)),0)) :=
    continuousAt_id.prodMk continuousAt_const
  have := hc.tendsto.comp h
  rw [he] at this
  simpa [Function.comp_def] using this

/-! ### Label at the nominal query -/

def label : s.Label c i N where
  good := {t | r.off ((((x,y),z)),t) < exp (-4.25*H)}
  d t := (r.readout ((((x,y),z)),t)).1
  wind t := (r.readout ((((x,y),z)),t)).2
  loc t ht := by
    change r.off ((((x,y),z)),t) < exp (-4.25*H) at ht
    have hm : (t : ℂ) ∈ (closedBall (0 : ℂ) 1) := by simp
    have h : Tendsto (fun u : Circle => ((((x,y),z)),(u : ℂ))) (𝓝 t) (𝓝 ((((x,y),z)),(t : ℂ))) :=
      continuousAt_const.prodMk continuous_subtype_val.continuousAt
    filter_upwards [h.eventually (r.local_read hm ht.le),
      h.eventually ((r.off_cont hm).eventually (gt_mem_nhds ht))]
        with _ he hg using ⟨hg, congrArg Prod.fst he, congrArg Prod.snd he⟩

lemma board : LabelCompatible r.label ε H x r.ℓ r.W where
  bad := by
    rw [show r.label.goodᶜ = {t : Circle | exp (-4.25*H) ≤
      dist (spin (r.ℓ t i)) (spin (x i))} by ext; simp [label, off, L_nom]]
    exact r.diskWitness.hit
  near t ht := by
    rw [← L_nom]
    exact lt_trans (show r.off ((((x,y),z)),t) < _ from ht) (Real.exp_lt_exp.mpr (by linarith [r.hpos]))
  log t _ := by
    rw [← L_nom]
    exact r.L_label (((x,y),z)) r.hxy (by simp)
  principalSheetLog t _ a := by
    have hm : (t : ℂ) ∈ (closedBall (0 : ℂ) 1) := by simp
    rw [← L_nom, ← r.Z_nom hm a]
    exact r.Z_label (r.foils_ev hm).self_of_nhds a

lemma test : HasHorizontalDisk ε H E x y r.label :=
  r.diskWitness.test r.board r.hpos r.hx r.hy r.hz

/-! ### Uniform persistence

Combine locally constant turns with other strict conditions.
In `local_keep` we arrange that if the parameter t is good at
the nominal marking then the corresponding turns are preserved
at (the same parameter t and) the perturbed marking. The conclusion
is local also in t (even across the boundary), so will globalize
over the disk by compactness.
-/

def Keep (u : (Query s × ℂ)) : Prop :=
  r.off ((((x,y),z)),u.2) < exp (-4.25*H) →
    r.off u ≤ exp (-4*H) ∧ r.readout u = r.readout ((((x,y),z)),u.2)

lemma local_keep {t} (ht : t ∈ (closedBall (0 : ℂ) 1)) : ∀ᶠ u in 𝓝 ((((x,y),z)),t), r.Keep u := by
  have h : Tendsto (fun u : (Query s × ℂ) => ((((x,y),z)),u.2)) (𝓝 ((((x,y),z)),t)) (𝓝 ((((x,y),z)),t)) :=
    continuousAt_const.prodMk continuousAt_snd
  have hc := r.off_cont ht
  rcases le_or_gt (r.off ((((x,y),z)),t)) (exp (-4.25*H)) with hn | hn
  · have hs := r.local_read ht hn
    have hp : r.off ((((x,y),z)),t) < exp (-4*H) :=
      hn.trans_lt (Real.exp_lt_exp.mpr (by linarith [r.hpos]))
    filter_upwards [hs, h.eventually hs, hc.eventually (gt_mem_nhds hp)] with
      _ h₁ h₂ h₃ _ using ⟨le_of_lt h₃, h₁.trans h₂.symm⟩
  · filter_upwards [h.eventually (hc.eventually (lt_mem_nhds hn))] with
      _ h₁ h₂ using (lt_asymm h₂ h₁).elim

structure Ready (B : ℝ) (u : (Query s × ℂ)) : Prop where
  logAna : AnalyticAt ℂ r.L u
  sheetAna : AnalyticAt ℂ r.Z u
  logBound : ‖r.L u‖ ≤ B
  sheetBound : ‖r.Z u‖ ≤ B
  foils : r.HasSheetFactors u
  away : exp (-5*H) ≤ r.off u
  keep : r.Keep u

lemma uniform_ready :
    ∃ B, ∀ᶠ p in 𝓝 (((x,y),z)), ∀ t ∈ (closedBall (0 : ℂ) 1), r.Ready B (p,t) := by
  refine uniformize (isCompact_closedBall ..) (((x,y),z)) r.Ready ?_ ?_
  · exact fun _ _ hb _ h =>
      { h with logBound := h.logBound.trans hb, sheetBound := h.sheetBound.trans hb }
  intro t ht
  obtain ⟨B,hB⟩ := exists_gt (max ‖r.L ((((x,y),z)),t)‖ ‖r.Z ((((x,y),z)),t)‖)
  obtain ⟨hl,hz⟩ := max_lt_iff.mp hB
  have ho : exp (-5*H) < r.off ((((x,y),z)),t) := by
    rw [off, L_nom]
    exact r.diskWitness.away t ht
  refine ⟨B, ?_⟩
  have la := r.L_ana ht
  have za := r.Z_ana ht
  filter_upwards [la.eventually_analyticAt, za.eventually_analyticAt,
    la.continuousAt.norm.eventually (gt_mem_nhds hl),
    za.continuousAt.norm.eventually (gt_mem_nhds hz),
    r.foils_ev ht, (r.off_cont ht).eventually (lt_mem_nhds ho), r.local_keep ht] with
      _ a b c d f g k using ⟨a, b, le_of_lt c, le_of_lt d, f, le_of_lt g, k⟩

lemma persist : ∃ B, ∀ᶠ p in 𝓝 (((x,y),z)), EqOutside i p.1.1 p.1.2 →
    ∃ ℓ w, SheetLogDisk H B p.1.1 p.1.2 p.2 r.label ℓ w := by
  obtain ⟨B,hB⟩ := r.uniform_ready
  refine ⟨B, ?_⟩
  filter_upwards [hB, r.local_center] with p hr hc hp
  have htD (t : Circle) : (t : ℂ) ∈ (closedBall (0 : ℂ) 1) := by simp
  exact ⟨fun t => r.L (p,t), fun t => r.Z (p,t), {
    log_ana := fun _ ht => (hr _ ht).logAna.comp (analyticAt_const.prod analyticAt_id)
    principalSheetLog_ana := fun _ ht => (hr _ ht).sheetAna.comp (analyticAt_const.prod analyticAt_id)
    log_bound := fun _ ht => (hr _ ht).logBound
    principalSheetLog_bound := fun _ ht => (hr _ ht).sheetBound
    along := fun _ => r.L_along p
    sheetFactor := fun _ ht => (hr _ ht).foils
    away := fun _ ht => (hr _ ht).away
    near := fun t ht => ((hr _ (htD t)).keep ht).1
    log_start := r.L_start p
    principalSheetLog_start := fun a => by
      simpa [readout, hc] using r.Z_label (hr 0 (by simp)).foils a
    log_exit := fun t ht => by
      have he := r.L_label p hp (htD t)
      rw [((hr _ (htD t)).keep ht).2] at he
      exact he
    principalSheetLog_exit := fun t ht a => by
      have he := r.Z_label (hr _ (htD t)).foils a
      rw [((hr _ (htD t)).keep ht).2] at he
      exact he }⟩

end NominalReturnDisk

/-! ### Uniformizing also over the query disk -/

lemma uniformize_disk {X I : Type*} [TopologicalSpace X]
    [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (r : ℝ) (x : X) (q : X → ℂ) (hq : Continuous q)
    (P : I → X × ℂ → Prop) (hm : Monotone P)
    (h : ∀ z, dist z (q x) ≤ r → ∃ i, ∀ᶠ p in 𝓝 (x,z), P i p) :
    ∃ i, ∀ᶠ x' in 𝓝 x, ∀ z, dist z (q x') ≤ r → P i (x',z) := by
  let f (p : X × ℂ) := (p.1, p.2 + q p.1)
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨i,hi⟩ := uniformize (isCompact_closedBall 0 r) x (fun i p => P i (f p))
    (fun _ _ h _ => hm h _)
    (fun z hz => (h _ (by simpa [dist_eq_norm] using hz)).imp
      (fun _ h => hc.continuousAt.eventually h))
  exact ⟨i, hi.mono fun y hy z hz => by
    simpa [f] using hy (z-q y) (by simpa [dist_eq_norm] using hz)⟩

lemma tube (hx : s.EndpointTube c i H E x) : ∃ B, ∀ᶠ v in 𝓝 x, s.Tube c i N H B v := by
  let n (p : (s.Q → ℂ) × ℂ) := coordinateLog i p.1 p.2
  let U p := ∀ a ∈ s.support c, ‖spin (dot a (n p))‖ < 1
  let w p (b : s.Sheet c i (ZMod N)) := principalSheetLog (dot b.1 (n p)) b.2
  have hloc (z) (hz : dist z (spin (x i)) ≤ exp (-H)) :
      ∃ B, ∀ᶠ p in 𝓝 (x,z), U p ∧ ‖n p‖ ≤ B ∧ ‖w p‖ ≤ B := by
    have hn : AnalyticAt ℂ n (x,z) :=
      coordinateLog_comp_ana i analyticAt_fst analyticAt_snd (hz.trans_lt hx.away)
    have hu : U (x,z) := hx.upper z hz
    have hue : ∀ᶠ p in 𝓝 (x,z), U p :=
      (s.support c).eventually_all.mpr fun a ha =>
        (spin_ana_comp (dot_ana a hn)).continuousAt.norm.eventually (gt_mem_nhds (hu a ha))
    have hw : AnalyticAt ℂ w (x,z) :=
      analyticAt_pi_iff.mpr fun b =>
        (principalSheetLog_ana (hu _ (a_mem b)) b.2).comp_of_eq (dot_ana _ hn) rfl
    obtain ⟨B,hB⟩ := exists_gt (max ‖n (x,z)‖ ‖w (x,z)‖)
    obtain ⟨hnB,hwB⟩ := max_lt_iff.mp hB
    refine ⟨B, ?_⟩
    filter_upwards [hue, hn.continuousAt.norm.eventually (gt_mem_nhds hnB),
      hw.continuousAt.norm.eventually (gt_mem_nhds hwB)] with
        p h h₁ h₂ using ⟨h, le_of_lt h₁, le_of_lt h₂⟩
  have hc : Continuous (fun v : s.Q → ℂ => spin (v i)) := by unfold spin; fun_prop
  obtain ⟨B,hB⟩ := uniformize_disk (exp (-H)) x _ hc
    (fun B p => U p ∧ ‖n p‖ ≤ B ∧ ‖w p‖ ≤ B)
    (fun _ _ hb _ h => ⟨h.1, h.2.1.trans hb, h.2.2.trans hb⟩) hloc
  refine ⟨B, ?_⟩
  filter_upwards [hB, hc.norm.continuousAt.eventually (lt_mem_nhds hx.away)] with v hv ha
  exact ⟨ha, fun z hz => (hv z hz).1, fun z hz => (hv z hz).2.1, fun z hz b =>
    (norm_le_pi_norm (w (v,z)) b).trans (hv z hz).2.2⟩

/-- To provide a finite robust menu, it suffices to construct one
diskWitness for each query at the nominal endpoints. -/
theorem exists_finite_menu (hH : 0 < H)
    (hx : s.EndpointTube c i H E x) (hy : s.EndpointTube c i H E y) (hxy : EqOutside i x y)
    (h : ∀ z, dist z (spin (y i)) ≤ exp (-2*H) →
      exp (-3*H) ≤ dist z (spin (x i)) →
      ∃ ℓ, ∃ W : ℂ → s.SheetLogFamily N, s.DiskWitness c i ε H E x y z ℓ W) :
    ∃ m : Finset (s.Label c i N), ReturnLabels ε H E m x y := by
  classical
  let P (k : ℝ × Finset (s.Label c i N)) (p : Query s) :=
    EqOutside i p.1.1 p.1.2 → exp (-3*H) ≤ dist p.2 (spin (p.1.1 i)) →
      ∃ L ∈ k.2, HasHorizontalDisk ε H E x y L ∧ ∃ ℓ w, SheetLogDisk H k.1 p.1.1 p.1.2 p.2 L ℓ w
  have hm : Monotone P := by
    intro k k' hle p hp ha hd
    obtain ⟨L,hL,ht,ℓ,w,hw⟩ := hp ha hd
    exact ⟨L, hle.2 hL, ht, ℓ, w, hw.mono hle.1⟩
  have hloc (z) (hz : dist z (spin (y i)) ≤ exp (-2*H)) :
      ∃ k, ∀ᶠ p in 𝓝 ((x,y),z), P k p := by
    rcases lt_or_ge (dist z (spin (x i))) (exp (-3*H)) with hd | hd
    · have hc : Continuous (fun p : Query s => dist p.2 (spin (p.1.1 i))) := by unfold spin; fun_prop
      refine ⟨(0, ∅), ?_⟩
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hd)] with
        p he _ hd' using (not_lt_of_ge hd' he).elim
    · obtain ⟨ℓ,W,hr⟩ := h z hz hd
      let r : NominalReturnDisk c i N ε H E x y z := ⟨hH, hx, hy, hxy, hz, ℓ, W, hr⟩
      obtain ⟨B,hB⟩ := r.persist
      exact ⟨(B,{r.label}), hB.mono fun _ hb ha _ => ⟨r.label, by simp, r.test, hb ha⟩⟩
  obtain ⟨k,hk⟩ := uniformize_disk (exp (-2*H)) (x,y) (fun v => spin (v.2 i))
    (by unfold spin; fun_prop) P hm hloc
  obtain ⟨B,hB⟩ := tube (N := N) hx
  obtain ⟨C,hC⟩ := tube (N := N) hy
  refine ⟨k.2.filter (HasHorizontalDisk ε H E x y), fun _ h => (Finset.mem_filter.mp h).2,
    max k.1 (max B C), ?_⟩
  filter_upwards [hk, continuousAt_fst.eventually hB, continuousAt_snd.eventually hC]
    with p hp hb hc ha
  refine ⟨ha, hb.mono (by simp), hc.mono (by simp), ?_⟩
  intro z hz hd
  obtain ⟨L,hL,ht,ℓ,w,hw⟩ := hp z hz ha hd
  exact ⟨L, Finset.mem_filter.mpr ⟨hL,ht⟩, ℓ, w, hw.mono (le_max_left ..)⟩

end HorizontalDisc

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.DiskExcursionProof
section

/-!
# Construction of controlled polylogarithmic disks

Start from a cylinder disk and cut it twice by subharmonic potentials. The
first cut avoids zeros of the sheet factors. The second controls the continued
moments after lifting the sheet logarithms. Stability gives a common finite
family of return labels near the endpoint markings.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

open Filter Metric OAI.NumberTheory.Transcendence.Schanuel DiskReturn
open Real (exp)

namespace Shape

variable (s : Shape)

structure BoundedLogDisk (c : s.Code) (H K : ℝ) (ℓ : ℂ → s.Q → ℂ) : Prop where
  ana : AnalyticOnNhd ℂ ℓ (closedBall (0 : ℂ) 1)
  size : ∀ z ∈ (closedBall (0 : ℂ) 1), ‖ℓ z‖ ≤ K * H
  anchor : s.Anchorage c H (ℓ 0)

def monomialFactor (a : s.Q →₀ ℕ) (v : s.Q → ℂ) := 1 - spin (dot a v)

def AwayFromZeros (c : s.Code) (J : ℝ) (v : s.Q → ℂ) : Prop :=
  ∀ a : s.support c, exp (-(J^3)) ≤ ‖s.monomialFactor a v‖

def Initialized (c : s.Code) {N : ℕ} (v : s.Q → ℂ) (V : s.SheetLogFamily N) : Prop :=
  ∀ a ∈ s.support c, V a = principalSheetLog (dot a v)

variable {s} {c : s.Code} {H J K : ℝ} {E : ℕ} {a : s.Q →₀ ℕ} {ℓ : ℂ → s.Q → ℂ}

lemma BoundedLogDisk.comp (h : s.BoundedLogDisk c H K ℓ) {g} (hg : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1))
    (h0 : g 0 = 0) (hm : Set.MapsTo g (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) :
    s.BoundedLogDisk c H K (ℓ ∘ g) :=
  ⟨h.ana.comp hg hm, fun _ hz => h.size _ (hm hz), by simpa [h0] using h.anchor⟩

namespace Budget

variable (b : s.Budget c H J K E)
include b

lemma cut_cost_lt_one : 6/J < 1 :=
  (div_lt_one b.pos_J).mpr (by linarith only [b.big])

variable (h : s.BoundedLogDisk c H K ℓ)
include h

lemma monomialFactor_lo (ha : a ∈ s.support c) : exp (-J) ≤ ‖s.monomialFactor a (ℓ 0)‖ :=
  calc
    _ ≤ 1/4 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      linarith only [b.big, Real.add_one_le_exp J]
    _ ≤ ‖(1:ℂ)‖ - ‖spin (dot a (ℓ 0))‖ := by
      rw [norm_one]
      linarith only [h.anchor.letters a ha]
    _ ≤ _ := norm_sub_norm_le ..

lemma monomialFactor_hi (ha : a ∈ s.support c) (z) (hz : z ∈ (closedBall (0 : ℂ) 1)) :
    ‖s.monomialFactor a (ℓ z)‖ ≤ exp J := by
  have hs : ‖spin (dot a (ℓ z))‖ ≤ exp (J/2) := by
    rw [spin, Complex.norm_exp, Real.exp_le_exp]
    refine (Complex.re_le_norm _).trans ((norm_tau_mul _).trans ?_)
    linarith only [b.dot_cost (h.size z hz) ha, b.big]
  have hj : 2 ≤ exp (J/2) := by
    linarith only [b.big, Real.add_one_le_exp (J/2)]
  calc
    _ ≤ 1 + exp (J/2) := (norm_sub_le ..).trans (add_le_add norm_one.le hs)
    _ ≤ 2 * exp (J/2) := by linarith only [hj]
    _ ≤ exp (J/2) * exp (J/2) := mul_le_mul_of_nonneg_right hj (by positivity)
    _ = _ := by rw [← Real.exp_add, add_halves]

lemma cut_away_from_zeros : HarmonicEstimates.HasCutPotential (6/J) (fun z => s.AwayFromZeros c J (ℓ z)) := by
  have hj := b.pos_J
  unfold AwayFromZeros
  refine (HarmonicEstimates.exists_cut_forall (e := 2*J/J^3) ?_).mono ?_
  · intro a
    exact HarmonicEstimates.cut_away_from_zeros hj.le (by positivity)
      (fun z hz => analyticAt_const.sub (spin_ana_comp (dot_ana _ (h.ana z hz))))
      (b.monomialFactor_lo h a.prop) (b.monomialFactor_hi h a.prop)
  · rw [Fintype.card_coe]
    calc
      _ ≤ J * (2*J/J^3) := mul_le_mul_of_nonneg_right b.cap.size (by positivity)
      _ = 2/J := by field_simp
      _ ≤ _ := by gcongr; norm_num

variable {N : ℕ} [NeZero N]
variable (hd : ∀ z ∈ (closedBall (0 : ℂ) 1), s.AwayFromZeros c J (ℓ z))
include hd

lemma exists_sheet_logs (hn : J ≤ N) :
    ∃ W : ℂ → s.SheetLogFamily N, s.AnalyticSheetTransport c ℓ W ∧ s.Initialized c (ℓ 0) (W 0) := by
  have hh (a) (ha : a ∈ s.support c) (j : ZMod N) :=
    liftLog (f := fun t => sheetFactor (dot a (ℓ t)) j)
      (fun z hz => (sheetFactor_ana _ _).comp_of_eq (dot_ana _ (h.ana z hz)) rfl)
      (fun z hz => sheetFactor_ne (norm_pos_iff.mp
        ((Real.exp_pos _).trans_le (hd z hz ⟨a,ha⟩))) j)
      (spin_principalSheetLog (h.anchor.upper a ha) j)
  choose! u hu u0 ue using hh
  refine ⟨fun t a j => u a j t / (tatePeriod),
    ⟨h.ana, fun a ha j z hz => (hu a ha j z hz).div_const, ?_, ?_⟩, ?_⟩
  · intro a ha j z hz
    filter_upwards [ue a ha j z hz] with t ht
    rw [spin, mul_div_cancel₀ _ tatePeriod_ne_zero]
    exact ht
  · intro a ha z hz
    refine (b.dot_cost (h.size z hz) ha).trans_lt ?_
    linarith only [hn, b.pos_J]
  · intro a ha
    funext j
    dsimp only
    rw [u0 a ha j, mul_div_cancel_left₀ _ tatePeriod_ne_zero]

variable {W : ℂ → s.SheetLogFamily N}

lemma cut_moment_bound (r : s.AnalyticSheetTransport c ℓ W) (hi : s.Initialized c (ℓ 0) (W 0))
    (ha : a ∈ s.support c) (k : ℕ) (hk : k < s.R) :
    HarmonicEstimates.HasCutPotential (6/J^4) (fun z => ‖s.continuedMoments (ℓ z) (W z) a k‖ ≤ J^(s.R+6)) := by
  let u z := ∑ j, W z a j
  have hu : AnalyticOnNhd ℂ u (closedBall (0 : ℂ) 1) := fun z hz =>
    Finset.analyticAt_fun_sum _ fun j _ => r.sheetAna a ha j z hz
  have hj := b.one_J
  have hp := b.pos_J
  have h3 : J ≤ J^3 := le_self_pow₀ hj (by decide)
  have e : 6/J^4 = 6*(J^(s.R+1)*J^3)^2 / (J^(s.R+6))^2 := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e]
  refine HarmonicEstimates.cut_norm_le_of_deriv_le (L := fun z => (tatePeriod) * u z) (by positivity) (by positivity)
    (by positivity) (r.continuedMoments_ana ha k) (analyticOnNhd_const.mul hu) ?_ ?_ ?_
  · rw [continuedMoments, hi a ha, continueMoment_principalSheetLog N (h.anchor.upper a ha)
      (r.slack a ha _ (by simp))]
    exact (b.standardMoments_cost h.anchor a ha k hk).trans
      (le_mul_of_one_le_right (by positivity) (hj.trans h3))
  · intro z hz
    have he : Complex.exp ((tatePeriod) * u z) = s.monomialFactor a (ℓ z) :=
      spin_sum_sheet fun j => r.spin_eq ha j hz
    rw [abs_le, ← Real.exp_le_exp, ← Real.exp_le_exp (x := ((tatePeriod) * u z).re),
      ← Complex.norm_exp, he]
    exact ⟨hd z hz ⟨a,ha⟩, (b.monomialFactor_hi h ha z hz).trans (Real.exp_le_exp.mpr h3)⟩
  · intro z hz
    rw [(r.continuedMoments_deriv ha hz k).deriv, norm_mul, norm_pow, norm_neg, norm_neg,
      ((hu z hz).differentiableAt.hasDerivAt.const_mul (tatePeriod)).deriv, norm_mul, mul_comm]
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · have : ‖dot a (ℓ z)‖ ≤ J := (b.dot_cost (h.size z hz) ha).trans (by linarith only [hj])
      exact (pow_le_pow_left₀ (norm_nonneg _) this _).trans (pow_le_pow_right₀ hj (by omega))
    · exact le_mul_of_one_le_left (norm_nonneg _) one_le_norm_tau

lemma cut_all_moment_bounds (r : s.AnalyticSheetTransport c ℓ W) (hi : s.Initialized c (ℓ 0) (W 0)) :
    HarmonicEstimates.HasCutPotential (6/J) (fun z => ∀ j : ↥(s.support c) × Fin s.R,
      ‖s.continuedMoments (ℓ z) (W z) j.1 j.2‖ ≤ J^(s.R+6)) := by
  refine (HarmonicEstimates.exists_cut_forall (e := 6/J^4) fun j =>
    b.cut_moment_bound h hd r hi j.1.prop _ j.2.isLt).mono ?_
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
  have hp := b.pos_J
  calc
    _ ≤ J*J*(6/J^4) := by
      gcongr
      · exact b.cap.size
      · exact b.r
    _ = 6/J^2 := by field_simp
    _ ≤ _ := by
      gcongr
      exact le_self_pow₀ b.one_J (by decide)

omit hd

lemma exists_controlled_return_disk {x t : ℂ} {ε : ℝ} {f : ℂ → ℂ} (w : StoppingDisks)
    (hf : Returns 0 H K ε x t f) (hn : J ≤ N) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ Set.MapsTo g (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      Returns 0 H K (ε + 6/J + 6/J) x t (f ∘ g) ∧
      ∃ W : ℂ → s.SheetLogFamily N, s.AnalyticSheetTransport c (ℓ ∘ g) W ∧
        s.Initialized c (ℓ (g 0)) (W 0) ∧
        ∀ z ∈ (closedBall (0 : ℂ) 1), s.GradedGLBounds H E (s.flagOfMoments c (ℓ (g z)) (s.continuedMoments (ℓ (g z)) (W z))) := by
  obtain ⟨g,ga,g0,gm,gd,gr⟩ := (b.cut_away_from_zeros h).cut w b.cut_cost_lt_one hf
  have h' := h.comp ga g0 gm
  obtain ⟨W,r,hi⟩ := b.exists_sheet_logs h' gd hn
  obtain ⟨q,qa,q0,qm,qb,qr⟩ := (b.cut_all_moment_bounds h' gd r hi).cut w b.cut_cost_lt_one gr
  refine ⟨g ∘ q, by simp [q0, g0], gm.comp qm, qr, W ∘ q, r.comp qa qm,
    by simpa [q0] using hi, ?_⟩
  exact fun z hz => b.trims (h.size _ (gm (qm hz)))
    (fun a ha k hk => qb z hz (⟨a,ha⟩, ⟨k,hk⟩))

end Budget

/-- Cylinder supply at this height and error. -/
def CylinderExistence (H K ε : ℝ) : Prop :=
  ∀ x t : ℂ, ‖x‖ ≤ H → ‖t‖ ≤ exp H →
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1) ∧ f 0 = x ∧ (∀ z ∈ (closedBall (0 : ℂ) 1), ‖f z‖ ≤ K * H) ∧
      Returns 0 H K ε (Complex.exp x) t (Complex.exp ∘ f)

namespace Budget

variable (b : s.Budget c H J K E)
variable {ε : ℝ} {x y : s.Q → ℂ} {i : s.Q} {z : ℂ}
include b

lemma start (hx : s.AdmissibleEndpoint c H x) (hy : s.AdmissibleEndpoint c H y)
    (hz : dist z (spin (y i)) ≤ exp (-2*H)) (supply : CylinderExistence H K ε) :
    ∃ ℓ : ℂ → s.Q → ℂ, s.BoundedLogDisk c H K ℓ ∧ ℓ 0 = coordinateLog i y z ∧
      (∀ t, EqOutside i (ℓ t) y) ∧
      Returns 0 H K ε z (spin (x i)) (fun t => spin (ℓ t i)) := by
  obtain ⟨ha,hs⟩ := b.center hy hz
  have hq : H/4 ≤ H := by linarith only [b.pos_H]
  obtain ⟨f,fa,f0,fb,fr⟩ := supply _ _ ((ha.lin i).trans hq)
    (((hx.anchorage b.pos_H.le).spin_upper i).trans (Real.exp_le_exp.mpr hq))
  let ℓ (t : ℂ) (j : s.Q) := if j = i then f t / tatePeriod else y j
  have l0 : ℓ 0 = coordinateLog i y z := by
    funext j
    by_cases h : j = i
    · subst j; simp [ℓ, f0]
    rw [coordinateLog_still h]; exact ite_eq_right h
  refine ⟨ℓ, ⟨?_, ?_, by rwa [l0]⟩, l0, fun _ _ h => ite_eq_right h, ?_⟩
  · intro t ht
    refine analyticAt_pi_iff.mpr fun j => ?_
    by_cases h : j = i
    · simp only [ite_eq_left h]
      exact (fa t ht).div_const
    · simp only [ite_eq_right h]
      exact analyticAt_const
  · intro t ht
    refine (pi_norm_le_iff_of_nonneg (b.pos_H.le.trans b.h_room)).mpr fun j => ?_
    unfold ℓ
    split
    · exact (norm_div_tau _).trans (fb t ht)
    · exact (hy.size j).trans ((div_le_self b.pos_H.le (by norm_num)).trans b.h_room)
  · unfold spin at hs
    rw [hs] at fr
    simpa [spin, ℓ, mul_div_cancel₀ _ tatePeriod_ne_zero, Function.comp_def] using fr

lemma menu (w : StoppingDisks) (supply : CylinderExistence H K (ε/2))
    (htoll : ε/2 + 6/J + 6/J ≤ ε)
    (hx : s.AdmissibleEndpoint c H x) (hy : s.AdmissibleEndpoint c H y) (hxy : EqOutside i x y)
    {N : ℕ} [NeZero N] (hn : H^E ≤ (N:ℝ)) :
    ∃ m : Finset (s.Label c i N), ReturnLabels ε H E m x y := by
  apply HorizontalDisc.exists_finite_menu b.pos_H (b.pier hx i) (b.pier hy i) hxy
  intro z hz hsep
  obtain ⟨ℓ,h,h0,hst,hr⟩ := b.start hx hy hz supply
  obtain ⟨g,g0,_,gr,W,r,hi,htr⟩ := b.exists_controlled_return_disk h w hr (b.enough.trans hn)
  refine ⟨ℓ ∘ g, W, r, htr, fun _ _ => hst _, by simpa [g0] using h0,
    hi, ?_, (HarmonicEstimates.measure_bad_boundary_le gr).trans htoll⟩
  intro t ht
  refine lt_of_lt_of_le (lt_min ?_ ?_) (gr.avoid t ht)
  · exact lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith only [b.pos_H])) hsep
  · exact Real.exp_lt_exp.mpr (by linarith only [b.pos_H])

end Budget

end Shape

theorem MarkedDisk.of_estimates : MarkedDisk := by
  have w := StoppingDisks.of_estimates
  intro s C
  obtain ⟨E,hE⟩ := s.budgets C
  refine ⟨E, ?_⟩
  intro ε he
  obtain ⟨K,hK,hs⟩ := CylinderReturns.of_estimates w (ε/2) (half_pos he)
  filter_upwards [hE K hK, eventually_ge_atTop (24/ε)] with H hb high
  constructor
  · intro c x hc hx
    have b := hb c hc
    exact b.trims_flag (hx.anchorage b.pos_H.le)
  · intro c i N _ x y hn hc hx hy hxy
    have b := hb c hc
    refine b.menu w (hs H b.one_H) ?_ hx hy hxy hn
    have h := (div_le_iff₀ he).mp (high.trans b.hj)
    have h' : 6/(H^(C+2)) ≤ ε/4 := by
      rw [div_le_iff₀ b.pos_J]
      linarith only [h]
    linarith only [h']

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

end
end
