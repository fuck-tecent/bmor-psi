import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part051Amplification
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part069Blocks

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term
section

/-!
# Terms for the arithmetic tests

Very lightweight lattice form. Because shifts commute with meets and joins,
we store them at the leaves.

Our tests will supply the leaves by acting by polynomial gates on basic wires.
Here we just set up the form and the polynomial gates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

/-- Meet/join terms in shifted atoms. -/
inductive Term (α : Type*) where
  | leaf (a : α) (t : ℝ)
  | sup (u v : Term α)
  | inf (u v : Term α)

namespace Term

variable {α β γ X Y Z : Type*}

@[simp] def size : Term α → ℕ
  | .leaf _ _ => 1
  | .sup u v => u.size + v.size
  | .inf u v => u.size + v.size

theorem size_pos (u : Term α) : 0 < u.size := by
  induction u with
  | leaf => simp
  | sup _ _ a b | inf _ _ a b => simpa using add_pos a b

open Classical in
def support : Term α → Finset α
  | .leaf a _ => {a}
  | .sup u v => u.support ∪ v.support
  | .inf u v => u.support ∪ v.support

@[simp] theorem support_leaf (a : α) (t : ℝ) : support (.leaf a t) = {a} := rfl

@[simp] theorem mem_support_sup {a : α} {u v : Term α} :
    a ∈ (u.sup v).support ↔ a ∈ u.support ∨ a ∈ v.support :=
  open Classical in Finset.mem_union

@[simp] theorem mem_support_inf {a : α} {u v : Term α} :
    a ∈ (u.inf v).support ↔ a ∈ u.support ∨ a ∈ v.support :=
  open Classical in Finset.mem_union

@[simp] def interp [Min X] [Max X] (f : α → X) (shift : ℝ → X → X) : Term α → X
  | .leaf a t => shift t (f a)
  | .sup u v => u.interp f shift ⊔ v.interp f shift
  | .inf u v => u.interp f shift ⊓ v.interp f shift

@[simp] def map (g : α → β) : Term α → Term β
  | .leaf a t => .leaf (g a) t
  | .sup u v => .sup (u.map g) (v.map g)
  | .inf u v => .inf (u.map g) (v.map g)

@[simp] theorem size_map (g : α → β) (u : Term α) : (u.map g).size = u.size := by
  induction u <;> simp [*]

theorem mem_support_map {g : α → β} {u : Term α} {b : β} :
    b ∈ (u.map g).support ↔ ∃ a ∈ u.support, g a = b := by
  induction u <;> simp [*, or_and_right, exists_or, eq_comm]

@[simp] def bump (t : ℝ) : Term α → Term α
  | .leaf a s => .leaf a (s + t)
  | .sup u v => .sup (u.bump t) (v.bump t)
  | .inf u v => .inf (u.bump t) (v.bump t)

/-- Expand a binary operation over a pair of terms. -/
@[simp] def bi (g : α → β → γ) : Term α → Term β → Term γ
  | .leaf a t, v => (v.map (g a)).bump t
  | .sup u v, w => .sup (u.bi g w) (v.bi g w)
  | .inf u v, w => .inf (u.bi g w) (v.bi g w)

section
variable [Min X] [Max X] [Min Y] [Max Y]
  {s : ℝ → X → X} {s' : ℝ → Y → Y}

theorem interp_map (g : α → β) (f : β → X) (u : Term α) :
    (u.map g).interp f s = u.interp (f ∘ g) s := by induction u <;> simp [*]

theorem map_interp {f : α → X} {f' : α → Y} (g : X → Y)
    (mi : ∀ x y, g (x ⊓ y) = g x ⊓ g y)
    (ma : ∀ x y, g (x ⊔ y) = g x ⊔ g y)
    (sh : ∀ t x, g (s t x) = s' t (g x))
    (u : Term α) (h : ∀ a ∈ u.support, g (f a) = f' a) :
    g (u.interp f s) = u.interp f' s' := by
  induction u with
  | leaf a => simp [sh, h a (by simp)]
  | sup u v ihu ihv | inf u v ihu ihv =>
    simp only [interp, mi, ma, ihu (fun a ha => h _ (by simp [ha])), ihv (fun a ha => h _ (by simp [ha]))]

theorem interp_congr {f f' : α → X} (u : Term α)
    (h : ∀ a ∈ u.support, f a = f' a) :
    u.interp f s = u.interp f' s :=
  map_interp (s := s) (s' := s) id (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) u h

theorem interp_bump (f : α → X) (t : ℝ) (u : Term α)
    (mi : ∀ x y, s t (x ⊓ y) = s t x ⊓ s t y)
    (ma : ∀ x y, s t (x ⊔ y) = s t x ⊔ s t y)
    (add : ∀ v x, s (v+t) x = s t (s v x)) :
    (u.bump t).interp f s = s t (u.interp f s) := by induction u <;> simp [*]

end
end Term

/-! ## Polynomial gates -/

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

abbrev PolyGate (X : Type*) [Fintype X] [DecidableEq X] :=
  (Matrix X X (Polynomial ℂ))ˣ

def eval (z : ℂ) : PolyGate X →* (Matrix X X ℂ)ˣ :=
  Units.map (Polynomial.evalRingHom z).mapMatrix.toMonoidHom

theorem eval_mat (z : ℂ) (g : PolyGate X) :
    (eval z g).val = g.val.map (Polynomial.evalRingHom z) := rfl

end OAI.NumberTheory.Transcendence.Schanuel.Pairing
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Selection
section

/-! Selecting local data almost everywhere with a continuous transition. -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Travel

open MeasureTheory Filter Set Metric
open scoped Topology unitInterval

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]

private lemma null_ball {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ r > 0, ball x r ⊆ s ∧ μ (sphere x r) = 0 := by
  have bad := Measure.countable_meas_level_set_pos (μ := μ)
    (continuous_id.dist (continuous_const (y := x))).measurable
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨r,hgood,hr,hlt⟩ := (bad.dense_compl ℝ).exists_between hR
  exact ⟨r,hr,(ball_subset_ball hlt.le).trans h,
    le_antisymm (not_lt.mp hgood) bot_le⟩

variable {D : Type*}

private lemma select [CompactSpace X] (P : X → D → Prop)
    (h : ∀ x : X, ∃ d : D, ∀ᶠ y in 𝓝 x, P y d) :
    ∃ (g : X → D), (range g).Finite ∧ (∀ x, P x (g x)) ∧
      ∃ s : Set X, IsClosed s ∧ μ s = 0 ∧
        ∀ x ∉ s, ∀ᶠ y in 𝓝 x, g y = g x := by
  choose d hd using h
  choose r hr hgood hbad using fun x =>
    null_ball μ (show {y | P y (d x)} ∈ 𝓝 x from hd x)
  obtain ⟨F,-,hF⟩ := isCompact_univ.elim_nhds_subcover (fun x => ball x (r x))
    (fun x _ => ball_mem_nhds x (hr x))
  let pattern (x : X) : Set ↥F := {j | x ∈ ball j.val (r j.val)}
  have hn x : (pattern x).Nonempty := by
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    exact ⟨⟨j,hj⟩,h⟩
  let pick x := (hn x).choose
  refine ⟨fun x => d (pick x), (finite_range (fun j : ↥F => d j.val)).subset ?_,
    fun x => hgood _ (hn x).choose_spec, ⋃ j : ↥F, sphere j.val (r j.val),
    isClosed_iUnion_of_finite fun _ => isClosed_sphere,
    measure_iUnion_null fun _ => hbad _, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨pick x,rfl⟩

  · intro x hx
    have hloc : ∀ᶠ y in 𝓝 x, ∀ j, j ∈ pattern y ↔ j ∈ pattern x := by
      rw [eventually_all]
      intro j
      have ct : ContinuousAt (fun v => dist v j.val) x :=
        continuousAt_id.dist continuousAt_const
      have ne : dist x j.val ≠ r j.val :=
        fun e => hx (mem_iUnion.mpr ⟨j,e⟩)
      rcases lt_or_gt_of_ne ne with h|h
      · exact (ct.eventually_lt continuousAt_const h).mono fun _ hy => iff_of_true hy h
      · exact (continuousAt_const.eventually_lt ct h).mono fun _ hy =>
          iff_of_false hy.not_gt h.not_gt
    filter_upwards [hloc] with y hy
    apply congrArg (fun j : ↥F => d j.val)
    have hp : pattern y = pattern x := Set.ext hy
    unfold pick
    congr

private lemma thin {s : Set X} (hs : IsClosed s) (hμ : μ s = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : C(X,ℝ), (∀ x, 0 ≤ t x) ∧ (∀ x ∈ s, t x = 1) ∧ (∫ x, t x ∂μ) < δ := by
  obtain ⟨d,-,hd,hl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have l := tendsto_integral_thickenedIndicator_of_isClosed μ hs hd hl
  rw [measureReal_def,hμ,ENNReal.toReal_zero] at l
  obtain ⟨n,hn⟩ := (l.eventually (gt_mem_nhds hδ)).exists
  let t := thickenedIndicator (hd n) s
  refine ⟨⟨fun x => (t x : ℝ), NNReal.continuous_coe.comp t.continuous⟩,
    fun x => (t x).coe_nonneg, ?_, hn⟩
  intro x hx
  change (thickenedIndicator _ s x : ℝ) = _
  rw [thickenedIndicator_one _ _ hx,NNReal.coe_one]

theorem taper [CompactSpace X] (P : X → D → Prop)
    (h : ∀ x : X, ∃ d : D, ∀ᶠ y in 𝓝 x, P y d) (Y ε : ℝ) (hY : 0 < Y) (hε : 0 < ε) :
    ∃ (g : X → D) (a : C(X,I)) (q : C(X,ℝ)),
      (range g).Finite ∧ (∀ x, P x (g x)) ∧
      (∀ x, a x ≠ 0 → ∀ᶠ y in 𝓝 x, g y = g x) ∧
      (∀ x, 0 ≤ q x) ∧ (∀ x, a x ≠ 1 → Y ≤ q x) ∧ (∫ x, q x ∂μ) < ε := by
  obtain ⟨g,fg,hg,s,hs,hμ,loc⟩ := select μ P h
  have pos : 0 < 2 * Y := mul_pos zero_lt_two hY
  obtain ⟨t,tn,ts,ti⟩ := thin μ hs hμ (div_pos hε pos)
  let a : C(X,I) := ⟨fun x => projIcc 0 1 zero_le_one (2 - 2*t x),
    continuous_projIcc.comp (continuous_const.sub (continuous_const.mul t.continuous))⟩
  refine ⟨g,a,⟨fun x => (2*Y) * t x,continuous_const.mul t.continuous⟩,fg,hg,
    ?_,fun x => mul_nonneg pos.le (tn x),?_,?_⟩
  · intro x hx
    exact loc x fun hxs => hx (projIcc_of_le_left zero_le_one (by rw [ts x hxs]; norm_num))
  · intro x hx
    have ht : ¬ 1 ≤ 2 - 2*t x := fun h => hx (projIcc_of_right_le zero_le_one h)
    change Y ≤ (2*Y) * t x
    rw [mul_comm 2, mul_assoc]
    exact le_mul_of_one_le_right hY.le (by linarith only [ht])
  · change (∫ x, 2 * Y * t x ∂μ) < _
    rw [integral_const_mul]
    exact (lt_div_iff₀' pos).mp ti

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Travel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Discriminant
section

/-!
# Discriminant estimates for elliptic returns

The modular discriminant multiplied by (τ + i)¹² gives a nonvanishing
holomorphic function for the return estimates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
namespace Travel

open UpperHalfPlane MatrixGroups Set Filter Metric Real
open scoped Topology

/-- Sup of absolute values of entries. -/
def size (g : (SL(2, ℤ))) : ℝ := ‖fun i j => g i j‖

lemma entry_le (g : (SL(2, ℤ))) (i j : Fin 2) : ‖g i j‖ ≤ size g :=
  Matrix.norm_entry_le_entrywise_sup_norm g.val

lemma size_le {g : (SL(2, ℤ))} {r : ℝ} (h : ∀ i j, ‖g i j‖ ≤ r) : size g ≤ r :=
  (pi_norm_le_iff_of_nonempty _).mpr fun i => (pi_norm_le_iff_of_nonempty _).mpr (h i)

lemma one_le_size (g : (SL(2, ℤ))) : 1 ≤ size g := by
  obtain ⟨i, j, h⟩ : ∃ i j, g i j ≠ 0 := by
    by_contra! h
    have h0 : g.val = 0 := Matrix.ext h
    have h1 := g.property
    simp [h0] at h1
  apply le_trans _ (entry_le g i j)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs h

lemma size_pos (g : (SL(2, ℤ))) : 0 < size g := one_pos.trans_le (one_le_size g)

lemma size_mul (g h : (SL(2, ℤ))) : size (g * h) ≤ 2 * (size g * size h) := by
  apply size_le
  intro i j
  change ‖∑ k, g i k * h k j‖ ≤ _
  calc
    _ ≤ ∑ _k : Fin 2, size g * size h := norm_sum_le_of_le _ fun k _ =>
      norm_mul_le_of_le (entry_le g i k) (entry_le h k j)
    _ = _ := by simp

/-- Generous strip containing both the fundamental domain and thickened Kites. -/
def strip : Set ℍ := {τ | |τ.re| ≤ 5 ∧ 1/2 ≤ τ.im}

lemma compact_strip (R : ℝ) : IsCompact (strip ∩ {τ | τ.im ≤ R}) := by
  rw [isEmbedding_coe.isCompact_iff]
  convert (isCompact_Icc (a := (-5 : ℝ)) (b := 5)).reProdIm
    (isCompact_Icc (a := (1/2 : ℝ)) (b := R)) using 1
  ext z
  rw [Complex.mem_reProdIm, mem_Icc, ← abs_le]
  constructor
  · rintro ⟨τ, ⟨⟨h1,h2⟩,h3⟩, rfl⟩
    exact ⟨h1,h2,h3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨z, lt_of_lt_of_le (by norm_num) h2⟩, ⟨⟨h1,h2⟩,h3⟩, rfl⟩

private lemma row_bound {τ : ℍ} (hτ : τ ∈ strip) (a b : ℤ) {r : ℝ}
    (hr : ‖a * (τ : ℂ) + b‖ ≤ r) :
    ‖a‖ ≤ 11*r ∧ ‖b‖ ≤ 11*r := by
  have rn : 0 ≤ r := (norm_nonneg _).trans hr
  have him := (Complex.abs_im_le_norm _).trans hr
  have hre := (Complex.abs_re_le_norm _).trans hr
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero, coe_re, coe_im] at him hre
  rw [abs_mul, abs_of_pos τ.im_pos] at him
  rw [Int.norm_eq_abs, Int.norm_eq_abs]
  have ha : |(a : ℝ)| ≤ 2*r := by
    linarith only [him, mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg (a : ℝ))]
  refine ⟨ha.trans (by linarith only [rn]), ?_⟩
  have hb : |a * τ.re| ≤ 2*r * 5 := by
    rw [abs_mul]
    exact mul_le_mul ha hτ.1 (abs_nonneg _) (by positivity)
  rw [abs_le] at hb hre ⊢
  constructor <;> linarith only [hb,hre]

lemma one_le_add_I_norm (τ : ℍ) : 1 ≤ ‖(τ : ℂ) + Complex.I‖ := by
  apply le_trans _ (Complex.im_le_norm _)
  rw [Complex.add_im, Complex.I_im, coe_im]
  exact le_add_of_nonneg_left τ.im_pos.le

lemma add_I_ne (τ : ℍ) : (τ : ℂ) + Complex.I ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le (one_le_add_I_norm τ))

private lemma denom_size (g : (SL(2, ℤ))) {τ : ℍ} (hτ : τ ∈ strip) :
    size g ≤ 22 * (‖denom g τ‖ * ‖↑(g • τ) + Complex.I‖) := by
  have hg : ((g • τ : ℍ) : ℂ) = num g τ / denom g τ :=
    coe_smul_of_det_pos (by simp) _
  let D := ‖denom g τ‖
  let R := ‖↑(g • τ : ℍ) + Complex.I‖
  have R1 : 1 ≤ R := one_le_add_I_norm _
  have dh : ‖denom g τ‖ ≤ 2 * (D * R) := by
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith only [R1])

  have nh : ‖num g τ‖ ≤ 2 * (D * R) := by
    rw [← (eq_div_iff (denom_ne_zero _ τ)).mp hg, norm_mul, mul_comm, mul_left_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← add_sub_cancel_right ((g • τ : ℍ) : ℂ) Complex.I]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_I, two_mul]
    exact add_le_add le_rfl R1
  have d := row_bound hτ (g 1 0) (g 1 1) (r := 2 * (D * R)) (by simpa [denom] using dh)
  have n := row_bound hτ (g 0 0) (g 0 1) (r := 2 * (D * R)) (by simpa [num] using nh)
  rw [show (22:ℝ) = 11 * 2 by norm_num, mul_assoc]
  apply size_le
  intro i j
  fin_cases i <;> fin_cases j
  · exact n.1
  · exact n.2
  · exact d.1
  · exact d.2

private lemma delta_smul (g : (SL(2, ℤ))) (τ : ℍ) :
    ModularForm.discriminant (g • τ) = denom g τ ^ 12 * ModularForm.discriminant τ := by
  have h := SlashInvariantForm.slash_action_eqn' CuspForm.discriminant
    (Γ := 𝒮ℒ) (γ := (g : GL (Fin 2) ℝ)) ⟨g, rfl⟩ τ
  rw [zpow_ofNat] at h
  exact h

lemma delta_hol : AnalyticOnNhd ℂ ((ModularForm.discriminant) ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').analyticOnNhd isOpen_upperHalfPlaneSet

lemma delta_cont : Continuous (ModularForm.discriminant) :=
  CuspForm.discriminant.holo'.continuous

lemma delta_pos (τ : ℍ) : 0 < ‖(ModularForm.discriminant) τ‖ := norm_pos_iff.mpr (ModularForm.discriminant_ne_zero τ)

private lemma delta_cost :
    ∃ C : ℝ, ∀ τ ∈ strip, -2 * π * τ.im ≤ C + log ‖(ModularForm.discriminant) τ‖ := by
  obtain ⟨c, hc, h⟩ := ModularForm.exp_isBigO_discriminant.exists_pos
  obtain ⟨R, hR⟩ := (atImInfty_mem _).mp h.bound
  have cont : Continuous fun τ : ℍ => -2 * π * τ.im - log ‖(ModularForm.discriminant) τ‖ :=
    (continuous_const.mul continuous_im).sub (delta_cont.norm.log fun τ => (delta_pos τ).ne')
  obtain ⟨B, hB⟩ := (compact_strip R).bddAbove_image cont.continuousOn
  refine ⟨max (log c) B, fun τ hτ => ?_⟩
  rcases le_total R τ.im with hrt | htr
  · have h : ‖exp (-2 * π * τ.im)‖ ≤ c * ‖(ModularForm.discriminant) τ‖ := hR τ hrt
    rw [Real.norm_of_nonneg (exp_pos _).le] at h
    have l := log_le_log (exp_pos _) h
    rw [log_exp, log_mul hc.ne' (delta_pos τ).ne'] at l
    exact l.trans (add_le_add (le_max_left _ _) le_rfl)
  · apply sub_le_iff_le_add.mp
    exact le_max_of_le_right (hB (mem_image_of_mem _ ⟨hτ, htr⟩))

/-- The Delta factor in the return potential. -/
def scaledDelta (τ : ℍ) : ℂ := (ModularForm.discriminant) τ * ((τ : ℂ) + Complex.I)^12

lemma scaledDelta_ne_zero (τ : ℍ) : scaledDelta τ ≠ 0 :=
  mul_ne_zero (ModularForm.discriminant_ne_zero τ) (pow_ne_zero _ (add_I_ne _))

lemma continuous_scaledDelta : Continuous scaledDelta :=
  delta_cont.mul ((continuous_coe.add continuous_const).pow 12)

lemma analytic_scaledDelta : AnalyticOnNhd ℂ (scaledDelta ∘ ofComplex) upperHalfPlaneSet := by
  refine (delta_hol.mul ((analyticOnNhd_id.add (analyticOnNhd_const (v := Complex.I))).pow 12)).congr
    isOpen_upperHalfPlaneSet ?_
  intro z hz
  simp [Function.comp, scaledDelta, ofComplex_apply_of_im_pos hz]

/-- The scaled discriminant bounds the logarithmic size of a deck transformation in terms of cusp height. -/
lemma scaledDelta_bound :
    ∃ C : ℝ, ∀ (g : (SL(2, ℤ))) (τ), τ ∈ strip →
      log (size g) ≤ log ‖scaledDelta (g • τ)‖ + 2*π * τ.im + C := by
  obtain ⟨C, hC⟩ := delta_cost
  refine ⟨C + 12 * log 22, fun g τ hτ => ?_⟩
  have cost := hC τ hτ
  have hd := log_le_log (size_pos g) (denom_size g hτ)
  have hd0 : ‖denom g τ‖ ≠ 0 := norm_ne_zero_iff.mpr (denom_ne_zero _ _)
  have ht0 := norm_ne_zero_iff.mpr (add_I_ne (g • τ))
  rw [log_mul (by norm_num) (mul_ne_zero hd0 ht0), log_mul hd0 ht0] at hd

  rw [scaledDelta, delta_smul, norm_mul, norm_mul, norm_pow, norm_pow,
      log_mul (mul_ne_zero (pow_ne_zero _ hd0) (delta_pos _).ne') (pow_ne_zero _ ht0),
      log_mul (pow_ne_zero _ hd0) (delta_pos _).ne', log_pow, log_pow, Nat.cast_ofNat]
  linarith only [log_nonneg (one_le_size g), hd, cost]

def inner : Set ℍ := {v | |v.re| < 5 ∧ 1/2 < v.im}

lemma inner_sub : inner ⊆ strip := fun _ h => ⟨h.1.le, h.2.le⟩

lemma isOpen_inner : IsOpen inner :=
  (isOpen_lt UpperHalfPlane.continuous_re.abs (continuous_const (y := (5 : ℝ)))).inter
    (isOpen_lt (continuous_const (y := (1/2 : ℝ))) UpperHalfPlane.continuous_im)

lemma reduce (τ : ℍ) : ∃ (g : (SL(2, ℤ))), ∃ v ∈ inner, τ = g • v := by
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨g⁻¹,g • τ,⟨lt_of_le_of_lt hg.2 (by norm_num),?_⟩,(inv_smul_smul g τ).symm⟩
  by_contra! h
  have := pow_le_pow_left₀ (im_pos _).le h 2
  linarith only [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg,this]

lemma cont_act (g : (SL(2, ℤ))) : Continuous (fun τ : ℍ => g • τ) :=
  continuous_const_smul (g : GL (Fin 2) ℝ)

lemma cosets (Γ : Subgroup (SL(2, ℤ))) [Γ.FiniteIndex] :
    ∃ s : Set (SL(2, ℤ)), s.Finite ∧ ∀ g : (SL(2, ℤ)), ∃ d ∈ s, g * d ∈ Γ := by
  refine ⟨range (fun q : (SL(2, ℤ)) ⧸ Γ => q.out),finite_range _,fun g => ?_⟩
  let q : (SL(2, ℤ)) ⧸ Γ := (g⁻¹ : (SL(2, ℤ)))
  refine ⟨q.out,mem_range_self q,?_⟩
  rw [← inv_inv g]
  exact QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm

end Travel
end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Lattice
section

/-!
# Compatibility with calls

The interface combines gates preserving the `Book`, additive volume
on parallel products, and compatibility of products with sup, inf, and
shift, *in either slot separately*. With the metric price formula
this implies `IsometricGates`.

Derived lemmas in `LatticeAction`: `call_run`, `gap_pack_right`,
`le_pack_left`, `strip_pack`, etc.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open ShiftedLattice

variable {R : Type*} [GateSystem R]
variable (X : R → Type*) [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]

class LatticeAction : Prop where
  vol_run {A B} (g : (GateSystem.Gate A B)) (x : X A) :
    vol (run g x) = vol x
  run_sup {A B} (g : (GateSystem.Gate A B)) (x y : X A) :
    run g (x ⊔ y) = run g x ⊔ run g y
  run_inf {A B} (g : (GateSystem.Gate A B)) (x y : X A) :
    run g (x ⊓ y) = run g x ⊓ run g y
  run_shift {A B} (g : (GateSystem.Gate A B)) (x : X A) (s : ℝ) :
    run g (shift x s) = shift (run g x) s
  vol_pack {A B} (x : X A) (y : X B) :
    vol ((Wiring.pack x y)) = vol x + vol y
  sup_pack {A B} (x y : X A) (z : X B) :
    (Wiring.pack (x ⊔ y) z) = ((Wiring.pack x z)) ⊔ ((Wiring.pack y z))
  inf_pack {A B} (x y : X A) (z : X B) :
    (Wiring.pack (x ⊓ y) z) = ((Wiring.pack x z)) ⊓ ((Wiring.pack y z))
  shift_pack {A B} (x : X A) (s : ℝ) (z : X B) :
    (Wiring.pack (shift x s) z) = shift ((Wiring.pack x z)) s

namespace LatticeAction

@[simp] alias projsch19232p0 := vol_run
@[simp] alias projsch19232p1 := vol_pack

variable {X} [LatticeAction X] {A B : R}

@[simp] theorem gap_run (g : (GateSystem.Gate A B)) (x y : X A) :
    gap (run g x) (run g y) = gap x y := by
  rw [gap, ← run_sup, vol_run, vol_run]
  rfl

@[simp] theorem call_run (g : (GateSystem.Gate A B)) (x y : X A) :
    call (run g x) (run g y) = call x y := by
  funext
  rw [call, ← run_shift, gap_run]
  rfl

@[simp] theorem tail_run (g : (GateSystem.Gate A B)) (x y : X A) :
    tail (run g x) (run g y) = tail x y := by
  funext
  simp only [tail, call_run]

@[simp] theorem gap_pack_right (x y : X A) (z : X B) :
    gap ((Wiring.pack x z)) ((Wiring.pack y z)) = gap x y := by
  rw [gap, ← sup_pack, vol_pack, vol_pack, add_sub_add_right_eq_sub]
  rfl

@[simp] theorem call_pack_right (x y : X A) (z : X B) :
    call ((Wiring.pack x z)) ((Wiring.pack y z)) = call x y := by
  funext
  rw [call, ← shift_pack, gap_pack_right]
  rfl

@[simp] theorem tail_pack_right (x y : X A) (z : X B) :
    tail ((Wiring.pack x z)) ((Wiring.pack y z)) = tail x y := by
  funext
  simp only [tail, call_pack_right]

@[simp] theorem gap_pack_left (x : X A) (y z : X B) :
    gap ((Wiring.pack x y)) ((Wiring.pack x z)) = gap y z := by
  rw [← gap_run swapG, run_swap, run_swap, gap_pack_right]

@[simp] theorem call_pack_left (x : X A) (y z : X B) :
    call ((Wiring.pack x y)) ((Wiring.pack x z)) = call y z := by
  rw [← call_run swapG, run_swap, run_swap, call_pack_right]

@[simp] theorem tail_pack_left (x : X A) (y z : X B) :
    tail ((Wiring.pack x y)) ((Wiring.pack x z)) = tail y z := by
  rw [← tail_run swapG, run_swap, run_swap, tail_pack_right]

@[simp] theorem le_run (g : (GateSystem.Gate A B)) (x y : X A) :
    run g x ≤ run g y ↔ x ≤ y := by
  rw [← gap_eq_zero, gap_run, gap_eq_zero]

@[simp] theorem le_pack_right (x y : X A) (z : X B) :
    (Wiring.pack x z) ≤ (Wiring.pack y z) ↔ x ≤ y := by
  rw [← gap_eq_zero, gap_pack_right, gap_eq_zero]

@[simp] theorem le_pack_left (x : X A) (y z : X B) :
    (Wiring.pack x y) ≤ (Wiring.pack x z) ↔ y ≤ z := by
  rw [← gap_eq_zero, gap_pack_left, gap_eq_zero]

@[simp] theorem strip_run (g : (GateSystem.Gate A B)) (x y : X A) (s : ℝ) :
    Strip (run g x) (run g y) s ↔ Strip x y s := by
  rw [strip_iff, call_run, call_run, ← strip_iff]

@[simp] theorem strip_pack_right (x y : X A) (z : X B) (s : ℝ) :
    Strip ((Wiring.pack x z)) ((Wiring.pack y z)) s ↔ Strip x y s := by
  rw [strip_iff, call_pack_right, call_pack_right, ← strip_iff]

@[simp] theorem strip_pack_left (x : X A) (y z : X B) (s : ℝ) :
    Strip ((Wiring.pack x y)) ((Wiring.pack x z)) s ↔ Strip y z s := by
  rw [strip_iff, call_pack_left, call_pack_left, ← strip_iff]

theorem strip_pack {x y : X A} {x' y' : X B} {s t : ℝ}
    (h : Strip x y s) (h' : Strip x' y' t) : Strip ((Wiring.pack x x')) ((Wiring.pack y y')) (s + t) :=
  ((strip_pack_right ..).mpr h).trans ((strip_pack_left ..).mpr h')

theorem le_pack {x y : X A} {x' y' : X B}
    (h : x ≤ y) (h' : x' ≤ y') : (Wiring.pack x x') ≤ (Wiring.pack y y') :=
  ((le_pack_right ..).mpr h).trans ((le_pack_left ..).mpr h')

theorem gap_pack_le (x y : X A) (x' y' : X B) :
    gap ((Wiring.pack x x')) ((Wiring.pack y y')) ≤ gap x y + gap x' y' := by
  calc
    _ ≤ _ := gap_triangle _ ((Wiring.pack y x')) _
    _ = _ := by rw [gap_pack_right, gap_pack_left]

theorem call_pack_le (x y : X A) (x' y' : X B) (s t : ℝ) :
    call ((Wiring.pack x x')) ((Wiring.pack y y')) (s + t) ≤ call x y s + call x' y' t := by
  calc
    _ ≤ _ := call_triangle _ ((Wiring.pack y x')) _ s t
    _ = _ := by rw [call_pack_right, call_pack_left]

theorem run_clip (g : (GateSystem.Gate A B)) (x y : X A) (s : ℝ) :
    run g (clip x y s) = clip (run g x) (run g y) s := by
  simp only [clip, run_sup, run_inf, run_shift]

theorem clip_pack (x y : X A) (s : ℝ) (z : X B) :
    (Wiring.pack (clip x y s) z) = clip ((Wiring.pack x z)) ((Wiring.pack y z)) s := by
  simp only [clip, sup_pack, inf_pack, shift_pack]

theorem pack_sup (x : X A) (y z : X B) :
    (Wiring.pack x (y ⊔ z)) = ((Wiring.pack x y)) ⊔ ((Wiring.pack x z)) := by
  apply run_injective swapG
  rw [run_sup, run_swap, run_swap, run_swap, sup_pack]

theorem pack_inf (x : X A) (y z : X B) :
    (Wiring.pack x (y ⊓ z)) = ((Wiring.pack x y)) ⊓ ((Wiring.pack x z)) := by
  apply run_injective swapG
  rw [run_inf, run_swap, run_swap, run_swap, inf_pack]

theorem pack_shift (x : X A) (y : X B) (s : ℝ) :
    (Wiring.pack x (shift y s)) = shift ((Wiring.pack x y)) s := by
  apply run_injective swapG
  rw [run_shift, run_swap, run_swap, shift_pack]

theorem pack_clip (x : X A) (y z : X B) (s : ℝ) :
    (Wiring.pack x (clip y z s)) = clip ((Wiring.pack x y)) ((Wiring.pack x z)) s := by
  apply run_injective swapG
  rw [run_clip, run_swap, run_swap, run_swap, clip_pack]

@[simp] theorem vol_vac : vol (vac (X := X)) = 0 := by
  let z : X unitR := vac
  apply add_right_cancel (b := vol z)
  rw [zero_add, ← vol_pack, ← vol_run leftG, run_left]

theorem rig [∀ A, MetricSpace (X A)] [∀ A, Priced (X A)] : IsometricGates X where
  dist_run g x y := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [Priced.dist_sq, call_run]
  dist_pack_right x y z := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [Priced.dist_sq, call_pack_right]

end LatticeAction

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Density
section

/-!
# Density after padding

A condition on morphisms of rigs. A point of the target can be
approximated from the source, not necessarily on the original register
but on some tensor product with an auxiliary register — a spectator in
the approximation.

This density extends to finite configurations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

universe u v w

variable {R : Type u} [GateSystem R]
variable (X : R → Type v) (Y : R → Type w)
variable [Wires X] [∀ A, MetricSpace (X A)] [Wires Y] [∀ A, MetricSpace (Y A)]

structure Enlargement where
  send {A} : X A → Y A
  send_vac : send vac = vac
  send_run {A B} (g : (GateSystem.Gate A B)) (x) : send (run g x) = run g (send x)
  send_pack {A B} (x : X A) (y : X B) : send ((Wiring.pack x y)) = (Wiring.pack (send x) (send y))
  dist_send {A} (x y : X A) : dist (send x) (send y) = dist x y
  dense {A} (y : Y A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B) (x : X ((GateSystem.pair A B))), dist ((Wiring.pack y (send b))) (send x) < ε

namespace Enlargement

@[simp] alias projsch19233p0 := send_vac
@[simp] alias projsch19233p1 := send_run
@[simp] alias projsch19233p2 := send_pack
@[simp] alias projsch19233p3 := dist_send

variable {X Y} (e : Enlargement X Y) {A B : R}

theorem isometry_send : Isometry (e.send : X A → Y A) :=
  Isometry.of_dist_eq e.dist_send

theorem send_inj {x y : X A} : e.send x = e.send y ↔ x = y :=
  e.isometry_send.injective.eq_iff

variable [IsometricGates Y]

/-- An approximation keeps its precision in any enlarged context. -/
theorem extend {C D : R} (y : Y A) (b : X B) (x : X ((GateSystem.pair A B)))
    (c : X C) (g : (GateSystem.Gate (GateSystem.pair B C) D)) :
    dist ((Wiring.pack y (e.send (run g ((Wiring.pack b c))))))
        (e.send (run ((GateSystem.seq assocG (GateSystem.par idG g))) ((Wiring.pack x c)))) =
      dist ((Wiring.pack y (e.send b))) (e.send x) := by
  rw [send_run, send_pack, send_run, send_pack]
  have he : (Wiring.pack y (run g ((Wiring.pack (e.send b) (e.send c))))) =
      run ((GateSystem.seq assocG (GateSystem.par idG g))) ((Wiring.pack (((Wiring.pack y (e.send b)))) (e.send c))) := by simp [run_seq]
  rw [he, dist_run, dist_pack_right]

theorem dense_finset {ι : Type*} {A : ι → R} (y : ∀ i, Y (A i))
    (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B), ∀ i ∈ s, ∃ x : X ((GateSystem.pair (A i) B)),
      dist ((Wiring.pack (y i) (e.send b))) (e.send x) < ε := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨unitR, vac, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨B, b, hb⟩ := ih
    obtain ⟨C, c, x, hx⟩ := e.dense (y i) hε
    refine ⟨(GateSystem.pair B C), (Wiring.pack b c), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hs
    · rw [← run_swap c b]
      exact ⟨_, (e.extend _ c x b swapG).trans_lt hx⟩
    · obtain ⟨z, hz⟩ := hb j hs
      rw [← run_id ((Wiring.pack b c))]
      exact ⟨_, (e.extend _ b z c idG).trans_lt hz⟩

theorem dense_many {ι : Type*} [Finite ι] {A : ι → R} (y : ∀ i, Y (A i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B) (x : ∀ i, X ((GateSystem.pair (A i) B))),
      ∀ i, dist ((Wiring.pack (y i) (e.send b))) (e.send (x i)) < ε := by
  let := Fintype.ofFinite ι
  obtain ⟨B,b,h⟩ := e.dense_finset y Finset.univ hε
  choose x hx using fun i => h i (Finset.mem_univ i)
  exact ⟨_, b, x, hx⟩

theorem dense_two {A C : R} (y : Y A) (z : Y C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B) (x : X ((GateSystem.pair A B))) (w : X ((GateSystem.pair C B))),
      dist ((Wiring.pack y (e.send b))) (e.send x) < ε ∧ dist ((Wiring.pack z (e.send b))) (e.send w) < ε := by
  let a : Bool → R := fun i => cond i A C
  let u (i : Bool) : Y (a i) := by cases i; exact z; exact y
  obtain ⟨B,b,f,h⟩ := e.dense_many u hε
  exact ⟨B, b, f true, f false, h true, h false⟩

include e in
theorem run_congr {g h : (GateSystem.Gate A B)}
    (heq : ∀ (C : R) (x : X ((GateSystem.pair A C))), run ((GateSystem.par g idG)) x = run ((GateSystem.par h idG)) x)
    (y : Y A) :
    run g y = run h y := by
  apply dist_le_zero.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨C,c,x,hx⟩ := e.dense y (half_pos hε)
  have he (k : (GateSystem.Gate A B)) :
      dist ((Wiring.pack (run k y) (e.send c))) (e.send (run ((GateSystem.par k idG)) x)) < ε / 2 := by
    have hk : (Wiring.pack (run k y) (e.send c)) = run ((GateSystem.par k idG)) ((Wiring.pack y (e.send c))) := by simp
    rw [hk, send_run, dist_run]
    exact hx
  have hg := he g
  rw [heq] at hg
  rw [← dist_pack_right _ _ (e.send c)]
  exact (dist_triangle_right ..).trans ((add_le_add hg.le (he h).le).trans_eq (add_halves _))

end Enlargement

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Lifting
section

/-! Constructing elliptic return disks with tile bounds. -/

section
noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
namespace Travel

open UpperHalfPlane MatrixGroups Set Filter Metric Real
open scoped Topology

private lemma inv_eps {s D : Set ℂ} {f : ℂ → ℂ}
    (hs : IsCompact s) (hD : IsOpen D) (hsD : s ⊆ D)
    (hf : ∀ x ∈ s, ∃ d ≠ 0, HasStrictDerivAt f d x) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ y ∈ s, 0 < ε → ∀ w : ℂ, dist w (f y) ≤ ε^2 →
      ∃ z ∈ D, f z = w ∧ dist z y < ε := by
  apply hs.eventually_forall_of_forall_eventually
  intro x hx
  obtain ⟨d,hd,h⟩ := hf x hx
  let g := HasStrictDerivAt.localInverse f d x h hd
  obtain ⟨K,U,hU,hK⟩ := (h.to_localInverse hd).hasStrictFDerivAt.exists_lipschitzOnWith
  have e : g (f x) = x := (h.eventually_left_inverse hd).self_of_nhds
  have gm : ∀ᶠ v in 𝓝 (f x), g v ∈ D :=
    (hK.continuousOn.continuousAt hU).eventually (hD.mem_nhds (show g (f x) ∈ D by rw [e]; exact hsD hx))
  obtain ⟨r,hr,wr⟩ := Metric.mem_nhds_iff.mp
    ((gm.and (h.eventually_right_inverse hd)).and (eventually_mem_set.mpr hU))
  have ty : Tendsto Prod.snd (𝓝 ((0:ℝ),x)) (𝓝 x) := continuous_snd.continuousAt
  have cf := h.hasDerivAt.continuousAt
  have ev : ∀ᶠ p : ℝ × ℂ in 𝓝 (0,x), p.1^2 + dist (f p.2) (f x) < r :=
    ((continuousAt_fst.pow _).add
      ((cf.comp continuousAt_snd).dist continuousAt_const)).eventually
        (gt_mem_nhds (by simpa using hr))
  filter_upwards [ev,ty.eventually (h.eventually_left_inverse hd),
    (cf.tendsto.comp ty).eventually (eventually_mem_set.mpr hU),
    (continuousAt_fst.tendsto.const_mul (K : ℝ)).eventually (gt_mem_nhds (show _ < 1 by simp))]
    with p hp pe pu pk hε w hw
  have bd := (dist_triangle w (f p.2) (f x)).trans_lt
    ((add_le_add hw le_rfl).trans_lt hp)
  obtain ⟨⟨m,b⟩,u⟩ := wr bd
  refine ⟨g w,m,b,?_⟩
  calc
    dist _ _ = dist (g w) (g (f p.2)) := congrArg _ pe.symm
    _ ≤ _ := hK.dist_le_mul w u _ pu
    _ ≤ _ := mul_le_mul_of_nonneg_left hw K.coe_nonneg
    _ < p.1 := by rw [sq, ← mul_assoc]; exact mul_lt_of_lt_one_left hε pk

open DiskReturn

/-- Open enlargement of CompactRegion, relatively compact in tile interior except
that its closure may touch the tile boundary. -/
def apron : Set ℍ := inner ∩ {v | v.im < 5}

lemma apron_compact_sup : apron ⊆ strip ∩ {v | v.im ≤ 5} :=
  fun v hv => ⟨inner_sub hv.1, show v.im ≤ 5 from le_of_lt hv.2⟩

lemma region_mem (b : CompactRegion) : b.val ∈ apron :=
  ⟨⟨((Complex.abs_re_le_norm _).trans b.prop.1).trans_lt (by norm_num),
    lt_of_lt_of_le (by norm_num) b.prop.2⟩,
    ((Complex.im_le_norm _).trans b.prop.1).trans_lt (by norm_num : (4:ℝ) < 5)⟩

def CanLift (l : ℍ → ℂ) (H : ℝ) : Prop :=
  ∀ (b : CompactRegion) (w : ℂ), ‖w - l b‖ ≤ exp (-2*H) →
    ∃ v ∈ apron, l v = w ∧ ‖(v:ℂ) - (b.val:ℂ)‖ < exp (-H)

variable {l : ℍ → ℂ}

lemma lambda_an (h : Lambda l) :
    AnalyticOnNhd ℂ (l ∘ ofComplex) upperHalfPlaneSet :=
  h.hol.analyticOnNhd isOpen_upperHalfPlaneSet

lemma ev_canLift (h : Lambda l) : ∀ᶠ H in atTop, CanLift l H := by
  have hs := isCompact_region.image continuous_coe
  have ho := isOpenEmbedding_coe.isOpenMap apron
    (isOpen_inner.inter (isOpen_lt continuous_im continuous_const))
  have inv := inv_eps (f := l ∘ ofComplex) hs ho
    (image_mono (fun b hb => region_mem ⟨b,hb⟩))
    (by rintro _ ⟨x,-,rfl⟩
        exact ⟨_,h.der_ne x,(lambda_an h _ x.im_pos).hasStrictDerivAt⟩)
  filter_upwards [tendsto_exp_neg_atTop_nhds_zero.eventually inv] with H hH
  intro b w hw
  have bound : dist w ((l ∘ ofComplex) (b.val : ℂ)) ≤ exp (-H)^2 := by
    rwa [dist_eq_norm,Function.comp_apply,ofComplex_apply,
         ← exp_nat_mul, Nat.cast_ofNat, mul_neg, ← neg_mul]
  obtain ⟨_,⟨v,hv,rfl⟩,e,hv'⟩ := hH _ (mem_image_of_mem _ b.prop) (exp_pos _) w bound
  rw [Function.comp_apply,ofComplex_apply] at e
  rw [dist_eq_norm] at hv'
  exact ⟨v,hv,e,hv'⟩

private def pair : Bool → ℂ
  | false => 0
  | true => 1

private lemma unwrap (h : Lambda l) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0:ℂ) 1))
    (hm : ∀ z ∈ (closedBall (0:ℂ) 1), f z ≠ 0 ∧ f z ≠ 1)
    (v : ℍ) (e : l v = f 0) :
    ∃ u : ℂ → ℍ,
      ContinuousOn u (closedBall (0:ℂ) 1) ∧
      AnalyticOnNhd ℂ (fun z => (u z : ℂ)) (ball (0:ℂ) 1) ∧
      u 0 = v ∧ ∀ z ∈ (closedBall (0:ℂ) 1), l (u z) = f z := by
  let S : Set ℂ := {z | z ≠ 0 ∧ z ≠ 1}
  let F : C((closedBall (0:ℂ) 1),S) := ⟨fun z => ⟨f z,hm z z.prop⟩,
    hf.continuousOn.domRestrict.subtype_mk _⟩
  have cov := (h.qcov S (fun _ => Iff.rfl)).isCoveringMap _ _
  have z0 : (0:ℂ) ∈ (closedBall (0:ℂ) 1) := mem_closedBall_self zero_le_one
  have := (convex_closedBall ..).contractibleSpace ⟨_,z0⟩
  have := (convex_closedBall (0:ℂ) 1).locallyPathConnectedSpace ℂ
  obtain ⟨U,⟨ue,ul⟩,-⟩ := cov.existsUnique_continuousMap_lifts F ⟨0,z0⟩ v (Subtype.ext e)
  let u := Function.extend Subtype.val U (fun _ => v)
  have ueq (z : (closedBall (0:ℂ) 1)) : u z = U z := Subtype.val_injective.extend_apply _ _ _
  have lift (z : ℂ) (hz : z ∈ (closedBall (0:ℂ) 1)) : l (u z) = f z := by
    show l (u (⟨z,hz⟩ : (closedBall (0:ℂ) 1))) = _
    rw [ueq]
    exact congrArg Subtype.val (congrFun ul ⟨z,hz⟩)
  have cont : ContinuousOn u (closedBall (0:ℂ) 1) := continuousOn_iff_continuous_domRestrict.mpr
    (U.continuous.congr (fun z => (ueq z).symm))
  refine ⟨u,cont,?_,(ueq _).trans ue,lift⟩
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_ball
  intro z hz
  have D := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have cu : ContinuousAt (fun w => (u w : ℂ)) z :=
    continuous_coe.continuousAt.comp (cont.continuousAt D)
  refine (HasDerivAt.of_comp_left cu
    (lambda_an h _ (u z).im_pos).differentiableAt.hasDerivAt
    (hf _ (ball_subset_closedBall hz)).differentiableAt.hasDerivAt
    (h.der_ne _) ?_).differentiableAt.differentiableWithinAt
  filter_upwards [D] with w hw
  simpa using lift w hw

def weight (τ : ℍ) : ℝ := log ‖scaledDelta τ‖

lemma continuous_weight : Continuous weight :=
  continuous_scaledDelta.norm.log (fun τ => norm_ne_zero_iff.mpr (scaledDelta_ne_zero τ))

private lemma ev_start (h : Lambda l) :
    ∀ᶠ H in atTop, ∀ v ∈ apron,
      weight v ≤ H ∧ Clear pair H (l v) ∧ ∀ a : CompactRegion, dist (l v) (l a) ≤ exp H := by
  let K := strip ∩ {τ | τ.im ≤ 5}
  have hc : IsCompact K := compact_strip _
  have distpos (i : Bool) (τ : ℍ) : 0 < dist (l τ) (pair i) :=
    dist_pos.mpr (by cases i; exact h.ne_zero _; exact h.ne_one _)
  have edist : ∀ᶠ H : ℝ in atTop, ∀ i : Bool, ∀ v ∈ apron,
      |log (dist (l v) (pair i))| ≤ H := by
    rw [eventually_all]
    intro i
    obtain ⟨C,hC⟩ := hc.bddAbove_image
      (((h.continuous.dist continuous_const).log
        (fun τ => (distpos i τ).ne')).abs.continuousOn)
    filter_upwards [eventually_ge_atTop C] with H hH
    exact fun v hv => le_trans (hC (mem_image_of_mem _ (apron_compact_sup hv))) hH
  obtain ⟨C,hC⟩ := hc.bddAbove_image continuous_weight.continuousOn
  obtain ⟨R,hR⟩ := (hc.prod hc).bddAbove_image
    ((h.continuous.comp continuous_fst).dist
      (h.continuous.comp continuous_snd)).continuousOn
  filter_upwards [edist,eventually_ge_atTop C,tendsto_exp_atTop.eventually (eventually_ge_atTop R)]
    with H hd ch rh
  intro v hv
  have vk := apron_compact_sup hv
  refine ⟨le_trans (hC (mem_image_of_mem _ vk)) ch, ?_, ?_⟩
  · intro i
    obtain ⟨lo,hi⟩ := abs_le.mp (hd i v hv)
    exact ⟨(le_log_iff_exp_le (distpos ..)).mp lo, (log_le_iff_le_exp (distpos ..)).mp hi⟩
  · intro a
    exact le_trans (hR ⟨(v,a.val),⟨vk,apron_compact_sup (region_mem _)⟩,rfl⟩) rh

private lemma clear_log {r : ℝ} {z : ℂ} (h : Clear pair r z) :
    log (high z) ≤ r := by
  have h0 := h false
  have h1 := h true
  rw [pair, dist_zero_right, exp_neg] at h0
  rw [pair, dist_eq_norm, exp_neg] at h1
  have zp : 0 < ‖z‖ := (inv_pos.mpr (exp_pos _)).trans_le h0.1
  apply (log_le_iff_le_exp (zp.trans_le (le_max_left _ _))).mpr
  exact max_le h0.2 (max_le (inv_le_of_inv_le₀ (exp_pos _) h0.1)
                             (inv_le_of_inv_le₀ (exp_pos _) h1.1))

private lemma cusp_uniform (h : Lambda l) (B : ℝ) :
    ∃ K ≥ 1, ∀ H ≥ 1, ∀ g : (SL(2, ℤ)), ∀ v ∈ inner,
      Clear pair (B*H) (l (g • v)) → v.im ≤ K * H := by
  obtain ⟨s,fs,cos⟩ := cosets Deck
  have ev : ∀ᶠ K in atTop, ∀ d ∈ s, ∀ H ≥ 1, ∀ v ∈ inner,
      Clear pair (B*H) (l (d⁻¹ • v)) → v.im ≤ K * H := by
    rw [eventually_all_finite fs]
    intro d _
    obtain ⟨a,apos,C,bound⟩ := h.cusp d⁻¹
    filter_upwards [eventually_ge_atTop ((B + |C|) / a)] with K hk
    intro H hH v hv hc
    calc
      v.im ≤ (B*H + |C|) / a := by
        rw [le_div_iff₀ apos,mul_comm]
        exact (bound v hv.2.le).trans (add_le_add (clear_log hc) (le_abs_self _))
      _ ≤ ((B + |C|) / a) * H := by
        rw [div_mul_eq_mul_div, add_mul]
        gcongr
        exact le_mul_of_one_le_right (abs_nonneg _) hH
      _ ≤ K * H := mul_le_mul_of_nonneg_right hk (zero_le_one.trans hH)
  obtain ⟨K,bound,k1⟩ := (ev.and (eventually_ge_atTop _)).exists
  refine ⟨K,k1,fun H hH g v hv hc => ?_⟩
  obtain ⟨d,hd,m⟩ := cos g
  apply bound _ hd _ hH _ hv
  rw [← h.invar ⟨_,m⟩]
  change Clear _ _ (l ((g*d) • _))
  rwa [mul_smul,smul_inv_smul]

def Affordable (r : ℝ) (τ : ℍ) : Prop :=
  ∀ (g : (SL(2, ℤ))) (v), v ∈ inner → τ = g • v → log (size g) + v.im ≤ r

lemma Affordable.mono {r r' : ℝ} {τ : ℍ} (h : Affordable r τ) (le : r ≤ r') :
    Affordable r' τ :=
  fun g v hv e => (h g v hv e).trans le

lemma Affordable.nonneg {r : ℝ} {τ : ℍ} (h : Affordable r τ) : 0 ≤ r := by
  obtain ⟨g,v,hv,e⟩ := reduce τ
  exact le_trans (add_nonneg (log_nonneg (one_le_size _)) v.im_pos.le) (h g v hv e)

private lemma afford (h : Lambda l) (B : ℝ) :
    ∃ W ≥ 0, ∀ H ≥ 1, ∀ τ, Clear pair (B*H) (l τ) →
      Affordable (weight τ + W*H) τ := by
  obtain ⟨K,k1,cusp⟩ := cusp_uniform h B
  obtain ⟨C,cost⟩ := scaledDelta_bound
  have k0 := zero_le_one.trans k1
  refine ⟨(2*π+1)*K + |C|, by positivity, ?_⟩
  rintro H hH _ hc g v hv rfl
  have hi := mul_le_mul_of_nonneg_left (cusp _ hH g v hv hc)
    (show 0 ≤ 2*π+1 by positivity)
  have c := (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg _) hH)
  unfold weight
  linarith only [hi,c,cost g v (inner_sub hv)]

lemma comp_upper {U : ℂ → ℍ} {s : Set ℂ}
    (hU : AnalyticOnNhd ℂ (fun z => (U z : ℂ)) s)
    {f : ℍ → ℂ} (hf : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet) :
    AnalyticOnNhd ℂ (fun z => f (U z)) s := by
  simpa only [Function.comp_def,ofComplex_apply]
    using hf.comp hU (fun z _ => (U z).im_pos)

open InnerProductSpace in
private lemma harm {u : ℂ → ℍ} (hu : AnalyticOnNhd ℂ (fun z => (u z : ℂ)) (ball (0:ℂ) 1))
    (c d : ℝ) :
    HarmonicOnNhd (fun z => (weight (u z) + c) / d) (interior (closedBall (0:ℂ) 1)) := by
  rw [interior_closedBall _ one_ne_zero]
  intro z hz
  have hw := (comp_upper hu analytic_scaledDelta z hz).harmonicAt_log_norm (scaledDelta_ne_zero _)
  simp only [div_eq_inv_mul]
  exact (hw.add (harmonicAt_const c)).const_smul (c := d⁻¹)

lemma circle_mem (z : Circle) : (z:ℂ) ∈ (closedBall (0:ℂ) 1) := sphere_subset_closedBall z.2

structure Disk (l : ℍ → ℂ) (H budget ε : ℝ) (a : CompactRegion) (v : ℍ) where
  τ : ℂ → ℍ
  hol : AnalyticOnNhd ℂ (fun z => (τ z : ℂ)) (closedBall (0:ℂ) 1)
  center : τ 0 = v
  avoid (z : ℂ) (hz : z ∈ (closedBall (0:ℂ) 1)) : exp (-5*H) ≤ ‖l (τ z) - l a‖
  bound (z : Circle) : Affordable budget (τ z)
  q : C(Circle, ℝ)
  nonneg (z : Circle) : 0 ≤ q z
  mean : (∫ z, q z ∂circleMeasure) < ε
  hit (z : Circle) (hz : q z < 1) : ‖l (τ z) - l a‖ ≤ exp (-4*H)

private lemma cut (well : StoppingDisks) (h : Lambda l)
    {H B W R ε : ℝ} (hH : 1 ≤ H) (hR : 0 < R)
    (ratio : (1 + W) / R < min 1 (ε/2))
    (aff : ∀ τ, Clear pair (B*H) (l τ) → Affordable (weight τ + W*H) τ)
    (a : CompactRegion) (v : ℍ) (low : weight v ≤ H)
    (sep : exp (-3*H) ≤ ‖l v - l a‖)
    {f : ℂ → ℂ} (hf : Returns pair H B (ε/2) (l v) (l a) f) :
    Nonempty (Disk l H (R*H) ε a v) := by
  obtain ⟨u,cu,hu,u0,lift⟩ := unwrap h hf.analytic
    (fun z hz => ⟨(hf.core z hz).ne false,(hf.core z hz).ne true⟩)
    v hf.center.symm
  have Hp : 0 < H := one_pos.trans_le hH
  have den := mul_pos hR Hp
  let V (z : ℂ) := (weight (u z) + W*H) / (R*H)
  have small : V 0 < min 1 (ε/2) := by
    refine lt_of_le_of_lt ?_ ratio
    rw [← mul_div_mul_right _ _ Hp.ne']
    unfold V
    rw [u0,add_mul,one_mul]
    gcongr
  have cv : ContinuousOn V (closedBall (0:ℂ) 1) :=
    ((continuous_weight.comp_continuousOn cu).add continuousOn_const).div_const _
  have psh := Subharmonic.harmonic cv.neg (harm hu (W*H) (R*H)).neg
  have cost (z) (hz : z ∈ (closedBall (0:ℂ) 1)) : Affordable (weight (u z) + W*H) (u z) :=
    aff _ (by rw [lift z hz]; exact hf.core z hz)
  obtain ⟨g,hg,g0,gm,cutoff,hfg⟩ := well.cut hf V cv
    (fun z hz => div_nonneg (cost z hz).nonneg den.le) (lt_min_iff.mp small).1
    (psh.mono fun _ hz => hz.1)
  have mem := gm.mono_right ball_subset_closedBall
  obtain ⟨q,qn,qi,qh⟩ := hfg.hit
  refine ⟨⟨fun z => u (g z), hu.comp hg gm, by rw [g0,u0],
    ?_, ?_, q,qn,qi.trans ?_, ?_⟩⟩
  · intro z hz
    rw [lift _ (mem hz), ← dist_eq_norm]
    apply le_trans _ (hfg.avoid z hz)
    rw [dist_eq_norm]
    exact le_min ((exp_le_exp.mpr (by linarith only [hH])).trans sep)
                 (exp_le_exp.mpr (by linarith only [hH]))
  · intro z
    have hz := circle_mem z
    exact (cost _ (mem hz)).mono ((div_lt_one den).mp (cutoff z hz)).le
  · linarith only [(lt_min_iff.mp small).2]
  · intro z hz
    rw [lift _ (mem (circle_mem z)), ← dist_eq_norm]
    exact le_trans (qh z hz).le (exp_le_exp.mpr (by linarith only [hH]))

lemma disks (well : StoppingDisks) (h : Lambda l) (ε : ℝ) (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ᶠ H in atTop, ∀ (a : CompactRegion), ∀ v ∈ apron,
      exp (-3*H) ≤ ‖l v - l a‖ → Nonempty (Disk l H (R*H) ε a v) := by
  obtain ⟨B,-,base⟩ := well.base 1 le_rfl (ε/2) (by positivity)
  obtain ⟨W,-,aff⟩ := afford h B
  obtain ⟨R,hR,ratio⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun r : ℝ => (1+W) / r) atTop (𝓝 0)).eventually
      (gt_mem_nhds (show 0 < min 1 (ε/2) by positivity)))).exists
  refine ⟨R,hR,?_⟩
  filter_upwards [eventually_ge_atTop 1,ev_start h] with H hH start
  intro a v hv sep
  obtain ⟨low,hv,diam⟩ := start v hv
  obtain ⟨f,hf⟩ := base pair H hH (l v) (l a) (by rwa [one_mul]) (by rw [one_mul]; exact diam a)
  exact cut well h hH hR ratio (aff H hH) a v low sep hf

end Travel
end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Polynomial
section

/-!
# Arithmetic gates in pairing

`Usable`: admissibility predicate for unary arithmetic activations, polynomial
families of inexpensive adelic height and limited bandwidth. Stable under the local
operations needed in pairing.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Filter Places Calibration
open scoped Kronecker

namespace PolyGate

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def par (g : PolyGate X) (h : PolyGate Y) : PolyGate (X × Y) :=
  Matrix.GeneralLinearGroup.kronecker g h

theorem par_val (g : PolyGate X) (h : PolyGate Y) :
    (par g h).val = g.val ⊗ₖ h.val := rfl

theorem inv_par (g : PolyGate X) (h : PolyGate Y) :
    (par g h)⁻¹ = par g⁻¹ h⁻¹ := rfl

def reindex (e : X ≃ Y) : PolyGate X →* PolyGate Y :=
  Units.map (Matrix.reindexRingEquiv _ e).toMonoidHom

theorem reindex_val (e : X ≃ Y) (g : PolyGate X) :
    (reindex e g).val = g.val.submatrix e.symm e.symm := rfl

def conj (σ : Arch) : PolyGate X →* PolyGate X :=
  Matrix.GeneralLinearGroup.map (Polynomial.mapRingHom σ.toAlgHom.toRingHom)

theorem conj_val (σ : Arch) (g : PolyGate X) :
    (conj σ g).val = g.val.map (Polynomial.map σ.toAlgHom.toRingHom) := rfl

theorem eval_conj (z : ℂ) (σ : Arch) (g : PolyGate X) :
    (eval z (conj σ g)).val = MatrixHeight.run σ z g.val := by
  ext i j
  exact (Polynomial.eval₂_eq_eval_map σ.toAlgHom.toRingHom).symm

theorem natDegree_conj_le (σ : Arch) (g : PolyGate X) (i j : X) :
    ((conj σ g).val i j).natDegree ≤ (g.val i j).natDegree :=
  Polynomial.natDegree_map_le

end PolyGate

abbrev Program (X : Rack) := ∀ n b, PolyGate (X n b)

def Usable {p : Plan} (w : Waist p) (X : Rack) (g : Program X) : Prop :=
  ∃ d : ℕ → ℕ → ℕ, ∃ c : ℕ → ℕ → ℝ,
    p.Bounded (fun n b => p.t n b * w.S n * d n b) ∧ p.Cheap c ∧
    ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      MatrixHeight.MeanPolyBound (p.μ n) (d n b) (c n b) (g n b).val ∧
      MatrixHeight.MeanPolyBound (p.μ n) (d n b) (c n b) (g n b)⁻¹.val

namespace Usable

variable {p : Plan} {w : Waist p} {X Y : Rack}

lemma one : Usable w X (fun _ _ => 1) :=
  ⟨fun _ _ => 0, fun _ _ => 0, by simpa using Plan.Bounded.const (p := p) 0, .const 0,
    .of_forall fun _ => .of_forall fun _ => ⟨.one, .one⟩⟩

lemma inv {g : Program X} (h : Usable w X g) :
    Usable w X (fun n b => (g n b)⁻¹) := by
  obtain ⟨d, c, db, cb, hp⟩ := h
  exact ⟨d, c, db, cb, hp.mono fun _ hn => hn.mono fun _ hb => by simpa using hb.symm⟩

lemma mul {g h : Program X} (hg : Usable w X g) (hh : Usable w X h) :
    Usable w X (fun n b => g n b * h n b) := by
  obtain ⟨d, c, db, cb, hp⟩ := hg
  obtain ⟨d', c', db', cb', hp'⟩ := hh
  refine ⟨fun n b => d n b + d' n b, _, by simpa only [Nat.cast_add, mul_add] using db.add db',
    cb.add cb', ?_⟩
  filter_upwards [hp, hp'] with n hn hn'
  filter_upwards [hn, hn'] with b hb hb'
  refine ⟨hb.1.mul hb'.1, ?_⟩
  rw [mul_inv_rev, add_comm (d n b), add_comm (c n b)]
  exact hb'.2.mul hb.2

lemma par {g : Program X} {h : Program Y} (hg : Usable w X g) (hh : Usable w Y h) :
    Usable w (X.prod Y) (fun n b => PolyGate.par (g n b) (h n b)) := by
  obtain ⟨d, c, db, cb, hp⟩ := hg
  obtain ⟨d', c', db', cb', hp'⟩ := hh
  refine ⟨fun n b => d n b + d' n b, _, by simpa only [Nat.cast_add, mul_add] using db.add db',
    cb.add cb', ?_⟩
  filter_upwards [hp, hp'] with n hn hn'
  filter_upwards [hn, hn'] with b hb hb'
  exact ⟨hb.1.kronecker hb'.1, hb.2.kronecker hb'.2⟩

lemma reindex {g : Program X} (hg : Usable w X g)
    (e : ∀ n b, X n b ≃ Y n b) :
    Usable w Y (fun n b => PolyGate.reindex (e n b) (g n b)) := by
  obtain ⟨d, c, db, cb, hp⟩ := hg
  refine ⟨d, c, db, cb, hp.mono fun n hn => hn.mono fun b hb => ?_⟩
  have i := (e n b).symm.injective
  rw [← map_inv]
  exact ⟨hb.1.submatrix i i, hb.2.submatrix i i⟩

lemma congr {g h : Program X} (hg : Usable w X g)
    (e : ∀ᶠ n in p.U, ∀ᶠ b in cloud, g n b = h n b) :
    Usable w X h := by
  obtain ⟨d, c, db, cb, hp⟩ := hg
  refine ⟨d, c, db, cb, ?_⟩
  filter_upwards [e, hp] with n en hn
  filter_upwards [en, hn] with b eb hb
  rwa [← eb]

end Usable

/-!
## Uniform bounds for usable programs

Given any finite list, extract common witnesses by using these standard caps.
-/

variable {p : Plan}

def lanes (w : Waist p) (R : ℝ) (n b : ℕ) : ℕ := ⌊R / (p.t n b * w.S n)⌋₊

def tariff (p : Plan) (R : ℝ) (n b : ℕ) : ℝ :=
    R * p.h n ^ 3 / p.K n / p.t n b

theorem lanes_le (w : Waist p) {R : ℝ} (h : 0 ≤ R) (n b : ℕ) :
    p.t n b * w.S n * lanes w R n b ≤ R := by
  have t := mul_pos (p.t_pos n b) (w.S_pos n)
  exact (le_div_iff₀' t).mp (Nat.floor_le (div_nonneg h t.le))

theorem tariff_cheap (p : Plan) (R : ℝ) : p.Cheap (tariff p R) :=
  ⟨R, .of_forall fun n => .of_forall fun b => (mul_div_cancel₀ _ (p.t_pos n b).ne').le⟩

def Fare (w : Waist p) (R : ℝ) (X : Rack) (g : Program X) (n b : ℕ) : Prop :=
  MatrixHeight.MeanPolyBound (p.μ n) (lanes w R n b) (tariff p R n b) (g n b).val ∧
  MatrixHeight.MeanPolyBound (p.μ n) (lanes w R n b) (tariff p R n b) (g n b)⁻¹.val

variable {w : Waist p} {X : Rack} {g : Program X}

theorem Usable.fare (h : Usable w X g) :
    ∀ᶠ R in atTop, ∀ᶠ n in p.U, ∀ᶠ b in cloud, Fare w R X g n b := by
  obtain ⟨d, c, ⟨rd, db⟩, ⟨rc, cb⟩, pay⟩ := h
  filter_upwards [eventually_ge_atTop rd, eventually_ge_atTop rc] with R dr cr
  filter_upwards [db, cb, pay] with n dn cn pn
  filter_upwards [dn, cn, pn] with b db cb pb
  have ld : d n b ≤ lanes w R n b :=
    Nat.le_floor ((le_div_iff₀' (mul_pos (p.t_pos _ _) (w.S_pos _))).mpr (db.trans dr))
  have lc : c n b ≤ tariff p R n b :=
    (le_div_iff₀' (p.t_pos _ _)).mpr (cb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right cr (pow_pos (p.h_pos _) _).le) (p.K_pos _).le))
  exact ⟨pb.1.mono ld lc, pb.2.mono ld lc⟩

/-! ## Sampling circles -/

abbrev Phases := ℕ → Calibration.Phase

open scoped Topology

def Phases.tip (θ : Phases) : Calibration.Phase := limUnder cloud θ

theorem Phases.tendsto_tip (θ : Phases) : Tendsto θ cloud (𝓝 θ.tip) :=
  (cloud.map θ).le_nhds_lim

theorem Phases.tip_const (q : Calibration.Phase) : tip (fun _ => q) = q :=
  tendsto_nhds_unique (tendsto_tip _) tendsto_const_nhds

end OAI.NumberTheory.Transcendence.Schanuel.Pairing

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stable
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open CAT ShiftedLattice

universe u v

section Spec

variable {R : Type u} [GateSystem R]
variable (X : R → Type v) [Wires X]
variable [∀ A, MetricSpace (X A)] [∀ A, Lattice (X A)] [∀ A, Book (X A)]

structure Station where
  Y : R → Type (max u v)
  [wires : Wires Y]
  [metric : ∀ A, MetricSpace (Y A)]
  [lattice : ∀ A, Lattice (Y A)]
  [book : ∀ A, Book (Y A)]
  [complete : ∀ A, CompleteSpace (Y A)]
  [space : ∀ A, Space (Y A)]
  [priced : ∀ A, Priced (Y A)]
  [market : LatticeAction Y]
  [saturated : Saturated Y]
  e : Enlargement X Y
  vol_send {A} (x : X A) : vol (e.send x) = vol x
  send_shift {A} (x : X A) (s : ℝ) : e.send (shift x s) = shift (e.send x) s
  send_sup {A} (x y : X A) : e.send (x ⊔ y) = e.send x ⊔ e.send y
  send_inf {A} (x y : X A) : e.send (x ⊓ y) = e.send x ⊓ e.send y

end Spec

class Stabilize : Prop where
  exists_station {R : Type u} [GateSystem R] [Coherent R]
    (X : R → Type v) [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
    [∀ A, Space (X A)] [∀ A, Priced (X A)] [LatticeAction X] :
    Nonempty (Station X)

variable {R : Type u} [GateSystem R] [Coherent R]
variable (X : R → Type v) [Wires X]
variable [∀ A, MetricSpace (X A)] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
variable [∀ A, Space (X A)] [∀ A, Priced (X A)] [LatticeAction X] [Stabilize.{u,v}]

def stationImpl : Station X :=
  (Stabilize.exists_station X).some

def Stable : R → Type (max u v) :=
  (stationImpl X).Y

namespace Stable

instance : Wires (Stable X) := (stationImpl X).wires

variable {X} {A B : R}

instance : MetricSpace (Stable X A) := (stationImpl X).metric A
instance : Lattice (Stable X A) := (stationImpl X).lattice A
instance : Book (Stable X A) := (stationImpl X).book A
instance : Space (Stable X A) := (stationImpl X).space A
instance : CompleteSpace (Stable X A) := (stationImpl X).complete A
instance : Priced (Stable X A) := (stationImpl X).priced A
instance : LatticeAction (Stable X) := (stationImpl X).market
instance : Saturated (Stable X) := (stationImpl X).saturated
instance : IsometricGates (Stable X) := LatticeAction.rig

variable (X) in
def enlargement : Enlargement X (Stable X) :=
  (stationImpl X).e

/-- The inclusion of the original system in the stabilization. -/
def pure : X A → Stable X A :=
  (enlargement X).send

@[simp] theorem pure_vac : pure (vac (X := X)) = vac :=
  (enlargement X).send_vac

theorem pure_run (g : (GateSystem.Gate A B)) (x : X A) : pure (run g x) = run g (pure x) :=
  (enlargement X).send_run ..

theorem pure_pack (x : X A) (y : X B) : pure ((Wiring.pack x y)) = (Wiring.pack (pure x) (pure y)) :=
  (enlargement X).send_pack ..

@[simp] theorem dist_pure (x y : X A) : dist (pure x) (pure y) = dist x y :=
  (enlargement X).dist_send ..

theorem isometry_pure : Isometry (pure : X A → Stable X A) :=
  (enlargement X).isometry_send

@[simp] theorem pure_inj {x y : X A} : pure x = pure y ↔ x = y :=
  isometry_pure.injective.eq_iff

theorem pure_chord (x y : X A) (t) :
    pure (chord x y t) = chord (pure x) (pure y) t :=
  isometry_pure.map_chord x y t

@[simp] theorem vol_pure (x : X A) : vol (pure x) = vol x :=
  (stationImpl X).vol_send x

theorem pure_shift (x : X A) (s : ℝ) : pure (shift x s) = shift (pure x) s :=
  (stationImpl X).send_shift ..

theorem pure_sup (x y : X A) : pure (x ⊔ y) = pure x ⊔ pure y :=
  (stationImpl X).send_sup ..

theorem pure_inf (x y : X A) : pure (x ⊓ y) = pure x ⊓ pure y :=
  (stationImpl X).send_inf ..

@[simp] theorem gap_pure (x y : X A) : gap (pure x) (pure y) = gap x y := by
  rw [gap, ← pure_sup, vol_pure, vol_pure]
  rfl

@[simp] theorem call_pure (x y : X A) : call (pure x) (pure y) = call x y := by
  funext
  rw [call, ← pure_shift, gap_pure]
  rfl

@[simp] theorem tail_pure (x y : X A) : tail (pure x) (pure y) = tail x y := by
  funext
  simp only [tail, call_pure]

@[simp] theorem pure_le {x y : X A} : pure x ≤ pure y ↔ x ≤ y := by
  rw [← gap_eq_zero, gap_pure, gap_eq_zero]

@[simp] theorem strip_pure (x y : X A) (s : ℝ) :
    Strip (pure x) (pure y) s ↔ Strip x y s := by
  rw [strip_iff, call_pure, call_pure, ← strip_iff]

theorem pure_clip (x y : X A) (s : ℝ) :
    pure (clip x y s) = clip (pure x) (pure y) s := by
  simp only [clip, pure_sup, pure_inf, pure_shift]

@[simp] theorem balanced_pure (x y : X A) :
    Balanced (pure x) (pure y) ↔ Balanced x y := by
  rw [Balanced, ← pure_pack, ← pure_pack, dist_pure, dist_pure]
  rfl

instance [Anchor X] : Anchor (Stable X) where
  basePt A := pure (basePt A)
  base_unit := by rw [Anchor.base_unit, pure_vac]
  base_pair A B := by rw [Anchor.base_pair, pure_pack]
  run_balanced g := by rw [← pure_run, balanced_pure]; exact Anchor.run_balanced g

theorem pure_basePt [Anchor X] :
    pure (basePt A) = (basePt A : Stable X A) := rfl

instance [Nonempty (X A)] : Nonempty (Stable X A) :=
  Nonempty.map pure inferInstance

/-! ## Density with spectators -/

theorem dense (y : Stable X A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B) (x : X ((GateSystem.pair A B))), dist ((Wiring.pack y (pure b))) (pure x) < ε :=
  (enlargement X).dense y hε

theorem dense_finset (s : Finset (Stable X A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B), ∀ y ∈ s, ∃ x : X ((GateSystem.pair A B)),
      dist ((Wiring.pack y (pure b))) (pure x) < ε :=
  (enlargement X).dense_finset (fun y => y) s hε

theorem dense_many {ι : Type*} [Finite ι] {A : ι → R}
    (y : ∀ i, Stable X (A i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B) (x : ∀ i, X ((GateSystem.pair (A i) B))),
      ∀ i, dist ((Wiring.pack (y i) (pure b))) (pure (x i)) < ε :=
  (enlargement X).dense_many y hε

theorem dense_two {C : R} (y : Stable X A) (z : Stable X C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B) (x : X ((GateSystem.pair A B))) (w : X ((GateSystem.pair C B))),
      dist ((Wiring.pack y (pure b))) (pure x) < ε ∧ dist ((Wiring.pack z (pure b))) (pure w) < ε :=
  (enlargement X).dense_two y z hε

theorem run_congr {g h : (GateSystem.Gate A B)}
    (heq : ∀ (C : R) (x : X ((GateSystem.pair A C))), run ((GateSystem.par g idG)) x = run ((GateSystem.par h idG)) x)
    (y : Stable X A) : run g y = run h y :=
  (enlargement X).run_congr heq y

end Stable

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Evaluation
section

/-!
# Reading arithmetic terms in call books

Repackage `Term.interp` for shift, clips, tensor products and the
mesh formula. Expressions with a distinguished final clip are
especially useful for tracking a priori strip bounds through other
interpretations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term

open Circuit ShiftedLattice CAT

variable {α β γ : Type*}

section Book

variable {X : Type*} [Lattice X] [Book X]

abbrev read (f : α → X) (u : Term α) : X :=
  u.interp f (fun t x => shift x t)

lemma read_bump (f : α → X) (u : Term α) (s : ℝ) :
    (u.bump s).read f = shift (u.read f) s :=
  interp_bump f s u (fun _ _ => shift_inf ..) (fun _ _ => shift_sup ..)
    (fun _ _ => (shift_shift ..).symm)

def chain (t : ℕ → Term α) : ℕ → Term α
  | 0 => t 0
  | n+1 => (t (n+1)).sup (chain t n)

private lemma read_chain (t : ℕ → Term α) (f : α → X) (n : ℕ) :
    (chain t n).read f =
      (Finset.range (n+1)).sup' (by simp) (fun i => (t i).read f) := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    simp only [@Finset.range_add_one (n+1)]
    rw [Finset.sup'_insert (by simp), ← ih]
    rfl

def mosaic (u v : Term α) (n : ℕ) (δ : ℝ) (t : unitInterval) :=
  chain (fun i =>
    (u.bump (t * (((i:ℝ)-n) * δ))).inf (v.bump (((t:ℝ)-1) * (((i:ℝ)-n)*δ)))) (2*n)

lemma read_mosaic (u v : Term α) (n : ℕ) (δ : ℝ) (t : unitInterval) (f : α → X) :
    (u.mosaic v n δ t).read f = mesh n δ (u.read f) (v.read f) t := by
  rw [mosaic, read_chain, mesh]
  congr 1
  funext i
  exact congrArg₂ (· ⊓ ·) (read_bump ..) (read_bump ..)

def guard (o : α) (M : ℝ) (u : Term α) : Term α :=
  (u.inf (.leaf o M)).sup (.leaf o (-M))

lemma read_guard (o : α) (M : ℝ) (u : Term α) (f : α → X) :
    (u.guard o M).read f = clip (u.read f) (f o) M := rfl

def Sealed (o : α) (M : ℝ) (u : Term α) : Prop :=
  0 ≤ M ∧ ∃ v : Term α, v.guard o M = u

variable {o : α} {M N : ℝ} {u v : Term α}

lemma sealed_guard (h : 0 ≤ M) : Sealed o M (u.guard o M) := ⟨h, _, rfl⟩

lemma Sealed.strip (h : Sealed o M u) (f : α → X) :
    Strip (u.read f) (f o) M := by
  rcases h with ⟨hM, w, rfl⟩
  exact clip_strip (w.read f) _ hM

def blend (o : α) (M N δ : ℝ) (u v : Term α) (t : unitInterval) : Term α :=
  (u.mosaic v ⌈(M+N)/δ⌉₊ δ t).guard o (δ+(M+N))

lemma Sealed.blend (hu : Sealed o M u) (hv : Sealed o N v)
    {δ : ℝ} (hd : 0 < δ) (t : unitInterval) :
    Sealed o (δ+(M+N)) (Term.blend o M N δ u v t) :=
  sealed_guard (add_nonneg hd.le (add_nonneg hu.1 hv.1))

lemma dist_read_blend [MetricSpace X] [Priced X] [CAT.Space X]
    (hu : Sealed o M u) (hv : Sealed o N v)
    {δ : ℝ} (hd : 0 < δ) (t : unitInterval) (f : α → X) :
    dist ((blend o M N δ u v t).read f) (chord (u.read f) (v.read f) t) ≤ δ := by
  rw [blend, read_guard, read_mosaic]
  have su := hu.strip f
  have sv := hv.strip f
  have sm := strip_mesh hd.le ((su.trans sv.symm).mono
    ((div_le_iff₀ hd).mp (Nat.le_ceil _))) t
  have sc := (su.chord sv t).mono (show _ ≤ M + N from add_le_add
    (mul_le_of_le_one_left hu.1 (sub_le_self 1 t.property.1))
    (mul_le_of_le_one_left hv.1 t.property.2))
  rw [chord_same] at sc
  rw [(sm.trans sc).clip_eq]
  exact sm.dist_le

end Book

variable {R : Type*} [GateSystem R] {S : R → Type*}
variable [Wires S] [∀ A, Lattice (S A)] [∀ A, Book (S A)] [LatticeAction S]
variable {A B : R}

lemma read_map_run (g : (GateSystem.Gate A B)) (f : α → S A) (f' : β → S B) (m : α → β)
    (hm : ∀ a, run g (f a) = f' (m a)) (u : Term α) :
    (u.map m).read f' = run g (u.read f) :=
  (interp_map ..).trans (map_interp (run g) (LatticeAction.run_inf g) (LatticeAction.run_sup g)
    (fun _ _ => LatticeAction.run_shift ..) u (fun a _ => hm a)).symm

lemma read_bi_pack (f : α → S A) (g : β → S B) (p : γ → S ((GateSystem.pair A B)))
    (m : α → β → γ) (hm : ∀ a b, (Wiring.pack (f a) (g b)) = p (m a b))
    (u : Term α) (v : Term β) :
    (u.bi m v).read p = (Wiring.pack (u.read f) (v.read g)) := by
  induction u with
  | leaf a t =>
    have h : (v.map (m a)).read p = (Wiring.pack (f a) (v.read g)) :=
      (interp_map ..).trans (map_interp (fun x => (Wiring.pack (f a) x)) (LatticeAction.pack_inf _)
        (LatticeAction.pack_sup _) (fun _ _ => LatticeAction.pack_shift ..)
        v (fun b _ => hm a b)).symm
    rw [bi, read_bump, h, ← LatticeAction.shift_pack]
    rfl
  | sup u w ihu ihw =>
    rw [bi]
    exact (congrArg₂ (· ⊔ ·) ihu ihw).trans (LatticeAction.sup_pack ..).symm
  | inf u w ihu ihw =>
    rw [bi]
    exact (congrArg₂ (· ⊓ ·) ihu ihw).trans (LatticeAction.inf_pack ..).symm

lemma read_guard_map_run {o : α} {o' : β} {M N : ℝ}
    {u : Term α} (hu : Sealed o M u)
    (g : (GateSystem.Gate A B)) (f : α → S A) (f' : β → S B)
    (hoff : Strip (run g (f o)) (f' o') N)
    (m : α → β) (hm : ∀ a, run g (f a) = f' (m a)) :
    ((u.map m).guard o' (M+N)).read f' = run g (u.read f) := by
  rw [read_guard, read_map_run g f f' m hm]
  exact (((LatticeAction.strip_run ..).mpr (hu.strip f)).trans hoff).clip_eq

lemma read_guard_bi_pack {o : α} {o' : β} {o'' : γ} {M N : ℝ}
    {u : Term α} (hu : Sealed o M u) {v : Term β} (hv : Sealed o' N v)
    (f : α → S A) (g : β → S B) (p : γ → S ((GateSystem.pair A B)))
    (hc : (Wiring.pack (f o) (g o')) = p o'')
    (m : α → β → γ) (hm : ∀ a b, (Wiring.pack (f a) (g b)) = p (m a b)) :
    ((u.bi m v).guard o'' (M+N)).read p = (Wiring.pack (u.read f) (v.read g)) := by
  rw [read_guard, read_bi_pack f g p m hm, ← hc]
  exact (LatticeAction.strip_pack (hu.strip f) (hv.strip g)).clip_eq

end OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Existence
section

/-! Existence of elliptic return disks. -/

noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Travel

open UpperHalfPlane MatrixGroups Set Filter Metric Real Return MeasureTheory
open scoped Topology

/-- Correction set with additive toll. -/
structure Stops where
  S : Set (SL(2, ℤ))
  finite : S.Finite
  one : 1 ∈ S
  adjust (g : (SL(2, ℤ))) : ∃ d ∈ S, g*d ∈ Deck
  toll : ℝ
  nonneg : 0 ≤ toll
  bound (d : (SL(2, ℤ))) : d ∈ S → log 2 + log (size d) ≤ toll

lemma stops : Nonempty Stops := by
  obtain ⟨s, fs, fix⟩ := cosets Deck
  obtain ⟨c, hc⟩ := ((fs.insert 1).image (fun d => log 2 + log (size d))).bddAbove
  refine ⟨⟨insert 1 s, fs.insert _, mem_insert _ _, ?_,
    max c 0, le_max_right _ _,
    fun d hd => le_max_of_le_left (hc (mem_image_of_mem _ hd))⟩⟩
  intro g
  obtain ⟨d,hd,m⟩ := fix g
  exact ⟨d, mem_insert_of_mem _ hd, m⟩

variable {l : ℍ → ℂ} {H r Y ε : ℝ} {a : CompactRegion} {v : ℍ}

lemma Stops.pay (s : Stops) (hY : r + s.toll ≤ Y) {τ : ℍ} (ha : Affordable r τ)
    (γ : Deck) (h : ∃ d ∈ s.S, d • γ⁻¹ • τ ∈ inner) :
    TileSize Y γ ∧ ∃ d ∈ s.S, InTile Y (d • γ⁻¹ • τ) := by
  obtain ⟨d,hd,hw⟩ := h
  let g := γ.val * d⁻¹
  let w := d • γ⁻¹ • τ
  have e : τ = g • w := by
    unfold g w
    rw [mul_smul,inv_smul_smul]
    exact (smul_inv_smul γ τ).symm
  have cost := ha g w hw e
  have iw : w.im ≤ Y := by
    linarith only [cost,log_nonneg (one_le_size g),hY,s.nonneg]
  refine ⟨?_,d,hd,hw.2.le,iw,hw.1.le⟩
  have b := log_le_log (size_pos _) (size_mul g d)
  rw [log_mul (by norm_num) (mul_pos (size_pos _) (size_pos _)).ne',
      log_mul (size_pos _).ne' (size_pos _).ne',
      show g*d = γ.val from inv_mul_cancel_right _ _] at b
  intro i j
  rw [← Int.norm_eq_abs]
  refine (entry_le _ _ _).trans ((log_le_iff_le_exp (size_pos _)).mp ?_)
  linarith only [b,cost,hY,w.im_pos,s.bound d hd]

def gap (a : CompactRegion) (τ : ℍ) : ℝ := ‖(τ : ℂ) - (a.val : ℂ)‖

def fits (s : Stops) (u : Disk l H r ε a v) (z : Circle) (γ : Deck) : Prop :=
  (∃ d ∈ s.S, d • γ⁻¹ • u.τ z ∈ inner) ∧
  (gap a (γ⁻¹ • u.τ z) < exp (-H) ∨ 1/2 < u.q z)

lemma fits_exists (s : Stops) (h : Lambda l) (lift : CanLift l H) (hH : 0 ≤ H)
    (u : Disk l H r ε a v) (z : Circle) :
    ∃ γ, fits s u z γ := by
  by_cases good : u.q z < 1
  · have near := (u.hit z good).trans
      (exp_le_exp.mpr (show -4*H ≤ -2*H by linarith only [hH]))
    obtain ⟨w,hw,e,b⟩ := lift a _ near
    obtain ⟨γ,hγ⟩ := (h.fiber _ _).mp e
    refine ⟨γ,⟨1,s.one,?_⟩,Or.inl ?_⟩
    · rw [one_smul,←hγ,inv_smul_smul]; exact hw.1
    · rw [←hγ,inv_smul_smul]; exact b
  · obtain ⟨g,w,iw,e⟩ := reduce (u.τ z)
    obtain ⟨d,hd,m⟩ := s.adjust g
    refine ⟨⟨_,m⟩,⟨d,hd,?_⟩,Or.inr (by linarith only [good])⟩
    change d • (g*d)⁻¹ • u.τ z ∈ inner
    rwa [mul_inv_rev,mul_smul,smul_inv_smul,e,inv_smul_smul]

lemma fits_open (s : Stops) (u : Disk l H r ε a v) (γ : Deck) :
    IsOpen {z | fits s u z γ} := by
  have cu : Continuous fun z : Circle => u.τ z :=
    isEmbedding_coe.continuous_iff.mpr
      (u.hol.continuousOn.comp_continuous continuous_subtype_val circle_mem)
  have cg : Continuous fun z : Circle => γ⁻¹ • u.τ z :=
    (cont_act (γ⁻¹).val).comp cu
  have cd : Continuous fun z : Circle => gap a (γ⁻¹ • u.τ z) :=
    ((continuous_coe.comp cg).sub continuous_const).norm
  simp only [fits,ofPred_and,ofPred_exists,ofPred_or]
  refine IsOpen.inter (isOpen_iUnion fun d => ?_)
    ((isOpen_lt cd continuous_const).union (isOpen_lt continuous_const u.q.continuous))
  exact isOpen_const.inter (isOpen_inner.preimage ((cont_act d).comp cg))

lemma decorate (s : Stops) (h : Lambda l) (lift : CanLift l H) (hH : 0 ≤ H)
    (hY : r + s.toll ≤ Y) (y1 : 1 ≤ Y)
    {δ : ℝ} (hδ : 0 < δ)
    (u : Disk l H r (δ/2) a v)
    (b : CompactRegion) (hv : ‖(v : ℂ) - (b.val : ℂ)‖ ≤ exp (-H)) :
    ∃ p, ∃ t : ReturnDisk l s.S H Y δ a b p, t.τ 0 = v := by
  have local_fit (z) : ∃ γ, ∀ᶠ w in 𝓝 z, fits s u w γ := by
    obtain ⟨γ,hγ⟩ := fits_exists s h lift hH u z
    exact ⟨γ,(fits_open s u γ).mem_nhds hγ⟩
  obtain ⟨g,c,q,fg,fit,loc,qn,qh,qi⟩ :=
    taper circleMeasure (fits s u) local_fit Y (δ/2)
      (one_pos.trans_le y1) (half_pos hδ)
  let p : BoundaryRotation Deck := ⟨c,g,fg,loc⟩
  have pay (z) := s.pay hY (u.bound z) (p.g z) (fit z).1
  let Q := u.q + q
  have le_u (z) : u.q z ≤ Q z := le_add_of_nonneg_right (qn z)
  have smooth z (hz : p.a z ≠ 1) : Y ≤ Q z :=
    (qh z hz).trans (le_add_of_nonneg_left (u.nonneg z))
  have int (q : C(Circle,ℝ)) : Integrable q circleMeasure :=
    q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mean : (∫ z, Q z ∂circleMeasure) ≤ δ := by
    change (∫ z, u.q z + q z ∂circleMeasure) ≤ _
    rw [integral_add (int _) (int _)]
    linarith only [qi,u.mean]
  refine ⟨p,{
    τ := u.τ
    hol := u.hol
    center := by rwa [u.center]
    size := fun z => (pay z).1
    tile := fun z => (pay z).2
    q := Q
    nonneg := fun z => (u.nonneg z).trans (le_u z)
    mean := mean
    good := ?_
    smooth := smooth
    avoids := u.avoid
    near := fun z hz => u.hit z (((le_u z).trans_lt hz).trans (by norm_num))
    analytic := comp_upper u.hol (lambda_an h)
  },u.center⟩
  intro z hz
  have good := (fit z).2.resolve_right ((le_u z).trans_lt hz).asymm
  refine ⟨?_,good.le⟩
  by_contra e
  linarith only [smooth z e,hz,y1]

lemma choose_start (x y : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ w : ℂ, ‖w - y‖ ≤ r ∧ r ≤ ‖w - x‖ := by
  rcases le_total x.re y.re with h|h
  · refine ⟨y + r, by simp [abs_of_nonneg hr], le_trans ?_ (Complex.re_le_norm _)⟩
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    linarith only [h]
  · refine ⟨y + (-↑r), by simp [abs_of_nonneg hr], ?_⟩
    rw [norm_sub_rev]
    apply le_trans _ (Complex.re_le_norm _)
    simp only [Complex.sub_re,Complex.add_re,Complex.neg_re,Complex.ofReal_re]
    linarith only [h]

lemma yes (s : Stops) (h : Lambda l)
    (lift : CanLift l H) (hH : 0 ≤ H)
    (hY : r + s.toll ≤ Y) (y1 : 1 ≤ Y)
    {δ : ℝ} (hδ : 0 < δ)
    (make : ∀ (a : CompactRegion), ∀ v ∈ apron,
      exp (-3*H) ≤ ‖l v - l a‖ → Nonempty (Disk l H r (δ/2) a v)) :
    HasReturnDisks l s.S H Y δ := by
  have trip (a b : CompactRegion) (w : ℂ) (hw : ‖w - l b‖ ≤ exp (-2*H))
      (hd : exp (-3*H) ≤ ‖w - l a‖) :
      ∃ p, ∃ t : ReturnDisk l s.S H Y δ a b p, l (t.τ 0) = w := by
    obtain ⟨v,hv,e,near⟩ := lift b w hw
    obtain ⟨u⟩ := make a v hv (by rwa [e])
    obtain ⟨p,t,c⟩ := decorate s h lift hH hY y1 hδ u b near.le
    exact ⟨p,t,by rwa [c]⟩
  refine ⟨trip,fun a b => ?_⟩
  obtain ⟨w,hw,hd⟩ := choose_start (l a) (l b) (exp (-2*H)) (exp_pos _).le
  obtain ⟨p,t,-⟩ := trip a b w hw ((exp_le_exp.mpr (by linarith only [hH])).trans hd)
  exact ⟨p,⟨t.toTileReturn⟩⟩

theorem of_estimates : DiskReturn.StoppingDisks → ReturnDisksAtScale := by
  intro well l h
  obtain ⟨s⟩ := stops
  refine ⟨s.S,s.finite,s.one,fun δ hδ => ?_⟩
  obtain ⟨R,-,make⟩ := disks well h _ (half_pos hδ)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((ev_canLift h).and make)
  obtain ⟨L,l1,lT,lR⟩ :=
    ((eventually_ge_atTop 1).and
      ((eventually_ge_atTop T).and (eventually_ge_atTop (R+s.toll)))).exists
  refine ⟨L,l1,fun H hH Y hY => ?_⟩
  have h1 := l1.trans hH
  have h0 := zero_le_one.trans h1
  have y1 := (show 1 ≤ L * H from one_le_mul_of_one_le_of_one_le l1 h1).trans hY
  obtain ⟨lift,makeH⟩ := hT H (lT.trans hH)
  refine yes s h lift h0 ?_ y1 hδ makeH
  calc
    R * H + s.toll ≤ (R + s.toll) * H := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right s.nonneg h1)
    _ ≤ L * H := mul_le_mul_of_nonneg_right lR h0
    _ ≤ Y := hY

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Travel

end
end
