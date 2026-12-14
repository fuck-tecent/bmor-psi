import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part086UniformLimit
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part032LaurentCost
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part045TwoPlaceSampling
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part048VolumeBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part063CouplingStatement
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part073UniformBounds

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.OperatorNormTails
section

/-!
# Operator norm tails for Laurent rows

At fixed radii, logarithmic tail bounds control both the specialized
matrix and a right inverse uniformly over phase choices. These estimates
permit comparison estimates after removing sets of arbitrarily small
mass.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel Places ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue PlaceComparison Real Classical
open scoped Matrix.Norms.L2Operator

variable {J X Y : Type} [Fintype J] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- One bill covers all entries, using an exponent box. -/
lemma pool_entries {Ω : Type*} (p : ExpectationSpace Ω)
    (σ : Ω → ℂ →+* ℂ) (a : AbsoluteValue ℂ ℝ)
    (hσ : ∀ x c, a (σ x c) = (p.loc x).abv c)
    (w : J → ℝ) (M : Matrix X Y (Laurent J)) :
    ∃ B, p.LogBounded B ∧ ∀ x (z : J → ℂˣ), (∀ k, a (z k) = exp (w k)) →
      ∀ i j, a (Laurent.run (σ x) z M i j) ≤ exp (B x) := by
  obtain ⟨d, hd⟩ := Laurent.exists_box_family (fun t : X × Y => M t.1 t.2)
  let s := Laurent.box J d
  have card : 0 < s.card := by rw [Laurent.card_box]; positivity
  have : Nonempty ↥s := (Finset.card_pos.mp card).to_subtype
  let A : X × Y × ↥s → ℂ := fun t => (M t.1 t.2.1).coeff t.2.2.val
  let r := fun e : J → ℤ => ∏ k, exp (w k) ^ e k
  refine ⟨_, (p.logBounded_const (log (∑ e ∈ s, r e))).add (.lmax A), ?_⟩
  intro x z hz i j
  rw [Laurent.run_apply, Laurent.eval_eq_sum _ _ _ (hd (i,j)), exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_exp_log _) (exp_nonneg _))
  rw [Finset.sum_mul]
  refine (a.sum_le ..).trans (Finset.sum_le_sum fun e he => ?_)
  rw [map_mul, hσ, Laurent.abv_powz]
  simp only [hz]
  exact mul_le_mul_of_nonneg_left
    ((p.loc x).le_exp_lmax A (i,j,⟨e,he⟩))
    (Finset.prod_nonneg fun _ _ => by positivity)

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {u : LocalPriceExtension p} {v : Profile} {t : ℝ}

section
variable {μ : Law} (b : JointMean μ v t) (w : J → ℝ)

omit [HasFullValueGroup] in
private lemma op [DecidableEq Y] (M : Matrix X Y (Laurent J)) :
    ∃ B, (expectationSpace b).LogBounded B ∧ ∀ (x : Sample v t) (z : ComplexPhase w),
      ‖Laurent.run x.σ.toAlgHom.toRingHom z.val M‖ ≤ exp (B x) := by
  obtain ⟨B,hb,h⟩ := pool_entries (expectationSpace b) (fun x => x.σ.toAlgHom.toRingHom)
    (IsAbsoluteValue.toAbsoluteValue norm) (fun _ _ => rfl) w M
  refine ⟨_, ((expectationSpace b).logBounded_const (log (Fintype.card X * Fintype.card Y))).add hb,
    fun x z => ?_⟩
  rw [exp_add, exp_log (by positivity)]
  exact Matrix.l2_opNorm_le_of_entry _ (h x _ z.radius)

omit [HasFullValueGroup] in
lemma bill [DecidableEq X] (r : Row J X) :
    ∃ B, (expectationSpace b).LogBounded B ∧ (∀ x, 0 ≤ B x) ∧
      ∀ (x : Sample v t) (z : ComplexPhase w),
        let M := (r.eval x.σ.toAlgHom.toRingHom z.val).mat
        ‖M‖ ≤ exp (B x) ∧ ∃ N, M * N = (1 : Matrix X X ℂ) ∧ ‖N‖ ≤ exp (B x) := by
  obtain ⟨R,e⟩ := r.surj.exists_inverse
  obtain ⟨A,ha,h⟩ := op b w r.mat
  obtain ⟨C,hc,k⟩ := op b w R
  refine ⟨_, (ha.max hc).max .zero, fun _ => le_max_right _ _, fun x z => ?_⟩
  exact ⟨(h x z).trans (exp_le_exp.mpr (le_max_of_le_left (le_max_left _ _))),
    _, (Laurent.run_mul ..).symm.trans (by rw [e, Laurent.run_one]),
    (k x z).trans (exp_le_exp.mpr (le_max_of_le_left (le_max_right _ _)))⟩

end

lemma billₚ {μ : ProductFormula.Law p} (b : PadicJointMean μ u v t) (w : J → ℝ) [DecidableEq X] (r : Row J X) :
    ∃ B, (padicExpectationSpace b).LogBounded B ∧ (∀ x, 0 ≤ B x) ∧
      ∀ (x : PadicSample u v t) (z : PadicPhase u w),
        let M := (r.eval x.π z.val).mat
        EntrywiseNormBound M (exp (B x)) ∧ ∃ N, M * N = (1 : Matrix X X ℂ) ∧ EntrywiseNormBound N (exp (B x)) := by
  obtain ⟨R,e⟩ := r.surj.exists_inverse
  obtain ⟨A,ha,h⟩ := pool_entries (padicExpectationSpace b) (·.π) ν PadicSample.norm_π w r.mat
  obtain ⟨C,hc,k⟩ := pool_entries (padicExpectationSpace b) (·.π) ν PadicSample.norm_π w R
  refine ⟨_, (ha.max hc).max .zero, fun _ => le_max_right _ _, fun x z => ?_⟩
  refine ⟨⟨exp_nonneg _, fun i j => (h x _ z.radius i j).trans ?_⟩,
    Laurent.run _ z.val R, (Laurent.run_mul ..).symm.trans (by rw [e, Laurent.run_one]),
    exp_nonneg _, fun i j => (k x _ z.radius i j).trans ?_⟩
  · exact exp_le_exp.mpr (le_max_of_le_left (le_max_left _ _))
  · exact exp_le_exp.mpr (le_max_of_le_left (le_max_right _ _))

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.TwoPlaceSamplingProof
section

/-!
# Constructing the two-place sampling bounds

Apply the finite row estimates to the archimedean and p-adic local costs,
using their common Laurent-matrix cost. Logarithmic tail estimates give
uniform control after discarding exceptional sets.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Presentation Spectrum Places PlaceComparison
open Power Filter Classical

section

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {u : LocalPriceExtension p} {μ : ProductFormula.Law p} {v : Profile}
  {t T : ℝ} {J X : Type} [Fintype J] [Fintype X] {q : J → ℝ} (m : Power μ u v J q)

private def marketArch (b : JointMean μ.toLaw v t) (hu : TensorBound.Uniform) :
    RowCostModel J μ.toLaw t (expectationSpace b) (ComplexPhase (fun k => q k / t)) where
  fee := m.fee
  anti r := m.anti r
  bdd r := m.bdd r
  fee_prod := m.prod
  warm r h x y := Power.warm r h x y.val
  total r x y := reading r x y.val
  tpos := b.tpos
  empty r x y := by simp [reading, Gen.total]
  marginal {B} h hn := (b.project (fun σ => B (.arch σ))).le.trans (arch_le_mean h hn _)
  upper r h x y _ _ ha := m.upper r h x y.radius ha
  lower hr hg h _ hf hw :=
    m.lower _ h b hg hr.card hr.room hr.paid hf (fun x _ hz => hw x ⟨_,hz⟩)
  warm_prod r s h x y := by
    unfold Power.warm
    rw [Row.eval_prod, Gen.fee_prod]
  total_le r h x y :=
    mul_le_mul_of_nonneg_left (Gen.vol_le (r.eval x.σ.toAlgHom.toRingHom y.val)
      ⟨_,x.P,.east⟩ h) (Nat.cast_nonneg _)
  uniform {X} _ _ {r} _ _ _ hr := by
    obtain ⟨B,hB,hB0,h⟩ := bill b (fun k => q k / t) r
    refine ⟨B,hB,hB0,fun K _ => (hu r.portLayout X t K b.tpos).mono ?_⟩
    intro i hi x y hK
    let g := r.eval x.σ.toAlgHom.toRingHom y.val
    let s := LogSVD.choose _ g.surj
    refine hi ⟨_,x.P,.east⟩ rfl g rfl s (fun j => ?_) _ _ (hr.small ..)
    obtain ⟨hm,_,e,hn⟩ := h x y
    exact (s.abs_pitch_le hm e hn j).trans hK

private lemma warmₚ_eq (r : Row J X) (h) (x : PadicSample u v t) z :
    warmₚ r h x z = (r.eval x.π z).feeₚ ⟨_,x.P,.east⟩ h := rfl

private lemma read_le (r : Row J X) (h) (x : PadicSample u v t) z :
    readingₚ r x z ≤ Fintype.card X * warmₚ r h x z := by
  rw [warmₚ_eq]
  exact mul_le_mul_of_nonneg_left (Gen.vol_leₚ (r.eval x.π z) ⟨_,x.P,.east⟩ h)
    (Nat.cast_nonneg _)

private def marketPaid (b : PadicJointMean μ u v t) (hu : OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound.UniformVolumeBound) :
    RowCostModel J μ.toLaw t (padicExpectationSpace b) (PadicPhase u (fun k => q k / t)) where
  fee := m.fee
  anti r := m.anti r
  bdd r := m.bdd r
  fee_prod := m.prod
  warm r h x y := Power.warmₚ r h x y.val
  total r x y := readingₚ r x y.val
  tpos := b.tpos
  empty r x y := by simp [readingₚ]
  marginal {B} h hn := (b.project (fun σ => B (ProductFormula.padicPlace σ))).le.trans (paid_le_mean h hn _)
  upper r h x y _ _ ha := m.upperₚ r h x y.radius ha
  lower hr hg h _ hf hw :=
    m.lowerₚ _ h b hg hr.card hr.room hr.paid hf (fun x _ hz he => hw x ⟨_,hz,he⟩)
  warm_prod r s h x y := by
    rw [warmₚ_eq, warmₚ_eq, warmₚ_eq, Row.eval_prod, Gen.fee_prodₚ]
  total_le r h x y := read_le ..
  uniform {X} _ _ {r} _ _ _ hr := by
    obtain ⟨B,hB,hB0,h⟩ := billₚ b (fun k => q k / t) r
    refine ⟨B,hB,hB0,fun K _ => (hu r.portLayout X t K b.tpos).mono ?_⟩
    intro i hi x y hK
    let g := r.eval x.π y.val
    let s := ValuedSVD.choose _ g.surj
    refine hi ⟨_,x.P,.east⟩ rfl g rfl s (fun j => ?_) _ _ (hr.small ..)
    obtain ⟨hm,_,e,hn⟩ := h x y
    exact (s.abs_pitch_le hm.le e hn.le j).trans hK

include m in
private lemma nonemptyLot (b : JointMean μ.toLaw v t) (bp : PadicJointMean μ u v T)
    {g : ℝ} (hg : 0 < g)
    (hu : TensorBound.Uniform) (hu' : OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound.UniformVolumeBound) :
    Nonempty (TwoPlaceBounds b bp (fun k => q k / t) (fun k => q k / T) g) := by
  let A := marketArch m b hu
  let P := marketPaid m bp hu'
  refine ⟨P.target, A.bounds hg, P.bounds hg, fun hr _ hε => A.hasFailureBound hr hg hε,
    fun hr _ hε => P.hasFailureBound hr hg hε, ?_⟩
  intro Y _ r x z hz a _ hp
  cases isEmpty_or_nonempty Y
  · simp [RowCostModel.target, readingₚ]
  apply ge_of_tendsto' ((P.tendsto_target r).add_const _)
  intro h
  apply (read_le r h x z).trans
  rw [mul_comm (T*a), ← mul_add]
  exact mul_le_mul_of_nonneg_left (m.upperₚ r h x hz hp) (Nat.cast_nonneg _)

end

theorem HasTwoPlaceBounds.of_commonLaurentCost
    (power : HasCommonLaurentCost) (hu : TensorBound.Uniform) [UniformVolumeTheory] :
    HasTwoPlaceBounds := by
  intro p _ _ u v μ hv hc hs J _ t T b bp w wp g hw hg
  let q := fun k => t * w k
  have ew : w = fun k => q k / t := funext fun _ => (eq_div_iff b.tpos.ne').mpr (mul_comm ..)
  have ep : wp = fun k => q k / T := funext fun k =>
    (eq_div_iff bp.tpos.ne').mpr ((mul_comm ..).trans (hw k).symm)
  rw [ew, ep]
  obtain ⟨m⟩ := power p μ u v hv hc hs J q
  exact nonemptyLot m b bp hg hu UniformVolumeTheory.uniform

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end
