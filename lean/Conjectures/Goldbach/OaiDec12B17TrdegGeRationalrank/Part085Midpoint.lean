import Conjectures.Goldbach.OaiDec12B19Schanuel.Part082Distance
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part116Basic
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part072RegisterSynchronization

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MergeBounds.Statement
section

/-!
# Length bounds for chains of submodule joins

State the length comparison for repeated joins when the final submodule and successive
intersections can be transported to the common measurement. Each input may use its arc
measurement or its common measurement.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MergeBounds

open OAI.NumberTheory.Transcendence.Schanuel MatrixModels ModelComparison

/-- The accumulator `A` joins each new input `S`, recording the meets in `T`. -/
def IsMergeChain {α : Type*} [Lattice α] {m : ℕ} (A S T : Fin (m+1) → α) : Prop :=
  A 0 = S 0 ∧ A (Fin.last m) = T 0 ∧
    ∀ i : Fin m, A i.castSucc ⊔ S i.succ = A i.succ ∧ A i.castSucc ⊓ S i.succ = T i.succ

variable [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {job : CalibrationProblem p}
variable {s : MeasurementStage job} {L : ℕ} {I : Type} [Fintype I]
variable (rel : Peer s L I) (x y : Scene s I)

/-- The mixed scores of the inputs are bounded by the common scores of the outputs. -/
def MixedScoreBound : Prop :=
  ∀ (m : ℕ) (A S T S' T' : Fin (m+1) → Seat s L I) (mixed : Fin (m+1) → Bool),
    IsMergeChain A S T →
    (∀ j, mixed j = false → rel (S j) (S' j)) →
    (∀ j, rel (T j) (T' j)) →
    (∑ j, if mixed j then (S j).score x else (S' j).score y) ≤ ∑ j, (T' j).score y

/-- The four-point comparison implies the mixed score bound. -/
def MergeBoundFromBalance : Prop :=
  ∀ [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {job : CalibrationProblem p}
    {s : MeasurementStage job} {L : ℕ} [Fact L.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {rel : Peer s L I} {x y : Scene s I},
    Balance rel x y →
    x.Band 0 1 → y.Band 0 1 →
    (∀ P Q, rel P Q → volumeHt s.batch.toScale P.pull = volumeHt s.batch.toScale Q.pull) →
    rel ⊥ ⊥ → MixedScoreBound rel x y

/-! ### Applying the mixed score bound

A little language for using the rule by induction, abstracting away
the number of slots.
-/

/-- Admissible input (with score). -/
def AdmissibleInput (U : Seat s L I) (u : ℝ) : Prop :=
  ∃ U' : Seat s L I, ∃ mixed : Bool, (mixed = false → rel U U') ∧
    u = if mixed then U.score x else U'.score y

/-- Admissible output (with score). -/
def AdmissibleOutput (U : Seat s L I) (u : ℝ) : Prop :=
  ∃ U' : Seat s L I, rel U U' ∧ u = U'.score y

lemma admissibleInput_arc (U : Seat s L I) : AdmissibleInput rel x y U (U.score x) :=
  ⟨⊥, true, by simp, rfl⟩

/-- The net score carried by the accumulator at the end of a merge chain. -/
def MergeChainScore (R : Seat s L I) (r : ℝ) : Prop :=
  ∃ m : ℕ, ∃ A : Fin (m+1) → Seat s L I, ∃ score : Fin (m+1) → ℝ,
    AdmissibleInput rel x y (A 0) (score 0) ∧
    A (Fin.last m) = R ∧ score (Fin.last m) = r ∧
    ∀ i : Fin m, ∃ S : Seat s L I, ∃ a b : ℝ,
      AdmissibleInput rel x y S a ∧
      A i.castSucc ⊔ S = A i.succ ∧
      AdmissibleOutput rel y (A i.castSucc ⊓ S) b ∧
      score i.castSucc + (a - b) = score i.succ

variable {rel x y} {R U V W : Seat s L I} {r a b : ℝ}

lemma AdmissibleOutput.input (x : Scene s I) (h : AdmissibleOutput rel y U a) :
    AdmissibleInput rel x y U a := by
  obtain ⟨U', h, rfl⟩ := h
  exact ⟨U', false, fun _ => h, rfl⟩

lemma AdmissibleInput.start (h : AdmissibleInput rel x y R r) : MergeChainScore rel x y R r :=
  ⟨0, fun _ => R, fun _ => r, h, rfl, rfl, fun i => Fin.elim0 i⟩

lemma MergeChainScore.merge (h : MergeChainScore rel x y R r)
    (hU : AdmissibleInput rel x y U a) (hV : AdmissibleOutput rel y V b)
    (step : R ⊔ U = W ∧ R ⊓ U = V) :
    MergeChainScore rel x y W (r + (a - b)) := by
  obtain ⟨m, A, score, h0, rfl, rfl, hj⟩ := h
  refine ⟨m+1, Fin.snoc A W, Fin.snoc score (score (Fin.last m) + (a - b)), ?_, ?_, ?_, ?_⟩
  · simpa using h0
  · exact Fin.snoc_last ..
  · exact Fin.snoc_last ..
  · intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact ⟨U, a, b, hU, step.1, step.2.symm ▸ hV, rfl⟩
    | cast i =>
      simpa only [Fin.snoc_castSucc, ← Fin.castSucc_succ] using hj i

lemma MixedScoreBound.apply_scores (move : MixedScoreBound rel x y) {m : ℕ}
    {A S T : Fin (m+1) → Seat s L I} (h : IsMergeChain A S T)
    {input pay : Fin (m+1) → ℝ}
    (hi : ∀ i, AdmissibleInput rel x y (S i) (input i))
    (ho : ∀ i, AdmissibleOutput rel y (T i) (pay i)) :
    ∑ i, input i ≤ ∑ i, pay i := by
  choose S' mixed hS hIn using hi
  choose T' hT hOut using ho
  simp_rw [hIn, hOut]
  exact move _ A S T S' T' mixed h hS hT

lemma MixedScoreBound.pay (move : MixedScoreBound rel x y) (h : MergeChainScore rel x y R r)
    (hp : AdmissibleOutput rel y R b) : r ≤ b := by
  obtain ⟨m, A, score, h0, rfl, rfl, hj⟩ := h
  choose S a b' hIn hSup hOut hScore using hj
  have hmerge : IsMergeChain A (Fin.cons (A 0) S)
      (Fin.cons (A (Fin.last m)) (fun i => A i.castSucc ⊓ S i)) :=
    ⟨rfl, rfl, fun i => by rw [Fin.cons_succ, Fin.cons_succ]; exact ⟨hSup _, rfl⟩⟩
  have ht := move.apply_scores hmerge (input := Fin.cons (score 0) a) (pay := Fin.cons b b') ?_ ?_
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at ht
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hScore i)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at he
    linarith only [he, ht, Fin.sum_univ_succ score, Fin.sum_univ_castSucc score]
  · intro i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => simpa only [Fin.cons_succ] using hIn j
  · intro i
    cases i using Fin.cases with
    | zero => exact hp
    | succ j => simpa only [Fin.cons_succ] using hOut j

end OAI.NumberTheory.Transcendence.PadicSchanuel.MergeBounds

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MergeBounds.Midpoint
section

/-!
# A midpoint estimate for chains of submodule joins

Construct a common midpoint that realizes successive joins and their meets. Polarization
of squared distances recovers the mixed length inequality from the comparison bound.
-/

noncomputable section
open OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Growth

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MergeBounds

open OAI.NumberTheory.Transcendence.Schanuel OAI.Analysis LimitState MatrixModels ModelComparison
open scoped Alphabet

section

variable [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {job : CalibrationProblem p}
variable {s : MeasurementStage job} {L : ℕ} {I : Type} [Fintype I]

lemma radixScale (s : MeasurementStage job) : CompatibleRadixScale s.batch.toScale s.band :=
  ⟨s.weight_tendsto, _, s.width_tendsto⟩

abbrev vol (U : Seat s L I) := volumeHt s.batch.toScale U.pull

/-! ## Squared-distance estimates -/

lemma sq_le_mass {y : Scene s I} (hy : y.Band 0 1) :
    ((anchor s.batch ((fun i ↦ ComplexDigits (s.band i) I))) 0).sq y ≤ (s.batch.mass ((fun i ↦ ComplexDigits (s.band i) I))) := by
  refine (sq_mono hy.lower hy.upper).trans_eq ?_
  rw [sq_anchor, map_zero, map_one]
  ring

section
variable [Fact L.Prime] [HasSubmoduleCharts]

lemma length_read_eq_mul (U : Seat s L I) (t : ℝ) :
    (U.read t).length = (algebraMap ℝ (RealGerm s.batch.U)) t * vol U :=
  (radixScale s).length_reading ..

lemma sq_read_eq_sq_mul (U : Seat s L I) (t : ℝ) :
    ((anchor s.batch ((fun i ↦ ComplexDigits (s.band i) I))) 0).sq (U.read t) = (algebraMap ℝ (RealGerm s.batch.U)) t ^ 2 * vol U := by
  rw [← (radixScale s).reading_zero U.pull, Seat.read, reading_eq, reading_eq,
    sq_relabel ((radixScale s).qiso_chart U.pull), sq_pack, sq_self, sq_anchor,
    (radixScale s).mass_hot, map_zero]
  unfold vol
  ring

/-- The squared distance to an expanding submodule reading has quadratic
term given by its volume and linear term given by its overlap with the scene.
The error is bounded by the mass of the unit band. -/
lemma sq_read_bounds {y : Scene s I} (hy : y.Band 0 1) (U : Seat s L I) {t : ℝ} (ht : 1 ≤ t) :
    (algebraMap ℝ (RealGerm s.batch.U)) t ^ 2 * vol U - 2 * (algebraMap ℝ (RealGerm s.batch.U)) t * (algebraMap ℝ (RealGerm s.batch.U)) (U.score y) ≤ y.sq (U.read t) ∧
    y.sq (U.read t) ≤ (algebraMap ℝ (RealGerm s.batch.U)) t ^ 2 * vol U - 2 * (algebraMap ℝ (RealGerm s.batch.U)) t * (algebraMap ℝ (RealGerm s.batch.U)) (U.score y) + (s.batch.mass ((fun i ↦ ComplexDigits (s.band i) I))) := by
  let z := y ⊓ U.read t
  have len : (algebraMap ℝ (RealGerm s.batch.U)) (U.score y) = z.length := by
    rw [Seat.score, (radixScale s).real_valAt, ← (radixScale s).reading_cap U.pull zero_le_one ht,
      inf_comm _ ((anchor s.batch ((fun i ↦ ComplexDigits (s.band i) I))) 1), ← inf_assoc, inf_eq_left.mpr hy.upper]
  have b : (U.read t).Band 0 t := (radixScale s).reading_band U.pull (zero_le_one.trans ht)
  have top : U.read t ≤ ((anchor s.batch ((fun i ↦ ComplexDigits (s.band i) I))) 0).shift t := by
    rw [shift_anchor, zero_add]
    exact b.upper
  have lo : (anchor s.batch ((fun i ↦ ComplexDigits (s.band i) I))) 0 ≤ z := le_inf hy.lower b.lower
  have hi : z ≤ U.read t := inf_le_right
  rw [len, sq_via_inf]
  constructor
  · have h := bracket_le_of_shift lo top
    rw [bracket, sq_self, sq_read_eq_sq_mul, D_of_le lo, length_anchor, map_zero] at h
    linear_combination 2 * h + sq_ge_zero z y + sq_ge_zero z ((anchor s.batch ((fun i ↦ ComplexDigits (s.band i) I))) 0)
  · have h := bracket_le_of_shift hi top
    rw [bracket, sq_comm _ ((anchor s.batch ((fun i ↦ ComplexDigits (s.band i) I))) 0), sq_read_eq_sq_mul, sq_comm z ((anchor s.batch ((fun i ↦ ComplexDigits (s.band i) I))) 0), sq_self,
      D_of_le hi, length_read_eq_mul] at h
    linear_combination 2 * h + (sq_via lo inf_le_left).trans (sq_le_mass hy)

/-- Lower bound the contribution of one slot to the four-point inequality. -/
lemma fourPointContribution_lower_bound {y z : Scene s I} (hy : y.Band 0 1) (hz : z.Band 0 1)
    {U V V' : Seat s L I} (v : vol V = vol V') {t : ℝ} (ht : 1 ≤ t) (f : ℝ) :
    4 * (algebraMap ℝ (RealGerm s.batch.U)) t ^ 2 * (vol V - vol U) + 4 * (algebraMap ℝ (RealGerm s.batch.U)) t * ((algebraMap ℝ (RealGerm s.batch.U)) (U.score z) - (algebraMap ℝ (RealGerm s.batch.U)) (V'.score y)) - 2 * (s.batch.mass ((fun i ↦ ComplexDigits (s.band i) I))) ≤
      2 * y.sq ((V'.read t).shift f) +
        2 * ((V.read t).shift f).sq ((anchor s.batch ((fun i ↦ ComplexDigits (s.band i) I))) (2*f)) -
        y.sq ((anchor s.batch ((fun i ↦ ComplexDigits (s.band i) I))) (2*f)) - z.sq (U.read (2*t)) := by
  have hU := (sq_read_bounds hz U (show 1 ≤ 2*t by linarith only [ht])).2
  rw [map_mul, map_ofNat] at hU
  rw [sq_comm y, sq_shift, sq_comm _ y, show (anchor s.batch ((fun i ↦ ComplexDigits (s.band i) I))) (2*f) = (((anchor s.batch ((fun i ↦ ComplexDigits (s.band i) I))) 0).shift f).shift f by
      rw [shift_anchor, shift_anchor, zero_add, two_mul],
    sq_shift_shift, sq_comm (V.read t), sq_shift, sq_read_eq_sq_mul,
    sq_comm y ((((anchor s.batch ((fun i ↦ ComplexDigits (s.band i) I))) 0).shift f).shift f), sq_shift, sq_shift,
    length_read_eq_mul, length_read_eq_mul, length_shift, length_anchor, map_zero, v]
  linear_combination hU + 2 * (sq_read_bounds hy V' ht).1 + sq_le_mass hy

end

/-! ## Simultaneous midpoint -/

lemma shift_read_eq_geo [Fact L.Prime] [HasSubmoduleCharts] (U : Seat s L I) (t f : ℝ) :
    (U.read t).shift f = geo (U.read (2*t)) ((anchor s.batch (fun i ↦ ComplexDigits (s.band i) I)) (2*f)) CAT.halfTime := by
  have h := (radixScale s).qiso_chart U.pull
  rw [Seat.read, reading_eq, Seat.read, reading_eq, ← relabel_anchor h,
    ← pack_anchor _ _ _ (2*f), ← relabel_geo h, ← relabel_shift h,
    shift_pack, shift_anchor, shift_anchor, geo_pack, geo_anchor, geo_anchor,
    show (CAT.halfTime : ℝ) = 1/2 by rfl]
  ring_nf

variable {m : ℕ}

def addFirstCoordinate (G : Type) [AddCommGroup G] : ((Fin (m+1)) → G) ≃+ ((Fin (m+1)) → G) where
  toFun v j := if j = 0 then v j else v j + v 0
  invFun v j := if j = 0 then v j else v j - v 0
  left_inv _ := by funext j; by_cases h : j = 0 <;> simp [h]
  right_inv _ := by funext j; by_cases h : j = 0 <;> simp [h]
  map_add' _ _ := by funext j; simp only [Pi.add_apply]; split <;> abel

def relabelForMerge (s : MeasurementStage job) (I : Type) (m : ℕ) : Pivot s I (m+1) :=
  fun _ ↦ (addFirstCoordinate _).toEquiv

omit [Fintype I] in
lemma quasiAdditiveEquiv_mergeRelabeling : s.batch.QuasiAdditiveEquiv (Pivot.pull (relabelForMerge s I m)) :=
  Scale.QuasiAdditiveEquiv.addEquiv (X := fun i ↦ (Fin (m+1)) → (fun i ↦ ComplexDigits (s.band i) I) i) (Y := fun i ↦ (Fin (m+1)) → (fun i ↦ ComplexDigits (s.band i) I) i) (fun _ ↦ addFirstCoordinate _)

omit [Fintype I] in
lemma mergeRelabeling_symm_apply (i) (v : (Fin (m+1)) → (fun i ↦ ComplexDigits (s.band i) I) i) (j : (Fin (m+1))) :
    ((Pivot.pull (relabelForMerge s I m)) i).symm v j = if j = 0 then v j else v j - v 0 := rfl

lemma relabel_packPi_same (x : Scene s I) :
    relabel (Pivot.pull (relabelForMerge s I m)) (packPi (fun _ ↦ x)) = packPi (fun _ ↦ x) := by
  refine relabel_eq_of_length quasiAdditiveEquiv_mergeRelabeling (Map.pi fun j ↦ ?_) le_rfl
  change Map (fun i (v : (Fin (m+1)) → (fun i ↦ ComplexDigits (s.band i) I) i) ↦ if j = 0 then v j else v j + v 0) _ _
  have ev := map_eval (fun _ : (Fin (m+1)) ↦ x)
  split
  · exact ev j
  · exact (ev j).add (ev 0)

/-!
Relabeling adds slot zero to each other slot. The second endpoint shifts the slots
by staggered amounts, so a single midpoint realizes all joins and meets in the chain.

To identify the midpoint, map each proposed output into the midpoint and compare total
lengths. The shifts allow map_accumulatorSlot_midpoint tail vectors to be differenced, isolating a single slot
that carries the constraints from the corresponding input and all earlier inputs.
-/

section
omit [StateSpace.Facts]

def accumulatorShift (t : ℝ) (j : (Fin (m+1))) : ℝ := (m - (j.val : ℝ)) * t
def outputShift (t : ℝ) : (Fin (m+1)) → ℝ := Fin.cons 0 (fun i ↦ accumulatorShift t i.castSucc)

lemma accumulatorShift_last (t : ℝ) : accumulatorShift t (Fin.last m) = 0 := by simp [accumulatorShift]
lemma accumulatorShift_step (t : ℝ) (i : Fin m) :
    accumulatorShift t i.castSucc = t + accumulatorShift t i.succ := by
  simp [accumulatorShift]
  ring

lemma antitone_accumulatorShift {t : ℝ} (ht : 0 ≤ t) : Antitone (accumulatorShift (m := m) t) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_right
    (sub_le_sub_left (Nat.cast_le.mpr h) _) ht

lemma accumulatorShift_nonneg {t : ℝ} (ht : 0 ≤ t) (j : (Fin (m+1))) : 0 ≤ accumulatorShift t j :=
  (accumulatorShift_last t).ge.trans (antitone_accumulatorShift ht (Fin.le_last _))

lemma outputShift_nonneg {t : ℝ} (ht : 0 ≤ t) (j : (Fin (m+1))) : 0 ≤ outputShift t j := by
  cases j using Fin.cases <;> simp [outputShift, accumulatorShift_nonneg ht]

lemma outputShift_le_accumulatorShift {t : ℝ} (ht : 0 ≤ t) {j k : (Fin (m+1))} (h : k = 0 ∨ j < k) :
    outputShift t k ≤ accumulatorShift t j := by
  cases k using Fin.cases with
  | zero => exact accumulatorShift_nonneg ht j
  | succ i =>
    have hj := h.resolve_left i.succ_ne_zero
    rw [outputShift, Fin.cons_succ]
    exact antitone_accumulatorShift ht (Nat.le_of_lt_succ hj)

lemma le_accumulator {α : Type} [Lattice α] {A S T : (Fin (m+1)) → α} (merge : IsMergeChain A S T)
    {j k : (Fin (m+1))} (h : k ≤ j) : S k ≤ A j := by
  have mono : Monotone A := Fin.monotone_iff_le_succ.mpr fun i ↦
    le_sup_left.trans_eq (merge.2.2 i).1
  refine le_trans ?_ (mono h)
  cases k using Fin.cases with
  | zero => exact merge.1.ge
  | succ i => exact le_sup_right.trans_eq (merge.2.2 i).1

end

abbrev mergeMidpoint (S : (Fin (m+1)) → Seat s L I) (t : ℝ) :=
  geo
    (relabel (Pivot.pull (relabelForMerge s I m)) (packPi fun j ↦ (S j).read (2*t)))
    (packPi fun j ↦ (anchor s.batch (fun i ↦ ComplexDigits (s.band i) I)) (2 * outputShift t j))
    CAT.halfTime

variable [Fact L.Prime] [HasSubmoduleCharts]

lemma map_inputSlot_midpoint (S : (Fin (m+1)) → Seat s L I) (t : ℝ) (j : (Fin (m+1))) (hj : j ≠ 0) :
    Map (fun _ ↦ Pi.single j) (((S j).read t).shift (outputShift t j)) (mergeMidpoint S t) := by
  rw [shift_read_eq_geo]
  apply Map.geo _ (map_single (fun j ↦ (anchor s.batch (fun i ↦ ComplexDigits (s.band i) I)) (2 * outputShift t j)) j)
  rw [map_to_relabel quasiAdditiveEquiv_mergeRelabeling]
  refine (map_single (fun j ↦ (S j).read (2*t)) j).congr (fun i v ↦ ?_)
  funext k
  simp [mergeRelabeling_symm_apply, hj.symm]

def tailEmbedding (j : (Fin (m+1))) (i) (v : (fun i ↦ ComplexDigits (s.band i) I) i) (k : (Fin (m+1))) :=
  if k = 0 ∨ j < k then v else 0

section
variable {A S T : Fin (m+1) → Seat s L I} (merge : IsMergeChain A S T) {t : ℝ} (ht : 0 ≤ t)
include merge ht

/-- Tail vectors track the accumulated join. After unpivoting,
they look only at the slots up to j (so the join covers them);
without unpivoting, they look only at the later slots and the
trunk (so their accumulatorShift covers the fees). -/
lemma map_accumulator_midpoint (j : (Fin (m+1))) :
    Map (tailEmbedding j) (((A j).read t).shift (accumulatorShift t j)) (mergeMidpoint S t) := by
  rw [shift_read_eq_geo]
  apply Map.geo
  · rw [map_to_relabel quasiAdditiveEquiv_mergeRelabeling, map_to_packPi]
    intro k
    have hk (h : k ≤ j) : Map (fun _ a ↦ a) ((A j).read (2*t)) ((S k).read (2*t)) :=
      map_of_le ((radixScale s).reading_mono (by positivity)
        (.of_forall fun _ ↦ le_accumulator merge h _))
    simp only [mergeRelabeling_symm_apply, tailEmbedding, true_or, ite_true]
    split
    · subst k
      simp only [true_or, ite_true]
      exact hk (Fin.zero_le _)
    split
    · simp
    · simp only [zero_sub]
      next hk' => exact (hk (le_of_not_gt (fun h ↦ hk' (.inr h)))).neg
  · refine Map.pi (fun k ↦ ?_)
    unfold tailEmbedding
    split
    · next h => exact map_of_le (anchor_mono (by gcongr; exact outputShift_le_accumulatorShift ht h))
    · exact Map.zero ..

/-- Differencing tails isolates a single slot. -/
lemma map_accumulatorSlot_midpoint (i : Fin m) :
    Map (fun _ ↦ Pi.single i.succ)
      (((A i.castSucc).read t).shift (outputShift t i.succ)) (mergeMidpoint S t) := by
  rw [outputShift, Fin.cons_succ]
  have band (j : (Fin (m+1))) := ((radixScale s).reading_band (A j).pull ht).shift (accumulatorShift t j)
  refine ((map_accumulator_midpoint merge ht i.castSucc).sub
    ((map_accumulator_midpoint merge ht i.succ).mono_left
      ((band i.succ).upper.trans (le_trans ?_ (band i.castSucc).lower)))).congr ?_
  · rw [accumulatorShift_step, zero_add]
  · intro n v
    funext j
    simp only [Pi.sub_apply, tailEmbedding, Pi.single_apply,
      show i.castSucc < j ↔ i.succ ≤ j from Iff.rfl]
    by_cases h : j = i.succ
    · simp [h]
    · simp only [le_iff_lt_or_eq, or_iff_left (Ne.symm h), sub_self, ite_eq_right h]

lemma map_outputSlot_midpoint (j : (Fin (m+1))) :
    Map (fun _ ↦ Pi.single j) (((T j).read t).shift (outputShift t j)) (mergeMidpoint S t) := by
  cases j using Fin.cases with
  | zero =>
    rw [← merge.2.1, outputShift, Fin.cons_zero, ← accumulatorShift_last (m := m) t]
    refine (map_accumulator_midpoint merge ht _).congr (fun n v ↦ ?_)
    funext j
    simp [tailEmbedding, Pi.single_apply, not_lt.mpr (Fin.le_last j)]
  | succ i =>
    have hr (U V : Seat s L I) : (U ⊓ V).read t = U.read t ⊓ V.read t :=
      (radixScale s).reading_inf U.pull V.pull ht
    rw [← (merge.2.2 i).2, hr, shift_inf]
    simpa only [inf_idem] using (map_accumulatorSlot_midpoint merge ht i).inf (map_inputSlot_midpoint S t _ i.succ_ne_zero)

omit ht [HasSubmoduleCharts] in
lemma sum_volume_outputs_eq : ∑ j, vol (T j) = ∑ j, vol (S j) := by
  have slot (i : Fin m) :
      vol (T i.succ) + vol (A i.succ) = vol (A i.castSucc) + vol (S i.succ) := by
    rw [← (merge.2.2 i).2, ← (merge.2.2 i).1]
    exact volumeHt_modular _ _ _
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ slot i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at eq
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ fun j ↦ vol (S j), ← merge.2.1, ← merge.1]
  linear_combination eq + Fin.sum_univ_succ (fun j ↦ vol (A j)) -
    Fin.sum_univ_castSucc (fun j ↦ vol (A j))

lemma packPi_outputs_eq_midpoint : packPi (fun j ↦ ((T j).read t).shift (outputShift t j)) = mergeMidpoint S t := by
  symm
  refine eq_of_length_le (le_packPi.mpr (map_outputSlot_midpoint merge ht)) (le_of_eq ?_)
  rw [mergeMidpoint, length_geo, length_relabel quasiAdditiveEquiv_mergeRelabeling]
  simp only [show (CAT.halfTime : ℝ) = 1/2 by rfl, map_div₀, map_one, length_packPi,
    length_shift, length_read_eq_mul, length_anchor, map_mul, map_ofNat,
    mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, sum_volume_outputs_eq merge]
  ring

end

/-! ## Applying the four-point inequality

The sum of four-point contributions is nonpositive. Each contribution has a quadratic
lower bound in the reading parameter. The quadratic terms cancel by conservation of
volume, so the bound for all large parameters controls the linear coefficient.
-/

variable {rel : Peer s L I} {x y : Scene s I}

omit [Fact L.Prime] [HasSubmoduleCharts] in
lemma sum_fourPointContributions_nonpos (bal : Balance rel x y)
    (P Q R : (Fin (m+1)) → Probe s L I) (mix : (Fin (m+1)) → Bool)
    (hP : ∀ j, mix j = false → (P j).matched rel)
    (hQ : ∀ j, (Q j).matched rel) (hR : ∀ j, (R j).matched rel)
    (mid : stack R = geo (relabel (Pivot.pull (relabelForMerge s I m)) (stack P)) (stack Q) CAT.halfTime) :
    ∑ j, (2 * y.sq (R j).baseScene +
      2 * (R j).arcScene.sq (Q j).arcScene - y.sq (Q j).baseScene -
      (if mix j then x.sq (P j).arcScene else y.sq (P j).baseScene)) ≤ 0 := by
  have h := bal _ _ quasiAdditiveEquiv_mergeRelabeling (relabel_packPi_same x) P Q R mix hP hQ hR mid
  have eq := sq_geo_right (relabel (Pivot.pull (relabelForMerge s I m)) (stack P)) (stack Q) CAT.halfTime
  rw [← mid, sq_packPi, show (CAT.halfTime : ℝ) = 1/2 by rfl, map_div₀, map_one, map_ofNat] at eq
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination 2 * h + 2 * eq

omit [Fact L.Prime] [HasSubmoduleCharts] in
lemma sum_le_of_quadratic_bound {a b : (Fin (m+1)) → ℝ} {v u : (Fin (m+1)) → RealGerm s.batch.U} (zero : ∑ j, v j = ∑ j, u j)
    (bound : ∀ t : ℝ, 1 ≤ t →
      ∑ j, (4 * (algebraMap ℝ (RealGerm s.batch.U)) t ^ 2 * (v j - u j) + 4 * (algebraMap ℝ (RealGerm s.batch.U)) t * ((algebraMap ℝ (RealGerm s.batch.U)) (a j) - (algebraMap ℝ (RealGerm s.batch.U)) (b j)) - 2 * (s.batch.mass (fun i ↦ ComplexDigits (s.band i) I))) ≤ 0) :
    ∑ j, a j ≤ ∑ j, b j := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, (s.batch.mass (fun i ↦ ComplexDigits (s.band i) I)) = (algebraMap ℝ (RealGerm s.batch.U)) d := (radixScale s).real_width I
  by_contra! gap
  obtain ⟨t, ht, big⟩ := exists_gt (max 1 ((∑ _j : (Fin (m+1)), 2 * d) /
    (4 * ((∑ j, a j) - (∑ j, b j))))) |>.imp fun _ ↦ max_lt_iff.mp
  apply (bound t ht.le).not_gt
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, zero, sub_self, mul_zero, zero_add,
    ← Finset.mul_sum, Finset.sum_sub_distrib, hd, sub_pos, mul_comm 4, mul_assoc]
  have lt := (div_lt_iff₀ (mul_pos (by norm_num) (sub_pos.mpr gap))).mp big
  simpa only [map_sum, map_mul, map_ofNat, map_sub] using algebraMap_strictMono (RealGerm s.batch.U) lt

lemma mixedScoreBound (bal : Balance rel x y) (hx : x.Band 0 1) (hy : y.Band 0 1)
    (vols : ∀ U V, rel U V → vol U = vol V) (bot : rel ⊥ ⊥) :
    MixedScoreBound rel x y := by
  intro k A S T S' T' mix merge hp hr
  refine sum_le_of_quadratic_bound (I := I) (sum_volume_outputs_eq merge) fun t ht ↦ ?_
  have ht0 := zero_le_one.trans ht
  have cold : (⊥ : Seat s L I).read 0 = (anchor s.batch (fun i ↦ ComplexDigits (s.band i) I)) 0 := (radixScale s).reading_zero _
  let P (j) : Probe s L I := ⟨S j, S' j, 2*t, 0, by positivity, le_rfl⟩
  let Q (j : Fin (k+1)) : Probe s L I :=
    ⟨⊥, ⊥, 0, 2 * outputShift t j, le_rfl, mul_nonneg (by norm_num) (outputShift_nonneg ht0 _)⟩
  let R (j) : Probe s L I := ⟨T j, T' j, t, outputShift t j, ht0, outputShift_nonneg ht0 _⟩
  refine le_trans (Finset.sum_le_sum ?_) (sum_fourPointContributions_nonpos bal P Q R mix hp (fun _ ↦ bot) hr ?_)
  · intro j _
    simp only [P, Q, R, Probe.arcScene, Probe.baseScene, cold, shift_anchor, zero_add, shift_zero]
    split
    · exact fourPointContribution_lower_bound hy hx (vols _ _ (hr j)) ht _
    · next h =>
        rw [vols _ _ (hp j (Bool.eq_false_iff.mpr h))]
        exact fourPointContribution_lower_bound hy hy (vols _ _ (hr j)) ht _
  · simp only [P, Q, R, stack, Probe.arcScene, cold, shift_anchor, zero_add, shift_zero]
    exact packPi_outputs_eq_midpoint merge ht0

end

/-- Construct the mixed score bound using one midpoint for the merge chain. -/
theorem MergeBoundFromBalance.of_submoduleCharts [MatrixModels.HasSubmoduleCharts] : MergeBoundFromBalance := by
  unfold MergeBoundFromBalance
  intros
  exact mixedScoreBound ‹_› ‹_› ‹_› ‹_› ‹_›

end OAI.NumberTheory.Transcendence.PadicSchanuel.MergeBounds

end
end
