import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part042Height
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part057Measurement
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.Rank
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part016CalibrationGrid
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part025JetSpecialization
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part028CalibratedStageProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part042MeasurementScales
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part053LatticeConstraints
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part084MeasurementComparison

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.LayerRanks
section

/-!
# Rank bounds for individual filtration layers

Each filtered test has upper or lower bounds on submatrix ranks over the
relevant residue fields. These estimates bound the lengths of restricted
filtrations through the rank contributions of the individual layers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open PolyAction OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

namespace RankBounds

/-- Rank on the rows with grade higher than `k`. -/
def rankAboveDegree {I J F : Type*} [Field F] [Fintype J]
    (deg : I → ℕ) (k : ℕ) (A : Matrix I J F) : ℕ :=
  (A.submatrix (Subtype.val : {i // k < deg i} → I) id).rank

/-- Three evaluations: active and dormant to get lower bounds on
length; for upper bounds we get to drop the dormant charges and
need only an active test on an intermediate field. -/
inductive Slot
| flare
| fog
| window
deriving DecidableEq

def Slot.lower : Slot → Bool
  | .flare | .fog => true
  | .window => false

def Slot.active : Slot → Bool
  | .flare | .window => true
  | .fog => false

end RankBounds

namespace FilteredTestSystem

open RankBounds

/-- Want a *lower* bound on length: thus an *upper* bound on rank. -/
def Test.lower : Test → Bool
  | .PI | .VB | .XTVout | .G | .VQ | .PcTN => true
  | .Pc | .XTV | .I | .V | .B | .Top => false

variable (r : FilteredTestSystem)

/-- Here `i` (`< R`) corresponds to jet order (inclusive).
`C` for coordinates in the flag basis. -/
def rank {F : Type*} [Field F] (t : Test) (i : ℕ) (C : Matrix r.Wire r.Wire F) : ℕ :=
  rankAboveDegree r.shape.grade (r.R - 1 - i) (C * r.mat t F)

/-- Count polynomial wires high enough to trigger a charge. -/
def pinCount (k : ℕ) : ℝ :=
  Fintype.card {j : r.shape.Pin // k < r.shape.grade (r.pin j)}

/-- ... the constant wire. -/
def constCount (k : ℕ) : ℝ :=
  if k < r.d then 1 else 0

/-- ... and outputs. -/
def outCount (k : ℕ) : ℝ :=
  Fintype.card {j : r.shape.Out // k < r.shape.grade (.inl j)}

/-- Rank targets. Think:
* p, c, o: intrinsic row charges;
* x, t: widths (number of possible jets, in the sense of dimension);
* ε: how much X width could be missing under ideal generation by
  equations.
`Pc` on its own has a target of a full active charge at every
layer, whether c is 0 or 1. -/
def bound (active : Bool) (test : Test) (i : ℕ) : ℝ :=
  let k := r.R - 1 - i
  let p := r.pinCount k
  let c := r.constCount k
  let o := r.outCount k
  let a : ℝ := if active then 1 else 0
  let x : ℝ := Fintype.card (Mon (Fin r.n ⊕ Fin r.n) i)
  let t := (i : ℝ) + 1
  let ε : ℝ := Fintype.card (Mon (Fin (r.h - 1)) i)
  match test with
  | .PI => p + a * x
  | .I => a * (x - ε)
  | .VB | .V | .B | .VQ => a * t
  | .Pc => a
  | .PcTN => c + a * t
  | .XTV => a * (x + 2 * t - 1)
  | .XTVout => o
  | .G => p + a * (x + t - 1)
  | .Top => p + o

/-- The cell bounds needed on one matrix. -/
def TraceRankBounds {F : Type*} [Field F] (arc : Bool) (slot : Slot) (C : Matrix r.Wire r.Wire F) :
    Prop :=
  ∀ t : Test, t ≠ .Top → t.arc = arc → t.lower = slot.lower → ∀ i < r.R,
    if t.lower then (r.rank t i C : ℝ) ≤ r.bound slot.active t i
    else r.bound slot.active t i ≤ (r.rank t i C : ℝ)

/-- All the cells, for a pair of frames of reference (`false`:
common, `true`: arc). The length interface will have growth
conditions ensuring the entries reduce meaningfully.
`Top` doesn't need to be tested. -/
def ResidueTraceRankBounds {ι : Type*} {u : Ultrafilter ι} (K S : LogScale u)
    (C : Bool → Matrix r.Wire r.Wire (UltraGerm u ℂ)) : Prop :=
  ∀ arc, r.TraceRankBounds arc .flare ((C arc).map (LocalJets.moderatePlace K).eval) ∧
    r.TraceRankBounds arc .fog ((C arc).map (LocalJets.subexponentialPlace S).eval) ∧
    (arc = false → r.TraceRankBounds arc .window ((C arc).map (LocalJets.moderatePlace S).eval))

end FilteredTestSystem

namespace RankBounds

/-- Numerical condition making the targets sharp enough.

The polynomial space has dimension `q`. Per dimension we can
afford an O(d) loss; the cell charge comparison will gain a
positive multiple of R. There's also a Hilbert-function cost, at
most `R^h` *total*, hence bounded per dimension if we hold R/d
fixed. `η` is the thermal activity floor. -/
def DegreesSeparated (η : ℝ) (n d R : ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → h ≤ n →
    let q : ℝ := Fintype.card (Mon (Fin h) d)
    q * 12 * d + (R : ℝ) ^ h < q * η * R

/-- The two degrees can be chosen once we have a positive floor. -/
def ExistsSeparatedDegrees : Prop :=
  ∀ {η : ℝ}, 0 < η → ∀ n : ℕ, ∃ d R, 0 < d ∧ d < R ∧ DegreesSeparated η n d R

end RankBounds

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.TestMeasurements
section

/-!
# Measurements of filtered tests

Evaluate each of the filtered tests with the archimedean flag measurement.
The test determines whether to use the common or arc specialization.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.NumberTheory.Transcendence.Schanuel

variable {p n : ℕ} [Fact p.Prime]

abbrev Packet.filteredTests {I : Type} {c : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]}
    {tc : ℂ} {L : ℕ} (P : Packet c z t tc L)
    (w d R : ℕ) (hd : 0 < d) (hdR : d < R) : FilteredTestSystem :=
  ⟨n, P.h, w, d, R, P.sel, hd, hdR⟩

def FilteredTestSystem.measurements [StateSpace.Facts] {j : CalibrationProblem p} (r : FilteredTestSystem) (s : MeasurementStage j) (L : ℕ)
    (profs : Bool → MovingFlags.Profile s.f.V r.Wire) (t : FilteredTestSystem.Test) : ℝ :=
  MatrixModels.valAt (L := L) (s.m.x (profs t.arc)) (fun _ => r.seat t _)

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.FilteredRowReduction
section

/-!
# Row bases for restricted filtrations

A greedy basis over the residue field identifies the rows needed to realize
each layer rank. Triangularization over the complex ultraproduct and lifted
basis choices give lower and upper frames for restricting the filtration.
The construction uses the greedy bases from the curve periods development.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds
open Matrix

/-- Number of slots of grade above k. -/
def countAboveDegree {I : Type} [Fintype I] (d : I → ℕ) (k : ℕ) : ℕ :=
  Fintype.card {i // k < d i}

section Select

variable {F I J : Type} [Field F]

/-- Row selector: in each layer, the high enough selected rows span
all high enough rows. -/
structure Selection (d : I → ℕ) (A : Matrix I J F) (pick : J → I) : Prop where
  indep : LinearIndependent F (A.row ∘ pick)
  spans {k : ℕ} {i : I} (hi : k < d i) :
    A.row i ∈ Submodule.span F (Set.range
      (fun j : {j // k < d (pick j)} => A.row (pick j.val)))

variable [Fintype I] [Fintype J]

/-- Existence for split matrices. A few lines adapted from
CurvePeriods.Geometry.Greedy (spans_ofMatrix_iff) and Local (here
using the smaller imports). -/
lemma exists_selection [DecidableEq J] (d : I → ℕ) {A : Matrix I J F}
    {Q : Matrix J I F} (hs : Q * A = 1) :
    ∃ pick, Selection d A pick := by
  let e := ((Pi.basisFun F J).constr (M' := F) F).toLinearMap
  let T := CurvePeriods.Tests.ofMatrix F A (fun i => d i)
  have rows : Submodule.span F (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_row, Module.finrank_fintype_fun_eq_card]
    refine le_antisymm (rank_le_card_width A) ?_
    simpa only [hs, rank_one] using rank_mul_le_right Q A
  have span : T.Spans := by
    change Submodule.span F (Set.range (e ∘ A.row)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, rows, Submodule.map_top]
    exact LinearEquiv.range _
  obtain ⟨pick, hp⟩ := span.exists_optimal' (J := J) (Module.finrank_fintype_fun_eq_card F).symm
  refine ⟨pick, LinearIndependent.of_comp e hp.isBasis.2, ?_⟩
  intro k i hi
  let S := Submodule.span F (Set.range
    (fun j : {j // k < d (pick j)} => A.row (pick j.val)))
  have bound : (T.sub pick).flag (T.wt i) ≤ S.map e := by
    refine CurvePeriods.Tests.flag_le_iff.mpr fun j hj => ?_
    change (d i : ℝ) ≤ d (pick j) at hj
    apply Submodule.mem_map_of_mem
    exact Submodule.subset_span ⟨⟨j, hi.trans_le (Nat.cast_le.mp hj)⟩, rfl⟩
  obtain ⟨v, hv, eq⟩ := bound (hp.pulls i)
  change e v = e (A.row i) at eq
  have : v = A.row i := LinearEquiv.injective _ eq
  exact this ▸ hv

namespace Selection

variable {d : I → ℕ} {A : Matrix I J F} {pick : J → I} (h : Selection d A pick)
include h

omit [Fintype I] in
lemma unit_det [DecidableEq J] : IsUnit (A.submatrix pick id).det :=
  (isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp h.indep)

/-- Read off every layer rank. -/
lemma count (k : ℕ) : countAboveDegree (d ∘ pick) k = rankAboveDegree d k A := by
  let N := A.submatrix (Subtype.val : {i // k < d i} → I) id
  let v := fun j : {j // k < d (pick j)} => A.row (pick j.val)
  have eq : Submodule.span F (Set.range v) = Submodule.span F (Set.range N.row) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact ⟨⟨pick j, hj⟩, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      exact h.spans hi
  have hv : LinearIndependent F v := h.indep.comp _ Subtype.val_injective
  change _ = N.rank
  rw [rank_eq_finrank_span_row, ← eq]
  exact (finrank_span_eq_card hv).symm

omit [Fintype I] in
/-- Vanishing on selected high rows implies the same on all high rows. -/
lemma vanish {U : Matrix J J F} {k : ℕ} {j : J}
    (hzero : ∀ i : J, k < d (pick i) → (A * U) (pick i) j = 0)
    {i : I} (hi : k < d i) : (A * U) i j = 0 := by
  change A.row i ∈ LinearMap.ker ((LinearMap.proj j).comp U.vecMulLinear)
  refine SetLike.le_def.mp (Submodule.span_le.mpr ?_) (h.spans hi)
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  exact hzero t ht

end Selection

end Select

/-! ## Triangularization -/

variable {I : Type} [Fintype I]

open InnerProductSpace in
private lemma orth (d : I → ℕ) (v : I → EuclideanSpace ℂ I) :
    ∃ b : I → EuclideanSpace ℂ I, Orthonormal ℂ b ∧
      ∀ i j, d j < d i → inner ℂ (b j) (v i) = 0 := by
  let e := Fintype.equivFin I
  let key := fun i => toLex (OrderDual.toDual (d i), e i)
  let := LinearOrder.lift' key (fun _ _ h => e.injective (congrArg (Prod.snd ∘ ofLex) h))
  let := LocallyFiniteOrderBot.ofIic I (fun i => {j | j ≤ i}) (by simp)
  have h : Module.finrank ℂ (EuclideanSpace ℂ I) = Fintype.card I := by simp
  let b := gramSchmidtOrthonormalBasis h v
  refine ⟨b, b.orthonormal, fun i j hij => ?_⟩
  apply gramSchmidtOrthonormalBasis_inv_triangular
  change key i < key j
  exact Prod.Lex.lt_iff.mpr (.inl hij)

variable [DecidableEq I]

private lemma qr_complex (d : I → ℕ) (A : Matrix I I ℂ) :
    ∃ Q : GL I ℂ, (∀ i j, ‖Q.val i j‖ ≤ 1) ∧ (∀ i j, ‖Q⁻¹.val i j‖ ≤ 1) ∧
      ∀ i j, d j < d i → (A * Q.val) i j = 0 := by
  obtain ⟨b, unit, ortho⟩ := orth d (fun i => WithLp.toLp 2 (A i))
  let Q : Matrix I I ℂ := of fun i j => star (b j i)
  let P : Matrix I I ℂ := of fun j i => b j i
  have hinv : P * Q = 1 := by
    ext i j
    simp only [Matrix.mul_apply, P, Q, Matrix.of_apply, Matrix.one_apply]
    simpa [PiLp.inner_apply, eq_comm] using (orthonormal_iff_ite.mp unit j i)
  have bd (j i : I) : ‖b j i‖ ≤ 1 :=
    (PiLp.norm_apply_le ..).trans_eq (unit.1 _)
  refine ⟨⟨Q, P, mul_eq_one_comm.mp hinv, hinv⟩, ?_, bd, ?_⟩
  · exact fun i j => (norm_star (b j i)).trans_le (bd j i)
  · intro i j hij
    change (A * Q) i j = 0
    simpa [PiLp.inner_apply, Matrix.mul_apply, Q] using ortho i j hij

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable {ι : Type} {u : Ultrafilter ι}

/-- Make a square matrix of rows triangular by right multiplication
by an invertible matrix. It and its inverse have very good bounds. -/
lemma qr (r : LogScale u) (d : I → ℕ) (A : Matrix I I (UltraGerm u ℂ)) :
    ∃ Q : GL I (UltraGerm u ℂ), r.Guard .sub Q ∧ ∀ i j, d j < d i → (A * Q.val) i j = 0 := by
  obtain ⟨A, rfl⟩ := matrixGerm_surjective u A
  choose Q h h' t using fun x => qr_complex d (A x)
  refine ⟨linearGerm u Q, ⟨?_, ?_⟩, ?_⟩
  · rw [linearGerm_val]
    intro i j
    rw [matrixGerm_apply]
    exact r.sub_of_bounded 1 (.of_forall fun x => h x i j)
  · rw [← linearGerm_inv, linearGerm_val]
    intro i j
    rw [matrixGerm_apply]
    exact r.sub_of_bounded 1 (.of_forall fun x => h' x i j)
  · intro i j hij
    rw [linearGerm_val, ← matrixGerm_mul, matrixGerm_apply]
    exact Filter.Germ.coe_eq.mpr (.of_forall fun x => t x i j hij)

/-- A version keeping especially good control in weight-scaled
coordinates. -/
lemma qr_dial {K : LogScale u} (a : WeightScale K) (w d : I → ℕ)
    (A : Matrix I I (UltraGerm u ℂ)) :
    ∃ Q : GL I (UltraGerm u ℂ), K.log.Guard .sub (a.dress w Q) ∧
      ∀ i j, d j < d i → (A * Q.val) i j = 0 := by
  let D := a.D w
  obtain ⟨Q, h, hz⟩ := qr K.log d (A * D.val)
  refine ⟨D * Q * D⁻¹, ?_, ?_⟩
  · simpa [WeightScale.dress, D, mul_assoc] using h
  · intro i j hij
    change (A * (D.val * Q.val * D⁻¹.val)) i j = 0
    simp only [← Matrix.mul_assoc]
    have : D⁻¹.val = diagonal (fun j => a.base⁻¹.val ^ w j) := by
      simp only [D, WeightScale.D, ← map_inv, beam_val]
    rw [this, Matrix.mul_diagonal, hz i j hij, zero_mul]

/-! ## Recovering frames on restriction

Take the coordinate rows of an ambient frame, pulled back via an
integer matrix M. Given growth bounds we can make selections of
these rows, based on reduction through different places. Recover
frames realizing these degrees on the source space. Two flavors:

* An approximate arrow into the ambient; source basis may be made
  especially well controlled in weight-scaled coordinates.
* A strict injection with good bounds at the middle scale S. For
  this one, we *weaken* the ambient filtration, forgetting rows
  we didn't select.
-/

open RZ OAI.NumberTheory.Transcendence.Schanuel.Specialization LocalJets

variable {J : Type} [Fintype J] [DecidableEq J] {F : Type} [Field F]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Notation for casting a fixed integer matrix. -/
abbrev intMatrixCast (B : Type*) [Ring B] (M : Matrix I J ℤ) : Matrix I J B :=
  M.map (Int.castRingHom B)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma maps_intMatrixCast (p : Place (UltraGerm u ℂ) F) (M : Matrix I J ℤ) :
    MapsMat p (intMatrixCast _ M) (intMatrixCast _ M) :=
  fun _ _ => maps_intCast ..

omit [DecidableEq I] [Fintype J] in
lemma intMatrixCast_mul_eq_one (B : Type*) [Ring B] {M : Matrix I J ℤ} {L : Matrix J I ℤ}
    (hs : L * M = 1) :
    intMatrixCast B L * intMatrixCast B M = 1 := by
  unfold intMatrixCast
  rw [← Matrix.map_mul, hs, Matrix.map_one _ (map_zero _) (map_one _)]

variable (p : Place (UltraGerm u ℂ) F) {M : Matrix I J ℤ} {L : Matrix J I ℤ}
variable (A : Frame I (UltraGerm u ℂ))

/-- Restrict via M, reduce, then count the ranks per layer. -/
def scores (M : Matrix I J ℤ) (k : ℕ) : ℕ :=
  rankAboveDegree A.degree k (A.coor.map p.eval * intMatrixCast F M)

/-- Recover the layer scores in a new frame. -/
structure RealizesLayerRanks (M : Matrix I J ℤ) (B : Frame J (UltraGerm u ℂ)) : Prop where
  inherits : ∀ j, B.degree j ∈ Set.range A.degree
  counts : ∀ k, countAboveDegree B.degree k = scores p A M k

private lemma select_frame (hs : L * M = 1)
    (hm : ∀ i j, A.mat i j ∈ p.dom) (hc : ∀ i j, A.coor i j ∈ p.dom) :
    ∃ pick, Selection A.degree (A.coor.map p.eval * intMatrixCast F M) pick := by
  have h := (MapsMat.eval hm).mul (MapsMat.eval hc)
  rw [A.mat_mul_coor] at h
  apply exists_selection (Q := intMatrixCast F L * A.mat.map p.eval)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A.mat.map _),
    h.unique MapsMat.one, Matrix.one_mul, intMatrixCast_mul_eq_one F hs]

/-- Build a source frame by QR on actual selected rows, yielding
triangularity there. Upon reduction, this propagates enough zeros to
all rows. -/
lemma lower_frame {K : LogScale u} (a : WeightScale K) (w : J → ℕ) (hs : L * M = 1)
    (hd : ∀ x, K.log.Mild x → x ∈ p.dom)
    (hm : ∀ i j, A.mat i j ∈ p.dom) (hc : ∀ i j, A.coor i j ∈ p.dom) :
    ∃ B, RealizesLayerRanks p A M B ∧ K.log.Guard .sub (a.dress w B.basis) ∧
      ∀ i j, B.degree j < A.degree i → p.Maps (B.Twist A (intMatrixCast _ M) i j) 0 := by
  obtain ⟨pick, sel⟩ := select_frame p A hs hm hc
  obtain ⟨Q, hQ, tri⟩ := qr_dial a w (A.degree ∘ pick)
    ((A.coor * intMatrixCast _ M).submatrix pick id)
  refine ⟨⟨_, Q⟩, ⟨?_, sel.count⟩, hQ, ?_⟩
  · exact fun j => ⟨pick j, rfl⟩
  · intro i j hij
    change A.degree (pick j) < _ at hij
    have dom (i j) := hd _ ((a.mild_of_dress w hQ).val i j)
    have rel := ((MapsMat.eval hc).mul (maps_intMatrixCast p M)).mul (MapsMat.eval dom)
    have hz := sel.vanish (U := Q.val.map p.eval) (j := j) (k := A.degree (pick j)) (fun t ht => by
      have e : (A.coor * intMatrixCast (UltraGerm u ℂ) M * Q.val) (pick t) j = 0 := tri t j ht
      exact (rel (pick t) j).unique (by rw [e]; exact p.zero)) hij
    rw [← hz]
    exact rel i j

/-- Regrade, keeping the basis. -/
abbrev regrade (d : I → ℕ) : Frame I (UltraGerm u ℂ) := ⟨d, A.basis⟩

lemma arrow_regrade {d : I → ℕ} (h : ∀ i, d i ≤ A.degree i) :
    A.Arrow (regrade A d) 1 := by
  change PreservesFlag A.degree d (A.Twist A 1)
  rw [Frame.twist_one]
  intro i j hij
  rw [Matrix.one_apply_ne]
  rintro rfl
  have := h i
  dsimp at hij
  omega

private lemma picked_arrow (pick : J → I) (B : Frame J (UltraGerm u ℂ))
    (hb : B.degree = A.degree ∘ pick)
    (hc : B.coor = (A.coor * intMatrixCast (UltraGerm u ℂ) M).submatrix pick id) :
    let P := B.mat * A.coor.submatrix pick id
    ∃ d, (∀ i, d i ≤ A.degree i) ∧
      B.Arrow (regrade A d) (intMatrixCast _ M) ∧
      P * intMatrixCast (UltraGerm u ℂ) M = 1 ∧ (regrade A d).Arrow B P := by
  classical
  intro P
  let d := fun i => if i ∈ Set.range pick then A.degree i else 0
  have h (j) : d (pick j) = B.degree j := by
    rw [hb]
    exact ite_eq_left ⟨j, rfl⟩
  refine ⟨d, fun i => by dsimp [d]; split <;> omega, ?_, ?_, ?_⟩
  · change PreservesFlag B.degree d (B.Twist A (intMatrixCast _ M))
    intro i j hij
    dsimp at hij
    by_cases hi : i ∈ Set.range pick
    · obtain ⟨t, rfl⟩ := hi
      rw [h] at hij
      have htwist : (B.Twist A (intMatrixCast _ M)).submatrix pick id = 1 := by
        rw [← B.coor_mul_mat, hc]
        rfl
      change (B.Twist A (intMatrixCast _ M)).submatrix pick id t j = 0
      rw [htwist, Matrix.one_apply_ne]
      rintro rfl; omega
    · have : d i = 0 := ite_eq_right hi
      omega
  · unfold P
    rw [Matrix.mul_assoc, ← B.mat_mul_coor, hc]
    rfl
  · change PreservesFlag d B.degree (A.Twist B P)
    unfold P
    rw [Frame.Twist, ← Matrix.mul_assoc, Frame.coor_mul_mat, Matrix.one_mul]
    change PreservesFlag d B.degree ((A.coor * A.mat).submatrix pick id)
    rw [Frame.coor_mul_mat]
    intro j i hij
    rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne]
    rintro rfl
    dsimp at hij
    rw [h] at hij
    omega

/-- Use the selected rows themselves as new coordinates; they are
well-conditioned because they remain independent through reduction.
In the ambient frame drop all non-selected degrees to zero to get a
strict arrow and splitting. -/
lemma upper_frame {S : LogScale u} (h : S.Guard .mild A.basis) (hs : L * M = 1) :
    ∃ B, RealizesLayerRanks (moderatePlace S) A M B ∧ S.Guard .mild B.basis ∧
      ∃ d, (∀ i, d i ≤ A.degree i) ∧
        B.Arrow (regrade A d) (intMatrixCast _ M) ∧
        ∃ P : Matrix J I (UltraGerm u ℂ),
          P * intMatrixCast (UltraGerm u ℂ) M = 1 ∧ S.All .mild P ∧ (regrade A d).Arrow B P := by
  obtain ⟨pick, sel⟩ := select_frame (moderatePlace S) A hs
    (fun i j => (mem_moderatePlace S).mpr (h.val i j)) (fun i j => (mem_moderatePlace S).mpr (h.rev i j))
  let C := (A.coor * intMatrixCast (UltraGerm u ℂ) M).submatrix pick id
  have rel : MapsMat (moderatePlace S) C _ :=
    ((MapsMat.of_mild S h.rev).mul (maps_intMatrixCast _ M)).submatrix pick id
  have hu := rel.isUnit_det sel.unit_det
  let B : Frame J (UltraGerm u ℂ) :=
    ⟨A.degree ∘ pick, ⟨C⁻¹, C, nonsing_inv_mul _ hu, mul_nonsing_inv _ hu⟩⟩
  have g : S.Guard .mild B.basis := ⟨(rel.inv sel.unit_det).all_mild, rel.all_mild⟩
  obtain ⟨d, hd, ha, hs, hr⟩ := picked_arrow (M := M) A pick B rfl rfl
  refine ⟨B, ⟨fun j => ⟨pick j, rfl⟩, sel.count⟩, g, d, hd, ha, _, hs, ?_, hr⟩
  exact g.val.mul (fun i j => h.rev (pick i) j)

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.Obstruction
section

/-!
# The archimedean rank obstruction

Residue rank bounds give a lower bound on a linear combination of the test
measurements. With sufficiently separated degrees this bound is positive,
contradicting the feasibility inequality obtained from the comparison with
the p-adic place.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Matrix

/-- At spaced degrees, the cell bounds rule out feasibility. -/
def Obstruction : Prop :=
  ∀ [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
    (r : FilteredTestSystem) (s : MeasurementStage j) (L : ℕ) [Fact L.Prime],
    0 < r.h → r.h ≤ r.n → DegreesSeparated j.d.clock.activity r.n r.d r.R →
    ∀ (E : ℕ) (B : Bool → GL r.Wire (UltraGerm s.f.V ℂ)),
      let X := fun arc => r.shape.lens E (B arc)
      E + 10 * r.R ≤ s.N →
      (∀ arc, (X arc).ScaledTame s.K.tall s.S s.N) →
      r.ResidueTraceRankBounds s.K s.S (fun arc => (X arc).act.coor) →
      ¬ r.Feasible (r.measurements s L X)

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds

end
end
end
