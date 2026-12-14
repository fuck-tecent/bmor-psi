import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part091MarkingBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part097RecordBounds
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part101Comparison
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part028CalibratedStageProof

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Recording
section

/-!
# Recordings of limit states

A limit state admits a recording when a representing family in a bounded band gives,
after recentering and readout, vanishing metric distance to the recorded family.
We compare these recordings by distance and show how they behave under relabeling
and products.

The construction follows the asymptotic image comparison in `Schanuel.PathProfiles`
and the correspondence in `Schanuel.Calibration`.
-/

noncomputable section

open OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Growth

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.NumberTheory.Transcendence.Schanuel Filter
open OAI.NumberTheory.Transcendence.Schanuel.Calibration OAI.Analysis Presentation Circuit
open scoped Alphabet Topology

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p}

abbrev MeasurementStage.wordsBase (s : MeasurementStage j) (I : Type) (n : ℕ) := ComplexDigits (s.bits n) I

namespace MeasurementData

variable {s : MeasurementStage j} (b : MeasurementData s)

/-- Refined-index family. -/
abbrev Strip (X : OAI.NumberTheory.Transcendence.Schanuel.Calibration.Rack) :=
  ∀ i, StateLimit (b.engine i) (X.post j.plan (s.f.n i))

/-- As a phase-independent family. -/
abbrev still (X : OAI.NumberTheory.Transcendence.Schanuel.Calibration.Rack) (y : b.Strip X) : Pairing.Family s.f b.E X :=
  fun i _ _ => y i

variable [Recenter.Laws]
variable (X Y : ℕ → Type)
variable [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
variable [∀ n, Alphabet (Y n)] [∀ n, AddCommGroup (Y n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
variable [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)]

/-- Recentered recording on a concrete band register. -/
def disk (i : s.f.I) (r : s.A i (X (s.f.n i))) :
    StateLimit (b.engine i) ((bandRack X).post j.plan (s.f.n i)) :=
  run (j.plan.readout X _) ((b.T i).record r)

def RecordsWithin (U : ℝ) (x : LimitState s.batch (fun i => X (s.f.n i)))
    (y : b.Strip (bandRack X)) : Prop :=
  ∃ r : StateFamily s.batch (fun i => X (s.f.n i)), StateFamily.Caps 0 U r ∧ r.Represents x ∧
    Tendsto (fun i => dist (y i) (b.disk X i (r i))) s.f.V (𝓝 0)

abbrev Records := b.RecordsWithin X 1

/-- Use on the unit band. -/
def AllRecordingsAdmissible (x : LimitState s.batch (fun i => X (s.f.n i))) : Prop :=
  ∀ ⦃y⦄, b.Records X x y → b.H.admissiblePair _ (b.still _ y)

variable {x x' : LimitState s.batch (fun i => X (s.f.n i))}
variable {y y' : b.Strip (bandRack X)}
variable {U U' : ℝ}

lemma recordsWithin_of_disk {r : StateFamily s.batch (fun i => X (s.f.n i))}
    (c : StateFamily.Caps 0 U r) (h : r.Represents x) :
    b.RecordsWithin X U x (fun i => b.disk X i (r i)) :=
  ⟨_, c, h, tendsto_const_nhds.congr fun _ => (dist_self _).symm⟩

lemma records_of_disk {r : StateFamily s.batch (fun i => X (s.f.n i))}
    (c : StateFamily.Caps 0 1 r) (h : r.Represents x) :
    b.Records X x (fun i => b.disk X i (r i)) :=
  b.recordsWithin_of_disk X c h

lemma disk_dist_sq {i} {a a' : s.A i (X (s.f.n i))} {u : ℝ}
    (c : StateSpace.Caps 0 u a) (c' : StateSpace.Caps 0 u a') :
    dist (b.disk X i a) (b.disk X i a') ^ 2 = s.batch.weight i * dist a a' ^ 2 := by
  rw [disk, disk, dist_run]
  exact (b.T i).dist_record_sq c c'

lemma disk_cold (i) :
    b.disk X i ((s.A i).anchor _ 0) = StateLimit.cold _ _ := by
  rw [disk, (b.T i).record_anchor _ le_rfl, Pattern.ghz, mul_zero, ThermalSystem.ghz_zero]
  exact StateLimit.run_cold ..

lemma exists_recordsWithin (h : x.Band 0 U) : ∃ y, b.RecordsWithin X U x y := by
  obtain ⟨r,h,c⟩ := h.exists_rep
  exact ⟨_, b.recordsWithin_of_disk X c h⟩

lemma exists_records (h : x.Band 0 1) : ∃ y, b.Records X x y :=
  b.exists_recordsWithin X h

variable {b X}

lemma RecordsWithin.band (h : b.RecordsWithin X U x y) : x.Band 0 U := by
  obtain ⟨r,c,h,_⟩ := h
  exact h.band c

lemma RecordsWithin.congr (h : b.RecordsWithin X U x y)
    (d : Tendsto (fun i => dist (y i) (y' i)) s.f.V (𝓝 0)) :
    b.RecordsWithin X U x y' := by
  obtain ⟨r,c,h,hr⟩ := h
  refine ⟨r,c,h,?_⟩
  have t := d.add hr
  rw [add_zero] at t
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => dist_triangle_left _ _ (y i)) t

lemma RecordsWithin.mono (h : b.RecordsWithin X U x y) (hu : U ≤ U') : b.RecordsWithin X U' x y := by
  obtain ⟨r,c,h,t⟩ := h
  exact ⟨r,c.enlarge le_rfl hu,h,t⟩

lemma RecordsWithin.tendsto (h : b.RecordsWithin X U x y) (h' : b.RecordsWithin X U' x' y')
    {a : ℝ} (ha : x.sq x' = algebraMap ℝ _ a) :
    Tendsto (fun i => dist (y i) (y' i)) s.f.V (𝓝 √a) := by
  obtain ⟨r,c,h,tr⟩ := h.mono (le_max_left U U')
  obtain ⟨r',c',h',tr'⟩ := h'.mono (le_max_right U U')
  have g := (s.batch.eval_tendsto_iff.mp ((h.sq_eq h').trans ha)).sqrt
  have g' : Tendsto (fun i => dist (b.disk X i (r i)) (b.disk X i (r' i))) s.f.V (𝓝 √a) := by
    refine g.congr' ?_
    filter_upwards [c,c'] with i c c'
    rw [← b.disk_dist_sq X c c', Real.sqrt_sq dist_nonneg]
  refine g'.congr_dist ?_
  have t := tr.add tr'
  rw [add_zero] at t
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) t
  rw [dist_comm]
  exact dist_dist_dist_le ..

lemma RecordsWithin.tendsto_sq (h : b.RecordsWithin X U x y) (h' : b.RecordsWithin X U' x' y')
    {a : ℝ} (ha : x.sq x' = algebraMap ℝ _ a) :
    Tendsto (fun i => dist (y i) (y' i) ^ 2) s.f.V (𝓝 a) := by
  have hn := LimitState.sq_ge_zero x x'
  rw [ha, ← map_zero (algebraMap ℝ (RealGerm s.batch.U)), (algebraMap_strictMono _).le_iff_le] at hn
  simpa only [Real.sq_sqrt hn] using (h.tendsto h' ha).pow 2

lemma RecordsWithin.close (h : b.RecordsWithin X U x y) (h' : b.RecordsWithin X U' x y') :
    Tendsto (fun i => dist (y i) (y' i)) s.f.V (𝓝 0) := by
  simpa only [Real.sqrt_zero] using h.tendsto h'
    (a := 0) (by rw [LimitState.sq_self, map_zero])

lemma RecordsWithin.limit (h : b.RecordsWithin X U x y) (hc : x.Band 0 U') : b.RecordsWithin X U' x y := by
  obtain ⟨_,h'⟩ := b.exists_recordsWithin X hc
  exact h'.congr (h'.close h)

variable (b X) in
lemma recordsWithin_cold (hu : 0 ≤ U) :
    b.RecordsWithin X U (LimitState.anchor s.batch _ 0) (fun i => StateLimit.cold (b.engine i) _) := by
  refine ⟨_, StateFamily.caps_anchor _ _ le_rfl hu, StateFamily.represents_anchor ..,
    tendsto_const_nhds.congr fun i => ?_⟩
  rw [StateFamily.anchor, b.disk_cold, dist_self]

variable (b X) in
lemma records_cold :
    b.Records X (LimitState.anchor s.batch _ 0) (fun i => StateLimit.cold (b.engine i) _) :=
  b.recordsWithin_cold X zero_le_one

/-- A sitewise relabeling of the band. -/
abbrev rename (X Y : ℕ → Type)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)] [∀ n, Nonempty (Y n)]
    (P : OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan) (n : ℕ) (e : X n ≃ Y n) :
    (GateSystem.Gate ((bandRack X).post P n) ((bandRack Y).post P n)) :=
  MatrixIso.perm (fun b => Equiv.arrowCongr (.refl (OAI.NumberTheory.Transcendence.Schanuel.Calibration.Site b)) e)

/-- Zip permutation on band registers. -/
abbrev zip (X Y : ℕ → Type)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)] [∀ n, Nonempty (Y n)] :
    Pairing.Perm ((bandRack X).prod (bandRack Y)) (bandRack (fun n => X n × Y n)) :=
  fun _ _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm

lemma RecordsWithin.relabel (h : b.RecordsWithin X U x y) {e : ∀ i, X (s.f.n i) ≃ Y (s.f.n i)}
    (he : s.batch.QuasiAdditiveEquiv e) :
    b.RecordsWithin Y U (x.relabel e) (fun i => run (rename X Y j.plan _ (e i)) (y i)) := by
  obtain ⟨r',h',c'⟩ := (h.band.relabel he).exists_rep
  obtain ⟨r,c,h,d⟩ := h
  refine ⟨r',c',h',?_⟩
  have t := d.add (h.tendsto_record s.f b.T he h' c c')
  rw [add_zero] at t
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) t
  refine (dist_triangle _ (run (rename X Y j.plan _ (e i)) (b.disk X i (r i))) _).trans ?_
  rw [dist_run, disk, disk, rename, ← run_seq, ← j.plan.readout_embed, run_seq, dist_run]

abbrev combine (X Y : ℕ → Type)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)] [∀ n, Nonempty (Y n)]
    (P : OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan) (n : ℕ) :
    (GateSystem.Gate (GateSystem.pair ((bandRack X).post P n) ((bandRack Y).post P n))
      ((bandRack (fun n => X n × Y n)).post P n)) :=
  MatrixIso.perm (zip X Y n)

variable (b X) in
lemma disk_pack {i : s.f.I} {r : s.A i (X (s.f.n i))} {r' : s.A i (Y (s.f.n i))}
    {u : ℝ} (h : StateSpace.Caps 0 u r) (h' : StateSpace.Caps 0 u r') :
    b.disk (fun n => X n × Y n) i ((Wiring.pack r r')) =
      run (combine X Y j.plan _) ((Wiring.pack (b.disk X i r) (b.disk Y i r'))) := by
  rw [disk, disk, disk, (b.T i).record_pack h h', ← run_seq, ← run_par, ← run_seq]
  rw [Pattern.zip, Plan.readout, Plan.readout, Plan.readout,
    combine, MatrixIso.perm_seq, MatrixIso.perm_par, MatrixIso.perm_seq]
  rfl

variable {Y}
variable {z : LimitState s.batch (fun i => Y (s.f.n i))}
variable {w : b.Strip (bandRack Y)}

lemma RecordsWithin.pack (h : b.RecordsWithin X U x y) (h' : b.RecordsWithin Y U z w) :
    b.RecordsWithin (fun n => X n × Y n) U (x.pack z)
      (fun i => run (combine X Y j.plan _) ((Wiring.pack (y i) (w i)))) := by
  obtain ⟨r,c,h,d⟩ := h
  obtain ⟨r',c',h',d'⟩ := h'
  refine ⟨_, c.pack c', h.pack h', ?_⟩
  have t := d.add d'
  rw [add_zero] at t
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ t
  filter_upwards [c,c'] with i c c'
  rw [StateFamily.pack, b.disk_pack X Y c c', dist_run]
  exact dist_pack_le ..

/-- Given a recording, admissibility of that recording is equivalent to admissibility of all recordings. -/
lemma RecordsWithin.allRecordingsAdmissible_iff (h : b.Records X x y) :
    b.AllRecordingsAdmissible X x ↔ b.H.admissiblePair _ (b.still _ y) := by
  refine ⟨fun k => k h, fun k _ h' => ?_⟩
  refine b.H.closed (fun ε he => ⟨_,k,?_⟩)
  exact ((h'.close h).eventually (ge_mem_nhds he)).mono fun _ hi _ _ => hi

variable (b X Y)

lemma allRecordingsAdmissible_relabel (hx : x.Band 0 1) (e : ∀ n, X n ≃ Y n)
    (he : s.batch.QuasiAdditiveEquiv (fun i => e (s.f.n i))) :
    b.AllRecordingsAdmissible Y (x.relabel (fun i => e (s.f.n i))) ↔ b.AllRecordingsAdmissible X x := by
  obtain ⟨_,h⟩ := b.exists_records X hx
  rw [(h.relabel Y he).allRecordingsAdmissible_iff, h.allRecordingsAdmissible_iff]
  let E : Pairing.Perm (bandRack X) (bandRack Y) := fun n _ => Equiv.arrowCongr (.refl _) (e n)
  exact b.H.admissiblePair_perm_iff E _

lemma allRecordingsAdmissible_pack (hx : x.Band 0 1) (hz : z.Band 0 1) :
    b.AllRecordingsAdmissible (fun n => X n × Y n) (x.pack z) ↔ b.AllRecordingsAdmissible X x ∧ b.AllRecordingsAdmissible Y z := by
  obtain ⟨_,h⟩ := b.exists_records X hx
  obtain ⟨_,k⟩ := b.exists_records Y hz
  rw [(h.pack k).allRecordingsAdmissible_iff, h.allRecordingsAdmissible_iff, k.allRecordingsAdmissible_iff, ← b.H.admissiblePair_pack_iff]
  exact b.H.admissiblePair_perm_iff (zip X Y) _

lemma allRecordingsAdmissible_cold (hs : j.plan.Sized (bandRack X)) :
    b.AllRecordingsAdmissible X (LimitState.anchor s.batch _ 0) := by
  rw [(b.records_cold X).allRecordingsAdmissible_iff]
  exact b.H.cold hs

open CAT

variable {b X}

lemma mul_tailNorm_disk_le {i : s.f.I} {r : s.A i (X (s.f.n i))} (c : StateSpace.Caps 0 U r) (a : ℝ) :
    a * tailNorm (StateLimit.cold _ _) (b.disk X i r) a ≤
      400 * U ^ 2 * (s.batch.weight i * width (X (s.f.n i))) := by
  have h := (b.T i).tailNorm_record c a
  rw [div_eq_inv_mul] at h
  rw [disk, ← StateLimit.run_cold (b.engine i) (j.plan.readLabel X (s.f.n i))]
  rw [tailNorm_run (X := StateLimit (b.engine i)) (j.plan.readout X (s.f.n i))]
  exact h

variable (b X) in
/-- The width bound gives a common tail cutoff for all recordings. -/
lemma exists_tailNorm_le_of_recordsWithin (wX : ∃ W, ∀ᶠ i in s.f.V, s.batch.weight i * width (X (s.f.n i)) ≤ W)
    (U ε : ℝ) (he : 0 < ε) :
    ∃ a > 0, ∀ ⦃x y⦄, b.RecordsWithin X U x y → ∀ᶠ i in s.f.V,
      tailNorm (StateLimit.cold _ _) (y i) a ≤ ε := by
  obtain ⟨W,hW⟩ := wX
  obtain ⟨a, ha, ha'⟩ := (exists_gt (max 0 (400 * U ^ 2 * W / (ε/2)))).imp
    (fun _ => max_lt_iff.mp)
  refine ⟨a,ha,?_⟩
  rintro x y ⟨r,c,_,d⟩
  filter_upwards [c, hW, d.eventually (ge_mem_nhds (half_pos he))] with i c w d
  refine (tailNorm_triangle_right _ (b.disk X i (r i)) _ _).trans ?_
  rw [dist_comm]
  conv_rhs => rw [← add_halves ε]
  refine add_le_add (le_of_mul_le_mul_left ?_ ha) d
  exact (mul_tailNorm_disk_le c a).trans ((mul_le_mul_of_nonneg_left w (by positivity)).trans
    ((div_lt_iff₀ (half_pos he)).mp ha').le)

variable (b X) in
lemma exists_tailNorm_le_of_records (wX : ∃ W, ∀ᶠ i in s.f.V, s.batch.weight i * width (X (s.f.n i)) ≤ W)
    (ε : ℝ) (he : 0 < ε) :
    ∃ a > 0, ∀ ⦃x y⦄, b.Records X x y → ∀ᶠ i in s.f.V,
      tailNorm (StateLimit.cold _ _) (y i) a ≤ ε :=
  b.exists_tailNorm_le_of_recordsWithin X wX 1 ε he

lemma disk_capped {i : s.f.I} {r : s.A i (X (s.f.n i))} (c : StateSpace.Caps 0 U r) :
    dist (b.disk X i r) (StateLimit.cold _ _) ^ 2 ≤
      s.batch.weight i * (U * (s.A i).length r) := by
  rw [← b.disk_cold X i, b.disk_dist_sq X c (StateSpace.caps_anchor _ le_rfl c.ordered)]
  apply mul_le_mul_of_nonneg_left _ (s.batch.nonneg _)
  simpa only [sub_zero, zero_mul] using c.dist_lower

lemma disk_length {i : s.f.I} {r : s.A i (X (s.f.n i))} (c : StateSpace.Caps 0 1 r) :
    dist (b.disk X i r) (StateLimit.cold _ _) ^ 2 ≤
      s.batch.weight i * (s.A i).length r := by
  simpa only [one_mul] using b.disk_capped (X := X) c

variable (b X) in
lemma exists_dist_le_of_recordsWithin (wX : ∃ W, ∀ᶠ i in s.f.V, s.batch.weight i * width (X (s.f.n i)) ≤ W)
    (U : ℝ) :
    ∃ C : ℝ, ∀ ⦃x y⦄, b.RecordsWithin X U x y → ∀ᶠ i in s.f.V,
      dist (y i) (StateLimit.cold _ _) ≤ C := by
  obtain ⟨W,hW⟩ := wX
  refine ⟨1 + √(U ^ 2 * W),?_⟩
  rintro x y ⟨r,c,_,d⟩
  filter_upwards [c, hW, d.eventually (ge_mem_nhds zero_lt_one)] with i c w d
  refine (dist_triangle _ (b.disk X i (r i)) _).trans
    (add_le_add d (Real.le_sqrt_of_sq_le ?_))
  refine (disk_capped c).trans (le_trans ?_ (mul_le_mul_of_nonneg_left w (sq_nonneg _)))
  rw [sq, mul_left_comm (U * U), mul_assoc U]
  gcongr
  · exact s.batch.nonneg i
  · exact c.ordered
  exact StateSpace.Upper.length_le c.upper

variable (b X) in
lemma exists_dist_le_of_records (wX : ∃ W, ∀ᶠ i in s.f.V, s.batch.weight i * width (X (s.f.n i)) ≤ W) :
    ∃ C : ℝ, ∀ ⦃x y⦄, b.Records X x y → ∀ᶠ i in s.f.V,
      dist (y i) (StateLimit.cold _ _) ≤ C :=
  b.exists_dist_le_of_recordsWithin X wX 1

lemma RecordsWithin.length (h : b.Records X x y) {a : ℝ}
    (ha : x.length = algebraMap ℝ _ a) {d : s.f.I → ℝ} (hd : Tendsto d s.f.V (𝓝 a))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in s.f.V, dist (y i) (StateLimit.cold _ _) ^ 2 ≤ d i + ε := by
  obtain ⟨r,c,g,t⟩ := h
  have h := s.batch.eval_tendsto_iff.mp (g.length_eq.trans ha)
  have ha0 : 0 ≤ a := ge_of_tendsto h (c.mono fun i c =>
    (sq_nonneg _).trans (b.disk_length (X := X) c))
  have bound := ((t.add h.sqrt).pow 2).sub hd
  rw [zero_add, Real.sq_sqrt ha0, sub_self] at bound
  filter_upwards [bound.eventually (ge_mem_nhds he),c] with i hi c
  refine le_trans ?_ ((sub_le_iff_le_add'.mp hi))
  apply pow_le_pow_left₀ dist_nonneg
  exact (dist_triangle _ _ _).trans (add_le_add le_rfl (Real.le_sqrt_of_sq_le (disk_length c)))

end MeasurementData
end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.ReturnTests
section

/-!
# Return tests for recorded families

An analytic disc through a target provides a return test whose acceptable points
are prescribed relabelings of the source. Refined-index estimates make the test
uniform over families of discs. The quantitative bounds use the return estimates
in `Schanuel.PathProfiles`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementData

open Filter Metric MeasureTheory OAI.NumberTheory.Transcendence.Schanuel
open CAT OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Presentation Leakage OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet Topology

section

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → Sort*} [∀ i, Nonempty (A i)]
  {P Q : ∀ i, A i → Prop}

lemma uniform (h : ∀ z : ∀ i, A i, ∀ᶠ i in u, Q i (z i)) :
    ∀ᶠ i in u, ∀ a, Q i a := by
  filter_upwards [h fun i => Classical.epsilon (fun a => ¬ Q i a)] with i hi a
  exact of_not_not fun ha => Classical.epsilon_spec (p := fun a => ¬ Q i a) ⟨a,ha⟩ hi

lemma uniform_map (h : ∀ z : ∀ i, A i,
    (∀ᶠ i in u, P i (z i)) → ∀ᶠ i in u, Q i (z i)) :
    ∀ᶠ i in u, ∀ a, P i a → Q i a :=
  uniform fun z => Ultrafilter.eventually_imp.mpr (h z)

end

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p}
variable {s : MeasurementStage j} (b : MeasurementData s) [Recenter.Laws]

variable (X : ℕ → Type)
variable [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]

def HasHolomorphicRecordings (U : ℝ) (c : (s.f.I → ClosedUnitDisc) → LimitState s.batch (fun i => X (s.f.n i))) : Prop :=
  ∃ f : ∀ i, ℂ → StateLimit (b.engine i) ((bandRack X).post j.plan (s.f.n i)),
    (∀ i, WHolo (f i) (closedBall 0 1)) ∧
    ∀ z, b.RecordsWithin X U (c z) (fun i => f i (z i))

variable {x x' : LimitState s.batch (fun i => X (s.f.n i))}
  {U : ℝ} {c : (s.f.I → ClosedUnitDisc) → LimitState s.batch (fun i => X (s.f.n i))}

lemma hasHolomorphicRecordings_of_disc (h : Disc c) : b.HasHolomorphicRecordings X 1 c := by
  obtain ⟨f,h,g,r⟩ := h
  refine ⟨fun i z => b.disk X i (f i z), fun i => ?_, fun z =>
    b.recordsWithin_of_disk X (.of_forall fun i => g i _ (z i).2) (r z)⟩
  exact ((b.T i).wholo_record (h i) (g i)).map (PreservesInterpolation.wMap_run _)

lemma hasHolomorphicRecordings_const (h : x.Band 0 U) : b.HasHolomorphicRecordings X U (fun _ => x) := by
  obtain ⟨y,hy⟩ := b.exists_recordsWithin X h
  exact ⟨fun i _ => y i, fun i => WHolo.const _ _, fun _ => hy⟩

variable {b X}

lemma HasHolomorphicRecordings.relabel (h : b.HasHolomorphicRecordings X U c) {e : ∀ i, Equiv.Perm (X (s.f.n i))}
    (he : s.batch.QuasiAdditiveEquiv e) :
    b.HasHolomorphicRecordings X U (fun z => (c z).relabel e) := by
  obtain ⟨f,h,r⟩ := h
  exact ⟨_, fun i => (h i).map (PreservesInterpolation.wMap_run _), fun z => (r z).relabel X he⟩

lemma HasHolomorphicRecordings.mono (h : b.HasHolomorphicRecordings X U c) {U' : ℝ} (hu : U ≤ U') :
    b.HasHolomorphicRecordings X U' c := by
  obtain ⟨f,h,r⟩ := h
  exact ⟨_,h,fun z => (r z).mono hu⟩

variable (b X)

def ReturnTest (U : ℝ) (x x' : LimitState s.batch (fun i => X (s.f.n i)))
    (m : ∀ i, Mask ((bandRack X).post j.plan (s.f.n i))) (ω : ℝ) : Prop :=
  (∀ᶠ i in s.f.V, OAI.Analysis.Harmonic.circleMeasure.real (m i).goodᶜ ≤ ω) ∧
    ∃ c, b.HasHolomorphicRecordings X U c ∧ c 0 = x' ∧
      ∀ z : s.f.I → Circle, (∀ᶠ i in s.f.V, z i ∈ (m i).good) →
      ∃ e : ∀ i, Equiv.Perm (X (s.f.n i)), s.batch.QuasiAdditiveEquiv e ∧ c (rim z) = x.relabel e ∧
        ∀ᶠ i in s.f.V, (m i).perm (z i) =
          fun a => Equiv.arrowCongr (.refl (OAI.NumberTheory.Transcendence.Schanuel.Calibration.Site a)) (e i)

/-- Parameters chosen uniformly, before all the return masks. -/
structure Screen (U η t T B ζ τ : ℝ) : Prop where
  quotas : ErrorBudget η t T (B*2) ζ τ τ
  short : ∀ ⦃x y⦄, b.RecordsWithin X U x y → ∀ᶠ i in s.f.V,
    tailNorm (StateLimit.cold _ _) (y i) t ≤ η/2
  deep : ∀ ⦃x y⦄, b.RecordsWithin X U x y → ∀ᶠ i in s.f.V,
    tailNorm (StateLimit.cold _ _) (y i) T ≤ ζ/2
  liftSuccess : ∀ ⦃x y x' y' m⦄, b.RecordsWithin X U x y → b.RecordsWithin X U x' y' → b.ReturnTest X U x x' m τ →
    ∀ᶠ i in s.f.V, (m i).LiftSuccess (y i) (y' i) B (τ/2) τ

theorem screening
    (wX : ∃ W, ∀ᶠ i in s.f.V, s.batch.weight i * width (X (s.f.n i)) ≤ W)
    (U η : ℝ) (hη : 0 < η) :
    ∃ t T B ζ τ, b.Screen X U η t T B ζ τ := by
  obtain ⟨C,hC⟩ := b.exists_dist_le_of_recordsWithin X wX U
  let B := max (C+C) 1
  have pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  obtain ⟨t,ht,short⟩ := b.exists_tailNorm_le_of_recordsWithin X wX U _ (half_pos hη)
  obtain ⟨ζ,hζ,q⟩ := exists_errorBudget hη ht
  obtain ⟨T,hT,deep⟩ := b.exists_tailNorm_le_of_recordsWithin X wX U _ (half_pos hζ)
  obtain ⟨τ,hτ,q⟩ := q T hT (B*2) (by positivity)
  refine ⟨_,_,_,_,_,q,short,deep,?_⟩
  rintro x y x' y' m hx hx' ⟨bad,c,⟨f,hf,r⟩,rfl,exits⟩
  have start : ∀ᶠ i in s.f.V, dist (f i 0) (y' i) ≤ τ/2 :=
    ((r 0).close hx').eventually (ge_mem_nhds (half_pos hτ))
  have radius : ∀ᶠ i in s.f.V, ∀ z : Circle, dist (f i z) (y i) ≤ B := by
    apply uniform
    intro z
    filter_upwards [hC (r (rim z)), hC hx] with i a b
    exact (dist_triangle_right ..).trans ((add_le_add a b).trans (le_max_left ..))
  have visit : ∀ᶠ i in s.f.V, ∀ z ∈ (m i).good,
      dist (f i z) (run (MatrixIso.perm ((m i).perm z)) (y i)) ≤ τ/2 := by
    apply uniform_map
    intro z good
    obtain ⟨e,he,hz,hp⟩ := exits z good
    have h := r (rim z)
    rw [hz] at h
    filter_upwards [hp, (h.close (hx.relabel X he)).eventually
      (ge_mem_nhds (half_pos hτ))] with i eq d
    rw [eq]
    exact d
  filter_upwards [bad, start, radius, visit] with i w a d v
  let u := ContinuousMap.mk _ ((hf i).continuousOn.comp_continuous
    (continuous_subtype_val (p := fun z : ℂ => z ∈ sphere 0 1))
    (fun z => sphere_subset_closedBall z.property))
  have eq : wCenter u = f i 0 :=
    (hf i).center _ ⟨continuousOn_id,differentiableOn_id⟩ (fun _ h => h) _ (fun _ => rfl)
  exact ⟨_, ⟨w,u,eq.symm ▸ a,d,v⟩, fun _ _ => (UL.lim_rep (y i)).run _⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementData

end
end
