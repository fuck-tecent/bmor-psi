import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part097RecordBounds
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part101Comparison
import Mathlib.LinearAlgebra.Matrix.Block
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part042MeasurementScales
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part093TransvectionReturns

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.ApproximatePermutations
section

/-!
# Arithmetic approximation of permutations

An arithmetic operator can approximate a prescribed permutation on the refined index and
displace a chosen state by at most a given tolerance. The approximations compose, and the
prescribed permutations transform by conjugation under a change of labels.

The estimates use the arithmetic action from `Schanuel.Pairing` and exponential
approximation from `Schanuel.PathCalibration`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open OAI.NumberTheory.Transcendence.Schanuel
open PathCalibration Presentation Leakage Circuit OAI.NumberTheory.Transcendence.Schanuel.Calibration Pairing
open Matrix Filter
open scoped Matrix.Norms.L2Operator Kronecker

variable {p : Plan} {f : SelectedScales p} {E : StateFamily f} {X Y Z : Rack} {w : Waist p}

abbrev PermutationFamily (f : SelectedScales p) (X : Rack) :=
  ∀ i b, Equiv.Perm (X (f.n i) b)

/-- There is a driven arithmetic program with small displacement and tracing P. -/
def HasApproximatePermutation (w : Waist p) (x : Family f E X) (ε : ℝ) (P : PermutationFamily f X) : Prop :=
  ∃ d : Act f X X,
    Drives f w X d ∧ Close ε (x.run d) x ∧
    ∀ᶠ i in f.V, ∀ s θ,
      ExpClose (p.sky (f.n i)) (d i s θ).mat (fun b ↦ (P i b).pmat ℂ)

variable {x : Family f E X} {ε δ : ℝ} {P Q : PermutationFamily f X}

lemma family_seq (x : Family f E X) (d : Act f X Y) (e : Act f Y Z) :
    x.run (d.seq e) = (x.run d).run e :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ run_seq ..

lemma drives_perm (e : Pairing.Perm X X) : Drives f w X (e.act f) := by
  let g : Program X := fun n b ↦
    ⟨(e n b).pmat _, (e n b).symm.pmat _, Equiv.pmat_mul_symm _, Equiv.pmat_symm_mul _⟩
  refine ⟨g, ?_, Eventually.of_forall fun i s θ ↦ Eventually.of_forall fun b ↦ ?_⟩
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, ?_, .const 0, ?_⟩
    · simpa using Plan.Bounded.const (p := p) 0
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
        ⟨MatrixHeight.MeanPolyBound.permMatrix _, MatrixHeight.MeanPolyBound.permMatrix _⟩
  · exact (Equiv.pmat_map _ _).symm

namespace HasApproximatePermutation

lemma perm (e : Pairing.Perm X X) (hc : Close ε (x.perm e) x) :
    HasApproximatePermutation w x ε (fun i ↦ e (f.n i)) :=
  ⟨_, drives_perm e, hc, Eventually.of_forall fun _ _ _ ↦
    ExpClose.refl (bound_pmat _ _)⟩

lemma one : HasApproximatePermutation w x 0 (fun _ _ ↦ 1) :=
  perm (Pairing.Perm.refl X) (by rw [Family.perm_refl]; exact Close.zero _)

lemma weaken (h : HasApproximatePermutation w x ε P) (hle : ε ≤ δ) :
    HasApproximatePermutation w x δ P :=
  let ⟨_,hd,hc,ht⟩ := h; ⟨_, hd, hc.weaken hle, ht⟩

lemma congr (h : HasApproximatePermutation w x ε P) (eq : ∀ᶠ i in f.V, ∀ b, P i b = Q i b) :
    HasApproximatePermutation w x ε Q := by
  obtain ⟨d,hd,hc,ht⟩ := h
  refine ⟨d,hd,hc,?_⟩
  filter_upwards [eq, ht] with i eq ht
  rwa [funext eq] at ht

lemma mul (h : HasApproximatePermutation w x ε P) (k : HasApproximatePermutation w x δ Q) :
    HasApproximatePermutation w x (ε + δ) (fun i b ↦ P i b * Q i b) := by
  obtain ⟨d,⟨_,hd⟩,hc,ht⟩ := h
  obtain ⟨e,⟨_,kd⟩,kc,kt⟩ := k
  refine ⟨e.seq d, ⟨_,kd.seq hd⟩, ?_, ?_⟩
  · rw [add_comm, family_seq]
    exact (kc.run d).trans hc
  · filter_upwards [ht,kt] with i ht kt s θ
    simp only [Equiv.pmat_mul_perm]
    exact (ht s θ).mul (kt s θ)

/-- Add spectator at left. -/
lemma watch (h : HasApproximatePermutation w x ε P) (y : Family f E Y) :
    HasApproximatePermutation w (y.pack x) ε (fun i b ↦ (Equiv.refl _).prodCongr (P i b)) := by
  obtain ⟨d,⟨_,hd⟩,hc,ht⟩ := h
  refine ⟨(Act.id f Y).par d, ⟨_, Binds.id.par hd⟩, ?_, ?_⟩
  · rw [Family.run_pack, Family.run_id]
    exact hc.pack_left _
  filter_upwards [ht] with i ht s θ
  obtain ⟨r,hr,b⟩ := (ht s θ).error
  refine ExpClose.of_error hr (bound_pmat _ _) ?_
  simp only [Equiv.pmat_prodCongr, Equiv.pmat_refl]
  let one (b) : Matrix (Y (f.n i) b) (Y (f.n i) b) ℂ := 1
  have ho : Leakage.Bound (p.sky (f.n i)) one 0 := bound_one _
  refine ((ho.kronecker b).mono (zero_add r).le).congr (Eventually.of_forall fun j ↦ ?_)
  ext ⟨_,_⟩ ⟨_,_⟩
  exact mul_sub ..

set_option maxHeartbeats 720000 in
lemma reindex (h : HasApproximatePermutation w x ε P) (e : Pairing.Perm X Y) :
    HasApproximatePermutation w (x.perm e) ε
      (fun i b ↦ (e (f.n i) b).symm.trans ((P i b).trans (e (f.n i) b))) := by
  obtain ⟨d,⟨_,hd⟩,hc,ht⟩ := h
  refine ⟨_, ⟨_, hd.reindex e⟩, ?_, ?_⟩
  · rw [family_seq, family_seq, ← Family.perm, ← Family.perm, ← Family.perm_trans,
      show e.trans e.symm = Pairing.Perm.refl _ from funext fun _ ↦ funext fun _ ↦
        Equiv.self_trans_symm _, Family.perm_refl]
    exact hc.run _
  filter_upwards [ht] with i ht s θ
  obtain ⟨r,hr,b⟩ := (ht s θ).error
  refine ExpClose.of_error hr (bound_pmat _ _) ?_
  have e₁ := bound_pmat (p.sky (f.n i)) (fun l => e (f.n i) l)
  have e₂ := bound_pmat (p.sky (f.n i)) (fun l => (e (f.n i) l).symm)
  refine (((e₁.mmul b).mmul e₂).mono (by rw [zero_add, add_zero])).congr
    (Eventually.of_forall fun j => ?_)
  simp only [Equiv.pmat_trans, Matrix.mul_sub, Matrix.sub_mul]
  rfl

/-- As `watch`, inserting after an idle component of the trace. -/
lemma insert {z : Family f E Z}
    (h : HasApproximatePermutation w (z.pack x) ε (fun i b ↦ (Equiv.refl _).prodCongr (P i b)))
    (y : Family f E Y) :
    HasApproximatePermutation w (z.pack (y.pack x)) ε (fun i b ↦
      (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (P i b))) := by
  have k := (h.watch y).reindex (((Pairing.Perm.assoc _ _ _).symm.trans
    ((Pairing.Perm.swap _ _).prod (.refl _))).trans (.assoc _ _ _))
  rw [Family.perm_trans, Family.perm_trans, Family.perm_assoc_symm, Family.perm_prod,
    Family.perm_swap, Family.perm_refl, Family.perm_assoc] at k
  exact k

end HasApproximatePermutation
end OAI.NumberTheory.Transcendence.Schanuel.Pairing

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.WeightDecomposition
section

/-!
# Weight decomposition of split Tate profiles

We reduce initialization of split Tate profiles to initialization along a graded
chain. The reduction splits a profile into single-coordinate profiles, then
embeds each of those in a graded chain. The coordinate permutations preserve the
comparison with the arithmetic marking.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison

open OAI.NumberTheory.Transcendence.Schanuel
open Matrix Filter OAI.Analysis Specialization MovingFlags MatrixModels OAI.NumberTheory.Transcendence.Schanuel.Calibration OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

section

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p} {s : MeasurementStage j}
variable {L : ℕ} [Fact L.Prime] [HasMatrixPermutationModels]
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
variable [DecidableEq I] [DecidableEq J] [DecidableEq H]

section
variable (q : CyclotomicMarking s L) {w d : I → ℕ} (hw : ∀ i, w i ≤ s.N) (hd : ∀ i, d i ≤ w i)
include hw hd

/-- Integral arrows respecting weight and homogeneous in degree carry over to seeds. -/
lemma arithmeticTateProfile_mapsByApproximateAction {v c : J → ℕ} (hv : ∀ j, v j ≤ s.N) (hc : ∀ j, c j ≤ v j)
    (A : Matrix I J ℤ) (hom : ∀ i j, A i j ≠ 0 → v j ≤ w i ∧ c j = d i) :
    MapsByApproximateAction (fun _ ↦ A.map (Int.castRingHom (R L _))) (arithmeticTateProfile q v c) (arithmeticTateProfile q w d) := by
  let M (i) := A.map (Int.castRingHom (R L (s.band i)))
  let g := markingChange q d
  let g' := markingChange q c
  let T := A.map (constGerm s.batch.U)
  let X := coincidentProfile (u := s.batch.U) v c 1
  let Y := coincidentProfile (u := s.batch.U) w d 1
  have hw' : PreservesWeights v w T := by
    intro i j hij
    have hz : A i j = 0 := by
      by_contra h
      have := (hom i j h).1
      beta_reduce at hij
      omega
    simp [T, hz]
  have ha : X.act.Arrow Y.act (T.map (glow _)) := by
    change PreservesFlag c d (1 * T.map (glow _) * 1)
    rw [Matrix.one_mul, Matrix.mul_one]
    intro i j hij
    have hz : A i j = 0 := by
      by_contra h
      have := (hom i j h).2
      beta_reduce at hij
      omega
    simp [T, hz]
  have h : X.Arrow s.K s.S Y T :=
    .strict (fun i j ↦ s.K.log.sub_const _) hw' ha ha
  have v₀ : MapsByApproximateAction M (geometricTateProfile s v c) (geometricTateProfile s w d) :=
    s.fits.maps_approximateAction_of_scaled L s.m (coincidentProfile_one_tame s hv hc s.K.dial) (coincidentProfile_one_tame s hw hd _) (h.dial _)
  have comm (i) : (g i).val * M i = M i * (g' i).val := by
    ext a b
    simp only [g, g', markingChange, beam_val, diagonal_mul, mul_diagonal]
    by_cases hz : A a b = 0
    · simp [M, hz]
    · rw [(hom a b hz).2, mul_comm]
  have vg : MapsByApproximateAction (fun i ↦ (g i).val) (geometricTateProfile s w d) (arithmeticTateProfile q w d) :=
    (s.mirrorWidth.relabel_fly_le g).mp le_rfl
  have vg' : MapsByApproximateAction (fun i ↦ (g' i)⁻¹.val) (arithmeticTateProfile q v c) (geometricTateProfile s v c) :=
    (s.mirrorWidth.le_relabel_fly g').mp le_rfl
  apply ((vg.mul s.mirrorWidth v₀).mul s.mirrorWidth vg').congr
  exact Eventually.of_forall fun i ↦ by rw [comm, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

private lemma project (f : J → I) :
    LimitState.Map (fun _ x ↦ x ∘ f) (arithmeticTateProfile q w d) (arithmeticTateProfile q (w ∘ f) (d ∘ f)) := by
  have v : MapsByApproximateAction (fun _ ↦ (1 : Matrix I I (R L _)).submatrix id f)
      (arithmeticTateProfile q (w ∘ f) (d ∘ f)) (arithmeticTateProfile q w d) := by
    refine (arithmeticTateProfile_mapsByApproximateAction q hw hd (fun _ ↦ hw _) (fun _ ↦ hd _)
      ((1 : Matrix I I ℤ).submatrix id f) ?_).congr ?_
    · simp +contextual [Matrix.one_apply]
    · refine Eventually.of_forall fun _ ↦ ?_
      ext i j
      simp [Matrix.one_apply]
  have hf : s.batch.QuasiAdditive (fun i (x : s.wordsBase I (s.f.n i)) ↦ x ∘ f) :=
    .of_additive fun _ _ _ ↦ rfl
  exact v.map.of_near (hf.map_near (s.mirrorWidth.approximateAction_one L I))

end

variable [Recenter.Laws] (b : MeasurementData s) (q : CyclotomicMarking s L) {w d : I → ℕ}
variable (hw : ∀ i, w i ≤ s.N) (hd : ∀ i, d i ≤ w i)
include hw hd

private lemma split (e : J ⊕ H ≃ I) :
    b.AllRecordingsAdmissible (s.wordsBase I) (arithmeticTateProfile q w d) ↔
      b.AllRecordingsAdmissible (s.wordsBase J) (arithmeticTateProfile q (w ∘ e ∘ Sum.inl) (d ∘ e ∘ Sum.inl)) ∧
      b.AllRecordingsAdmissible (s.wordsBase H) (arithmeticTateProfile q (w ∘ e ∘ Sum.inr) (d ∘ e ∘ Sum.inr)) := by
  let f := e ∘ Sum.inl
  let g := e ∘ Sum.inr
  have hwL : ∀ i, (w ∘ f) i ≤ s.N := fun _ ↦ hw _
  have hwR : ∀ i, (w ∘ g) i ≤ s.N := fun _ ↦ hw _
  have hdL : ∀ i, (d ∘ f) i ≤ (w ∘ f) i := fun _ ↦ hd _
  have hdR : ∀ i, (d ∘ g) i ≤ (w ∘ g) i := fun _ ↦ hd _
  let c (n : ℕ) : s.wordsBase I n ≃ s.wordsBase J n × s.wordsBase H n :=
    ((ComplexDigits.reindex _ e.symm).trans (ComplexDigits.binary ..)).toEquiv
  have hc : s.batch.QuasiAdditiveEquiv (fun i ↦ c (s.f.n i)) := .addEquiv _
  have h : LimitState.relabel (fun i ↦ c (s.f.n i)) (arithmeticTateProfile q w d) =
      LimitState.pack (arithmeticTateProfile q (w ∘ f) (d ∘ f)) (arithmeticTateProfile q (w ∘ g) (d ∘ g)) := by
    refine LimitState.relabel_eq_of_length hc
      (LimitState.map_to_pack.mpr ⟨project q hw hd f, project q hw hd g⟩) ?_
    rw [arithmeticTateProfile_length q hw hd, LimitState.length_pack, arithmeticTateProfile_length q hwL hdL, arithmeticTateProfile_length q hwR hdR,
      ← Fintype.card_congr e, ← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.card_sum,
      Nat.cast_add, mul_add (s.R : ℝ), add_add_add_comm, mul_add, map_add]
    exact le_rfl
  rw [← b.allRecordingsAdmissible_relabel _ _ (arithmeticTateProfile_band q hw hd) c hc, h]
  exact b.allRecordingsAdmissible_pack _ _ (arithmeticTateProfile_band q hwL hdL) (arithmeticTateProfile_band q hwR hdR)

private lemma splitGrade (i : I) :
    b.AllRecordingsAdmissible (s.wordsBase I) (arithmeticTateProfile q w d) ↔
      b.AllRecordingsAdmissible (s.wordsBase Unit) (arithmeticTateProfile q (fun _ ↦ w i) (fun _ ↦ d i)) ∧
      b.AllRecordingsAdmissible (s.wordsBase {k // k ≠ i}) (arithmeticTateProfile q (w ∘ Subtype.val) (d ∘ Subtype.val)) :=
  let e : Unit ≃ {k // k = i} :=
    ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ (), fun _ ↦ rfl, fun k ↦ Subtype.ext k.2.symm⟩
  split b q hw hd ((e.sumCongr (.refl _)).trans (Equiv.sumCompl (· = i)))

private lemma empty [IsEmpty I] : b.AllRecordingsAdmissible (s.wordsBase I) (arithmeticTateProfile q w d) := by
  have e : LimitState.anchor s.batch _ 0 = arithmeticTateProfile q w d :=
    LimitState.eq_of_length_le (arithmeticTateProfile_band q hw hd).lower (by simp [arithmeticTateProfile_length q hw hd])
  exact e ▸ b.allRecordingsAdmissible_cold _ (s.sized_words I)

variable [TateChainInitialization]

omit hw hd in
private lemma single {W D : ℕ} (hW : W ≤ s.N) (hD : D ≤ W) :
    b.AllRecordingsAdmissible (s.wordsBase Unit) (arithmeticTateProfile q (fun _ ↦ W) (fun _ ↦ D)) := by
  let m := W - D
  have he : m + D = W := Nat.sub_add_cancel hD
  have h := TateChainInitialization.start b q m D (by rwa [he])
  rw [splitGrade b q _ _ (Fin.last D)] at h
  · rw [← he]
    exact h.1
  · intro i; omega
  · exact fun _ ↦ Nat.le_add_left ..

private lemma classified : b.AllRecordingsAdmissible (s.wordsBase I) (arithmeticTateProfile q w d) := by
  induction h : Fintype.card I using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    cases isEmpty_or_nonempty I
    · exact empty b q hw hd
    · rename_i ne
      obtain ⟨i⟩ := ne
      refine (splitGrade b q hw hd i).mpr ⟨single b q (hw i) (hd i), ?_⟩
      have hn : Fintype.card {k // k ≠ i} < n := by
        rw [← h]
        exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
      exact ih _ hn (fun _ ↦ hw _) (fun _ ↦ hd _) rfl

end

theorem SplitTateInitialization.of_chain [HasMatrixPermutationModels] [TateChainInitialization] : SplitTateInitialization where
  start b _ _ q _ _ _ _ _ hw hd := classified b q hw hd

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.CabledPairs
section

/-!
# Coupled permutations on pairs of registers

The cable permutation couples a state to a reference register. When the two states have the
recordings used here, this permutation has an arithmetic approximation of arbitrarily
small displacement.

The construction uses the pairing and transport arguments from
`Schanuel.PathProfiles`, `Schanuel.PathTransport`, and `Schanuel.Swap`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Chain

open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration MatrixModels Presentation Circuit Matrix OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet Topology

/-- Repeat a pair permutation over a word, retaining outsideMap-main grouping. -/
def liftPair (T : Type) {X : Type} :
    Equiv.Perm (X × X) →* Equiv.Perm ((T → X) × (T → X)) :=
  let e := Equiv.arrowProdEquivProdArrow T (fun _ ↦ X) (fun _ ↦ X)
  MonoidHom.mk' (fun g ↦
    e.symm.trans ((Equiv.arrowCongr (Equiv.refl _) g).trans e)) (fun _ _ ↦ rfl)

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p} {s : MeasurementStage j}
variable [Recenter.Laws]

section Pair
open MeasurementData
variable (X : ℕ → Type)
variable [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
variable {b : MeasurementData s} {ε : ℝ}

lemma driven_single (hε : 0 < ε) {x} {t} (ht : b.Records X x t)
    (e : ∀ n, Equiv.Perm (X n))
    (qe : s.batch.QuasiAdditiveEquiv (fun i ↦ e (s.f.n i)))
    (hf : x.relabel (fun i ↦ e (s.f.n i)) = x) :
    Pairing.HasApproximatePermutation s.w (b.still _ t) ε
      (fun i _ ↦ Equiv.arrowCongr (Equiv.refl _) (e (s.f.n i))) := by
  refine Pairing.HasApproximatePermutation.perm (X := bandRack X) (fun n _ ↦ Equiv.arrowCongr (Equiv.refl _) (e n)) ?_
  have he := ht.relabel X qe
  rw [hf] at he
  exact ((he.close ht).eventually (ge_mem_nhds hε)).mono fun _ hi _ _ ↦ hi

lemma driven_pair (hε : 0 < ε) {x y} {t u} (ht : b.Records X x t) (hu : b.Records X y u)
    (e : ∀ n, Equiv.Perm (X n × X n))
    (qe : s.batch.QuasiAdditiveEquiv (fun i ↦ e (s.f.n i)))
    (hf : (x.pack y).relabel (fun i ↦ e (s.f.n i)) = x.pack y) :
    Pairing.HasApproximatePermutation s.w ((b.still _ t).pack (b.still _ u)) ε
      (fun i c ↦ liftPair (Calibration.Site c) (e (s.f.n i))) := by
  let f := (b.still _ t).pack (b.still _ u)
  have h : Pairing.HasApproximatePermutation s.w (f.perm (zip X X)) ε _ :=
    driven_single _ hε (ht.pack hu) e qe hf
  have h' := h.reindex (zip X X).symm
  rw [← Pairing.Family.perm_trans,
    show (zip X X).trans (zip X X).symm = Pairing.Perm.refl _ from rfl,
    Pairing.Family.perm_refl] at h'
  exact h'

end Pair

abbrev I (d : ℕ) := Fin (d+1)

variable (s) {L : ℕ}

abbrev cut (m : ℕ) (n : ℕ) : ℕ :=
  WeightCut.radius (s.R - m) (j.plan.K n)

abbrev lamp (m d : ℕ) : Swap.Lamp (s.words (I d)) :=
  Swap.busLamp j.plan s.bits (cut s m) (I d)

omit [Recenter.Laws] in
lemma valid (m d : ℕ) : (lamp s m d).Valid j.plan :=
  Swap.busLamp_valid _ _ _ _ (s.sized_words _)

variable {s} (q : CyclotomicMarking s L)

abbrev lampStrip (b : MeasurementData s) (m d : ℕ) : b.Strip (s.words (I d)) :=
  fun i ↦ (lamp s m d).on _ _ (b.engine i)

abbrev outsideMap (m d : ℕ) :=
  arithmeticTateProfile q (fun _ : I d ↦ m) (fun _ ↦ 0)

abbrev mainSeed (m d : ℕ) :=
  arithmeticTateProfile q (fun i : I d ↦ m + i.val) Fin.val

variable {m d : ℕ} (bound : m+d ≤ s.N)
include bound

omit [Recenter.Laws] in
lemma outsideMap_step :
    outsideMap q m d = Register.step s.batch s.band (I d) (cut s m ∘ s.f.n) := by
  have ht (i) : markingChange q (fun _ : I d ↦ 0) i = 1 := by
    apply Units.ext
    simp [markingChange, MovingFlags.beam_val]
  simp only [outsideMap, arithmeticTateProfile, ht, map_one]
  refine (LimitState.relabel_refl _).trans ?_
  exact s.fits.peak_eq _ s.m (by omega)

variable [DigitScale.Facts]

lemma taped_lamp (b : MeasurementData s) :
    b.Records (s.wordsBase _) (outsideMap q m d) (lampStrip b m d) := by
  rw [outsideMap_step q bound]
  obtain ⟨x,h,c⟩ :=
    (Register.band_step s.fits.mantle s.band (I d) (cut s m ∘ s.f.n)).exists_rep
  exact ⟨x,c,h,Swap.busLamp_record s.f b.T s.bits (cut s m) (I d) c h⟩

variable [HasMatrixPermutationModels] [Fact L.Prime]
variable {q} {b : MeasurementData s} {x : b.Strip (s.words (I d))}
variable (hx : b.Records (s.wordsBase _) (mainSeed q m d) x)
include hx

lemma length_estimate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in s.f.V, dist (x i) (StateLimit.cold (b.engine i) _) ^ 2 ≤
      dist (lampStrip b m d i) (StateLimit.cold _ _) ^ 2 + ε := by
  have hm := arithmeticTateProfile_length q (wt := fun i : I d ↦ m + i.val) (degree := Fin.val)
    (fun i ↦ by omega) (fun i ↦ by omega)
  have hl := arithmeticTateProfile_length q (wt := fun _ : I d ↦ m) (degree := fun _ ↦ 0)
    (fun i ↦ by omega) (fun i ↦ by omega)
  simp only [Nat.cast_zero, Nat.cast_add, sub_zero, add_sub_cancel_right] at hm hl
  refine hx.length hm ?_ hε
  rw [← outsideMap, outsideMap_step q bound, Register.length_step s.fits.mantle] at hl
  apply (s.batch.eval_tendsto_iff.mp hl).congr
  intro i
  rw [lampStrip, lamp, (eq_div_iff (j.plan.log_K_pos _).ne').mpr (Swap.busLamp_dist_sq ..),
    div_eq_inv_mul]
  rfl

lemma driven_cable {ε : ℝ} (hε : 0 < ε) (k : I d) :
    Pairing.HasApproximatePermutation s.w ((b.still _ (lampStrip b m d)).pack (b.still _ x)) ε
      (fun _ c ↦ liftPair (Calibration.Site c) (cable (L := L) k (Pi.single 0 1))) := by
  refine driven_pair _ hε (taped_lamp q bound b) hx (fun _ ↦ cable k (Pi.single 0 1))
    (s.mirrorWidth.qiso_cable ..) (s.mirrorWidth.relabel_cable _ _ ?_)
  let A := vecMulVec (Pi.single 0 1 : I d → ℤ) (Pi.single k 1)
  refine (arithmeticTateProfile_mapsByApproximateAction q (fun i ↦ by omega) (fun i ↦ by omega)
    (fun i ↦ by omega) (fun i ↦ by omega) A ?_).congr ?_
  · simp [A, vecMulVec, Pi.single_apply]
  · refine Eventually.of_forall fun _ ↦ ?_
    ext i j
    simp [A, vecMulVec, Pi.single_apply]

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Chain

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.ShearConstruction
section

/-!
# Arithmetic realization of shears

Grade-raising involutions give a basis of vectors with prescribed leading coordinates.
Combining the corresponding coupled permutations realizes a shear that satisfies
the recovery criterion. Its arithmetic approximation has arbitrarily small
displacement on the pair of recorded states.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Chain

open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.NumberTheory.Transcendence.Schanuel.Calibration MatrixModels Pairing Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable {d L : ℕ}

section Words

lemma exists_matrix {A : Type} [CommRing A] (v : I d → I d → A)
    (h : ∀ k, HasLeadingUnitAt k (v k)) :
    ∃ g : GL (I d) A, ∀ k, g.val.col k = v k := by
  let M := (Matrix.of v).transpose
  have t : M.BlockTriangular id := fun _ k hk ↦ (h k).2 _ hk
  have u : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular t]
    exact IsUnit.prod_iff.mpr fun k _ ↦ (h k).1
  exact ⟨u.unit, fun _ ↦ rfl⟩

variable [Fact L.Prime] [HasMatrixPermutationModels] {b : ℕ}

lemma shear (T : Type) [Finite T] (v : I d → Wire L b (I d))
    (h : ∀ k, HasLeadingUnitAt k (v k)) :
    Function.Bijective (fun z ↦
      (z.1, (liftPair T (charge L (∑ k, pay k (v k))) z).1)) := by
  obtain ⟨g,hg⟩ := exists_matrix v h
  apply Finite.injective_iff_bijective.mp
  rintro ⟨x,y⟩ ⟨u,w⟩ h
  obtain rfl : x = u := congrArg Prod.fst h
  refine Prod.ext rfl (funext fun t ↦ ?_)
  have e : (charge L (∑ k, pay k (v k)) (x t, y t)).1 =
      (charge L (∑ k, pay k (v k)) (x t, w t)).1 := congrFun (congrArg Prod.snd h) t
  simpa [charge_apply, Finset.sum_apply, ← hg, total_pay_col] using e

def internal : GL (I d) (R L b) →* Equiv.Perm (ComplexDigits b (I d) × ComplexDigits b (I d)) :=
  (MonoidHom.mk' (Equiv.prodCongr (Equiv.refl _)) (fun _ _ ↦ rfl)).comp fly

lemma sandwich (g : GL (I d) (R L b)) (hs : g * g = 1)
    (j : I d) (v : Wire L b (I d)) :
    internal g * cable j v * internal g = cable j (g.val *ᵥ v) := by
  have c : internal g * cable j v = cable j (g.val *ᵥ v) * internal g :=
    fly_cable j v g
  rw [c, mul_assoc, ← map_mul, hs, map_one, mul_one]

end Words

/-! ## Reachability -/

section

variable {ι : Type} {b : ι → ℕ}

/-- Allowed pair permutations with displacement tolerance. -/
abbrev Allows (b : ι → ℕ) (d : ℕ) :=
  ℝ → (∀ i, Equiv.Perm (ComplexDigits (b i) (I d) × ComplexDigits (b i) (I d))) → Prop

/-- Reachability rules to make an blockDilation. -/
structure PermutationReachability (L : ℕ) (u : Filter ι) (ε : ℝ) (A : Allows b d) : Prop where
  congr : ∀ {a P Q}, A a P → (∀ᶠ i in u, P i = Q i) → A a Q
  weaken : ∀ {a b P}, A a P → a ≤ b → A b P
  one : A 0 (fun _ ↦ 1)
  mul : ∀ {a b P Q}, A a P → A b Q → A (a+b) (fun i ↦ P i * Q i)
  basic (k : I d) : A ε (fun _ ↦ cable (L := L) k (Pi.single 0 1))
  spark (j : Fin d) :
    ∃ g : ∀ i, GL (I d) (R L (b i)),
      A ε (fun i ↦ internal (g i)) ∧
      ∀ᶠ i in u, g i * g i = 1 ∧
        ∀ v, HasLeadingUnitAt j.castSucc v → HasLeadingUnitAt j.succ ((g i).val *ᵥ v)

namespace PermutationReachability
variable [Fact L.Prime] [HasMatrixPermutationModels] {u : Filter ι} {ε : ℝ} {A : Allows b d}

lemma reach (f : PermutationReachability L u ε A) (k n : I d) :
    ∃ v : ∀ i, Wire L (b i) (I d),
      A ((2 * (n.val : ℝ) + 1) * ε) (fun i ↦ cable k (v i)) ∧
      ∀ᶠ i in u, HasLeadingUnitAt n (v i) := by
  induction n using Fin.induction with
  | zero =>
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul]
    refine ⟨_, f.basic k, Eventually.of_forall fun _ ↦ ⟨by simp, fun j hj ↦ ?_⟩⟩
    rw [Pi.single_eq_of_ne (ne_of_gt hj)]
  | succ j ih =>
    obtain ⟨v,hv,lv⟩ := ih
    obtain ⟨g,hg,lg⟩ := f.spark j
    refine ⟨fun i ↦ (g i).val *ᵥ v i, ?_, ?_⟩
    · rw [Fin.val_succ, Nat.cast_add, Nat.cast_one,
        show (2 * ((j.val:ℝ)+1) + 1) * ε = ε + (2*j.val+1)*ε + ε by ring]
      apply f.congr (f.mul (f.mul hg hv) hg)
      exact lg.mono fun _ hi ↦ sandwich _ hi.1 ..
    · exact (lg.and lv).mono fun _ hi ↦ hi.1.2 _ hi.2

omit [Fact L.Prime] [HasMatrixPermutationModels] in
lemma combine (f : PermutationReachability L u ε A)
    (v : ∀ _ : I d, ∀ i, Wire L (b i) (I d))
    {c : ℝ} (h : ∀ k, A c (fun i ↦ cable k (v k i))) (s : Finset (I d)) :
    A (s.card * c) (fun i ↦ charge L (∑ k ∈ s, pay k (v k i))) := by
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty, charge_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
      using f.one
  | @insert k s hs ih =>
    simp only [Finset.sum_insert hs, Finset.card_insert_of_notMem hs, Nat.cast_add, Nat.cast_one,
      charge_add]
    rw [add_mul, one_mul, add_comm]
    exact f.mul (h k) ih

lemma signal (f : PermutationReachability L u ε A) (hε : 0 ≤ ε)
    {η : ℝ} (hη : (d+1) * ((2*d+1) * ε) ≤ η) :
    ∃ P, A η P ∧ ∀ᶠ i in u, ∀ (T : Type) [Finite T],
      Function.Bijective (fun z ↦ (z.1, (liftPair T (P i) z).1)) := by
  choose v hv lv using fun k ↦ f.reach k k
  have h (k) : A ((2*d+1) * ε) (fun i ↦ cable k (v k i)) := by
    apply f.weaken (hv k)
    have : k.val ≤ d := Nat.le_of_lt_succ k.isLt
    gcongr
  refine ⟨_, f.weaken (f.combine v h Finset.univ) (by simpa [I] using hη), ?_⟩
  exact (eventually_all.mpr lv).mono fun _ hi T _ ↦ shear T _ hi

end PermutationReachability
end

/-! ## Arithmetic -/

open Presentation Circuit

lemma ideal {ι : Type} {w : ThermalScale ι} {M X : ThermalReg w}
    (p : ∀ i, Equiv.Perm (X i × X i)) {g : (GateSystem.Gate (GateSystem.pair M (GateSystem.pair X X)) (GateSystem.pair M (GateSystem.pair X X)))}
    (hp : ∀ i, Function.Bijective (fun z ↦ (z.1, (p i z).1)))
    (h : PathCalibration.ExpClose w g.mat (fun i ↦ ((Equiv.refl _).prodCongr (p i)).pmat ℂ)) :
    Swap.Ideal M X g := by
  simp only [Equiv.pmat_prodCongr, Equiv.pmat_refl] at h
  obtain ⟨c,hc,e⟩ := h.exp
  exact ⟨c,hc,e.mono fun i hi ↦ ⟨_, hp i, hi⟩⟩

section

variable {p : Plan} {f : SelectedScales p} {E : StateFamily f} {w : Waist p} {M X Y : Rack} {ε δ : ℝ}

def HasStabilizedApproximation (w : Waist p) (M : Rack) (x : Family f E X) (a : ℝ) (P : PermutationFamily f X) : Prop :=
  HasApproximatePermutation w ((Family.cold _ _ M).pack x) a
    (fun i c ↦ (Equiv.refl _).prodCongr (P i c))

namespace HasStabilizedApproximation
variable {x : Family f E X} {P Q : PermutationFamily f X}

lemma congr (h : HasStabilizedApproximation w M x ε P) (eq : ∀ᶠ i in f.V, ∀ c, P i c = Q i c) :
    HasStabilizedApproximation w M x ε Q :=
  HasApproximatePermutation.congr h (eq.mono fun _ hi _ ↦ by rw [hi])

lemma weaken (h : HasStabilizedApproximation w M x ε P) (le : ε ≤ δ) : HasStabilizedApproximation w M x δ P :=
  HasApproximatePermutation.weaken h le

lemma one : HasStabilizedApproximation w M x 0 (fun _ _ ↦ 1) := HasApproximatePermutation.one

lemma mul (h : HasStabilizedApproximation w M x ε P) (k : HasStabilizedApproximation w M x δ Q) :
    HasStabilizedApproximation w M x (ε+δ) (fun i c ↦ P i c * Q i c) := by
  unfold HasStabilizedApproximation at *
  have hh := HasApproximatePermutation.mul h k
  exact hh

lemma intro (h : HasApproximatePermutation w x ε P) : HasStabilizedApproximation w M x ε P :=
  h.watch _

lemma insert (h : HasStabilizedApproximation w M x ε P) (y : Family f E Y) :
    HasStabilizedApproximation w M (y.pack x) ε (fun i c ↦ (Equiv.refl _).prodCongr (P i c)) :=
  HasApproximatePermutation.insert h y

lemma admissiblePair [Swap.RecoveryCriterion] [∀ i s, (E i s).Buffered] (H : ClosedPairs f w E)
    (L : Swap.Lamp X) (hv : L.Valid p)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ s θ,
      dist (x i s θ) (StateLimit.cold (E i s) _) ^ 2 ≤
        dist (L.on p (f.n i) (E i s)) (StateLimit.cold (E i s) _) ^ 2 + ε)
    (h : ∀ η : ℝ, 0 < η → ∃ M P, p.Sized M ∧ HasStabilizedApproximation w M ((L.family f E).pack x) η P ∧
      ∀ᶠ i in f.V, ∀ c, Function.Bijective (fun z ↦ (z.1, (P i c z).1))) :
    H.admissiblePair X x := by
  refine Swap.CanSwap.admissiblePair ⟨hv, hl, fun η hη ↦ ?_⟩ H
  obtain ⟨M,P,size,⟨d,dg,cg,tg⟩,swap⟩ := h η hη
  refine ⟨M,d,size,dg,?_⟩
  filter_upwards [cg,tg,swap] with i cg tg swap s θ
  exact ⟨ideal (P i) swap (tg s θ),cg s θ⟩

end HasStabilizedApproximation
end

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p} {s : MeasurementStage j}

/-- Controlled arithmetic approximations to grade-raising involutions. -/
def HasRaisingSteps (b : MeasurementData s) (L : ℕ) (x : b.Strip (s.words (I d))) (ε : ℝ) (M : Rack) : Prop :=
  ∀ k : Fin d,
    ∃ g : ∀ i, GL (I d) (R L (s.band i)),
      HasStabilizedApproximation s.w M (b.still _ x) ε
        (fun i _ ↦ Equiv.arrowCongr (Equiv.refl _) (fly (g i))) ∧
      ∀ᶠ i in s.f.V, g i * g i = 1 ∧
        ∀ v, HasLeadingUnitAt k.castSucc v → HasLeadingUnitAt k.succ ((g i).val *ᵥ v)

abbrev Ready (b : MeasurementData s) (m : ℕ) (x : b.Strip (s.words (I d))) (M : Rack) :
    Allows s.band d :=
  fun a P ↦ HasStabilizedApproximation s.w M
    ((b.still _ (lampStrip b m d)).pack (b.still _ x)) a
    (fun i c ↦ liftPair (Calibration.Site c) (P i))

variable [HasMatrixPermutationModels] [DigitScale.Facts] [Fact L.Prime] [Recenter.Laws]
variable {q : CyclotomicMarking s L} {b : MeasurementData s} {m : ℕ}
variable (bound : m+d ≤ s.N) {x : b.Strip (s.words (I d))}
variable (hx : b.Records (s.wordsBase _) (mainSeed q m d) x)
include bound hx

set_option maxHeartbeats 720000 in
lemma exists_sequence {ε : ℝ} (he : 0 < ε) {M : Rack} (h : HasRaisingSteps b L x ε M) :
    PermutationReachability L s.f.V ε (Ready b m x M) := by
  unfold Ready
  constructor
  · exact fun h eq ↦ HasStabilizedApproximation.congr h (eq.mono fun _ hi _ ↦ by rw [hi])
  · exact fun h ↦ HasStabilizedApproximation.weaken h
  · simp only [map_one]; exact HasStabilizedApproximation.one
  · intro _ _ _ _ h k
    simp only [map_mul]
    exact HasStabilizedApproximation.mul h k
  · exact fun k ↦ HasStabilizedApproximation.intro (driven_cable bound hx he k)
  · intro j
    obtain ⟨g,hg,lg⟩ := h j
    exact ⟨g, hg.insert (b.still _ (lampStrip b m d)), lg⟩

lemma admissiblePair_of_raisingOperators [Swap.RecoveryCriterion]
    (h : ∀ ε : ℝ, 0 < ε → ∃ M, j.plan.Sized M ∧ HasRaisingSteps b L x ε M) :
    b.H.admissiblePair _ (b.still _ x) := by
  refine HasStabilizedApproximation.admissiblePair b.H (lamp s m d) (valid ..)
    (fun _ he ↦ (length_estimate bound hx he).mono fun _ hi _ _ ↦ hi) ?_
  intro η hη
  let ε : ℝ := η / ((d+1) * (2*d+1))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨M, size, spar⟩ := h ε he
  have near : (d+1) * ((2*d+1) * ε) ≤ η := by
    rw [← mul_assoc, mul_div_cancel₀ η (by positivity)]
  obtain ⟨P,ready,swap⟩ := (exists_sequence bound hx he spar).signal he.le near
  exact ⟨M,fun i c ↦ liftPair (Calibration.Site c) (P i),size,ready,
    swap.mono fun _ hi c ↦ hi (Calibration.Site c)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Chain

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.ChainConstruction
section

/-!
# Initialization of graded Tate profiles

Controlled grade-raising operators realize the permutations required by the recovery
criterion. This proves the recording admissibility condition for graded Tate profiles.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison
open Filter Matrix OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Presentation MatrixModels

section
variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p} {s : MeasurementStage j} {b : MeasurementData s}

lemma TracesWithSmallDisplacement.armed {X M : Rack} {y : b.Strip X} {ε : ℝ} {e}
    (h : TracesWithSmallDisplacement b X M y ε e) :
    Chain.HasStabilizedApproximation s.w M (b.still X y) ε e := by
  obtain ⟨g,d,h⟩ := h
  refine ⟨_,d,h.mono fun _ hi _ _ => hi.1,h.mono fun _ hi _ _ => ?_⟩
  simp only [Equiv.pmat_prodCongr, Equiv.pmat_refl]
  exact hi.2

end

theorem TateChainInitialization.of_raisingOperators [RaisingOperators] [Swap.RecoveryCriterion]
    [HasMatrixPermutationModels] [DigitScale.Facts] : TateChainInitialization where
  start := by
    intro p _ _ j s _ b L _ q m d bound y h
    refine Chain.admissiblePair_of_raisingOperators bound h ?_
    intro ε he
    obtain ⟨M,size,hg⟩ := RaisingOperators.make b q m d bound h ε he
    refine ⟨M, size, fun k => ?_⟩
    obtain ⟨g,hg,hstep,ha⟩ := hg k
    exact ⟨g, ha.armed, Eventually.of_forall fun i => ⟨hg i,hstep i⟩⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison

end
