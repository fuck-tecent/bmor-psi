import Mathlib.GroupTheory.Index
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part042MeasurementScales

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.ReadingLattice
section

/-!
# Lattice operations on measured submodules

At a fixed nonnegative level, submodule measurements preserve order, meets and joins.
Images and preimages agree with state transport along the corresponding matrices.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Growth

open LimitState
open scoped Alphabet

variable {ι : Type} {B : ScaledFamily ι} {b : ι → ℕ} {L : ℕ}
variable {I J H K : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype K]

omit [Fintype I] in
lemma lift_columns_sup {A : Type} [CommRing A]
    {M : Matrix I J A} {N : Matrix I H A} {N' : Matrix I K A}
    (h : LinearMap.range M.mulVecLin ≤ LinearMap.range N.mulVecLin ⊔
      LinearMap.range N'.mulVecLin) :
    ∃ u : Matrix H J A, ∃ v : Matrix K J A, N * u + N' * v = M := by
  rw [range_mulVecLin, Submodule.span_le] at h
  have hx (j) : ∃ x y, (N *ᵥ x) + (N' *ᵥ y) = M.col j := by
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.mp (h ⟨j, rfl⟩)
    exact ⟨x, y, e⟩
  choose x y he using hx
  exact ⟨(of x)ᵀ, (of y)ᵀ, Matrix.ext fun i j ↦ congrFun (he j) i⟩

variable [Fact L.Prime] {t : ℝ}

namespace CompatibleRadixScale

section

variable [StateSpace.Facts] (w : CompatibleRadixScale B.toScale b)
include w

lemma maps_approximateAction_of_range_le_sup
    {M : ∀ i, Matrix I J (R L (b i))}
    {N : ∀ i, Matrix I H (R L (b i))} {N' : ∀ i, Matrix I K (R L (b i))}
    (h : ∀ᶠ i in B.U, LinearMap.range (M i).mulVecLin ≤
      LinearMap.range (N i).mulVecLin ⊔ LinearMap.range (N' i).mulVecLin)
    {x : Register B b I} (hx : MapsByApproximateAction N (anchor B _ t) x) (hx' : MapsByApproximateAction N' (anchor B _ t) x) :
    MapsByApproximateAction M (anchor B _ t) x := by
  obtain ⟨u, hu⟩ := eventually_iff_exists_mem.mp (h.mono fun _ hi ↦ lift_columns_sup hi)
  choose! f g e using hu.2
  have hf := hx.mul w (w.maps_approximateAction_of_bounds f le_rfl le_rfl)
  have hg := hx'.mul w (w.maps_approximateAction_of_bounds g le_rfl le_rfl)
  exact (hf.add w hg).congr (eventually_iff_exists_mem.mpr ⟨u, hu.1, e⟩)

lemma matrixImage_anchor_le
    {M : ∀ i, Matrix I J (R L (b i))}
    {N : ∀ i, Matrix I H (R L (b i))}
    (h : ∀ᶠ i in B.U, LinearMap.range (M i).mulVecLin ≤ LinearMap.range (N i).mulVecLin)
    (l t : ℝ) :
    matrixImage M l (anchor B _ t) ≤ matrixImage N l (anchor B _ t) :=
  (w.maps_approximateAction_of_range_le_sup (h.mono (fun _ hi ↦ hi.trans le_sup_left))
    (w.maps_approximateAction_matrixImage N _ _) (w.maps_approximateAction_matrixImage N _ _)).matrixImage_le (le_back (w.quasi_approximateAction _) _ _)

variable [HasSubmoduleCharts]

lemma reading_eq_matrixImage
    (P : ∀ i, Port L (b i) I) (M : ∀ i, Matrix I J (R L (b i)))
    (h : ∀ᶠ i in B.U, LinearMap.range (M i).mulVecLin = P i) (ht : 0 ≤ t) :
    reading B P t = matrixImage M 0 (anchor B _ t) := by
  rw [w.reading_eq_gen _ ht]
  apply le_antisymm <;> apply w.matrixImage_anchor_le <;> filter_upwards [h] with i hi
  all_goals rw [range_portGen, hi]

lemma reading_range (M : ∀ i, Matrix I J (R L (b i))) (ht : 0 ≤ t) :
    reading B (fun i ↦ LinearMap.range (M i).mulVecLin) t = matrixImage M 0 (anchor B _ t) :=
  w.reading_eq_matrixImage _ M (.of_forall fun _ ↦ rfl) ht

lemma reading_mono {P Q : ∀ i, Port L (b i) I} (ht : 0 ≤ t)
    (h : ∀ᶠ i in B.U, P i ≤ Q i) :
    reading B P t ≤ reading B Q t := by
  rw [w.reading_eq_gen _ ht, w.reading_eq_gen _ ht]
  exact w.matrixImage_anchor_le (by simpa only [range_portGen]) _ _

lemma reading_congr {P Q : ∀ i, Port L (b i) I} (ht : 0 ≤ t)
    (h : ∀ᶠ i in B.U, P i = Q i) :
    reading B P t = reading B Q t :=
  le_antisymm (w.reading_mono ht (h.mono fun _ e ↦ e.le))
    (w.reading_mono ht (h.mono fun _ e ↦ e.ge))

variable (L I) in
lemma reading_bot (ht : 0 ≤ t) :
    reading B (fun i ↦ (⊥ : Port L (b i) I)) t = anchor B _ 0 := by
  apply le_antisymm _ (w.reading_band _ ht).lower
  rw [w.reading_eq_matrixImage _ (fun _ ↦ (0 : Matrix I I _))
    (.of_forall fun _ ↦ by rw [mulVecLin_zero, LinearMap.range_zero]) ht]
  exact (MapsByApproximateAction.zero L _ _).matrixImage_le le_rfl

variable (L I) in
lemma reading_top (ht : 0 ≤ t) :
    reading B (fun i ↦ (⊤ : Port L (b i) I)) t = anchor B _ t := by
  classical
  rw [w.reading_eq_matrixImage _ (fun _ ↦ (1 : Matrix I I _))
    (.of_forall fun _ ↦ by rw [mulVecLin_one, LinearMap.range_id]) ht]
  exact w.matrixImage_one L (anchor_mono ht)

lemma reading_sup (P Q : ∀ i, Port L (b i) I) (ht : 0 ≤ t) :
    reading B (fun i ↦ P i ⊔ Q i) t = reading B P t ⊔ reading B Q t := by
  apply le_antisymm _
    (sup_le (w.reading_mono ht (.of_forall fun _ ↦ le_sup_left))
      (w.reading_mono ht (.of_forall fun _ ↦ le_sup_right)))
  rw [w.reading_eq_gen _ ht]
  apply MapsByApproximateAction.matrixImage_le _ ((w.reading_band P ht).lower.trans le_sup_left)
  rw [w.reading_eq_gen P ht, w.reading_eq_gen Q ht]
  exact w.maps_approximateAction_of_range_le_sup
    (.of_forall fun i ↦ by rw [range_portGen, range_portGen, range_portGen])
    ((w.maps_approximateAction_matrixImage _ _ _).weaken le_rfl le_sup_left)
    ((w.maps_approximateAction_matrixImage _ _ _).weaken le_rfl le_sup_right)

lemma matrixImage_reading (M : ∀ i, Matrix I J (R L (b i)))
    (P : ∀ i, Port L (b i) J) (ht : 0 ≤ t) :
    matrixImage M 0 (reading B P t) =
      reading B (fun i ↦ (P i).map (M i).mulVecLin) t := by
  rw [w.reading_eq_gen P ht, ← w.matrixImage_mul]
  refine (w.reading_eq_matrixImage _ _ (.of_forall fun i ↦ ?_) ht).symm
  rw [mulVecLin_mul, LinearMap.range_comp, range_portGen]

lemma maps_approximateAction_reading (M : ∀ i, Matrix I J (R L (b i)))
    {P : ∀ i, Port L (b i) J} {Q : ∀ i, Port L (b i) I}
    (h : ∀ᶠ i in B.U, (P i).map (M i).mulVecLin ≤ Q i) (ht : 0 ≤ t) :
    MapsByApproximateAction M (reading B P t) (reading B Q t) := by
  rw [← w.matrixImage_le (w.reading_band Q ht).lower, w.matrixImage_reading M P ht]
  exact w.reading_mono ht h

lemma relabel_reading [DecidableEq I] [HasMatrixPermutationModels]
    (g : ∀ i, GL I (R L (b i))) (P : ∀ i, Port L (b i) I) (ht : 0 ≤ t) :
    relabel (fun i ↦ fly (g i)) (reading B P t) =
      reading B (fun i ↦ (P i).map (g i).val.mulVecLin) t := by
  rw [w.relabel_fly_eq_matrixImage _ (w.reading_band _ ht).lower, w.matrixImage_reading _ _ ht]

end
end CompatibleRadixScale

/-! ## Cardinality -/

section

variable {A X Y : Type*} [Ring A] [AddCommGroup X] [Module A X]
  [AddCommGroup Y] [Module A Y]

private lemma rel_card (P Q : Submodule A X) :
    Nat.card ↥(P ⊓ Q) * P.toAddSubgroup.relIndex Q.toAddSubgroup = Nat.card Q := by
  have h := AddSubgroup.relIndex_mul_relIndex ⊥
    (P.toAddSubgroup ⊓ Q.toAddSubgroup) Q.toAddSubgroup bot_le inf_le_right
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.inf_relIndex_right,
    AddSubgroup.relIndex_bot_left] at h
  exact h

lemma card_modular (P Q : Submodule A X) :
    Nat.card ↥(P ⊓ Q) * Nat.card ↥(P ⊔ Q) = Nat.card P * Nat.card Q := by
  have h := rel_card P (P ⊔ Q)
  rw [inf_eq_left.mpr le_sup_left, Submodule.sup_toAddSubgroup,
    AddSubgroup.relIndex_sup_left] at h
  rw [← h, mul_left_comm, rel_card]

lemma card_transfer (f : X →ₗ[A] Y) (P : Submodule A X) (Q : Submodule A Y) :
    Nat.card ↥(P ⊓ Q.comap f) * Nat.card (P.map f) =
      Nat.card P * Nat.card ↥(P.map f ⊓ Q) := by
  have e : (Q.comap f).toAddSubgroup.relIndex P.toAddSubgroup =
      Q.toAddSubgroup.relIndex (P.map f).toAddSubgroup :=
    AddSubgroup.relIndex_comap Q.toAddSubgroup f.toAddMonoidHom P.toAddSubgroup
  rw [inf_comm P, inf_comm (P.map f), ← rel_card Q (P.map f), ← rel_card (Q.comap f) P, e]
  ac_rfl

end

private lemma log_pair {X Y X' Y' : Type} [Finite X] [Finite Y] [Finite X'] [Finite Y']
    [Nonempty X] [Nonempty Y] [Nonempty X'] [Nonempty Y']
    (h : Nat.card X * Nat.card Y = Nat.card X' * Nat.card Y') :
    2 * Real.log (Nat.card X) + 2 * Real.log (Nat.card Y) =
      2 * Real.log (Nat.card X') + 2 * Real.log (Nat.card Y') := by
  rw [← mul_add, ← Real.log_mul, ← mul_add, ← Real.log_mul,
    ← Nat.cast_mul, ← Nat.cast_mul, h] <;>
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

lemma volumeHt_modular (s : Scale ι) (P Q : ∀ i, Port L (b i) I) :
    volumeHt s (fun i ↦ P i ⊓ Q i) + volumeHt s (fun i ↦ P i ⊔ Q i) =
      volumeHt s P + volumeHt s Q := by
  unfold volumeHt
  rw [← Scale.eval_add, ← Scale.eval_add]
  exact s.eval_congr (.of_forall fun i ↦ log_pair (card_modular _ _))

lemma volumeHt_transfer (s : Scale ι)
    (f : ∀ i, Wire L (b i) I →ₗ[R L (b i)] Wire L (b i) J)
    (P : ∀ i, Port L (b i) I) (Q : ∀ i, Port L (b i) J) :
    volumeHt s (fun i ↦ P i ⊓ (Q i).comap (f i)) +
        volumeHt s (fun i ↦ (P i).map (f i)) =
      volumeHt s P + volumeHt s (fun i ↦ (P i).map (f i) ⊓ Q i) := by
  unfold volumeHt
  rw [← Scale.eval_add, ← Scale.eval_add]
  exact s.eval_congr (.of_forall fun i ↦ log_pair (card_transfer _ _ _))

namespace CompatibleRadixScale

variable [StateSpace.Facts] (w : CompatibleRadixScale B.toScale b)
include w

lemma v_transfer (M : ∀ i, Matrix J I (R L (b i)))
    {x : Register B b I} {y : Register B b J} {l u : ℝ}
    (hx : x ≤ anchor B _ u) (hy : anchor B _ l ≤ y) :
    (x ⊓ matrixPreimage M u y).length + (matrixImage M l x).length =
      x.length + (matrixImage M l x ⊓ y).length := by
  rw [length_inf, length_inf]
  unfold matrixPreimage matrixImage
  rw [← defect_via_forward (w.quasi_approximateAction _) _ hx, ← defect_via_back (w.quasi_approximateAction _) hy]
  abel

variable [HasSubmoduleCharts]

lemma reading_inf (P Q : ∀ i, Port L (b i) I) (ht : 0 ≤ t) :
    reading B (fun i ↦ P i ⊓ Q i) t = reading B P t ⊓ reading B Q t := by
  apply LimitState.eq_of_length_le
  · exact le_inf (w.reading_mono ht (.of_forall fun _ ↦ inf_le_left))
      (w.reading_mono ht (.of_forall fun _ ↦ inf_le_right))
  · apply le_of_eq
    apply add_right_cancel (b := (reading B P t ⊔ reading B Q t).length)
    rw [LimitState.valuation, ← w.reading_sup P Q ht]
    simp_rw [w.length_reading, ← mul_add]
    rw [volumeHt_modular]

lemma matrixPreimage_reading (M : ∀ i, Matrix J I (R L (b i)))
    (Q : ∀ i, Port L (b i) J) (ht : 0 ≤ t) :
    matrixPreimage M t (reading B Q t) =
      reading B (fun i ↦ (Q i).comap (M i).mulVecLin) t := by
  symm
  apply LimitState.eq_of_length_le
  · rw [w.le_matrixPreimage (w.reading_band _ ht).upper]
    exact w.maps_approximateAction_reading _ (.of_forall fun _ ↦ Submodule.map_comap_le _ _) ht
  · let P : ∀ i, Port L (b i) I := fun _ ↦ ⊤
    have le : matrixPreimage M t (reading B Q t) ≤ reading B P t :=
      ((w.band_matrixPreimage M (w.reading_band Q ht)).upper).trans_eq (w.reading_top _ _ ht).symm
    apply le_of_eq
    apply add_right_cancel (b := (matrixImage M 0 (reading B P t)).length)
    rw [← inf_eq_right.mpr le,
      w.v_transfer _ (w.reading_band P ht).upper (w.reading_band Q ht).lower,
      w.matrixImage_reading _ _ ht, ← w.reading_inf _ _ ht]
    simp_rw [w.length_reading, ← mul_add]
    rw [← volumeHt_transfer B.toScale (fun i ↦ (M i).mulVecLin) P Q]
    simp only [P, top_inf_eq]

end CompatibleRadixScale
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.SubmoduleValuation
section

/-!
# A valuation pairing on states and submodules

Pair a unit-band state with a submodule using the length of the meet with its
measurement. Prove monotonicity, supermodularity and comparison under injective
transport.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Growth

open LimitState
open scoped Alphabet

variable {ι : Type} {L : ℕ} {b : ι → ℕ}
  {I J : Type} [Fintype I] [Fintype J]

namespace CompatibleRadixScale

/-! ## Real quantities -/

lemma real_width {s : Scale ι} (w : CompatibleRadixScale s b) (I : Type) [Fintype I] :
    ∃ v : ℝ, s.eval (fun i ↦ width (ComplexDigits (b i) I)) = algebraMap ℝ _ v := by
  obtain ⟨t, ht⟩ := w.lim
  refine ⟨Nat.card I * (2*t*Real.log 2), s.eval_tendsto_iff.mpr ?_⟩
  refine (((ht.const_mul 2).mul_const _).const_mul _).congr fun i ↦ ?_
  rw [ComplexDigits.width_eq]
  ring

section

variable {B : ScaledFamily ι} [StateSpace.Facts] (w : CompatibleRadixScale B.toScale b)
include w

lemma real_length (x : Register B b I) :
    algebraMap ℝ _ x.length.toReal = x.length := by
  obtain ⟨l, u, hx⟩ := x.exists_band
  obtain ⟨v, hv⟩ : ∃ v : ℝ,
      B.mass (fun i ↦ ComplexDigits (b i) I) = algebraMap ℝ _ v := w.real_width I
  have hl := length_mono hx.lower
  have hu := length_mono hx.upper
  rw [length_anchor, hv, ← map_mul] at hl hu
  exact (trim_bounded hl hu).symm

lemma real_valAt (x : Register B b I) (P : ∀ i, Port L (b i) I) :
    algebraMap ℝ _ (valAt x P) = (x ⊓ reading B P 1).length :=
  w.real_length _

lemma valAt_mono_left {x y : Register B b I} (h : x ≤ y) (P : ∀ i, Port L (b i) I) :
    valAt x P ≤ valAt y P := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  rw [w.real_valAt, w.real_valAt]
  exact length_mono (inf_le_inf_right _ h)

lemma valAt_le_length (x : Register B b I) (P : ∀ i, Port L (b i) I) :
    valAt x P ≤ x.length.toReal := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  rw [w.real_valAt, w.real_length]
  exact length_mono inf_le_left

end

variable [Fact L.Prime]

lemma real_portVolume {s : Scale ι} (w : CompatibleRadixScale s b) (P : ∀ i, Port L (b i) I) :
    algebraMap ℝ _ (portVolume s P) = volumeHt s P := by
  have hlo : algebraMap ℝ _ 0 ≤ volumeHt s P := by
    rw [map_zero]
    exact s.eval_nonneg (.of_forall fun _ ↦ mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
  obtain ⟨v, hv⟩ := w.real_width I
  have hhi : volumeHt s P ≤ algebraMap ℝ _ v := by
    rw [← hv]
    apply s.eval_mono
    refine .of_forall fun i ↦ ?_
    rw [width, show (2 : ℝ) = ↑(2 : ℕ) by simp, ← Real.log_pow]
    apply Real.log_le_log
    · have : 0 < Nat.card (P i) := Nat.card_pos
      positivity
    · rw [← Nat.cast_pow, Nat.cast_le, Nat.card_fun, Nat.card_prod, Nat.card_zmod]
      rw [← sq, pow_right_comm]
      have h : Nat.card (P i) ≤ Nat.card (Wire L (b i) I) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
      rw [card_wire] at h
      exact Nat.pow_le_pow_left (h.trans (Nat.pow_le_pow_left (pow_depth_le ..) _)) _
  exact (trim_bounded hlo hhi).symm

end CompatibleRadixScale

omit [Fintype I] in
lemma volumeHt_congr {s : Scale ι}
    {P P' : ∀ i, Port L (b i) I} (h : ∀ᶠ i in s.U, P i = P' i) :
    volumeHt s P = volumeHt s P' :=
  s.eval_congr (h.mono fun _ hi ↦ by rw [hi])

omit [Fintype I] in
lemma portVolume_congr {s : Scale ι}
    {P P' : ∀ i, Port L (b i) I} (h : ∀ᶠ i in s.U, P i = P' i) :
    portVolume s P = portVolume s P' :=
  congrArg RealGerm.toReal (volumeHt_congr h)

omit [Fintype I] in
lemma volumeHt_bot (s : Scale ι) :
    volumeHt s (fun i ↦ (⊥ : Port L (b i) I)) = 0 := by simp [volumeHt]

omit [Fintype I] in
lemma portVolume_bot (s : Scale ι) :
    portVolume s (fun i ↦ (⊥ : Port L (b i) I)) = 0 := by
  rw [portVolume, volumeHt_bot, ← map_zero (algebraMap ℝ _), RealGerm.toReal_ofReal]

namespace CompatibleRadixScale

variable [Fact L.Prime]

lemma tendsto_portVolume {s : Scale ι} (w : CompatibleRadixScale s b) (P : ∀ i, Port L (b i) I) :
    Tendsto (fun i ↦ s.weight i * (2 * Real.log (Nat.card (P i)))) s.U
      (𝓝 (portVolume s P)) :=
  s.eval_tendsto_iff.mp (w.real_portVolume P).symm

variable {B : ScaledFamily ι} [StateSpace.Facts] [HasSubmoduleCharts]
  {x : Register B b I} {y : Register B b J}
  {P P' : ∀ i, Port L (b i) I} {Q : ∀ i, Port L (b i) J}
  {M : ∀ i, Matrix J I (R L (b i))}
variable (w : CompatibleRadixScale B.toScale b)
include w

lemma valAt_mono (x : Register B b I) (h : ∀ᶠ i in B.U, P i ≤ P' i) :
    valAt x P ≤ valAt x P' := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  rw [w.real_valAt, w.real_valAt]
  exact length_mono (inf_le_inf_left _ (w.reading_mono zero_le_one h))

lemma valAt_congr (x : Register B b I) (h : ∀ᶠ i in B.U, P i = P' i) :
    valAt x P = valAt x P' :=
  le_antisymm (w.valAt_mono x (h.mono fun _ hi ↦ hi.le))
    (w.valAt_mono x (h.mono fun _ hi ↦ hi.ge))

variable (L) in
lemma valAt_bot (hx : x.Band 0 1) :
    valAt x (fun i ↦ (⊥ : Port L (b i) I)) = 0 := by
  apply (algebraMap_strictMono (RealGerm B.U)).injective
  rw [w.real_valAt, w.reading_bot _ _ zero_le_one, inf_eq_right.mpr hx.lower,
    length_anchor, map_zero, zero_mul]

variable (L) in
lemma valAt_top (hx : x.Band 0 1) :
    valAt x (fun i ↦ (⊤ : Port L (b i) I)) = x.length.toReal := by
  rw [valAt, w.reading_top _ _ zero_le_one, inf_eq_left.mpr hx.upper]

lemma valAt_nonneg (hx : x.Band 0 1) (P : ∀ i, Port L (b i) I) :
    0 ≤ valAt x P :=
  (w.valAt_bot L hx).ge.trans (w.valAt_mono _ (.of_forall fun _ ↦ bot_le))

lemma valAt_le_volume (x : Register B b I) (P : ∀ i, Port L (b i) I) :
    valAt x P ≤ portVolume B.toScale P := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  rw [w.real_valAt, w.real_portVolume, ← w.length_reading_one]
  exact length_mono inf_le_right

lemma valAt_super (x : Register B b I) (P P' : ∀ i, Port L (b i) I) :
    valAt x P + valAt x P' ≤
      valAt x (fun i ↦ P i ⊓ P' i) + valAt x (fun i ↦ P i ⊔ P' i) := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  simp_rw [map_add, w.real_valAt]
  rw [w.reading_sup _ _ zero_le_one, w.reading_inf _ _ zero_le_one, ← LimitState.valuation]
  apply add_le_add
  · exact length_mono <| le_inf (inf_le_left.trans inf_le_left)
      (inf_le_inf inf_le_right inf_le_right)
  · exact length_mono <| sup_le (inf_le_inf_left _ le_sup_left)
      (inf_le_inf_left _ le_sup_right)

lemma valAt_diff_le (x : Register B b I) (h : ∀ᶠ i in B.U, P i ≤ P' i) :
    valAt x P' - valAt x P ≤ portVolume B.toScale P' - portVolume B.toScale P := by
  apply (algebraMap_strictMono (RealGerm B.U)).le_iff_le.mp
  simp_rw [map_sub, w.real_valAt, w.real_portVolume, ← w.length_reading_one]
  have d := D_mono_left (w.reading_mono zero_le_one h) x
  rw [D_via_inf, D_via_inf, inf_comm _ x, inf_comm _ x] at d
  linarith

lemma valAt_relabel [HasMatrixPermutationModels] [DecidableEq I]
    (g : ∀ i, GL I (R L (b i))) (x : Register B b I) (P : ∀ i, Port L (b i) I) :
    valAt (relabel (fun i ↦ fly (g i)) x)
        (fun i ↦ (P i).map (g i).val.mulVecLin) = valAt x P := by
  rw [valAt, ← w.relabel_reading g P zero_le_one, ← relabel_inf (w.qiso_fly g),
    length_relabel (w.qiso_fly g), valAt]

lemma valAt_matrixPreimage (M : ∀ i, Matrix J I (R L (b i)))
    (hy : y.Band 0 1) (P : ∀ i, Port L (b i) I) :
    valAt (matrixPreimage M 1 y) P =
      valAt y (fun i ↦ (P i).map (M i).mulVecLin) +
        portVolume B.toScale (fun i ↦ P i ⊓ LinearMap.ker (M i).mulVecLin) := by
  apply (algebraMap_strictMono (RealGerm B.U)).injective
  rw [map_add, w.real_valAt, w.real_valAt, w.real_portVolume, inf_comm, inf_comm y]
  have h := w.v_transfer M (w.reading_band_one P).upper hy.lower
  rw [w.matrixImage_reading M P zero_le_one, w.length_reading_one, w.length_reading_one] at h
  have v := volumeHt_transfer B.toScale (fun i ↦ (M i).mulVecLin) P (fun _ ↦ ⊥)
  simp only [Submodule.comap_bot, inf_bot_eq, volumeHt_bot, add_zero] at v
  rw [← v] at h
  apply (add_right_cancel (b := volumeHt B.toScale (fun i ↦ (P i).map (M i).mulVecLin)))
  rw [h]
  abel

lemma valAt_matrixPreimage_of_injective
    (hM : ∀ᶠ i in B.U, Function.Injective (M i).mulVecLin)
    (hy : y.Band 0 1) (P : ∀ i, Port L (b i) I) :
    valAt (matrixPreimage M 1 y) P = valAt y (fun i ↦ (P i).map (M i).mulVecLin) := by
  rw [w.valAt_matrixPreimage _ hy, portVolume_congr (P' := fun _ ↦ ⊥) ?_, portVolume_bot, add_zero]
  exact hM.mono fun i hi ↦ by rw [LinearMap.ker_eq_bot.mpr hi, inf_bot_eq]

lemma valAt_le_of_injective
    (hM : ∀ᶠ i in B.U, Function.Injective (M i).mulVecLin)
    (hx : x.Band 0 1) (hy : y.Band 0 1) (h : MapsByApproximateAction M x y) (P : ∀ i, Port L (b i) I) :
    valAt x P ≤ valAt y (fun i ↦ (P i).map (M i).mulVecLin) :=
  (w.valAt_mono_left (h.le_matrixPreimage hx.upper) P).trans_eq (w.valAt_matrixPreimage_of_injective hM hy P)

lemma length_matrixPreimage_of_injective
    (hM : ∀ᶠ i in B.U, Function.Injective (M i).mulVecLin) (hy : y.Band 0 1) :
    (matrixPreimage M 1 y).length.toReal = valAt y (fun i ↦ LinearMap.range (M i).mulVecLin) := by
  rw [← w.valAt_top L (w.band_matrixPreimage M hy), w.valAt_matrixPreimage_of_injective hM hy]
  simp

lemma length_le_of_injective
    (hM : ∀ᶠ i in B.U, Function.Injective (M i).mulVecLin)
    (hx : x.Band 0 1) (hy : y.Band 0 1) (h : MapsByApproximateAction M x y) :
    x.length.toReal ≤ valAt y (fun i ↦ LinearMap.range (M i).mulVecLin) := by
  rw [← w.valAt_top L hx]
  exact (w.valAt_le_of_injective hM hx hy h _).trans_eq (by simp)

lemma valAt_matrixImage
    (M : ∀ i, Matrix J I (R L (b i)))
    (hx : x.Band 0 1) (Q : ∀ i, Port L (b i) J) :
    valAt (matrixImage M 0 x) Q =
      valAt x (fun i ↦ (Q i).comap (M i).mulVecLin) -
        valAt x (fun i ↦ LinearMap.ker (M i).mulVecLin) := by
  have h (Q : ∀ i, Port L (b i) J) :
      valAt x (fun i ↦ (Q i).comap (M i).mulVecLin) + (matrixImage M 0 x).length.toReal =
        x.length.toReal + valAt (matrixImage M 0 x) Q := by
    apply (algebraMap_strictMono (RealGerm B.U)).injective
    rw [map_add, map_add, w.real_valAt, w.real_valAt, w.real_length, w.real_length,
      ← w.matrixPreimage_reading M Q zero_le_one]
    exact w.v_transfer M hx.upper (w.reading_band_one Q).lower
  have h0 := h (fun _ ↦ ⊥)
  rw [w.valAt_bot _ (w.band_matrixImage M hx)] at h0
  simp only [Submodule.comap_bot] at h0
  linarith [h Q]

end CompatibleRadixScale
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end
end
