import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part057Measurement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part063MatrixAction
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part067Packing
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part010RadixEnumeration
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part028CalibratedStageProof

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.ShiftedMeasurements
section

/-!
# Step bounds for shifted measurements

A constant-weight profile of degree zero has the step measurement at its shifted radius.
The uniform weight bound gives an upper step bound for the full family of profiles.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Growth

open MovingFlags WeightCut LimitState
open scoped Alphabet

local instance fieldbpd108p0 : OAI.projectionType (@DigitScale.Facts.of_estimates) := @DigitScale.Facts.of_estimates

variable {ι I : Type}

/-- Normalization and sufficient radius. -/
structure Fits (B : ScaledFamily ι) (K : LogScale B.U) (N r : ℕ) : Prop where
  two_le : ∀ i, 2 ≤ K.height i
  weight_eq : ∀ i, B.weight i = (Real.log (K.height i))⁻¹
  big : 2 * N ≤ r

namespace Fits

variable {B : ScaledFamily ι} {K : LogScale B.U} {N r : ℕ}
variable (h : Fits B K N r)
include h

/-- Auxiliary mantle with the same batch and normalization. -/
abbrev mantle : DigitScale ι where
  toScaledFamily := B
  K := K
  two_le := h.two_le
  weight_eq := h.weight_eq
  N i := ⌈K.height i * K.height i⌉₊
  deep c := (K.grows.eventually (eventually_ge_atTop c)).mono fun i hi ↦
    (mul_le_mul_of_nonneg_right hi ((by norm_num : (0:ℝ) ≤ 2).trans (h.two_le i))).trans
      (Nat.le_ceil _)

lemma width : CompatibleRadixScale B.toScale (screen K r) := by
  refine ⟨h.mantle.weight_tendsto, 2 * r / Real.log 2, ?_⟩
  refine (((band_tendsto r).comp K.grows).div_const _).congr fun i ↦ ?_
  dsimp only [Function.comp]
  rw [div_right_comm, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne',
    h.weight_eq i, div_eq_inv_mul]

lemma mass_radius (s : ℕ) (I : Type) [Fintype I] :
    B.mass (fun i ↦ ComplexDigits (radius s (K.height i)) I) =
      algebraMap ℝ _ (Fintype.card I * (2 * (s : ℝ))) := by
  rw [ScaledFamily.mass, Scale.eval_tendsto_iff]
  refine ((((radius_tendsto s).comp K.grows).const_mul 2).const_mul _).congr fun i ↦ ?_
  rw [h.weight_eq i, ComplexDigits.width_eq, Nat.card_eq_fintype_card]
  dsimp only [Function.comp_apply]
  ring

end Fits

/-! ## Binary shift argument -/

section

private lemma portion {n s p d : ℕ} (ds : s + d = p) (dn : p + d ≤ n) (x : Bits n) :
    Bits.place 0 (n-s)
      (Bits.cut 0 d (Bits.cut p (n-p) (((2:ℤ)^d) • x))) +
      Bits.place d (n-s) (Bits.cut p (n-p) x) =
      Bits.cut s (n-s) x := by
  have key : Bits.cut p d (((2:ℤ)^d) • x) = Bits.cut s d x := by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    rw [zsmul_eq_mul, ← Int.cast_mul, Bits.cut_intCast dn, Bits.cut_intCast (by omega)]
    subst p
    rw [pow_add, mul_comm ((2:ℤ)^s), Int.mul_ediv_mul_of_pos _ _ (by positivity)]
  have h := Bits.stitch d (Bits.cut s (n-s) x)
  rw [show n-s-d = n-p by omega, Bits.cut_cut _ _ _ (by omega),
    Bits.cut_cut _ _ _ (by omega), add_zero, ds] at h
  rw [Bits.cut_cut _ _ _ (by omega), add_zero, key]
  exact h

/-- If above the marker and also accepting the marker via dyadic
shift, a tray dominates a lower-cut marker. -/
lemma two_images [StateSpace.Facts] (M : DigitScale ι) [Finite I]
    {n : ι → ℕ} {x : Register M.toScaledFamily n I}
    (s d p : ι → ℕ)
    (ds : ∀ i, s i + d i = p i)
    (dn : ∀ i, p i + d i ≤ n i)
    (id_le : Register.step M.toScaledFamily n I p ≤ x)
    (shift_map : LimitState.Map (fun i z ↦ ((2:ℤ) ^ d i) • z)
      x (Register.step M.toScaledFamily n I p)) :
    Register.step M.toScaledFamily n I s ≤ x := by
  have cut := Register.map_step_cut M n I p
  refine Register.step_le.mpr ⟨(Register.band_step ..).lower.trans id_le, ?_⟩
  have left := (map_anchor (M.quasi_place d 0 (n-s) I) 1).comp
    ((map_anchor (M.quasi_cut (n-p) 0 d I) 1).comp (cut.comp shift_map))
  have right := (map_anchor (M.quasi_place (n-p) d (n-s) I) 1).comp (cut.mono_left id_le)
  apply (left.add right).congr
  exact fun i z ↦ funext fun _ ↦ Prod.ext (portion (ds i) (dn i) _) (portion (ds i) (dn i) _)

end

/-! ## Shifted lamp -/

variable [Fintype I] [DecidableEq I]

variable (I) in
def peak (u : Ultrafilter ι) (v : ℕ) : Profile u I :=
  { paired (fun _ ↦ 0) 1 with wt := fun _ ↦ v }

section

variable {u : Ultrafilter ι} {K S : LogScale u} {X : Profile u I} {N v : ℕ}

lemma peak_tame (hv : v ≤ N) : (peak I u v).Tame K S N :=
  ⟨fun _ ↦ hv, fun _ ↦ Nat.zero_le _, fun _ ↦ Nat.zero_le _, LogScale.All.sub_one.toMild,
    LogScale.All.sub_one.toMild, LogScale.All.sub_one, LogScale.All.sub_one, by
      intro i j h
      simp [peak] at h⟩

lemma arrow_peak (h : ∀ i, X.wt i ≤ v) :
    X.Arrow K S (peak I u v) 1 :=
  ⟨LogScale.All.sub_one, by intro i j hij; specialize h j; simp [peak] at hij; omega,
    fun _ _ hij ↦ (Nat.not_lt_zero _ hij).elim, fun _ _ hij ↦ (Nat.not_lt_zero _ hij).elim⟩

private lemma arrow_shift :
    (peak I u 0).ScaledArrow (dial K) S (peak I u v)
      (matrixGerm u (fun i ↦ diagonal (fun _ ↦ 2 ^ radius v (K.height i)))) := by
  refine ⟨?_, fun _ _ hij ↦ (Nat.not_lt_zero _ hij).elim,
    fun _ _ hij ↦ (Nat.not_lt_zero _ hij).elim⟩
  suffices (dial K).turn (fun _ : I ↦ 0) (fun _ : I ↦ v)
      ((matrixGerm u (fun i ↦ diagonal (fun _ ↦ 2 ^ radius v (K.height i)))).map (glow u))
      = 1 by
    exact this.symm ▸ LogScale.All.sub_one
  ext i j
  simp only [WeightScale.turn_apply, Matrix.map_apply, matrixGerm_apply, diagonal_apply, pow_zero,
    mul_one, Matrix.one_apply]
  split
  · have e : glow u (seqGerm u (fun i ↦ 2 ^ radius v (K.height i))) =
        (dial K).base.val ^ v := by
      rw [dial_pow]
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun i ↦ by simp
    rw [e, ← mul_pow, Units.inv_mul, one_pow]
  · rw [show seqGerm u (fun _ ↦ (0 : ℤ)) = 0 from rfl, map_zero, mul_zero]

end

namespace Fits

variable [StateSpace.Facts] {B : ScaledFamily ι} {K S : LogScale B.U} {N r : ℕ} {η : ℝ}
variable (h : Fits B K N r) (F : Measurement B K S N r η)
variable {d : WeightScale K} {v : ℕ} {X : Profile B.U I}
include h

variable (I) in
lemma peak_eq (hv : v ≤ N) :
    F.x (peak I B.U v) =
      Register.step B (screen K r) I (fun i ↦ radius (r-v) (K.height i)) := by
  have hvr : v ≤ r := hv.trans (by have := h.big; omega)
  have lamp : F.x (peak I B.U 0) = _ := F.lamp I
  symm
  apply LimitState.eq_of_length_le
  · apply two_images h.mantle _
      (fun i ↦ radius v (K.height i)) (fun i ↦ radius r (K.height i))
    · intro i; rw [← radius_add, Nat.sub_add_cancel hvr]
    · exact fun _ ↦ Nat.add_le_add_left (radius_mono hvr _) _
    · exact lamp ▸ F.le (peak_tame (Nat.zero_le N)) (peak_tame hv)
        (arrow_peak fun _ ↦ Nat.zero_le v)
    · have m := F.arrowDial (I := I) ((peak_tame (Nat.zero_le N)).dial _)
        ((peak_tame hv).dial _) arrow_shift
      rw [lamp] at m
      apply m.congr
      intro i z
      funext j
      simp [ComplexDigits.iAct_apply, diagonal_apply, ite_smul]
  · apply le_of_eq
    rw [F.length (peak_tame hv), Register.length_step h.mantle]
    have m := h.mass_radius (r + v) I
    have e (i) : radius (r+v) (K.height i) =
        screen K r i - radius (r-v) (K.height i) := by
      have ha := radius_add (r-v) v (K.height i)
      rw [Nat.sub_add_cancel hvr] at ha
      rw [radius_add]
      unfold screen band
      omega
    simp_rw [e] at m
    rw [m]
    simp [Profile.degreeSum, peak, paired]
    ring

lemma le_shift_of_wt (hX : X.ScaledTame d S N)
    (hv : v ≤ N) (hw : ∀ i, X.wt i ≤ v) :
    F.x X ≤ Register.step B (screen K r) I (fun i ↦ radius (r-v) (K.height i)) := by
  rw [← h.peak_eq I F hv]
  exact F.leDial hX ((peak_tame hv).dial _) ((arrow_peak hw).dial _)

lemma le_shift (hX : X.ScaledTame d S N) :
    F.x X ≤ Register.step B (screen K r) I (fun i ↦ radius (r-N) (K.height i)) :=
  h.le_shift_of_wt F hX le_rfl hX.wt_le

lemma shifted (hX : X.ScaledTame d S N)
    (hv : v ≤ N) (hw : ∀ i, X.wt i = v)
    (ha : ∀ i, X.act.degree i = 0) (hd : ∀ i, X.dorm.degree i = 0) :
    F.x X = Register.step B (screen K r) I (fun i ↦ radius (r-v) (K.height i)) := by
  apply LimitState.eq_of_length_le (h.le_shift_of_wt F hX hv (fun i ↦ (hw i).le))
  rw [← h.peak_eq I F hv, F.length (peak_tame hv), F.lengthDial hX]
  simp only [Profile.degreeSum, hw, ha, hd, peak, paired, le_refl]

end Fits
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MatrixTransport
section

/-!
# Transport of states along modular matrices

The approximate label action induces image and preimage operations on limit states. The
image is the least target subject to a prescribed lower bound, and the preimage is the
greatest source subject to a prescribed upper bound.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Growth

open LimitState
open scoped Alphabet

variable {ι : Type} {b : ι → ℕ} {L : ℕ} {I J H : Type}
variable [Fintype I] [Fintype J] [Fintype H]
variable {B : ScaledFamily ι} [StateSpace.Facts]

def MapsByApproximateAction (M : ∀ i, Matrix J I (R L (b i))) (x : Register B b I) (y : Register B b J) : Prop :=
  LimitState.Map (fun i ↦ approximateAction (M i)) y x

/-- Wire push. -/
abbrev matrixImage (M : ∀ i, Matrix J I (R L (b i))) (l : ℝ) (x : Register B b I) : Register B b J :=
  back (fun i ↦ approximateAction (M i)) l x

/-- Wire pull. -/
abbrev matrixPreimage (M : ∀ i, Matrix J I (R L (b i))) (u : ℝ) (y : Register B b J) : Register B b I :=
  forward (fun i ↦ approximateAction (M i)) u y

variable {x x' : Register B b I} {y y' : Register B b J} {z : Register B b H}
variable {M M' : ∀ i, Matrix J I (R L (b i))} {N : ∀ i, Matrix H J (R L (b i))}
variable {l u t : ℝ}

namespace MapsByApproximateAction

lemma map (h : MapsByApproximateAction M x y) : LimitState.Map (fun i ↦ approximateAction (M i)) y x := h

lemma weaken (h : MapsByApproximateAction M x y) (hx : x' ≤ x) (hy : y ≤ y') : MapsByApproximateAction M x' y' :=
  h.map.weaken hy hx

lemma inf (h : MapsByApproximateAction M x y) (h' : MapsByApproximateAction M x' y') : MapsByApproximateAction M (x ⊓ x') (y ⊓ y') :=
  h.map.inf h'.map

lemma sup (h : MapsByApproximateAction M x y) (h' : MapsByApproximateAction M x' y') : MapsByApproximateAction M (x ⊔ x') (y ⊔ y') :=
  h.map.sup h'.map

lemma congr (h : MapsByApproximateAction M x y) (hM : ∀ᶠ i in B.U, M i = M' i) : MapsByApproximateAction M' x y :=
  h.map.congr_eventually (hM.mono fun _ hi _ ↦ by rw [hi])

lemma matrixImage_le (h : MapsByApproximateAction M x y) (hy : anchor B _ l ≤ y) :
    matrixImage M l x ≤ y :=
  h.map.back_le hy

lemma le_matrixPreimage (h : MapsByApproximateAction M x y) (hx : x ≤ anchor B _ u) :
    x ≤ matrixPreimage M u y :=
  h.map.le_forward hx

variable (L) in
lemma zero (x : Register B b I) (y : Register B b J) :
    MapsByApproximateAction (L := L) (fun _ ↦ 0) x y :=
  map_thin (Scale.Thin.zero.congr fun _ _ ↦ (approximateAction_zero _).symm) _ _

end MapsByApproximateAction

variable [Fact L.Prime]

section

variable (w : CompatibleRadixScale B.toScale b)
include w

lemma MapsByApproximateAction.add (h : MapsByApproximateAction M x y) (h' : MapsByApproximateAction M' x y) :
    MapsByApproximateAction (fun i ↦ M i + M' i) x y :=
  (h.map.add h'.map).of_near (w.approximateAction_add _ _).symm

lemma MapsByApproximateAction.neg (h : MapsByApproximateAction M x y) :
    MapsByApproximateAction (fun i ↦ -M i) x y :=
  h.map.neg.of_near (w.approximateAction_neg _).symm

lemma MapsByApproximateAction.mul (h : MapsByApproximateAction N y z) (h' : MapsByApproximateAction M x y) :
    MapsByApproximateAction (fun i ↦ N i * M i) x z :=
  (h'.map.comp h.map).of_near (w.approximateAction_mul _ _).symm

namespace CompatibleRadixScale

variable (L) in
lemma maps_approximateAction_one [DecidableEq I] :
    MapsByApproximateAction (L := L) (fun _ ↦ 1) x x' ↔ x ≤ x' :=
  (map_near (w.approximateAction_one L I)).trans map_id_iff

variable (M) in
lemma maps_approximateAction_of_bounds (hx : x ≤ anchor B _ t) (hy : anchor B _ t ≤ y) :
    MapsByApproximateAction M x y :=
  map_of_bounds (w.quasi_approximateAction M) hy hx

lemma matrixImage_le (hy : anchor B _ l ≤ y) :
    matrixImage M l x ≤ y ↔ MapsByApproximateAction M x y :=
  back_le_iff (w.quasi_approximateAction _) hy

lemma le_matrixPreimage (hx : x ≤ anchor B _ u) :
    x ≤ matrixPreimage M u y ↔ MapsByApproximateAction M x y :=
  le_forward_iff (w.quasi_approximateAction _) hx

lemma band_matrixImage (M : ∀ i, Matrix J I (R L (b i))) (hx : x.Band l u) :
    (matrixImage M l x).Band l u :=
  hx.back (w.quasi_approximateAction M)

lemma band_matrixPreimage (M : ∀ i, Matrix J I (R L (b i))) (hy : y.Band l u) :
    (matrixPreimage M u y).Band l u :=
  hy.forward (w.quasi_approximateAction M)

lemma maps_approximateAction_matrixImage (M : ∀ i, Matrix J I (R L (b i))) (l : ℝ) (x : Register B b I) :
    MapsByApproximateAction M x (matrixImage M l x) :=
  map_back (w.quasi_approximateAction M) l x

lemma maps_approximateAction_matrixPreimage (M : ∀ i, Matrix J I (R L (b i))) (u : ℝ) (y : Register B b J) :
    MapsByApproximateAction M (matrixPreimage M u y) y :=
  map_forward (w.quasi_approximateAction M) u y

lemma matrixImage_mul (N : ∀ i, Matrix H J (R L (b i))) (M : ∀ i, Matrix J I (R L (b i)))
    (l : ℝ) (x : Register B b I) :
    matrixImage (fun i ↦ N i * M i) l x = matrixImage N l (matrixImage M l x) :=
  (back_near (w.quasi_approximateAction _) (w.approximateAction_mul N M) _ _).trans
    (back_comp (w.quasi_approximateAction N) (w.quasi_approximateAction M) _ _)

lemma matrixPreimage_mul (N : ∀ i, Matrix H J (R L (b i))) (M : ∀ i, Matrix J I (R L (b i)))
    (u : ℝ) (z : Register B b H) :
    matrixPreimage (fun i ↦ N i * M i) u z = matrixPreimage M u (matrixPreimage N u z) :=
  (forward_near (w.quasi_approximateAction _) (w.approximateAction_mul N M) _ _).trans
    (forward_comp (w.quasi_approximateAction N) (w.quasi_approximateAction M) _ _)

variable (L) in
lemma matrixImage_one [DecidableEq I] (hx : anchor B _ l ≤ x) :
    matrixImage (L := L) (fun _ ↦ 1) l x = x :=
  (back_near (w.quasi_approximateAction _) (w.approximateAction_one L I) _ _).trans
    ((back_id _ _).trans (sup_eq_left.mpr hx))

variable (L) in
lemma matrixPreimage_one [DecidableEq I] (hx : x ≤ anchor B _ u) :
    matrixPreimage (L := L) (fun _ ↦ 1) u x = x :=
  (forward_near (w.quasi_approximateAction _) (w.approximateAction_one L I) _ _).trans
    ((forward_id _ _).trans (inf_eq_left.mpr hx))

lemma matrixImage_congr (h : ∀ᶠ i in B.U, M i = M' i) (l : ℝ) (x : Register B b I) :
    matrixImage M l x = matrixImage M' l x :=
  back_near (w.quasi_approximateAction M) (.of_eventually (h.mono fun _ hi _ ↦ by rw [hi])) _ _

lemma matrixPreimage_congr (h : ∀ᶠ i in B.U, M i = M' i) (u : ℝ) (y : Register B b J) :
    matrixPreimage M u y = matrixPreimage M' u y :=
  forward_near (w.quasi_approximateAction M) (.of_eventually (h.mono fun _ hi _ ↦ by rw [hi])) _ _

end CompatibleRadixScale
end

/-! ## Physical fly -/

namespace CompatibleRadixScale

variable [HasMatrixPermutationModels] [DecidableEq I] (w : CompatibleRadixScale B.toScale b)
include w

omit [StateSpace.Facts] in
lemma qiso_fly (g : ∀ i, GL I (R L (b i))) :
    B.QuasiAdditiveEquiv (fun i ↦ fly (g i)) :=
  w.quasi_fly g

lemma relabel_fly_le (g : ∀ i, GL I (R L (b i))) :
    relabel (fun i ↦ fly (g i)) x ≤ x' ↔ MapsByApproximateAction (fun i ↦ (g i).val) x x' :=
  (relabel_le (w.qiso_fly g)).trans (map_near (w.near_fly_symm g))

lemma le_relabel_fly (g : ∀ i, GL I (R L (b i))) :
    x' ≤ relabel (fun i ↦ fly (g i)) x ↔ MapsByApproximateAction (fun i ↦ (g i)⁻¹.val) x' x :=
  (le_relabel (w.qiso_fly g)).trans (map_near (w.near_fly g))

lemma relabel_fly_eq (g : ∀ i, GL I (R L (b i))) :
    relabel (fun i ↦ fly (g i)) x = x' ↔
      MapsByApproximateAction (fun i ↦ (g i).val) x x' ∧ MapsByApproximateAction (fun i ↦ (g i)⁻¹.val) x' x := by
  rw [le_antisymm_iff, w.relabel_fly_le, w.le_relabel_fly]

lemma relabel_fly_eq_of_length (g : ∀ i, GL I (R L (b i)))
    (h : MapsByApproximateAction (fun i ↦ (g i).val) x x') (h' : x'.length ≤ x.length) :
    relabel (fun i ↦ fly (g i)) x = x' :=
  LimitState.eq_of_length_le ((w.relabel_fly_le g).mpr h)
    ((length_relabel (w.qiso_fly g) x).symm ▸ h')

lemma relabel_fly_eq_matrixImage (g : ∀ i, GL I (R L (b i))) (hx : anchor B _ l ≤ x) :
    relabel (fun i ↦ fly (g i)) x = matrixImage (fun i ↦ (g i).val) l x :=
  ((back_near (w.quasi_approximateAction _) (w.near_fly_symm g).symm _ _).trans
    (back_eq_relabel (w.qiso_fly g).symm hx)).symm

lemma relabel_fly_eq_matrixPreimage (g : ∀ i, GL I (R L (b i))) (hx : x ≤ anchor B _ u) :
    relabel (fun i ↦ fly (g i)) x = matrixPreimage (fun i ↦ (g i)⁻¹.val) u x :=
  ((forward_near (w.quasi_approximateAction _) (w.near_fly g).symm _ _).trans
    (forward_eq_relabel (w.qiso_fly g) hx)).symm

end CompatibleRadixScale

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.SubmoduleReading
section

/-!
# Measurement charts for modular submodules

Define the normalized logarithmic volume and split charts for a family of submodules. An
available chart realizes the measurement at a nonnegative level as the image of a
constant state under a matrix of generators.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Growth
open LimitState
open scoped Alphabet

variable {ι : Type} {L : ℕ} {I : Type}

section

def volumeHt (s : Scale ι) {b : ι → ℕ} (P : ∀ i, Port L (b i) I) : RealGerm s.U :=
  s.eval (fun i ↦ 2 * Real.log (Nat.card (P i)))

def portVolume (s : Scale ι) {b : ι → ℕ} (P : ∀ i, Port L (b i) I) : ℝ :=
  (volumeHt s P).toReal

abbrev SubBus (c : I → ℕ) := ∀ j, Line (c j)

/-- Data at one port. -/
structure Gauge (L b : ℕ) (I : Type) where
  gen : Matrix I I (R L b)
  coldBits : I → ℕ
  hotBits : I → ℕ
  chart : (SubBus coldBits × SubBus hotBits) ≃ ComplexDigits b I

namespace Gauge

instance (L b : ℕ) (I : Type) : Nonempty (Gauge L b I) := by
  let c := SubBus (fun _ : I ↦ 0)
  have : Unique c := by
    have : Subsingleton (Bits 0) := by simpa [Bits] using (inferInstance : Subsingleton (ZMod 1))
    exact Unique.mk' c
  exact ⟨⟨0, fun _ ↦ 0, fun _ ↦ b, Equiv.uniqueProd _ c⟩⟩

variable [Fintype I]

/-- Physical cold/hot chart realization of an object. -/
def test [StateSpace.Facts] (B : ScaledFamily ι) {b : ι → ℕ} (g : ∀ i, Gauge L (b i) I) (t : ℝ) :
    Register B b I :=
  relabel (fun i ↦ (g i).chart) (pack (anchor B _ 0) (anchor B _ t))

/-- Requirements on a family of gauges. -/
structure Good (g : ∀ b, Port L b I → Gauge L b I) : Prop where
  generates (b) (P : Port L b I) :
    LinearMap.range (g b P).gen.mulVecLin = P
  qiso {ι : Type} {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b) (P : ∀ i, Port L (b i) I) :
    s.QuasiAdditiveEquiv (fun i ↦ (g _ (P i)).chart)
  volume {ι : Type} {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b) (P : ∀ i, Port L (b i) I) :
    s.eval (fun i ↦ width (SubBus (g _ (P i)).hotBits)) = volumeHt s P
  reads [StateSpace.Facts] {ι : Type} {B : ScaledFamily ι} {b : ι → ℕ}
    (w : CompatibleRadixScale B.toScale b) (P : ∀ i, Port L (b i) I) {t : ℝ} (ht : 0 ≤ t) :
    test B (fun i ↦ g _ (P i)) t =
      matrixImage (fun i ↦ (g _ (P i)).gen) 0 (anchor B _ t)

end Gauge

/-- Assembly node: existence of generators and charts. -/
class HasSubmoduleCharts : Prop where
  solution (L : ℕ) [Fact L.Prime] (I : Type) [Fintype I] :
    ∃ g : ∀ b, Port L b I → Gauge L b I, Gauge.Good g

end

variable [Fintype I]

open Classical in
def gauges (L : ℕ) (I : Type) [Fintype I] : ∀ b, Port L b I → Gauge L b I :=
  if h : ∃ g : ∀ b, Port L b I → Gauge L b I, Gauge.Good g then
    h.choose
  else
    Classical.ofNonempty

section

variable {n : ℕ}

/-- Generator matrix for a port. -/
def portGen (P : Port L n I) : Matrix I I (R L n) :=
  (gauges L I n P).gen

abbrev cold (P : Port L n I) := SubBus (gauges L I n P).coldBits
abbrev hot (P : Port L n I) := SubBus (gauges L I n P).hotBits

/-- The physical chart for a port. -/
def chart (P : Port L n I) : cold P × hot P ≃ ComplexDigits n I :=
  (gauges L I n P).chart

end

variable {b : ι → ℕ}

section

variable [StateSpace.Facts]

/-- Read a port at temperature t (usage: t ≥ 0). -/
def reading (B : ScaledFamily ι) (P : ∀ i, Port L (b i) I) (t : ℝ) : Register B b I :=
  relabel (fun i ↦ chart (P i)) (pack (anchor B _ 0) (anchor B _ t))

lemma reading_eq (B : ScaledFamily ι) (P : ∀ i, Port L (b i) I) (t : ℝ) :
    reading B P t =
      relabel (fun i ↦ chart (P i)) (pack (anchor B _ 0) (anchor B _ t)) :=
  rfl

/-- Value at a port, for x in the unit band. -/
def valAt {B : ScaledFamily ι} (x : Register B b I) (P : ∀ i, Port L (b i) I) : ℝ :=
  (x ⊓ reading B P 1).length.toReal

end

variable [HasSubmoduleCharts] [Fact L.Prime]

private theorem gauges_good : Gauge.Good (gauges L I) := by
  rw [gauges, dite_eq_left (HasSubmoduleCharts.solution L I)]
  exact (HasSubmoduleCharts.solution L I).choose_spec

lemma range_portGen {n : ℕ} (P : Port L n I) :
    LinearMap.range (portGen P).mulVecLin = P :=
  gauges_good.generates _ _

namespace CompatibleRadixScale

lemma qiso_chart {s : Scale ι} (w : CompatibleRadixScale s b) (P : ∀ i, Port L (b i) I) :
    s.QuasiAdditiveEquiv (fun i ↦ chart (P i)) :=
  gauges_good.qiso w P

variable {B : ScaledFamily ι} (w : CompatibleRadixScale B.toScale b)
include w

lemma mass_hot (P : ∀ i, Port L (b i) I) :
    B.mass (fun i ↦ hot (P i)) = volumeHt B.toScale P :=
  gauges_good.volume w P

variable [StateSpace.Facts]

lemma reading_eq_gen (P : ∀ i, Port L (b i) I) {t : ℝ} (ht : 0 ≤ t) :
    reading B P t = matrixImage (fun i ↦ portGen (P i)) 0 (anchor B _ t) :=
  gauges_good.reads w P ht

variable (P : ∀ i, Port L (b i) I)

lemma length_reading (t : ℝ) :
    (reading B P t).length = algebraMap ℝ _ t * volumeHt B.toScale P := by
  rw [reading_eq, length_relabel (w.qiso_chart P), length_pack, length_anchor, length_anchor,
    map_zero, zero_mul, zero_add, w.mass_hot]

lemma length_reading_one :
    (reading B P 1).length = volumeHt B.toScale P := by
  rw [w.length_reading P, map_one, one_mul]

lemma reading_zero :
    reading B P 0 = anchor B _ 0 := by
  rw [reading_eq, pack_anchor, relabel_anchor (w.qiso_chart P)]

lemma reading_band {t : ℝ} (ht : 0 ≤ t) : (reading B P t).Band 0 t := by
  rw [w.reading_eq_gen P ht]
  exact w.band_matrixImage _ (band_anchor B _ ht le_rfl)

lemma reading_band_one : (reading B P 1).Band 0 1 :=
  w.reading_band P zero_le_one

lemma reading_mono_temp : Monotone (reading B P) := by
  intro t u h
  rw [reading_eq, reading_eq]
  exact relabel_mono (w.qiso_chart P) (pack_mono le_rfl (anchor_mono h))

lemma reading_cap {u t : ℝ} (hu : 0 ≤ u) (ht : u ≤ t) :
    reading B P t ⊓ anchor B _ u = reading B P u := by
  rw [reading_eq, reading_eq, ← relabel_anchor (w.qiso_chart P) u,
    ← relabel_inf (w.qiso_chart P)]
  rw [← pack_anchor, ← pack_inf, inf_eq_left.mpr (anchor_mono hu),
    inf_eq_right.mpr (anchor_mono ht)]

end CompatibleRadixScale
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.TransportEstimates
section

/-!
# Rounding estimates for measurement transport

The auxiliary-radix action retains the image and preimage estimates for integral
matrices. Subpower-sized entries give negligible errors directly. For larger entries,
the error remains in low binary digits and is absorbed by the step bounds.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory (rescaleZMod rescaleZMod_intCast)

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter OAI.NumberTheory.Transcendence.Schanuel.Growth
open LimitState MovingFlags WeightCut
open scoped Alphabet

local instance fieldbpd184p0 : OAI.projectionType (@DigitScale.Facts.of_estimates) := @DigitScale.Facts.of_estimates

variable {ι I J : Type} [Fintype I] [Fintype J]

section

variable {n : ℕ}

private def err (m : ℕ) (x : ZMod n) : ℝ :=
  (n : ℝ) / m * -Int.fract ((m : ℝ) / n * x.val)

private lemma err_sum [NeZero n] (m : ℕ) [NeZero m]
    (f : J → ℤ) (x : J → ZMod n) :
    rescaleZMod n (∑ j, (f j : ZMod m) * rescaleZMod m (x j)) - (∑ j, (f j : ZMod n) * x j) =
      (↑⌊∑ j, f j * err m (x j)⌋ : ZMod n) := by
  let k (j : J) := ⌊(m : ℝ) / n * (x j).val⌋
  let a : ℤ := ∑ j, f j * k j
  let b : ℤ := ∑ j, f j * (x j).val
  have ea : (∑ j, (f j : ZMod m) * rescaleZMod m (x j)) = a := by simp [rescaleZMod, a, k]
  have eb : (∑ j, (f j : ZMod n) * x j) = b := by simp [b]
  rw [ea, eb, rescaleZMod_intCast, ← Int.cast_sub, ← Int.floor_sub_intCast]
  have term (j : J) :
      (n : ℝ) / m * (f j * (k j : ℝ)) - f j * (x j).val =
        f j * err m (x j) := by
    have he : err m (x j) = (n : ℝ) / m * k j - (x j).val := by
      rw [err, Int.fract, neg_sub, mul_sub]
      congr 1
      have hn := Nat.pos_of_ne_zero (NeZero.ne n)
      have hm := Nat.pos_of_ne_zero (NeZero.ne m)
      field_simp
    rw [he]
    ring
  simp only [a, b, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum,
    ← Finset.sum_sub_distrib, term]

end

variable (L : ℕ) [Fact L.Prime]

open DigitScale.Check

private lemma err_speck (T : DigitScale ι) (b : ι → ℕ)
    {X : ι → Type} (x : ∀ i, X i → Bits (b i)) :
    SubpowerBound T (fun i z ↦ err (L ^ depth L (b i)) (x i z)) := by
  apply SubpowerBound.of_bound (L : ℝ)
  intro i z
  rw [err, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
    abs_of_nonneg (Int.fract_nonneg _)]
  refine (mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le).trans ?_
  have := Fact.out (p := L.Prime) |>.pos
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast (lt_pow_depth_mul L _).le

section

variable (T : DigitScale ι) (b s : ι → ℕ) (hs : ∀ i, s i ≤ b i)
include hs

private lemma thin_cut_err (f : ι → J → ℤ)
    (hf : ∀ j, T.K.log.Sub (seqGerm T.U (fun i ↦ (f i j : ℝ) / 2 ^ s i)))
    {X : ι → Type} (x : ∀ i, X i → J → Bits (b i)) :
    T.Thin (fun i z ↦ Bits.cut (s i) (b i - s i)
      (rescaleZMod (2 ^ b i) (∑ j, (f i j : R L (b i)) * rescaleZMod _ (x i z j)) -
        ∑ j, (f i j : Bits (b i)) * x i z j)) := by
  have H : SubpowerBound T (fun i z ↦
      (∑ j, (f i j : ℝ) * err (L ^ depth L (b i)) (x i z j)) / 2 ^ s i) := by
    simp only [Finset.sum_div]
    refine SubpowerBound.sum Finset.univ fun j ↦
      ((SubpowerBound.const _ (hf j)).mul (err_speck L T b (fun i z ↦ x i z j))).congr ?_
    intro i z
    rw [div_mul_eq_mul_div]
  apply (H.floor.thin.comp_left fun i a ↦ (a : Bits (b i - s i))).congr
  intro i z
  rw [err_sum]
  exact (Bits.cut_rd (Nat.add_sub_of_le (hs i)).le _).symm

lemma thin_cut_error (M : ι → Matrix J I ℤ)
    (hM : ∀ j k, T.K.log.Sub (seqGerm T.U (fun i ↦ (M i j k : ℝ) / 2 ^ s i))) :
    T.Thin (fun i x ↦ ComplexDigits.cut (s i) (b i - s i)
      (approximateAction ((M i).map (Int.castRingHom (R L (b i)))) x -
        ComplexDigits.iAct (b i) (M i)ᵀ x)) := by
  apply Scale.Thin.pi
  intro k
  have h := thin_cut_err L T b s hs (fun i j ↦ M i j k) (fun j ↦ hM j k)
      (X := fun i ↦ ComplexDigits (b i) J)
  exact (h (fun _ x j ↦ (x j).1)).pair (h (fun _ x j ↦ (x j).2))

end

lemma near_integral (T : DigitScale ι) (b : ι → ℕ)
    (M : ι → Matrix J I ℤ) (hM : T.K.log.All .sub (matrixGerm T.U M)) :
    T.Near (fun i ↦ approximateAction ((M i).map (Int.castRingHom (R L (b i)))))
      (fun i ↦ ComplexDigits.iAct (b i) (M i)ᵀ) := by
  have H (j k) : T.K.log.Sub (seqGerm T.U (fun i ↦ (M i j k : ℝ))) :=
    (hM j k).map (fun x ↦ (x : ℝ)) (by simp [Int.norm_eq_abs])
  apply (thin_cut_error L T b (fun _ ↦ 0) (fun _ ↦ Nat.zero_le _) M
    (fun j k ↦ by simpa using H j k)).congr
  exact fun _ _ ↦ funext fun _ ↦ Prod.ext (Bits.cut_self _) (Bits.cut_self _)

variable [DecidableEq I] [DecidableEq J]

lemma sub_of_arrowDial
    {u : Ultrafilter ι} {K S : LogScale u} {d : WeightScale K}
    {X : Profile u I} {Y : Profile u J} {M : ι → Matrix J I ℤ}
    (ha : X.ScaledArrow d S Y (matrixGerm u M)) {t : ℕ}
    (ht : ∀ j, Y.wt j ≤ t) (j k) :
    K.log.Sub (seqGerm u (fun i ↦ (M i j k : ℝ) / 2 ^ radius t (K.height i))) := by
  have h := (ha.swing (dial K)).bound j k
  rw [WeightScale.turn_apply, Units.val_inv_eq_inv_val, inv_pow, dial_pow, dial_pow] at h
  apply h.mono
  apply Germ.coe_le.mpr
  refine Eventually.of_forall fun i ↦ ?_
  change ‖(M i j k : ℝ) / 2 ^ radius t (K.height i)‖ ≤
    ‖((2:ℂ) ^ radius (Y.wt j) (K.height i))⁻¹ * (M i j k : ℂ) *
      (2:ℂ) ^ radius (X.wt k) (K.height i)‖
  rw [norm_mul, norm_mul, norm_inv, norm_div, norm_pow, norm_pow, norm_pow, Real.norm_ofNat,
    Complex.norm_ofNat, Complex.norm_intCast, Real.norm_eq_abs, ← div_eq_inv_mul]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))
  have := radius_mono (ht j) (K.height i)
  gcongr
  exact one_le_two

/-! ## Measurement consequences -/

namespace Fits

variable [StateSpace.Facts] {B : ScaledFamily ι} {K S : LogScale B.U} {N r : ℕ} {η : ℝ}
variable (h : Fits B K N r) (F : Measurement B K S N r η)
variable {d : WeightScale K} {X : Profile B.U I} {Y : Profile B.U J}
variable {M : ι → Matrix J I ℤ}

include h

lemma maps_approximateAction_of_scaled (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (ha : X.ScaledArrow d S Y (matrixGerm B.U M)) :
    MapsByApproximateAction (fun i ↦ (M i).map (Int.castRingHom (R L _))) (F.x X) (F.x Y) := by
  let b := screen K r
  let s (i : ι) := radius (r-N) (K.height i)
  let f := fun i ↦ approximateAction ((M i).map (Int.castRingHom (R L (b i))))
  let g := fun i x ↦ ComplexDigits.iAct (b i) (M i)ᵀ x
  have he : LimitState.Map (fun i x ↦ f i x - g i x) (F.x Y) (Register.step B b I s) := by
    rw [Register.step_eq_back h.mantle]
    apply (map_to_back (h.mantle.quasi_cut ..)).mpr
    have qg : B.QuasiAdditive g := .of_additive fun _ _ _ ↦ map_add ..
    refine ⟨(map_anchor ((h.width.quasi_approximateAction _).sub qg) _).mono_left (F.bandDial hY).lower, ?_⟩
    apply map_thin
    apply thin_cut_error L h.mantle b s _ M
    · exact sub_of_arrowDial ha (fun j ↦ (hY.wt_le j).trans (by have := h.big; omega))
    · exact fun _ ↦ (radius_mono (Nat.sub_le r N) _).trans (Nat.le_add_right ..)
  exact ((he.anti_right (h.le_shift F hX)).add (F.arrowDial hX hY ha)).congr
    (fun _ _ ↦ sub_add_cancel ..)

lemma matrixImage_of_scaled (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (ha : X.Surj K S Y (matrixGerm B.U M)) :
    matrixImage (fun i ↦ (M i).map (Int.castRingHom (R L _))) 0 (F.x X) = F.x Y :=
  (back_near (h.width.quasi_approximateAction _) (near_integral L h.mantle _ _ ha.bound) ..).trans
    (F.backDial hX hY ha)

lemma matrixPreimage_of_scaled (hX : X.ScaledTame d S N) (hY : Y.ScaledTame d S N)
    (ha : X.Inj K S Y (matrixGerm B.U M)) :
    matrixPreimage (fun i ↦ (M i).map (Int.castRingHom (R L _))) 1 (F.x Y) = F.x X :=
  (forward_near (h.width.quasi_approximateAction _) (near_integral L h.mantle _ _ ha.bound) ..).trans
    (F.forwardDial hX hY ha)

lemma maps_approximateAction (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (ha : X.Arrow K S Y (matrixGerm B.U M)) :
    MapsByApproximateAction (fun i ↦ (M i).map (Int.castRingHom (R L _))) (F.x X) (F.x Y) :=
  h.maps_approximateAction_of_scaled L F (hX.dial K.dial) (hY.dial _) (ha.dial _)

lemma measured_matrixImage (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (ha : X.Surj K S Y (matrixGerm B.U M)) :
    matrixImage (fun i ↦ (M i).map (Int.castRingHom (R L _))) 0 (F.x X) = F.x Y :=
  h.matrixImage_of_scaled L F (hX.dial K.dial) (hY.dial _) ha

lemma measured_matrixPreimage (hX : X.Tame K S N) (hY : Y.Tame K S N)
    (ha : X.Inj K S Y (matrixGerm B.U M)) :
    matrixPreimage (fun i ↦ (M i).map (Int.castRingHom (R L _))) 1 (F.x Y) = F.x X :=
  h.matrixPreimage_of_scaled L F (hX.dial K.dial) (hY.dial _) ha

end Fits
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.PaymentPermutations
section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology OAI.NumberTheory.Transcendence.Schanuel.Growth

open Equiv LimitState
open scoped Alphabet

variable {L : ℕ} {I : Type} [Fintype I] [DecidableEq I]

section

variable {b : ℕ}

variable (L) in
/-- Lamp number subtraction. -/
def charge (q : ComplexDigits b I → Lamp b I) : Perm (ComplexDigits b I × ComplexDigits b I) where
  toFun p := ((lampNumber L).symm (lampNumber L p.1 - q p.2), p.2)
  invFun p := ((lampNumber L).symm (lampNumber L p.1 + q p.2), p.2)
  left_inv _ := by simp
  right_inv _ := by simp

def cable (j : I) (v : Wire L b I) : Perm (ComplexDigits b I × ComplexDigits b I) :=
  charge L (pay j v)

lemma cable_apply (j : I) (v : Wire L b I) (p : ComplexDigits b I × ComplexDigits b I) :
    cable j v p =
      ((lampNumber L).symm (lampNumber L p.1 - pay j v p.2), p.2) :=
  rfl

lemma cable_eq_charge (j : I) (v : Wire L b I) :
    cable j v = charge L (pay j v) :=
  rfl

section
variable [Fact L.Prime] [HasMatrixPermutationModels]

lemma cable_fly (j : I) (v : Wire L b I) (g : GL I (R L b)) :
    cable j v * (Equiv.refl _).prodCongr (fly g) =
      (Equiv.refl _).prodCongr (fly g) * cable j (g⁻¹.val *ᵥ v) := by
  apply Equiv.ext
  intro p
  simp [cable_apply, pay_fly]

lemma fly_cable (j : I) (v : Wire L b I) (g : GL I (R L b)) :
    (Equiv.refl _).prodCongr (fly g) * cable j v =
      cable j (g.val *ᵥ v) * (Equiv.refl _).prodCongr (fly g) := by
  rw [cable_fly, mulVec_mulVec, Units.inv_mul, one_mulVec]

end

variable (L)

lemma charge_apply (q : ComplexDigits b I → Lamp b I) (p : ComplexDigits b I × ComplexDigits b I) :
    charge L q p =
      ((lampNumber L).symm (lampNumber L p.1 - q p.2), p.2) :=
  rfl

lemma charge_add (q r : ComplexDigits b I → Lamp b I) :
    charge L (q + r) = charge L q * charge L r := by
  apply Equiv.ext
  intro p
  simp [charge_apply, sub_eq_add_neg, add_assoc]

lemma charge_zero : charge L (0 : ComplexDigits b I → Lamp b I) = 1 := by
  apply Equiv.ext
  intro p
  simp [charge_apply]

/-- External reflection. -/
def reflect : Perm (ComplexDigits b I) :=
  (lampNumber L).trans ((Equiv.neg _).trans (lampNumber L).symm)

lemma reflect_apply (x : ComplexDigits b I) :
    reflect L x = (lampNumber L).symm (-lampNumber L x) :=
  rfl

lemma kick_apply (q : ComplexDigits b I → Lamp b I) (p : ComplexDigits b I × ComplexDigits b I) :
    ((reflect L).prodCongr (Equiv.refl _) * charge L q : Perm (ComplexDigits b I × ComplexDigits b I)) p =
      ((lampNumber L).symm (q p.2 - lampNumber L p.1), p.2) := by
  simp [reflect_apply, charge_apply]

lemma kick_sq (q : ComplexDigits b I → Lamp b I) :
    ((reflect L).prodCongr (Equiv.refl _) * charge L q) ^ 2 = 1 := by
  rw [sq]
  apply Equiv.ext
  intro p
  rw [Perm.mul_apply, kick_apply, kick_apply]
  simp

end

namespace CompatibleRadixScale

variable {ι : Type} {b : ι → ℕ} {s : Scale ι} {B : ScaledFamily ι}
variable [Fact L.Prime] [HasMatrixPermutationModels]

lemma near_cable (w : CompatibleRadixScale s b) (j : I) (v : ∀ i, Wire L (b i) I) :
    s.Near (fun i p ↦ cable j (v i) p)
      (fun i p ↦ (p.1 - approximateAction (vecMulVec (v i) (Pi.single j 1)) p.2, p.2)) :=
  (w.near_lamp_sub_pay j v).pair (.refl _)

lemma qiso_cable (w : CompatibleRadixScale s b) (j : I) (v : ∀ i, Wire L (b i) I) :
    s.QuasiAdditiveEquiv (fun i ↦ cable j (v i)) :=
  (w.near_cable j v).symm.quasi
    ((Scale.QuasiAdditive.fst.sub ((w.quasi_approximateAction _).comp .snd)).pair .snd)

variable (L I) in
lemma qiso_reflect (w : CompatibleRadixScale s b) :
    s.QuasiAdditiveEquiv (fun i ↦ (reflect L : Perm (ComplexDigits (b i) I))) :=
  (w.near_lamp_neg L I).symm.quasi Scale.QuasiAdditive.id.neg

variable [StateSpace.Facts] (w : CompatibleRadixScale B.toScale b)
include w

lemma relabel_cable (j : I) (v : ∀ i, Wire L (b i) I)
    {x y : Register B b I}
    (h : MapsByApproximateAction (fun i ↦ vecMulVec (v i) (Pi.single j 1)) x y) :
    relabel (fun i ↦ cable j (v i)) (pack x y) = pack x y :=
  relabel_eq_of_length (w.qiso_cable j v)
    ((((map_fst x y).sub (h.map.comp (map_snd x y))).pair (map_snd x y)).of_near
      (w.near_cable j v).symm) le_rfl

variable (L) in
lemma relabel_reflect (x : Register B b I) :
    relabel (fun _ ↦ reflect L) x = x :=
  relabel_eq_of_length (w.qiso_reflect L I)
    ((map_neg_self x).of_near (w.near_lamp_neg L I).symm) le_rfl

end CompatibleRadixScale
end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MeasurementScales
section

/-!
# Compatible scales for modular measurements

The growth bounds of a measurement stage give the width and radius hypotheses for
transport along matrices in the auxiliary radix.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage

open OAI.NumberTheory.Transcendence.Schanuel MatrixModels

variable [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p} (s : MeasurementStage j)

lemma fits : Fits s.batch s.K s.N s.R :=
  ⟨s.clock.k_large, fun _ ↦ rfl, (Nat.le_succ _).trans s.R_big⟩

lemma mirrorWidth : CompatibleRadixScale s.batch.toScale s.band :=
  s.fits.width

end OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage

end
end
